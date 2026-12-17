#!/usr/bin/env python3
"""Emit Lean certificate shards. The producer is not part of the proof."""
import argparse
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--shard-size", type=int, default=8)
    parser.add_argument("--n-max", type=int, default=13)
    args = parser.parse_args()
    if args.shard_size < 1 or not 3 <= args.n_max <= 13:
        parser.error("expected positive shard size and 3 <= n-max <= 13")
    args.out.mkdir(parents=True, exist_ok=True)
    source = Path(__file__).resolve().parent
    rows = {}
    for line in (source / "packet-root-colors.tsv").read_text().splitlines():
        if line.startswith("#"):
            continue
        n, L, H, strict, count, digits = line.split()
        n, L, H, strict, count = map(int, (n, L, H, strict, count))
        key = (n, L, H, strict)
        if key in rows or not (0 <= count < n + 1 - strict):
            raise ValueError(f"duplicate or invalid budget for {key}")
        if digits == "-":
            digits = ""
        if any(ch not in "0123456789abcdefghijklmnopqrstuvwxyz" for ch in digits):
            raise ValueError(f"invalid digit in {key}")
        rows[key] = (count, digits)
    residual = [
        tuple(map(int, line.split()))
        for line in (source / "packet-root-residual.tsv").read_text().splitlines()
        if not line.startswith("#")
    ]
    universe = {
        (n, L, H, s)
        for n in range(3, 14)
        for L in range(1, n)
        for H in range(L + 1, n)
        for s in range(2)
    }
    if len(residual) != len(set(residual)) or rows.keys() & set(residual):
        raise ValueError("overlapping roster")
    if rows.keys() | set(residual) != universe or len(rows) != 523:
        raise ValueError("roster is not an exact partition of the 572 profiles")
    good = [k for k in sorted(rows) if k[0] <= args.n_max]
    for j in range(0, len(good), args.shard_size):
        module = args.out / f"PacketRoot{j:03d}.lean"
        with module.open("w") as out:
            out.write(
                "import ColorGrouped\n\nnamespace PacketRanks\n"
                "set_option maxRecDepth 20000\n"
                "set_option maxHeartbeats 20000000\n"
            )
            for n, L, H, s in good[j:j + args.shard_size]:
                C, digits = rows[n, L, H, s]
                t = "true" if s else "false"
                name = f"root_{n}_{L}_{H}_{s}"
                args_ = f"{n} {L} {H} {t}"
                data = f"{name}_data"
                out.write(
                    f'\nprivate def {data} : List (Block × Nat) :=\n'
                    f'  (enum {args_}).zip ("{digits}".toList.map fun c =>\n'
                    '    if c.toNat < 58 then c.toNat - 48 else c.toNat - 87)\n'
                    f'\ntheorem {name} (S : Family) : ¬ Search {args_} {n + 1 - s} S := by\n'
                    '  intro h\n'
                    f'  have cv : {data}.map Prod.fst = enum {args_} := by decide\n'
                    f'  have chk : checkColor {C} {data} = true :=\n'
                    '    checkColor_of_grouped (by decide)\n'
                    f'  have := colorBound h {data} cv chk\n'
                    '  omega\n'
                    f'#print axioms {name}\n'
                )
            out.write("end PacketRanks\n")
    print(f"emitted {len(good)} candidate root checks; {len(residual)} non-root profiles")


if __name__ == "__main__":
    main()
