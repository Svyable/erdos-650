#!/usr/bin/env python3
"""Translate a complete Model Apex tree to explicit pivots and colour leaves.

The output is untrusted input to check.sh, not a proof. No search is run.
Old pivots are the least live vertex; a selected left/right key represents
one independent class. Assign overlaps once and require full live coverage.
"""
import argparse
from collections import defaultdict
import json
from pathlib import Path

from split import kl, kr, vertices


def upgrade(doc):
    if doc.keys() != {"n", "L", "H", "s", "keys", "toks"}:
        raise ValueError("unexpected packet schema")
    table = vertices(doc)
    target = doc["n"] + 1 - doc["s"]
    tokens = doc["toks"]
    out, pending = [], [(0, (1 << len(table)) - 1)]
    pos = 0

    def read(k=1):
        nonlocal pos
        if k < 0 or pos + k > len(tokens):
            raise ValueError("truncated tree")
        t = tokens[pos:pos + k]
        pos += k
        if any(type(x) is not int or not 0 <= x < 65535 for x in t):
            raise ValueError("invalid token")
        return t

    while pending:
        depth, live = pending.pop()
        (tag,) = read()
        out.append(tag)
        if tag == 0:
            if not live:
                raise ValueError("branch on empty state")
            bit = live & -live
            v = bit.bit_length() - 1
            out.append(v)
            pending.extend(((depth, live ^ bit), (depth + 1, live & table[v][1])))
        elif tag in (1, 2, 3):
            (k,) = read()
            out.extend([k, *read(k * (2 if tag == 3 else 1))])
        elif tag == 4:
            a, b, den, k = read(4)
            out.extend([a, b, den, k, *read(2 * k)])
        elif tag == 7:
            (p,) = read()
            left = set(read(p))
            (q,) = read()
            right = set(read(q))
            groups = defaultdict(list)
            active = live
            while active:
                bit = active & -active
                active ^= bit
                v = bit.bit_length() - 1
                b, _ = table[v]
                if kl(b) in left:
                    groups[0, kl(b)].append(v)
                elif kr(b) in right:
                    groups[1, kr(b)].append(v)
                else:
                    raise ValueError("key cover misses a live vertex")
            if depth + len(groups) >= target:
                raise ValueError("key cover does not prove the target bound")
            out.append(len(groups))
            for vs in groups.values():
                out.extend([len(vs), *vs])
        elif tag != 6:
            raise ValueError(f"unsupported or unresolved old leaf {tag}")
    if pos != len(tokens):
        raise ValueError("unconsumed input tokens")
    return {**doc, "toks": out}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("output", type=Path)
    args = p.parse_args()
    data = json.loads(args.source.read_text())
    result = upgrade(data)
    with args.output.open("x") as fout:
        json.dump(result, fout, separators=(",", ":"))
    print(f'{len(data["toks"])} → {len(result["toks"])} tokens; requires Lean replay')


if __name__ == "__main__":
    main()
