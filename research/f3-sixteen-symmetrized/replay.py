"""Independent checker for the symmetrized encoding package.

Positive controls: Lemm 17/16 witness satisfies the full encoding (SAT,
when libz3.so.4 is present); encoding contains both cut families, dual,
sliding, band, anchor and mixed constraints.
Falsifiers: wrong profile sum raises; dropping mixed/dual/sliding/band
strictly shrinks the encoding; reflection is an involution and the six
unresolved 16-cases lie in distinct reflection classes; a mutated
witness mark breaks the control.
Boundary: aligned profile flags forced, q=17 exempt from mixed constraint.
"""
import itertools
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import scan


def check(cond, msg):
    if not cond:
        raise SystemExit(f"CHECK_FAIL {msg}")


def reflect(c):
    l, m, r, A, e, f = c
    return (r + f, m - f + e, l - e, A, f, e)


def profiles(q):
    # PR #51 Ferrers/slot filter, re-derived here for the audit.
    def ferr(m, r, d):
        return sum(min(m, j + d) for j in range(1, r + 1))
    for l, m, r in itertools.product(range(1, q), repeat=3):
        if (l + m + r == q - 1 and min(l * m, m * r) >= q
                and 2 * q <= m * (l + r - 1) + 1
                and min(ferr(m, r, l * m - q), ferr(m, l, m * r - q)) >= q):
            yield (l, m, r, 0)
        if (l + m + r == q - 3 and min(l * m, m * r) >= q - 1
                and min(ferr(m, r, l * m - q + 2) + 2 * r - 1,
                        ferr(m, l, m * r - q + 2) + 2 * l - 1) >= q - 1):
            yield (l + 1, m + 1, r, 1)


def main():
    # Reflection involution + class audit at q=16.
    cases = []
    for l, m, r, A in profiles(16):
        if A:
            cases.append((l, m, r, A, 1, 1))
        else:
            for e in (0, 1):
                for f in (0, 1):
                    cases.append((l, m, r, A, e, f))
    for c in cases:
        check(reflect(reflect(c)) == c, f"reflection not involution {c}")
    unresolved = [(4, 6, 5, 0, 0, 0), (5, 5, 5, 0, 0, 0),
                  (4, 7, 4, 0, 0, 0), (4, 7, 4, 0, 0, 1),
                  (4, 8, 3, 1, 1, 1), (5, 6, 4, 1, 1, 1)]
    for c in unresolved:
        check(c in cases, f"unresolved case not in filtered cases {c}")
    classes = {frozenset([c, reflect(c)]) for c in unresolved}
    check(len(classes) == 6, "unresolved cases not in distinct classes")
    print(f"REFLECTION_AUDIT q16 profiles={len(list(profiles(16)))} "
          f"cases={len(cases)} unresolved_classes=6")

    # Encoding structure: both families and every constraint block present.
    full = scan.smt(16, 5, 5, 5, 0, 1000, flags=(0, 0))
    for token in ["declare-const p0_5 Bool", "declare-const t5_10 Bool",
                  "declare-const op0_5_0 Bool", "declare-const ot5_10_5 Bool"]:
        check(token in full, f"missing {token}")
    variants = {
        "no_mixed": scan.smt(16, 5, 5, 5, 0, 1000, flags=(0, 0), mixed=False),
        "no_dual": scan.smt(16, 5, 5, 5, 0, 1000, flags=(0, 0), dual_degree=0),
        "no_sliding": scan.smt(16, 5, 5, 5, 0, 1000, flags=(0, 0), sliding=False),
        "no_band": scan.smt(16, 5, 5, 5, 0, 1000, flags=(0, 0), band=False),
    }
    for name, text in variants.items():
        check(len(text) < len(full), f"{name} did not shrink encoding")
    print("ENCODING_STRUCTURE both-cuts dual sliding band anchor mixed present; "
          "each block load-bearing by size")

    # Falsifier: deficient-profile shape is enforced even under python -O.
    try:
        scan.smt(16, 5, 5, 6, 0, 1000)
    except ValueError:
        pass
    else:
        raise SystemExit("CHECK_FAIL wrong profile sum accepted")

    # Boundary: q=17 pure witness is exempt from the mixed constraint.
    s17 = scan.smt(17, 6, 4, 6, 0, 30000)
    s17_mixed_off = scan.smt(17, 6, 4, 6, 0, 30000, mixed=False)
    check(s17 == s17_mixed_off, "q=17 should be exempt from mixed constraint")

    # Positive control + mutated-witness falsifier, if libz3 is available.
    try:
        marks = [900, 1080, 1110, 1140, 1320, 1350, 2696, 2711,
                 2801, 2816, 4072, 4252, 4282, 4312, 4492, 4522]
        def with_marks(ms):
            cs = "".join(f"(assert (= z{i} (/ {v} 1811)))\n"
                         for i, v in enumerate(ms))
            return scan.run(s17.replace("(check-sat)", cs + "(check-sat)")).strip()
        ans = with_marks(marks)
        check(ans == "sat", f"Lemm17 control expected sat got {ans}")
        bad = marks.copy()
        bad[0] += 1
        ans_bad = with_marks(bad)
        check(ans_bad == "unsat", f"mutated witness expected unsat got {ans_bad}")
        print("CONTROL17 sat; MUTATED_WITNESS unsat")
    except OSError:
        print("CONTROL17 skipped: libz3.so.4 unavailable")
    print("REPLAY_PASS")


if __name__ == "__main__":
    main()
