"""Optional emitter for existing tag-7 leaves. No Lean checker changes.

Run: python lift-colours.py /path/to/gen.py 15 7 11 1 /tmp/donor.json
Run controls: python lift-colours.py --self-test
"""
import itertools
import os
from pathlib import Path
import sys


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def shrink(adj, live):
    trace = []
    while live:
        chosen = None
        for u in bits(live):
            current = adj[u] & live
            for v in bits(live & ~(current | (1 << u))):
                if not (current & ~adj[v]):
                    chosen = (u, v)
                    break
            if chosen is not None:
                break
        if chosen is None:
            break
        trace.append(chosen)
        live ^= 1 << chosen[0]
    return live, trace


def valid(adj, live, groups):
    seen = 0
    for group in groups:
        mask = 0
        for v in group:
            bit = 1 << v
            if not (live & bit) or seen & bit or adj[v] & mask:
                return False
            mask |= bit
            seen |= bit
    return seen == live


def lift(adj, live, groups, trace):
    groups = [list(group) for group in groups]
    owner = {v: i for i, group in enumerate(groups) for v in group}
    for u, v in reversed(trace):
        if u in owner or v not in owner:
            raise ValueError("invalid domination trace")
        owner[u] = owner[v]
        groups[owner[u]].append(u)
    if not valid(adj, live, groups):
        raise ValueError("lifted colouring failed original-mask validation")
    return groups


def self_test():
    edges = list(itertools.combinations(range(6), 2))
    restores = rejected = 0
    for mask in range(1 << len(edges)):
        adj = [0] * 6
        for k, (u, v) in enumerate(edges):
            if mask & (1 << k):
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        small, trace = shrink(adj, 63)
        lifted = lift(adj, 63, [[u] for u in bits(small)], trace)
        restores += len(trace)
        if trace:
            u, v = trace[0]
            adj[u] |= 1 << v
            adj[v] |= 1 << u
            if valid(adj, 63, lifted):
                raise AssertionError("mutation escaped validation")
            rejected += 1
    print(f"graphs=32768 restores={restores} edge_mutations_rejected={rejected}")


def main():
    if sys.argv[1:] == ["--self-test"]:
        self_test()
        return
    if len(sys.argv) != 7:
        raise SystemExit("usage: lift-colours.py PINNED_GEN.py n L H s OUTPUT.json")
    f = Path(sys.argv.pop(1))
    source = f.read_text()
    anchor = "    # branch on the last vertex of the last colour class"
    if source.count(anchor) != 1:
        raise SystemExit("missing or ambiguous branching marker in the generator")
    patch = """
    if 2 <= C.bit_count() <= DOMINATION_MAX:
        small, trace = domination_shrink(sadj, C)
        if trace:
            reduced = colour(small)
            if len(P) + len(reduced) < T:
                lifted = domination_lift(sadj, C, reduced, trace)
                toks.extend([7, len(lifted)] +
                            [v for cl in lifted for v in [len(cl)] + cl])
                st['domination_colour'] += 1
                return
"""
    source = source.replace(anchor, patch + anchor, 1)
    scope = {"__name__": "__main__", "__file__": str(f),
             "domination_shrink": shrink, "domination_lift": lift,
             "DOMINATION_MAX": int(os.environ.get("F3_DOMINATION_MAX", "72"))}
    exec(compile(source, str(f), "exec"), scope)


if __name__ == "__main__":
    main()
