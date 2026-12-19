#!/usr/bin/env python3
"""Prepare #650 donor artifact reuse after both exact runs finish.

Usage: python3 stage-final.py WORKFLOW RUNS.json > PLANNED-WORKFLOW
RUNS.json is an array of the run id, head_sha, jobs and artifacts from
GitHub Actions. This is a preflight only. CI must still compare the
checker manifests, build both theorem endpoints and audit their axioms.
"""
import json
import re
import sys
from pathlib import Path

PRIMARY = 50473852490
SECONDARY = 50485905316
HEADS = {
    PRIMARY: "87245268976c52077e8955362088b1c0291a4535",
    SECONDARY: "1d0a375726f07b2551532fb7b72cad6e926d87aa",
}
EXTRA = ("P15_4_11_1", "P15_4_12_1")
MATRIX = re.compile(
    r"(?ms)(^  donor:\n.*?^        include:\n)(.*?)(^    env:\n)"
)
DONOR_ROW = re.compile(r"(?m)^          - \{donor: (P15_\d+_\d+_[01]),")


def plan(source, inputs):
    runs = {row["id"]: row for row in inputs}
    if len(inputs) != len(HEADS) or {i: r["head_sha"] for i, r in runs.items()} != HEADS:
        raise ValueError("the exact two pinned Actions run heads are required")
    matches = list(MATRIX.finditer(source))
    if len(matches) != 1:
        raise ValueError("expected exactly one donor matrix")
    match = matches[0]
    old = DONOR_ROW.findall(match[2])
    if len(old) != 24 or len(set(old)) != 24 or set(old).intersection(EXTRA):
        raise ValueError("unexpected existing donor set; do not overwrite newer assembly")
    billing = {**dict.fromkeys(old, PRIMARY), **dict.fromkeys(EXTRA, SECONDARY)}
    missing = []
    for donor, run_id in billing.items():
        run = runs[run_id]
        prefix = "Donor" if run_id == PRIMARY else "Replay"
        jobs = [j for j in run["jobs"] if j["name"] == f"{prefix} {donor}"]
        names = {a["name"] for a in run["artifacts"] if a["expired"] is False}
        if len(jobs) != 1 or jobs[0]["conclusion"] != "success":
            missing.append(f"{donor}: no successful job at run {run_id}")
        elif f"donor-{donor}" not in names or "base-workspace" not in names:
            missing.append(f"{donor}: missing checked donor or base artifact at run {run_id}")
    if missing:
        raise ValueError("\n".join(missing))
    rows = [
        "          # Reuse checked donors; the prior path compares checker olean manifests."
    ]
    rows += [
        f"          - {{donor: {d}, src: prior, run: '{i}'}}" for d, i in billing.items()
    ]
    return source[:match.start(2)] + "\n".join(rows) + "\n" + source[match.end(2):]


if __name__ == "__main__":
    try:
        print(plan(Path(sys.argv[1]).read_text(), json.loads(Path(sys.argv[2]).read_text())),
              end="")
    except (ValueError, KeyError) as e:
        sys.exit(str(e))
