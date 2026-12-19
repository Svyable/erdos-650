#!/usr/bin/env python3
"""Prepare #650 donor artifact reuse after the exact donor runs finish.

Usage: python3 stage-final.py WORKFLOW RUNS.json \
    [--long-run ID --long-head SHA] > PLANNED-WORKFLOW
RUNS.json is an array of the run id, head_sha, jobs and artifacts from
GitHub Actions. This is a preflight only. CI must still compare the
checker manifests, build both theorem endpoints and audit their axioms.
"""
import argparse
import json
import re
import sys
from pathlib import Path

PRIMARY = 50473852490
SECONDARY = 50491921441
HEADS = {
    PRIMARY: "87245268976c52077e8955362088b1c0291a4535",
    SECONDARY: "1164dd39f7a313989f8178c877e8c8fb723aff2c",
}
EXTRA = ("P15_4_11_1", "P15_4_12_1")
LONG = "P15_4_11_0"
MATRIX = re.compile(
    r"(?ms)(^  donor:\n.*?^        include:\n)(.*?)(^    env:\n)"
)
DONOR_ROW = re.compile(r"(?m)^          - \{donor: (P15_\d+_\d+_[01]),")


def plan(source, inputs, long_run=None, long_head=None):
    heads = dict(HEADS)
    if long_run is not None or long_head is not None:
        if type(long_run) is not int or long_run <= 0 or long_run in heads or not re.fullmatch(r"[0-9a-f]{40}", long_head or ""):
            raise ValueError("long donor requires a separate exact run ID and full head SHA")
        heads[long_run] = long_head
    runs = {row["id"]: row for row in inputs}
    if len(inputs) != len(heads) or {i: r["head_sha"] for i, r in runs.items()} != heads:
        raise ValueError("the exact pinned Actions run heads are required")
    matches = list(MATRIX.finditer(source))
    if len(matches) != 1:
        raise ValueError("expected exactly one donor matrix")
    match = matches[0]
    old = DONOR_ROW.findall(match[2])
    if len(old) != 24 or len(set(old)) != 24 or set(old).intersection(EXTRA):
        raise ValueError("unexpected existing donor set; do not overwrite newer assembly")
    if LONG not in old:
        raise ValueError("the exact existing long-donor row is required")
    billing = {**dict.fromkeys(old, PRIMARY), **dict.fromkeys(EXTRA, SECONDARY)}
    billing[LONG] = long_run
    missing = []
    for donor, run_id in billing.items():
        if run_id is None:
            missing.append(f"{donor}: no exact long-donor gather run supplied")
            continue
        run = runs[run_id]
        prefix = "Donor" if run_id == PRIMARY else "Gather"
        jobs = [j for j in run["jobs"] if j["name"] == f"{prefix} {donor}"]
        names = {a["name"] for a in run["artifacts"] if a["expired"] is False}
        if len(jobs) != 1 or jobs[0]["conclusion"] != "success":
            missing.append(f"{donor}: no successful job at run {run_id}")
        elif f"donor-{donor}" not in names or "base-workspace" not in names:
            missing.append(f"{donor}: missing checked donor or base artifact at run {run_id}")
    lower = [a for a in runs[PRIMARY]["artifacts"]
             if a["name"] == "lower-workspace" and a["expired"] is False]
    lower_jobs = [j for j in runs[PRIMARY]["jobs"] if j["name"] == "lower"]
    if len(lower) != 1 or len(lower_jobs) != 1 or lower_jobs[0]["conclusion"] != "success":
        missing.append("missing unique checked lower-workspace artifact")
    if missing:
        raise ValueError("\n".join(missing))
    rows = [
        "          # Reuse checked donors; the prior path compares checker olean manifests."
    ]
    rows += [
        f"          - {{donor: {d}, src: prior, run: '{i}'}}" for d, i in billing.items()
    ]
    staged = source[:match.start(2)] + "\n".join(rows) + "\n" + source[match.end(2):]
    staged, substitutions = re.subn(r"(?m)^  LOWER_RUN: '\d+'$", f"  LOWER_RUN: '{PRIMARY}'", staged)
    if substitutions != 1:
        raise ValueError("expected exactly one pinned lower-workspace run")
    return staged


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("workflow", type=Path)
    parser.add_argument("runs", type=Path)
    parser.add_argument("--long-run", type=int)
    parser.add_argument("--long-head")
    args = parser.parse_args()
    try:
        print(plan(args.workflow.read_text(), json.loads(args.runs.read_text()),
                   args.long_run, args.long_head), end="")
    except (ValueError, KeyError) as e:
        sys.exit(str(e))
