#!/usr/bin/env python3
"""Prepare #650 donor artifact reuse after the exact donor runs finish.

Usage: python3 stage-final.py WORKFLOW RUNS.json \
    > PLANNED-WORKFLOW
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
CHECKPOINT = 50574422666
HEADS = {
    PRIMARY: "87245268976c52077e8955362088b1c0291a4535",
    CHECKPOINT: "23b32dd3d6da025f857524a62c9fdab9683e0282",
    50519827489: "09148564ffbc92d9937b67dc79f11c7d9397c493",
    50521732564: "3d1e068360841d082682ab50e5bd5db04aa5a11c",
}
GATHER_RUNS = {
    "P15_4_11_0": CHECKPOINT,
    "P15_4_11_1": 50521732564,
    "P15_4_12_1": 50519827489,
}
BASE_DONORS = frozenset((
    "P15_2_10_0",
    "P15_2_11_0",
    "P15_2_12_0",
    "P15_2_13_0",
    "P15_3_13_1",
    "P15_3_9_0",
    "P15_4_8_0",
    "P15_5_9_1",
    "P15_6_9_0",
    "P15_4_9_0",
    "P15_6_11_1",
    "P15_4_9_1",
    "P15_5_9_0",
    "P15_6_10_1",
    "P15_4_13_1",
    "P15_5_13_1",
    "P15_3_12_0",
    "P15_6_12_1",
    "P15_5_10_0",
    "P15_5_11_1",
    "P15_4_11_0",
    "P15_3_10_0",
    "P15_3_11_0",
    "P15_4_10_0",
))
MATRIX = re.compile(
    r"(?ms)(^  donor:\n.*?^        include:\n)(.*?)(^    env:\n)"
)
DONOR_ROW = re.compile(r"(?m)^          - \{donor: (P15_\d+_\d+_[01]),")


def checked_job(run, name):
    jobs = [j for j in run["jobs"] if j["name"] == name]
    return (
        len(jobs) == 1
        and jobs[0]["conclusion"] == "success"
        and jobs[0]["run_id"] == run["id"]
        and jobs[0]["head_sha"] == run["head_sha"]
    )


def checked_artifact(run, name):
    artifacts = [a for a in run["artifacts"] if a["name"] == name]
    if len(artifacts) != 1:
        return False
    artifact = artifacts[0]
    origin = artifact.get("workflow_run") or {}
    return (
        artifact["expired"] is False
        and artifact["size_in_bytes"] > 0
        and origin.get("id") == run["id"]
        and origin.get("head_sha") == run["head_sha"]
    )


def expected_job(donor, run_id):
    # Checkpoint production emits a donor only after the final Root/All audit.
    # A successful individual Q checkpoint must never stand in for this job.
    if run_id == CHECKPOINT:
        return "final"
    prefix = "Donor" if run_id == PRIMARY else "Gather"
    return f"{prefix} {donor}"


def plan(source, inputs):
    runs = {row["id"]: row for row in inputs}
    if len(inputs) != len(HEADS) or {i: r["head_sha"] for i, r in runs.items()} != HEADS:
        raise ValueError("the exact pinned Actions run heads are required")
    matches = list(MATRIX.finditer(source))
    if len(matches) != 1:
        raise ValueError("expected exactly one donor matrix")
    match = matches[0]
    old = DONOR_ROW.findall(match[2])
    if len(old) != len(BASE_DONORS) or set(old) != BASE_DONORS:
        raise ValueError("unexpected existing donor set; do not overwrite newer assembly")
    billing = {**dict.fromkeys(old, PRIMARY), **GATHER_RUNS}
    missing = []
    for donor, run_id in billing.items():
        run = runs[run_id]
        if not checked_job(run, expected_job(donor, run_id)):
            missing.append(f"{donor}: no exact successful job at run {run_id}")
        elif not all(checked_artifact(run, name) for name in
                     (f"donor-{donor}", "base-workspace")):
            missing.append(f"{donor}: no unique matching donor and base artifacts at run {run_id}")
    if not checked_job(runs[PRIMARY], "lower") or not all(
        checked_artifact(runs[PRIMARY], name) for name in ("lower-workspace", "base-workspace")
    ):
        missing.append("missing unique checked lower-workspace or base artifact")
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
    args = parser.parse_args()
    try:
        print(plan(args.workflow.read_text(), json.loads(args.runs.read_text())), end="")
    except (ValueError, KeyError) as e:
        sys.exit(str(e))
