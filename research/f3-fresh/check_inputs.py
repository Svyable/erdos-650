"""Validate research/f3-fresh/inputs.json (preserved-artifact pins).

Positive control: the committed inputs.json passes.
Falsifier controls (--self-test): a duplicated id, a dropped donor, a
non-preserved artifact name, and a malformed sha256 must each be
rejected.  Boundary: exactly 28 entries = 26 donors + lower-workspace
+ close-sixteen-sources; base-workspace is preserved but deliberately
not an input here.
"""
from pathlib import Path
import copy
import json
import re
import sys

PREFIX = "preserved-50578012427-"
EXPIRY = "2027-03-22T14:14:39Z"
SHA = re.compile(r"^[0-9a-f]{64}$")


def validate(inputs):
    errors = []
    if len(inputs) != 28:
        errors.append(f"expected 28 inputs, got {len(inputs)}")
    names = [item.get("name") for item in inputs]
    if len(set(names)) != len(names):
        errors.append("duplicate logical names")
    ids = [item.get("id") for item in inputs]
    if len(set(ids)) != len(ids):
        errors.append("duplicate artifact ids")
    donors = [n for n in names if isinstance(n, str) and n.startswith("donor-P15_")]
    if len(donors) != 26:
        errors.append(f"expected 26 donors, got {len(donors)}")
    for required in ("lower-workspace", "close-sixteen-sources"):
        if required not in names:
            errors.append(f"missing {required}")
    if "base-workspace" in names:
        errors.append("base-workspace must not be an input")
    for item in inputs:
        name = item.get("name")
        if item.get("artifact_name") != PREFIX + str(name):
            errors.append(f"{name}: artifact_name is not the preserved name")
        if item.get("inner") != f"{name}.zip":
            errors.append(f"{name}: inner zip name mismatch")
        if item.get("expires_at") != EXPIRY:
            errors.append(f"{name}: expires_at != {EXPIRY}")
        for field in ("sha256", "original_sha256"):
            if not SHA.match(str(item.get(field, ""))):
                errors.append(f"{name}: {field} is not a sha256 hex digest")
        if item.get("sha256") == item.get("original_sha256"):
            errors.append(f"{name}: inner pin must differ from original zip pin")
    return errors


def main():
    path = Path(__file__).with_name("inputs.json")
    inputs = json.loads(path.read_text())
    errors = validate(inputs)
    if errors:
        for error in errors:
            print("FAIL", error)
        return 1
    print("CHECK_INPUTS_PASS 28 preserved pins (26 donors + lower + close-sixteen)")
    if "--self-test" in sys.argv:
        mutations = []
        dup = copy.deepcopy(inputs); dup[1]["id"] = dup[0]["id"]; mutations.append(("duplicate id", dup))
        dropped = [i for i in copy.deepcopy(inputs) if i["name"] != "donor-P15_6_9_0"]
        mutations.append(("dropped donor", dropped))
        renamed = copy.deepcopy(inputs); renamed[0]["artifact_name"] = renamed[0]["name"]
        mutations.append(("non-preserved name", renamed))
        bad_sha = copy.deepcopy(inputs); bad_sha[0]["sha256"] = "0" * 63
        mutations.append(("malformed sha256", bad_sha))
        for label, mutated in mutations:
            if not validate(mutated):
                print("FAIL falsifier accepted:", label)
                return 1
            print("falsifier rejected:", label)
        print("CHECK_INPUTS_SELF_TEST_PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
