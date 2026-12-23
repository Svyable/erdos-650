#!/usr/bin/env python3
"""Guard the f3 package-prep invariants.

Positive: PACKAGE.md / formalization-f3.yaml carry the exact label,
theorem, run ids, archive hash, and license scope; Apache text present.
Falsifier controls: a repo-wide LICENSE must not exist (it would
misstate rights in the unlicensed ported Solution/Port.lean), and the
draft yaml must keep its not-submitted / replay-outstanding markers.
"""
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
HERE = pathlib.Path(__file__).resolve().parent


def require(cond, msg):
    if not cond:
        print(f"FAIL: {msg}")
        sys.exit(1)


def main():
    pkg = (HERE / "PACKAGE.md").read_text()
    yml = (HERE / "formalization-f3.yaml").read_text()
    lic = (HERE / "LICENSE-APACHE-2.0.txt").read_text()
    for needle in [
        "KernelClosure.first_failure",
        "IsLeast {m : ℕ | Erdos650Three.f3 m < m} 17",
        "50579422593",
        "caf09f498aa64d0898024d64288ad08e7db34532cce5e9e9e36c4b1d5d21227f",
        "archival replay",
        "not submitted",
        "Solution/Port.lean",
    ]:
        require(needle in pkg, f"PACKAGE.md missing {needle!r}")
    for needle in ["DRAFT — not submitted", "open-3N", "Apache-2.0",
                   "replay"]:
        require(needle in yml, f"formalization-f3.yaml missing {needle!r}")
    require("Apache License" in lic and "Version 2.0" in lic,
            "Apache-2.0 text missing")
    # Falsifier: no repo-wide LICENSE while the port is unlicensed.
    require(not (ROOT / "LICENSE").exists(),
            "repo-wide LICENSE exists; port licensing unresolved")
    require(not (ROOT / "LICENSE.md").exists(),
            "repo-wide LICENSE.md exists; port licensing unresolved")
    print("PACKAGE_CHECK_PASS")


if __name__ == "__main__":
    main()
