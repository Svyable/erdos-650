"""Restore pinned open-3N inputs from the preserved artifacts.

Each entry in inputs.json names a preserved wrapper artifact
(preserved-50578012427-*, expires 2027-03-22) containing PROVENANCE.txt,
optionally SHA256SUMS, and one inner zip.  The inner zip is verified
against the pinned sha256 in inputs.json before anything is unpacked;
when the wrapper carries SHA256SUMS it must agree with that pin, and
PROVENANCE.txt must name source run 50578012427.  The original
assembly-run artifact id/sha256 are kept in inputs.json for provenance
only: the preserved inner zips are byte-different containers of the
same file contents (verified 2026-12-23 on close-sixteen-sources,
donor-P15_6_9_0, donor-P15_5_9_1), so the pin moved to the inner zip
rather than being dropped.
"""
from pathlib import Path
import hashlib
import io
import json
import subprocess
import sys
import zipfile

SOURCE_RUN = "50578012427"


def fail(message):
    raise ValueError(message)


def main():
    work = Path(sys.argv[1]).resolve()
    work.mkdir()
    inputs = json.loads(Path(__file__).with_name("inputs.json").read_text())
    if len(inputs) != 28:
        fail(f"expected 28 inputs, got {len(inputs)}")
    z = work.parent / "artifact.zip"
    inner_path = work.parent / "inner.zip"
    for item in inputs:
        print(item["artifact_name"], flush=True)
        with z.open("wb") as dst:
            subprocess.run(
                ["gh", "api",
                 f"repos/Svyable/erdos-650/actions/artifacts/{item['id']}/zip"],
                check=True, stdout=dst)
        with zipfile.ZipFile(z) as wrapper:
            names = wrapper.namelist()
            if item["inner"] not in names:
                fail(f"{item['name']}: inner {item['inner']} missing from {names}")
            if names.count("PROVENANCE.txt") != 1:
                fail(f"{item['name']}: missing or duplicate provenance")
            provenance = wrapper.read("PROVENANCE.txt").decode()
            source_fields = [line for line in provenance.splitlines()
                             if line.startswith("source_run=")]
            if source_fields != [f"source_run={SOURCE_RUN}"]:
                fail(f"{item['name']}: unexpected provenance {provenance!r}")
            if "SHA256SUMS" in names:
                sums = wrapper.read("SHA256SUMS").decode().strip()
                if sums != f"{item['sha256']}  {item['inner']}":
                    fail(f"{item['name']}: wrapper SHA256SUMS {sums!r} != pin")
            inner = wrapper.read(item["inner"])
        digest = hashlib.sha256(inner).hexdigest()
        if digest != item["sha256"]:
            fail(f"{item['name']}: inner sha256 {digest} != pin {item['sha256']}")
        inner_path.write_bytes(inner)
        if item["name"] == "close-sixteen-sources":
            with zipfile.ZipFile(io.BytesIO(inner)) as src:
                (work / "RankedRank15.lean").write_bytes(src.read("RankedRank15.lean"))
                for name in ["FirstFailure.lean", "FirstFailureSkeleton.lean"]:
                    if src.read(name) != (Path("research/f3-kernel-trees") / name).read_bytes():
                        fail(name)
        else:
            subprocess.run(
                ["bash", "-euo", "pipefail", "-c",
                 'unzip -p "$1" "*.tar.zst" | zstd -dc | tar -C "$2" -xf - '
                 '--exclude="*.lean" --exclude="*.log"',
                 "_", str(inner_path), str(work)], check=True)
        z.unlink()
        inner_path.unlink()
    donors = list(work.glob("P15_*/All.olean"))
    if len(donors) != 26:
        fail(f"expected 26 donor All.olean files, got {len(donors)}")
    print("RESTORE_PASS 28 preserved inputs, 26 donors")


if __name__ == "__main__":
    main()
