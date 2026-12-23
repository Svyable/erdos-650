"""Recover generated Lean sources, without trusting binaries from prior runs.

Inputs are the preserved wrapper artifacts (preserved-50578012427-*,
expires 2027-03-22), same pins as research/f3-fresh/inputs.json: each
wrapper contains PROVENANCE.txt, optionally SHA256SUMS, and one inner
zip.  The inner zip is verified against the pinned sha256 before any
source is read; wrapper SHA256SUMS must agree with that pin and
PROVENANCE.txt must name source run 50578012427.  The original
assembly-run artifact id/sha256 stay in inputs.json for provenance
only (the preserved inner zips are byte-different containers of the
same file contents; see research/f3-fresh/restore.py).  Only .lean
sources are read out of the inner zip / its .tar.zst payloads.
"""
import hashlib
import io
import json
import subprocess
import tarfile
import tempfile
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOURCE_RUN = "50578012427"
EXTERNAL = {"Mathlib", "Lean", "Init", "Std", "Batteries", "Qq", "Aesop"}
files = {}
deps = {}


def record(name, source, out):
    path = Path(name)
    if path.suffix != ".lean":
        return
    if path.is_absolute() or ".." in path.parts:
        raise ValueError(name)
    module = ".".join(path.with_suffix("").parts)
    target = out / path
    target.parent.mkdir(parents=True, exist_ok=True)
    digest = hashlib.sha256()
    imports = []
    with target.open("wb") as dst:
        for line in source:
            digest.update(line)
            dst.write(line)
            if line.startswith((b"import ", b"public import ")):
                imports.extend(line.decode().split("--")[0].split("import ", 1)[1].split())
    if module in files and files[module] != digest.hexdigest():
        raise ValueError("conflicting source " + module)
    files[module] = digest.hexdigest()
    deps[module] = imports


def order(root):
    result, active, seen = [], set(), set()

    def visit(m):
        if m in seen or m.split(".")[0] in EXTERNAL:
            return
        if m in active:
            raise ValueError("cycle " + m)
        active.add(m)
        for dep in deps[m]:
            visit(dep)
        active.remove(m)
        seen.add(m)
        result.append(m)
    visit(root)
    return result


def collect(item, out):
    with tempfile.TemporaryDirectory() as tmp:
        z = Path(tmp) / "input.zip"
        url = "repos/Svyable/erdos-650/actions/artifacts/{}/zip".format(item["id"])
        with z.open("wb") as dst:
            subprocess.run(["gh", "api", url], stdout=dst, check=True)
        with zipfile.ZipFile(z) as wrapper:
            names = wrapper.namelist()
            if item["inner"] not in names:
                raise ValueError(
                    "inner missing " + item["name"] + ": " + repr(names))
            if names.count("PROVENANCE.txt") != 1:
                raise ValueError("missing or duplicate provenance " + item["name"])
            provenance = wrapper.read("PROVENANCE.txt").decode()
            source_fields = [line for line in provenance.splitlines()
                             if line.startswith("source_run=")]
            if source_fields != ["source_run=" + SOURCE_RUN]:
                raise ValueError(
                    "unexpected provenance " + item["name"]
                    + ": " + repr(provenance))
            if "SHA256SUMS" in names:
                sums = wrapper.read("SHA256SUMS").decode().strip()
                if sums != item["sha256"] + "  " + item["inner"]:
                    raise ValueError(
                        "wrapper SHA256SUMS mismatch " + item["name"])
            inner = wrapper.read(item["inner"])
        if hashlib.sha256(inner).hexdigest() != item["sha256"]:
            raise ValueError("digest mismatch " + item["name"])
        with zipfile.ZipFile(io.BytesIO(inner)) as archive:
            for name in archive.namelist():
                if name.endswith(".lean"):
                    with archive.open(name) as src:
                        record(name, src, out)
                if not name.endswith(".tar.zst"):
                    continue
                with archive.open(name) as src, tempfile.TemporaryFile() as packed:
                    import shutil
                    shutil.copyfileobj(src, packed)
                    packed.seek(0)
                    with subprocess.Popen(["zstd", "-dc"], stdin=packed,
                                          stdout=subprocess.PIPE) as proc:
                        with tarfile.open(fileobj=proc.stdout, mode="r|") as tar:
                            for member in tar:
                                if member.isfile() and member.name.endswith(".lean"):
                                    with tar.extractfile(member) as source:
                                        record(member.name, source, out)
                        while proc.stdout.read(1048576):
                            pass
                        if proc.wait():
                            raise ValueError("bad zstd stream")


def main():
    import shutil
    manifest = ROOT / "inputs.json"
    inputs = json.loads(manifest.read_text())
    if len(inputs) != 28:
        raise ValueError("expected 28 inputs, got " + str(len(inputs)))
    donors = {a["name"][6:] + ".All" for a in inputs if a["name"].startswith("donor-")}
    if len(donors) != 26:
        raise ValueError("expected 26 donors")
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp)
        for item in inputs:
            print("Checking", item["name"], flush=True)
            collect(item, out)
        modules = order("FirstFailure")
        missing = (donors | {"RankedRank15", "FirstFailureSkeleton", "Closure",
                             "KernelBridge", "PinnedDefinitions"}) - set(modules)
        if missing:
            raise ValueError(sorted(missing))
        print("FirstFailure import closure:", len(modules), "modules, 26 donors")
        for m in files.keys() - set(modules):
            (out / (m.replace(".", "/") + ".lean")).unlink()
        shutil.copy(manifest, out)
        shutil.copy(ROOT / "README.md", out)
        (out / "order.txt").write_text("".join(m.replace(".", "/") + ".lean\n" for m in modules))
        (out / "SHA256SUMS").write_text("".join(
            files[m] + "  " + m.replace(".", "/") + ".lean\n" for m in sorted(modules)))
        subprocess.run(["tar", "--sort=name", "--mtime=@0", "--owner=0", "--group=0",
                        "-I", "zstd -T2 -5", "-cf", "FirstFailure.tar.zst", "-C", tmp, "."],
                       check=True)


if __name__ == "__main__":
    main()
