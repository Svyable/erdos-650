#!/usr/bin/env python3
"""Plan and collect independent Q modules for the pinned 16-label replay."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil

RUNNERS = 12
CHECKPOINTS = 3
BATCHES = 512  # This branch is the bounded pilot, never a donor build.

def digest(path):
    if not path.is_file() or path.is_symlink():
        raise ValueError(f"missing or invalid regular file: {path}")
    return sha256(path.read_bytes()).hexdigest()

def modules(lines, donor):
    if not re.fullmatch(r"P15_[0-9]+_[0-9]+_[01]", donor):
        raise ValueError("invalid donor")
    if len(lines) != len(set(lines)) or not all(
        re.fullmatch(donor + r"/(?:TableData|TableRows[0-9]+|FamilyData|FamRows[0-9]+|Base|Subs|Q[0-9]+|Root|All)", x)
        for x in lines
    ):
        raise ValueError("invalid or duplicate modules")
    if any(f"{donor}/{x}" not in lines for x in ("Base", "Subs", "Root", "All")):
        raise ValueError("incomplete module list")
    return [x for x in lines if re.fullmatch(donor + r"/Q[0-9]+", x)]

def groups(qs):
    return [qs[i::BATCHES] for i in range(BATCHES)]

def plan(work, donor, raw):
    profile = work / donor
    mods = (profile / "modules.txt").read_text().splitlines()
    qs = modules(mods, donor)
    for q in qs:
        imports = re.findall(r"^import\s+(.+)$", (work / f"{q}.lean").read_text(), re.M)
        if imports != [donor + ".Subs"]:
            raise ValueError(f"{q} is not independent: {imports}")
    root_imports = re.findall(r"^import\s+(.+)$", (profile / "Root.lean").read_text(), re.M)
    if root_imports != [donor + ".Subs"]:
        raise ValueError("Root is not independent")
    all_imports = re.findall(r"^import\s+(.+)$", (profile / "All.lean").read_text(), re.M)
    if len(all_imports) != len(qs) + 2 or set(all_imports) != {
        "TreeSound", donor + ".Root", *(x.replace("/", ".") for x in qs),
    }:
        raise ValueError("All imports do not match the full Q list")
    files = {"raw": digest(raw), f"{donor}/modules.txt": digest(profile / "modules.txt")}
    for file in sorted(work.rglob("*")):
        if file.suffix == ".lean" or file.name.endswith((".olean", ".olean.private", ".olean.server")):
            files[file.relative_to(work).as_posix()] = digest(file)
    return {"donor": donor, "batches": groups(qs), "inputs": files}

def required(plan, batch):
    return {f"{x}.{ext}" for x in plan["batches"][batch] for ext in ("olean", "log")}

def verify_receipt(path, plan, pin, batch):
    receipt = json.loads((path / "receipt.json").read_text())
    if receipt.get("plan") != pin or receipt.get("batch") != batch:
        raise ValueError(f"wrong plan or batch: {path}")
    files = receipt["files"]
    need = required(plan, batch)
    optional = {x + ext for x in need if x.endswith(".olean") for ext in (".private", ".server")}
    if not need <= set(files) <= need | optional:
        raise ValueError(f"missing or unexpected shard files: {path}")
    for rel, h in files.items():
        if digest(path / rel) != h:
            raise ValueError(f"changed shard file: {path / rel}")
    return sorted(files)

def main():
    p = argparse.ArgumentParser()
    p.add_argument("mode", choices=("plan", "list", "pack", "join", "verify", "verify-piece"))
    p.add_argument("work", type=Path)
    p.add_argument("donor")
    p.add_argument("raw", type=Path)
    p.add_argument("--shards", type=Path)
    p.add_argument("--batch", type=int, choices=range(BATCHES))
    args = p.parse_args()
    plan_path = args.work / "fanout.json"
    if args.mode == "plan":
        if plan_path.exists():
            raise ValueError("refusing to overwrite an existing plan")
        plan_path.write_text(json.dumps(plan(args.work, args.donor, args.raw), sort_keys=True) + "\n")
        return

    manifest = json.loads(plan_path.read_text())
    pin = digest(plan_path)
    if manifest["donor"] != args.donor or digest(args.raw) != manifest["inputs"]["raw"]:
        raise ValueError("donor/raw tree mismatch")
    if len(manifest["batches"]) != BATCHES:
        raise ValueError("unexpected batch count")
    for file, h in manifest["inputs"].items():
        if file != "raw" and digest(args.work / file) != h:
            raise ValueError(f"changed common input: {file}")
    qs = modules((args.work / args.donor / "modules.txt").read_text().splitlines(), args.donor)
    if manifest["batches"] != groups(qs):
        raise ValueError("plan does not cover the exact Q list")
    if args.mode == "verify":
        return
    if args.mode == "list":
        print("\n".join(manifest["batches"][args.batch]))
        return
    if args.mode == "verify-piece":
        verify_receipt(args.shards, manifest, pin, args.batch)
        return
    if args.mode == "pack":
        args.shards.mkdir()
        out = args.shards / args.donor
        out.mkdir()
        files = {}
        need = required(manifest, args.batch)
        extra = {x + ext for x in need if x.endswith(".olean") for ext in (".private", ".server")
                 if (args.work / (x + ext)).exists()}
        for rel in sorted(need | extra):
            files[rel] = digest(args.work / rel)
            shutil.copyfile(args.work / rel, args.shards / rel)
        receipt = {"plan": pin, "batch": args.batch, "files": files}
        (args.shards / "receipt.json").write_text(json.dumps(receipt, sort_keys=True) + "\n")
        return

    # Validate every receipt and every file before admitting any outputs.
    paths = [args.shards / f"q-batch-{i}" for i in range(BATCHES)]
    files = [verify_receipt(path, manifest, pin, i) for i, path in enumerate(paths)]
    for path, rels in zip(paths, files):
        for rel in rels:
            out = args.work / rel
            if out.exists():
                raise ValueError(f"refusing to overwrite staged output: {out}")
            shutil.copyfile(path / rel, out)

if __name__ == "__main__":
    main()
