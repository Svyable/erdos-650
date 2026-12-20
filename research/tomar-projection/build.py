"""Replay only the transitive local modules needed by the width and Tomar endpoints."""
from pathlib import Path
import os
import re
import subprocess
import sys

base, src, out = map(Path, sys.argv[1:])
seen = set()
env = dict(os.environ)
env["LEAN_PATH"] = os.pathsep.join((str(out), env["LEAN_PATH"]))

def build(module):
    if module in seen:
        return
    seen.add(module)
    path = next((root / f"{module}.lean" for root in (src, base)
                 if (root / f"{module}.lean").is_file()), None)
    if path is None:
        return
    for names in re.findall(r"^(?:(?:public|private) )?import (.+)$", path.read_text(), re.M):
        for name in names.split():
            build(name)
    print(f"Building {module}", flush=True)
    subprocess.run(["lean", "-DwarningAsError=true", f"--root={path.parent}",
                    "-o", str(out / f"{module}.olean"), str(path)],
                   check=True, env=env)

build("TomarProjection")
