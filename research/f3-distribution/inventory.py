"""Report source inventory and enforce every recovered module's digest."""
import hashlib
import json
from pathlib import Path
import sys
import tarfile

archive = tarfile.open(fileobj=sys.stdin.buffer, mode='r|')
measured = {}
nbytes = 0
missing = 0
long_files = []
manifest = {}
order = []
for m in archive:
    if not m.isfile():
        continue
    name = str(Path(m.name))
    with archive.extractfile(m) as f:
        if name == "SHA256SUMS":
            for line in f:
                digest, src = line.decode().rstrip('\n').split("  ", 1)
                manifest[src] = digest
        elif name == "order.txt":
            order = f.read().decode().splitlines()
        elif name.endswith('.lean'):
            if name in measured or Path(name).is_absolute() or '..' in Path(name).parts:
                raise ValueError(name)
            b = f.read()
            measured[name] = hashlib.sha256(b).hexdigest()
            nbytes += len(b)
            if not b.lstrip().startswith(b'module'):
                missing += 1
            lines = b.count(b'\n') + int(bool(b) and not b.endswith(b'\n'))
            if lines > 10000:
                long_files.append([name, lines])
if (measured != manifest or len(order) != 22757 or set(order) != set(manifest)
        or order[-1] != 'FirstFailure.lean'):
    raise ValueError("inconsistent source closure")
print(json.dumps(dict(modules=len(order), bytes=nbytes, above_500_MiB=nbytes > 500*2**20,
                      files_without_initial_module_token=missing,
                      over_line_cap=long_files),indent=2))
