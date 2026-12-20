"""Restore pinned inputs for the new kernel process."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys
import zipfile

work = Path(sys.argv[1]).resolve()
work.mkdir()
inputs = json.loads(Path(__file__).with_name('inputs.json').read_text())
assert len(inputs) == 28
z = work.parent / 'artifact.zip'
for item in inputs:
    print(item['name'], flush=True)
    with z.open('wb') as dst:
        subprocess.run(['gh','api',f"repos/Svyable/erdos-650/actions/artifacts/{item['id']}/zip"],
                       check=True, stdout=dst)
    with z.open('rb') as src:
        if hashlib.file_digest(src,'sha256').hexdigest() != item['sha256']:
            raise ValueError(item['name'])
    if item['name'] == 'close-sixteen-sources':
        with zipfile.ZipFile(z) as src:
            (work / 'RankedRank15.lean').write_bytes(src.read('RankedRank15.lean'))
            for name in ['FirstFailure.lean','FirstFailureSkeleton.lean']:
                if src.read(name) != (Path('research/f3-kernel-trees') / name).read_bytes():
                    raise ValueError(name)
    else:
        subprocess.run(['bash','-euo','pipefail','-c',
                        'unzip -p "$1" "*.tar.zst" | zstd -dc | tar -C "$2" -xf - --exclude="*.lean" --exclude="*.log"',
                        '_',str(z),str(work)],check=True)
    z.unlink()
assert len(list(work.glob('P15_*/All.olean'))) == 26
