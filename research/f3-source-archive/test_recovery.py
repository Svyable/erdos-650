"""Recovery test for collect.py on preserved-wrapper inputs.

Positive: 28 synthetic preserved wrappers (26 donors + lower-workspace
+ close-sixteen-sources) yield the 32-source closure, binaries and
disconnected controls excluded, SHA256SUMS verifies.
Falsifiers (each must be rejected): altered inner digest pin, wrapper
missing its inner zip, missing or misleading PROVENANCE.txt, wrong or
conflicting source run,
wrapper SHA256SUMS disagreeing with the pin.
Boundary: exactly the 28-input / 26-donor shape collect.py requires.
Checks raise explicitly so they survive python3 -O.
"""
from pathlib import Path
import subprocess, hashlib, tarfile, zipfile, io, json, tempfile, os


def check(cond, msg):
    if not cond:
        raise SystemExit("FAIL " + msg)


with tempfile.TemporaryDirectory() as t:
    p = Path(t)
    (p / 'collect.py').write_bytes(Path("collect.py").read_bytes())
    os.chdir(t)
    Path('README.md').write_text('test')
    Path('gh').write_text('#!/bin/bash\ncat "$(basename "$(dirname "$2")")".zip\n')
    Path('gh').chmod(0o700)
    os.environ['PATH'] = t + ':' + os.environ['PATH']
    inputs = []

    def add(name, files, zstd=True):
        i = len(inputs)
        inner = io.BytesIO()
        with zipfile.ZipFile(inner, 'w') as z:
            if zstd:
                with tarfile.open('tmp.tar', 'w') as tar:
                    for k, v in files.items():
                        b = v.encode()
                        m = tarfile.TarInfo(k)
                        m.size = len(b)
                        tar.addfile(m, io.BytesIO(b))
                z.writestr('tmp.tar.zst',
                           subprocess.check_output(['zstd', '-qc', 'tmp.tar']))
            else:
                for k, v in files.items():
                    z.writestr(k, v)
        inner_bytes = inner.getvalue()
        digest = hashlib.sha256(inner_bytes).hexdigest()
        with zipfile.ZipFile(str(i) + '.zip', 'w') as w:
            w.writestr(name + '.zip', inner_bytes)
            w.writestr('PROVENANCE.txt', 'source_run=50578012427\n')
            w.writestr('SHA256SUMS', digest + '  ' + name + '.zip\n')
        inputs.append(dict(name=name, id=i, inner=name + '.zip',
                           artifact_name='preserved-50578012427-' + name,
                           sha256=digest))

    for i in range(26):
        add('donor-P' + str(i),
            {'P' + str(i) + '/All.lean': 'import KernelBridge\n',
             'ignore.olean': 'untrusted'})
    add('lower-workspace',
        {'./Closure.lean': 'import KernelBridge\n',
         'KernelBridge.lean': 'import PinnedDefinitions\n',
         'PinnedDefinitions.lean': 'public import Mathlib.Data.Nat.Basic\n',
         'Neg.lean': 'import Missing\n'})
    add('close-sixteen-sources',
        {'FirstFailure.lean': 'import RankedRank15\nimport FirstFailureSkeleton\n',
         'RankedRank15.lean': ''.join('import P%d.All\n' % i for i in range(26)),
         'FirstFailureSkeleton.lean': 'import Closure\n'}, False)
    check(len(inputs) == 28, 'boundary: 28 synthetic inputs')
    Path('inputs.json').write_text(json.dumps(inputs))
    subprocess.run(['python3', '-I', 'collect.py'], check=True,
                   stdout=subprocess.DEVNULL)
    subprocess.run(['tar', '-xf', 'FirstFailure.tar.zst'], check=True)
    subprocess.run(['sha256sum', '-c', 'SHA256SUMS'], check=True,
                   stdout=subprocess.DEVNULL)
    check(len(Path('order.txt').read_text().splitlines()) == 32,
          'positive: 32 sources ordered')
    check(not Path('Neg.lean').exists(), 'disconnected control excluded')
    check(not Path('ignore.olean').exists(), 'binary excluded')

    def rejected(mutated_inputs, needle, label, wrapper=None):
        saved = Path('0.zip').read_bytes()
        if wrapper is not None:
            Path('0.zip').write_bytes(wrapper)
        Path('inputs.json').write_text(json.dumps(mutated_inputs))
        err = subprocess.run(['python3', '-I', 'collect.py'],
                             capture_output=True).stderr
        Path('0.zip').write_bytes(saved)
        check(needle in err, 'falsifier rejected: ' + label)
        print('falsifier rejected:', label)

    def rewrap(provenance, sums):
        buf = io.BytesIO()
        with zipfile.ZipFile('0.zip') as orig:
            inner_bytes = orig.read(inputs[0]['inner'])
        with zipfile.ZipFile(buf, 'w') as w:
            w.writestr(inputs[0]['inner'], inner_bytes)
            if provenance is not None:
                w.writestr('PROVENANCE.txt', provenance)
            w.writestr('SHA256SUMS', sums)
        return buf.getvalue()


    # Altered pin is caught by the wrapper SHA256SUMS agreement check;
    # with wrapper sums rewritten to the bad pin, the inner digest
    # check itself must catch it.
    bad = json.loads(json.dumps(inputs)); bad[0]['sha256'] = '0' * 64
    rejected(bad, b'wrapper SHA256SUMS mismatch', 'altered inner digest pin')
    rejected(bad, b'digest mismatch', 'altered pin with matching wrapper sums',
             wrapper=rewrap('source_run=50578012427\n',
                            '0' * 64 + '  ' + inputs[0]['inner'] + '\n'))
    bad = json.loads(json.dumps(inputs)); bad[0]['inner'] = 'absent.zip'
    rejected(bad, b'inner missing', 'wrapper missing inner zip')

    rejected(inputs, b'unexpected provenance', 'wrong source run',
             wrapper=rewrap('source_run=1\n',
                            inputs[0]['sha256'] + '  ' + inputs[0]['inner'] + '\n'))
    good_sums = inputs[0]['sha256'] + '  ' + inputs[0]['inner'] + '\n'
    rejected(inputs, b'missing or duplicate provenance', 'missing provenance',
             wrapper=rewrap(None, good_sums))
    rejected(inputs, b'unexpected provenance', 'misleading source-run field',
             wrapper=rewrap('not_source_run=50578012427\n', good_sums))
    rejected(inputs, b'unexpected provenance', 'conflicting source-run fields',
             wrapper=rewrap('source_run=50578012427\nsource_run=1\n', good_sums))
    rejected(inputs, b'wrapper SHA256SUMS mismatch', 'wrapper sums != pin',
             wrapper=rewrap('source_run=50578012427\n',
                            '0' * 64 + '  ' + inputs[0]['inner'] + '\n'))
    print('32 sources ordered, binaries and disconnected controls excluded, '
          'preserved wrappers unwrapped, inner digests verified, '
          '8 falsifiers rejected')
