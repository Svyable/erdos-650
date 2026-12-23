from pathlib import Path
import subprocess,hashlib,tarfile,zipfile,io,json,tempfile,os
with tempfile.TemporaryDirectory() as t:
 p=Path(t)
 (p/'collect.py').write_bytes(Path("collect.py").read_bytes())
 os.chdir(t)
 Path('README.md').write_text('test')
 Path('gh').write_text('#!/bin/bash\ncat "$(basename "$(dirname "$2")")".zip\n')
 Path('gh').chmod(0o700)
 os.environ['PATH']=t+':'+os.environ['PATH']
 inputs=[]
 def add(name,files,zstd=True):
  i=len(inputs)
  with zipfile.ZipFile(str(i)+'.zip','w') as z:
   if zstd:
    with tarfile.open('tmp.tar','w') as tar:
     for k,v in files.items():
      b=v.encode()
      m=tarfile.TarInfo(k)
      m.size=len(b)
      tar.addfile(m,io.BytesIO(b))
    z.writestr('tmp.tar.zst',subprocess.check_output(['zstd','-qc','tmp.tar']))
   else:
    for k,v in files.items():z.writestr(k,v)
  inputs.append(dict(name=name,id=i,sha256=hashlib.sha256(Path(str(i)+'.zip').read_bytes()).hexdigest()))
 for i in range(26):add('donor-P'+str(i),{'P'+str(i)+'/All.lean':'import KernelBridge\n','ignore.olean':'untrusted'})
 add('lower-workspace',{'./Closure.lean':'import KernelBridge\n','KernelBridge.lean':'import PinnedDefinitions\n','PinnedDefinitions.lean':'public import Mathlib.Data.Nat.Basic\n','Neg.lean':'import Missing\n'})
 add('close-sixteen-sources',{'FirstFailure.lean':'import RankedRank15\nimport FirstFailureSkeleton\n','RankedRank15.lean':''.join('import P%d.All\n'%i for i in range(26)),'FirstFailureSkeleton.lean':'import Closure\n'},False)
 Path('inputs.json').write_text(json.dumps(inputs))
 subprocess.run(['python3','-I','collect.py'],check=True,stdout=subprocess.DEVNULL)
 subprocess.run(['tar','-xf','FirstFailure.tar.zst'],check=True)
 subprocess.run(['sha256sum','-c','SHA256SUMS'],check=True,stdout=subprocess.DEVNULL)
 assert len(Path('order.txt').read_text().splitlines())==32 and not Path('Neg.lean').exists() and not Path('ignore.olean').exists()
 inputs[0]['sha256']='0'*64
 Path('inputs.json').write_text(json.dumps(inputs))
 assert b'digest mismatch' in subprocess.run(['python3','-I','collect.py'],capture_output=True).stderr
 print('32 sources ordered, binaries and disconnected controls excluded, digests verified, altered digest rejected')
