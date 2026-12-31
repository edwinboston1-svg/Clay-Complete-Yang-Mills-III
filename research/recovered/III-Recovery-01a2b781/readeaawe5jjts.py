from pathlib import Path
import zipfile,hashlib,subprocess
d=Path(__file__).parent
subprocess.run([r'C:\Program Files\Git\bin\bash.exe','-n',str(d/'check-lean.sh')],check=True)
names=['README.md','Continuity.md','Ordered-annulus.md','Shared-conversation.txt','III-Where-We-Came-Closest.md','III-Disjoint-Wilson-Loops.md','III-Reproduction-Kit.zip','roots-2915-2916.zip','III-sources.zip','commits.txt','root-audit.txt','audit_roots.py','check_order.py','order-checks.txt','OrderedWilsonAnnulusCalibration4D.lean','check-lean.sh','lean-slot.log','rootcheck.head.lean','rootcheck.head.out']
files=[d/a for a in names]+sorted(d.glob('*.rerun'))+[p for k in ('III-Reproduction-Kit','beb73b') for p in sorted((d/k).rglob('*')) if p.is_file() and '__pycache__' not in p.parts]
manifest=''.join(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(d).as_posix()+'\n' for p in files)
(d/'SHA256SUMS').write_text(manifest,encoding='utf8',newline='\n')
target=d/'Reviewing-III-Recovery.zip'
with zipfile.ZipFile(target,'w',compression=zipfile.ZIP_DEFLATED) as z:
 for p in files+[d/'SHA256SUMS']:z.write(p,p.relative_to(d).as_posix())
with zipfile.ZipFile(target) as z:
 assert z.testzip() is None
 for line in z.read('SHA256SUMS').decode().splitlines():
  h,filename=line.split('  ',1);assert hashlib.sha256(z.read(filename)).hexdigest()==h
 print(len(z.infolist()),target.stat().st_size,hashlib.sha256(target.read_bytes()).hexdigest())
print([p.name for p in (d/'beb73b'/'EXPORT'/'dioskouroi').iterdir()])