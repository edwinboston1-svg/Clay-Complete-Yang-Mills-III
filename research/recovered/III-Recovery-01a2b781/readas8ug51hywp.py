from pathlib import Path
import shutil,hashlib,zipfile
out=Path(__file__).parent
for name,size in [('III-Where-We-Came-Closest.md',36108),('III-Disjoint-Wilson-Loops.md',13310)]:
 a=Path.home()/'Downloads'/name
 assert len(a.read_text(encoding='utf8'))==size
 shutil.copyfile(a,out/name)
with zipfile.ZipFile(out/'Predecessor.zip','w',compression=zipfile.ZIP_DEFLATED) as z:
 for name in ['III-Where-We-Came-Closest.md','III-Disjoint-Wilson-Loops.md','III-Reproduction-Kit.zip','Shared-conversation.txt','roots-2915-2916.zip','commits.txt']:
  z.write(out/name,name)
with zipfile.ZipFile(out/'Predecessor.zip') as z:print(z.namelist(),z.testzip())
for f in (out/'III-Reproduction-Kit').glob('*.py'):
 print(f.name, [l for l in f.read_text(encoding='utf8').splitlines() if l.startswith(('from ','import ')) or any(k in l for k in ['open(','subprocess','exec(','eval(','os.','write_'])])
