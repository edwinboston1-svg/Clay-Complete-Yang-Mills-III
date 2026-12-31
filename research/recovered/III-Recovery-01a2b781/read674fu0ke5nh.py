from pathlib import Path
from zipfile import ZipFile
import hashlib,shutil
out=Path(__file__).parent
for f in [Path.home()/'Downloads'/'III-Reproduction-Kit.zip',out/'roots-2915-2916.zip']:
 with ZipFile(f) as z:
  print(f.name,len(z.infolist()),sum(i.file_size for i in z.infolist()),z.testzip())
  if f.parent!=out:
   print(z.namelist()[:62])
   shutil.copyfile(f,out/f.name)
   for name in z.namelist():
    if 'README' in name:print(z.read(name).decode()[:1350])
print([p.name for p in (Path.home()/'Downloads').glob('III-*') if 'Wilson' in p.name or 'Closest' in p.name])