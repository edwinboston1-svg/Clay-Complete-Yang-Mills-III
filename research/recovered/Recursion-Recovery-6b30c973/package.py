from pathlib import Path
import zipfile, hashlib, os
root=Path(__file__).resolve().parent
files=[root/n for n in ['README.md','verification.txt','inspect_archives.py','package.py']]
for sub in ['conversation','continuation','modules','reference','repository','originals']:
    files += [f for f in (root/sub).rglob('*') if f.is_file() and not f.is_symlink() and f.suffix != '.pending']
assert all(f.is_relative_to(root) for f in files)
manifest=root/'SHA256SUMS'
manifest.write_text(''.join(hashlib.sha256(f.read_bytes()).hexdigest()+'  '+f.relative_to(root).as_posix()+'\n' for f in sorted(files)),encoding='utf8',newline='\n')
out=root/'Wilson-Recursion-Recovery.zip'
tmp=root/'Wilson-Recursion-Recovery.next.zip'
with zipfile.ZipFile(tmp,'w',compression=zipfile.ZIP_DEFLATED) as z:
    for f in sorted(files+[manifest]):
        z.write(f,f.relative_to(root).as_posix())
with zipfile.ZipFile(tmp) as z:
    assert z.testzip() is None
    for line in z.read('SHA256SUMS').decode('utf8').splitlines():
        h,n=line.split('  ',1)
        assert hashlib.sha256(z.read(n)).hexdigest()==h
os.replace(tmp,out)
print('Verified manifest and CRC',len(files),'files',out.stat().st_size,hashlib.sha256(out.read_bytes()).hexdigest())
