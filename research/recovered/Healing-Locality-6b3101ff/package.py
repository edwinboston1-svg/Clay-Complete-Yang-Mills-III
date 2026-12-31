from pathlib import Path
import subprocess as sp, hashlib, json, zipfile, re, difflib
work=Path(__file__).resolve().parent
root=Path.cwd().resolve().parents[1]
src=root/'LEAN/aperanton/Aperanton'
doc=next((root/'DOCS').glob('THE_CHANCE*HEALING*'))
note=root/'DOCS/III-Healing-Locality.md'
mods=['IndependentMarksAndConditionalComparison','LocalRepairsAndExteriorMarginals4D','CornerAverageReadsAndSupportedHealing4D','BufferedRepairTower4D']
changes=[doc,note]+[src/(name+'.lean') for name in mods]
base='a80cc304ac2e77608b411aab11e5dc38f9b56d63'
def git(*args):return sp.check_output(['git','-C',str(root),*args])
def sha(buf):return hashlib.sha256(buf).hexdigest()
first=git('show',base+':'+doc.relative_to(root).as_posix())
scratch=work/'replay'
scratch.mkdir(exist_ok=True)
import tempfile
staged=(work/'recursion-after-6b3101ff.md')
if not staged.exists():staged.write_bytes(doc.read_bytes())
assert b'LEMMA 2 (buffered)' in staged.read_bytes()
out=[];bufs={}
with tempfile.TemporaryDirectory(dir=scratch) as tmp:
    for f in changes:
        p=f.relative_to(root).as_posix()
        data=(staged if f==doc else f).read_bytes()
        assert b'\r' not in data and data.endswith(b'\n')
        if f==doc:
            old=first
            srcpath='a/'+p
            d=Path(tmp)/p;d.parent.mkdir(exist_ok=True,parents=True);d.write_bytes(old)
        else:
            old=b'';srcpath='/dev/null'
        bufs[p]=data
        out.append('diff --git a/'+p+' b/'+p+'\n')
        if f!=doc:out.append('new file mode 100644\n')
        out.extend(difflib.unified_diff(old.decode().splitlines(True),data.decode().splitlines(True),fromfile=srcpath,tofile='b/'+p))
    diff=''.join(out).encode('utf8')
    for opts in [['--check'],[]]:
        sp.run(['git','-c','core.autocrlf=false','apply','--whitespace=error',*opts,'-'],cwd=tmp,input=diff,check=True)
    for p,buf in bufs.items():assert (Path(tmp)/p).read_bytes()==buf, p
patch=work/'Healing-Locality-continuation.patch';patch.write_bytes(diff)
print('Replayed six-file patch with git apply --whitespace=error. All six outputs match byte for byte.')
checks=sp.check_output(['C:/Python314/python.exe','-I',str(work/'controls.py')])
(work/'controls.out').write_bytes(checks.replace(b'\r\n',b'\n'))
extras=['Conversation.md','Handoff.md','CheckAll.lean','controls.py','controls.out',patch.name,'Verification.md','original-axioms.log','axioms-final.log','BuildReport.txt','NegativeControl.lean','NegativeControl.out']
for k in extras:
    if (work/k).is_file():bufs[k]=(work/k).read_bytes()
for f in (work/'original').glob('III-Healing-Locality*'):bufs['original/'+f.name]=f.read_bytes()
bufs['SHA256SUMS']=(''.join(sha(data)+'  '+p+'\n' for p,data in sorted(bufs.items()))).encode()
archive=work/'Healing-Locality-recovery-and-continuation.zip'
with zipfile.ZipFile(archive,'w',zipfile.ZIP_DEFLATED) as z:
    for p,data in bufs.items():z.writestr(p,data)
with zipfile.ZipFile(archive) as z:
    assert z.testzip() is None and all(z.read(p)==b for p,b in bufs.items())
print('Zip CRC and contents ok',sha(archive.read_bytes()))
