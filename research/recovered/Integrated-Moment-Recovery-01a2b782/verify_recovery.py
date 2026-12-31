"""Verify preserved handoffs without applying anything to the user's repository."""
from pathlib import Path
import hashlib, subprocess, tempfile, zipfile, re
here=Path(__file__).resolve().parent
src=here/'originals'
for archive,name,prev,expected in [
    ('WilsonChecks','WilsonProjectedHeads','newbase','304444803dbc0091c5af6d8208565789972279be'),
    ('WilsonSignedShellChecks','WilsonSignedShell','ring-base','65d4ca08acaf8b5dbdd671bdc612523d2fcabb50'),
    ('WilsonClosingChecks','WilsonClosingMoments','closing-base','ada4d6bf04ca40bec2970da93121464d8a5f8447')]:
    with zipfile.ZipFile(src/('III-'+archive+'.zip')) as z, tempfile.TemporaryDirectory(prefix='imp-rescan-') as d:
        assert z.testzip() is None
        manifest=z.read('SHA256SUMS').decode().splitlines()
        names=[]
        for l in manifest:
            h,n=l.split(maxsplit=1)
            n=n.removeprefix('*').removeprefix('./')
            assert hashlib.sha256(z.read(n)).hexdigest()==h
            names.append(n)
        assert set(names)==set(z.namelist())-{'SHA256SUMS'} and len(set(names))==len(names)
        b=z.read('work/'+prev)
        blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
        assert blob==expected
        index=Path(d)/'LEAN/aperanton/Aperanton.lean'
        index.parent.mkdir(parents=True)
        index.write_bytes(b)
        patch=src/('III-'+name+'.patch')
        text=patch.read_text(encoding='utf-8')
        paths=re.findall(r'^\+\+\+ b/(.+)$',text,re.M)
        assert paths and all(re.fullmatch(r'(DOCS|LEAN/aperanton)/[a-zA-Z0-9_./-]+',p) and '..' not in p for p in paths)
        def apply(*flags):
            subprocess.run(['git','-c','core.autocrlf=false','apply','--whitespace=nowarn',*flags,str(patch)],cwd=d,check=True)
        apply('--check')
        apply()
        for rel in paths:
            assert (Path(d)/rel).read_bytes()==z.read('III/'+rel),rel
        roots=lambda data:[s for s in data.splitlines() if s.startswith(b'import ')]
        old=roots(b)
        new=roots(index.read_bytes())
        assert new[:len(old)]==old
        apply('--reverse','--check')
        apply('--reverse')
        assert index.read_bytes()==b and all(not (Path(d)/p).exists() for p in paths if p!='LEAN/aperanton/Aperanton.lean')
        ax=[]
        for p in paths:
            if '/Axioms_' in p and p.endswith('.out'):
                ax.extend(re.findall(r'depends on axioms:\s*\[([^\]]+)\]',z.read('III/'+p).decode()))
            if '/Aperanton/' in p and p.endswith('.lean'):
                assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',z.read('III/'+p).decode())
        for item in ax:
            assert set(a.strip() for a in item.split(','))<={'Classical.choice','propext','Quot.sound'}
        assert len(ax)=={'newbase':10,'ring-base':15,'closing-base':22}[prev]
        print(archive, 'manifest',len(names),'blob',blob,'imports',len(old),'to',len(new),'archive axiom lists',len(ax),'forward, byte comparison and reverse OK',len(paths),'paths')
print('Archive checks only. No Lean compilation or live repository writes.')
