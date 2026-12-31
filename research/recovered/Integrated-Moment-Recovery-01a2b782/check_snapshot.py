"""Run from the III git root to check a fixed import list and prepare a separate patch."""
from pathlib import Path
import hashlib, subprocess, difflib, tempfile, re, zipfile
out=Path(__file__).resolve().parent
snap=out/'snapshot'
base='dddda8d65aaadaa1052a399ab97504f51bcfffc4'
def read(*args):
    return subprocess.check_output(['git',*args])
def sha(b):
    return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def preserve(p,b):
    if p.exists():
        assert p.read_bytes()==b,p
    else:
        p.parent.mkdir(parents=True,exist_ok=True)
        p.write_bytes(b)
rel='LEAN/aperanton/Aperanton.lean'
old=read('show',base+':'+rel)
for path in sorted(snap.rglob('*')):
    if path.is_file() and (path.suffix in ('.md','.lean','.cert') or path.name=='lean-toolchain'):
        assert read('show',base+':'+path.relative_to(snap).as_posix())==path.read_bytes(),path
print('Pinned snapshot checked at',base,'index blob',sha(old))
imports=[s[7:] for s in old.decode().splitlines() if s.startswith('import ')]
records=[]
for name in ['DOCS/MASTER_LEDGER_OF_THE_PROOF_2026-12-27.md',
             'DOCS/MASTER_LEDGER_OF_THE_PROOF_2026-12-27_LEAN_STATEMENTS.md',
             'DOCS/EXCHANGE_ACROSS_A_CLEAN_LAYER_THROUGH_ALL_LEVELS_2026-12-27.md',
             'DOCS/THE_CENTRAL_FIELD_OF_THE_TWO_ELECTRIC_MAGNETIC_HEADS_2026-12-26.md',
             'DOCS/III-WILSON-LOCAL-CURVATURE-AND-PHYSICAL-TRANSFER-01A2B687.md',
             'DOCS/STATUS_OF_THE_DEPENDENCY_CHAIN_2026-12-26.md',
             'DOCS/WILSON_SIGNED_WARD_AND_STAPLE_ALIGNMENT_20261227_228D17_6F42.md',
             'DOCS/WILSON_SCHEDULE_TRANSFER_AND_STRESS_NORMALIZATION_20261227_01A2B685.md',
             'III_WilsonCube_FourInteriorIntegrationsAndGradedExchange_20261227_23797073A7F5.md',
             'III_WilsonCube_TwoGeneratorsAndTheSignedReturn_20261227_23797073A7F5.md']:
    preserve(snap/name,read('show',base+':'+name))
for id in [89,471,1501,1713,1862,1863,2489,2571,2768,2769,2901,2908,2918,2927]:
    target='LEAN/aperanton/'+imports[id-1].replace('.','/')+'.lean'
    raw=read('show',base+':'+target)
    preserve(snap/target,raw)
    records.append(str(id)+'\t'+sha(raw)+'\t'+target)
preserve(snap/'selected-roots.tsv',('ordinal\tgit_blob\tpath\n'+'\n'.join(records)+'\n').encode())
extra=[]
for ordinal in [293,372,391,461,1606,1690,2314,2565,2631,2850,2882,2907,2911,2912,2913,2920,2926]:
    path='LEAN/aperanton/'+imports[ordinal-1].replace('.','/')+'.lean'
    raw=read('show',base+':'+path)
    preserve(snap/path,raw)
    extra.append(str(ordinal)+'\t'+sha(raw)+'\t'+path)
preserve(snap/'other-roots.tsv',('ordinal\tgit_blob\tpath\n'+'\n'.join(extra)+'\n').encode())
commits=[]
for ref,blob,count in [
 ('5a71b6337304359cf8847c13491aab4b11eaa033','304444803dbc0091c5af6d8208565789972279be',2913),
 ('c46b3b85bd091c6070755359f3ba6c2245ba09e9','65d4ca08acaf8b5dbdd671bdc612523d2fcabb50',2916),
 ('f527b2be90d62fd254f1927b03c4af5c426dd7eb','ada4d6bf04ca40bec2970da93121464d8a5f8447',2917)]:
    content=read('show',ref+':'+rel)
    assert sha(content)==blob and content.count(b'import ')==count
    print('Verified historical import base',ref,blob,count)
    commits.append(ref)
commits+=['1a78ec9b09','c51d0165f8']
preserve(snap/'historical-bases-and-end-theorems.txt',read('show','-s','--format=fuller',*commits))
src=out/'originals'
newpatch=out/'ClosingMoments-on-dddda8d65a.patch'
orig=(src/'III-WilsonClosingMoments.patch').read_bytes()
paths=re.findall(r'^\+\+\+ b/(.+)$',orig.decode(),re.M)
assert len(paths)==14 and rel in paths
others=[s for s in paths if s!=rel]
assert all(re.fullmatch(r'(DOCS|LEAN/aperanton)/[a-zA-Z0-9_./-]+',p) and '..' not in p for p in others)
assert not read('ls-tree','-r','--name-only',base,'--',*others)
start=orig.index(('diff --git a/'+rel+' b/'+rel+'\n').encode())
end=orig.index(b'diff --git ',start+1)
add=b''.join(line[1:] for line in orig[start:end].splitlines(keepends=True) if line.startswith(b'+import '))
assert add.count(b'\n')==3 and not any(k in old.splitlines() for k in add.splitlines()) and old.endswith(b'\n')
new=old+add
delta=b''.join(difflib.diff_bytes(difflib.unified_diff,old.splitlines(keepends=True),new.splitlines(keepends=True),fromfile=('a/'+rel).encode(),tofile=('b/'+rel).encode()))
replacement=('diff --git a/'+rel+' b/'+rel+'\nindex '+sha(old)+'..'+sha(new)+' 100644\n').encode()+delta
preserve(newpatch,orig[:start]+replacement+orig[end:])
with zipfile.ZipFile(src/'III-WilsonClosingChecks.zip') as z,tempfile.TemporaryDirectory(prefix='imp-pinned-') as d:
    index=Path(d)/rel
    index.parent.mkdir(parents=True)
    index.write_bytes(old)
    def apply(*flags):
        subprocess.run(['git','-c','core.autocrlf=false','apply','--whitespace=nowarn',*flags,str(newpatch)],cwd=d,check=True)
    apply('--check')
    apply()
    assert index.read_bytes()==new
    for f in others:
        assert (Path(d)/f).read_bytes()==z.read('III/'+f)
    apply('--reverse','--check')
    apply('--reverse')
    assert index.read_bytes()==old and all(not (Path(d)/p).exists() for p in others)
print('Snapshot patch checked forward, bytes and reverse in scratch, imports',len(imports),'to',len(imports)+3)
print('Original patch unchanged. No changes in live III. No Lean run.')
