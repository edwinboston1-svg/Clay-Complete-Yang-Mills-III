"""Read only a pinned commit. Run from LEAN/aperanton. No imports are compiled."""
from pathlib import Path
import subprocess as sp, re,hashlib,zipfile,sys,collections,json
dest=Path(__file__).parent
def git(*args):
 return sp.check_output(['git',*args])
pin=git('rev-parse',sys.argv[1] if len(sys.argv)>1 else 'HEAD').decode().strip()
tree=git('ls-tree','-r',pin,'--','Aperanton.lean','Aperanton','Probes/TwoVertexDisjointWilsonLoopsHaveNegativeCovarianceAtSmallPositiveCoupling4D','Probes/TheThirteenVertexTwinsAgreeOnLinearPencilsAndSeparateAtSevenLetters').decode().splitlines()
ids={r.split('\t',1)[1]:r.split()[2] for r in tree if r.endswith(('.lean','.out','.txt'))}
raw=sp.check_output(['git','cat-file','--batch'],input=('\n'.join(ids.values())+'\n').encode())
data={};ptr=0
for name,oid in ids.items():
 j=raw.index(b'\n',ptr)
 a,b,c=raw[ptr:j].split()
 assert a.decode()==oid and b==b'blob'
 data[name]=raw[j+1:j+1+int(c)]
 ptr=j+2+int(c)
assert ptr==len(raw)
del raw
def imports(s):
 return re.findall(r'^(?:public\s+)?import\s+(Aperanton\.\w+)',s,re.M)
roots=imports(data['Aperanton.lean'].decode())
assert len(roots)==len(set(roots))
src={k[:-5].replace('/','.'):v.decode() for k,v in data.items() if k.startswith('Aperanton/')}
edges={k:imports(s) for k,s in src.items()}
def closure(name):
 seen=set(); todo=[name]
 while todo:
  k=todo.pop()
  if k in seen:continue
  seen.add(k);todo.extend(edges[k])
 return seen
print('Commit',pin,'root file SHA256',hashlib.sha256(data['Aperanton.lean']).hexdigest(),'imports',len(roots))
for i in (2314,2850,2851,2882,2908,*range(2915,len(roots)+1)):
 print(i,roots[i-1])
with zipfile.ZipFile(dest/'roots-2915-2916.zip') as z:
 members=[n for n in z.namelist() if not n.endswith('/') and not n.endswith('aperanton/Aperanton.lean')]
 assert len(members)==28
 for n in members:assert z.read(n)==data[n.split('aperanton/')[1]]
print('All 28 source and probe files match the c46b3b85bd archive')
for n in (2915,2916):
 mod=roots[n-1]
 direct=[m for m,v in edges.items() if mod in v]
 deps=closure(mod)
 print('Root',n,'Aperanton closure including self',len(deps),'direct source importers outside aggregate',direct)
 assert not closure(roots[2907])&deps
 prefix='Probes/'+mod.split('.')[-1]+'/Axioms_'
 queries=next(v for k,v in data.items() if k.startswith(prefix) and k.endswith('.lean')).decode()
 reply=next(v for k,v in data.items() if k.startswith(prefix) and k.endswith('.out')).decode()
 q=re.findall(r'^#print axioms (\S+)',queries,re.M)
 answers=re.findall(r"^'(.+)' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])",reply,re.M)
 assert [r[0] for r in answers]==q and len(q)==len(set(q)),(len(q),len(answers))
 axs=set(x.strip() for a,b,c in answers for x in c.split(',') if x.strip())
 assert axs<={'propext','Classical.choice','Quot.sound'} and 'LEAN_RC=0' in reply
 print('Saved probes, no axioms, union',len(q),sum('does not depend' in b for a,b,c in answers),sorted(axs))
print('2908 includes 2314:',roots[2313] in closure(roots[2907]),'2908 includes any of those 22 modules: no')
for term in ['neg_sum_le_jointExcessVar','jointExcessVar_eq_sum_sub_cov','sum_mul_condMean_sub_mean_le','JointExcessVarianceHyp','clayYangMillsStatement4D_holds','clayFaithfulYangMillsStatement4D_holds','clayCompleteYangMills4D_nonempty_of_simple','clayCompleteFaithfulYangMills4D_nonempty_of_simple','groundedYangMills4D_nonempty_of_simple','clayStandard_nonempty','groundedYangMills4DCore_nonempty']:
 hits=[k for k,s in src.items() if term in s]
 print(term,len(hits),'source files (text, incl. comments)',hits if len(hits)<=4 else '')
# A declaration search alone does not decide whether a proposed target has been proved.
print('Top names are a spelling screen only. Imports are a source graph, not a kernel proof trace.')
