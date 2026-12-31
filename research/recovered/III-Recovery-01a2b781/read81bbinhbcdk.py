from pathlib import Path
import re,hashlib,zipfile,shutil,subprocess
d=Path(__file__).parent
f=d/'Continuity.md'
s=f.read_text(encoding='utf8')
s=s.replace('\n[\n  lim_', '\n\\[\n  \\lim_').replace('\n]\n\nand negativity','\n\\]\n\nand negativity')
assert '\\lim_{\\beta' in s
s=s.replace('all 16,067 PICK calls','all 16,067 PICK records')
s=s.replace('The exact next task is',"""## Verification record for the continuation

[Exact tests](check_order.py) passed the equal-multiset order witness, the four sign choices on 32 paths, a failing look-ahead control and the quadratic identity through eight radii. [Results](order-checks.txt). The separate [Lean draft](OrderedWilsonAnnulusCalibration4D.lean) covers the one-step Wilson identity, the nonnegative interpolation term and the two numerical readings. It is **uncompiled**. The shared queue returned ACQUIRE_RC=3 after five minutes before Lean ran. The ticket was released and no compiler was interrupted. The [slot log](lean-slot.log) and [coordinated checker](check-lean.sh) are included. There is no axiom result for the draft.

The exact next task is""")
f.write_text(s,encoding='utf8',newline='\n')
for k in ['resident','graphs','wilson','discover']:
 a=d/(k+'.rerun'); b=d/'III-Reproduction-Kit'/('ordered.log' if k=='discover' else k+'.log')
 assert a.read_text(encoding='utf8')==b.read_text(encoding='utf8')
p=d/'check_order.py'
p.write_text(p.read_text(encoding='utf8').replace('from collections import defaultdict\n','').replace('    maximum=Q(0)\n',''),encoding='utf8',newline='\n')
assert subprocess.check_output(['C:/Python314/python.exe','-B','-X','utf8',str(p)]).decode().splitlines()==(d/'order-checks.txt').read_text().splitlines()
for t in ['Continuity.md','Ordered-annulus.md']:
 for link in re.findall(r'\]\(([^)]+)\)',(d/t).read_text(encoding='utf8')):
  assert link.startswith('https://') or (d/link).is_file(),link
 assert not re.search(r'[\x00-\x08\x0b\x0c\x0e-\x1f]',(d/t).read_text(encoding='utf8'))
print('4 saved logs matched. Exact controls rerun. Local links and encoding checked.')
v=Path('../../STDLIB/build/aperanton/exothen2/unify/hand_20261210b/proofplan_1219/vf')
src=v/'rootcheck.head.lean'
if hashlib.sha256(src.read_bytes()).hexdigest()=='73d70c04c6cf6cb0e79655d8080d6bf22848e27e6a31f4ad5360c73b8ca89198':
 for k in ['lean','out']:shutil.copyfile(v/('rootcheck.head.'+k),d/('rootcheck.head.'+k))
 print('Historical aggregate source and receipt saved.')