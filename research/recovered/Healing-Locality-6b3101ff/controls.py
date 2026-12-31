"""Finite controls for exterior pins and the four-edge likelihood. Exact arithmetic only."""
from fractions import Fraction as Q
from itertools import product
from collections import defaultdict
from math import prod
from pathlib import Path
import hashlib, ast, subprocess, zipfile

work = Path(__file__).resolve().parent
repo = Path.cwd().resolve().parents[1] if Path.cwd().name == 'aperanton' else Path.cwd()
src = repo/'LEAN/aperanton/Aperanton'
original = work/'original'
with zipfile.ZipFile(original/'III-Healing-Locality-Checks.zip') as kit:
    assert kit.testzip() is None
    for f in ('III-Healing-Locality.md', 'III-Healing-Locality.patch'):
        assert kit.read(('DOCS/' if f.endswith('.md') else '')+f) == (original/f).read_bytes()
    files,digests=[ast.literal_eval(node.value) for node in ast.parse(kit.read('checks/extract.py')).body
                   if isinstance(node,ast.Assign) and node.targets[0].id in ('files','hashes')]
    for k,v in files.items():
        assert hashlib.sha256((src/v).read_bytes()).hexdigest()==digests[k],v
    print('Archive CRC, two separate downloads and eight pinned upstream source hashes agree.')
    check = subprocess.run([__import__('sys').executable, '-I', str(work/'recovered/checks/audit.py')],
        capture_output=True,text=True,check=True)
    assert check.stdout == kit.read('checks/audit.out').decode()
    print(check.stdout,end='')

# Q8 is a finite isotropic control for the first and second moments on the 3-sphere.
group = (-4,-3,-2,-1,1,2,3,4)
def inv(x): return x if abs(x)==1 else -x
def mul(x,y):
    a,b=abs(x),abs(y)
    if a==1: return y*x
    if b==1: return x*y
    s=1 if x*y>0 else -1
    if a==b: return -s
    return s*(9-a-b)*(1 if (a,b) in {(2,3),(3,4),(4,2)} else -1)
def re(x): return x if abs(x)==1 else 0
def dens(x,z): return 1+Q(3,4)*re(mul(inv(x),z))
def edge(z): return {x:dens(z,x)/8 for x in group}
def conv(a,b):
    return {w:sum(a[u]*b[mul(inv(u),w)] for u in group) for w in group}
def loops(targets):
    a=edge(targets[0])
    for t in targets[1:]: a=conv(a,edge(t))
    return a
def gauge(targets,g):
    return [mul(mul(g[i],m),inv(g[(i+1)%4])) for i,m in enumerate(targets)]
def all_id(targets):
    return sum(prod(dens(x,1) for x in gauge(targets,(1,)+gs))
               for gs in product(group,repeat=3))/8**3

alpha=Q(3,4)**4/64
weights={1:Q(1,4),-1:Q(1,8),3:Q(5,8)}
p0=joint=mass=mean=second=Q(0)
for z,p in weights.items():
    # Noncommuting targets with product z.
    t=[2,3,2,mul(-3,z)]
    assert mul(mul(mul(*t[:2]),t[2]),t[3])==z
    law=loops(t)
    assert sum(law.values())==1
    assert all(8*law[w]==1+alpha*re(mul(inv(z),w)) for w in group)
    L=all_id(t)
    assert L==1+alpha*re(z)
    A=sum(law[w] for w in group if re(w)>=0)
    assert A==Q(7,8)+alpha*re(z)/8
    p0+=p*A
    joint+=p*L*A
    mass+=p*L
    mean+=p*re(z)
    second+=p*re(z)**2
assert joint/mass-p0==alpha**2*(second-mean**2)/(8*(1+alpha*mean))>0
print('Q8 control: identity exterior raises the rim probability by',joint/mass-p0)

# Three actual integrations on a two-region binary system with state-dependent
# inner and outer mark probabilities and a correlated finest weight.
X=list(product(range(2),repeat=2))
def bit(p,x): return p if x else 1-p
def trans(j,u,v):
    return sum(prod(bit(Q(2+u[i]+j,8),m[i])*bit(Q(1+2*m[i]+u[i],6),v[i])
                    for i in range(2)) for m in X)
def push(j,f):
    return {u:sum(trans(j,u,v)*f[v] for v in X) for u in X}
f={x:Q(x[0]) for x in X}
g={x:Q(x[1]) for x in X}
joint={x:f[x]*g[x] for x in X}
for j in range(3):
    assert all(sum(trans(j,u,v) for v in X)==1 for u in X)
    f,g,joint=push(j,f),push(j,g),push(j,joint)
    assert all(joint[x]==f[x]*g[x] for x in X)
    assert all(g[0,y]==g[1,y] and f[y,0]==f[y,1] for y in range(2))
w={(0,0):1,(0,1):2,(1,0):3,(1,1):9}
p=sum(w[x]*joint[x] for x in X)/sum(w[x]*g[x] for x in X)
means=[sum(w[z,y]*f[z,y] for z in range(2))/sum(w[z,y] for z in range(2)) for y in range(2)]
assert min(means)<p<max(means)
print('Three integrations: min conditional mean < pinned ratio < max conditional mean:',min(means),p,max(means))
def inner(d,m):return (2**m-1)*(d-128)
def reach(m): return 129*2**m-128
assert inner(257,1)<reach(1)==inner(258,1)
print('At depth one d=257 misses the inner cone by one unit. d=258 fits exactly.')
