"""Exact finite checks for the two Wilson heads and the cut recurrence."""
from fractions import Fraction as Q
from itertools import product, combinations, permutations
from math import factorial, comb
from random import Random
from pathlib import Path
from hashlib import sha256
import re
rng = Random(2908)
def mul(g,h):
    a,b,c,d=g
    w,x,y,z=h
    return (a*w-b*x-c*y-d*z,a*x+b*w+c*z-d*y,a*y-b*z+c*w+d*x,a*z+b*y-c*x+d*w)
def inv(g):
    return (g[0],-g[1],-g[2],-g[3])
def chain(*p):
    a=one
    for h in p:a=mul(a,h)
    return a
def step(x,i,dx=1):
    return tuple((t+(dx if k==i else 0))%4 for k,t in enumerate(x))
def ref(x):
    return (-x[0]%4,*x[1:])
def face(U,x,i,j):
    return chain(U[x,i],U[step(x,i),j],inv(U[step(x,j),i]),inv(U[x,j]))
def field(A,B):
    return 8*sum(u*v for u,v in zip(A[1:],B[1:]))
def random_link():
    v=list(map(Q,(1,2,2,4)))
    rng.shuffle(v)
    return tuple(x*rng.choice([-1,1])/5 for x in v)
one=(1,0,0,0)
sites=list(product(range(4),repeat=4))
U={(x,i):random_link() for x in sites for i in range(4)}
assert all(mul(g,inv(g))==one for g in U.values())
J={(x,i):(inv(U[step(ref(x),0,-1),0]) if i==0 else U[ref(x),i]) for x in sites for i in range(4)}
def action(U):
    return sum(2*face(U,x,i,j)[0] for x in sites for i,j in combinations(range(4),2))
assert action(U)==action(J)
print('4^4 SU(2) link configuration, exact rational Wilson action preserved under time reflection')
heads=set()
for x in [(0,1,2,0),(3,3,3,3)]:
    y=ref(step(x,0))
    P={(i,j):face(U,x,i,j) for i,j in product(range(4),repeat=2)}
    R={(i,j):face(J,y,i,j) for i,j in product(range(4),repeat=2)}
    B={(i,j):face(U,step(x,0),i,j) for i,j in product(range(4),repeat=2)}
    for i,j,k,l in product(range(4),repeat=4):
        pairs=[(i,j),(k,l)]
        nt=(i,j,k,l).count(0)
        delta=(-1)**nt*field(*[R[p] for p in pairs])-field(*[P[p] for p in pairs])
        if i==j or k==l or nt==2:
            assert delta==0
        elif nt==0:
            assert delta==field(*[B[p] for p in pairs])-field(*[P[p] for p in pairs])
        else:
            e,s=sorted(pairs,key=lambda p:0 not in p)
            H=chain(U[x,0],B[s],inv(U[x,0]))
            assert delta==field(P[e],H)-field(P[e],P[s])
            if (i,j,k,l) in [(0,1,1,2),(0,1,2,3)] and delta:heads.add((j,k,l))
assert len(heads)==2
print('256 component identities at two bases including wraparound, both heads nonzero')
def basis(i,j,k,l):
    if i==j or k==l:return {}
    return {tuple(sorted((tuple(sorted((i,j))),tuple(sorted((k,l)))))): (-1)**((i>j)+(k>l))}
def combine(*terms):
    z={}
    for a,b in terms:
        for t,c in b.items():z[t]=z.get(t,0)+a*c
    return {t:c for t,c in z.items() if c}
for i,j,k,l in permutations(range(4)):
    x,y,z=basis(i,j,k,l),basis(i,k,l,j),basis(i,l,j,k)
    assert combine((1,basis(i,j,k,l)),(1,basis(k,j,i,l)))==combine((1,x),(-1,z))
    assert combine((1,basis(i,j,l,k)),(1,basis(l,j,i,k)))==combine((1,y),(-1,x))
print('two polarization signs for 24 ordered distinct-index rows')
def coeff(k,j):
    return comb(k,j)**2 * factorial(j) if 0<=j<=k else 0
for k in range(1,65):
    for j in range(k+2):
        assert coeff(k+1,j)==coeff(k,j)+(2*k+1)*coeff(k,j-1)-k*k*coeff(k-1,j-2)
print('reflected polynomial recurrence, exact coefficient checks k=1..64')
assert Q(20,3)-Q(51,9)==1 and Q(50,3)-Q(94,9)*Q(3,2)==1
assert 2+Q(14,25)+Q(6,5)==4-Q(3,2)*(Q(14,25)-Q(2,5))==Q(94,25)
assert Q(3,20)*Q(20,3)==1 and Q(3,20)*Q(10,3)==Q(1,2)
print('onset and terminal powers agree')
p=next(Path('III/DOCS').glob('WILSON_PROJ*.md'))
s=p.read_text()
for i,l in enumerate(s.splitlines(),1):
    assert l.count('$')%2==0, (i,l)
assert s.count('$$')%2==0
a=Path('III/LEAN/aperanton/Aperanton.lean').read_text()
assert a==Path('work/newbase').read_text()+'import Aperanton.WilsonProjectedHeadTuple4D\n'
assert len(a.splitlines())==len(set(a.splitlines()))
m=Path('III/LEAN/aperanton/Aperanton/WilsonProjectedHeadTuple4D.lean').read_text()
assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',m)
print('math delimiters, import preservation, placeholder checks passed')


# Test the signs of sharp link insertions using SU(2) words, with tree
# transports of length zero or one at a sharp face.
a0=(0,0,0,0)
for base in (a0,(2,1,3,0)):
    for i,j in permutations(range(4),2):
        L=[U[base,i],U[step(base,i),j],inv(U[step(base,j),i]),inv(U[base,j])]
        G=[one,U[base,i],U[base,j],one]
        P=chain(*L)
        D=2-2*P[0]
        assert P[0]==1-sum(x*x for x in P[1:])/2-D**2/8
        for pos in range(4):
            for a in range(1,4):
                axis=tuple(int(l==a) for l in range(4))
                generator=chain(inv(G[pos]),axis,G[pos])
                before=pos if pos<2 else pos+1
                dP=chain(*L[:before],generator,*L[before:])
                if pos>=2:
                    dP=tuple(-x for x in dP)
                sign=1 if pos<2 else -1
                assert dP[a]==sign*P[0] and dP[0]==-sign*P[a]
print("Twelve orientations per base, four edges, three axes at two bases: trace and diagonal contact signs")
def move(z,ax,n):
    return tuple(u+n*(ax==k) for k,u in enumerate(z))
def rays(x,i,j):
    return [(x,i,1),(move(x,i,1),j,1),(move(x,j,1),i,-1),(x,j,-1)]
def green(y):
    # The contact uses only the origin, axial neighbors and two-step diagonals.
    # Values encode the exact unit Laplace constraint and radial symmetries.
    return [Q(17,100),Q(17,100)-Q(1,8),Q(13,1000)][sum(t*t for t in y)]
def coeff_contact(i,j,k,l,y):
    return sum(sa*sb*green(tuple(ay-ax for ax,ay in zip(x,z)))
       for x,a,sa in rays(a0,i,j) for z,b,sb in rays(y,k,l) if a==b)
for i,j in permutations(range(4),2):
    assert coeff_contact(i,j,i,j,a0)==Q(1,2)
for j,k,l in permutations(range(1,4)):
    n1=move(a0,0,1)
    assert coeff_contact(0,j,k,l,n1)==coeff_contact(0,j,k,l,a0)==0
    assert coeff_contact(0,j,j,k,n1)==-coeff_contact(0,j,j,k,a0)!=0
print("Boundary pairing checks: diagonal 1/2, F123 zero, F112 opposite coefficients")
for n in [1,2,5,13]:
    w=[Q(rng.randint(-25,25),31) for _ in range(n)]
    lo=[Q(rng.randint(-25,25),31) for _ in range(n)]
    up=[Q(rng.randint(-25,25),31) for _ in range(n)]
    nxt=lambda a:a[1:]+a[:1]
    r=w[:]; z=[0]*n
    for j in range(9):
        dot=lambda a,b:sum(x*y for x,y in zip(a,b))
        assert dot(w,lo)==(dot(z,lo)+dot(nxt(z),up))/2+dot(r,lo)+dot(nxt(z),[x-y for x,y in zip(lo,up)])/2
        z=[x+y for x,y in zip(z,r)]
        r=[(x-y)/2 for x,y in zip(r,nxt(r))]
print("Normal shift split in both directions of the equality, including periodic endpoints")
for p in Path("III/DOCS").glob("WILSON_*2026-12-27.md"):
    s=p.read_text()
    assert s.count("$$")%2==0
    for ii,line in enumerate(s.splitlines(),1): assert line.count("$")%2==0,(ii,line)
print("Both manuscripts pass delimiter checks")

