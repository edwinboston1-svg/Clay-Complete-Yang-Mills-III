"""Finite controls for the two continuation notes. No fit to Monte Carlo data."""
from fractions import Fraction as F
from itertools import product
from math import sin,cos,sqrt
from random import Random
q=F(65,33)
a=F(17,24)
g=F(1,4)
eps=2-q
assert 6*a==4+g and q-1-a>g and 9*(q-F(3,2))>4
assert g-8*eps==F(1,132)
assert 4+8*eps+8*(1-q)<0 and 4+9*(F(3,2)-q)<0
assert 4+9*(a+F(1,2)-q)<-g and 4+a+9*(1-q)<-g
assert 8*eps+1-q<0 and 3-2*q<0
assert q+g>2 and 2*(q-1)>1 and q-1-F(1,3)>F(1,2)
assert 1+5/(2*q)==F(59,26) and 1+2/q==F(131,65)
assert 2*F(59,26)-2==F(33,13) and F(59,26)-F(9,4)==F(1,52)
assert 16*g==4
assert 2*F(59,26)-F(3,2)==F(79,26) and F(59,26)+F(1,2)==F(36,13) and F(59,26)+1==F(85,26)
assert 4-8*(q-F(3,2))>0   # stopping at eight instead of nine loses a power
assert g-9*eps<0           # nine retained marks would also lose
assert g-8*(2-F(31,16))<0
print('Exact powers OK, contraction slack',g-8*eps,'head',1+5/(2*q),'cell',1+2/q,'3 exponent controls rejected')
def plus(x,y):return tuple(a+b for a,b in zip(x,y))
def neg(x):return tuple(-a for a in x)
def dist(x,y):return max(abs(a-b) for a,b in zip(x,y))
def unit(i):return tuple(int(i==j) for j in range(4))
def shift(x,i,n=1):return plus(x,tuple(n*v for v in unit(i)))
def strips(x,i):
    points=[]
    for j in range(3,i,-1):
        while x[j]:
            step=1 if x[j]<0 else -1
            y=shift(x,j,step)
            points.append((x if step>0 else y,i,j))
            x=y
    return points
for L in (1,2,4,8,16,32):
    for i in range(4):
        for x in product((-L,0,L-1),repeat=4):
            fs=strips(x,i)
            assert len(fs)<=3*L and len(set(fs))==len(fs)
            for z in (x,(0,0,0,0),(L,L,L,L)):
                assert sum(1/(1+dist(z,f))**3 for f,_,_ in fs)<6
assert sum(1/(1+dist((0,)*4,(0,)*4))**3 for _ in range(32))>6
print('Strip multiplicity, repeated and coinciding line tests OK, collapsed line rejected')
def mul(x,y):
    a,b,c,d=x
    e,f,g,h=y
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g+c*e+d*f-b*h,a*h+d*e+b*g-c*f)
def inv(x):return (x[0],-x[1],-x[2],-x[3])
def prod(xs):
    r=(1.,0.,0.,0.)
    for x in xs:r=mul(r,x)
    return r
def axisword(x):
    y=(0,)*4
    for i in range(4):
        while y[i]!=x[i]:
            s=1 if x[i]>y[i] else -1
            z=shift(y,i,s)
            yield ((y if s==1 else z,i),s)
            y=z
def word(U,edges):
    return prod(U[e] if s==1 else inv(U[e]) for e,s in edges)
def axis(U,x,v):
    g=word(U,axisword(x))
    return prod((inv(g),v,g))
def vary(U,e,v,h):
    z=axis(U,e[0],v)
    return {**U,e:mul((cos(h),*(sin(h)*s for s in z[1:])),U[e])}
def face(x,i,j):
    return [((x,i),1),((shift(x,i),j),1),((shift(x,j),i),-1),((x,j),-1)]
def force(U,f,v):
    x,i=f
    acc=0.
    b=axis(U,x,v)
    for j in range(4):
        if i==j:continue
        for y in [x,shift(x,j,-1)]:
            seq=[]
            for e,s in face(y,min(i,j),max(i,j)):
                if e==f and s==1:seq.append(b)
                seq.append(U[e] if s==1 else inv(U[e]))
                if e==f and s==-1:seq.append(neg(b))
            acc-=prod(seq)[0]
    return acc
rng=Random(61)
def randq():
    x=[rng.gauss(0,1) for _ in range(4)]
    n=sqrt(sum(z*z for z in x))
    return tuple(z/n for z in x)
U={(x,i):randq() for x in product(range(-4,5),repeat=4) for i in range(4)}
v=(0.,1.,0.,0.)
v2=(0.,0.,1.,0.)
gap=0.
control=0.
pairs=0
for x in ((3,2,2,1),(-3,-2,1,-2),(2,-3,0,1),(-1,-2,-3,-2)):
    for i in range(4):
        f=(x,i)
        for e,_ in axisword(x):
            if dist(x,e[0])<2:continue
            pairs+=1
            gap=max(gap,abs(force(vary(U,e,v,.47),f,v)-force(U,f,v)))
            control=max(control,abs(force(vary(U,e,v2,.47),f,v)-force(U,f,v)))
assert gap<1e-11 and control>.05 and pairs>10
print('Framed force invariance:',pairs,'nonincident ordered pairs, max error',gap,'different-axis control',control)
# Incidence trace on the root electric square. Differentiate by direct link replacement.
x=(0,)*4
square=face(x,0,1)
p=word(U,square)
h=1.e-5
maxerr=0.
for e,orient in square:
    trace=0.
    for k in range(1,4):
        a=unit(k)
        trace+=(word(vary(U,e,a,h),square)[k]-word(vary(U,e,a,-h),square)[k])/(2*h)
    maxerr=max(maxerr,abs(trace-3*orient*p[0]))
assert maxerr<1e-8 and abs(3*p[0])>.05
print('Electric contact, four edges, max error',maxerr,'wrong-sign discrepancy',abs(6*p[0]))
print('These are arithmetic and finite geometry checks, not verification of a uniform Wilson inequality.')

# Check geometry including endpoint and knot cases for the predictive mixture.
from math import pi
def Phi(c,m):
    if m==0:return 0.
    return sqrt(m*m-c*c) if c<=m/sqrt(2) else m*m/(2*c)
def vnorm(v):return sqrt(sum(a*a for a in v))
def vscale(n,v):return tuple(n*x for x in v)
count=0
for k in range(1,7):
    m=6-k
    for c in ([1.] if k==1 else [0.,.3*k,.8*k,k]+([m/sqrt(2)] if m/sqrt(2)<k else [])):
        center=(c,0.,0.,0.)
        gap=Phi(c,m)
        assert 2*gap<=4*sqrt(6)+1e-12
        s=max(0,c-m*m/(2*c)) if c else 0.
        h=sqrt(max(0,m*m-(c-s)**2))
        assert abs(sqrt(h*h+s*s)-s-gap)<1e-10
        for _ in range(2000):
            x=plus(center,vscale(m*rng.random()**.25,randq()))
            y=plus(center,vscale(m*rng.random()**.25,randq()))
            t=rng.random()
            z=plus(vscale(1-t,x),vscale(t,y))
            assert (1-t)*vnorm(x)+t*vnorm(y)-vnorm(z)<=gap+1e-10
            count+=1
assert 2*Phi(127/32,2)==128/127
assert 2*Phi(1,5)>9.79  # unit-closing pole does not give cost exponent 8
assert Phi(4,2)>0 and Phi(0,0)==0
print('Mixture geometry checks',count,'with equality controls. Spatial exponent costs',*(x*11/(6*pi*pi) for x in (24,4*sqrt(6),128/127)))
