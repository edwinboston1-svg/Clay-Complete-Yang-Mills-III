"""Arithmetic checks for the new comparison. No Wilson samples or inference."""
from fractions import Fraction as F
from decimal import Decimal as D, localcontext
from itertools import product
from pathlib import Path
from hashlib import sha256
paper=Path(__file__).with_name('FiveInteriorLayersAndTheCappedWilsonPrediction4D.md')
print('Paper SHA256',sha256(paper.read_bytes()).hexdigest())
k=F(19,12)*F(152,465)
rim=24*(2*F(19,12)-F(5,4)-F(19,12)*F(437,465))-F(12,45)-F(6,25)
assert rim>F(978,100) and 2*k<F(26,25) and k/2>F(1,6)
g=F(1089,50)-F(2,10)-F(26,2500)-F(1,100)
lower=11*g/(6*F(22,7)**2)
assert lower>4 and 5*(lower-3)>5
assert 11*(F(1089,50)-F(2,4)-F(26,400)-F(1,100))/(6*F(314,100)**2)<4
print('Patch arithmetic',rim,k,g,'lower exponent using 22/7',lower,'quarter threshold refused')
N=0
for p,q in product((F(i,16) for i in range(4,13)),repeat=2):
    for a,b in product((F(i,10) for i in range(11)),repeat=2):
        m=q*a+(1-q)*b
        rhs=2-m*m
        updated=p*(2-a*a)+(1-p)*(2-b*b)
        assert updated <= rhs*(1-(a-b)**2/32+8*(p-q)**2)
        for v in (F(1,2),F(1,10**6)):
            kept=q*(1-v*a)/(1-v*m)
            assert kept-q==-v*q*(1-q)*(a-b)/(1-v*m)
            assert abs(kept-q)<=v*abs(a-b)/2
        N+=1
print('Posterior identities and compensator inequalities on exact mesh',N)
# Reduce to cap one by translating z. Check the unsaturated regime, both crossings,
# the kink and saturation. Convexity and the triangle inequality are audited separately.
with localcontext() as ctx:
    ctx.prec=80
    pts=[D(i)/8 for i in range(-96,97)] + [D('1e-16'),D('-1e-16')]
    def T(z):return z.exp() if z<0 else 1+z
    def t(z):return z.exp() if z<0 else D(1)
    def S(z):return t(z)-t(z)**2/2
    def grad(z):return t(z)*(2-t(z))
    n=0
    for z,y in product(pts,repeat=2):
        B=T(y)-T(z)-t(z)*(y-z)
        assert (t(y)-t(z))**2<=2*max(t(y),t(z))*B+D('1e-71')
        assert abs(S(z)-S(y))<=abs(t(y)-t(z))+D('1e-71')
        assert S(y)+T(y)+D('1e-71') >= S(z)+T(z)+grad(z)*(y-z)
        n+=1
    assert t(0)+T(0) > (t(D('-0.01'))+T(D('-0.01'))+t(D('0.01'))+T(D('0.01')))/2
print('Tangent checks at 80 digits',n,'unsmoothed slope control refused')
for r in range(4096,240000):
    u=r//4
    assert 3*r//5-1>2*u+1
    assert r*(1+r//2)**4<=1100*u*(1+u//2)**4
print('Nested ball clearance and scale ratio 4096..239999')
