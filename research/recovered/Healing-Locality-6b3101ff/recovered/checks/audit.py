"""Exact control experiments for mark marginalization and the buffer."""
from fractions import Fraction as Q
from itertools import product
from math import prod

def law(p, observed):
    # The middle reading shares both hidden variables. End readings are disjoint.
    answer=Q(0)
    for a,b in product(range(2), repeat=2):
        weight=prod(x if bit else 1-x for x,bit in zip(p,(a,b)))
        chance=(Q(1+2*a,4), Q(1+a+b,4), Q(1+2*b,4))
        answer+=weight*prod(chance[e] if v else 1-chance[e] for e,v in observed.items())
    return answer

for p in product((Q(0),Q(1,4),Q(1,2),Q(1)), repeat=2):
    assert law(p,{})==1
    for e,f in product(range(2),repeat=2):
        assert law(p,{0:e,2:f})==law(p,{0:e})*law(p,{2:f})
        assert sum(law(p,{0:e,1:b,2:f}) for b in range(2))==law(p,{0:e,2:f})
        assert law(p,{2:f})==law((Q(2,3),p[1]),{2:f})
p=(Q(1,2),Q(1,2))
assert law(p,{0:1,1:1}) != law(p,{0:1})*law(p,{1:1})
# Independent Haar-bit middle step. Two binary readings agree with it with probability 3/4.
posterior=(Q(3,4)**2+Q(1,4)**2)/(Q(3,4)+Q(1,4))
assert posterior==Q(5,8)>Q(1,2)
print("Mark marginals and disjoint filters pass. Touching products fail as expected.")
print("Shared bit control: conditioned", posterior, "unconditioned", Q(1,2))

s,q,L=24,74,3
M=L+s+1+s+q
R=M+2
assert (M,R)==(126,128)
for d in (258,320,321,400,1024):
    a_i,d_i=1,d
    for i in range(1,65):
        a_i,d_i=2*a_i+R,2*d_i-R
        scale=2**i
        assert a_i==scale+(scale-1)*R
        assert d_i==scale*d-(scale-1)*R
        assert a_i+2*R<=d_i and a_i<=d_i-d
        if d>=320 and scale>=d+2:
            assert 188*scale+1<=d_i-d
            assert 75*scale+(113*scale-37)<=188*scale
            assert 75*scale+1+113*scale+1-37<=190*scale
            assert 74*scale+1+d < 75*scale
print("Dyadic radii, inner ball, recentered region and noise cover pass.")
