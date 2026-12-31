"""Exact controls for the ordered Wilson annulus calculation. Standard library only."""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod

def calibrated(xs):
    R=len(xs)
    return xs[0]*prod(1+Q(R-k,R)*(xs[k]/xs[k-1]-1) for k in range(1,R))

def test_order():
    # Character X on SU(2) at Haar has moments Cat(k) in degree 2k.
    moment=lambda k:Q(comb(2*k,k),k+1)
    assert Q(1,2)+moment(1)/2 == Q(1,4)+3*moment(2)/8 == 1
    pairs=[]
    for s,t in [(Q(3),Q(0)),(Q(0),Q(10))]:
        assert 0<=s<=4 and 0<=t<=16
        b=Q(1,2)+s/2
        v=Q(1,4)+3*t/8
        pairs.append([Q(1),b,b*v])
    assert sorted(pairs[0])==sorted(pairs[1])
    assert list(map(calibrated,pairs))==[Q(5,4), Q(4,3)]
    print("Haar shells",*[(list(map(str,x)),str(calibrated(x))) for x in pairs])
    # Four positive links in a tangential plaquette, bases all at distance d.
    def edges(d):
        return {((d,0,0,0),1),((d,1,0,0),2),((d,0,1,0),1),((d,0,0,0),2)}
    for R in range(3,33):
        M=8*R+5
        for d in (R+1,R+2):
            assert {max(min(x%M,(-x)%M) for x in site) for site,_ in edges(d)}=={d}
        assert edges(R+1).isdisjoint(edges(R+2))
    print("Tangential link support checked for R=3..32")

def test_filtration():
    # A law with a common outer separator, then two independent trees given it.
    # The calculation checks both signs on each box, including the normalizer.
    tree=[(Q(1,6),Q(1,2)),(Q(1,6),Q(7,2)),(Q(2,15),Q(2)),(Q(8,15),Q(1,8))]
    paths=[]
    for b,i,j in product(range(2),range(4),range(4)):
        pr=(Q(2,5),Q(3,5))[b]*tree[i][0]*tree[j][0]
        paths.append((pr,b,i,j))
    assert sum(o[0] for o in paths)==1
    def calc(signs,wrong=False):
        def endpoint(b,i,j,k):
            return (tree[(i,j)[k]][1]*(1+b*(k+1)))**signs[k]
        Z=sum(p*prod(endpoint(b,i,j,k) for k in range(2)) for p,b,i,j in paths)
        expected=Q(0)
        for p,b,i,j in paths:
            values=[]
            for k in range(2):
                xs=[]
                for n in (4,2,1):
                    rows=[(pr,endpoint(t,c,d,k)) for pr,t,c,d in paths
                          if b==t and (i,j)[k]//n==(c,d)[k]//n]
                    xs.append(sum(w*y for w,y in rows)/sum(w for w,y in rows))
                # No logs or rounding. W dominates the geometric mean.
                value=calibrated(xs)
                assert value**len(xs)>=prod(xs)
                if wrong:
                    # Illicitly look at the new shell before choosing the stake.
                    value=xs[0]*prod(max(1,x/y) for x,y in zip(xs[1:],xs))
                values.append(value)
            expected+=p*prod(values)/Z
        return expected
    for signs in product([-1,1],repeat=2):
        assert calc(signs)==1
        assert calc(signs,True)>1
    print("All 4 signed integrals are 1 on 32 paths each. Look-ahead fails all 4.")
    # A mixture over all fixed sign vectors is safe. Pointwise maximization
    # does not have unit integral: likelihoods 1/2 and 3/2 on swapped atoms.
    assert (max(Q(1,2),Q(3,2))+max(Q(3,2),Q(1,2)))/2==Q(3,2)

def test_quadratic():
    # Distinct scale increments of two correlated, finite martingales.
    for R in range(1,9):
        for a,b in product([-1,1],repeat=2):
            lhs=Q(0)
            rhs=Q(0)
            for signs in product([-1,1],repeat=R):
                ds=[(a*(k+1)+b*((-1)**k))*signs[k] for k in range(R)]
                xs=[sum(ds[:k+1]) for k in range(R)]
                lhs+=(Q(sum(xs),R))**2
                rhs+=Q(sum(x*x for x in xs),R)-sum(
                    Q((R-k)*k,R*R)*ds[k]**2 for k in range(1,R))
            assert lhs==rhs
    print("Averaged prediction variance identity checked through 8 radii, both signs per site.")

if __name__=='__main__':
    test_order()
    test_filtration()
    test_quadratic()

