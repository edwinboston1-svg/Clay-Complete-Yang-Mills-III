"""Wilson loop coefficient check, Python 3.10+, standard library only.
Count all minimal binary fillings by transverse cube transfer. Contract
fundamental SU(2) indices exactly. No sampled configurations or spin cutoff.
"""
from itertools import product, combinations
from collections import defaultdict
from fractions import Fraction

def edge(a,b):
    assert sum(abs(x-y) for x,y in zip(a,b)) == 1
    return tuple(sorted((a,b)))

def links(path):
    return zip(path, path[1:]+path[:1])

def boundary(path):
    assert len(path)==len(set(path))
    return frozenset(edge(a,b) for a,b in links(path))

def loops(m):
    # Spatial label i=4x+2y+z, followed by the time coordinate.
    A=list(range(4*m,-1,-4))+[2]+list(range(3,4*m+4,4))
    B=list(range(4*m+1,8*m+2,4))+[8*m]+list(range(8*m+2,4*m+1,-4))
    def layer(ids,t):
        return [(i//4,i//2%2,i%2,t) for i in ids]
    X,Y=layer(A+B,0),layer(A+B[::-1],1)
    assert not set(X)&set(Y) and len(X)==len(Y)==4*m+6
    assert len(boundary(X))==len(X) and len(boundary(Y))==len(Y)
    return X,Y

# Transverse cube at one x. Its 12 edges parameterize all longitudinal
# plaquettes of the outgoing slab. Its 6 faces are the in-slice plaquettes.
V=list(product((0,1),repeat=3))
E=[(u,v) for u,v in combinations(V,2) if sum(a!=b for a,b in zip(u,v))==1]
F=[]
for axis,val in product(range(3),range(2)):
    a,b,c,d=[v for v in V if v[axis]==val]
    F.append([a,b,d,c])
def bits(seq):
    return sum(1<<E.index(e) for e in seq)
odd=defaultdict(list)
for z in range(1<<len(E)):
    b=0
    for j,(u,v) in enumerate(E):
        if z>>j&1:
            b^=(1<<V.index(u))^(1<<V.index(v))
    odd[b].append(z)
cycles=defaultdict(list)
for z in range(1<<len(F)):
    b=0
    for j,f in enumerate(F):
        if z>>j&1:
            b^=bits(boundary(f))
    cycles[b].append(z)
assert len(odd)==128 and set(map(len,odd.values()))=={32}
assert len(cycles)==32 and set(map(len,cycles.values()))=={2}

def minimum(m,target):
    # State = incoming edge set. Impose parity on both in-slice links and
    # x-links. A worse prefix of the same state cannot minimize.
    dp={0:(0,1)}
    for x in range(2*m+1):
        across=within=0
        for a,b in target:
            if a[0]!=x:
                continue
            if b[0]==x:
                within^=bits([(a[1:],b[1:])])
            else:
                across^=1<<V.index(a[1:])
        nxt={}
        for prev,(cost,count) in dp.items():
            for out in (odd[across] if x<2*m else [0]):
                for faces in cycles[within^prev^out]:
                    cand=cost+out.bit_count()+faces.bit_count()
                    old,num=nxt.get(out,(10**10,0))
                    if cand<old:
                        nxt[out]=(cand,count)
                    elif cand==old:
                        nxt[out]=(cand,count+num)
        dp=nxt
    return dp[0]

def strip(path,m):
    # Strip on one loop, plus the middle square in the other time slice.
    def flip(a):
        return a[:3]+(1-a[3],)
    cells=[[a,b,flip(b),flip(a)] for a,b in links(path)]
    return cells+[[(m,y,z,1-path[0][3]) for y,z in [(0,0),(1,0),(1,1),(0,1)]]]

def haar(words):
    """Sum trace indices using fundamental Haar orthogonality.

    Each edge is used twice. Opposite orientations impose equal indices
    at the two ends by Kronecker deltas. Like orientations impose
    opposite indices by eps_ij=(-1)^i [i != j]. Either case gives 1/2.
    A connected constraint component has two colorings. Sum both signs.
    """
    incidences=defaultdict(list)
    for a,path in enumerate(words):
        for j,(u,v) in enumerate(links(path)):
            s,t=(a,j),(a,(j+1)%len(path))
            incidences[edge(u,v)].append((u<v,s,t))
    graph=defaultdict(list)
    signs=set()
    for uses in incidences.values():
        assert len(uses)==2
        (o,a,b),(p,c,d)=uses
        same=int(o==p)
        if same:
            signs.symmetric_difference_update((a,b))
        else:
            c,d=d,c
        for i,j in [(a,c),(b,d)]:
            graph[i].append((j,same))
            graph[j].append((i,same))
    assigned={}
    factor=Fraction(1,2**len(incidences))
    for start in graph:
        if start in assigned:
            continue
        q=[start]
        assigned[start]=0
        for x in q:
            for y,v in graph[x]:
                value=assigned[x]^v
                if y in assigned:
                    if assigned[y]!=value:
                        return Fraction(0)
                else:
                    assigned[y]=value
                    q.append(y)
        parity=[assigned[x] for x in q if x in signs]
        factor*=(-1)**sum(parity)+(-1)**(len(parity)-sum(parity))
    return factor

def verify(m):
    X,Y=loops(m)
    n=len(X)
    a,b=boundary(X),boundary(Y)
    stats=[minimum(m,s) for s in (a,b,a^b)]
    assert stats[0][0]+stats[1][0]>stats[2][0]
    assert stats[2]==(n+1,2)
    weights=[]
    shapes=set()
    for path in [X,Y]:
        cells=strip(path,m)
        assert len(cells)==n+1
        shapes.add(frozenset(boundary(f) for f in cells))
        remainder=a^b
        for f in cells:
            assert len(f)==4
            remainder^=boundary(f)
        assert not remainder
        h=haar([X,Y]+cells)
        assert h==haar([X[::-1],Y]+[s[::-1] for s in cells])
        assert h==Fraction(-1,2**(n+2))
        weights.append(h)
    assert len(shapes)==2
    coeff=sum(weights)/2**(n+1)
    assert coeff==Fraction(-1,2**(2*n+2))
    print(f'm={m}, length {n}, (minimum, count) X,Y,joint = {stats}')
    print('  Haar per surface',*weights,'coefficient of beta^'+str(n+1),coeff)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Use regular Python without -O to retain the checks.')
    for m in (2,3,4,5,10,25):
        verify(m)
