"""Independent finite checks for TheWilsonCellAtFixedBoundaryAndItsElectricMagneticContact4D.
No fitting. No numerical inference of asymptotics. Run with NumPy, one BLAS thread.
"""
import os, itertools as it
os.environ["OPENBLAS_NUM_THREADS"]="1"
os.environ["MKL_NUM_THREADS"]="1"
import numpy as np
from fractions import Fraction as Q

def inc(x,d):
    return tuple(c+(i==d) for i,c in enumerate(x))

def cell(B):
    sites=list(it.product(range(B+1),repeat=4))
    verts={x:i for i,x in enumerate(x for x in sites if all(0<c<B for c in x))}
    edges={(x,d):i for i,(x,d) in enumerate((x,d) for x in sites for d in range(4)
             if x[d]<B and all(0<x[j]<B for j in range(4) if j!=d))}
    grad=np.zeros((len(edges),len(verts)))
    for (x,d),i in edges.items():
        y=inc(x,d)
        if x in verts: grad[i,verts[x]]=-1
        if y in verts: grad[i,verts[y]]=1
    faces=[(x,i,j) for x in sites for i,j in it.combinations(range(4),2) if x[i]<B and x[j]<B]
    curl=np.zeros((len(faces),len(edges)))
    for r,(x,i,j) in enumerate(faces):
        for e,w in [((x,i),1),((inc(x,i),j),1),((inc(x,j),i),-1),((x,j),-1)]:
            if e in edges: curl[r,edges[e]]=w
    assert np.max(abs(curl@grad))==0
    assert len(edges)-len(verts)==(3*B+1)*(B-1)**3
    o=(B//2,)*4
    a=curl[faces.index((o,0,1))]
    Lap=curl.T@curl+grad@grad.T
    np.linalg.cholesky(Lap)
    h=np.linalg.solve(Lap,a)
    t=np.linalg.qr(grad,mode="complete")[0][:,len(verts):]
    d=curl@t
    h2=t@np.linalg.solve(d.T@d,t.T@a)
    assert max(abs(h-h2))<1e-10
    contacts=[]
    for i,j in [(1,2),(2,3)]:
        b=curl[faces.index((inc(o,0),i,j))]-curl[faces.index((o,i,j))]
        contact=12*b@h
        assert abs(contact-12*b@h2)<1e-10
        if i==2: assert abs(contact)<1e-10
        else: assert abs(contact)>0.05
        contacts.append(round(float(contact),8))
    print("side",B,"free",len(edges),"interior",len(verts),"112 and 123",contacts)
    if B!=2: return
    rng=np.random.default_rng(20261227)
    def cross(q):
        x,y,z=q
        return np.array([[0,-z,y],[z,0,-x],[-y,x,0]])
    eye=np.eye(3)
    T=np.kron(t,eye)
    D=np.kron(grad,eye)
    # Per-edge imaginary derivative of (1-q_x) U (1+q_y)
    def M(a):
        mat=np.zeros_like(D)
        for (x,d),i in edges.items():
            y=inc(x,d)
            block=eye*np.sqrt(1-a[i]@a[i])
            for z,v in [(x,-1),(y,1)]:
                if z in verts:
                    j=verts[z]
                    mat[3*i:3*i+3,3*j:3*j+3]=v*block+cross(a[i])
        return mat
    E0=np.linalg.det(np.column_stack([T,D]))
    vals=[]
    for _ in range(64):
        a=(0.014*T@rng.normal(size=T.shape[1])).reshape((-1,3))
        r=np.linalg.det(np.column_stack([T,M(a)]))/E0
        r2=np.linalg.det(D.T@M(a))/np.linalg.det(D.T@D)
        assert abs(r-r2)<1e-11
        haar=np.prod(1-np.sum(a*a,axis=1))**(-0.5)
        vals.append(abs(r*haar-1))
    assert max(vals)>0.0001
    print("64 projected and full Jacobian comparisons agree. Omitting the varying volume fails.")

for side in (2,3,4,5):
    cell(side)
p=Q(1,5)
L=(1+p)/4
assert p*5==1 and L==Q(3,10)
assert L*(1+Q(12,47))<Q(2,5)
assert L-p==1-3*L==Q(1,10)
assert 4*(p-L)-1==-Q(7,5)
assert 4*(p-L)-5*p==-Q(7,5)
assert 2*p-1 < 4*(p-L)
assert Q(7,5)+Q(1,10)==Q(3,2)
print("Power checks passed. Log factors and arbitrarily small site loss as in the paper.")
