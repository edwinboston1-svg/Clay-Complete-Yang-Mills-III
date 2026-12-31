"""Diagnostic finite examples for M2, M8-M9, M12-M17. No Wilson sampling."""
from itertools import product
from math import comb, log
import numpy as np

rng = np.random.default_rng(20261227)


def geometry():
    worst = 0
    for T in [8, 16, 32, 64, 128, 256]:
        for M in [2**j for j in range(T.bit_length())]:
            h = np.arange(0, T+1, 2*M)
            x = np.arange(0, 8*T+2)
            count = np.zeros(len(x))
            for l in [2**j for j in range(M.bit_length())]:
                gap = 6*T + h[:,None] - x
                count += ((l-1 <= gap) & (gap <= 5*l+1)).mean(axis=0)
                # Plane parallel square at height zero, hit prescribed elementary
                # face there. One transverse residue, plus uniform normal slide.
                residue = np.count_nonzero(np.arange(T) % l == 0)/T
                assert l*l*residue/(l+1) <= 1
                assert l*l*residue**2 == 1    # strip or normal square
                assert l*l*residue == l       # no slide loses a power
            worst = max(worst, count.max()*T/M)
    assert worst <= 24
    print("M2 normal window max divided by M/T", worst, "unslid control", l)


def channel():
    n = 6
    x = np.r_[np.eye(4),-np.eye(4)]
    c = np.array(list(product(range(n+1),repeat=4)))
    f = .5 + .25*x[:,None,:]
    b = np.array([comb(n,k) for k in range(n+1)])
    K = (b[c]*f**c*(1-f)**(n-c)).prod(axis=-1)
    np.testing.assert_allclose(K.sum(axis=1),1)
    grad = (c-n*f)/(4*f*(1-f))
    allowed = (grad**2).sum(axis=2) <= 16*n
    prob = (K*allowed).sum(axis=1)
    assert prob.min() >= 11/12
    # Three remote records, two extra hidden states, different normalizers.
    P,Q = np.exp(1.6*rng.normal(size=(2,3,len(x),2)))
    P /= P.sum()
    Q /= Q.sum()
    p,q = P.sum(axis=2),Q.sum(axis=2)
    pp,qq = p@K,q@K
    A = np.sqrt(p*q).sum()
    Ap = np.sqrt(pp*qq).sum()
    assert A < Ap and Ap < 1
    diff = 0
    R = (P**.37)*(Q**.63)
    R /= R.sum()
    for F,a,b,aa,bb in ((P,p,q,pp,qq),(Q,q,p,qq,pp),(R,p,q,pp,qq)):
        old = F[:,:,:,None]*K[None,:,None,:]*(np.sqrt(b/a)/A)[:,:,None,None]
        new = F[:,:,:,None]*K[None,:,None,:]*(np.sqrt(bb/aa)/Ap)[:,None,None,:]
        pred = np.sqrt((a/b)[:,:,None]*(bb/aa)[:,None,:])
        if F is R:
            r = R.sum(axis=2)
            rr = r@K
            old = R[:,:,:,None]*K[None,:,None,:]*(np.sqrt(p*q)/r/A)[:,:,None,None]
            new = R[:,:,:,None]*K[None,:,None,:]*(np.sqrt(pp*qq)/rr/Ap)[:,None,None,:]
            pred = np.sqrt((pp*qq)[:,None,:]/(p*q)[:,:,None])*r[:,:,None]/rr[:,None,:]
        diff = max(diff, np.max(np.abs(new/old - (A/Ap)*pred[:,:,None,:])))
        np.testing.assert_allclose([old.sum(),new.sum()],[1,1])
        assert abs((old*pred[:,:,None,:]).sum()-1) > .01
        conditioned = old*(allowed/prob[:,None])[None,:,None,:]
        np.testing.assert_allclose(conditioned.sum(),1)
    assert diff < 1e-12
    # Independently enumerate all masks. Gauss quadrature after cancelling
    # one factor (1-t) in each included row. Test both unit and mixed costs.
    bits = np.array(list(product([0,1],repeat=8)))
    g,w = np.polynomial.legendre.leggauss(48)
    t = (g+1)/2
    k = bits.sum(axis=1,keepdims=True)
    weight = ((t**k*(1-t)**(8-k)/(1-t*t)) @ (w/2))
    cost = np.exp(rng.normal(size=bits.shape))
    exact = 1-bits
    assert abs(weight@exact.sum(axis=1)-8*log(2)) < 1e-12
    for i in range(8):
        forced = (np.arange(len(bits)) & ~(1 << (7-i)))
        ans = (t**k*(1-t)**(8-k)/(1+t)) @ (w/2)
        assert abs(weight@(cost[:,i]*exact[:,i])-ans@cost[forced,i]) < 1e-12
    print("M8 ratio error",diff,"unnormalized mass control",Ap/A,
          "M9 row weight",weight@exact.sum(axis=1))


def mul(a,b):
    return np.r_[a[0]*b[0]-a[1:]@b[1:],
                 a[0]*b[1:]+b[0]*a[1:]+np.cross(a[1:],b[1:])]


def inv(a):
    return a*np.array([1,-1,-1,-1])


def force():
    # Four spatial bypasses around the oriented edge, two axial neighbours.
    v = rng.normal(size=(15,3))
    h = 2e-6
    errs = []
    for eps in [.04,.02,.01,.005,.0025]:
        X = np.c_[np.ones(len(v)),eps*v]
        X /= np.linalg.norm(X,axis=1)[:,None]
        x = X[0]
        bypass = [mul(mul(a,b),inv(c)) for a,b,c in X[1:13].reshape(4,3,4)]
        A = np.array(bypass+[X[13],X[14]])
        def score(z):
            return -.5*np.sum((A-z)**2)
        def moved(u):
            return mul(np.r_[np.cos(h),np.sin(h)*u],x)
        fd = np.array([(score(moved(u))-score(moved(-u)))/(2*h) for u in np.eye(3)])
        exact = mul(A.sum(axis=0),inv(x))[1:]
        linear = (X[1:13].reshape(4,3,4)*np.array([1,1,-1])[None,:,None]).sum(axis=(0,1))
        linear += X[13]+X[14]-6*x
        np.testing.assert_allclose(fd,exact,rtol=1e-8,atol=1e-10)
        errs.append(np.linalg.norm(exact-linear[1:]))
    ratios = np.array(errs[:-1])/errs[1:]
    assert min(ratios)>3.5 and max(ratios)<4.5
    print("M12 derivative last error",max(abs(exact-fd)), "halving ratios", ratios)


def half_slab():
    r,L = 4,11
    # Actual 3D torus curl, with gradients and constants in its kernel.
    pts = np.arange(r**3).reshape((r,)*3)
    d = [(np.eye(r**3)[np.roll(pts,-1,axis=j).ravel()]-np.eye(r**3)) for j in range(3)]
    zero = d[0]*0
    curl = np.block([[-d[1],d[0],zero],[-d[2],zero,d[0]],[zero,-d[2],d[1]]])
    assert not np.any(curl@np.vstack(d))
    D = curl.T@curl
    w,O = np.linalg.eigh(D)
    assert min(w)>-1e-12 and sum(w<1e-12)==r**3+2
    u = np.arccosh(1+w.clip(0)/2)
    pos = w > 1e-12
    def green(k,v):
        mult = np.full(len(w),(L-k)/L)
        mult[pos] = np.sinh((L-k)*u[pos])/np.sinh(L*u[pos])
        return O@(mult*(O.T@v))
    chi = np.tile(np.linspace(.01,1,r**3),3)
    Y = rng.normal(size=(2*L+1,len(w)))
    v = chi*Y
    def op(z):
        return 2*z+D@z
    def h(k):
        return op(Y[k])-Y[k+1]-Y[k-1]
    lhs = v[1]+v[-1]-op(v[0])+chi*h(0)
    base = 2*green(1,v[0])-op(v[0])+green(L-1,v[L]+v[-L])+chi*h(0)
    rhs,control = base.copy(), base.copy()
    for j in range(1,L):
        for k in [j,-j]:
            comm = D@v[k]-chi*(D@Y[k])
            rhs += green(j,chi*h(k)+comm)
            control += green(j,chi*h(k)-comm)
    error = np.linalg.norm(lhs-rhs)
    wrong = np.linalg.norm(lhs-control)
    assert error < 1e-11 and wrong > .1
    print("M13 full two-sided Green residual",error,"wrong sign",wrong,"nullity",sum(~pos))




def band_projection():
    # Conditional expectations in L2 of a coupled positive finite law.
    # Columns/rows index the two parities. Convert to Euclidean coordinates.
    law = np.array([[8.,.01,.02],[.03,1.,.05],[.01,.02,4.]])
    a = np.array([np.eye(3)[i]*law[i,j]**.5 for i,j in product(range(3),repeat=2)])
    b = np.array([np.eye(3)[j]*law[i,j]**.5 for i,j in product(range(3),repeat=2)])
    def orth(x):
        return x@np.linalg.inv(x.T@x)@x.T
    P,Q = orth(a),orth(b)
    K = P@Q@P
    lam,E = np.linalg.eigh(K)
    tau = .08
    sel = E[:,lam>=1-tau]
    assert sel.shape[1] == 2
    proj = sel@sel.T
    op = np.linalg.norm(proj@P@(np.eye(9)-Q),ord=2)
    assert abs(op-(1-lam[-2])**.5)<1e-12
    assert op <= tau**.5
    # Replacing the parity condition by mere centering fails.
    centered = np.eye(9)-orth(np.sqrt(law).reshape(9,1))
    control = np.linalg.norm(proj@P@centered,ord=2)
    assert control > .99
    print("M17 operator norm",op,"sqrt(tau)",tau**.5,"centered-only control",control)



def flux():
    # Include all seam and corner plaquettes on both tori.
    N = 80
    theta = 2*np.pi/N**2
    t = 2.e-5
    target = 1.e-5
    x,y = np.indices((N,N))
    U = np.array([np.where(x==N-1,np.exp(-1j*theta*N*y),1),np.exp(1j*theta*x)])
    def faces(U):
        a,b=U
        return a*np.roll(b,-1,axis=0)*np.conj(np.roll(a,-1,axis=1)*b)
    err = np.max(abs(faces(U)-np.exp(1j*theta)))
    assert err < 1.e-12
    double = np.array([(U[i]*np.roll(U[i],-1,axis=i))[::2,::2] for i in range(2)])
    # Three translated paths, straight plus two different detours.
    V = []
    for i in range(2):
        j = 1-i
        arm = U[j][::2,::2]
        end = np.roll(arm,-1,axis=i)
        adj = np.roll(U[i],-1,axis=j)
        detour = arm*(adj*np.roll(adj,-1,axis=i))[::2,::2]*np.conj(end)
        short = (U[j]*adj*np.conj(np.roll(U[j],-1,axis=i))*np.roll(U[i],-1,axis=i))[::2,::2]
        z = .25*double[i]+.65*detour+.10*short
        V.append(z/abs(z))
    e = np.max(abs(faces(V)-np.exp(4j*theta)))
    deficit = abs(faces(V)-1)**2
    assert e < 1e-12 and deficit.min()>target and deficit.max()<t
    # Remove quantized seam link as a control.
    U[0] = 1
    control = np.max(abs(faces(U)-np.exp(1j*theta)))
    assert control>.05
    print("A1 fine and coarse errors",err,e,"coarse deficit",deficit.mean(),
          "omitted seam control",control)


if __name__ == "__main__":
    geometry()
    channel()
    force()
    half_slab()
    band_projection()
    flux()
