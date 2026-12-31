"""Independent finite checks of algebra and constants. No Wilson integration."""
from math import log, pi, exp, sqrt, ceil, sin, e, comb
from fractions import Fraction as F
import numpy as np
from numpy.polynomial.legendre import leggauss
def qm(x,y):
    return np.r_[x[0]*y[0]-x[1:]@y[1:], x[0]*y[1:]+y[0]*x[1:]+np.cross(x[1:],y[1:])]
def qc(x):
    return x*np.array([1.,-1.,-1.,-1.])
one=np.array([1.,0.,0.,0.])
rng=np.random.default_rng(42)
def units(k):
    w=rng.standard_normal((k,4))
    return w/np.linalg.norm(w,axis=1)[:,None]
def prod(arr):
    f=one
    for a in arr:f=qm(f,a)
    return f
errors=np.zeros(5)
for q in [1,2,4,8,16,32]:
    for sample in range(50):
        X=units(q)
        Y=units(q)
        xi=yi=one
        z=[one]
        vv=[]
        for x,y in zip(X,Y):
            xn=qm(xi,x)
            yn=qm(yi,y)
            v=qm(qm(xi,y),qc(xn))
            z.append(qm(yn,qc(xn)))
            errors[0]=max(errors[0],np.linalg.norm(v-qm(qc(z[-2]),z[-1])))
            xi,yi=xn,yn
            vv.append(v)
        P=[(one+v)/2 for v in vv]
        old=prod((X+Y)/2)-(prod(X)+prod(Y))/2
        new=prod(P)-(one+z[-1])/2
        errors[1]=max(errors[1],np.linalg.norm(qm(old,qc(xi))-new))
        rest=np.zeros(4)
        for j in range(1,q+1):
            rest+=qm(qm(qc(z[j-1]-z[0]),z[j]-z[j-1]),prod(P[j:]))/4
        errors[2]=max(errors[2],np.linalg.norm(new-rest))
        u,x,y=units(3)
        J=rng.normal(size=(4,4))
        J=J-J.T
        J/=np.linalg.norm(J,2)
        a,b=x-u,y-u
        errors[3]=max(errors[3],abs((a-b)@J@((a+b)/2)-a@J@b))
        assert np.linalg.norm((a+b)@J)**2<=2*(a@a+b@b)+1e-11
        h,k,g,l=units(4)
        raw=qm(qm(qm(qm(h,qc(k)),x),g),qc(l))
        errors[4]=max(errors[4],np.linalg.norm(qm(qm(qc(h),raw),l)-qm(qm(qc(k),x),g)))
assert max(errors)<1e-12
print("Axis, midpoint, suffix identity, skew and conditional exchange errors",errors)
xx,ww=leggauss(120)
t=(xx+1)/2
worst=0.
for k in range(1,201):
    v=np.dot(ww/2,(1-t)**(k-1)/(1+t))
    worst=max(worst,abs(v-(log(2) if k==1 else 2*prev-1/(k-1))))
    assert 1/(2*k)-1e-13<=v<=1/k+1e-13
    prev=v
for j in range(1,33):
    assert abs(np.dot(ww/2,sum(comb(j,h)*t**h*(1-t)**(j-h-1)*(j-h)/(1+t) for h in range(j)))-j*log(2))<1e-12
print('Mask rows and recurrence, max error',worst)
assert worst<1e-12
for a in range(1,201):assert 4*((2*a+1)**4-(2*a-1)**4)==256*a**3+64*a
# Test normalized signed moments with ordered nodes, without an eigenvalue at 1.
# These are polynomial checks only.
for m in (10,25,60):
    x=(1-np.cos(np.pi*(np.arange(m+1)+0.5)/(m+1)))/2
    weights=np.array([np.prod(np.delete(x/(x-x[i]+(np.arange(m+1)==i)),i)) for i in range(m+1)])
    assert np.max(abs(np.polynomial.chebyshev.chebvander(2*x-1,m).T@weights-(-1.)**np.arange(m+1)))<1e-11
    assert np.all(weights[:-1]*weights[1:]<0)
def HH(d,theta):
    return (np.sinc(d*theta/(2*pi))/np.sinc(theta/(2*pi)))**2
theta=np.linspace(0,pi,40001)
x=np.sin(theta/2)**2
for b in np.geomspace(1.e-6,.2499,180):
    d=ceil(b**(-.5))
    h=HH(d,theta)
    p=(1-x/b)*h
    assert max(abs(p))<1+1.e-12 and max(x*h)<=b+1.e-12
    assert max(np.diff(p[x<=b]))<1.e-9
print('Angular separator bound, monotonicity and moment checks passed')
constant=1+e+pi**2+pi**3/2+e*pi
print('Angular variation bound',constant)
assert constant<39
assert 2*F(11,60)+F(1,2)*(F(1,4)-1)==-F(1,120)
assert F(11,60)>F(1,6)
for b in range(10,501):
    assert 2*(b//4)+2*(b//4)<=b
print('Scale arithmetic passed')
