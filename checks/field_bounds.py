"""Rational inequalities for the infinite field-size comparison.
Requires only Python 3 standard library and enabled assertions.
"""
from fractions import Fraction as F
from math import isqrt, factorial
from functools import cache
assert __debug__
A=10**18
def upper(x):
    return (isqrt(x.numerator*A*A//x.denominator)+1)*F(1,A)

def expneg(x,hi=False):
    # (1-x/2^25)_+^(2^25) <= exp(-x) <= (1+x/2^25)^(-2^25)
    assert x>=0
    b=1<<25
    p=x.numerator
    q=x.denominator*b
    if hi:
        y=(A*q+p+q-1)//(q+p)
        for _ in range(25):y=(y*y+A-1)//A
    else:
        y=max(0,A*(q-p)//q)
        for _ in range(25):y=y*y//A
    return F(y,A)

def normal():
    # Integrate the two tails of the maximum on [0,8].
    N=2048
    density=[]
    for j in range(8*N+1):
        r=F(j*j,2*N*N)
        density.append((F(39894228,10**8)*expneg(r),
                        F(39894229,10**8)*expneg(r,True)))
    lo=hi=F(1,2)
    cdf=[]
    for j,(u,v) in enumerate(density):
        if j:
            lo+=(u+density[j-1][0])/(2*N)
            hi+=(v+density[j-1][1])/(2*N)
        cdf.append((max(F(1,2),lo-F(1,N*N)),min(1,hi+F(1,N*N))))
    for m in range(2,10):
        H=upper(F(m,10**6))  # upper bound on 1/H
        eps=H*(1+F(51,100)*m)
        # decreasing integrand, decreasing as a function of Phi on [1/2,1]
        u=sum(1-y**m-(1-y)**m for x,y in cdf[1:])/N
        v=sum(1-x**m-(1-x)**m for x,y in cdf[:-1])/N+F(1,10**10)
        a=(u-eps)*m/((m-1)*upper(F(m)))
        b=(v+eps)*upper(F(m))/(m-1)
        print('normal',m,int(10**5*a),int(10**5*b)+1)
        if m>2:assert b<prior
        prior=a

def dense(m,M,H):
    # m ... M inclusive, M=0 denotes infinity. lambda >= H^2.
    N=1024*2
    tail=F()
    u=F()
    for j in range(6*N,0,-1):
        # Use only cells wholly to the right of 1/H.
        if (j-1)*H<N:break
        u+=(1-expneg(m*tail,True))/N
        x=F(j,N)
        z=1+x/H
        e=x*x/(2*(1-z/m))+(1+1/(m-z))/(12*H*H)
        y=expneg(e)/upper(F(62832,10000)*z)
        tail+=F(int(y*A),N*A)
    k=m-1
    a=F(M,(M-1)**2) if M else 0
    b=F(M,(M-1))*(1-F(1,(M-1)**2)) if M else 1
    y=(1-F(1,H*H)-F(1,2*m))/(u/H+F(2*m,k))
    margin=(a+b*y)*u-1/u-F(1,H)
    print('Stirling',m,M,H**2,int(u*10**5),int(margin*10**5),flush=True)
    assert margin>0

def short(L,R,m=512):
    k=m-1
    # Lower bounds on individual Bin(n,1/m) masses with n/m in [L,R].
    pi=expneg(R*(1+F(1,2*k)))
    a=[pi]
    for h in range(1,41):
        pi=pi*(L-F(h-1,m))/h
        a.append(pi)
    Fmax=[expneg(m*sum(a[i+1:]),True) for i in range(40)]
    u=sum(1-x for x in Fmax)-R
    assert u>0
    rho=R*m/k
    y=L*(1-(R+2)/(2*m*L))/(u+2*rho+(R+2)/2+1)
    y=max(y,(L-1-R/(2*m))/(u+2*rho))
    # (1-1/k^2)m/k > 1, so g >= u*y.
    g=u*y
    best=g-1-R/u
    for h in range(2,24):
        if h<=rho:continue
        z=R*rho/(h-rho)
        J=z/(1-expneg(z,True))
        coef=1-F(2,m)-F(m,m-2)*J/u
        if coef<=0:continue
        # (u-J*m/(m-2))g <= R+H P_H + 2(R+u)/m.
        gap=g*(1-F(m,m-2)*J/u)-(R+h*Fmax[h]+2*(R+u)/m)/u
        best=max(gap,best)
    return best

def bounded():
    N=256
    for j in range(1,9):
        x=min(short(F(i,N),F(i+1,N)) for i in range(N*j,N*(j+1)))
        print('bounded',j,j+1,int(10**5*x),flush=True)
        assert x>0

def arithmetic():
    for m,n,b in [(9,10**6,384),(32,16000,1728)]:
        eps=n*sum((n*2**(m+1))**j for j in range(m))
        assert (1+2*n*eps)*2**40<2**b
    for m,n,h,rho in [(127,3200,128,51),(511,8192,72,17)]:
        # Upper bound by (e rho/H)^H exp(-rho)
        tail=F(271829*rho,100000*h)**h*expneg(F(rho),True)
        eps=2*(F(m*n*(h+1)+m,2**55)*h+m*n*tail)+F(1,2**55)
        print('arithmetic',m,'error scaled by 10^9',int(eps*10**9)+1)
        assert eps<F(1,250000)
if __name__=='__main__':
    arithmetic()
    normal()
    for row in [(10,10,40),(11,11,25),(12,14,24),(15,17,15),
                (18,20,12),(21,31,12),(32,63,7),(64,127,5),
                (128,0,4),(512,0,3)]:
        dense(*row)
    bounded()
