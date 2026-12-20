"""Fixed inequalities for the remaining tied-leader profile."""
from field_bounds import expneg, upper, F
from math import comb
assert __debug__
def alpha(m):
    return F(3,2) if m<=9 else F(17,10)

def ratio(m,n):
    # Returns the first height at which test (3) applies.
    k=m-1
    h=n//m+1
    last=n//2+1
    def point(j):
        if 2*j>n:return True
        a=n-j-1
        return n*comb(a,j-1)*(k-1)**(n-2*j)<=k**a
    a=h-1
    b=last
    while b-a>1:
        j=(a+b)//2
        if point(j):b=j
        else:a=j
    assert point(b)
    # R(l)=p/f, using the first 18 successive terms of the upper tail.
    j=b-1
    if j<=h:return 1
    y=F(1,m)
    z=F(1)
    for r in range(18):
        z*=F(n-j-r,(j+r)*k)
        y+=z
    return y-F(2,k)*(1+alpha(m))

def large_ratio(m):
    k=m-1
    y=F(1,m)
    z=F(1)
    a=F(1,m)+F(3,50)
    for r in range(18):
        b=a+F(r,1024)
        z*=(1-b)/(k*b)
        y+=z
    # Per j/n >= a the required tail bound follows by Hoeffding
    d=F(3,50)-F(1,1024)
    assert 1024*expneg(2*1024*d*d,True)<1
    return y-F(2,k)*(1+alpha(m))

def checksmall():
    # Simultaneous bounds at f/p and on f.
    for m in range(3,33):
        low=min((ratio(m,n),n) for n in range(101,1024))
        large=large_ratio(m)
        k=m-1
        w=F(k,m)
        P=min(t-t**m/(w-F(81,1000)) for t in [F(1,2),w])
        v=F(100*k,m*m)
        margin=P-alpha(m)*F(47,100)*upper(1/v)
        print('tail',m,int(low[0]*10**5),low[1],int(large*10**5),int(margin*10**5),flush=True)
        assert min(low[0],large,margin)>0

def concentration():
    # Normal expectations enclosed by field_bounds.normal().
    # Bounds for a(m) = E max of m independent standard normals.
    N=2048
    d=[]
    for j in range(8*N+1):
        a=F(j*j,2*N*N)
        d.append((F(39894228,10**8)*expneg(a),F(39894229,10**8)*expneg(a,True)))
    x=y=F(1,2)
    ab=[]
    for j,(s,t) in enumerate(d):
        if j:
            x+=(s+d[j-1][0])/(2*N)
            y+=(t+d[j-1][1])/(2*N)
        ab.append((max(F(1,2),x-F(1,N*N)),min(1,y+F(1,N*N))))
    for m in range(2,10):
        lo=sum(1-y**m-(1-y)**m for x,y in ab[1:])/N
        hi=sum(1-x**m-(1-x)**m for x,y in ab[:-1])/N+F(1,10**10)
        if m>=3:
            u=lo-(1+F(51*m,100))/100
            g=m*(hi-prior)+(1+F(102*m,100))/100
            c=u*m/(m-1)
            assert c>g
            v=(m-2)*c/(m*(c-g))
            print('normal alpha',m,int(v*10000)+1,flush=True)
            assert v<=alpha(m)
        prior=lo
    # Lower constants rounded down from the field calculation.
    for m,M,h,U in [(10,10,40,1359),(11,11,25,1394),(12,14,24,1444),
                    (15,17,15,1533),(18,20,12,1608),(21,31,12,1688),
                    (32,63,7,1806),(64,127,5,2027),(128,0,4,2228),
                    (512,0,3,2588)]:
        x=F(U,1000)
        y=(F(M-1,M) if M else 1)*(1/x**2+1/(h*x))
        v=(F(M-2,M) if M else 1)/(1-y)
        print('dense alpha',m,M,int(v*10000)+1,flush=True)
        assert y<1 and v<F(17,10)

def compact_alpha(i,N):
    # lambda >= 1/4 and <=9, m>=512
    L=F(i,N)
    R=L+F(1,N)
    pi=expneg(R*(1+F(1,2*511)))
    a=[pi]
    for h in range(1,41):
        pi=pi*(L-F(h-1,512))/h
        a.append(pi)
    u=sum(1-expneg(512*sum(a[j+1:]),True) for j in range(40))-R
    assert u>0
    y=1/u+R/u**2
    assert y<1
    return 1/(1-y)
if __name__=='__main__':
    checksmall()
    concentration()
    for a,b,bound in [(64,256,F(185,100)),(256,2304,F(17,10))]:
        v=max(compact_alpha(i,256) for i in range(a,b))
        print('small ratio alpha',a,b,int(10000*v)+1)
        assert v<bound
