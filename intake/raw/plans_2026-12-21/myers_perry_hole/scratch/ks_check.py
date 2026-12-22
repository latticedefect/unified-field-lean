# quick test: the Kerr-Schild identities (null, geodesic, optical, harmonic, transport, divergence, conservation)
# for the equal-spin metric in d = 2m + 4, by mpmath-free high-order finite differences in fractions of double precision
import random, math
def setup(m,a,mu):
    n=2*(m+1); d=n+2          # index 0 = t, 1 = z, 2.. = w
    def rc(x):
        s=sum(v*v for v in x[2:]); z=x[1]; B=s+z*z-a*a
        S=math.sqrt(B*B+4*a*a*z*z); r=math.sqrt((B+S)/2); return r,z/r,S
    def Jw(x):
        o=[0]*n
        for i in range(m+1): o[2*i]=-x[2+2*i+1]; o[2*i+1]=x[2+2*i]
        return o
    def k(x):
        r,c,S=rc(x); P=r*r+a*a; j=Jw(x)
        return [1.0,c]+[(r*x[2+i]+a*j[i])/P for i in range(n)]
    def psi(x):
        r,c,S=rc(x); return mu/((r*r+a*a)**m*(r*r+a*a*c*c))
    def H(x): return rc(x)[0]*psi(x)
    return d,rc,k,psi,H
def D(f,x,i,h=1e-3):
    def g(t): y=list(x); y[i]+=t; return f(y)
    return (-g(2*h)+8*g(h)-8*g(-h)+g(-2*h))/(12*h)
def D2(f,x,i,h=2e-3):
    def g(t): y=list(x); y[i]+=t; return f(y)
    return (-g(2*h)+16*g(h)-30*g(0)+16*g(-h)-g(-2*h))/(12*h*h)
random.seed(1)
for m in (0,1,2,3):
    a,mu=0.7,1.3; d,rc,k,psi,H=setup(m,a,mu); e=[-1]+[1]*(d-1); worst=[0]*7
    for _ in range(3):
        x=[random.uniform(-1.2,1.2) for _ in range(d)]
        K=k(x); dk=[[D(lambda y:k(y)[j],x,i) for j in range(d)] for i in range(d)]
        dH=[D(H,x,i) for i in range(d)]; dp=[D(psi,x,i) for i in range(d)]
        th=sum(e[i]*dk[i][i] for i in range(d))
        t=[abs(sum(e[i]*K[i]**2 for i in range(d))),
           max(abs(sum(e[i]*K[i]*dk[i][j] for i in range(d))) for j in range(d)),
           max(abs(2*H(x)*sum(e[l]*dk[l][i]*dk[l][j] for l in range(d))-psi(x)*(dk[i][j]+dk[j][i])) for i in range(d) for j in range(d)),
           abs(sum(e[i]*D2(H,x,i) for i in range(d))),
           max(abs(sum(e[l]*(2*dH[l]*dk[l][j]+H(x)*D2(lambda y:k(y)[j],x,l)) for l in range(d))-dp[j]) for j in range(d)),
           abs(sum(e[i]*K[i]*dH[i] for i in range(d))+H(x)*th-psi(x)),
           abs(sum(e[i]*K[i]*dp[i] for i in range(d))+psi(x)*th)]
        worst=[max(u,v) for u,v in zip(worst,t)]
    print("d =",d," null geo opt harm trans div cons:"," ".join("%.1e"%w for w in worst))
