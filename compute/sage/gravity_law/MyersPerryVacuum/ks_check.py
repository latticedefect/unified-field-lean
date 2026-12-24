# Kerr-Schild form of the 2n+2 dimensional hole, checked with the identities the Lean uses. K=(r-J)^{-1}x, |K|=1, k=dt+K.dx,
# H = mu/(prod(r^2+a^2) sigma), sigma=K.PK. Random points, 40 digits. F1: Lap H=0; F2: 2 dH.dK_i + H Lap K_i = d_i(H/r); F3: 2H dK_i.dK_j=(H/r)(d_iK_j+d_jK_i)
import mpmath as mp, random
mp.mp.dps=60
def run(n,seed):
    random.seed(seed); N=2*n+1; a=[mp.mpf(random.randint(1,30))/10 for _ in range(n)]; mu=mp.mpf(3)
    x0=[mp.mpf(random.randint(-30,30))/7+mp.mpf(1)/97 for _ in range(N)]   # x_i,y_i pairs then z
    def rad(x):
        f=lambda r: sum((x[2*i]**2+x[2*i+1]**2)/(r*r+a[i]**2) for i in range(n))+x[-1]**2/r**2-1
        lo,hi=mp.mpf(10)**-9,sum(abs(t) for t in x)+1
        for _ in range(20):
            m=(lo+hi)/2
            if f(m)>0: lo=m
            else: hi=m
        return mp.findroot(f,(lo+hi)/2)
    def Kf(x):
        r=rad(x);K=[]
        for i in range(n):
            d=r*r+a[i]**2;K+=[(r*x[2*i]-a[i]*x[2*i+1])/d,(r*x[2*i+1]+a[i]*x[2*i])/d]
        return r,K+[x[-1]/r]
    def Hf(x):
        r,K=Kf(x);s=sum(r*(K[2*i]**2+K[2*i+1]**2)/(r*r+a[i]**2) for i in range(n))+K[-1]**2/r
        return mu/(mp.fprod(r*r+t*t for t in a)*s)
    h=mp.mpf(10)**-12
    sh=lambda i,e:[x0[l]+(e if l==i else 0) for l in range(N)]
    vals=lambda x:(lambda r,K,H:[H,H/r]+K)(*Kf(x),Hf(x))
    c=vals(x0);p=[vals(sh(i,h)) for i in range(N)];m=[vals(sh(i,-h)) for i in range(N)]
    d=lambda f,i:(p[i][f]-m[i][f])/(2*h); lap=lambda f:sum((p[i][f]-2*c[f]+m[i][f])/h**2 for i in range(N))
    e1=abs(lap(0)); H=c[0]
    e2=max(abs(2*sum(d(0,j)*d(2+i,j) for j in range(N))+H*lap(2+i)-d(1,i)) for i in range(N))
    e3=max(abs(2*H*sum(d(2+i,l)*d(2+j,l) for l in range(N))-c[1]*(d(2+i,j)+d(2+j,i))) for i in range(N) for j in range(N))
    e4=abs(sum(c[2+j]*d(0,j)+H*d(2+j,j) for j in range(N))-c[1])
    print('n',n,[mp.nstr(e,3) for e in (e1,e2,e3,e4)],'H',mp.nstr(H,3))
for n in (1,2,3,4): run(n,n)
