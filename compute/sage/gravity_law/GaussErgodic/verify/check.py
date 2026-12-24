# independent event-driven billiard on the table: free motion integrated by RK4 on the geodesic ODE, walls found by
# bisection, Euclidean mirror law; compares secC at successive returns to x=0 with bklTwo. Plus the constants.
import math, random
random.seed(5)
def acc(s):
    x,y,u,v=s; return (u,v,2*u*v/y,(v*v-u*u)/y)
def rk(s,h):
    a=acc(s); b=acc([s[i]+h/2*a[i] for i in range(4)]); c=acc([s[i]+h/2*b[i] for i in range(4)]); d=acc([s[i]+h*c[i] for i in range(4)])
    return [s[i]+h/6*(a[i]+2*b[i]+2*c[i]+d[i]) for i in range(4)]
W=[lambda s:s[0],lambda s:.5-s[0],lambda s:s[0]**2+s[1]**2-1]
def step(s,h=2e-3):
    while True:
        n=rk(s,h)
        if min(w(n) for w in W)<0:
            lo,hi=0,h
            for _ in range(60):
                m=(lo+hi)/2; k=rk(s,m)
                if min(w(k) for w in W)<0: hi=m
                else: lo=m
            k=rk(s,lo); i=min(range(3),key=lambda i:abs(W[i](rk(s,hi))) if W[i](rk(s,hi))<0 else 9)
            nx,ny=[(1,0),(1,0),(k[0],k[1])][i]
            d=2*(k[2]*nx+k[3]*ny)/(nx*nx+ny*ny)
            return i,[k[0],k[1],k[2]-d*nx,k[3]-d*ny]
        s=n
def pcoord(s):  # vel = y(2p,p^2-1)/(1+p^2): p = (1+sin)/cos form
    u,v=s[2]/s[1],s[3]/s[1]; return u/(1-v)
def secC(s):
    p=pcoord(s); a,b=-s[1]/p,s[1]*p
    return (a,b) if b>1 else (1/a,1/b)
def bkl2(z):
    a,b=z; return (a-1,b-1) if b>=2 else (1/(a-1),1/(b-1))
worst=0; inner=[]
for _ in range(12):
    y=1+random.random()*2; th=random.uniform(-1.3,1.3); s=[0,y,y*math.cos(th),y*math.sin(th)]
    z=secC(s)
    for _ in range(4):
        n=0
        while True:
            i,s=step(s)
            if i==0: break
            n+=1
        inner.append(n); w=secC(s); t=bkl2(z)
        worst=max(worst,max(abs(w[j]-t[j])/(1+abs(t[j])) for j in (0,1))); z=w
print('return map vs bklTwo, worst relative error',worst); print('bounces at x=1/2 and |z|=1 between returns',inner)
# orbit statistics with exact rationals-ish: random big rational
from fractions import Fraction
N=4000; q=10**(2*N); x=Fraction(random.randrange(1,q),q); a,b=x.numerator,x.denominator
q0,q1=0,1; dig=[]; S=0
def lg(n): 
    k=max(n.bit_length()-60,0); return math.log(n>>k)+k*math.log(2)
for k in range(N):
    S+=-2*(lg(a)-lg(b)); d,r=divmod(b,a); dig.append(d); q0,q1=q1,d*q1+q0; b,a=a,r
print('levy',S/N,math.pi**2/6/math.log(2)); print('log q_n/n',lg(q1)/N,math.pi**2/12/math.log(2))
for k in (1,2,3): print(k,dig.count(k)/N,math.log2(1+1/(k*(k+2))))
n=20000; A=sum(1/math.sqrt(1-((i+.5)/(2*n))**2) for i in range(n))/(2*n); print('area*2pi',A*2*math.pi,math.pi**2/3)
# contraction 5/6
def P(f,x): return sum((1+x)/((x+m+1)*(x+m+2))*f(1/(x+m+1)) for m in range(20000))
for f in (lambda t:t,lambda t:abs(t-.5),lambda t:abs(t-.8)):
    v=[P(f,i/20) for i in range(21)]; print('lip const of gaussP f',max(abs(v[i+1]-v[i])*20 for i in range(20)))
