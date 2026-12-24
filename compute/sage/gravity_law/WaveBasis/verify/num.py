# conventions behind WaveBasis: D(kt)=d/dt kap, mass constant in t, odd Maass form R=9.5337 (hypLap sign, Hecke, walls)
from mpmath import mp, mpf, mpc, besselk, sin, cos, pi, sqrt, exp, diff, quad, matrix, lu_solve
mp.dps=25
hb=lambda u: exp(-1/(mpf(1)/100-u)) if u<mpf(1)/100 else mpf(0)
kt=lambda t,u: hb(u/t)/t
kap=lambda t,u: -(4/t+u/t)*diff(hb,u/t)-hb(u/t)
for t,u in((mpf('.5'),mpf('.002')),(mpf('.8'),mpf('.005'))):
    a=diff(lambda s:kap(s,u),t); k=lambda v:kt(t,v)
    print('D(kt) vs d/dt kap',a,(u*u+4*u)*diff(k,u,2)+(2*u+4)*diff(k,u))
# uu=2(cosh r-1), dmu=2 pi sinh r dr = pi du
for t in('.2','.5','.9'):
    t=mpf(t);print('mass kap',t, pi*quad(lambda u:kap(t,u),[0,t/200,t/100*mpf('.9999')]))
R=mpf('9.53369526135355755434423523592877032382125639510725198237579');M=10
def W(n,x,y): return sqrt(y)*besselk(mpc(0,R),2*pi*n*y).real*sin(2*pi*n*x)
Q=26;Y=mpf('.6')
def pull(x,y):
    while True:
        x=x-mp.nint(x); r=x*x+y*y
        if r>=1-mpf(10)**-20:return x,y
        x,y=-x/r,y/r
A=matrix(M,M)
pts=[(mpf(2*j-1)/(4*Q),)+pull(mpf(2*j-1)/(4*Q),Y) for j in range(1,Q+1)]
for n in range(1,M+1):
    for l in range(1,M+1):
        s=sum(W(l,x2,y2)*sin(2*pi*n*x) for x,x2,y2 in pts)*2/Q
        A[n-1,l-1]=(sqrt(Y)*besselk(mpc(0,R),2*pi*n*Y).real if n==l else 0)-s
B=matrix(M-1,M-1);c=matrix(M-1,1)
for i in range(1,M):
    c[i-1]=-A[i,0]
    for j in range(1,M):B[i-1,j-1]=A[i,j]
a=[mpf(1)]+list(lu_solve(B,c))
print('a2,a3,a5,a6-a2a3',*[mp.nstr(v,10) for v in(a[1],a[2],a[4],a[5]-a[1]*a[2])])
psi=lambda x,y: sum(a[n-1]*W(n,x,y) for n in range(1,M+1))
x0,y0=mpf('.23'),mpf('1.2')
L=-y0**2*(diff(lambda x:psi(x,y0),x0,2)+diff(lambda y:psi(x0,y),y0,2))
s=mpc('.5',R);print('hypLap/psi',mp.nstr(L/psi(x0,y0),12),'s(1-s)',mp.nstr(s*(1-s),12),'1/4+Im^2',mp.nstr(mpf('.25')+R*R,12))
def f(x,y): return psi(*pull(x,y))
for p in(2,3):
    T=f(p*x0,p*y0)+sum(f((x0+j)/p,y0/p) for j in range(p))
    print('T_p psi/psi',p,mp.nstr(T/psi(x0,y0),10),'sqrt p a_p',mp.nstr(sqrt(p)*a[p-1],10))
print('walls',[mp.nstr(psi(*q)/psi(x0,y0),5) for q in((mpf(0),y0),(mpf('.5'),y0),(mpf('.3'),sqrt(1-mpf('.09'))))])
