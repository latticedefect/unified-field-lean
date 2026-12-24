import sympy as sp, mpmath as mp
# 1. ergosurface total curvature 4*pi*sqrt(1-A^2), by direct quadrature of K dA (not by the boundary formula)
mp.mp.dps=25
def T(A,eps):
    A=mp.mpf(A)
    s=lambda t: mp.sqrt(1-A**2*mp.cos(t)**2)
    E=lambda t: 2*(1+s(t))/s(t)**2
    G=lambda t: 2*mp.sin(t)**2*(1+s(t)+A**2*mp.sin(t)**2)
    f=lambda t: mp.sqrt(G(t))
    fr=lambda t: mp.diff(f,t)/mp.sqrt(E(t))
    KdA=lambda t: -mp.diff(fr,t)
    return 2*mp.pi*mp.quad(KdA,[eps,mp.pi/2,mp.pi-eps])
for A in ('0.2','0.6','0.9'):
    print('T_S A=',A, mp.nstr(T(A,mp.mpf(10)**-6),10), mp.nstr(4*mp.pi*mp.sqrt(1-mp.mpf(A)**2),10))
phi=(1+mp.sqrt(5))/2
A=1/mp.sqrt(phi); print('golden split: sqrt(1-A^2), 1/phi =',mp.nstr(mp.sqrt(1-A**2),12),mp.nstr(1/phi,12))
# 2. extremal K formula
t=sp.symbols('t',positive=True); s=sp.sin(t)
E=2*(1+s)/s**2; G=2*s**2*(1+s+s**2); f=sp.sqrt(G)
K=-sp.diff(sp.diff(f,t)/sp.sqrt(E),t)/sp.sqrt(E)/f
F=(20*s**5+17*s**4+16*s**3-14*s**2-8*s-4)/(8*(s**2+s+1)**2)
print('extremal K residuals', [sp.N((K-F).subs(t,v),15) for v in (sp.Rational(1,3),1,sp.Rational(5,4))], 'equator',sp.nsimplify(F.subs(t,sp.pi/2)),'pole',F.subs(t,0))
# 3. Ricci tensor of the rotating ansatz with free h(r)
T_,r,c,p,a,m=sp.symbols('T r c p a m'); h=sp.Function('h')(r)
S=r**2+a**2*c**2;B=r**2+a**2;D=B-h;v=1-c**2
g=sp.zeros(4); g[0,0]=-(1-h/S); g[0,3]=g[3,0]=-a*h*v/S; g[1,1]=S/D; g[2,2]=S/v; g[3,3]=v*(B+a**2*h*v/S)
det2=sp.simplify(g[0,0]*g[3,3]-g[0,3]**2)
gi=sp.zeros(4); gi[0,0]=sp.simplify(g[3,3]/det2); gi[3,3]=sp.simplify(g[0,0]/det2); gi[0,3]=gi[3,0]=sp.simplify(-g[0,3]/det2); gi[1,1]=D/S; gi[2,2]=v/S
x=[T_,r,c,p]
Gm=[[[sp.together(sum(gi[i,l]*(sp.diff(g[l,j],x[k])+sp.diff(g[l,k],x[j])-sp.diff(g[j,k],x[l])) for l in range(4))/2) for k in range(4)] for j in range(4)] for i in range(4)]
def Ric(j,k): return sum(sp.diff(Gm[i][j][k],x[i])-sp.diff(Gm[i][j][i],x[k])+sum(Gm[i][i][l]*Gm[l][j][k]-Gm[i][k][l]*Gm[l][j][i] for l in range(4)) for i in range(4))
R=sp.zeros(4)
for j in range(4):
    for k in range(j,4): R[j,k]=R[k,j]=Ric(j,k)
hp=sp.diff(h,r)
print('R_cc - (r h\' - h)/(Sigma(1-c^2)) =',sp.simplify(R[2,2]-(r*hp-h)/(S*v)))
sc=sum(gi[i,j]*R[i,j] for i in range(4) for j in range(4)); print("R - h''/Sigma =",sp.simplify(sc-sp.diff(h,r,2)/S))
k=[sp.simplify(R[i,j].subs(h,2*m*r).doit()) for i in range(4) for j in range(i,4)]; print('all 10 Ricci at h=2mr:',k)
mu=sp.symbols('mu'); h8=mu*r/B**2
print('8D slice R_cc =',sp.factor(sp.simplify(R[2,2].subs(h,h8).doit())))
