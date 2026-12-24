# Independent check: Christoffel symbols built from Defs.lean's formula with exact sympy derivatives of kerrBL / kerrIn.
import sympy as sp, numpy as np
t,r,th,ph,M,a=sp.symbols('t r th ph M a',real=True); X=[t,r,th,ph]
S=r**2+a**2*sp.cos(th)**2; D=r**2-2*M*r+a**2; s2=sp.sin(th)**2
g00=-(1-2*M*r/S); g03=-(2*M*r*a*s2/S); g33=s2*(r**2+a**2+2*M*r*a**2*s2/S)
BL=sp.Matrix([[g00,0,0,g03],[0,S/D,0,0],[0,0,S,0],[g03,0,0,g33]])
IN=sp.Matrix([[g00,1,0,g03],[1,0,0,-a*s2],[0,0,S,0],[g03,-a*s2,0,g33]])
def mk(G):
    gf=sp.lambdify((r,th,M,a),G,'numpy'); df=[sp.lambdify((r,th,M,a),G.diff(x),'numpy') for x in X]
    def ga(x,M_,a_): return np.array(gf(x[1],x[2],M_,a_),float)
    def acc(x,v,M_,a_):
        g=ga(x,M_,a_); d=np.array([np.array(f(x[1],x[2],M_,a_),float) for f in df]) # d[l][i][j]
        gi=np.linalg.inv(g)
        F=np.einsum('ijl,i,j->l',d,v,v)+np.einsum('jil,i,j->l',d,v,v)-np.einsum('lij,i,j->l',d,v,v)
        return -0.5*gi@F
    return ga,acc
gB,aB=mk(BL); gI,aI=mk(IN)
rng=np.random.default_rng(1)
# 1. principal rays: vel ((r^2+a^2)/D, e, 0, a/D), acceleration = e * d/dr
for M_,a_ in [(1,.6),(1,-.6),(1,1.3),(1,1.)]:
  for e in (1,-1):
    for r_ in (0.7,2.9,5.):
      x=np.array([0,r_,.8,0]); f=lambda q:np.array([(q*q+a_*a_)/(q*q-2*M_*q+a_*a_),e,0,a_/(q*q-2*M_*q+a_*a_)])
      v=f(r_); h=1e-5; ac=e*(f(r_+h)-f(r_-h))/(2*h)
      print('ray',M_,a_,e,r_,'null %.1e'%(v@gB(x,M_,a_)@v),'geod %.1e'%np.abs(ac-aB(x,v,M_,a_)).max())
x=np.array([0,-.4,.8,0]); v=np.array([0,-1.,0,0]); print('ingoing ray r<0',np.abs(aI(x,v,1,.6)).max(), 'at r+',np.abs(aI(np.array([0,1.8,.8,0]),v,1,.6)).max())
# 2. photon orbits
for a_ in (0.,.3,.9,1.,1.5):
  roots=[z.real for z in np.roots([1,-6,9,-4*a_*a_]) if abs(z.imag)<1e-7]
  for r0 in roots:
    if abs(r0)<1e-9: continue
    q=(3*r0*r0+a_*a_)**-.5
    res=[]
    for O in (q,-q):
      x=np.array([0,r0,np.pi/2,0]); v=np.array([1,0,0,O]); res.append((round(O,6),'%.1e'%abs(v@gI(x,1,a_)@v),'%.1e'%np.abs(aI(x,v,1,a_)).max()))
    print('photon a',a_,'r0',round(r0,6),res)
# off the curve r0(r0-3)^2=4a^2, best residual over Omega must stay away from 0
for a_,r0 in ((.5,3.),(.5,2.5),(0.,4.)):
  x=np.array([0,r0,np.pi/2,0]); print('off-curve',a_,r0,min(abs(np.array([1,0,0,O])@gB(x,1,a_)@np.array([1,0,0,O]))+np.abs(aB(x,np.array([1,0,0,O]),1,a_)).max() for O in np.linspace(-1,1,20001)))
# 3. conserved quantities along an RK4 geodesic, with the Lean definitions
def cons(x,v,M_,a_):
  p=gB(x,M_,a_)@v; E,L,mu=-p[0],p[3],-(v@p); s,c=np.sin(x[2]),np.cos(x[2])
  K=p[2]**2+(a_*E*s-L/s)**2+mu*a_**2*c**2; S_=x[1]**2+a_**2*c*c; D_=x[1]**2-2*M_*x[1]+a_**2
  R=(E*(x[1]**2+a_**2)-a_*L)**2-D_*(K+mu*x[1]**2)-(S_*v[1])**2
  return np.array([E,L,mu,K,R])
def rk(x,v,M_,a_,h,n,acc=aB):
  y=np.concatenate([x,v]); f=lambda y:np.concatenate([y[4:],acc(y[:4],y[4:],M_,a_)]); out=[y]
  for _ in range(n):
    k1=f(y);k2=f(y+h/2*k1);k3=f(y+h/2*k2);k4=f(y+h*k3); y=y+h/6*(k1+2*k2+2*k3+k4); out.append(y)
    if y[1]<M_+max(M_**2-a_**2,0)**.5+.1: break
  return np.array(out)
Y=rk(np.array([0,8.,1.1,0]),np.array([1.3,-.05,.03,.048]),1,.8,.02,4000)
c=np.array([cons(y[:4],y[4:],1,.8) for y in Y]); print('E L mu K start',c[0]); print('drift',np.abs(c-c[0]).max(0),'r range',Y[:,1].min(),Y[:,1].max(),'theta range',Y[:,2].min(),Y[:,2].max())
# 4. Schwarzschild: circle L^2(r0-3)=r0^2, perturbed rdot=-1e-3
for r0 in (5.,5.9,6.,6.5,8.):
  L=(r0*r0/(r0-3))**.5; f=1-2/r0; w=-1e-3; ut=((1+L*L/r0**2+w*w/f)/f)**.5
  Y=rk(np.array([0,r0,np.pi/2,0]),np.array([ut,w,0,L/r0**2]),1,0.,.1,20000)
  R=Y[:,1]; bad=np.where(~(R>2.1))[0]; n=bad[0] if len(bad) else len(R)
  print('circle',r0,'circ residual %.1e'%np.abs(aB(np.array([0,r0,np.pi/2,0]),np.array([(r0/(r0-3))**.5,0,0,L/r0**2]),1,0.)).max(),'min r',np.nanmin(R[:n]),'max r',np.nanmax(R[:n]),'plunges' if len(bad) else 'bounded')
