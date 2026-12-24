from sage.all import *
import itertools, random
def ricci(g,X):
    n=len(X); gi=g.inverse().simplify_full()
    G=[[[sum(gi[k,l]*(diff(g[j,l],X[i])+diff(g[i,l],X[j])-diff(g[i,j],X[l])) for l in range(n))/2 for j in range(n)] for i in range(n)] for k in range(n)]
    def R(l,k,i,j):
        return diff(G[l][j][k],X[i])-diff(G[l][i][k],X[j])+sum(G[m][j][k]*G[l][i][m]-G[m][i][k]*G[l][j][m] for m in range(n))
    return [[sum(R(l,k,l,j) for l in range(n)) for j in range(n)] for k in range(n)]
def maxerr(g,X,c,pt):
    Rc=ricci(g,X); n=len(X)
    return max(abs(RR((Rc[a][b]-c*g[a,b]).subs(pt))) for a in range(n) for b in range(n))
for n in (0,1,2,3):
  for kk in (1,0,-1,QQ(7)/10):
    d=n+3; X=[var('x%d'%i) for i in range(d)]; r=X[1]; mu=QQ(13)/10; L=QQ(17)/10
    f=kk-mu/r**n+r**2/L**2; conf=1+QQ(kk)/4*sum(x**2 for x in X[2:])
    g=diagonal_matrix(SR,[-f,1/f]+[(r/conf)**2]*(n+1))
    for rr in (QQ(3)/10,QQ(23)/10):
        pt={X[0]:0,r:rr}; pt.update({X[2+i]:QQ(2+i)/10 for i in range(n+1)})
        print('hole d',d,'k',kk,'r',rr,'f',RR(f.subs(pt)),'err',maxerr(g,X,-(d-1)/L**2,pt))
X=[var('x%d'%i) for i in range(3)]; r=X[1]; l=QQ(3)/2; rp=2; rm=QQ(7)/10
M=(rp**2+rm**2)/l**2; J=2*rp*rm/l; N=r**2/l**2-M+J**2/(4*r**2)
g=matrix(SR,[[-N+J**2/(4*r**2),0,-J/2],[0,1/N,0],[-J/2,0,r**2]])
for rr in (QQ(1)/2,1,3): print('btz r',rr,'err',maxerr(g,X,-2/l**2,{X[0]:0,r:rr,X[2]:0}))
for a,b in ((rp,rm),(rm,rp)):
    Om=b/(l*a); Nn=-(g[0,0]+2*Om*g[0,2]+Om**2*g[2,2]); q=N*diff(Nn,r)**2/(4*Nn)
    print('btz kappa',sqrt(RR(q.subs({r:RR(a)+1e-6}))),RR(abs(rp**2-rm**2)/(l**2*a)))
# temperature + action, independent high precision; sphere volume closed form
from mpmath import mp, mpf, quad, sqrt as S, pi, gamma
mp.dps=120
for n in (1,2,3):
  L=mpf('1.7'); G=mpf('0.9')
  for rp in (mpf('0.8'),mpf('2.6')):
    mu=rp**n*(1+rp**2/L**2); F=lambda r,m: 1-m/r**n+r**2/L**2; dF=lambda r,m:n*m/r**(n+1)+2*r/L**2
    T=dF(rp,mu)/(4*pi); e=mpf(10)**-8
    prop=quad(lambda u:2*u/S(F(rp+u*u,mu)),[mpf(10)**-25,S(e)])
    om=2*pi**(mpf(n+2)/2)/gamma(mpf(n+2)/2)
    # trace: K = d_r log sqrt h * sqrt F ; bulk R-2Lam from traces R=-(n+2)(n+3)/L^2, Lam=-(n+1)(n+2)/(2L^2)
    def I(m,b,a,R):
        bulk=(-(n+2)*(n+3)/L**2+(n+1)*(n+2)/L**2)*om*b*(R**(n+2)-a**(n+2))/(n+2)
        K=S(F(R,m))*(dF(R,m)/(2*F(R,m))+(n+1)/R)
        return -bulk/(16*pi*G)-b*om*R**(n+1)*S(F(R,m))*K/(8*pi*G)
    b=1/T; R=mpf(10)**12
    lhs=I(mu,b,rp,R)-I(0,b*S(F(R,mu)/F(R,0)),0,R)
    rho=rp/L; rhs=b*om*L**n/(16*pi*G)*rho**n*(1-rho**2)
    print('n',n,'rp',rp,'cone/2pi',mp.nstr(b*S(F(rp+e,mu))/prop/(2*pi),12),'4piLT-heat',mp.nstr(4*pi*L*T-((n+2)*rho+n/rho),5),'dI',mp.nstr(lhs,12),'claim',mp.nstr(rhs,12))
