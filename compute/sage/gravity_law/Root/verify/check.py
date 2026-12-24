# Quick checks of Root's closed formulas.
from mpmath import mp, mpf, matrix, hankel2, pi, sqrt, exp, cos, sin, quad, diff, inverse
mp.dps=30
# 1 g^{rr} in ingoing Kerr (standard form), written from the ingoing line element, against Delta/Sigma
def gin(M,a,r,th):
    S=r*r+a*a*cos(th)**2; s2=sin(th)**2; h=2*M*r/S
    g=matrix(4,4) # v,r,th,phi
    g[0,0]=-(1-h); g[0,1]=g[1,0]=1; g[0,3]=g[3,0]=-h*a*s2; g[1,3]=g[3,1]=-a*s2; g[2,2]=S
    g[3,3]=(r*r+a*a+h*a*a*s2)*s2
    return g,S
for M,a,r,th in [(1,.7,1.3,.8),(2,1.9,-3,1.1),(1,0,2,1),(1,.6,1.8,.4),(1,.6,.2,.4)]:
    M,a,r,th=map(mpf,(M,a,r,th)); g,S=gin(M,a,r,th)
    print('g^rr - Delta/Sigma', mp.nstr(inverse(g)[1,1]-(r*r-2*M*r+a*a)/S,5), 'value', mp.nstr(inverse(g)[1,1],5))
# 2 couplings: (g^2 (n+1)/2L) e^{-tau} and g^-4 with g^2=hbar e^tau, against the lattice of H=1/2 int(pi^2+e^{-2tau} z_theta^2)
for hb,L,n,tau in [(.3,2.,4,.7),(1.7,6.28,11,-1.2)]:
    hb,L,tau=map(mpf,(hb,L,tau)); a=L/(n+1); G2=hb*exp(tau)
    # H/hbar: kinetic coefficient of -Laplacian hbar/(2a); gradient coefficient e^{-2tau}/(2 a hbar)
    print('kin',mp.nstr(exp(-tau)*G2*(n+1)/(2*L)-hb/(2*a),5),'grad',mp.nstr(exp(-tau)*G2*(n+1)/(2*L)*G2**-2-exp(-2*tau)/(2*a*hb),5))
# 3 the wavy solution: f''=-e^{-2tau} f for f=int cos(e^-tau sin phi); so P=-tau+f cos th solves P_tt=e^{-2t}P_thth
f=lambda t: quad(lambda p: cos(exp(-t)*sin(p)),[0,pi,2*pi])
for t in (mpf(0),mpf('.8'),mpf(7)): print('mode',mp.nstr(diff(f,t,2)+exp(-2*t)*f(t),5),mp.nstr(f(t),8))
# 4 Kakutani for the free field, literal field and field rescaled by e^{-tau/2}
var=lambda k,t: abs(sqrt(pi)/2*hankel2(0,k*t))**2
t0,t1=mpf(1),exp(mpf(-1)); s=u=mpf(0)
for k in range(1,1001):
    r=var(k,t1)/var(k,t0); s+=(r-1)**2; u+=(r/exp(1)-1)**2
    if k in (10,100,1000): print('sum',k,'literal',mp.nstr(s,8),'rescaled',mp.nstr(u,8))
