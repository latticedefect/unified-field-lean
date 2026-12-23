# The Lean definitions of ErgoMetric.lean and SurfaceCurvature.lean transcribed literally and evaluated numerically:
# kerr -> ergoE, ergoG -> christoffel -> gaussK -> integral, against 4 pi sqrt(1 - (a/M)^2), and K against the classical formula on PNL's (9).
import mpmath as mp
mp.mp.dps=30
c,s,d,sq=mp.cos,mp.sin,mp.diff,mp.sqrt
def kerr(M,a,r,t,dt,dr,dth,dph):
    S=r**2+a**2*c(t)**2
    return -(1-2*M*r/S)*dt**2-4*M*r*a*s(t)**2/S*dt*dph+S/(r**2-2*M*r+a**2)*dr**2+S*dth**2+s(t)**2*(r**2+a**2+2*M*r*a**2*s(t)**2/S)*dph**2
R=lambda M,a:(lambda t:M+sq(M**2-a**2*c(t)**2))
E=lambda M,a:(lambda t:kerr(M,a,R(M,a)(t),t,0,d(R(M,a),t),1,0))
G=lambda M,a:(lambda t:kerr(M,a,R(M,a)(t),t,0,0,0,1))
def K(E,G,t):
    ch=lambda u:-d(G,u)/(2*E(u))
    return (d(ch,t)+d(E,t)/(2*E(t))*ch(t)-ch(t)*(d(G,t)/(2*G(t))))/G(t)
def classicalK(A,t):          # the classical -f''/f of PNL's printed metric (9)
    X=lambda u:1+sq(1-A*A*c(u)**2); e=lambda u:2*X(u)/(X(u)-1)**2; f=lambda u:sq(2*s(u)**2*(X(u)+A*A*s(u)**2))
    g=lambda u:d(f,u)/sq(e(u)); return -d(g,t)/sq(e(t))/f(t)
M=mp.mpf('1.3')
for A in ('0.3','0.8','0.99'):
    a=mp.mpf(A)*M; e,g=E(M,a),G(M,a)
    x,w=zip(*mp.calculus.quadrature.GaussLegendre(mp.mp).calc_nodes(4,60))
    I=2*mp.pi*mp.pi/2*sum(wi*K(e,g,mp.pi/2*(1+xi))*sq(e(mp.pi/2*(1+xi))*g(mp.pi/2*(1+xi))) for xi,wi in zip(x,w))
    t=mp.mpf('0.7')
    print('a/M',A,' integral',mp.nstr(I,12),' 4pi sqrt(1-A^2)',mp.nstr(4*mp.pi*sq(1-mp.mpf(A)**2),12),
          ' K(0.7)',mp.nstr(K(e,g,t),12),mp.nstr(classicalK(mp.mpf(A),t)/M**2,12))
print('static limit g_tt at a/M=0.8, theta=0.7:',mp.nstr(kerr(M,mp.mpf('0.8')*M,R(M,mp.mpf('0.8')*M)(mp.mpf('0.7')),mp.mpf('0.7'),1,0,0,0),5))
