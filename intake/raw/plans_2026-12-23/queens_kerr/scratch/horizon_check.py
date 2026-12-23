# HorizonMetric.lean's definitions evaluated as written: kerr on r = r+ -> horE, horG -> christoffel -> gaussK, and EmbedsR3
import mpmath as mp
mp.mp.dps=30
c,s,d,sq=mp.cos,mp.sin,mp.diff,mp.sqrt
def kerr(M,a,r,t,dt,dr,dth,dph):
    S=r**2+a**2*c(t)**2
    rr=S/(r**2-2*M*r+a**2)*dr**2 if dr else 0     # on the horizon dr = 0 and the coordinate coefficient is singular
    return -(1-2*M*r/S)*dt**2-4*M*r*a*s(t)**2/S*dt*dph+rr+S*dth**2+s(t)**2*(r**2+a**2+2*M*r*a**2*s(t)**2/S)*dph**2
def K(E,G,t):
    ch=lambda u:-d(G,u)/(2*E(u))
    return (d(ch,t)+d(E,t)/(2*E(t))*ch(t)-ch(t)*(d(G,t)/(2*G(t))))/G(t)
print(' D   K(0.9) from metric    closed form          K near pole       4(D-4)/((D-1)D^2)   min over theta of E - (d sqrtG)^2')
for D in ('2.5','3','3.9','4','4.1','6','24'):
    D=mp.mpf(D); M=D/4; a=sq(D-1)/2; R=M+sq(M*M-a*a)
    E=lambda t:kerr(M,a,R,t,0,0,1,0); G=lambda t:kerr(M,a,R,t,0,0,0,1)
    t=mp.mpf('0.9'); cl=2*M*R*(R*R-3*a*a*c(t)**2)/(R*R+a*a*c(t)**2)**3
    m=min(E(u)-d(lambda v:sq(G(v)),u)**2 for u in [mp.pi*k/400 for k in range(1,200)])
    print(mp.nstr(D,3).rjust(4),mp.nstr(K(E,G,t),14).rjust(20),mp.nstr(cl,14).rjust(20),mp.nstr(K(E,G,mp.mpf('1e-4')),8).rjust(16),mp.nstr(4*(D-4)/((D-1)*D*D),8).rjust(16),'  ',mp.nstr(m,4))
