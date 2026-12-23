# MyersPerry.lean / MyersPerryErgo.lean evaluated as written: mpSlice with the root ergoRad -> mpErgoE, mpErgoG -> christoffel -> gaussK
import mpmath as mp
mp.mp.dps=30
c,s,sq=mp.cos,mp.sin,mp.sqrt
def d(f,x,h=mp.mpf(10)**-7): return (8*(f(x+h)-f(x-h))-(f(x+2*h)-f(x-2*h)))/(12*h)
def slice_(k,mu,a,r,t,dt,dr,dth,dph):
    B=r*r+a*a; S=r*r+a*a*c(t)**2
    return -dt**2+mu*r/(B**k*S)*(dt+a*s(t)**2*dph)**2+(B**k*S/(B**(k+1)-mu*r)*dr**2 if dr else 0)+S*dth**2+B*s(t)**2*dph**2
def rad(k,R,a,mu,t):                  # the root r >= R of statF r = a^2 sin^2, bracketed in [R, (R^2+a^2)/R], then Newton
    f=lambda r:r*r+a*a-mu*r/(r*r+a*a)**k-a*a*s(t)**2
    lo,hi=R,(R*R+a*a)/R
    for _ in range(100):
        m=(lo+hi)/2
        if f(m)<0: lo=m
        else: hi=m
    return (lo+hi)/2
def K(E,G,t):
    ch=lambda u:-d(G,u)/(2*E(u))
    return (d(ch,t)+d(E,t)/(2*E(t))*ch(t)-ch(t)*(d(G,t)/(2*G(t))))/G(t)
def surf(k,R,a):
    mu=(R*R+a*a)**(k+1)/R; r=lambda t:rad(k,R,a,mu,t)
    return (lambda t:slice_(k,mu,a,r(t),t,0,d(r,t),1,0)),(lambda t:slice_(k,mu,a,r(t),t,0,0,0,1))
x,w=[],[]
import numpy as np
for xi,wi in zip(*np.polynomial.legendre.leggauss(20)): x.append(mp.mpf(xi)); w.append(mp.mpf(wi))
for k,R,a in [(0,mp.mpf(1),mp.mpf('0.6')),(1,mp.mpf(1),mp.mpf('0.9')),(2,mp.mpf(1),mp.mpf('1.2')),(3,mp.mpf(1),mp.mpf('1.1'))]:
    E,G=surf(k,R,a)
    I=2*mp.pi*2*mp.pi/4*mp.fsum(wi*K(E,G,mp.pi/4*(1+xi))*sq(E(mp.pi/4*(1+xi))*G(mp.pi/4*(1+xi))) for xi,wi in zip(x,w))   # twice the north half
    ka=((2*k+1)*R*R-a*a)/(2*R*(R*R+a*a)); Om=a/(R*R+a*a)
    print(f'd = {2*k+4}: integral {mp.nstr(I,9)}   4 pi kappa/sqrt(kappa^2+Omega^2) = {mp.nstr(4*mp.pi*ka/sq(ka**2+Om**2),9)}')
k,R=2,mp.mpf(1); a=sq(5); E,G=surf(k,R,a)
print('8D cell, curvature near the pole of the ergosurface:',[mp.nstr(K(E,G,mp.mpf(t)),7) for t in ('0.1','0.01','0.001')],' limit -5/6 =',mp.nstr(-mp.mpf(5)/6,7))
r=rad(k,R,a,mp.mpf(216),mp.pi/2); print('8D cell, equatorial radius over r0:',mp.nstr(r,12),' (thesis: 2.21032007285)')
