# curvature read off the two surfaces' metrics (paper's (6), (9)), against the closed forms on the rungs D = q + 1
import mpmath as mp
mp.mp.dps=40
def K(kind,A,t):
    x=1+mp.sqrt(1-A*A)
    if kind=='H':
        E=lambda s:x*x+A*A*mp.cos(s)**2; G=lambda s:mp.sin(s)**2*(2*x+2*x*A*A*mp.sin(s)**2/E(s))
    else:
        X=lambda s:1+mp.sqrt(1-A*A*mp.cos(s)**2); E=lambda s:2*X(s)/(X(s)-1)**2; G=lambda s:2*mp.sin(s)**2*(X(s)+A*A*mp.sin(s)**2)
    f=lambda s:mp.sqrt(G(s)); fr=lambda s:mp.diff(f,s)/mp.sqrt(E(s))
    return -mp.diff(fr,t)/mp.sqrt(E(t))/f(t)          # units m = 1
t=mp.mpf(10)**-6
print('  D   T_S/4pi=(D-2)/D  horizon K_pole (metric)   4(D-4)/((D-1)D^2)   ergo K_pole (metric)')
for D in (3,4,6,8,12,14,16,24):
    M=mp.mpf(D)/4; A=2*mp.sqrt(D-1)/D
    print(f'{D:3d}   {mp.nstr(mp.mpf(D-2)/D,8):12s}   {mp.nstr(K("H",A,t)/M**2,12):22s}  {mp.nstr(mp.mpf(4)*(D-4)/((D-1)*mp.mpf(D)**2),12):18s}  {mp.nstr(K("S",A,t)/M**2,10)}')
r=mp.findroot(lambda A:K('S',A,t),(mp.mpf('0.5'),mp.mpf('0.55')),solver='anderson',tol=1e-18)
s=(1+mp.sqrt(1-r*r))/r; print('ergosurface pole curvature changes sign at A =',mp.nstr(r,10),' i.e. q =',mp.nstr(s*s,10))
# Weyl invariant at the horizon's pole against 6 e^{-3 i psi}/(M r+^3), e^{i psi} = (sqrt q + i)^2/(q+1)
for q in (2,3,5):
    M=mp.mpf(q+1)/4; a=mp.sqrt(q)/2; rp=mp.mpf(q)/2
    print('q',q,'W1(pole)',mp.nstr(48*M**2/(rp+1j*a)**6,12),' ',mp.nstr(6/(M*rp**3)*((mp.sqrt(q)-1j)**2/(q+1))**3,12))
