import mpmath as mp
mp.mp.dps = 170
def f_of_phi(phi):
    with mp.workdps(700):
        phi = mp.mpf(phi)
        if phi == 0: return mp.mpf(0)
        c = mp.coth(phi)
        r = (phi*c - 1)*(1 - c**2/3) + mp.mpf(1)/9
    return +r
def integrand(n):
    return lambda eta: mp.e**(-2*eta)*f_of_phi(eta/2)**n
z = mp.zeta
out = {}
for n in range(4,7):
    v = mp.quad(integrand(n), [0, mp.mpf('1e-6'), mp.mpf('1e-3'), mp.mpf('0.1'), 1, 4, 16, 64, 256, mp.inf])
    out[n] = v
    basis = [mp.mpf(1)] + [z(k) for k in range(2, n+2)]
    rel = mp.pslq([v]+basis, maxcoeff=10**22, maxsteps=10**7, tol=mp.mpf(10)**(-140)) if n>0 else None
    print(n, mp.nstr(v, 45), rel, flush=True)
