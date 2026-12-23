"""Quick test, not a receipt.  The BKL bounce map u -> u - 1, u -> 1/(u - 1) is the Gauss map on eras.  Mayer (1991): its
transfer operator (L_s f)(z) = sum_{n>=1} (z+n)^{-2s} f(1/(z+n)) has det(1 - L_s^2) = Z(s), Selberg's zeta of PSL2(Z),
whose zeros are s = 1/2 + i r at the Maass waves and s = rho/2 at the zeros rho of zeta(2s) (the scattering resonances).
Here: the matrix of L_s on (z-1)^k, |z-1| < 3/2, is
  M_mk = (-1)^(m+k) sum_{t<=k} (-1)^t C(k,t) (2s+t)_m / m! * zeta(2s+t+m, 2),
and the two determinants are evaluated at the known Maass and Riemann points, then their zeros are found.
Run: /usr/local/bin/sage -python bkl_mayer_zeros.py"""
import mpmath as mp, time
mp.mp.dps = 60
K = 56

def dets(s, K=K):
    H = [mp.zeta(2*s+j, 2) for j in range(2*K+1)]
    M = mp.matrix(K, K)
    for k in range(K):
        for t in range(k+1):
            c = (-1)**t*mp.binomial(k, t); poch = mp.mpf(1)
            for m in range(K):
                if m: poch *= (2*s+t+m-1)/m
                M[m, k] += c*poch*H[t+m]
    for m in range(K):
        for k in range(K):
            if (m+k) % 2: M[m, k] = -M[m, k]
    I = mp.eye(K)
    return mp.det(I-M), mp.det(I+M)

t0 = time.time()
a, b = dets(mp.mpf(1)); print(f"s = 1 (Gauss measure, eigenvalue 1): |det(1-L)| = {mp.nstr(abs(a), 3)}, |det(1+L)| = {mp.nstr(abs(b), 5)}   [{time.time()-t0:.1f}s]")
a2, _ = dets(mp.mpf(1), K=40); print(f"  same at K = 40: {mp.nstr(abs(a2), 3)}")

# spectral parameters and parities from LMFDB maass_rigor, level 1 (symmetry 1 = odd, 0 = even), queried 2026-12-23
maass = [("Maass r1, odd ", "9.533695261353557554344235"), ("Maass r2, odd ", "12.17300832467967784952795"),
         ("Maass r3, even", "13.77975135189073894424367"), ("Maass r4, odd ", "14.35850951825981277986694")]
zeros = [("rho1/2", mp.zetazero(1).imag/2), ("rho2/2", mp.zetazero(2).imag/2), ("rho3/2", mp.zetazero(3).imag/2)]
pts = [(n, mp.mpc(.5, mp.mpf(r))) for n, r in maass] + [(n, mp.mpc(.25, g)) for n, g in zeros] + [("control", mp.mpc(.5, 11)), ("control", mp.mpc(.25, 9))]
for name, s in pts:
    a, b = dets(s)
    print(f"{name} s = {mp.nstr(s, 12)}: |det(1-L)| = {mp.nstr(abs(a), 3):>9}  |det(1+L)| = {mp.nstr(abs(b), 3):>9}")
print(f"[{time.time()-t0:.1f}s]")
for name, s in pts[:7]:
    a, b = dets(s); f = (lambda x: dets(x)[0]) if abs(a) < abs(b) else (lambda x: dets(x)[1])
    root = mp.findroot(f, s + mp.mpc(.003, .004), tol=1e-30)
    print(f"zero found from {name}: s = {mp.nstr(root, 16)}  off by {mp.nstr(abs(root-s), 2)}   (det(1{'-' if abs(a) < abs(b) else '+'}L))")
print(f"[{time.time()-t0:.1f}s]")
