"""Quick test: Hartnoll-Yang arXiv:2612.30019, its own numbers recomputed from the Hurwitz integers alone.
Not a receipt.  Run: /usr/local/bin/sage -python hy_adelic_check.py"""
import itertools, math
import numpy as np
from fractions import Fraction
import mpmath as mp

def hurwitz(n):
    """all Hurwitz integers of norm n, as doubled integer coordinates"""
    r = int(math.isqrt(4*n)); out = []
    for par in (0, 1):
        v = [x for x in range(-r, r+1) if (x - par) % 2 == 0]
        for a, b, c in itertools.product(v, repeat=3):
            d2 = 4*n - a*a - b*b - c*c
            if d2 < 0: continue
            d = math.isqrt(d2)
            if d*d != d2 or (d - par) % 2: continue
            out.append((a, b, c, d))
            if d: out.append((a, b, c, -d))
    return out

def wigner(q, j):
    """spin-j matrix of the unit quaternion q/|q| on degree-2j binary forms, in the unitary basis (paper's Phi, eq. 11)"""
    a, b, c, d = np.array(q, float)/np.linalg.norm(q)
    A = np.array([[a+1j*b, c+1j*d], [-c+1j*d, a-1j*b]])
    n = 2*j; M = np.zeros((n+1, n+1), complex)
    for k in range(n+1):
        P = np.array([1+0j])
        for _ in range(n-k): P = np.convolve(P, [A[0, 0], A[1, 0]])
        for _ in range(k):   P = np.convolve(P, [A[0, 1], A[1, 1]])
        for i in range(n+1):
            M[i, k] = P[i]*math.sqrt(math.factorial(n-i)*math.factorial(i)/(math.factorial(n-k)*math.factorial(k)))
    return M

print("Theorem 2.1, #norm-p / 24:", {p: len(hurwitz(p))/24 for p in (2, 3, 5, 7, 11)})

print("\nTable 1: eigenvalues of B_p = (1/24) sum_{N q = p} D^{l/2}(q), as a_p = lambda_p p^{l/2}")
for l in (2, 4, 6, 8, 10, 12, 14):
    j = l//2
    P = sum(wigner(u, j) for u in hurwitz(1))/24
    rk = round(np.trace(P).real)
    if rk == 0:
        print(f" weight {l+2:2d}: no form"); continue
    w, V = np.linalg.eigh((P+P.conj().T)/2); V = V[:, w > .5]
    mats = {p: V.conj().T @ (sum(wigner(q, j) for q in hurwitz(p))/24) @ V for p in (2, 3, 5, 7, 11)}
    _, W = np.linalg.eigh((mats[3]+mats[3].conj().T)/2)
    for i in range(rk):
        lam = {p: (W[:, i].conj() @ mats[p] @ W[:, i]).real for p in mats}
        print(f" weight {l+2:2d}: a_p =", {p: round(lam[p]*p**j, 5) for p in lam},
              " |lam_p| <= 2 sqrt p:", all(abs(lam[p]) <= 2*math.sqrt(p) for p in (3, 5, 7, 11)))
tab = {8: ["4/9", "-42/25", "1016/343", "1092/1331"], 10: ["-52/27", "174/125", "-136/343", "-56148/14641"],
       "14a": ["-68/27", "798/3125", "-433432/117649", "147252/161051"],
       "14b": ["412/243", "-2298/625", "9176/16807", "224052/161051"],
       16: ["2084/729", "18102/15625", "8/117649", "-8717268/1771561"]}
print(" the paper's Table 1 times p^{l/2}:")
for k, r in tab.items():
    l = int(str(k)[:2].rstrip("ab")) - 2
    print("  weight", k, [str(Fraction(x)*p**(l//2)) for x, p in zip(r, (3, 5, 7, 11))])

print("\neqs. 123-125, one time step: tr over l = 6 of (1/24) sum_q D^3(q)/N^s at s = 5 against sum a_n n^{-s-3} from eta(z)^8 eta(2z)^8")
N = 40
co = [0]*(N+1); co[0] = 1
for m in range(1, N+1):
    for step in [m]*8 + ([2*m]*8 if 2*m <= N else []):
        for i in range(N, step-1, -1): co[i] -= co[i-step]
a = [0]+co[:N]
lhs = sum(np.trace(sum(wigner(q, 3) for q in hurwitz(n))).real/24/n**5 for n in range(1, 13))
print("  Hurwitz sum, norms <= 12:", lhs, "  eta quotient:", sum(a[n]/n**8 for n in range(1, 13)), "  a_n:", a[1:8])

mp.mp.dps = 25
zO = lambda s: mp.zeta(s)*mp.zeta(s-1)*(1-2**(1-s))
bd = lambda s: (1-2**(mp.mpf(1)/2-s))**2/(1-2**(-s))*mp.zeta(s-mp.mpf(1)/2)**2
print("\neq. 212, s_star:", mp.findroot(lambda s: bd(s)-abs(zO(s)), 1.87))

print("eq. 159 and the text after 160, tau_c:", end=" ")
z0 = mp.log(abs(mp.zeta(.5)))
best = max(((2*(math.log(abs(mp.fp.zeta(complex(.5, v))))-float(z0))/v**2, v) for v in np.arange(1, 100, .02)), key=lambda t: t[0])
v = mp.findroot(lambda v: mp.diff(lambda x: 2*(mp.log(abs(mp.zeta(.5+1j*x)))-z0)/x**2, v), best[1])
print(mp.nstr(2*(mp.log(abs(mp.zeta(.5+1j*v)))-z0)/v**2, 8), " first jump lands at v =", mp.nstr(v, 8))

print("eq. 198, Kesten-McKay total mass:", [mp.nstr(mp.quad(lambda t: (p+1)/mp.pi*mp.sin(t)**2/(p+mp.mpf(1)/p-2*mp.cos(2*t)), mp.linspace(-mp.pi, mp.pi, 9)), 12) for p in (3, 5, 7)])
pr = mp.mpf(1)/2
for p in range(3, 200000, 2):
    if all(p % d for d in range(3, math.isqrt(p)+1, 2)): pr *= 1+mp.mpf(1)/p**2
print("eq. 142-143, 6/pi^2 from the diagonal: (1/2) prod_{p>2}(1+p^-2) =", mp.nstr(pr, 8), " 6/pi^2 =", mp.nstr(6/mp.pi**2, 8))
