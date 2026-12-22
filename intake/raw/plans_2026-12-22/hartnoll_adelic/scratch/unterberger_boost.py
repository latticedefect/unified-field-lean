# Quick test for UnterbergerTower.lean on a real Maass form: LMFDB 1.0.1.1.1, the first odd level-1 Maass cusp form,
# R = 9.53369526135..., 1000 Hecke-normalised coefficients (c(1) = 1, T_p psi = c(p) psi with
# T_p f(z) = p^{-1/2} [f(pz) + sum_{j<p} f((z + j)/p)]).
# psi(x + iy) = sum_{n>=1} c(n) sqrt(y) K_{iR}(2 pi n y) sin(2 pi n x).
# 1. Unterberger's terms: U^i psi(z0) against the tower identity c_{i+1} psi(z0) - c_i (R psi)(z0) of lowerOp_pow_tower,
#    and R^j U^i psi(z0) on a grid (the weak Theorem 8.4 on this form).
# 2. The boost toward the boundary: the horocycle mass m(y) = int_0^1 |psi(x + iy)|^2 dx as y -> 0.
# Run: sage -python unterberger_boost.py
import os
import mpmath as mp

mp.mp.dps = 25
here = os.path.dirname(os.path.abspath(__file__))
c = [mp.mpf(s) for s in open(os.path.join(here, 'maass_1.0.1.1.1.csv')).read().strip().split(',')]
R = mp.mpf('9.53369526135355755434423523592877032382125639510725')
N = len(c)

def K(x):
    return mp.re(mp.besselk(1j * R, x))

def psi(z):
    x, y = mp.re(z), mp.im(z)
    s = mp.mpf(0)
    for n in range(1, N + 1):
        a = 2 * mp.pi * n * y
        if a > R + 60:
            break
        s += c[n - 1] * mp.sqrt(y) * K(a) * mp.sin(2 * mp.pi * n * x)
    return s

p = 2
b = c[p - 1]
sp = mp.sqrt(p)

def Rop(f):
    return lambda z: f(p * z) / sp

def Uop(f):
    return lambda z: sum(f((z + j) / p) for j in range(p)) / sp

z0 = mp.mpc('0.1234', '0.9')
print('form 1.0.1.1.1, R =', mp.nstr(R, 12), ', p =', p, ', b_p = c(p) =', mp.nstr(b, 12))
T = Rop(psi)(z0) + Uop(psi)(z0)
print('check T psi = b psi at z0:', mp.nstr(T, 12), 'vs', mp.nstr(b * psi(z0), 12))

# tower c_k: c_0 = 1, c_1 = b, c_{k+2} = b c_{k+1} - c_k
cs = [mp.mpf(1), b]
for k in range(10):
    cs.append(b * cs[-1] - cs[-2])
th = mp.acos(b / 2)
print('rotation angle theta = arccos(b/2) =', mp.nstr(th, 10), '; |c_k| <= 1/|sin theta| =', mp.nstr(1 / abs(mp.sin(th)), 8))
print('c_k, k = 0..10:', [mp.nstr(t, 6) for t in cs[:11]])

print('\n1. U^i psi(z0) directly vs c_{i+1} psi(z0) - c_i R psi(z0):')
f = psi
psi0, Rpsi0 = psi(z0), Rop(psi)(z0)
for i in range(1, 7):
    f = Uop(f)
    direct = f(z0)
    tower = cs[i] * psi0 - cs[i - 1] * Rpsi0
    print('  i = %d  direct %s  tower %s  diff %s' % (i, mp.nstr(direct, 12), mp.nstr(tower, 12),
                                                     mp.nstr(direct - tower, 3)))

print('\n   R^j U^i psi(z0) = c_i R^j psi(z0) - c_{i-1} R^{j+1} psi(z0), |.| on the grid j, i = 0..8:')
Rj = [psi0]
g = psi
for j in range(1, 10):
    g = Rop(g)
    Rj.append(g(z0))
for j in range(0, 9):
    row = []
    for i in range(0, 9):
        v = Rj[j] if i == 0 else cs[i] * Rj[j] - cs[i - 1] * Rj[j + 1]
        row.append(mp.nstr(abs(v), 3))
    print('  j = %d:' % j, ' '.join(row))

print('\n2. horocycle mass m(y) = (1/2) sum_n c(n)^2 y K_{iR}(2 pi n y)^2 (Parseval):')
def mass(y):
    s = mp.mpf(0)
    for n in range(1, N + 1):
        a = 2 * mp.pi * n * y
        if a > R + 60:
            break
        s += c[n - 1] ** 2 * y * K(a) ** 2
    return s / 2, n
for y in ['1', '0.5', '0.2', '0.1', '0.05', '0.02', '0.01', '0.005']:
    m, nmax = mass(mp.mpf(y))
    print('  y = %-6s m(y) = %s   (terms used up to n = %d)' % (y, mp.nstr(m, 8), nmax))
