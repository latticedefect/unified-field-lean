"""Odd Hecke–Maaß waves of the modular table by Hejhal's method, ported from scripts/galleryview.py ("waves on the table").

psi(z) = sum_n c_n sqrt(y) K_{iR}(2 pi n y) sin(2 pi n x), c_1 = 1, odd under x -> -x, invariant under SL(2, Z). Hejhal: psi at the
points of height Y below the domain equals psi at their images in it; solve for the c_n at a trial R, and refine R until the Hecke
relation c_2 c_3 = c_6 holds. Checks: c_4 = c_2^2 - 1, and the Hecke clause psi(pz) + sum_j psi((z + j)/p) = sqrt(p) c_p psi(z).
"""
import math
import numpy as np

_T = None


def kbess(R, x):
    """K_{iR}(x) = int_0^inf exp(-x cosh t) cos(R t) dt, by the trapezoid rule (exponentially accurate here); x may be an array."""
    x = np.atleast_1d(np.asarray(x, dtype=float))
    tmax = math.acosh(1 + 60.0 / max(1e-9, x.min()))
    n = int(tmax / 0.004) + 1
    t = np.linspace(0.0, tmax, n)
    w = np.full(n, t[1] - t[0])
    w[0] = w[-1] = (t[1] - t[0]) / 2
    E = np.exp(-np.outer(x, np.cosh(t)))
    return E @ (w * np.cos(R * t))


def reduce(x, y):
    """The image of x + iy in the standard domain |x| <= 1/2, |z| >= 1."""
    for _ in range(200):
        x = x - math.floor(x + 0.5)
        r = x * x + y * y
        if r >= 1 - 1e-15:
            return x, y
        x, y = -x / r, y / r
    return x, y


def solve(R, M=None, Y=0.6):
    if M is None:
        M = math.ceil((math.pi * R / 2 + 34) / (2 * math.pi * Y))
    Q = M + 6
    xs = [(m + 0.5) / (2 * Q) for m in range(Q)]
    pts = [reduce(x, Y) for x in xs]
    n = np.arange(1, M + 1)
    kY = math.sqrt(Y) * kbess(R, 2 * math.pi * n * Y)
    kz = np.array([[math.sqrt(ys) * v * math.sin(2 * math.pi * l * xsr) for l, v in zip(n, kbess(R, 2 * math.pi * n * ys))]
                   for (xsr, ys) in pts])                                  # Q x M
    sn = np.array([[math.sin(2 * math.pi * k * x) for x in xs] for k in n])  # M x Q
    V = np.diag(kY) - 2.0 / Q * (sn @ kz)                                   # M x M
    A, b = V[1:, 1:], -V[1:, 0]
    c = np.linalg.solve(A, b)
    return np.concatenate([[1.0], c])


def refine(R0, steps=30):
    h = lambda R: (lambda c: c[1] * c[2] - c[5])(solve(R))
    a, b = R0 - 1e-3, R0 + 1e-3
    fa, fb = h(a), h(b)
    for _ in range(steps):
        m = b - fb * (b - a) / (fb - fa)
        a, fa, b, fb = b, fb, m, h(m)
        if abs(b - a) < 1e-13:
            break
    return b, solve(b)


def psi(R, c, x, y):
    x, y = reduce(x, y)
    n = np.arange(1, len(c) + 1)
    return math.sqrt(y) * float(np.sum(c * kbess(R, 2 * math.pi * n * y) * np.sin(2 * math.pi * n * x)))


def grid(R, c, xs, ys):
    """psi on a grid of points of the domain (no reduction needed there), rows = ys."""
    n = np.arange(1, len(c) + 1)
    S = np.sin(2 * math.pi * np.outer(n, xs))                               # M x NX
    out = np.empty((len(ys), len(xs)))
    for j, y in enumerate(ys):
        k = c * kbess(R, 2 * math.pi * n * y)
        out[j] = math.sqrt(y) * (k @ S)
    return out


def checks(R, c):
    rel4 = abs(c[3] - (c[1] ** 2 - 1))
    rel6 = abs(c[1] * c[2] - c[5])
    pts = [(0.13, 1.21), (0.31, 1.07), (0.22, 1.6), (0.41, 0.98)]
    scale = max(abs(psi(R, c, x, y)) for x, y in pts)                       # psi's own size (c_1 = 1 makes it ~ e^{-pi R/2})
    worst = 0.0
    for (x, y) in pts:
        f = psi(R, c, x, y)
        for p in (2, 3):
            s = psi(R, c, p * x, p * y) + sum(psi(R, c, (x + j) / p, y / p) for j in range(p))
            worst = max(worst, abs(s - math.sqrt(p) * c[p - 1] * f) / scale)
    return {'c4_minus_c2sq_plus1': rel4, 'c2c3_minus_c6': rel6, 'hecke_clause_rel': worst}


if __name__ == '__main__':
    import mpmath
    for (R, x) in [(9.5337, 3.7), (9.5337, 12.0), (20.1, 8.0)]:
        print('K check', R, x, kbess(R, x)[0], float(mpmath.besselk(1j * R, x).real))
    for R0 in (9.5337, 14.3585):
        R, c = refine(R0)
        print(f'R = {R:.12f}', 'c2..c4', c[1:4].round(6), checks(R, c))
