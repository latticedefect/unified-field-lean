#!/opt/homebrew/bin/python3
"""sections_search.py: job A step 1 of intake/raw/plans_2026-12-25/rank33_search/NOTES.md.

Exhaustive search over F_p for the integral sections (P.O = 0, i.e. x of degree <= 4, y of degree <= 6) of the rank-17
elliptic fibration of the K3 surface X_1152 over Q(T) (ICARM #4239's commentary):

    y^2 + (L x + B) y = x (x + D)(x + E),  B = pE + qD + pq(L - p - q).

A polynomial x(T) of degree <= 4 is the x-coordinate of a section iff f = (Lx + B)^2 + 4x(x + D)(x + E) (degree <= 12) is a
square in F_p[T].  Filter: f(t) must be a square in F_p at every t in P^1(F_p) (at infinity the weighted leading
coefficients), then an exact polynomial square root.  Over F_p the rank can exceed 17, so the output is only the list of
F_p-sections; sections_lift.sage keeps those that lift to Q.

Usage: sections_search.py p [workers] [json_out]   (merges {"search": {p: ...}} into json_out, default stdout only)
"""
import sys, json, time
import numpy as np
from multiprocessing import Pool

# the family, coefficient lists low -> high
L = [32416, -828066, 466548]
Pp = [103008, -1076788, -478380]
Qq = [81622, -180205, 82612]
D = [-53374213248, 239872553168, 11566653808, -91335649060, -26666192028]
E = [-24372268764, 76235905664, -104259187849, 118525002574, -47423161625]


def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b):
                r[i + j] += u * v
    return r


def pscale(a, c):
    return [c * u for u in a]


def coeff(a, i):
    return a[i] if 0 <= i < len(a) else 0


# B = pE + qD + pq(L - p - q)
B = padd(padd(pmul(Pp, E), pmul(Qq, D)), pmul(pmul(Pp, Qq), padd(L, pscale(padd(Pp, Qq), -1))))
assert len(B) == 7


def mod(a, p):
    r = [u % p for u in a]
    while len(r) > 1 and r[-1] == 0:
        r.pop()
    return r


def peval(a, t, p):
    s = 0
    for u in reversed(a):
        s = (s * t + u) % p
    return s


def fpoly(x, p):
    """f = (Lx + B)^2 + 4 x (x + D)(x + E) mod p, coefficient list."""
    lxb = padd(pmul(L, x), B)
    f = padd(pmul(lxb, lxb), pscale(pmul(pmul(x, padd(x, D)), padd(x, E)), 4))
    return [u % p for u in f]


def sqrt_mod(a, p):
    a %= p
    for r in range(p):
        if r * r % p == a:
            return r
    return None


def poly_sqrt(f, p):
    """g with g^2 = f in F_p[T], or None."""
    f = mod(f, p)
    if f == [0]:
        return [0]
    d2 = len(f) - 1
    if d2 % 2:
        return None
    d = d2 // 2
    lc = sqrt_mod(f[-1], p)
    if lc is None:
        return None
    g = [0] * (d + 1)
    g[d] = lc
    inv2lc = pow(2 * lc, p - 2, p)
    for k in range(d - 1, -1, -1):
        s = sum(g[i] * g[d + k - i] for i in range(k + 1, d + 1) if 0 <= d + k - i <= d)
        g[k] = (f[d + k] - s) * inv2lc % p
    if mod(pmul(g, g), p) != f:
        return None
    return g


def tables(p):
    """S[t][x] = 1 iff f_t(x) is a square (or 0) in F_p; t = 0..p-1, and t = p for infinity (weighted top coefficients)."""
    sq = np.zeros(p, dtype=bool)
    sq[[(r * r) % p for r in range(p)]] = True
    xs = np.arange(p, dtype=np.int64)
    S = np.zeros((p + 1, p), dtype=bool)
    for t in range(p + 1):
        if t < p:
            Lt, Bt, Dt, Et = (peval(a, t, p) for a in (L, B, D, E))
        else:
            Lt, Bt, Dt, Et = coeff(L, 2) % p, coeff(B, 6) % p, coeff(D, 4) % p, coeff(E, 4) % p
        f = ((Lt * xs + Bt) ** 2 + 4 * xs * (xs + Dt) % p * (xs + Et)) % p
        S[t] = sq[f]
    return S


_G = {}


def _init(p):
    S = tables(p)
    good0 = np.nonzero(S[0])[0]            # c0 allowed by the fiber at t = 0
    c2, c1, c0 = np.meshgrid(np.arange(p), np.arange(p), good0, indexing="ij")
    c2, c1, c0 = c2.ravel().astype(np.int64), c1.ravel().astype(np.int64), c0.ravel().astype(np.int64)
    # partial values c2 t^2 + c1 t + c0 mod p for t = 1..p-1, as int16
    part = np.empty((p, c0.size), dtype=np.int16)
    for t in range(1, p):
        part[t] = ((c2 * (t * t % p) + c1 * t + c0) % p).astype(np.int16)
    _G.update(p=p, S=S, c2=c2, c1=c1, c0=c0, part=part)


def _work(c4):
    p, S, part = _G["p"], _G["S"], _G["part"]
    c2, c1, c0 = _G["c2"], _G["c1"], _G["c0"]
    order = list(range(1, p))
    out = []
    for c3 in range(p):
        cur = None
        for t in order:
            base = (c4 * pow(t, 4, p) + c3 * pow(t, 3, p)) % p
            if cur is None:
                v = (part[t].astype(np.int32) + base) % p
                cur = np.nonzero(S[t][v])[0]
            else:
                v = (part[t][cur].astype(np.int32) + base) % p
                cur = cur[S[t][v]]
            if cur.size == 0:
                break
        if cur is None or cur.size == 0:
            continue
        for i in cur.tolist():
            x = [int(c0[i]), int(c1[i]), int(c2[i]), c3, c4]
            g = poly_sqrt(fpoly(x, p), p)
            if g is None:
                continue
            # y = (-(Lx + B) + g) / 2
            lxb = padd(pmul(L, x), B)
            inv2 = pow(2, p - 2, p)
            y = [((-coeff(lxb, i2) + coeff(g, i2)) * inv2) % p for i2 in range(7)]
            out.append((x, y))
    return out


def search(p, workers=4):
    S = tables(p)
    c4s = [c for c in range(p) if S[p][c]]
    with Pool(workers, initializer=_init, initargs=(p,)) as pool:
        res = pool.map(_work, c4s, chunksize=1)
    secs = [s for r in res for s in r]
    return secs


def check(x, y, p):
    """y^2 + (Lx + B) y - x(x + D)(x + E) = 0 in F_p[T]."""
    lhs = padd(pmul(y, y), pmul(padd(pmul(L, x), B), y))
    rhs = pmul(pmul(x, padd(x, D)), padd(x, E))
    return all(u % p == 0 for u in padd(lhs, pscale(rhs, -1)))


if __name__ == "__main__":
    p = int(sys.argv[1])
    workers = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    out = sys.argv[3] if len(sys.argv) > 3 else None
    t0 = time.time()
    secs = search(p, workers)
    assert all(check(x, y, p) for x, y in secs)
    dt = time.time() - t0
    print("p = %d: %d sections with x of degree <= 4 over F_p (one of each pair +-P), %.1f s" % (p, len(secs), dt),
          flush=True)
    rec = {"p": p, "count_x": len(secs), "seconds": round(dt, 1),
           "sections_mod_p": [{"x": x, "y": y} for x, y in secs]}
    if out:
        try:
            with open(out) as fh:
                J = json.load(fh)
        except FileNotFoundError:
            J = {}
        J.setdefault("search", {})[str(p)] = rec
        with open(out, "w") as fh:
            json.dump(J, fh, indent=1)
    else:
        print(json.dumps(rec))
