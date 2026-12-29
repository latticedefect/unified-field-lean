#!/usr/bin/env python3
"""compute/flux_relax.py: let a steady flux through a sheet of SU(2) links go, and see where it comes to rest.

Tom 2026-12-29: "Follow one glug / Relax one unit of flux on a block; see if it settles into one face per place".
A steady flux of q units: every face of the sheet 0,1 turns by h = q pi / L^2. The links get a small random kick and then run down the slope of the action
(U -> exp(-e grad) U), with no noise: this is the classical motion, not the lattice at a coupling.
  closed()  the block (Z/L)^d with its sides glued. The sign (-1)^q that the units leave on one face of each parallel sheet is free in the action.
  held()    the block [0, L]^4 with every link on its boundary held at the steady flux.
Floating point, not Lean. The way down that is proved is RH.GlugRest.settles; the record is dag/plans/2026-12-23_missing_joins.md, "One unit of steady flux drains".
Run with /opt/homebrew/bin/python3 (numpy); about a minute."""
import itertools
import math

import numpy as np

RNG = np.random.default_rng(1)


def mul(a, b):
    p, q, r, s = np.moveaxis(a, -1, 0); t, u, v, w = np.moveaxis(b, -1, 0)
    return np.stack([p * t - q * u - r * v - s * w, p * u + q * t + r * w - s * v, p * v - q * w + r * t + s * u, p * w + q * v - r * u + s * t], -1)


def inv(a): return a * np.array([1., -1, -1, -1])


def ex(v):
    t = np.sqrt((v * v).sum(-1, keepdims=True)); return np.concatenate([np.cos(t), v * np.sinc(t / np.pi)], -1)


def sh(U, m, s=1): return np.roll(U, -s, axis=m)
def face(U, m, n): return mul(mul(U[m], sh(U[n], m)), mul(inv(sh(U[m], n)), inv(U[n])))


def grad(U, w):
    F = np.zeros(U.shape[:-1] + (3,))
    for (m, n), s in w.items():
        P = face(U, m, n) * s[..., None]; F[m] += P[..., 1:]; F[n] -= P[..., 1:]
        F[n] += sh(mul(mul(inv(U[m]), P), U[m])[..., 1:], m, -1); F[m] -= sh(mul(mul(inv(U[n]), P), U[n])[..., 1:], n, -1)
    return F


def run(U, w, steps, free=1.0, e=0.1):
    for _ in range(steps): U = mul(ex(-e * free * grad(U, w)), U); U /= np.sqrt((U * U).sum(-1, keepdims=True))
    return U


def closed(L, d, q, kick=1e-2):
    h = q * math.pi / L ** 2; X = np.indices((L,) * d); U = np.zeros((d,) + (L,) * d + (4,)); U[..., 0] = 1
    for m, a in ((0, np.where(X[0] == L - 1, -h * L * X[1], 0.0)), (1, h * X[0])): U[m][..., 0] = np.cos(a); U[m][..., 3] = np.sin(a)
    w = {k: np.ones((L,) * d) for k in itertools.combinations(range(d), 2)}
    if q % 2: w[(0, 1)] = np.where((X[0] == L - 1) & (X[1] == L - 1), -1.0, 1.0)
    act = lambda U: sum((1 - s * face(U, *k)[..., 0]).sum() for k, s in w.items()); E0 = act(U)
    U = mul(ex(kick * RNG.normal(size=U.shape[:-1] + (3,))), U); U = run(U, w, 80); top = 0; way = []
    for t in range(400):
        c = np.clip(w[(0, 1)] * face(U, 0, 1)[..., 0], -1, 1); a = np.arccos(c).ravel() / h; r = act(U) / E0; top = max(top, a.max()); b = np.sort(a * a)[::-1]
        if any(r < z <= (way[-1][0] if way else 9) for z in (.9, .5, .1)): way.append((r, a.max(), b[:max(1, len(b) // 10)].sum() / b.sum()))
        if r < 1e-6: break
        U = run(U, w, 20)
    f = face(U, 0, 1)[..., 0]; other = min([face(U, *k)[..., 0].min() for k in w if k != (0, 1)], default=1.0); n = np.unique((f < 0).sum(axis=(0, 1)))
    print('closed block of side %d in %d dimensions, %d unit%s: action left %.0e of the steady one; faces at -1 on each parallel sheet: %s; all others within %.0e of flat'
          % (L, d, q, 's' * (q > 1), max(act(U), 0) / E0, n, max(1 - np.abs(f).min(), 1 - other)))
    print('    on the way the largest turn of a face is at most %.3f of the steady one;' % top, ' '.join('at action %.2f the largest is %.2f, and the top tenth of the faces holds %.2f;' % z for z in way))


def held(L, q, steps, kick=1e-2):
    N = L + 1; X = np.indices((N,) * 4); h = q * math.pi / L ** 2; U = np.zeros((4,) + (N,) * 4 + (4,)); U[..., 0] = 1; U[1][..., 0] = np.cos(h * X[0]); U[1][..., 3] = np.sin(h * X[0])
    free = np.zeros((4,) + (N,) * 4 + (1,)); w = {}; into = lambda k: (X[k] > 0) & (X[k] < L)
    for m in range(4): free[m][(X[m] < L) & np.logical_and.reduce([into(k) for k in range(4) if k != m])] = 1
    for m, n in itertools.combinations(range(4), 2): w[(m, n)] = ((X[m] < L) & (X[n] < L) & np.logical_and.reduce([into(k) for k in range(4) if k not in (m, n)])).astype(float)
    act = lambda U: sum((s * (1 - face(U, *k)[..., 0])).sum() for k, s in w.items()); E0 = act(U)
    U = run(mul(ex(kick * free * RNG.normal(size=U.shape[:-1] + (3,))), U), w, steps, free); c = L // 2
    a = np.arccos(np.clip(face(U, 0, 1)[..., 0], -1, 1))[:L, :L, c, c] / h; off = max(np.arccos(np.clip(np.where(w[k] > 0, face(U, *k)[..., 0], 1), -1, 1)).max() for k in w if k != (0, 1)) / h
    print('held block of side %d, %d unit%s: action %.3f of the steady one; turn at the wall %.2f, in the middle %.2f, largest in the other planes %.2f' % (L, q, 's' * (q > 1), act(U) / E0, a[0].mean(), a[c - 1:c + 1, c - 1:c + 1].mean(), off), flush=True)


if __name__ == '__main__':
    for L, d, q in ((10, 2, 1), (10, 2, 2), (10, 2, 3), (16, 2, 8), (6, 4, 1), (6, 4, 2)): closed(L, d, q)
    for L, q, n in ((6, 1, 600), (6, 3, 600), (6, 4, 1400), (6, 6, 1400), (6, 8, 1400)): held(L, q, n)
