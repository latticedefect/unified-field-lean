#!/usr/bin/env python3
"""compute/crossed_flux.py: two units of SU(2) flux in two crossed sheets, which cannot drain: what the clog costs and what shape it has.

Tom 2026-12-29: "Cross two glugs / Put units in two crossed sheets, where they can't drain, and find what the clog costs".
Closed blocks; the sign -1 on one face of each parallel sheet in the planes 0,1 and 2,3 is free in the action, which is the sum over faces of 1 - half trace.
  point()   one site: the least action over many random starts.
  blocks()  like and unlike blocks, from the steady crossed flux and from random fields, run down the slope of the action.
Floating point, not Lean. The floor and the ceiling are RH.Clog; the record is dag/plans/2026-12-23_missing_joins.md, "Two crossed units of flux".
Run with /opt/homebrew/bin/python3 (numpy); about a minute."""
import itertools
import math
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flux_relax import ex, face, grad, inv, mul

RNG = np.random.default_rng(3); PL = list(itertools.combinations(range(4), 2))


def signs(N):
    X = np.indices(N); w = {k: np.ones(N) for k in PL}
    for m, n in ((0, 1), (2, 3)): w[(m, n)] = np.where((X[m] == N[m] - 1) & (X[n] == N[n] - 1), -1.0, 1.0)
    return w


def steady(N):
    X = np.indices(N); U = np.zeros((4,) + N + (4,)); U[..., 0] = 1
    for m, n in ((0, 1), (2, 3)):
        h = math.pi / (N[m] * N[n])
        for d, a in ((m, np.where(X[m] == N[m] - 1, -h * N[m] * X[n], 0.0)), (n, h * X[m])): U[d][..., 0] = np.cos(a); U[d][..., 3] = np.sin(a)
    return U


def dens(U, w): return sum(1 - s * face(U, *k)[..., 0] for k, s in w.items())


def down(U, w, tol=1e-9, most=20000, e=0.12):
    a = dens(U, w).sum(); v = np.zeros(U.shape[:-1] + (3,))
    for t in range(most):                                      # a slope with a memory, dropped whenever the action rises
        v = 0.9 * v - e * grad(U, w); V = mul(ex(v), U); V /= np.sqrt((V * V).sum(-1, keepdims=True))
        if t % 10 == 9:
            b = dens(V, w).sum()
            if b > a: v[:] = 0
            if abs(a - b) < tol * max(b, 1e-3): return V, b
            a = b
        U = V
    return U, dens(U, w).sum()


def noise(N):
    U = RNG.normal(size=(4,) + N + (4,)); return U / np.sqrt((U * U).sum(-1, keepdims=True))


def point():
    w = signs((1,) * 4); r = [down(noise((1,) * 4), w, most=4000)[1] for _ in range(60)]
    print('one site: least action %.6f over 60 random starts; all ends:' % min(r), sorted(set(np.round(r, 3))))


def like():
    for L, k in ((2, 6), (3, 3), (4, 2)):
        N = (L,) * 4; w = signs(N); s = dens(steady(N), w).sum(); r = [down(noise(N), w) for _ in range(k)]; U, a = min(r, key=lambda t: t[1]); d = dens(U, w)
        print('block %d^4: steady crossed flux %.4f; from %d random fields %s; densest site %.2f of the mean, emptiest %.2f' % (L, s, k, np.round(sorted(t[1] for t in r), 4), d.max() / d.mean(), d.min() / d.mean()), flush=True)


def unlike():
    for N in ((3, 3, 3, 6), (3, 3, 3, 12), (4, 4, 4, 12)):
        w = signs(N); U = steady(N); s = dens(U, w).sum(); U, a = down(mul(ex(0.05 * RNG.normal(size=(4,) + N + (3,))), U), w, tol=1e-7, most=6000)
        d = dens(U, w); t = d.sum(axis=(0, 1, 2)); t = np.roll(t, N[3] // 2 - int(t.argmax())) / a
        print('block %s: steady crossed flux %.3f, run down %.4f; share of the action in each slice of the long side %s' % ('x'.join(map(str, N)), s, a, np.round(t, 3)), flush=True)


if __name__ == '__main__':
    point(); print('pi^2 = %.6f' % math.pi ** 2); like(); unlike()
