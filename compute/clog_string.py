#!/usr/bin/env python3
"""compute/clog_string.py: does the number of clogs along a long block set what the flux string costs?

Tom 2026-12-29: "Clogs make string / Test whether clogs along a long block give the flux string its cost, then try to prove it".
SU(2) at a coupling beta on a closed block l x l x a x T, one unit of flux through the small sheet 0,1. Every place p of the long sheet 2,3 carries a free sign
s_p on its l^2 faces, so both amounts of flux through the long sheet occur. The string is the electric flux along the side a; what it costs over the length T is
F = -log <prod_p s_p>, exactly (RH.ClogString.string_is_parity). Many blocks are run side by side with the heat bath; now and then each is run down the slope of its action
for a while, which leaves the clogs, and these are counted by their action.
If clogs come and go independently, F = 2 <number of clogs>. Monte Carlo, not Lean and not a proof. The record: dag/plans/2026-12-23_missing_joins.md, "Clogs make the string".
Usage: clog_string.py [l a T beta sweeps blocks seed]; with none a set of runs side by side. Run with /opt/homebrew/bin/python3 (numpy)."""
import itertools
import math
import os
import subprocess
import sys

import numpy as np

PL = list(itertools.combinations(range(4), 2))


def mul(a, b):
    p, q, r, s = np.moveaxis(a, -1, 0); t, u, v, w = np.moveaxis(b, -1, 0)
    return np.stack([p * t - q * u - r * v - s * w, p * u + q * t + r * w - s * v, p * v - q * w + r * t + s * u, p * w + q * v - r * u + s * t], -1)


CJ = np.array([1., -1, -1, -1])
def inv(a): return a * CJ
def sh(A, m, s=1): return np.roll(A, -s, axis=m + 1)             # axis 0 is the block
def face(U, m, n): return mul(mul(U[m], sh(U[n], m)), mul(inv(sh(U[m], n)), inv(U[n])))


class Run:
    def __init__(s, l, a, T, beta, B, seed, steps):
        s.f = np.linspace(1, 0, steps); s.j = np.zeros(B, int); s.g = np.zeros(steps); s.dg = 1.0          # the place 0 of the long sheet is loosened by f_j; weights g_j
        s.N = (l, l, a, T); s.b = beta; s.B = B; s.rng = np.random.default_rng(seed); X = np.indices(s.N)
        s.par = ((X.sum(0) % 2) == 0); s.mag = np.where((X[0] == l - 1) & (X[1] == l - 1), -1.0, 1.0)
        s.U = np.zeros((4, B) + s.N + (4,)); s.U[..., 0] = 1; s.s = np.ones((B, a, T)); s.s[::2, 0, 0] = -1; s.put()
        s.U = s.U + 0.3 * s.rng.normal(size=s.U.shape); s.U /= np.sqrt((s.U ** 2).sum(-1, keepdims=True))

    def sign(s, m, n):
        k = (min(m, n), max(m, n))
        return s.mag[None, ..., None] if k == (0, 1) else s.S if k == (2, 3) else 1.0

    def staple(s, U, m):
        S = 0
        for n in range(4):
            if n == m: continue
            g = s.sign(m, n); S = S + g * mul(mul(sh(U[n], m), inv(sh(U[m], n))), inv(U[n]))
            d = mul(mul(inv(sh(U[n], m)), inv(U[m])), U[n]) * g; S = S + sh(d, n, -1)
        return S

    def heat(s, m, half):
        S = s.staple(s.U, m); k = np.sqrt((S * S).sum(-1)); al = s.b * k; todo = np.broadcast_to(half, k.shape).copy(); w0 = np.zeros(k.shape)
        while todo.any():
            c = al[todo]; r = s.rng.random((4, c.size)); d = -(np.log(1 - r[0]) + np.cos(2 * np.pi * r[1]) ** 2 * np.log(1 - r[2])) / c
            ok = r[3] ** 2 <= 1 - d / 2; i = np.flatnonzero(todo)[ok]; w0.flat[i] = 1 - d[ok]; todo.flat[i] = False
        v = s.rng.normal(size=k.shape + (3,)); v *= (np.sqrt(np.maximum(1 - w0 ** 2, 0)) / np.sqrt((v * v).sum(-1)))[..., None]
        s.U[m] = np.where(half[None, ..., None], mul(np.concatenate([w0[..., None], v], -1), inv(S / k[..., None])), s.U[m])

    def sweep(s):
        for m in range(4):
            for h in (s.par, ~s.par): s.heat(m, h)
        X = face(s.U, 2, 3)[..., 0].sum(axis=(1, 2)); Z = X.copy(); Z[:, 0, 0] *= s.f[s.j]
        s.s = np.where(s.rng.random(X.shape) < 1 / (1 + np.exp(-2 * s.b * Z)), 1.0, -1.0)
        s.U /= np.sqrt((s.U ** 2).sum(-1, keepdims=True)); Y = s.b * s.s[:, 0, 0] * X[:, 0, 0]
        for _ in range(4):                                       # loosen or tighten the place 0, so that its sign can turn
            k = s.j + s.rng.choice((-1, 1), s.B); ok = (k >= 0) & (k < s.f.size); k = np.clip(k, 0, s.f.size - 1)
            ok &= np.log(s.rng.random(s.B)) < Y * (s.f[k] - s.f[s.j]) + s.g[k] - s.g[s.j]; s.j = np.where(ok, k, s.j)
            if s.dg: np.subtract.at(s.g, s.j, s.dg / s.B)
        s.put()

    def put(s):
        w = s.s.copy(); w[:, 0, 0] *= s.f[s.j]; s.S = w[:, None, None, :, :, None]

    def dens(s, U):
        return sum((1 - (s.sign(*k) * face(U, *k))[..., 0]) for k in PL)

    def down(s, steps, e=0.12):
        U = s.U
        for _ in range(steps):
            U2 = np.empty_like(U)
            for m in range(4):
                P = mul(U[m], s.staple(U, m))[..., 1:]; t = np.sqrt((P * P).sum(-1, keepdims=True)) * e
                U2[m] = mul(np.concatenate([np.cos(t), -e * P * np.sinc(t / np.pi)], -1), U[m])
            U = U2
        return U


UNIT = {2: 7.0, 4: 9.55}                                        # the action of one clog on a long block, run down (compute/crossed_flux.py; side 2 from the steps seen here)


def one(l, a, T, beta, sweeps, B, seed, flows=(30, 60)):
    r = Run(l, a, T, beta, B, seed, 5 if l == 2 else 11); num, den = np.zeros(B), np.zeros(B); cnt = {f: [] for f in flows}; cnt['free'], cnt['odd'] = [], []; burn = sweeps // 4
    for t in range(sweeps):
        r.dg = 0.0 if t >= burn else 1.0 / (1 + 12 * t / burn) ** 2
        r.sweep()
        if t >= burn:
            on = r.j == 0; k = r.s.prod(axis=(1, 2)); num += on * k; den += on
            if t % max(1, sweeps // 100) == 0 and on.any():
                U0, done = r.U, 0; r.j = np.zeros(B, int); j0 = np.where(on, 0, 1); r.put()
                for f in flows:
                    r.U = r.down(f - done); done = f; S = r.dens(r.U).sum(axis=(1, 2, 3, 4))[on] / UNIT[l]; q = k[on]
                    cnt[f].append(2 * np.round((S - (q < 0)) / 2) + (q < 0))         # the nearest whole number of the right parity
                    if f == flows[1]: cnt['free'].append(np.abs(S - np.round(S)) < 0.25); cnt['odd'].append(np.round(S) % 2 == (q < 0))
                r.U = U0; r.j = j0; r.put()
    m = num.sum() / den.sum(); e = math.sqrt((((num - m * den) / den.mean()) ** 2).mean() / B)
    return m, e, {f: np.concatenate(c) for f, c in cnt.items()}


def line(l, a, T, beta, sw, B, seed):
    m, e, c = one(l, a, T, beta, sw, B, seed); F = -math.log(max(m, 1e-9)); n = {f: c[f].mean() for f in c if f not in ('free', 'odd')}; P = np.bincount(c[60].astype(int), minlength=6)[:6] / c[60].size
    print('l=%d a=%d T=%2d beta=%.2f | parity %.4f +- %.4f, cost F = %.3f +- %.3f | twice the clogs left after 30 and 60 steps: %.3f, %.3f +- %.3f | shares with 0..5 clogs %s | action within a quarter of a whole number of clogs %.2f, and that number of the right parity %.3f'
          % (l, a, T, beta, m, e, F, e / max(m, 1e-9), 2 * n[30], 2 * n[60], 2 * c[60].std() / math.sqrt(c[60].size / 6), np.round(P, 3), c['free'].mean(), c['odd'].mean()), flush=True)


if __name__ == '__main__':
    if len(sys.argv) > 1: line(*map(int, sys.argv[1:4]), float(sys.argv[4]), *map(int, sys.argv[5:8]))
    else:
        runs = [(2, 2, T, b, 1600, 32, 7) for b in (2.2, 2.5, 2.8) for T in (4, 8, 16)] + [(2, 4, 8, 2.5, 1200, 24, 7), (2, 4, 8, 2.8, 1200, 24, 7)]
        env = dict(os.environ, OMP_NUM_THREADS='1', VECLIB_MAXIMUM_THREADS='1')
        for q in [subprocess.Popen([sys.executable, os.path.abspath(__file__)] + [str(z) for z in r], env=env) for r in runs]: q.wait()
