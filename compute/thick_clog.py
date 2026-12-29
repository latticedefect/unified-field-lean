#!/usr/bin/env python3
"""compute/thick_clog.py: a clog between walls at rest, in a block of thickness l: an explicit one, and the cheapest.

Tom 2026-12-29: "Use thick clogs / Try to prove the area cost with the pi^2 clog, so the block can get thicker".
The tile is (Z/l)^2 x [0, 5l]^2: closed in the directions 0, 1 with one unit of flux through that sheet, open in 2, 3 with its walls held at the flat field, and one sign -1
on the l^2 faces over one place inside. What the least field costs is the price of a clog there.
  trial(l)  the explicit field of the proof (RH.ThickClog): in the middle the steady flux in both sheets, round it a shell where the closing link turns, then one where the
            flux drains. Its cost stays bounded as l grows.
  least(l)  the same run down the slope of the action with the walls held.
Floating point, not Lean. The record: dag/plans/2026-12-23_missing_joins.md, "Thick clogs". Run with /opt/homebrew/bin/python3 (numpy); about a minute."""
import math
import sys

import numpy as np

CJ = np.array([1., -1, -1, -1])
def inv(a): return a * CJ
def mul(a, b):
    p, q, r, s = np.moveaxis(a, -1, 0); t, u, v, w = np.moveaxis(b, -1, 0)
    return np.stack([p * t - q * u - r * v - s * w, p * u + q * t - r * w + s * v, p * v + q * w + r * t - s * u, p * w - q * v + r * u + s * t], -1)
def R(s): s = np.asarray(s, float); z = 0 * s; return np.stack([np.cos(s), np.sin(s), z, z], -1)
def T(s): s = np.asarray(s, float); z = 0 * s; return np.stack([np.cos(s), z, np.sin(s), z], -1)


def tile(l):
    """links U[mu][x0, x1, i, j]; the place of x0 counted from the wall, so that the seam link leaves j = l - 1"""
    b = 5 * l; n = b + 1; h = math.pi / l ** 2; I, J = np.meshgrid(np.arange(n), np.arange(n), indexing='ij'); far = lambda t: np.maximum(np.maximum(2 * l - t, t - 3 * l), 0)
    d = np.maximum(far(I), far(J)); tau = np.minimum(d, l) * math.pi / (2 * l); k = h * (1 - np.maximum(d - l, 0) / l); c = (math.pi / l - k * l) / 2
    U = np.zeros((4, l, l, n, n, 4)); U[..., 0] = 1; q, v = np.arange(l)[:, None, None, None], (math.pi / l * np.arange(l))[None, :, None, None]
    U[0] = mul(mul(R(-v + 0 * tau), T(tau / l + 0 * v)), R(np.where(q == l - 1, 0, v) + 0 * tau)); s = tau * q / l
    U[1] = mul(mul(R(-v + 0 * s), mul(mul(T(-s + 0 * v), R(k * q + c - math.pi / l + 0 * v)), T(s + 0 * v))), R(v + math.pi / l + 0 * s))
    for i in range(2 * l, 3 * l):
        for j in range(2 * l, 3 * l): U[3][:, :, i, j] = R((i - 2 * l) * h)
    for j in range(2 * l, 3 * l + 1): U[2][:, :, 3 * l - 1, j] = R(-(j - 2 * l) * math.pi / l)
    sg01 = np.ones((l, l, 1, 1)); sg01[l - 1, l - 1] = -1; sg23 = np.ones((1, 1, b, b)); sg23[0, 0, 3 * l - 1, 3 * l] = -1
    return U, sg01, sg23


def faces(U, s01, s23):
    r = lambda A, m: np.roll(A, -1, axis=m); f = {}
    f[(0, 1)] = s01 * mul(mul(U[0], r(U[1], 0)), mul(inv(r(U[0], 1)), inv(U[1])))[..., 0]
    for m in (0, 1):
        A, B = U[m], U[2]; f[(m, 2)] = mul(mul(A[:, :, :-1], r(B, m)[:, :, :-1]), mul(inv(A[:, :, 1:]), inv(B[:, :, :-1])))[..., 0]
        B = U[3]; f[(m, 3)] = mul(mul(A[:, :, :, :-1], r(B, m)[:, :, :, :-1]), mul(inv(A[:, :, :, 1:]), inv(B[:, :, :, :-1])))[..., 0]
    A, B = U[2], U[3]; f[(2, 3)] = s23 * mul(mul(A[:, :, :-1, :-1], B[:, :, 1:, :-1]), mul(inv(A[:, :, :-1, 1:]), inv(B[:, :, :-1, :-1])))[..., 0]
    return f


def least(l, steps):
    """the cheapest field with the same walls and one clog, run down from the explicit one with a small kick"""
    U, s01, s23 = tile(l); b = 5 * l; rng = np.random.default_rng(1); I, J = np.meshgrid(np.arange(b + 1), np.arange(b + 1), indexing='ij'); mid = lambda a: (a >= 1) & (a < b)
    free = np.stack([mid(I) & mid(J), mid(I) & mid(J), (I < b) & mid(J), mid(I) & (J < b)]).astype(float)[:, None, None, :, :, None]
    sg = {(0, 1): np.broadcast_to(s01, (l, l, b + 1, b + 1)), (2, 3): np.pad(np.broadcast_to(s23, (l, l, b, b)), ((0, 0), (0, 0), (0, 1), (0, 1)))}
    on = {(m, n): np.ones((l, l, b + 1, b + 1)) for m in range(4) for n in range(m + 1, 4)}
    for (m, n), w in on.items():
        if n == 2: w[:, :, b] = 0
        if n == 3: w[:, :, :, b] = 0
        if m == 2: w[:, :, b] = 0
        on[(m, n)] = w * sg.get((m, n), 1.0)
    r = lambda A, m, s=-1: np.roll(A, s, axis=m)
    def grad(U):
        F = np.zeros(U.shape[:-1] + (3,)); a = 0.0
        for (m, n), w in on.items():
            P = mul(mul(U[m], r(U[n], m)), mul(inv(r(U[m], n)), inv(U[n]))) * w[..., None]; a += (np.abs(w) - P[..., 0]).sum(); F[m] += P[..., 1:]; F[n] -= P[..., 1:]
            F[n] += r(mul(mul(inv(U[m]), P), U[m])[..., 1:], m, 1); F[m] -= r(mul(mul(inv(U[n]), P), U[n])[..., 1:], n, 1)
        return F, a
    def ex(v): t = np.sqrt((v * v).sum(-1, keepdims=True)); return np.concatenate([np.cos(t), v * np.sinc(t / np.pi)], -1)
    U = mul(ex(0.05 * free * rng.normal(size=U.shape[:-1] + (3,))), U); v = 0.0; last = 1e9
    for t in range(steps):
        F, a = grad(U)
        if a > last: v = 0.0
        last = a; v = 0.9 * v - 0.04 * free * F; U = mul(ex(v), U); U /= np.sqrt((U * U).sum(-1, keepdims=True))
    return a


if __name__ == '__main__':
    for l in (1, 2, 3, 4, 6, 8):
        U, a, b = tile(l); f = faces(U, a, b); c = {k: (1 - v).sum() for k, v in f.items()}; g = 1 - f[(0, 1)]; w = max(g[:, :, 0].max(), g[:, :, -1].max(), g[:, :, :, 0].max(), g[:, :, :, -1].max())
        print('l=%d: explicit clog costs %.2f; by planes' % (l, sum(c.values())), {k: round(float(v), 2) for k, v in c.items()}, 'walls flat to %.0e' % abs(w), flush=True)
    for l, n in ((1, 1500), (2, 2500), (3, 2500), (4, 1500)): print('l=%d: cheapest clog found between walls at rest %.3f, thinnest clog %d' % (l, least(l, n), 2 * l * l), flush=True)
