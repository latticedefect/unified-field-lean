#!/usr/bin/env python3
"""compute/z4_drift.py: the leading-order drift of finite blocks of the grid Z^4 of SU(2) links, and which links take it and which give it back.

Tom 2026-12-29: "Count on Z^4 / Count idle walls against turn-carrying surfaces on blocks of the real 4D grid".
The block is [0, L]^4. Every link on its boundary is held at the turn h of one sheet: the links along 1 turn by h x0, all others by nothing, so every face in the plane
0,1 turns by h and every face in the other five planes by nothing. All inner links are free. For a stiff fabric the free links wander as charges in the turn, and
-log Z has the part of order h^2 of a sum of logarithms of determinants. Stiffness is in the units of the heat kernel (Wilson's beta to leading order).
  check()   the whole block, link by link, L = 2, 3: the answer is the same in two gauges, and no entry of the quadratic form joins a link off the sheet to any other link.
  blocks()  larger blocks, by plane waves along the directions 2 and 3: T is taken by the links of the sheet less the two gauge directions, B given back by the links of one
            direction off the sheet, Q by one further link at each site (a loop of one link). All per unit of h^2/2 and of the volume L^4.
  limit()   the coefficient of log L, by least squares in log L, 1, 1/L, ...; asymptotic freedom has 11 log 2/(3 pi^2) for a doubling, 12/11 of it taken.
It is floating point and not Lean, and that the determinants are the leading order is by hand. The record: dag/plans/2026-12-23_missing_joins.md, "The count on the grid".
Run with /opt/homebrew/bin/python3 (it needs numpy); about half a minute."""
import itertools
import math
from collections import Counter

import numpy as np


def st(p, m, s=1): return tuple(x + s * (k == m) for k, x in enumerate(p))


def forms(L, d):
    """the quadratic form H0 + i h J + h^2 K of the free links, of the gauge condition, and of a charge on the inner sites"""
    pts = list(itertools.product(range(L + 1), repeat=d)); a = lambda p, m: p[0] if m == 1 else 0; links, faces = {}, []
    for p in pts:
        for m in range(d):
            if p[m] < L and all(0 < p[k] < L for k in range(d) if k != m): links[(p, m)] = len(links)
    for p in pts:
        for m, n in itertools.combinations(range(d), 2):
            if p[m] < L and p[n] < L:
                f = [((p, m), 1), ((st(p, m), n), 1), ((st(p, n), m), -1), ((p, n), -1)]
                if any(l in links for l, _ in f): faces.append(((m, n), f))
    n = len(links); H, G = np.zeros((3, n, n)), np.zeros((3, n, n))
    for plane, f in faces:
        h = sum(e * a(*l) for l, e in f); pre = 0; ends = []
        assert h == (1 if plane == (0, 1) else 0)
        for l, e in f:
            if e > 0: ph = pre; pre += a(*l)
            else: pre -= a(*l); ph = pre
            if l in links: ends.append((links[l], e, ph))
        for u, (k, ek, pk) in enumerate(ends):
            for v, (l, el, pl) in enumerate(ends):
                g = ek * el; t = 2 * (pk - pl); o = (u < v) - (u > v)
                H[0, k, l] += g; H[1, k, l] += g * (t + h * o); H[2, k, l] += g * (-t * t / 2 - h * h / 3 - h * o * t)
    sites = [p for p in pts if all(0 < x < L for x in p)]; si = {p: i for i, p in enumerate(sites)}; S = np.zeros((3, len(sites), len(sites)))
    for p in sites:
        R = []
        for m in range(d):
            q = st(p, m, -1); R += [(links[(p, m)], 1, 0), (links[(q, m)], -1, a(q, m))]
            for r, ph in ((q, a(q, m)), (st(p, m), -a(p, m))):
                S[0, si[p], si[p]] += 1
                if r in si: S[0, si[p], si[r]] -= 1; S[1, si[p], si[r]] -= 2 * ph; S[2, si[p], si[r]] += 2 * ph ** 2
        for k, ek, pk in R:
            for l, el, pl in R: t = 2 * (pl - pk); G[0, k, l] += ek * el; G[1, k, l] += ek * el * t; G[2, k, l] -= ek * el * t * t / 2
    return links, H, G, S, faces


def second(M):
    """the coefficient of h^2 in log det"""
    C = np.linalg.inv(M[0]); A = C @ M[1]; return np.trace(C @ M[2]) + np.trace(A @ A) / 2


def check():
    for L in (2, 3):
        links, H, G, S, faces = forms(L, 4); F = H + G; at = [[i for (p, m), i in links.items() if m == k] for k in range(4)]; sub = lambda M, I, J: M[:, I][:, :, J]
        join = max(abs(sub(F, at[m], [i for k in range(4) if k != m for i in at[k]])).max() for m in (2, 3))
        seen = {p for p in itertools.product(range(L + 1), repeat=4) if any(x in (0, L) for x in p)}; tree = set(); go = True
        while go:
            go = False
            for (p, m), i in links.items():
                q = st(p, m)
                if (p in seen) != (q in seen): seen |= {p, q}; tree.add(i); go = True
        free = [i for i in range(len(links)) if i not in tree]; one = second(sub(H, free, free)); two = second(F) - 2 * second(S); n = Counter(pl for pl, _ in faces)
        print('block %d: %d free links; faces that turn %d, faces that do not %d; tree gauge %.9f, gauge condition %.9f; largest entry joining a link off the sheet to another: %g'
              % (L, len(links), n[(0, 1)], sum(n.values()) - n[(0, 1)], one, two, join))


def table(M, ms):
    w, V = np.linalg.eigh(M[0]); J = V.T @ M[1] @ V; k = np.einsum('ij,ij->j', V, M[2] @ V); J2 = -J * J
    return np.array([g @ k + g @ (J2 @ g) / 2 for g in (1 / (w + m) for m in ms)])


def waves(L, free, held):
    """the masses of the plane waves along the directions 2 and 3, free or held at the ends"""
    D = [2 - 2 * math.cos(math.pi * j / L) for j in range(1, L)]; out = [0.0]
    for q in [[0.0] + D] * free + [D] * held: out = [x + y for x in out for y in q]
    c = Counter(round(x, 12) for x in out); return np.array(list(c)), np.array(list(c.values()))


def parts(L):
    _, H, G, S, _ = forms(L, 2); m, c = waves(L, 0, 2); q = c @ table(S, m); t = c @ table(H + G, m) - 2 * q; m, c = waves(L, 1, 1)
    return np.array([-2 * t, 2 * (c @ table(S, m)), 2 * q]) / L ** 4


def main():
    check(); Ls = (4, 8, 12, 16, 20, 24, 28, 32); P = {L: parts(L) for L in Ls}
    print('%5s %10s %12s %12s   %s' % ('side', 'taken T', 'back B', 'loop Q', 'a doubling: taken, back by both directions, ratio'))
    for L in Ls:
        d = P[L] - P[L // 2] if L // 2 in P else None
        print('%5d %10.6f %12.7f %12.7f   %s' % ((L,) + tuple(P[L]) + ('' if d is None else '%.6f  %.6f  %.3f' % (d[0], 2 * d[1], d[0] / (2 * d[1])),)))
    free = 11 * math.log(2) / (3 * math.pi ** 2); Lf = Ls[1:]; A = np.array([[math.log(L)] + [L ** -j for j in range(5)] for L in Lf])
    t, b, q = np.linalg.lstsq(A, np.array([P[L] for L in Lf]), rcond=None)[0][0] * math.log(2)
    print('large blocks, a doubling: taken %.5f (known %.5f), back by one direction %.6f (known %.6f), one loop at each site %.6f' % (t, free * 12 / 11, b, free / 22, q))
    print('taken against one direction %.3f; against the two of the grid %.3f; loops at each site at which nothing is left %.2f' % (t / b, t / b / 2, (t - 2 * b) / q))


if __name__ == '__main__':
    main()
