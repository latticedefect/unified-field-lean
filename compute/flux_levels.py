#!/usr/bin/env python3
"""compute/flux_levels.py: a steady flux through a sheet of SU(2) links: which levels lie below zero, and what the words of the amplituhedron's cell say of it.

Tom 2026-12-29: "is the flux constant e.g. glugging?"; "shouldn't the codes be showing you on the amplitudehedron?".
  codes()   the 16 binary codes of length 4 that hold 0000 and 1111, exact: the weight on the cell of Gr(2, 4) of the words that are missing, the drift from the
            levels in the flux, and |C| (A2/4 + A4/3) from the dual code. The three agree on every code (in Lean: RH.FluxWords.code_drift, dual_drift).
  closed()  a closed sheet with q units of flux, the same turn on every face: the levels of the charged links of the sheet, in units of the turn.
  held()    a block [0, L]^4 of the grid with its boundary held at a steady turn: how much flux it bears before a level goes below zero.
The last two are floating point and not Lean, for the quadratic form at a stiff fabric. That a flux with a level below zero is no resting place follows; what it turns
into is not computed. The record: dag/plans/2026-12-23_missing_joins.md, "The words of the cell in a steady flux". Run with /opt/homebrew/bin/python3 (numpy); a few seconds."""
import itertools
import math
from fractions import Fraction as Q

import numpy as np


def codes():
    W = list(itertools.product((0, 1), repeat=4)); share = {1: Q(1, 3), 2: Q(1, 6), 3: Q(1, 3)}; seen = {}
    def span(g):
        s = {(0,) * 4}
        for v in g: s |= {tuple((a + b) % 2 for a, b in zip(u, v)) for u in s}
        return frozenset(s)
    for C in {span(((1,) * 4,) + g) for r in range(4) for g in itertools.combinations(W, r)}:
        cell = sum(share[sum(w)] for w in W if w not in C); flux = sum((-1) ** sum(w) * (Q((2 - sum(w)) ** 2, 2) - Q(1, 6)) for w in C)
        dual = [sum(d) for d in W if all(sum(a * b for a, b in zip(d, w)) % 2 == 0 for w in C)]
        assert cell == flux == len(C) * (Q(dual.count(2), 4) + Q(dual.count(4), 3))
        k = tuple(sorted(map(sum, C))); seen[k] = (seen.get(k, (0,))[0] + 1, cell)
    for k, (n, c) in sorted(seen.items(), key=lambda t: len(t[0])):
        print('%2d words, %d with one or three ones and %d with two: %d such codes, drift %s' % (len(k), k.count(1) + k.count(3), k.count(2), n, c))


def levels(n, faces, sites, h):
    """the quadratic form of the charged links; faces and sites are lists of (link, sign, place)"""
    M = np.zeros((n, n), complex); d = h / math.tan(h) if h else 1.0
    for F in faces:
        for u, (k, ek, pk) in enumerate(F):
            for v, (l, el, pl) in enumerate(F): M[k, l] += ek * el * np.exp(2j * (pk - pl)) * (d + 1j * h * ((u < v) - (u > v)))
    for R in sites:
        for k, ek, pk in R:
            for l, el, pl in R: M[k, l] += ek * el * np.exp(2j * (pl - pk))
    return np.linalg.eigvalsh(M)


def around(p, st, a, at):
    pre = 0.0; F = []
    for l, e in [((p, 0), 1), ((st(p, 0), 1), 1), ((st(p, 1), 0), -1), ((p, 1), -1)]:
        if e > 0: ph = pre; pre += a(*l)
        else: pre -= a(*l); ph = pre
        if l in at: F.append((at[l], e, ph))
    return F


def closed():
    for L, q in ((10, 1), (10, 3), (10, 5), (16, 1), (16, 3), (16, 5)):
        h = q * math.pi / L ** 2; a = lambda p, m: h * p[0] if m == 1 else (-h * L * p[1] if p[0] == L - 1 else 0.0)
        st = lambda p, m, s=1: tuple((x + s * (k == m)) % L for k, x in enumerate(p)); P = list(itertools.product(range(L), repeat=2)); at = {(p, m): 2 * i + m for i, p in enumerate(P) for m in (0, 1)}
        R = [[t for m in (0, 1) for t in ((at[(p, m)], 1, 0.0), (at[(st(p, m, -1), m)], -1, a(st(p, m, -1), m)))] for p in P]
        w = levels(len(at), [around(p, st, a, at) for p in P], R, h) / (2 * h); n = int((w < -1e-9).sum())
        print('closed sheet of side %d with %d units of flux: %d levels below zero, all at %.2f; the next at %.2f' % (L, q, n, w[n - 1], w[n]))


def held():
    for L in (4, 8, 12, 16):
        st = lambda p, m, s=1: tuple(x + s * (k == m) for k, x in enumerate(p)); P = list(itertools.product(range(L + 1), repeat=2)); at = {}
        for p in P:
            for m in (0, 1):
                if p[m] < L and 0 < p[1 - m] < L: at[(p, m)] = len(at)
        def low(q):
            h = q * math.pi / L ** 2; a = lambda p, m: h * p[0] if m == 1 else 0.0
            R = [[t for m in (0, 1) for t in ((at[(p, m)], 1, 0.0), (at[(st(p, m, -1), m)], -1, a(st(p, m, -1), m)))] for p in P if all(0 < x < L for x in p)]
            return levels(len(at), [around(p, st, a, at) for p in P if p[0] < L and p[1] < L], R, h)[0] + 4 - 4 * math.cos(math.pi / L)
        lo, hi = 0.0, 6.0; assert low(lo) > 0 > low(hi)
        for _ in range(12): c = (lo + hi) / 2; lo, hi = (c, hi) if low(c) > 0 else (lo, c)
        print('held block of side %d: steady up to %.2f units of flux through the sheet' % (L, hi))


if __name__ == '__main__':
    codes(); closed(); held()
