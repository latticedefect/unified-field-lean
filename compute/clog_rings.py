#!/usr/bin/env python3
"""compute/clog_rings.py: are the cheapest clog's short rings free?

Tom 2026-12-29: "prove the cheapest clog's short rings are free".
A ring is the commutator of the two lines round a sheet, read at a place: with one twist on the sheet it is -1 at rest (the lines anticommute,
RH.ThickClog.wall_ring) and +1 when free (the lines commute; RH.HandJoin.free_ring_long, cheapest_free_ring). On the twisted torus (Z/L)^4 with
two crossed units (one twisted face in every sheet of the planes 0,1 and 2,3), for the steady crossed flux (abelian: every ring free) and for the
cheapest fields found from random starts (compute/crossed_flux.py's slope), this prints the action (the sum over faces of 1 - half trace, so
4 x the price of RH.ClogLimit.leastClog) and the real part of the ring at every place, in the planes 0,1 and 2,3, with the mean of
|ring - 1|^2 = 2 - 2 Re.
Floating point, not Lean. Run with /opt/homebrew/bin/python3 (numpy); a few minutes."""
import math
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import crossed_flux as C
from flux_relax import inv, mul


def line(U, d, L):
    """The product of the links along the direction d for L steps, from every place."""
    P = U[d].copy()
    for k in range(1, L):
        P = mul(P, np.roll(U[d], -k, axis=d))
    return P


def ring(U, a, b, L):
    """The real part of the commutator of the two lines round the sheet a, b, at every place."""
    Pa, Pb = line(U, a, L), line(U, b, L)
    return mul(mul(mul(Pb, Pa), inv(Pb)), inv(Pa))[..., 0]


def show(name, U, w, L):
    r01, r23 = ring(U, 0, 1, L), ring(U, 2, 3, L)
    print('  %-9s action %.4f | rings 0,1: Re mean %+.4f [%+.4f, %+.4f], |r-1|^2 %.4f | rings 2,3: Re mean %+.4f [%+.4f, %+.4f], |r-1|^2 %.4f'
          % (name, C.dens(U, w).sum(), r01.mean(), r01.min(), r01.max(), 2 - 2 * r01.mean(), r23.mean(), r23.min(), r23.max(), 2 - 2 * r23.mean()),
          flush=True)


def main():
    for L, starts in ((1, 8), (2, 4), (3, 4), (4, 3), (5, 2)):
        N = (L,) * 4; w = C.signs(N)
        print('side %d' % L)
        show('steady', C.steady(N), w, L)
        for k in range(starts):
            U, _ = C.down(C.noise(N), w, most=4000 if L == 1 else 20000)
            show('start %d' % k, U, w, L)
    print('pi^2 = %.4f' % math.pi ** 2)


if __name__ == '__main__':
    main()
