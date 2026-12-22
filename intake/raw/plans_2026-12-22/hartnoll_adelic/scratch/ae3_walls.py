# Quick test (not a receipt): Hartnoll-Yang's three walls (RH.Vesica: beta_1 = 0 at x = 0, beta_1 = beta_2 at x = 1/2,
# beta_2 = beta_3 at |z| = 1) as linear forms 2b1, b2 - b1, b3 - b2 in the d = 3 dual DeWitt pairing
# <w, w'> = sum w w' - (sum w)(sum w')/(d - 1), the pairing RH.WallLattice.pair uses at d = 10.
from fractions import Fraction as Fr
import random

def pair(w, v, d):
    return sum(a * b for a, b in zip(w, v)) - Fr(sum(w) * sum(v), d - 1)

walls = {"curv 2b1": (2, 0, 0), "b2-b1": (-1, 1, 0), "b3-b2": (0, -1, 1)}
W = list(walls.values())
print("Cartan matrix 2<a_i,a_j>/<a_j,a_j>:", [[int(2 * pair(a, b, 3) / pair(b, b, 3)) for b in W] for a in W],
      " (AE3 = A1^{++}: [[2,-2,0],[-2,2,-1],[0,-1,2]])")

def refl(w, beta, d=3):
    # reflection of the scale factors in the wall w: beta - 2 w(beta)/<w,w> w#, w# = w - (sum w)/(d-1) (1,...,1)
    ws = [Fr(a) - Fr(sum(w), d - 1) for a in w]
    c = 2 * sum(a * b for a, b in zip(w, beta)) / pair(w, w, d)
    return tuple(b - c * x for b, x in zip(beta, ws))

def betas(s, x, y):  # RH.Vesica.beta_1,2,3
    return (s * x / y, s * (1 - x) / y, s * (x * (x - 1) + y * y) / y)

ok = {k: True for k in walls}
random.seed(1)
for _ in range(200):
    s, x, y = (Fr(random.randint(1, 50), random.randint(1, 50)) for _ in range(3))
    b = betas(s, x, y)
    r = x * x + y * y
    ok["curv 2b1"] &= refl(walls["curv 2b1"], b) == betas(s, -x, y)          # x -> -x
    ok["b2-b1"] &= refl(walls["b2-b1"], b) == betas(s, 1 - x, y)            # x -> 1 - x (Vesica.reflect_half)
    ok["b3-b2"] &= refl(walls["b3-b2"], b) == betas(s, x / r, y / r)        # z -> z/|z|^2 (Vesica.reflect_unit)
    q = b[0] * b[1] + b[1] * b[2] + b[2] * b[0]
    assert q == s * s  # RH.TurokRecent.beta_dewitt: the hyperboloid, = -(1/2) DeWitt norm
print("reflection in each wall = the table's reflection on (x, y), 200 random rational points:", ok)
# Turok's parameters (RH.FriedmannBilliard.beta_pt): beta ~ (3k, 2l - 3k, 2r - 3k)
k, l, rr = Fr(1, 7), Fr(2, 3), Fr(5, 4)
b = (3 * k, 2 * l - 3 * k, 2 * rr - 3 * k)
print("walls on Turok's (k, l, r):", [sum(a * c for a, c in zip(w, b)) for w in W], "= (6k, 2l - 6k, 2r - 2l)")
