"""Quick test (not a receipt): the number of Hecke cosets Γ \\ Hk(n) of the Hurwitz modular group.

Every coset has an upper-triangular member [[a, b], [0, d]] (RH.QuaternionRung.exists_smallTri). Two such are in one
coset exactly when a' = u a, d' = v d (u, v units) and b' - u b lies in O d. So the number of cosets is
    deg(n) = sum over n = A * D of h(A) * h(D) * [O : O d],
with h(m) the number of Hurwitz quaternions of norm m up to the 24 units and [O : O d] the index of the left ideal O d.
This script counts h(m) and the index by enumeration and compares deg(p) with 1 + p + p^2 + p^3 at odd primes p.
Hurwitz quaternions are stored doubled: integer 4-vectors with all coordinates even or all odd.
"""
from fractions import Fraction
from itertools import product


def hurwitz_of_norm(m):
    """All Hurwitz quaternions of norm m, doubled (norm of the doubled vector is 4m)."""
    out = []
    r = int((4 * m) ** 0.5) + 1
    for v in product(range(-r, r + 1), repeat=4):
        if sum(x * x for x in v) == 4 * m and len({x % 2 for x in v}) == 1:
            out.append(v)
    return out


def mul(a, b):
    """Quaternion product of doubled vectors, result doubled (divide the raw product by 2)."""
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    raw = (a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
           a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
           a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
           a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0)
    assert all(x % 2 == 0 for x in raw)
    return tuple(x // 2 for x in raw)


def det(M):
    M = [[Fraction(x) for x in row] for row in M]
    n, d = len(M), Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if M[r][c] != 0), None)
        if p is None:
            return 0
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            M[r] = [M[r][k] - f * M[c][k] for k in range(n)]
    return d


# a Z-basis of the Hurwitz order, doubled: 1, i, j, (1+i+j+k)/2
BASIS = [(2, 0, 0, 0), (0, 2, 0, 0), (0, 0, 2, 0), (1, 1, 1, 1)]


def coords(v):
    """Coordinates of a doubled Hurwitz vector in BASIS."""
    c3 = v[3]
    return [Fraction(v[0] - c3, 2), Fraction(v[1] - c3, 2), Fraction(v[2] - c3, 2), Fraction(c3)]


def index_left_ideal(d):
    """[O : O d], the absolute determinant of x -> x d on the lattice O."""
    return abs(det([coords(mul(b, d)) for b in BASIS]))


units = hurwitz_of_norm(1)
print("units:", len(units))
h = {}
for m in range(1, 60):
    h[m] = Fraction(len(hurwitz_of_norm(m)), len(units))

primes = [p for p in range(2, 60) if all(p % q for q in range(2, p))]
print(" p  |A_p|  24(p+1)  h(p)  index(O d), |d|^2=p  deg(p)  1+p+p^2+p^3")
for p in primes:
    Ap = len(hurwitz_of_norm(p))
    d = hurwitz_of_norm(p)[0]
    idx = index_left_ideal(d)
    deg = h[1] * h[p] * index_left_ideal(units[0]) + h[p] * h[1] * idx
    print(f"{p:3d} {Ap:5d} {24 * (p + 1):7d} {str(h[p]):>5} {str(idx):>18} {str(deg):>7} {1 + p + p * p + p ** 3:>12}")
