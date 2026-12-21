# Do E8+E8 and D16+ have the same Siegel theta coefficients in degrees 1-3 and differ first in degree 4?
# Tested on root tuples: r_L(T) = #{(x_1..x_g) roots of L : Gram = T} for Cartan matrices T (A1, A2, A1^2, A3, A1^3,
# A2+A1, A4, D4, A1^4). The genus vector v = (405, -286) is orthogonal to constants for the weights 1/|O(L)|, and
# 405/|O(E8+E8)| = 286/|O(D16+)|, so its theta coefficient at T is proportional to r_{E8+E8}(T) - r_{D16+}(T).
from itertools import combinations, product
def e8_roots():
    R = []
    for i, j in combinations(range(8), 2):
        for a, b in product([1, -1], repeat=2):
            v = [0]*8; v[i] = 2*a; v[j] = 2*b; R.append(tuple(v))
    for s in product([1, -1], repeat=8):
        if s.count(-1) % 2 == 0: R.append(tuple(s))
    return R                       # doubled coordinates, norm 8
E = e8_roots()
E8E8 = [r + (0,)*8 for r in E] + [(0,)*8 + r for r in E]
D16 = []
for i, j in combinations(range(16), 2):
    for a, b in product([1, -1], repeat=2):
        v = [0]*16; v[i] = 2*a; v[j] = 2*b; D16.append(tuple(v))
def dot(x, y): return sum(a*b for a, b in zip(x, y)) // 4      # halved-coordinate inner product
def count(R, T):
    # ordered root tuples with Gram T: bitmask recursion, first root fixed (Aut(L) is transitive on roots), times |R|
    n = len(R); g = len(T)
    masks = {}
    for a, r in enumerate(R):
        for b, s2 in enumerate(R):
            masks[(a, dot(r, s2))] = masks.get((a, dot(r, s2)), 0) | (1 << b)
    def rec(chosen):
        k = len(chosen)
        if k == g: return 1
        m = (1 << n) - 1
        for i in range(k):
            m &= masks.get((chosen[i], T[i][k]), 0)
        if k == g - 1: return bin(m).count("1")
        tot = 0
        while m:
            low = m & -m; b = low.bit_length() - 1; m -= low
            tot += rec(chosen + [b])
        return tot
    return n * rec([0]) if g > 1 else n
Ts = {'A1': [[2]], 'A1^2': [[2, 0], [0, 2]], 'A2': [[2, -1], [-1, 2]], 'A1^3': [[2, 0, 0], [0, 2, 0], [0, 0, 2]],
      'A2+A1': [[2, -1, 0], [-1, 2, 0], [0, 0, 2]], 'A3': [[2, -1, 0], [-1, 2, -1], [0, -1, 2]],
      'A1^4': [[2, 0, 0, 0], [0, 2, 0, 0], [0, 0, 2, 0], [0, 0, 0, 2]],
      'A4': [[2, -1, 0, 0], [-1, 2, -1, 0], [0, -1, 2, -1], [0, 0, -1, 2]],
      'D4': [[2, -1, -1, -1], [-1, 2, 0, 0], [-1, 0, 2, 0], [-1, 0, 0, 2]]}
for name, T in Ts.items():
    a, b = count(E8E8, T), count(D16, T)
    print("%-6s degree %d  r(E8+E8) = %d  r(D16+) = %d  difference %d" % (name, len(T), a, b, a - b))
