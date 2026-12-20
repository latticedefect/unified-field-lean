# Coefficients of |x|^8 and P8 in the W(D8) basis, and rational points whose t-invariance equations cut the 6-dim
# space of W(D8)-invariant degree-8 forms down to 2 dimensions (for the Lean statement).
from itertools import product, combinations
h = QQ(1)/2
P = PolynomialRing(QQ, ['x%d' % i for i in range(8)]); X = P.gens()
p = lambda k: sum(x**k for x in X); e8 = prod(X)
B = [p(2)**4, p(2)**2*p(4), p(2)*p(6), p(4)**2, p(8), e8]
def triQ(v):
    a = v
    return [(a[0]-a[1]+a[2]+a[3])/2, (a[0]-a[1]-a[2]-a[3])/2, (a[0]+a[1]+a[2]-a[3])/2, (a[0]+a[1]-a[2]+a[3])/2,
            (-a[4]+a[5]+a[6]+a[7])/2, (-a[4]+a[5]-a[6]-a[7])/2, (-a[4]-a[5]+a[6]-a[7])/2, (-a[4]-a[5]-a[6]+a[7])/2]
R = []
for i, j in combinations(range(8), 2):
    for a, b in product([1, -1], repeat=2):
        v = [0]*8; v[i] = a; v[j] = b; R.append(v)
for s in product([1, -1], repeat=8):
    if s.count(-1) % 2 == 0: R.append([h*x for x in s])
P8 = sum(sum(r[i]*X[i] for i in range(8))**8 for r in R) - 30*p(2)**4
# express P8 in basis B
mons = sorted(set(m for f in B + [P8] for m in f.monomials()))
M = matrix(QQ, [[f.monomial_coefficient(m) for m in mons] for f in B])
cP8 = M.solve_left(vector(QQ, [P8.monomial_coefficient(m) for m in mons]))
print("P8 in basis [p2^4, p2^2 p4, p2 p6, p4^2, p8, e8]:", cP8)
print("check:", sum(c*b for c, b in zip(cP8, B)) == P8)
# t-invariance of P8 and of p2^4 (as polynomials)
Y = triQ(list(X))
print("P8(tx) == P8(x):", P8(*Y) == P8, "  p2(tx) == p2(x):", p(2)(*Y) == p(2))
# points: rows = [b_k(t x) - b_k(x)]
cands = [[1,0,0,0,0,0,0,0],[1,1,0,0,0,0,0,0],[1,0,0,0,1,0,0,0],[1,1,1,1,1,1,1,1],[1,2,0,0,0,0,0,0],[1,1,1,0,0,0,0,0],
         [2,1,1,1,1,1,1,1],[1,0,0,0,0,1,0,0],[1,1,0,0,1,1,0,0],[3,1,1,1,1,1,1,1]]
rows = []; used = []
for v in cands:
    v = [QQ(c) for c in v]; tv = triQ(v)
    row = vector(QQ, [f(*tv) - f(*v) for f in B])
    if matrix(QQ, rows + [row]).rank() > len(rows):
        rows.append(row); used.append(v)
    if len(rows) == 4: break
A = matrix(QQ, rows)
print("points used:", used)
print("equation rows:"); print(A)
print("rank:", A.rank(), " kernel basis:", A.right_kernel().basis())
print("e0 and cP8 in kernel:", A*vector(QQ, [1,0,0,0,0,0]) == 0, A*cP8 == 0)
