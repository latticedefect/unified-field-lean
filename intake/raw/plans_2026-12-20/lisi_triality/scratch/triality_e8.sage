# Quick test: Lisi arXiv:2609.12112 eq. (5.1), the e8 root-space triality matrix t = diag(t1, t2),
# against E8 in D8+ coordinates, W(D8), and the degree-8 harmonic invariants.
from itertools import product, combinations
h = QQ(1)/2
t1 = matrix(QQ, [[ h,-h, h, h],[ h,-h,-h,-h],[ h, h, h,-h],[ h, h,-h, h]])
t2 = matrix(QQ, [[-h, h, h, h],[-h, h,-h,-h],[-h,-h, h,-h],[-h,-h,-h, h]])
t = block_diagonal_matrix(t1, t2)
print("t orthogonal:", t*t.transpose() == 1, " t^3 = 1:", t^3 == 1, " det:", t.det(), " t != 1:", t != 1)
print("t1^3, t2^3 = 1:", t1^3 == 1, t2^3 == 1)

def e8_roots(glue_sign):
    R = []
    for i, j in combinations(range(8), 2):
        for a, b in product([1, -1], repeat=2):
            v = [0]*8; v[i] = a; v[j] = b; R.append(vector(QQ, v))
    for s in product([1, -1], repeat=8):
        neg = s.count(-1)
        if neg % 2 == glue_sign:
            R.append(vector(QQ, [h*x for x in s]))
    return R
for g in (0, 1):
    R = e8_roots(g); S = set(tuple(r) for r in R)
    img = [tuple(t*r) for r in R]
    print("glue", "even" if g == 0 else "odd", "minus signs: #roots", len(R),
          " t maps roots to roots:", all(x in S for x in img))
# D4 + D4 sublattice roots: does t preserve them (it should, block-diagonal triality of D4)?
D44 = [r for r in e8_roots(0) if all(x in ZZ for x in r) and (all(x == 0 for x in r[4:]) or all(x == 0 for x in r[:4]))]
SD = set(tuple(r) for r in D44)
print("#D4+D4 roots", len(D44), " t preserves D4+D4 roots:", all(tuple(t*r) in SD for r in D44))
# t not in W(D8): W(D8) elements are signed permutation matrices
is_signed_perm = all(sum(1 for x in row if x != 0) == 1 for row in t.rows())
print("t is a signed permutation (in W(B8)):", is_signed_perm)
# how many integral D8 roots t sends to half-integral ones
R = e8_roots(0); intR = [r for r in R if all(x in ZZ for x in r)]
print("integral roots sent to half-integral:", sum(1 for r in intR if not all(x in ZZ for x in t*r)), "of", len(intR))
# Degree-8 harmonic invariants
P = PolynomialRing(QQ, ['x%d' % i for i in range(8)]); X = vector(P, P.gens())
def act(M, f):
    Y = M.change_ring(P) * X
    return f(*Y)
def lap(f): return sum(f.derivative(x, 2) for x in P.gens())
p = lambda k: sum(x**k for x in P.gens())
e8 = prod(P.gens())
# W(D8) invariants of degree 8: p2^4, p2^2 p4, p2 p6, p4^2, p8, e8
basis = [p(2)**4, p(2)**2*p(4), p(2)*p(6), p(4)**2, p(8), e8]
# harmonic subspace: kernel of the Laplacian on span(basis)
mons = sorted(set(m for f in basis for m in lap(f).monomials()))
L = matrix(QQ, [[lap(f).monomial_coefficient(m) for m in mons] for f in basis])
K = L.left_kernel()
print("dim W(D8)-invariant harmonic degree 8:", K.dimension())
H = [sum(c*b for c, b in zip(k, basis)) for k in K.basis()]
# t-fixed subspace inside the 3-dim harmonic space
allm = sorted(set(m for f in H for m in f.monomials()) | set(m for f in H for m in act(t, f).monomials()))
def coeffs(f): return vector(QQ, [f.monomial_coefficient(m) for m in allm])
A = matrix(QQ, [coeffs(act(t, f) - f) for f in H])
fix = A.left_kernel()
print("dim t-fixed part:", fix.dimension())
Hfix = sum(c*f for c, f in zip(fix.basis()[0], H))
# compare with the record's P8 = sum_roots (r.x)^8 - 30 |x|^8 (E8 roots of norm 2)
P8 = sum((vector(P, list(r)) * X)**8 for r in e8_roots(0)) - 30*p(2)**4
print("record's P8 harmonic:", lap(P8) == 0)
ratio = None
m0 = Hfix.monomials()[0]; ratio = P8.monomial_coefficient(m0) / Hfix.monomial_coefficient(m0)
print("t-fixed harmonic = c * P8 :", P8 == ratio*Hfix, " c =", ratio)
# also: the odd-glue E8 (the other D8+ coset) is not preserved, check P8 built on it
# eq (6.1), e8(-248)_Theta = [so(14)+u(1)]_0 + [14 + 64]_{+1}: count fixed roots and 3-cycles of t on the 240 roots
R = e8_roots(0); S = {tuple(r): r for r in R}
fixed = [r for r in R if t*r == r]
cyc = len([r for r in R if t*r != r]) // 3
fixedCartan = (t - 1).right_kernel().dimension()
print("roots fixed by t:", len(fixed), " 3-cycles:", cyc, " Cartan fixed dim:", fixedCartan)
print("dim g0 (trivial phases) = Cartan fixed + fixed roots + cycles =", fixedCartan + len(fixed) + cyc, "(paper: so(14)+u(1) = 92)")
print("dim g_{+1} = (8 - fixed)/2 + cycles =", (8 - fixedCartan)//2 + cyc, "(paper: 14 + 64 = 78)")
# the fixed roots: their root system
G = matrix(QQ, [list(r) for r in fixed]); print("rank of fixed roots:", G.rank(), " count:", len(fixed))
