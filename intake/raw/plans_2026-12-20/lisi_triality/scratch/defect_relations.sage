# Which triality relations among the six W(D8) monomial classes give E8Anisotropy's D(n) = -(3/2) tau(n) at every n?
# Classes (doubled coords, Lambda = sum over a shell): mu8 = L(y0^8), mu62 = L(y0^6 y1^2), mu44 = L(y0^4 y1^4),
# mu422 = L(y0^4 y1^2 y2^2), mu2222 = L(y0^2 y1^2 y2^2 y3^2), mue = L(y0 ... y7).
from itertools import product, combinations
P = PolynomialRing(QQ, ['y%d' % i for i in range(8)]); Y = P.gens()
rows = [Y[0]-Y[1]+Y[2]+Y[3], Y[0]-Y[1]-Y[2]-Y[3], Y[0]+Y[1]+Y[2]-Y[3], Y[0]+Y[1]-Y[2]+Y[3],
        -Y[4]+Y[5]+Y[6]+Y[7], -Y[4]+Y[5]-Y[6]-Y[7], -Y[4]-Y[5]+Y[6]-Y[7], -Y[4]-Y[5]-Y[6]+Y[7]]   # 2 t y
def cls(e):
    if all(x % 2 == 1 for x in e): return 5
    if any(x % 2 == 1 for x in e): return None
    s = tuple(sorted([x for x in e if x > 0], reverse=True))
    return {(8,): 0, (6, 2): 1, (4, 4): 2, (4, 2, 2): 3, (2, 2, 2, 2): 4}[s]
def vec(f):
    v = vector(QQ, 6)
    for c, m in zip(f.coefficients(), f.monomials()):
        k = cls(m.exponents()[0])
        if k is not None: v[k] += c
    return v
def rel(g):   # 256 L(g) = L(g(2ty)) for degree-8 g
    return 256*vec(g) - vec(g(*rows))
target = vector(QQ, [11, -28, -5, -180, -150, 0])
cands = {'y0^8': Y[0]**8, 'y0^6y1^2': Y[0]**6*Y[1]**2, 'y0^4y1^4': Y[0]**4*Y[1]**4, 'y0^4y1^2y2^2': Y[0]**4*Y[1]**2*Y[2]**2,
         'y0^2y1^2y2^2y3^2': Y[0]**2*Y[1]**2*Y[2]**2*Y[3]**2, 'y0^4y4^4': Y[0]**4*Y[4]**4, 'y0^6y4^2': Y[0]**6*Y[4]**2,
         'y0^2y1^2y4^2y5^2': Y[0]**2*Y[1]**2*Y[4]**2*Y[5]**2, 'e8': prod(Y), 'y0^4y4^2y5^2': Y[0]**4*Y[4]**2*Y[5]**2}
R = {k: rel(g) for k, g in cands.items()}
for k, v in R.items(): print(k, v)
blockA = ['y0^8', 'y0^6y1^2', 'y0^4y1^4', 'y0^4y1^2y2^2', 'y0^2y1^2y2^2y3^2']
M = matrix(QQ, [R[k] for k in blockA]); print("block-a rank", M.rank(), " target in span:", target in M.row_space())
Mall = matrix(QQ, list(R.values())); print("all rank", Mall.rank(), " target in span:", target in Mall.row_space())
for k1, k2 in combinations(R.keys(), 2):
    if target in matrix(QQ, [R[k1], R[k2]]).row_space(): print("pair:", k1, k2, matrix(QQ, [R[k1], R[k2]]).solve_left(target))
for k1 in R:
    if target in matrix(QQ, [R[k1]]).row_space(): print("single:", k1)
# the identity itself, checked on shells n = 1..3
print("check 640 L(y0^8) - 5 L(|y|^8) + 8 L(Re(y0+iy1)^8) = 0: from the classes, |y|^8 =", vec(sum(y**2 for y in Y)**4), " Re iso =", vec(((Y[0] + I*Y[1])**8).change_ring(QQbar) if False else sum(binomial(8, 2*k)*(-1)**k*Y[0]**(8-2*k)*Y[1]**(2*k) for k in range(5))))
