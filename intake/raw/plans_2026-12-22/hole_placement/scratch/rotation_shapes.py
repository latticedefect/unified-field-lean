# Quick test (not a receipt): glue a hole by its Frobenius root alpha = sqrt(q) e^{-i theta} (dilate and rotate). The quotient
# C*/alpha^Z is a torus of shape tau = i log(alpha)/(2 pi) = theta/(2 pi) + i log q/(4 pi). Here: Ramanujan's Delta
# (q = p^11, cos theta_p = tau(p)/(2 p^(11/2))), the edge (theta = 0) and the photon (alpha = q). Each shape is reduced to
# Hartnoll-Yang's table {0 <= x <= 1/2, x^2 + y^2 >= 1} (PGL2(Z)), and the table distance is the least hyperbolic distance
# over images under SL2(Z) matrices with entries of size at most 6.
import cmath, math, itertools
tau = {2: -24, 3: 252, 5: 4830, 7: -16744, 11: 534612, 13: -577738}
def shape(q, th): return complex(th / (2 * math.pi), math.log(q) / (4 * math.pi))
def reduce(z):
    for _ in range(200):
        z = complex(z.real - round(z.real), z.imag)
        if abs(z) < 1: z = -1 / z
        else: break
    return complex(abs(z.real), z.imag)
def hdist(z, w): return math.acosh(1 + abs(z - w) ** 2 / (2 * z.imag * w.imag))
M = [(a, b, c, d) for a, b, c, d in itertools.product(range(-6, 7), repeat=4) if a * d - b * c == 1]
def tdist(z, w):
    z, w = reduce(z), reduce(w); best = hdist(z, w)
    for a, b, c, d in M:
        for v in (w, complex(-w.real, w.imag)):
            u = (a * v + b) / (c * v + d)
            if u.imag > 0: best = min(best, hdist(z, u))
    return best
S = {}
for p, t in tau.items():
    q = p ** 11; th = math.acos(t / (2 * p ** 5.5)); z = shape(q, th); S[p] = z
    print(f'Delta p={p:2d}  theta/pi={th / math.pi:.4f}  shape={z.real:.4f}+{z.imag:.4f}i  on the table: {reduce(z).real:.4f}+{reduce(z).imag:.4f}i')
for p in (2, 13):
    e = shape(p ** 11, 0); ph = complex(0, math.log(p ** 11) / (2 * math.pi))
    print(f'p={p}: edge (untwisted) {reduce(e).real:.4f}+{reduce(e).imag:.4f}i, photon {reduce(ph).real:.4f}+{reduce(ph).imag:.4f}i')
print('table distances between the Delta holes:')
ps = sorted(S)
for a in ps: print(f'  {a:2d}: ' + '  '.join(f'{tdist(S[a], S[b]):.3f}' for b in ps))
print('two roots of one hole (theta and -theta) are at table distance', round(tdist(shape(2 ** 11, 1.0), shape(2 ** 11, -1.0)), 12))
print('a full turn (theta + 2 pi) moves the shape by 1, table distance', round(tdist(shape(3 ** 11, 1.0), shape(3 ** 11, 1.0 + 2 * math.pi)), 12))
