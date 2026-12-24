# Quick test: certificates M*G = sum c_i * rel_i over Z by successive substitution k*v = r, then division by y^2 - f, h.
P.<t,y,X2,Y2,X3,Y3,l1,l2,l3,x,w> = PolynomialRing(ZZ)
f = lambda s: s^3 - 35*s - 98
h = lambda s: s^3 + 7*s^2 - 21*s - 91
# (var, k, r, name): relation name is  k*var = r  (rel = k*var - r)
SUBS = {'l1': (l1, 2*y, 3*t^2 - 35, 'hl1'), 'l2': (l2, X2 - t, Y2 - y, 'hl2'), 'l3': (l3, 2*Y3, 3*X3^2 - 35, 'hl3'),
        'Y2': (Y2, 16, y*(t^2 + 2*t - 47), 'hY2'), 'X2': (X2, 4, -t^2 - 6*t + 7, 'hX2'),
        'Y3': (Y3, 8, y*(t^2 + 4*t - 29), 'hY3'), 'X3': (X3, 4, t^2 + 2*t - 35, 'hX3')}
ORDER = ['l1', 'l2', 'l3', 'Y2', 'Y3', 'X2', 'X3']
def lean(p): return '(' + str(p).replace('^', ' ^ ') + ')'
def certify(name, G):
    cof = {}; M = P(1); cur = P(G)
    for key in ORDER:
        v, k, r, rn = SUBS[key]
        e = cur.degree(v)
        if e <= 0: continue
        # cur = sum_i c_i v^i ;  k^e cur = sum c_i k^(e-i) (k v)^i ;  (kv)^i - r^i = (kv - r) * q_i
        cs = cur.polynomial(v)   # coefficients in the other variables
        new = P(0); quo = P(0)
        for i in range(e + 1):
            ci = P(cs[i])
            new += ci * k^(e - i) * r^i
            qi = sum((k*v)^j * r^(i - 1 - j) for j in range(i)) if i > 0 else 0
            quo += ci * k^(e - i) * qi
        cof = {n: c * k^e for n, c in cof.items()}
        cof[rn] = cof.get(rn, 0) + quo
        M = M * k^e; cur = new
    # divide cur by (y^2 - f(t)) as a polynomial in y, then the remainder r0(t) + y r1(t) by h(t)
    Q.<Yv> = PolynomialRing(P.base_ring()['t','x','w'])  # placeholder (not used)
    qy = P(0); rem = P(0)
    py = cur.polynomial(y)
    # reduce y^n -> y^(n-2) f
    coeffs = [P(c) for c in py.list()]
    n = len(coeffs) - 1
    while n >= 2:
        c = coeffs[n]
        if c != 0:
            qy += c * y^(n - 2)
            coeffs[n - 2] += c * f(t)
            coeffs[n] = 0
        n -= 1
    # now cur = qy*(y^2 - f) + coeffs[0] + coeffs[1]*y ; need coeffs[0], coeffs[1] divisible by h(t)
    cof['hy'] = cof.get('hy', 0) + qy
    hq = P(0)
    for i, c in enumerate(coeffs[:2]):
        # divide c (poly in t with coefficients in x, w) by h(t)
        ct = c.polynomial(t)
        qq, rr = ct.quo_rem(ct.parent()(h(ct.parent().gen())))
        if rr != 0: print(name, ': REMAINDER NONZERO', rr); return
        hq += P(qq.subs()) * (y^i) if False else P(sum(P(qq[j]) * t^j for j in range(qq.degree() + 1))) * y^i
    cof['ht'] = cof.get('ht', 0) + hq
    # check
    rel = {'ht': h(t), 'hy': y^2 - f(t)}
    for key in ORDER: v, k, r, rn = SUBS[key]; rel[rn] = k*v - r
    assert M*G - sum(c * rel[n] for n, c in cof.items()) == 0, name
    print('--', name, ' M =', M)
    print('  linear_combination ' + ' + '.join('%s * %s' % (lean(c), n) for n, c in cof.items() if c != 0))
import sys
which = sys.argv[1:] if len(sys.argv) > 1 else None
CERTS = [
 ('I2', Y2^2 - f(X2)), ('I3', Y3^2 - f(X3)),
 ('I4x', l1^2 - t - t - X2), ('I4y', -(l1*(X2 - t) + y) - Y2),
 ('I6x', l2^2 - X2 - t - X3), ('I6y', -(l2*(X3 - X2) + Y2) - Y3),
 ('I8x', l3^2 - X3 - X3 - t), ('I8y', -(l3*(t - X3) + Y3) + y),
 ('I10', 6*(t^2 + X2^2 + X3^2) - 210 - 336),
 ('I11', sum(4*s^2 + r*(6*r^2 - 70) for (r, s) in [(t, y), (X2, Y2), (X3, Y3)]) + 4816),
 ('I12', (x - t)*(x - X2)*(x - X3) - h(x)),
 ('I13', x*((x-t)*(x-X2)*(x-X3))^2 + ((6*t^2-70)*(x-t) + 4*y^2)*((x-X2)*(x-X3))^2
          + ((6*X2^2-70)*(x-X2) + 4*Y2^2)*((x-t)*(x-X3))^2 + ((6*X3^2-70)*(x-X3) + 4*Y3^2)*((x-t)*(x-X2))^2
          - (x^7 + 14*x^6 + 343*x^5 - 588*x^4 - 24353*x^3 - 120050*x^2 - 285719*x - 422576)),
 ('I14', w*((x-t)*(x-X2)*(x-X3))^3 - w*(8*y^2 + (6*t^2-70)*(x-t))*((x-X2)*(x-X3))^3
          - w*(8*Y2^2 + (6*X2^2-70)*(x-X2))*((x-t)*(x-X3))^3 - w*(8*Y3^2 + (6*X3^2-70)*(x-X3))*((x-t)*(x-X2))^3
          - w*(x^9 + 21*x^8 - 252*x^7 + 1764*x^6 + 43806*x^5 + 519302*x^4 + 3834740*x^3 + 15183924*x^2 + 27681129*x + 8252237)),
]
for name, G in CERTS:
    if which is None or name in which:
        certify(name, G)
