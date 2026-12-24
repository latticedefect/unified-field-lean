# Exact check of the polar form of the DeWitt wave operator G^{ab} d_a d_b, G^{ab} = delta - 1/2,
# in v = beta(s,x,y): -1/2 s^-2 d_s(s^2 d_s f) + 1/2 s^-2 y^2 (f_xx + f_yy), on monomials in v of degree <= 4.
var('s x y a b c s0')
beta = [s*x/y, s*(1-x)/y, s*(x*(x-1)+y^2)/y]
ok = True; n = 0
for i in range(5):
    for j in range(5-i):
        for k in range(5-i-j):
            F = a^i*b^j*c^k; V = [a, b, c]
            box = sum(((1 if p==q else 0) - 1/2)*diff(diff(F, V[p]), V[q]) for p in range(3) for q in range(3))
            sub = {a: beta[0], b: beta[1], c: beta[2]}
            f = F.subs(sub) if F not in ZZ else SR(F)
            rhs = -1/2/s^2*diff(s^2*diff(f, s), s) + 1/2/s^2*y^2*(diff(f, x, 2) + diff(f, y, 2))
            ok = ok and bool((SR(box).subs(sub) - rhs).simplify_rational() == 0); n += 1
print("polar form exact on", n, "monomials:", ok)
J = matrix(SR, 3, 3, lambda i, j: diff(beta[i], [s, x, y][j]))
G = matrix(SR, 3, 3, lambda i, j: (1 if i==j else 0) - 1)
print("pullback metric:", (J.transpose()*G*J).simplify_rational().list())
for r in (-s0, s0-1):
    print("radial exponent", r, ": (s^2 R')'/R + s0(1-s0) =", (r*(r+1) + s0*(1-s0)).expand())
