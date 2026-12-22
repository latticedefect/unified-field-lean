# Quick test (not a receipt): Pizer's order Z<(1+j)/2, (i+k)/2, (j+ck)/q, k> in (-p,-q), q = 3 mod 4, q | c^2 p + 1.
# Coordinates in the basis, products of the basis, the discriminant, and the reduced norms of the dual lattice.
R.<p,q,c,s,t> = QQ[]
F = R.fraction_field()
def mul(x,y):
    a1,b1,c1,d1 = x; a2,b2,c2,d2 = y   # x = a1 + b1 i + c1 j + d1 k, i^2=-p, j^2=-q, k=ij
    return (a1*a2 - p*b1*b2 - q*c1*c2 - p*q*d1*d2,
            a1*b2 + b1*a2 + q*c1*d2 - q*d1*c2,
            a1*c2 + c1*a2 - p*b1*d2 + p*d1*b2,
            a1*d2 + d1*a2 + b1*c2 - c1*b2)
g = [(F(1)/2,0,F(1)/2,0),(0,F(1)/2,0,F(1)/2),(0,0,1/F(q),c/F(q)),(0,0,0,F(1))]
def coords(x):
    x0,x1,x2,x3 = x
    return (2*x0, 2*x1, q*(x2-x0), x3 - x1 - c*(x2-x0))
for i in range(4):
    for j in range(4):
        print(i,j,[F(z) for z in coords(mul(g[i],g[j]))])
# numeric check of maximality: discriminant
for (P,Q,C) in [(13,7,1),(17,3,1),(73,7,3),(37,19,1),(61,7,2)]:
    assert (C^2*P+1) % Q == 0 and Q % 4 == 3
    B = QuaternionAlgebra(QQ,-P,-Q)
    I,J,K = B.gens()
    O = B.quaternion_order([(1+J)/2,(I+K)/2,(J+C*K)/Q,K])
    print(P,Q,C,'disc',O.discriminant(),'ramified',B.ramified_primes())
