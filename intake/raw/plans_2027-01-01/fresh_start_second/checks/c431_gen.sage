p=431
F.<a>=GF(p^2)
from sage.schemes.elliptic_curves.mod_poly import classical_modular_polynomial
Phi=classical_modular_polynomial(2)
R.<X,Y>=PolynomialRing(F)
# supersingular j-invariants
ss=[E.j_invariant() for E in []]
S=PolynomialRing(GF(p),'x')
from sage.schemes.elliptic_curves.ell_finite_field import supersingular_j_polynomial
js=sorted(set(r for r,_ in supersingular_j_polynomial(p).change_ring(F).roots()), key=lambda j:(j not in GF(p), str(j)))
# add j = 0 and 1728 if supersingular (p = 11 mod 12: both)
for j0 in [F(1728),F(0)]:
    if j0 not in js: js.append(j0)
js=sorted(set(js), key=lambda j: (0 if j==F(1728) else 1 if j==F(0) else 2, j not in GF(p), str(j)))
n=len(js); print('n',n)
idx={j:i for i,j in enumerate(js)}
PhiF=Phi.change_ring(F)
B=matrix(ZZ,n,n)
T.<y>=PolynomialRing(F)
for i,j in enumerate(js):
    f=T(PhiF(X=j,Y=y) if False else Phi(j,y)) if False else T(sum(c*j**e1*y**e2 for (e1,e2),c in Phi.dict().items()))
    for r,m in f.roots():
        B[i,idx[r]]+=m
w=[2 if j==F(1728) else 3 if j==F(0) else 1 for j in js]
mass=[6//x for x in w]
print('rowsums',set(sum(B.row(i)) for i in range(n)))
bal=all(mass[i]*B[i,k]==mass[k]*B[k,i] for i in range(n) for k in range(n))
balT=all(mass[i]*B[k,i]==mass[k]*B[i,k] for i in range(n) for k in range(n))
print('balance',bal,'transpose balance',balT, '2*sum mass',2*sum(mass))
fr=[idx[j**p] for j in js]
print('fr invol',all(fr[fr[i]]==i for i in range(n)),'fixed',sum(fr[i]==i for i in range(n)))
print('B fr', all(B[fr[i],fr[k]]==B[i,k] for i in range(n) for k in range(n)))
print('trace',B.trace())
cp=B.charpoly(); x=cp.parent().gen()
print('golden factor?', (x^2+x-1).divides(cp))
M=B*B+B-identity_matrix(ZZ,n)
Mi=M.inverse(); d=lcm([q.denominator() for q in Mi.list()])
N=(d*Mi).change_ring(ZZ)
assert N*M==d*identity_matrix(ZZ,n)
print('d',d)
# Hecke recursion T_{2^k}: T0=I? tree heckePowM: check trace 144 via recursion
Tm=[identity_matrix(ZZ,n),B]
for k in range(2,7): Tm.append(B*Tm[-1]-2*Tm[-2] - (0 if k!=2 else 0))
print('traces T_{2^k} (naive recursion)',[t.trace() for t in Tm])
import json
json.dump({'B':[list(map(int,r)) for r in B.rows()],'mass':[int(m) for m in mass],'fr':[int(f) for f in fr],'N':[list(map(int,r)) for r in N.rows()],'d':int(d)},open('c431.json','w'))
