# Generates the monomial lists of RH.LisiTriality.DefectAll and their class coefficients (same classes as `cls`).
import sys
P = PolynomialRing(ZZ, ['y%d' % i for i in range(8)]); Y = P.gens()
def cls(e):
    if all(x % 2 == 0 for x in e):
        c = list(e)
        if 8 in c: return 0
        if 6 in c: return 1
        if c.count(4) == 2: return 2
        if 4 in c: return 3
        return 4
    if all(x % 2 == 1 for x in e): return 5
    return 6
def lean_list(name, f, doc):
    terms = sorted(zip(f.coefficients(), [m.exponents()[0] for m in f.monomials()]), key=lambda t: t[1], reverse=True)
    body = ",\n  ".join("(%d, ![%s])" % (c, ", ".join(str(x) for x in e)) for c, e in terms)
    co = [0]*7
    for c, e in terms: co[cls(e)] += c
    return "/-- %s -/\ndef %s : Poly8 := [\n  %s]\n" % (doc, name, body), co, len(terms)
re8 = sum(binomial(8, 2*k)*(-1)**k*Y[0]**(8-2*k)*Y[1]**(2*k) for k in range(5))
im8 = sum(binomial(8, 2*k+1)*(-1)**k*Y[0]**(8-2*k-1)*Y[1]**(2*k+1) for k in range(4))
specs = [("P1", (Y[0]-Y[1]+Y[2]+Y[3])**8, "`(y₀ − y₁ + y₂ + y₃)⁸`."),
         ("P2", (Y[0]-Y[1]+Y[2]+Y[3])**6*(Y[0]-Y[1]-Y[2]-Y[3])**2, "`(y₀ − y₁ + y₂ + y₃)⁶ (y₀ − y₁ − y₂ − y₃)²`."),
         ("PN", sum(y**2 for y in Y)**4, "`(y₀² + ⋯ + y₇²)⁴`."),
         ("PRe", re8, "`Re (y₀ + i y₁)⁸`."),
         ("PIm", im8, "`Im (y₀ + i y₁)⁸`.")]
out = []
for name, f, doc in specs:
    txt, co, nt = lean_list(name, f, doc)
    out.append(txt)
    print(name, "terms", nt, "coefs", co)
open(sys.argv[1], 'w').write("\n".join(out))
