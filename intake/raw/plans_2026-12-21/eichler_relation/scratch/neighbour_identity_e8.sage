# Quick test of the degree-1 neighbour identity (the coefficient-level core of Eichler's commutation relation) on E8,
# where every p-neighbour is again E8, so the left side is N8(p) r(m):
#   sum over isotropic lines l of r_{M_l}(m) = sum_{x in L, |x|^2 = 2m} lambda(x mod p) + #{y in L : |y|^2 = 2mp^2, y not in pL}
# lambda(xbar) = number of isotropic lines of F_p^8 orthogonal to xbar (three cases: xbar = 0, isotropic, anisotropic).
def r_E8(m): return 240*sigma(m, 3) if m > 0 else 1
def iso_lines(dim, p):     # isotropic lines of the hyperbolic quadratic space of even dim over F_p
    k = dim // 2; return (p**k - 1)*(p**(k-1) + 1) // (p - 1)
def lam_aniso(p):          # lines in x^perp, a nondegenerate 7-dim space: (p^6 - 1)/(p - 1)
    return (p**6 - 1)//(p - 1)
def lam_iso(p):            # lines in x^perp (7-dim, radical <x>): x itself plus p * (lines of the 6-dim hyperbolic quotient)
    return 1 + p*iso_lines(6, p)
for p in [3, 5, 7]:
    N8 = iso_lines(8, p)
    for m in range(1, 7):
        # vectors of norm 2m: in pL (xbar = 0) iff m = p^2 m', count r(m/p^2); otherwise xbar isotropic iff p | m
        r0 = r_E8(m // p**2) if m % p**2 == 0 else 0
        rest = r_E8(m) - r0
        old = r0*N8 + (rest*lam_iso(p) if m % p == 0 else rest*lam_aniso(p))
        new = r_E8(m*p**2) - r_E8(m)
        lhs = N8*r_E8(m)
        print("p", p, "m", m, " N8 r(m) =", lhs, " old + new =", old + new, " equal:", lhs == old + new)
