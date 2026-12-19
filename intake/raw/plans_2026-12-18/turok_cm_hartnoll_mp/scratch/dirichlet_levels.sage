# Quick test: at prime level p, is "an eigenvector of T_2 that vanishes at a cell fixed by the sheet swap is odd" true?
# The sheet swap F is Sage's hecke_matrix(p) on the Brandt module (a permutation matrix, Gross's B(p)).
# For a fixed cell c the law holds for T_2 alone iff the rows e_c T_2^k span the even functionals, i.e. have rank
# (number of F-orbits).  Also tested: the same with the whole Hecke algebra (T_2, T_3, T_5, T_7) in place of T_2.
import sys
def krylov_rank(e, mats, n):
    V = QQ^n
    basis = [e]; W = V.subspace(basis); frontier = [e]
    while frontier:
        new = []
        for r in frontier:
            for M in mats:
                s = r*M
                if s not in W:
                    basis.append(s); W = V.subspace(basis); new.append(s)
        frontier = new
    return W.dimension()
rows = []
for p in primes(5, 400):
    BM = BrandtModule(p); n = BM.dimension()
    B2 = BM.hecke_matrix(2); F = BM.hecke_matrix(p)
    assert F*F == identity_matrix(n) and F*B2 == B2*F
    perm = [list(F.row(i)).index(1) for i in range(n)]
    fixed = [i for i in range(n) if perm[i] == i]
    even_dim = len(fixed) + (n - len(fixed))//2
    Ts = [BM.hecke_matrix(q) for q in (2, 3, 5, 7) if q != p]
    V = QQ^n
    r2 = [krylov_rank(V.gen(c), [B2], n) for c in fixed]
    rH = [krylov_rank(V.gen(c), Ts, n) for c in fixed]
    ok2 = sum(1 for r in r2 if r == even_dim); okH = sum(1 for r in rH if r == even_dim)
    rows.append((p, n, len(fixed), even_dim, ok2, okH))
    print(p, "dim", n, "fixed", len(fixed), "even", even_dim, "| T2-cyclic fixed cells", ok2, "| Hecke-cyclic", okH,
          "" if ok2 == len(fixed) else "<-- T2 fails at %d cells" % (len(fixed) - ok2),
          "" if okH == len(fixed) else "<-- Hecke fails at %d cells" % (len(fixed) - okH))
    sys.stdout.flush()
print("levels", len(rows), "| all fixed cells T2-cyclic at", sum(1 for r in rows if r[4] == r[2]),
      "| all fixed cells Hecke-cyclic at", sum(1 for r in rows if r[5] == r[2]))
