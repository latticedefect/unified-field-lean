# Quick test, second part: at the levels where the law fails, which Hecke-simple factor of the Brandt module vanishes
# at a fixed cell, what is its sign under the sheet swap, and does its L-function vanish at the centre?
# Factors are matched to modular-symbol factors by the characteristic polynomial of T_2 (and T_3 when needed).
import sys
for p in [109, 139, 179, 199, 227, 307, 313, 389]:
    BM = BrandtModule(p); n = BM.dimension()
    F = BM.hecke_matrix(p); T2 = BM.hecke_matrix(2); T3 = BM.hecke_matrix(3)
    perm = [list(F.row(i)).index(1) for i in range(n)]
    fixed = [i for i in range(n) if perm[i] == i]
    S = ModularSymbols(p, 2, sign=1).cuspidal_submodule()
    msf = {}
    for A in S.decomposition():
        key = (A.hecke_polynomial(2), A.hecke_polynomial(3))
        msf[key] = A
    # Hecke-simple factors of the Brandt module (acting on the right on row vectors; use the transpose for kernels)
    V = QQ^n
    for (f2, e) in T2.charpoly().factor():
        K = (f2(T2.transpose())^e).kernel()          # invariant subspace of column vectors v with f2(T2)^e v = 0
        subs = [K]
        if K.dimension() > f2.degree():
            M3 = T3.transpose().restrict(K) if False else None
        for W in subs:
            d = W.dimension()
            basis = W.basis()
            sign = None
            Fb = [F*b for b in basis]
            if all(Fb[i] == basis[i] for i in range(d)): sign = +1
            elif all(Fb[i] == -basis[i] for i in range(d)): sign = -1
            zero_cells = [c for c in fixed if all(b[c] == 0 for b in basis)]
            if zero_cells and f2 != (f2.parent().gen() - 3):
                cands = [A for (k, A) in msf.items() if k[0] == f2^e or k[0] == f2]
                lr = [A.abelian_variety().lseries().rational_part() if hasattr(A, 'abelian_variety') else None for A in cands]
                print(p, "factor T2-poly degree", f2.degree(), "mult", e, "dim", d, "swap sign", sign,
                      "vanishes at fixed cells", zero_cells, "of", fixed, "| L(A,1)/Omega =", lr)
                sys.stdout.flush()
