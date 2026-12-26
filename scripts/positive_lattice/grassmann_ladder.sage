"""grassmann_ladder.sage: the Gr(3, n) ladder (Tom 2026-12-26: "can you go deeper or higher as well you might get your
transformation"). The rectangle seed of Gr(3, n) is the 2 x (n-4) grid: n - 4 columns, each the Gr(3,5) seed (A2), joined
column to column by the same seam. For each n: mutation type (Sage), and the all-plus quasi-Cartan form 2I + |B| of the
grid seed (one uniform rule; for the wild types it is a choice of companion, not a cluster invariant): signature,
determinant, and the row blocks (A_{n-4}, the Gr(2, n-1) seeds) and column blocks (A2).
Result 2026-12-26 (intake/raw/plans_2026-12-26/positive_lattice/NOTES.md):
  n = 5..9: A2, D4, E6, E8, E8^(1,1) (det 3, 4, 3, 1, 0); n >= 10 wild.
  det_b = 2 det_(b-1) - 2 det_(b-2) + det_(b-3), characteristic (x - 1)(x^2 - x + 1): period 6 in n.
  n = 6 chi + 2 (8, 14, 20, 26): even, det 1, signature (10 chi - 2, 2 chi - 2): II_{10chi-2, 2chi-2}.
Usage: sage grassmann_ladder.sage
"""
import itertools, numpy
def grid_B(a, b):
    n = a*b; B = matrix(ZZ, n, n)
    def arr(u, v): return 1 if ((v//b == u//b+1 and v%b == u%b) or (v//b == u//b and v%b == u%b+1) or (u//b == v//b+1 and u%b == v%b+1)) else 0
    for u in range(n):
        for v in range(n): B[u, v] = arr(u, v) - arr(v, u)
    return B
for n in list(range(5, 23)) + [26]:
    b = n - 4; B = grid_B(2, b); Q = ClusterQuiver(B)
    fin = Q.is_mutation_finite()
    mt = Q.mutation_type() if fin else 'infinite (wild)'
    # all-plus companion (the sign choice that worked for Gr(3,8)): its signature on this grid
    A = matrix(ZZ, B.nrows(), B.nrows(), lambda i, j: 2 if i == j else abs(B[i, j]))
    ev = A.change_ring(RDF).eigenvalues(); pos = sum(1 for x in ev if x > 1e-9); zer = sum(1 for x in ev if abs(x) < 1e-9); neg = len(ev) - pos - zer
    rows = [A.matrix_from_rows_and_columns(list(range(r*b, (r+1)*b)), list(range(r*b, (r+1)*b))).det() for r in range(2)]
    cols = [A.matrix_from_rows_and_columns([c, b + c], [c, b + c]).det() for c in range(b)]
    print("Gr(3,%2d): grid 2x%d, rank %2d, %-22s | all-plus form: signature (+%d, 0^%d, -%d), det %s | rows det %s (A_%d each) | columns det %s (A_2)"
          % (n, b, 2*b, str(mt), pos, zer, neg, A.det(), rows, b, sorted(set(cols))))
