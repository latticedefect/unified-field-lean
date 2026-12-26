"""grassmann_lattice.sage: lattices from the amplituhedron's Grassmannians (Tom 2026-12-26: "build the lattice like from
amplituhedrons"). The coordinate ring of Gr(k, n) is a cluster algebra (Scott 2006); its initial seed is the grid of
rectangle Plucker coordinates: mutable vertices (i, j), 1 <= i <= k-1, 1 <= j <= n-k-1, arrows (i,j) -> (i+1,j),
(i,j) -> (i,j+1), (i+1,j+1) -> (i,j). Its mutation type names a root system; from an acyclic seed of the class the
Cartan companion 2I - |B| is the Gram matrix of the root lattice. The m = 4 amplitudes of n particles live on Gr(4, n).
For the elliptic types (infinite cluster type, mutation-finite) the edge signs of the grid seed are searched for a
quasi-Cartan companion that is positive semidefinite of corank 2, and the lattice Z^r / radical is built.
Result 2026-12-26: Gr(2,5) A2, Gr(4,6) A3, Gr(3,6) D4, Gr(4,7) E6, Gr(3,8) E8 (det 1, even, 240 roots); Gr(4,8)
E7^(1,1): radical 2, quotient det 2, 126 roots (E7); Gr(3,9) E8^(1,1): radical 2, quotient det 1, 240 roots (E8).
Usage: sage grassmann_lattice.sage
"""
def grid_B(k, n):
    V = [(i, j) for i in range(1, k) for j in range(1, n - k)]
    idx = {v: a for a, v in enumerate(V)}
    B = matrix(ZZ, len(V), len(V))
    def arrow(u, v):
        if u in idx and v in idx:
            B[idx[u], idx[v]] += 1; B[idx[v], idx[u]] -= 1
    for (i, j) in V:
        arrow((i, j), (i + 1, j)); arrow((i, j), (i, j + 1)); arrow((i + 1, j + 1), (i, j))
    return B

def acyclic_cartan(Q, limit=20000):
    for k, Qm in enumerate(Q.mutation_class_iter()):
        if Qm.is_acyclic():
            B = Qm.b_matrix(); r = B.nrows()
            return matrix(ZZ, r, r, lambda a, b: 2 if a == b else -abs(B[a, b]))
        if k > limit: return None
    return None

for (k, n, note) in [(2, 5, "Gr(2,5)"), (4, 6, "Gr(4,6) = Gr(2,6): n = 6 amplitudes"), (3, 6, "Gr(3,6)"),
                     (4, 7, "Gr(4,7) = Gr(3,7): n = 7 amplitudes"), (3, 8, "Gr(3,8)"),
                     (4, 8, "Gr(4,8): n = 8 amplitudes"), (3, 9, "Gr(3,9)")]:
    kk = min(k, n - k)
    B = grid_B(kk, n)
    Q = ClusterQuiver(B)
    try:
        mt = Q.mutation_type()
    except Exception as e:
        mt = 'undetermined (%s)' % str(e)[:60]
    line = "%-38s rank %2d  mutation type %s" % (note, B.nrows(), mt)
    fin = Q.is_mutation_finite()
    line += "  mutation-finite %s" % fin
    print(line, flush=True)
    fintype = any(str(mt).startswith(t) for t in ("['A'", "['D'", "['E'")) and '[1, 1]' not in str(mt)
    if fintype:
        C = acyclic_cartan(Q)
        if C is not None:
            V = pari(C).qfminim(2, 10000)[2]         # vectors of norm <= 2, one of each pair +-v
            print("     lattice: Gram 2I - |B| of an acyclic seed: det %d, even %s, norm-2 vectors %d (roots)"
                  % (C.det(), all(C[a, a] % 2 == 0 for a in range(C.nrows())), 2*len(V)), flush=True)


# elliptic types: a quasi-Cartan companion A (A_ii = 2, |A_ij| = |B_ij|, signs free) that is positive
# semidefinite of corank 2, searched over the edge signs of the grid seed itself; then the lattice Z^r / radical.
import numpy, itertools
for (k, n, note) in [(4, 8, "Gr(4,8): n = 8 amplitudes"), (3, 9, "Gr(3,9)")]:
    kk = min(k, n - k); B = grid_B(kk, n); r = B.nrows()
    edges = [(a, b) for a in range(r) for b in range(a + 1, r) if B[a, b] != 0]
    hit = None
    for signs in itertools.product([1, -1], repeat=len(edges) - (r - 1)):
        # the signs on a spanning tree are fixed to -1 (vertex sign flips make that free); the rest vary
        A = numpy.eye(r)*2.0
        seen = {0}
        adj = {v: [] for v in range(r)}
        for e in edges: adj[e[0]].append(e); adj[e[1]].append(e)
        order = [0]; treeset = set()
        while order:
            v = order.pop()
            for e in adj[v]:
                w = e[1] if e[0] == v else e[0]
                if w not in seen: seen.add(w); treeset.add(e); order.append(w)
        others = [e for e in edges if e not in treeset]
        for e in treeset: A[e[0], e[1]] = A[e[1], e[0]] = -abs(B[e[0], e[1]])
        for e, sg in zip(others, signs): A[e[0], e[1]] = A[e[1], e[0]] = sg*abs(B[e[0], e[1]])
        ev = numpy.linalg.eigvalsh(A)
        if ev.min() > -1e-9 and sum(abs(x) < 1e-9 for x in ev) == 2:
            hit = A; break
    if hit is None:
        print("%-28s no corank-2 semidefinite companion on the grid seed" % note); continue
    C = matrix(ZZ, [[int(round(x)) for x in row] for row in hit])
    K = C.right_kernel_matrix()
    print("%-28s quasi-Cartan companion: positive semidefinite, radical of dimension %d, radical basis %s" % (note, K.nrows(), K.rows()))
    # Z^r / radical: complement on coordinates outside two unit pivots of the radical (echelon form)
    H = K.echelon_form()
    piv = H.pivots()
    if all(abs(H[i, piv[i]]) == 1 for i in range(len(piv))):
        keep = [c for c in range(r) if c not in piv]
        S = C.matrix_from_rows_and_columns(keep, keep)
        V = pari(S).qfminim(2, 10000)[2]
        print("     the lattice Z^%d / radical: rank %d, det %d, even %s, norm-2 vectors %d" % (r, S.nrows(), S.det(), all(S[a, a] % 2 == 0 for a in range(S.nrows())), 2*len(V)))
    else:
        print("     radical pivots not units:", [H[i, piv[i]] for i in range(len(piv))])
