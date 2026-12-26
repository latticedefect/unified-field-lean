# positive_lattice: lattices from the amplituhedron's Grassmannians (2026-12-26)

Tom: "put the amplitudehedron over this", "build the lattice like from ampludetudiedrons".

The coordinate ring of Gr(k, n) is a cluster algebra (Scott 2006), the m = 4 amplitudes of n particles live on Gr(4, n),
and a cluster algebra's exchange quiver names a root system. Tool `scripts/positive_lattice/grassmann_lattice.sage`
(Sage, stdout): the grid seed of rectangle Plücker coordinates, its mutation type, and the lattice of its (quasi-)Cartan
companion. Results:

| Grassmannian | role | cluster type | lattice built |
|---|---|---|---|
| Gr(4,6) = Gr(2,6) | 6-particle amplitudes | A₃ | det 4, 12 roots |
| Gr(3,6) | | D₄ | det 4, 24 roots |
| Gr(4,7) = Gr(3,7) | 7-particle amplitudes | E₆ | det 3, 72 roots |
| Gr(3,8) | | E₈ | det 1, even, 240 roots: E₈ |
| Gr(4,8) | 8-particle amplitudes | E₇^(1,1) (elliptic) | semidefinite, 2 null directions; quotient det 2, 126 roots: E₇ |
| Gr(3,9) | | E₈^(1,1) (elliptic) | semidefinite, 2 null directions; quotient det 1, 240 roots: E₈ |

The finite ones come from an acyclic seed of the mutation class (2I − |B|); the elliptic ones from a sign choice on the
grid seed's own edges that makes the quasi-Cartan companion positive semidefinite of corank 2 (65,536 and 131,072
choices searched). So the amplituhedron's Grassmannians run up the exceptional series to E₈, and the first ones of
infinite cluster type are elliptic: the root system gains exactly two null directions (Saito's elliptic root systems).
E₈ is the Mordell–Weil lattice of a rational elliptic surface with irreducible fibers, its 240 roots the 240 sections of
height 2 (Oguiso–Shioda): the first rung of the rank maze (rank33_search/NOTES.md, "The maze"). The next rung, the K3,
comes from gluing, which none of these Grassmannians does.
