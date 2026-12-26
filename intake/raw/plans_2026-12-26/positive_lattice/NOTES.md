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

## In Lean (2026-12-26, Tom: "Prove it in Lean")
`Vendor/Whole/Dec26/GrassmannCluster/GrassmannE8.lean`, namespace `RH.GrassmannCluster`, standard axioms (`axioms.out`),
every matrix fact by kernel `decide`. `mutate` (Fomin–Zelevinsky), `companion` (2I − |B|), `grid a b` (the rectangle
seed of `Gr(a + 1, a + b + 2)`, mutable part).
- `gr38_typeE8`: `mutateList [0, 1, 6, 7, 2, 3] (grid 2 4)` has companion `CartanMatrix.E₈.submatrix σ8⁻¹ σ8⁻¹`
  (shortest path, by breadth-first search). `gr38_lattice`: its determinant is 1, its diagonal 2, and it has exactly 240
  vectors of norm 2, from the tree's `RH.E8Hodge.e8_unimodular_vendored` and `e8_roots_card_vendored` by reindexing
  (`form_companion_B6`, `roots_companion_B6`).
- `gr47_typeE6`: `mutateList [0, 1, 5] (grid 2 3)` is `E₆`; `grid_transpose_3_2`: `Gr(4,7)`'s seed is `Gr(3,7)`'s transposed.
- `gr48_elliptic_E7`, `gr39_elliptic_E8`: the quasi-Cartan companions `A48`, `A39` of `grid 3 3`, `grid 2 5` satisfy
  `Pᵀ A P = E ⊕ 0 ⊕ 0` with `P Q = 1`.

## Triality, proposed and proved (2026-12-26, Tom: "shouldn't we just propose the method for triality", "Prove and join")
`Vendor/Whole/Dec26/GrassmannCluster/Triality.lean`. The method: triality is the shift `i ↦ i + 2` of the six columns of
`Gr(3,6)`, whose cluster algebra is of type `D₄ = so(8)`.
- `gr36_star`: the rectangle seed mutates (at `0`, then `3`) to the star `Bstar`, centre `0`, legs `1, 2, 3`;
  `companion_Bstar`: its companion is Mathlib's `D 4`; `Bstar_rot`: the leg rotation `ρ4` is a symmetry of it.
- In Plücker coordinates (`pl`, the minor, `pl_eq_det`) the star is the seed `{Δ₁₃₅; Δ₁₂₅, Δ₁₃₄, Δ₃₅₆}`:
  `exchange_leg1..3` (each leg's only mutable neighbour is the centre), `exchange_centre`
  (`Δ₁₃₅ X = Δ₁₂₅Δ₁₃₄Δ₃₅₆ + Δ₁₂₃Δ₃₄₅Δ₁₅₆`, `X = Δ₁₂₄Δ₃₅₆ − Δ₁₂₃Δ₄₅₆`, the lines 12, 34, 56 concurrent).
- `starVar_rot2`, `X_rot2`: the shift by two fixes `Δ₁₃₅` and `X` and turns `Δ₁₂₅ → Δ₁₃₄ → Δ₃₅₆ → Δ₁₂₅`.
- The join, `lisi_tri_eq_rot2`: Lisi's `tri` (`RH.LisiTriality`) is block diagonal on the two `D₄` of `E₈` (doubled
  coordinates 0–3 and 4–7); on each it has a star basis (`bas1`, `bas2`: centre fixed, legs cycled, Gram `4 · companion
  Bstar`, the two blocks orthogonal, all eight in the 240-root shell, `bas_roots`). So Lisi's triality is the shift by two of
  `Gr(3,6)` on each `D₄`, which accounts for its 12 fixed roots (6 per `D₄`, the `A₂` fixed by each).
Physics reading (a hypothesis, not proved): the columns are particle labels, so triality is the cyclic symmetry of six
labels shifted by two, and Lisi's three generations are the three legs of the star.

## The Grassmannians are glued (2026-12-26, Tom: "its fractal", "the grasmanians are glued together", "Prove them")
`Vendor/Whole/Dec26/GrassmannCluster/Seam.lean`, standard axioms.
- The quiver: `left_half`, `right_half`: the `2 × 4` grid of `Gr(3,8)` restricted to `{0,1,4,5}` and to `{2,3,6,7}` is the
  `2 × 2` grid of `Gr(3,6)`; `seam`: the only arrows between the halves are `1 → 2`, `6 → 1`, `5 → 6`.
- `A38_E8`: the all-plus quasi-Cartan companion of the `Gr(3,8)` seed is `P38ᵀ E₈ P38`, `P38` invertible over `ℤ`;
  `halves_D4`: on each half it is `UDᵀ D₄ UD`. So the two `Gr(3,6)` give the two `D₄`, and the seam glues them into `E₈`.
- The glue: `glueClass_eq_zero_iff` (`D₄ ⊕ D₄` = kernel of `y ↦ (y₀ mod 2, (y₀+y₁+y₂+y₃ mod 4)/2)` on `E₈`),
  `glueClass_tri` (Lisi's triality acts on `(ℤ/2)²` by `(a, b) ↦ (a + b, a)`, cycling the three nonzero classes),
  `glue_root_counts` (48 roots in `D₄ ⊕ D₄`, 64 in each glue class, on the list `rootsDbl = e8ShellDbl 1`).
Fractal: the tree's `RH.InversionPath` (`four_e8_lattice`, `leech_from_fivefold_turn`, `e8_tower_min`) repeats one gluing
step from four planes to `E₈` to rank `8·4ⁿ`; joining that tower to this seam is not done.
