# eichler_relation: Eichler's commutation relation, toward `CountCL` at rank 16

Tom, 2026-12-21: "Start Eichler relation", after asking whether `RH.LisiTriality.e8_defect_eq_tau_all` proves the
absolute shtuka (it does not; it is about the E8 rung, which the shtuka already has unconditionally).

## Goal

`RH.GluedGenus.CountCL` for the actual neighbour counts. At every odd `p`, the number of `p`-neighbours of `E8 ⊕ E8`
that are `D16⁺` should be `405 (1 + p + p² + p³)(1 + p¹¹ − τ(p))/691`.
- With `WardBalanced16` it gives `CLSpectrum` (`clSpectrum_of_count_vendored`).
- With `DeligneDelta` it gives the rank-16 Frobenius equation (`globalHolonomy_rank16_of_count_vendored`).
- Equivalently, Kneser's `T_p` acts on the genus vector `v = (405, −286)` by `μ16(p)`. That is Chenevier–Lannes'
  `Δ₁₁[4] ⊕ [7] ⊕ [1]`, measured in the record at `p = 2, 3, 5, 7` (`turok_cm_hartnoll_mp/NOTES.md`).

`CountCL` is a condition on the free data `nbrOdd`. The chain below gives it for the true counts, which is also the
neighbour-count part of `GlobalShtuka.IsStrict` at rank 16.

## Which Eichler relation

**The degree-1 harmonic relation does not give it.**
- A harmonic theta series `θ_{M,P}` with `deg P > 0` depends on how `M` sits in `ℝ¹⁶`, not only on its class.
- Suppose the degree-1 relation held for the scalar vector `v`, with `ϑ_P(v)`'s first coefficient nonzero. For
  `P = harm(x₁⁴)` that coefficient is `16 − 40` on the roots, so it is nonzero. Then the old vectors alone (each root
  orthogonal to `(p¹⁴ − 1)/(p − 1)` isotropic lines) would force an eigenvalue of size about `p¹³`. But
  `μ16(p) ≈ p^{10.5}` (`100800` at `p = 3`).
- So the degree-1 harmonic relation belongs to functions on the genus with harmonic weights (other parameters), not to
  `v`.
- **Correction.** On 2026-12-20 I called `e8_defect_eq_tau_all` "a harmonic-theta identity of the kind the first
  needs". That was wrong on this point. The turok note's "harmonic theta series" is corrected in place.

**The scalar relation is the Siegel one, in degree 4.**
- The relation is `ϑ_g(T_p f) = T_g(p) ϑ_g(f)` (Eichler; Rallis; `T_g(p)` with Andrianov's action on Fourier
  coefficients). Here `ϑ_g(f) = ∑_L f(L) θ^{(g)}_L / |O(L)|`.
- Quick test `scratch/degree_four_first.sage`: on root tuples with Gram `T`, `E8 ⊕ E8` and `D16⁺` agree in degrees
  1–3 and first differ in degree 4.

| `T` | degree | `r(E8 ⊕ E8)` | `r(D16⁺)` | difference |
|---|---|---|---|---|
| A1 | 1 | 480 | 480 | 0 |
| A1², A2 | 2 | 175680, 26880 | 175680, 26880 | 0 |
| A1³, A2+A1, A3 | 3 | 47174400, 8386560, 725760 | same | 0 |
| A1⁴ | 4 | 9064742400 | 8858304000 | 206438400 |
| A4 | 4 | 11612160 | 16773120 | −5160960 |
| D4 | 4 | 7257600 | 2096640 | 5160960 (= \|W(D8)\|) |

- Since `405/|O(E8 ⊕ E8)| = 286/|O(D16⁺)|`, `ϑ_4(v)` is proportional to `θ⁽⁴⁾_{E8⊕E8} − θ⁽⁴⁾_{D16⁺}`. That is a
  multiple of the Schottky form `J` (weight 8, degree 4), nonzero at `T = D4`.

## The chain

- **(E_g), the neighbour identity, at the level of coefficients.** For an even unimodular `L`, an odd prime `p` and a
  `g × g` Gram `T`:

      ∑_ℓ r_{M_ℓ}(T) = ∑_{x ∈ L^g, Gram x = T} λ(span x̄) + #{y ∈ L^g : Gram y = p²T, rank ȳ = 1}

  Here `ℓ` runs over the isotropic lines of `L/pL`, `M_ℓ` is the neighbour, and `λ(W)` is the number of isotropic
  lines orthogonal to `W`. Quick test `scratch/neighbour_identity_e8.sage`: degree 1 on `E8`, where every neighbour is
  `E8` again. `N8(p) r(m)` equals old plus new exactly, for `p = 3, 5, 7` and `m = 1, …, 6`; the shells with `p | m`
  are among them.
- **(H)** The right side is Andrianov's `T_4(p)` acting on the coefficients of `ϑ_4`.
- **(S)** `J(D4) ≠ 0`: the difference 5160960 above. The kernel count of `D4` tuples in both lattices is next.
- **(I)** `J` is a `T_4(p)`-eigenform with eigenvalue `μ16(p)`: the Ikeda lift of `Δ` to degree 4 (Chenevier–Lannes,
  cited). This is the deep input, not in any Lean tree.
- **Then:** `T_p v = μ v` for some `μ` (the genus has two classes and `T_p` is self-adjoint for `1/|O(L)|`), and
  (E_4), (H), (S), (I) give `μ ϑ_4(v) = μ16(p) ϑ_4(v)` with `ϑ_4(v) ≠ 0`. So `μ = μ16(p)`, and `CountCL` follows by
  reciprocity: `#D16⁺-neighbours = 405(N − μ)/691`.

## Lean

`Vendor/Whole/Dec21/EichlerRelation/NeighbourVectors.lean` (`RH.EichlerRelation`, 6 theorems, standard axioms,
`axioms.out`). It is the step of (E_g) at the level of vectors, on the tree's `RH.AbsoluteShtuka.KneserData`:
- `mem_L'_even_iff`: a vector of any even norm lies in the neighbour iff it is old or new. This generalizes
  `RH.E8Jitterbug.mem_L'_root_iff`, which had roots only.
- `lift_mem_L'`, `mem_M_of_lift`, `div_eq`: every `z = kv + py` with `p ∤ k` and norm `2p²c` gives `z/p` in the
  neighbour.
- `tuple_mem_L'_iff`: the version for `g`-tuples.

**Rank 16** (Tom: "Straight to rank 16"). `Vendor/Whole/Dec21/EichlerRelation/Rank16Neighbours.lean`, 16 theorems,
standard axioms, `axioms.out`; 22 with `NeighbourVectors`.
- `tuple_mem_L'_iff_lift` is (E_g) for one neighbour, in degree `g`. For `g` vectors with integral Gram matrix and even
  norms: they lie in the neighbour `L'` iff `p x ∈ (pL + ℤv)^g` and, when `x` already lies in `L`, `x ⊥ v` mod `p`.
  That is, the Gram-`T` configurations of `L'` are the old ones (configurations of `L` orthogonal to the line) and the
  new ones (`1/p` times configurations of `L` with Gram `p²T` on the line).
- `exists_kneser_on_line`: a Kneser step along every nonzero isotropic vector mod an odd `p`. It holds in any lattice
  of `ℚⁿ` with integer coordinates, every `2eᵢ` and, for each `i`, a vector with odd `i`-th coordinate (Construction A
  of a code containing the all-ones word). The construction:
  1. fix the parity of the `i`-th coordinate;
  2. make a second coordinate coprime to it, by Bézout;
  3. take the dual vector `y` as a combination of `2eᵢ` and `2eₖ`;
  4. apply the tree's `RH.HurwitzShtuka.kneserOfIsotropic`.
  No unimodularity proof is needed.
- On `E8 ⊕ E8` (`e8e8 = glue e8 e8`): its integer coordinates, `2eᵢ`, the all-ones vector (`rmWord (0, 1)`),
  integrality and evenness. `e8e8_eichler_line`: for every odd `p` and every vector of `E8 ⊕ E8` that is nonzero and
  isotropic mod `p`, there is a Kneser step of `E8 ⊕ E8` along it, and its neighbour's `g`-tuples are the old and new
  ones. Before this, the tree's Kneser steps of `E8 ⊕ E8` were only `E8`'s glued with an untouched `E8`
  (`RH.GlobalShtuka.kneserGlue`), whose neighbours are all `E8 ⊕ E8`.

Quick tests at `p = 3`, building the neighbour's roots from the theorem's description (old roots plus new roots `z/3`):
- `scratch/rank16_lines.sage`: a split line and 24 random mixed lines of roots and norm-4 vectors each give 480 roots,
  in two components (`E8 ⊕ E8`).
- `scratch/rank16_d16_line.sage`: `v₁` of half-norm 4 (the 2160-orbit) and `v₂` of half-norm 8 in a non-root class
  (the 1920-orbit) give old 156 plus new 324, 480 roots in one component: `D16`, so the neighbour is `D16⁺`. This
  matches the record's `p = 3` measurement (D16⁺ exactly on those orbit pairs).
- Counting classes of `E8/3E8`: `Q = 1` is 240 root classes plus 1920 classes of minimal half-norm 8, `Q = 2` is 2160
  classes of half-norm 4, and the 2240 isotropic classes are the rest.

## Next, in order

1. (E_g) as a count: done 2026-12-27 (`RH.EichlerProof.LatModP.frame_sum`, `Vendor/Whole/Dec27/EichlerProof/FrameSum.lean`),
   `∑_u r_{M_u}(T) = ∑_x λ(x̄) + (p − 1) #{z : Gram p²T, rank z̄ = 1}` over the nonzero isotropic vectors `u`;
   `λ(x̄)` for a nondegenerate frame is `card_isotropic_perp_span` (`PerpQuadric.lean`).
2. Both classes: done 2026-12-27 (`RH.EichlerProof.exists_stepA`, `genus_frames`, `frames_eigen`, `countCL_iff_frames`,
   `Rank16Frames.lean`; Witt is `RH.WittSixteen.wittRank16`). (H) and (I) are now one named statement, `SchottkyEigen`,
   explicit in `schottkyEigen_iff_rankOne` (`Rank16Schottky.lean`), and a theorem at `p = 3` (`schottky_three`).
3. (S): done 2026-12-27 (`RH.EichlerProof.thetaFourDiffers`, `D4Theta.lean`): `r(E8 ⊕ E8, D₄) = 7257600`
   (`rFrames_e8e8_D4`), `r(D16⁺, D₄) = 2096640` (`rFrames_d16_D4`), the Sage values above, by transitivity on adjacent root
   pairs and kernel counts at one pair. `CountCL` is now equivalent to (I) alone (`countCL_iff_schottkyEigen`).
4. (H), Andrianov's operator.
5. (I) as a named open node.
