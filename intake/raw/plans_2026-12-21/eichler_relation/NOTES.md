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

No route yet: the door is (E_g) as a count, then (H).

## Next, in order

1. (E_1) for `E8` at every shell as a count in Lean, generalizing `E8Jitterbug.neighbour_roots` from roots to all
   shells.
2. (E_g) in degree `g`, on rank 16: `E8 ⊕ E8` and `D16⁺` in doubled coordinates, from `RH.E8Anisotropy`.
3. (S) by a kernel count.
4. (H), Andrianov's operator.
5. (I) as a named open node.
