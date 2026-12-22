# quaternion_rung: the Hecke operator of the quaternionic modular group on ℍ⁵

Tom, 2026-12-22: "what are we doing to just connected M-theory with everything I feel like we have lost the plot", then
"Start the operator". The operator is the one the record names as missing in
`intake/raw/thesis_other/notes/hartnoll_turok_packing_bridge_2026-09-06.md` §5 and in the thesis notebook
`11_qm_brandt_arithmetic/sage/_out/90_quantum_rung_H5_scope.txt`: a Hecke correspondence for the quaternionic billiard on
`ℍ⁵`, the rung after Hartnoll–Yang's `ℍ²` (`RH.BilliardBound`) on the ladder `ℍ₂, ℍ₃, ℍ₅, ℍ₉` (`RH.SelbergHalf.ladder_axes`).

## Where the Lean went

`Vendor/Whole/Dec22/QuaternionRung/`, namespace `RH.QuaternionRung`, 85 theorems and 30 definitions, standard axioms
(`Axioms.lean`, `axioms.out`). Each module compiles in under 30 s; `HalfSpace`, `HeckeOperator`, `Cosets` peak near 3 GB,
`Hurwitz` near 6.4 GB (it imports the record's `Vendor.Whole.Nov08.LatticeCollab.HurwitzDivision`, which imports Mathlib).

| Module | Theorems | What it states |
|---|---|---|
| `HalfSpace` | 33 | `ℍ⁵` as Hermitian quaternionic matrices of determinant 1; `δ(S X S†) = δ(S S†) δ(X)` (`delta_cong`); the action `act` and its law (`act_mul`, `act_one`, `act_neg`); `cosh d = 1 + (|z − w|² + (t − s)²)/(2ts)` (`coshDist_eq`) kept by every `S` with `δ(S S†) > 0` (`coshDist_act`) |
| `HeckeOperator` | 19 | the modular group `Gam O` of any subring `O`; equal to Feingold–Kleinschmidt–Nicolai's `SL₂(O)` when `O` is closed under conjugation (`mem_gam_iff`); the Hecke set `Hk O n`; `heckeOp`, independent of the representatives (`heckeOp_indep`) and sending `Γ`-invariant functions to `Γ`-invariant functions (`heckeOp_automorphic`) |
| `Cosets` | 21 | Euclid on the first column (`exists_upper`); every coset of `Hk O n` has an upper-triangular member with entries of norm `≤ n` (`exists_smallTri`), a finite set (`smallTri_finite`); so `Γ \ Hk O n` has a finite set of representatives (`exists_isReps`), for `O` with left division, integral norms and finite balls |
| `Hurwitz` | 12 | the record's Hurwitz order (`DesertOctavian.V172.IsHurwitz`) in `ℍ[ℝ]` (`hurwitz`); its four properties; **`hurwitz_hecke`: `T_n` of the Hurwitz modular group exists at every `n > 0`**; FKN's generators are in it (`fkn_generators`) |

## The group, pinned down

Feingold, Kleinschmidt, Nicolai, *Hyperbolic Weyl groups and the four normed division algebras* (arXiv:0805.3018), read
through the arXiv HTML of v2 by a fetch agent. The text read stops inside §6.2; equation numbers below are the HTML's.
- `SL₂(ℍ) = {S ∈ M₂(ℍ) : det(S S†) = 1}`, with `det` of the Hermitian matrix `S S†` (§5.3). It acts on Hermitian
  `X = [[x⁺, z], [z̄, x⁻]]` by `X ↦ S X S†`. This is the model of `HalfSpace` (`delta`, `herm`, `act`).
- Over the Hurwitz integers `H`: `PSL₂(H)` is all entries in `H`. `PSL₂⁽⁰⁾(H) = {ad − bc ≡ 1 mod C}`, `C = H[H, H]H`,
  has index 3 (Lemma 2). Generators: `[[1, 1], [0, 1]]`, `[[0, 1], [1, 0]]`, `diag(a, b)` with `a, b` units (Prop. 8).
- Table 1: `W⁺(D₄⁺⁺) = PSL₂⁽⁰⁾(H)`, `W⁺(F₄⁺⁺) = PSL₂(H) ⋊ 2`, `W⁺(B₄⁺⁺)`, `W⁺(C₄⁺⁺)` its twisted and extended forms.
- `W⁺(A₄⁺⁺) = PSL₂⁽⁰⁾(I)` over the icosians `I` (field `ℚ(√5)`). `A₄⁺⁺` is the billiard of pure gravity in seven
  dimensions. FKN give this group by generators (`diag(a, a*)`, `[[0, a], [−a*, 0]]`, `[[1, θ], [0, 1]]`) and lattice
  conditions they call necessary but not sufficient; they give no index in `PSL₂(I)`.
- FKN have no Hecke operators, Maass forms or covolumes in the part read.

So the group whose Hecke operators are built here is `SL₂(O)` itself (`Gam O`), for any order. `PSL₂⁽⁰⁾` is a finite-index
subgroup, the Weyl group of one hyperbolic algebra. The Hecke algebra is that of `SL₂(O)`, as `SL₂(ℤ)`'s is for the `ℍ²`
table, whose reflection group is `PGL₂(ℤ)`.

## Quick test (`scratch/coset_count.py`, output `coset_count.out`; not a receipt)

The number of cosets `Γ \ Hk(n)` of the Hurwitz modular group is `∑_{n = AD} h(A) h(D) [O : Od]`, `h(m)` the number of
Hurwitz quaternions of norm `m` up to the 24 units. By enumeration: 24 units; `24(p + 1)` Hurwitz quaternions of norm `p`
at every odd prime up to 59; `[O : Od] = p²` for `|d|² = p`. So `T_p` has `(p + 1)(1 + p²) = 1 + p + p² + p³` terms at
every odd prime up to 59, and 5 at the ramified prime 2.

## What is not proved

- The count `1 + p + p² + p³` is not in Lean. Its first input, the number of Hurwitz quaternions of norm `p`, is:
  `RH.QuaternionRung.ncard_norm_prime` (`24(p + 1)` elements of `hurwitz` of odd prime norm `p`, `p + 1` per unit,
  `ncard_norm_prime_units`), transported from `RH.DLadder.Four.card_S_prime'` through `hur_eq_hurwitzQ`
  (`Vendor/Whole/Dec22/HartnollAdelic/HurwitzCount.lean`). Still missing: `[O : Od] = |d|⁴` and the cosets themselves.
- Not built: `T_p T_q = T_q T_p`; the symmetry of `T_p` on `L²` of a fundamental domain (the pattern of
  `RH.BilliardBound.heckeOp_symm`); a fundamental domain of `PSL₂⁽⁰⁾(H)` or of the icosian group on `ℍ⁵`; the Laplacian on
  `ℍ⁵`; waves and their Hecke eigenvalues.
- The icosians: their norms lie in `ℤ[φ]`, not `ℕ`, so `IntNorm` fails for them. They need `Cosets` with the norm of
  `ℚ(√5)/ℚ`, and the Hecke operators indexed by primes of `ℤ[φ]`.
- No door applies these results yet (`dag/backlog.tsv`: no door).

## Attack points

- The count of `Γ \ Hk(p)` in Lean, from right ideals of norm `p`.
- `T_p T_q = T_q T_p`, from the upper-triangular representatives of `Cosets`.
- An observation, not a theorem: `1 + p + p² + p³` is the number of points of `ℙ³(𝔽_p)`. At `p` the group is `SL₄`
  (`SL₂(ℍ) ≅ Spin(5, 1)`, and `Spin(3, 3) ≅ SL₄` over `ℚ_p`), and this is the degree of its Hecke operator of the
  four-dimensional representation. The same factor multiplies `τ(p)` in the rank-16 eigenvalue `μ16(p)`
  (`RH.GluedGenus.CountCL`, `Δ₁₁[4]`). Whether the two are one operator is not tested.
