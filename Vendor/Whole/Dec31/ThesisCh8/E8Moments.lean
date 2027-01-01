import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec24.PackingJoins.DesignsGegenbauer
import Vendor.Whole.Dec30.ThesisCh8.Roots
import Vendor.Whole.Dec30.ThesisCh8.F4
import Vendor.Whole.Dec31.ThesisCh4.FrameworkJoins

/-!
# Thesis chapter 8 (September text), §8.3.5–8.3.7: the `E₈` moments, the Gram operator, the structure factor

Work list: `dag/plans/2026-12-31_thesis_ch8_lean_todo.md`.

**Used by name.** `RH.PackingJoins.e8_isDesign_seven` (the 240 roots are a spherical 7-design in the moment form: for every
`u` and `k ≤ 7`, `∑ (x·u)^k = sphereMoment 8 k · 240 · 2^{k/2} · |u|^k`), `RH.GluedGenus.e8Roots_card_vendored`,
`e8_inner_counts_vendored`, `e8_not_isDesign_eight_vendored`, `RH.ThesisCh8.fourth_moment`, `confinement_split`,
`RH.ThesisCh8.cards` (`F₄`), `RH.Thesis.Framework.Constants.NB₆_eq`.

**What is proved here.**
* **`design_moments`** (#88, #90): for **every** direction `u`, `∑(x·u)² = 60|u|²`, `∑(x·u)⁴ = 36|u|⁴`,
  `∑(x·u)⁶ = 30|u|⁶`, and the odd moments `1, 3, 5, 7` vanish. The chapter's "isotropic moment table" is this, in every
  direction at once.
* **`structure_factor`** (#87): the Taylor coefficients of `S(q) = ∑_α e^{q·α}` are `240`, `0`, `30|q|²`, `0`, `(3/2)|q|⁴`,
  `0`, `(1/24)|q|⁶`, `0`: the chapter's `240 + 30|q|² + (3/2)|q|⁴`, with the next term `|q|⁶/24` and the first possible
  anisotropy in degree 8 (`e8_not_isDesign_eight_vendored`).
* **`frame`** (#84): `∑_α α_i α_j = 60 δ_ij` (polarisation of the degree-2 moment). **`gram`** (#84): the `240 × 240` Gram
  matrix `G = AAᵀ` satisfies `G² = 60 G` and `tr G = 480`, so its eigenvalues are `60` (eight times) and `0` (232 times):
  the chapter's "full `E₈` Gram spectrum `60⁸ 0²³²`", proved.
* **`axis_cross_moments`** (#89): along coordinate axes `∑ α₀²α₁² = 12`, `∑ α₀⁴α₁² = 6`, `∑ α₀²α₁²α₂² = 2` (true units).
* **The per-root tables** (#46, #79): from every root 56 roots at inner product `1` (the adjacency rows sum to `56`), and
  the fourth moment is `144 = 2·2⁴ + 112` (`rows`, the tree's `e8_inner_counts_vendored`, `fourth_moment`,
  `confinement_split`); `112 = 2·56`, `56 = 8·7`.
* **The cavity arithmetic** (#52): `248 = N_B₆ + rank·N₊ = 144 + 104` with `N_B₆` the tree's Hecke trace
  (`NB₆_eq`), and `288 = |Φ(E₈)| + |Φ(F₄)| = 240 + 48` with both root systems the tree's (`cavity`).

**What it teaches.** The chapter's Tables I–II "every row sums to 56 / 144" and the "equivalence principle" are the
statement that the inner-product distribution from a root is the same for every root (`RH.ThesisCh8.row_sum`); the moment
and structure-factor coefficients are the 7-design. The "Gram spectrum of the full `E₈`" is the tight-frame property
`AᵀA = 60 I`: the roots resolve the identity. None of these needs a sector choice; the sector-resolved entries need the
colour split (`Counts.lean`).

**Triviality check.** The design statements are one instance each of the tree's `e8_isDesign_seven`; the axis moments are
single kernel sums over the 240 doubled roots (the same method as `e8_moment_eight_e1_vendored`).
-/

set_option autoImplicit false

namespace RH.ThesisCh8.Sept

open Finset Matrix RH.GluedGenus

/-- **The design moments in every direction.** -/
theorem design_moments (u : Fin 8 → ℚ) :
    ∑ x ∈ e8Roots, (x ⬝ᵥ u) ^ 2 = 60 * (u ⬝ᵥ u) ∧ ∑ x ∈ e8Roots, (x ⬝ᵥ u) ^ 4 = 36 * (u ⬝ᵥ u) ^ 2 ∧
    ∑ x ∈ e8Roots, (x ⬝ᵥ u) ^ 6 = 30 * (u ⬝ᵥ u) ^ 3 ∧
    ∑ x ∈ e8Roots, (x ⬝ᵥ u) ^ 1 = 0 ∧ ∑ x ∈ e8Roots, (x ⬝ᵥ u) ^ 3 = 0 ∧
    ∑ x ∈ e8Roots, (x ⬝ᵥ u) ^ 5 = 0 ∧ ∑ x ∈ e8Roots, (x ⬝ᵥ u) ^ 7 = 0 := by
  have h := RH.PackingJoins.e8_isDesign_seven
  have e : ∀ k, k ≤ 7 → ∑ x ∈ e8Roots, (x ⬝ᵥ u) ^ k = sphereMoment 8 k * 240 * 2 ^ (k / 2) * (u ⬝ᵥ u) ^ (k / 2) :=
    fun k hk => by rw [h k hk u, e8Roots_card_vendored]; norm_num
  have m2 : sphereMoment 8 2 = 1 / 8 := by simp [sphereMoment]
  have m4 : sphereMoment 8 4 = 3 / 80 := by simp [sphereMoment, Finset.prod_range_succ]; norm_num
  have m6 : sphereMoment 8 6 = 1 / 64 := by simp [sphereMoment, Finset.prod_range_succ]; norm_num
  have mo : ∀ k, k % 2 = 1 → sphereMoment 8 k = 0 := fun k hk => by simp [sphereMoment, hk]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e 2 (by norm_num), m2]; norm_num
  · rw [e 4 (by norm_num), m4]; norm_num
  · rw [e 6 (by norm_num), m6]; norm_num
  · rw [e 1 (by norm_num), mo 1 rfl]; ring
  · rw [e 3 (by norm_num), mo 3 rfl]; ring
  · rw [e 5 (by norm_num), mo 5 rfl]; ring
  · rw [e 7 (by norm_num), mo 7 rfl]; ring

/-- **The structure factor's Taylor coefficients** `(1/k!) ∑ (q·α)^k`, `k = 0 … 7`. -/
theorem structure_factor (q : Fin 8 → ℚ) :
    (∑ x ∈ e8Roots, (x ⬝ᵥ q) ^ 0 = 240) ∧ (∑ x ∈ e8Roots, (x ⬝ᵥ q) ^ 2) / 2 = 30 * (q ⬝ᵥ q) ∧
    (∑ x ∈ e8Roots, (x ⬝ᵥ q) ^ 4) / 24 = 3 / 2 * (q ⬝ᵥ q) ^ 2 ∧
    (∑ x ∈ e8Roots, (x ⬝ᵥ q) ^ 6) / 720 = 1 / 24 * (q ⬝ᵥ q) ^ 3 ∧
    ∑ x ∈ e8Roots, (x ⬝ᵥ q) ^ 1 = 0 ∧ ∑ x ∈ e8Roots, (x ⬝ᵥ q) ^ 3 = 0 ∧
    ∑ x ∈ e8Roots, (x ⬝ᵥ q) ^ 5 = 0 ∧ ∑ x ∈ e8Roots, (x ⬝ᵥ q) ^ 7 = 0 := by
  obtain ⟨h2, h4, h6, h1, h3, h5, h7⟩ := design_moments q
  refine ⟨?_, ?_, ?_, ?_, h1, h3, h5, h7⟩
  · simp [e8Roots_card_vendored]
  · rw [h2]; ring
  · rw [h4]; ring
  · rw [h6]; ring

/-- **The degree-2 moment, polarised**: `∑ (x·u)(x·v) = 60 (u·v)`. -/
theorem second_bilinear (u v : Fin 8 → ℚ) : ∑ x ∈ e8Roots, (x ⬝ᵥ u) * (x ⬝ᵥ v) = 60 * (u ⬝ᵥ v) := by
  have huv := (design_moments (u + v)).1
  have hu := (design_moments u).1
  have hv := (design_moments v).1
  have expand : ∑ x ∈ e8Roots, (x ⬝ᵥ (u + v)) ^ 2 =
      ∑ x ∈ e8Roots, (x ⬝ᵥ u) ^ 2 + 2 * ∑ x ∈ e8Roots, (x ⬝ᵥ u) * (x ⬝ᵥ v) + ∑ x ∈ e8Roots, (x ⬝ᵥ v) ^ 2 := by
    rw [Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [dotProduct_add]; ring
  have hn : (u + v) ⬝ᵥ (u + v) = u ⬝ᵥ u + 2 * (u ⬝ᵥ v) + v ⬝ᵥ v := by
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm v u]; ring
  rw [expand, hu, hv, hn] at huv
  linarith

/-- **The roots are a tight frame**: `∑ α_i α_j = 60 δ_ij`. -/
theorem frame (i j : Fin 8) : ∑ x ∈ e8Roots, x i * x j = if i = j then 60 else 0 := by
  have h := second_bilinear (Pi.single i 1) (Pi.single j 1)
  simp only [dotProduct_single, mul_one] at h
  rw [h]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Pi.single_apply, Ne.symm hij]

/-- The `240 × 8` matrix of roots. -/
def rootMat : Matrix e8Roots (Fin 8) ℚ := fun x i => (x : Fin 8 → ℚ) i

theorem rootMat_gram : rootMat.transpose * rootMat = (60 : ℚ) • (1 : Matrix (Fin 8) (Fin 8) ℚ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rootMat, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_coe_sort e8Roots (fun x => x i * x j), frame]
  split_ifs <;> simp

/-- **The Gram matrix `G = AAᵀ`**: `G² = 60 G`, `tr G = 480`, so the spectrum is `60⁸ 0²³²`. -/
theorem gram : (rootMat * rootMat.transpose) * (rootMat * rootMat.transpose) = (60 : ℚ) • (rootMat * rootMat.transpose) ∧
    (rootMat * rootMat.transpose).trace = 480 := by
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc rootMat.transpose, rootMat_gram, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul]
  · rw [Matrix.trace_mul_comm, rootMat_gram, Matrix.trace_smul, Matrix.trace_one]; norm_num

/-- **Cross moments along the axes** (doubled coordinates: `16·12`, `64·6`, `64·2`). -/
theorem axis_cross_moments :
    ∑ x ∈ e8RootsDbl, x 0 ^ 2 * x 1 ^ 2 = 16 * 12 ∧ ∑ x ∈ e8RootsDbl, x 0 ^ 4 * x 1 ^ 2 = 64 * 6 ∧
    ∑ x ∈ e8RootsDbl, x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 = 64 * 2 := by
  decide +kernel

/-- **The per-root rows**: 56 neighbours at inner product `1`, fourth moment `144 = 32 + 112`, `112 = 2·56 = 2·8·7`. -/
theorem rows {x : Fin 8 → ℤ} (hx : x ∈ e8RootsDbl) :
    (e8RootsDbl.filter fun y => ∑ i, x i * y i = 4).card = 56 ∧
    ∑ y ∈ e8RootsDbl, (((∑ i, x i * y i : ℤ) : ℚ) / 4) ^ 4 = 144 ∧
    (e8RootsDbl.filter fun y => ∑ i, x i * y i = 4 ∨ ∑ i, x i * y i = -4).card = 2 * 56 ∧ (56 : ℕ) = 8 * 7 ∧
    e8RootsDbl.card * 56 / 2 = 6720 := by
  refine ⟨(e8_inner_counts_vendored x hx).2.1, RH.ThesisCh8.fourth_moment hx,
    (RH.ThesisCh8.confinement_split hx).1, rfl, ?_⟩
  rw [e8RootsDbl_card_vendored]

/-- **The cavity arithmetic**, on the tree's objects. -/
theorem cavity : RH.Thesis.Framework.Constants.NB₆ + 8 * 13 = 248 ∧
    e8RootsDbl.card + RH.ThesisCh8.f4.card = 288 ∧ 288 / 12 = 24 ∧ 2 * 248 = 2 * 144 + 2 * 104 := by
  refine ⟨by rw [RH.Thesis.Framework.Constants.NB₆_eq]; norm_num, ?_, by norm_num, by norm_num⟩
  rw [e8RootsDbl_card_vendored, RH.ThesisCh8.cards.2.2.1]

end RH.ThesisCh8.Sept
