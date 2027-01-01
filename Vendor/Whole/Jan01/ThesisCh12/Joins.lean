import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec31.ThesisCh4.Network167b
import Vendor.Whole.Dec31.ThesisCh4.Cascade
import Vendor.Whole.Dec31.ThesisCh4.Signatures
import Vendor.Whole.Dec31.ThesisCh4.HeckeLadder
import Vendor.Whole.Dec31.ThesisCh4.H4Items
import Vendor.Whole.Dec31.ThesisCh8.E8Moments
import Vendor.Whole.Dec31.EdgeModes.Network167
import Vendor.Whole.Dec30.OpenEnd.FractalInvariance
import Vendor.Whole.Nov01.E8Theta
import Vendor.Nov03.FillM8
import Theorems.Thm_RH_Thesis_Ramanujan167_brandt167_ramanujan

/-!
# Thesis chapter 12 (September text): the joins to the tree

Chapter 12's statements that the tree already proves, restated in the chapter's terms and joined by name:

* **Hecke values on the golden plane** (`golden_a47_a11`): `B₄₇ = 7` and `B₁₁ = 0` on the golden (Frobenius-odd) plane
  (`RH.ThesisCh4.HeckeLadder.golden_hecke_table`): `a₄₇(f₆) = 7 = b` and `Tr(T₁₁|W=−1) = 0`.
* **The self-loops** (`self_loops`): the diagonal of `B₂(167)` is `1` at cell 0, `2` at cell 12, `1` at cell 14 and `0`
  elsewhere, total `σ₁ = 4`; cell 11, the fourth CM cell of `RH.ThesisCh4.golden_vector_entries`, carries none (the chapter's
  09-04 correction: `j = 0` has no `T₂` loop).
* **The stationary measure** (`stationary_mass`): the Eichler masses of `RH.FillM8.c167` are one `2`, one `3` and thirteen
  `6`, total `83` (`π ∝ (3, 6, …, 6, 2, 6, 6, 6)/83`).
* **Determinants** (`det_over_three`): `det B₂(p) = −27, 156, 57, 48` (`RH.ThesisCh4.det_B`, `RH.ThesisCh4.Signatures.dets`),
  `det/3 = −9, 52, 19, 16`, `156 = 12·13`.
* **Moore's sum** (`moore_sum`): `h(−167) + h(−788) + h(−263) + h(−1396) = 11 + 10 + 13 + 14 = 48`
  (`RH.ThesisCh4.Cascade.class_numbers`).
* **The perfect-square energy** (`ps_energy_27`): `(3 − 1/φ)² + (3 + φ)² = 27` (`RH.ThesisCh4.Cascade.norm_sum_27`).
* **The spectral cap** (`spectral_cap`): every eigenvalue `t` of `B₂(167)` has `0 ≤ 3 − t ≤ 6` (`RH.ThesisCh4.eigenvalue_bound`),
  and a cusp eigenvalue has `3 − λ ≤ 3 + 2√2` (`RH.Thesis.Ramanujan167.brandt167_ramanujan`, Deligne at 2).
* **E₈ moments and the stencil** (`stencil_norm`): `Σ(r·u)² = 60|u|²`, `Σ(r·u)⁴ = 36|u|⁴ = 3·12|u|⁴`
  (`RH.ThesisCh8.Sept.design_moments`), so `(1/60)Σ(r·u)² = |u|²` and `(1/30)·½·Σ(r·u)² = |u|²`.
* **Shells** (`cross_shell`): each root meets 32 roots of its own Elser–Sloane shell and 24 of the other at inner product 1:
  `32 + 24 = 56`, `32/56 = 4/7`, `24/56 = 3/7` (`RH.ThesisCh4.H4.shell_incidence`).
* **The sterile roots** (`sterile_forty`, `b3_perp_d5`): exactly 40 roots of `RH.Thesis.PackingE8.e8RootsDbl` vanish on
  coordinates `0, 1, 2`; vectors on coordinates `0–2` and on `3–7` are orthogonal.
* **Square Fibonacci** (`fib_square`): `F₁₂ = 144` is the only square past 1 (`RH.OpenEnd.Fractal.modulus`).
* **The orientation module** (`orientation_module`): `42 = 1 + 28 + 13` and the 13 new modes split `7 + 6` under the flip
  (`RH.EdgeModes.net167_split`); `42 − 6 = 36`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RH.ThesisCh12.Joins

open Matrix RH.FillM8 Real

attribute [-instance] Classical.propDecidable Classical.decEq

/-- **`a₄₇ = 7` and `a₁₁ = 0`** on the golden plane. -/
theorem golden_a47_a11 :
    RH.ThesisCh4.HeckeLadder.OnGolden RH.ThesisCh4.HeckeLadder.B47 7 0 ∧
      RH.ThesisCh4.HeckeLadder.OnGolden RH.ThesisCh4.HeckeLadder.B11 0 0 := by
  obtain ⟨-, -, -, h11, -, -, -, -, -, -, -, -, -, h47, -⟩ := RH.ThesisCh4.HeckeLadder.golden_hecke_table
  exact ⟨h47, h11⟩

/-- **The `T₂` self-loops at 167**: `1 + 2 + 1` on cells `0, 12, 14`, none on cell 11. -/
theorem self_loops :
    (fun i => RH.Connect.BrandtGolden.brandt167 i i) = ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1] ∧
      ∑ i, RH.Connect.BrandtGolden.brandt167 i i = 4 ∧ RH.Connect.BrandtGolden.brandt167 11 11 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **The stationary masses at 167**: one `2`, one `3`, thirteen `6`, total `83 = (167 − 1)/2`. -/
theorem stationary_mass :
    (Finset.univ.filter fun i => c167.mass i = 2).card = 1 ∧ (Finset.univ.filter fun i => c167.mass i = 3).card = 1 ∧
      (Finset.univ.filter fun i => c167.mass i = 6).card = 13 ∧ ∑ i, c167.mass i = 83 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **`det/3`**: `−27/3 = −9`, `156/3 = 52 = 4·13`, `57/3 = 19`, `48/3 = 16`, with the tree's determinants. -/
theorem det_over_three :
    (RH.ThesisCh4.Cascade.Bm c197).det = 156 ∧ (RH.ThesisCh4.Cascade.Bm c263).det = 57 ∧
      (RH.ThesisCh4.Cascade.Bm RH.ThesisCh4.c349).det = 48 ∧
      ((-27 : ℤ) / 3 = -9 ∧ (156 : ℤ) / 3 = 52 ∧ (57 : ℤ) / 3 = 19 ∧ (48 : ℤ) / 3 = 16 ∧ (156 : ℤ) = 12 * 13) := by
  obtain ⟨-, -, -, h197, h263, h349⟩ := RH.ThesisCh4.Signatures.dets
  exact ⟨h197, h263, h349, by norm_num⟩

/-- **Moore's class-number chord**: `11 + 10 + 13 + 14 = 48`. -/
theorem moore_sum :
    RH.Gross23.hurwitz12 167 / 12 + RH.Gross23.hurwitz12 788 / 12 + RH.Gross23.hurwitz12 263 / 12 +
      RH.Gross23.hurwitz12 1396 / 12 = 48 := by
  obtain ⟨a, b, c, d⟩ := RH.ThesisCh4.Cascade.class_numbers
  rw [a, b, c, d]

/-- **The orbit-a perfect-square energy `Σ(q + 1 − λ)² = 27`** at `λ = 1/φ, −φ`. -/
theorem ps_energy_27 : (3 - goldenRatio⁻¹) ^ 2 + (3 + goldenRatio) ^ 2 = 27 := by
  have hM : goldenRatio⁻¹ * goldenRatio⁻¹ + goldenRatio⁻¹ = 1 := by
    rw [inv_goldenRatio, goldenConj]; ring_nf
    rw [Real.sq_sqrt (by norm_num)]; ring
  have h := RH.ThesisCh4.Cascade.norm_sum_27 goldenRatio⁻¹ hM
  have e : 4 + goldenRatio⁻¹ = 3 + goldenRatio := by
    rw [inv_goldenRatio, goldenConj, goldenRatio]; ring
  rw [← e, sq, sq]; exact h

/-- **The spectral cap**: every eigenvalue has `0 ≤ 3 − t ≤ 6`; a cusp eigenvalue has `3 − λ ≤ 3 + 2√2`. -/
theorem spectral_cap :
    (∀ t ∈ RH.ThesisCh4.BR.charpoly.roots, 0 ≤ 3 - t ∧ 3 - t ≤ 6) ∧
      ∀ (v : Fin 15 → ℝ) (lam : ℝ), RH.Thesis.Ramanujan167.brandt167.map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v →
        (fun i => (RH.Thesis.Ramanujan167.mass167 i : ℝ)) ⬝ᵥ v = 0 → v ≠ 0 → 3 - lam ≤ 3 + 2 * Real.sqrt 2 := by
  refine ⟨fun t ht => ?_, fun v lam hv hp hne => ?_⟩
  · have := (RH.ThesisCh4.eigenvalue_bound t ht).1
    constructor <;> linarith [le_abs_self t, neg_abs_le t]
  · have h8 := RH.Thesis.Ramanujan167.brandt167_ramanujan v lam hv hp hne
    have hs : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have : |lam| ≤ Real.sqrt 8 := Real.abs_le_sqrt h8
    linarith [neg_abs_le lam]

/-- **The E₈ stencil normalisation**: `(1/60)Σ(r·u)² = |u|²`, `(1/30)·½Σ(r·u)² = |u|²`, `Σ(r·u)⁴ = 3·12·|u|⁴`. -/
theorem stencil_norm (u : Fin 8 → ℚ) :
    1 / 60 * ∑ x ∈ RH.GluedGenus.e8Roots, (x ⬝ᵥ u) ^ 2 = u ⬝ᵥ u ∧
      1 / 30 * (1 / 2 * ∑ x ∈ RH.GluedGenus.e8Roots, (x ⬝ᵥ u) ^ 2) = u ⬝ᵥ u ∧
      ∑ x ∈ RH.GluedGenus.e8Roots, (x ⬝ᵥ u) ^ 4 = 3 * 12 * (u ⬝ᵥ u) ^ 2 := by
  obtain ⟨h2, h4, -⟩ := RH.ThesisCh8.Sept.design_moments u
  refine ⟨by rw [h2]; ring, by rw [h2]; ring, by rw [h4]; ring⟩

/-- **Cross-shell couplings**: 32 within the shell and 24 across, of 56 neighbours: `4/7` and `3/7`. -/
theorem cross_shell :
    (∀ v ∈ RH.Connect.E8Fold.roots, RH.ThesisCh4.H4.inc v true 1 = 32 ∧ RH.ThesisCh4.H4.inc v false 1 = 24) ∧
      32 + 24 = 56 ∧ (32 : ℚ) / 56 = 4 / 7 ∧ (24 : ℚ) / 56 = 3 / 7 := by
  refine ⟨fun v hv => ?_, rfl, by norm_num, by norm_num⟩
  obtain ⟨-, h⟩ := RH.ThesisCh4.H4.shell_incidence
  obtain ⟨h1, h2⟩ := h v hv
  simp only [Prod.mk.injEq] at h1 h2
  exact ⟨h1.2.2.2.1, h2.2.2⟩

/-- **The 40 sterile roots**: exactly 40 roots vanish on coordinates `0, 1, 2` (the `D₅` system, `2·5·4 = 40`). -/
theorem sterile_forty :
    (RH.Thesis.PackingE8.e8RootsDbl.filter fun x => x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0).card = 40 ∧ 2 * 5 * 4 = 40 := by
  refine ⟨by decide +kernel, rfl⟩

/-- **`B₃ ⟂ D₅`**: a vector on coordinates `0–2` is orthogonal to one on `3–7`. -/
theorem b3_perp_d5 (x y : Fin 8 → ℤ) (hx : ∀ i : Fin 8, 3 ≤ i.val → x i = 0) (hy : ∀ i : Fin 8, i.val < 3 → y i = 0) :
    x ⬝ᵥ y = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : 3 ≤ i.val
  · rw [hx i h, zero_mul]
  · rw [hy i (by omega), mul_zero]

/-- **`F₁₂ = 144` is the only square Fibonacci number past 1.** -/
theorem fib_square :
    Nat.fib 12 = 144 ∧ ∀ k : ℕ, 2 ≤ k → (∃ n, Nat.fib n = k ^ 2) → k = 12 := by
  obtain ⟨a, -, -, d⟩ := RH.OpenEnd.Fractal.modulus
  exact ⟨a, d⟩

/-- **The orientation module of level `2·167`**: dimension `42 = 1 + 28 + 13`, the 13 new modes split `7 + 6`;
`42 − 6 = 36`. -/
theorem orientation_module :
    (Module.finrank ℝ RH.EdgeModes.net167.old = 29 ∧ Module.finrank ℝ RH.EdgeModes.net167.new = 13 ∧
      Module.finrank ℝ ↥(RH.EdgeModes.net167.new ⊓ RH.EdgeModes.net167.W 1) = 7 ∧
      Module.finrank ℝ ↥(RH.EdgeModes.net167.new ⊓ RH.EdgeModes.net167.W (-1)) = 6) ∧
      29 + 13 = 42 ∧ 42 - 6 = 36 := by
  obtain ⟨a, -, b, c, d⟩ := RH.EdgeModes.net167_split
  exact ⟨⟨a, b, c, d⟩, rfl, rfl⟩

end RH.ThesisCh12.Joins
