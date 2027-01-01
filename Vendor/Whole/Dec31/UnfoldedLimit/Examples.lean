import Vendor.Whole.Dec31.UnfoldedLimit.Limit
import Vendor.Whole.Dec30.EinsteinLimit.Target
import Vendor.Whole.Dec24.GravityLaw.Root.Theory

/-!
# What the unfolded theorem covers: the old case, and a universe that crosses a wall

Last file of the first half of Root II on the unfolded lattice. Two checks of the hypothesis `Moves`.

* `moves_of_open`: a universe which at every time has one shape off the walls, inside some open copy of the table, is moved by every relabelling. **`moves_of_inTable`**: so a universe in one copy of the table, the case of `EverySolution`, is covered.
* **`wavy_crosses`**: `P = −τ + f(τ) cos θ`, `P' = ¼` with its `λ`, a vacuum metric, has at every time of `[0, 1]` one shape inside the table and another beyond the wall `|z| = 1`; so it is in no single copy of the table (`wavy_not_inTable`), and after `2π` it is inside for good.
* **`wavy_followed`**: it is followed all the same, from any time in `[0, 1]` to any later time, in every smeared field.

Used by name: `everySolutionU` (this folder); `eq_one_of_mem_tile` (`BilliardBound`); `wavy_vacuum_in_table`, `mode_pos` (`Root/Theory.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.UnfoldedLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice
open RH.GravityLaw.Gowdy (late mode wavyP wavyL pt)

open scoped Topology InnerProductSpace

/-- A relabelling that fixes a point inside an open copy of the table is `1`. -/
theorem eq_one_of_fix {g h : W} {z : ℍ} (hz : h • z ∈ tile) (hg : g • z = z) : g = 1 := by
  have h1 : (h * g * h⁻¹) • (h • z) = h • z := by rw [mul_smul, mul_smul, inv_smul_smul, hg]
  have h2 : h * g * h⁻¹ = 1 := eq_one_of_mem_tile hz (by rw [h1]; exact hz)
  simpa using h2

/-- **One shape off the walls at every time is enough.** -/
theorem moves_of_open {w : ℝ × ℝ → ℍ} {a b : ℝ} (H : ∀ t ∈ Icc a b, ∃ θ, ∃ h : W, h • w (t, θ) ∈ tile) : Moves w a b := fun t ht g hg => by
  obtain ⟨θ, h, hh⟩ := H t ht
  exact ⟨θ, fun e => hg (eq_one_of_fix hh e)⟩

/-- **A universe in one copy of the table is covered**: the hypothesis of `EverySolution` implies that of `EverySolutionU`. -/
theorem moves_of_inTable {P P' : Coord 2 → ℝ} {a b : ℝ} (H : EinsteinLimit.InTable P P' a b) : Moves (fun r => gowdyPt P P' (pt r.1 r.2)) a b := by
  obtain ⟨h, hh⟩ := H
  exact moves_of_open fun t ht => ⟨0, h, hh t ht 0⟩

/-! ## The universe that crosses -/

/-- The shape of the wavy universe at the time `τ` and the place `θ`. -/
def wavyPt (τ θ : ℝ) : ℍ := gowdyPt (wavyP (-1)) (fun _ => 1 / 4) (pt τ θ)

theorem wavyPt_re (τ θ : ℝ) : (wavyPt τ θ).re = 1 / 4 := rfl

theorem wavyPt_im (τ θ : ℝ) : (wavyPt τ θ).im = Real.exp (τ - mode τ * Real.cos θ) := by
  show Real.exp (-(-1 * τ + mode τ * Real.cos θ)) = _
  congr 1; ring

/-- The wave is taller than `3` at every time after `0`. -/
theorem three_lt_mode {τ : ℝ} (hτ : 0 ≤ τ) : 3 < mode τ := by
  have h1 : ∀ φ : ℝ, 1 / 2 ≤ Real.cos (Real.exp (-τ) * Real.sin φ) := fun φ => by
    have h1 : |Real.exp (-τ) * Real.sin φ| ≤ 1 := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_one₀ (Real.exp_le_one_iff.2 (neg_nonpos.2 hτ)) (abs_nonneg _) (Real.abs_sin_le_one _)
    have h2 := Real.one_sub_sq_div_two_le_cos (x := Real.exp (-τ) * Real.sin φ)
    have h3 : (Real.exp (-τ) * Real.sin φ) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 h1
    linarith
  have h2 : ∫ _ in (0 : ℝ)..(2 * Real.pi), (1 / 2 : ℝ) ≤ mode τ :=
    intervalIntegral.integral_mono_on Real.two_pi_pos.le (by simp) ((by fun_prop : Continuous _).intervalIntegrable _ _) fun φ _ => h1 φ
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  linarith [Real.pi_gt_three]

/-- At `θ = π` the wavy universe is inside the table at every time after `0`. -/
theorem wavy_inside {τ : ℝ} (hτ : 0 ≤ τ) : wavyPt τ Real.pi ∈ tile := by
  have hy : 1 < (wavyPt τ Real.pi).im := by
    rw [wavyPt_im, Real.cos_pi]
    exact Real.one_lt_exp_iff.2 (by linarith [three_lt_mode hτ])
  refine ⟨?_, ?_, ?_⟩
  · rw [wavyPt_re]; norm_num
  · rw [wavyPt_re]; norm_num
  · show 1 < Complex.normSq (wavyPt τ Real.pi : ℂ)
    rw [Complex.normSq_apply]
    show 1 < (wavyPt τ Real.pi).re * (wavyPt τ Real.pi).re + (wavyPt τ Real.pi).im * (wavyPt τ Real.pi).im
    rw [wavyPt_re]; nlinarith

/-- **The wavy universe lies across the wall `|z| = 1`** at every time of `[0, 1]`: one shape inside the table, another beyond the wall. -/
theorem wavy_crosses {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) : wavyPt τ Real.pi ∈ tile ∧ Complex.normSq (wavyPt τ 0 : ℂ) < 1 := by
  refine ⟨wavy_inside hτ.1, ?_⟩
  have h0 := (wavyPt τ 0).im_pos
  have hy : (wavyPt τ 0).im ≤ 1 / 2 := by
    rw [wavyPt_im, Real.cos_zero]
    have h1 : Real.exp (τ - mode τ * 1) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith [three_lt_mode hτ.1, hτ.2])
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ two_pos (by linarith [Real.exp_one_gt_d9])
    exact h1.trans h2
  rw [Complex.normSq_apply]
  show (wavyPt τ 0).re * (wavyPt τ 0).re + (wavyPt τ 0).im * (wavyPt τ 0).im < 1
  rw [wavyPt_re]; nlinarith

/-- **No single copy of the table holds it.** -/
theorem wavy_not_inTable {τ₀ τ₁ : ℝ} (h0 : τ₀ ∈ Icc (0 : ℝ) 1) (h1 : τ₀ ≤ τ₁) : ¬EinsteinLimit.InTable (wavyP (-1)) (fun _ => 1 / 4) τ₀ τ₁ := by
  rintro ⟨g, hg⟩
  have hm : τ₀ ∈ Icc τ₀ τ₁ := ⟨le_rfl, h1⟩
  obtain ⟨a, b⟩ := wavy_crosses h0
  have e : g = 1 := eq_one_of_mem_tile a (hg τ₀ hm Real.pi)
  have c := hg τ₀ hm 0
  rw [e, one_smul] at c
  exact lt_asymm b c.2.2

theorem wavy_moves {τ₀ τ₁ : ℝ} (h0 : 0 ≤ τ₀) : Moves (fun r => gowdyPt (wavyP (-1)) (fun _ => 1 / 4) (pt r.1 r.2)) τ₀ τ₁ :=
  moves_of_open fun t ht => ⟨Real.pi, 1, by rw [one_smul]; exact wavy_inside (h0.trans ht.1)⟩

/-- **A vacuum universe that lies across a wall is followed by the quantum lattice**: from any time of `[0, 1]`, when it is in no single copy of the table, to any later time, unit states have in the limit `ħ → 0` its value of every smeared field. -/
theorem wavy_followed (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n)
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow (2 * Real.pi) (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) {τ₀ τ₁ : ℝ} (h0 : τ₀ ∈ Icc (0 : ℝ) 1) (h1 : τ₀ ≤ τ₁) :
    IsVacuum (Gowdy.gowdy (wavyP (-1)) (fun _ => 1 / 4) (wavyL (-1))) (Gowdy.base ⁻¹' late (-1)) ∧ ¬EinsteinLimit.InTable (wavyP (-1)) (fun _ => 1 / 4) τ₀ τ₁ ∧
    ∃ x : ∀ ħ, HU (EinsteinLimit.ptsN ħ), (∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖x ħ‖ = 1) ∧ ∀ τ ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test (2 * Real.pi)),
      Tendsto (fun ħ => ⟪x ħ, latFieldU (EinsteinLimit.ptsN ħ) (fun _ _ => f) (V ħ (EinsteinLimit.ptsN ħ)) (τ, v, h) (x ħ)⟫_ℂ) (𝓝[>] 0)
        (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..(2 * Real.pi), h.1 θ * (f v).1 (wavyPt τ θ) : ℝ) : ℂ) * Complex.I))) := by
  obtain ⟨a1, a2, a3, a4, -, a6, -⟩ := wavy_vacuum_in_table (-1) (2 * Real.pi + 1) (2 * Real.pi + 1) (by linarith)
  exact ⟨a6, wavy_not_inTable h0 h1, everySolutionU Real.two_pi_pos f V hV (wavyP (-1)) (fun _ => 1 / 4) (wavyL (-1)) (-1) τ₀ τ₁ a1 a2 a3 a4 (fun _ _ _ => rfl) a6
    (by linarith [h0.1]) h1 (wavy_moves h0.1)⟩

end RH.GravityLaw.UnfoldedLimit

#print axioms RH.GravityLaw.UnfoldedLimit.moves_of_inTable
#print axioms RH.GravityLaw.UnfoldedLimit.wavy_crosses
#print axioms RH.GravityLaw.UnfoldedLimit.wavy_followed
