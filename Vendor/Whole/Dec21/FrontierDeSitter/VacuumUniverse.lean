import Vendor.Whole.Dec21.FrontierDeSitter.ReferenceMinimum
import Vendor.Whole.Dec18.TurokCmHartnollMp.FriedmannBilliard
import Vendor.Whole.Dec21.BilliardBound.Table

/-!
# The certified vacuum in the Friedmann equation and on the billiard table

`RH.FriedmannBilliard` reads Boyle–Turok's Friedmann equation, with dark energy `λ > 0`, spatial curvature `κ` and radiation
`r`, as a point `pt λ κ r` of the upper half plane, Hartnoll–Yang's billiard plane. Here `λ` is the vacuum energy
`V_ref/M₄⁴` at the minimum of `RH.ReferenceWell.exists_deSitter_minimum`, in the units `8πG = 1` of that equation.

* `hubble`: the Hubble rate `√(λ/3)` of that vacuum lies between `4.81·10⁻¹⁸` and `4.85·10⁻¹⁸`.
* `flat_point`: with no spatial curvature the universe is the point `i√(r/λ)`, on the wall `β₁ = 0`.
* `vacuum_universe`: every close-to-flat universe with this vacuum energy is a point of the half plane that solves the
  turning equation, and it lies in the open table of `RH.BilliardBound` exactly when `0 < 3κ < λ < r`.
* `curvature_bound`: so a universe on the table has `κ < 2.4·10⁻³⁵`.

Why it is here: it supplies the hypothesis `0 < λ` of `RH.FriedmannBilliard` with a computed vacuum energy, and puts the
resulting universes on the table that carries the waves of `RH.BilliardBound`.
-/

set_option autoImplicit false

namespace RH.VacuumUniverse

open Real RH.ReferenceWell RH.FriedmannBilliard

/-- The Hubble rate of a vacuum energy in the certified range. -/
theorem hubble {lam : ℝ} (h1 : 6.96 / 10 ^ 35 < lam) (h2 : lam < 7.04 / 10 ^ 35) :
    4.81 / 10 ^ 18 < √(lam / 3) ∧ √(lam / 3) < 4.85 / 10 ^ 18 := by
  constructor
  · rw [lt_sqrt (by norm_num)]
    norm_num at h1 ⊢
    linarith
  · rw [sqrt_lt' (by norm_num)]
    norm_num at h2 ⊢
    linarith

/-- A flat universe is on the imaginary axis, at height `√(r/λ)`. -/
theorem flat_point {lam r : ℝ} (hl : 0 < lam) (hr : 0 ≤ r) : pt lam 0 r = (√(r / lam) : ℝ) * Complex.I := by
  apply Complex.ext
  · rw [pt_re]; simp
  · rw [pt_im hl]
    have e : 4 * lam * r - (3 * 0) ^ 2 = (2 * lam) ^ 2 * (r / lam) := by field_simp; ring
    rw [e, sqrt_mul (by positivity), sqrt_sq (by positivity)]
    simp
    field_simp

/-- A close-to-flat universe is in the open table exactly when `0 < 3κ < λ < r`. -/
theorem mem_table {lam κ r : ℝ} (hl : 0 < lam) (hcf : (3 * κ) ^ 2 < 4 * lam * r) :
    ((pt lam κ r).re, (pt lam κ r).im) ∈ RH.BilliardBound.table ↔ 0 < κ ∧ 3 * κ < lam ∧ lam < r := by
  have hi := pt_im_pos hl hcf
  show 0 < (pt lam κ r).re ∧ (pt lam κ r).re < 1 / 2 ∧ 0 < (pt lam κ r).im ∧
    1 < (pt lam κ r).re ^ 2 + (pt lam κ r).im ^ 2 ↔ _
  rw [pt_normSq hl hcf.le, pt_re, one_lt_div hl, div_lt_iff₀ (by positivity)]
  constructor
  · rintro ⟨h1, h2, -, h3⟩
    refine ⟨?_, by linarith, h3⟩
    by_contra hc
    push Not at hc
    have : 3 * κ / (2 * lam) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by positivity, by linarith, hi, h3⟩

/-- **The universes of the certified vacuum.** There is a local minimum `p` of the reference potential with positive energy
`λ = V_ref/M₄⁴`, and every close-to-flat universe with that vacuum energy is a point of the upper half plane at a root of
its turning equation, in the open billiard table exactly when `0 < 3κ < λ < r`. -/
theorem vacuum_universe : ∃ p : Fin 11 → ℝ, IsLocalMin potential p ∧ 6.96 / 10 ^ 35 < potential p ∧
    potential p < 7.04 / 10 ^ 35 ∧ ∀ κ r : ℝ, (3 * κ) ^ 2 < 4 * potential p * r →
      RH.SheetSwap.turning (potential p : ℂ) (κ : ℂ) (r : ℂ) (pt (potential p) κ r) = 0 ∧ 0 < (pt (potential p) κ r).im ∧
      (((pt (potential p) κ r).re, (pt (potential p) κ r).im) ∈ RH.BilliardBound.table ↔
        0 < κ ∧ 3 * κ < potential p ∧ potential p < r) := by
  obtain ⟨p, h1, h2, h3, -⟩ := exists_deSitter_minimum
  have hl : 0 < potential p := lt_trans (by norm_num) h2
  exact ⟨p, h1, h2, h3, fun κ r h => ⟨turning_pt hl h.le, pt_im_pos hl h, mem_table hl h⟩⟩

/-- A universe on the table with a vacuum energy in the certified range has spatial curvature below `2.4·10⁻³⁵`. -/
theorem curvature_bound {lam κ r : ℝ} (hl : 0 < lam) (h2 : lam < 7.04 / 10 ^ 35) (hcf : (3 * κ) ^ 2 < 4 * lam * r)
    (h : ((pt lam κ r).re, (pt lam κ r).im) ∈ RH.BilliardBound.table) : κ < 2.4 / 10 ^ 35 := by
  have := ((mem_table hl hcf).1 h).2.1
  norm_num at h2 ⊢
  linarith

end RH.VacuumUniverse
