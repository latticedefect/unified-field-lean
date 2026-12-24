import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonLinkLoss.LossWeyl

set_option autoImplicit false

open YMCentre.Toy2D

noncomputable section
namespace R35.Loss

def mean (r : ℝ) : ℝ := radial r (fun z => z) / Zβ r

theorem center_zero (r : ℝ) : radial r (fun z => z - mean r) = 0 := by
  rw [radial_sub r (f := fun z => z) (g := fun _ => mean r) continuous_id continuous_const,
    radial_const]
  unfold mean
  rw [div_mul_cancel₀ _ (Zβ_pos r).ne', sub_self]

theorem mean_bound (r : ℝ) : |mean r| ≤ 1 := by
  have hi : Continuous (fun z : ℝ => z) := continuous_id
  have h1 := radial_mono r hi (g := fun _ => 1) continuous_const fun z hz => (abs_le.mp hz).2
  have h2 := radial_mono r (f := fun _ => -1) continuous_const hi fun z hz => (abs_le.mp hz).1
  rw [radial_const, one_mul] at h1
  rw [radial_const, neg_one_mul] at h2
  unfold mean
  rw [abs_div, abs_of_pos (Zβ_pos r), div_le_iff₀ (Zβ_pos r), one_mul]
  exact abs_le.mpr ⟨h2,h1⟩

/-- Three transverse directions together have unnormalized moment at
least 3 Z / (4 + κ). The tilt itself may be negative. -/
theorem transverse_floor (r κ : ℝ) (hr : |r| ≤ κ) :
    3 * Zβ r ≤ (4 + κ) * radial r (fun z => 1 - z ^ 2) := by
  have hf : Continuous (fun z : ℝ => 3 - (4 + κ) * (1 - z ^ 2)) := by fun_prop
  have hg : Continuous (fun z : ℝ => (z - 0) * score r z - (1 - z ^ 2)) := by
    unfold score
    fun_prop
  have h := radial_mono r hf hg (by
    intro z hz
    have hq : 0 ≤ 1 - z ^ 2 := by nlinarith [sq_abs z, abs_nonneg z]
    have hrz : r * z ≤ κ := calc
      r * z ≤ |r| * |z| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ κ * 1 := mul_le_mul hr hz (abs_nonneg _) ((abs_nonneg _).trans hr)
      _ = κ := mul_one _
    unfold score
    linear_combination mul_le_mul_of_nonneg_right hrz hq)
  have hq : Continuous (fun z : ℝ => (4 + κ) * (1 - z ^ 2)) := by fun_prop
  rw [radial_ibp, radial_sub r (f := fun _ => 3) continuous_const hq,
    radial_const, radial_scale] at h
  exact sub_nonpos.mp h

/-- Compare the score at z to the score at the actual tilted mean.
This uses no distributional symmetry about that mean. -/
theorem axial_floor (r κ : ℝ) (hr : |r| ≤ κ) :
    radial r (fun z => 1 - z ^ 2) ≤
      (3 + 2 * κ) * radial r (fun z => (z - mean r) ^ 2) := by
  let m := mean r
  have h1 : Continuous (fun z : ℝ => (3 + 2 * κ) * (z - m) ^ 2) := by fun_prop
  have h2 : Continuous (fun z : ℝ => score r m * (z - m)) := by fun_prop
  have hs : Continuous (fun z : ℝ => (3 + 2 * κ) * (z - m) ^ 2 + score r m * (z - m)) :=
    h1.add h2
  have hq : Continuous (fun z : ℝ => 1 - z ^ 2) := by fun_prop
  have hf : Continuous (fun z => (z - m) * score r z - (1 - z ^ 2)) := by
    unfold score
    fun_prop
  have hg : Continuous (fun z => (3 + 2 * κ) * (z - m) ^ 2 + score r m * (z - m) -
      (1 - z ^ 2)) := hs.sub hq
  have h := radial_mono r hf hg (by
    intro z hz
    have hzm : r * (z + m) ≤ 2 * κ := calc
      r * (z + m) ≤ |r| * |z + m| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ κ * (1 + 1) := mul_le_mul hr ((abs_add_le z m).trans
        (add_le_add hz (mean_bound r))) (abs_nonneg _) ((abs_nonneg _).trans hr)
      _ = 2 * κ := by ring
    unfold score
    linear_combination mul_le_mul_of_nonneg_right hzm (sq_nonneg (z - m)))
  rw [radial_ibp, radial_sub r hs hq, radial_add r h1 h2, radial_scale, radial_scale] at h
  unfold m at h
  rw [center_zero, mul_zero, add_zero] at h
  exact sub_nonneg.mp h

theorem radial_square (r a c : ℝ) :
    radial r (fun z => (a * z - c) ^ 2) =
      a ^ 2 * radial r (fun z => (z - mean r) ^ 2) + (a * mean r - c) ^ 2 * Zβ r := by
  let b := 2 * a * (a * mean r - c)
  have h1 : Continuous (fun z : ℝ => a ^ 2 * (z - mean r) ^ 2) := by fun_prop
  have h2 : Continuous (fun z : ℝ => b * (z - mean r)) := by fun_prop
  have hs : Continuous (fun z : ℝ => a ^ 2 * (z - mean r) ^ 2 + b * (z - mean r)) :=
    h1.add h2
  have he (z : ℝ) : (a * z - c) ^ 2 =
      a ^ 2 * (z - mean r) ^ 2 + b * (z - mean r) + (a * mean r - c) ^ 2 := by
    unfold b
    ring
  rw [funext he]
  rw [radial_add r hs (g := fun _ => (a * mean r - c) ^ 2) continuous_const,
    radial_add r h1 h2, radial_scale, radial_scale, center_zero, radial_const, mul_zero, add_zero]

theorem uncentered_square (r a : ℝ) :
    radial r (fun z => (a * z - 0) ^ 2) =
      a ^ 2 * (Zβ r - radial r (fun z => 1 - z ^ 2)) := by
  have h2 : Continuous (fun z : ℝ => z ^ 2) := by fun_prop
  simp only [sub_zero, mul_pow]
  rw [radial_scale, radial_sub r (f := fun _ => 1) continuous_const h2, radial_const,
    one_mul, sub_sub_cancel]

end R35.Loss
