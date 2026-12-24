import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.WTDistance
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCFlow

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
noncomputable section
namespace R35.Block

variable {n : ℕ}

/-- The allowed weight ratio loses a square root of the distance of c to 1/2. -/
private theorem tilted_order {t x y : ℝ} (hx : 0 ≤ x)
    (h : x ≤ y) (hr : y ≤ x * (1+t)) :
    2 * stepC (t^2) * (x^2 + y^2 - x*y) ≤ x*y := by
  have hd : (y-x)^2 ≤ (x*t)^2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith) _
  have he : (x*t)^2 ≤ x*y * t^2 := by
    rw [mul_pow, sq x]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hx) (sq_nonneg _)
  have hp : 0 < 1 + t^2 := by positivity
  rw [show 2 * stepC (t^2) = 1 / (1+t^2) by unfold stepC; field_simp,
    div_mul_eq_mul_div, one_mul, div_le_iff₀ hp]
  nlinarith only [hd.trans he]

def depth (s m : ℕ) (i : Fin n) := ramp (s+m) i - s

def tilt (t : ℝ) (s m : ℕ) (i : Fin n) : ℝ := (1+t) ^ depth s m i

theorem tilt_pos {t : ℝ} (ht : 0 ≤ t) (s m : ℕ) (i : Fin n) : 0 < tilt t s m i := by
  unfold tilt
  positivity

theorem tilt_ratio {t : ℝ} (ht : 0 ≤ t) (s m : ℕ) (i j : Fin n) (ha : ¬ Apart i j) :
    tilt t s m i ≤ tilt t s m j * (1+t) := by
  unfold tilt
  rw [← pow_succ]
  apply pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ 1+t)
  have := ramp_adj (s+m) i j ha
  unfold depth
  omega

theorem tilt_budget {t : ℝ} (ht : 0 ≤ t) (s m : ℕ) (i j : Fin n) (ha : ¬ Apart i j) :
    2 * stepC (t^2) * ((tilt t s m i)^2 + (tilt t s m j)^2 -
      tilt t s m i * tilt t s m j) ≤ tilt t s m i * tilt t s m j := by
  rcases le_total (tilt t s m i) (tilt t s m j) with h | h
  · exact tilted_order (tilt_pos ht s m i).le h (tilt_ratio ht s m j i (fun w => ha w.symm))
  · rw [add_comm ((tilt t s m i)^2), mul_comm (tilt t s m i)]
    exact tilted_order (tilt_pos ht s m j).le h (tilt_ratio ht s m i j ha)

end R35.Block
