import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Vendor.Whole.Dec29.SpinSlip.SeaMixing

/-!
# The sum over the sea, seen from each pair's own rest frame

**Status: speculative and exploratory** as far as `α` goes (Tom, 2026-12-29, on all the `α` work). The theorems are proved mathematics.

A weak field with the wave vector `q` along the third axis takes a full state at `p − q/2` to an empty one at `p + q/2`. The two make a pair with the energy `W = E₁ + E₂` and the momentum `q`, so with the rest energy `√(W² − q²)`.
Each pair is seen here from the frame where it is at rest: along the field `p₃ = k √(1 + q²/4e²)`, `e = √(a + k²)`, with `a = m²` plus the square of the part across.

* `boost`: that change of `p₃`; `boost_left`, `boost_right`: the two energies are `(W ∓ qk/e)/2` with `W = √(q² + 4e²)`; `boost_deriv`: its rate is `2E₁E₂/(eW)`.
* **`boost_mixing`**: the mixing over `W`, times that rate, is `q² (1 − k²/e²)/(e (q² + 4e²))`: all of the two energies is gone but `e`.
* **`line_sum`**: so along the field the sum over all pairs with rest energy up to `2√c` is the integral of that over `a + k² ≤ c`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinSlip

open Real Set MeasureTheory Filter Topology
open scoped ENNReal

variable {a q k : ℝ}

/-- The energy in the pair's rest frame. -/
def rest (a k : ℝ) : ℝ := √(a + k ^ 2)

/-- The pair's energy where its momentum is `q`. -/
def pairE (a q k : ℝ) : ℝ := √(q ^ 2 + 4 * (a + k ^ 2))

/-- The two energies at `z ∓ q/2`. -/
def left (a q z : ℝ) : ℝ := √(a + (z - q / 2) ^ 2)
def right (a q z : ℝ) : ℝ := √(a + (z + q / 2) ^ 2)

/-- The mixing of `SeaMixing.lean`, for `p ∓ q/2`: `a` is `m²` and the square of the part of `p` across the field. -/
def mix (a q z : ℝ) : ℝ := 1 - (a + (z - q / 2) * (z + q / 2)) / (left a q z * right a q z)

/-- It is the trace of Dirac's matrices. -/
theorem mix_is (m q : ℝ) (x y z : ℝ) : (free m ![x, y, z + q / 2] * sea m ![x, y, z - q / 2]).trace = ((mix (m ^ 2 + x ^ 2 + y ^ 2) q z : ℝ) : ℂ) := by
  rw [mixing, mix, left, right, energy, energy]
  simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  congr 3
  · ring
  · congr 2 <;> ring

theorem rest_pos (ha : 0 < a) (k : ℝ) : 0 < rest a k := sqrt_pos.2 (by positivity)
theorem rest_sq (ha : 0 < a) (k : ℝ) : rest a k ^ 2 = a + k ^ 2 := sq_sqrt (by positivity)
theorem pairE_pos (ha : 0 < a) (q k : ℝ) : 0 < pairE a q k := sqrt_pos.2 (by positivity)
theorem pairE_sq (ha : 0 < a) (q k : ℝ) : pairE a q k ^ 2 = q ^ 2 + 4 * (a + k ^ 2) := sq_sqrt (by positivity)

/-- The change of the momentum along the field. -/
def boost (a q k : ℝ) : ℝ := k * pairE a q k / (2 * rest a k)

theorem abs_lt_pair (ha : 0 < a) (q k : ℝ) : |q * k / rest a k| < pairE a q k := by
  have he := rest_pos ha k
  have h1 := rest_sq ha k
  have h2 := pairE_sq ha q k
  refine abs_lt_of_sq_lt_sq ?_ (pairE_pos ha q k).le
  have h3 : (q * k / rest a k) ^ 2 ≤ q ^ 2 := by
    rw [div_pow, h1, div_le_iff₀ (by positivity), mul_pow]
    nlinarith [mul_nonneg (sq_nonneg q) ha.le]
  rw [h2]; nlinarith [sq_nonneg k]

/-- The algebra of the boost. -/
theorem boost_alg {e W : ℝ} (he : e ≠ 0) (hW : W ^ 2 = q ^ 2 + 4 * e ^ 2) :
    (e ^ 2 - k ^ 2) + (k * W / (2 * e) - q / 2) ^ 2 = ((W - q * k / e) / 2) ^ 2 ∧ (e ^ 2 - k ^ 2) + (k * W / (2 * e) + q / 2) ^ 2 = ((W + q * k / e) / 2) ^ 2 := by
  constructor <;> field_simp <;> linear_combination (-(e ^ 2 - k ^ 2)) * hW

theorem boost_left (ha : 0 < a) (q k : ℝ) : left a q (boost a q k) = (pairE a q k - q * k / rest a k) / 2 := by
  have h3 := (abs_lt.1 (abs_lt_pair ha q k)).2
  have h := (boost_alg (q := q) (k := k) (e := rest a k) (W := pairE a q k) (rest_pos ha k).ne' (by rw [pairE_sq ha, rest_sq ha])).1
  rw [left, boost, show a = rest a k ^ 2 - k ^ 2 by rw [rest_sq ha]; ring]
  rw [show rest (rest a k ^ 2 - k ^ 2) k = rest a k by rw [rest_sq ha]; congr 1; ring, show pairE (rest a k ^ 2 - k ^ 2) q k = pairE a q k by rw [rest_sq ha]; congr 1; ring, h]
  exact sqrt_sq (by linarith)

theorem boost_right (ha : 0 < a) (q k : ℝ) : right a q (boost a q k) = (pairE a q k + q * k / rest a k) / 2 := by
  have h3 := (abs_lt.1 (abs_lt_pair ha q k)).1
  have h := (boost_alg (q := q) (k := k) (e := rest a k) (W := pairE a q k) (rest_pos ha k).ne' (by rw [pairE_sq ha, rest_sq ha])).2
  rw [right, boost, show a = rest a k ^ 2 - k ^ 2 by rw [rest_sq ha]; ring]
  rw [show rest (rest a k ^ 2 - k ^ 2) k = rest a k by rw [rest_sq ha]; congr 1; ring, show pairE (rest a k ^ 2 - k ^ 2) q k = pairE a q k by rw [rest_sq ha]; congr 1; ring, h]
  exact sqrt_sq (by linarith)

/-- The two energies make the pair's. -/
theorem boost_sum (ha : 0 < a) (q k : ℝ) : left a q (boost a q k) + right a q (boost a q k) = pairE a q k := by
  rw [boost_left ha, boost_right ha]; ring

/-- **The rate of the boost** is `2E₁E₂/(eW)`. -/
theorem boost_deriv (ha : 0 < a) (q k : ℝ) :
    HasDerivAt (boost a q) (2 * (left a q (boost a q k) * right a q (boost a q k)) / (rest a k * pairE a q k)) k := by
  have he := (rest_pos ha k).ne'
  have hW := (pairE_pos ha q k).ne'
  have h1 := rest_sq ha k
  have h2 := pairE_sq ha q k
  have hp : HasDerivAt (fun k : ℝ => a + k ^ 2) (2 * k) k := by simpa using (hasDerivAt_pow 2 k).const_add a
  have d1 : HasDerivAt (rest a) (k / rest a k) k := (hp.sqrt (by positivity)).congr_deriv (by rw [← rest]; field_simp)
  have d2 : HasDerivAt (pairE a q) (4 * k / pairE a q k) k := by
    refine (((hp.const_mul 4).const_add (q ^ 2)).sqrt (by positivity)).congr_deriv ?_
    rw [← pairE]; field_simp
  refine (((hasDerivAt_id' k).mul d2).div (d1.const_mul 2) (by positivity)).congr_deriv ?_
  rw [boost_left ha, boost_right ha]
  simp only [Pi.mul_apply, id]
  field_simp
  have h3 : pairE a q k ^ 2 = q ^ 2 + 4 * rest a k ^ 2 := by rw [h2, h1]
  linear_combination (-k ^ 2) * h3

theorem boost_rate_pos (ha : 0 < a) (q k : ℝ) : 0 < 2 * (left a q (boost a q k) * right a q (boost a q k)) / (rest a k * pairE a q k) := by
  have h := abs_lt.1 (abs_lt_pair ha q k)
  have h1 := rest_pos ha k
  have h2 := pairE_pos ha q k
  have h3 : 0 < left a q (boost a q k) := by rw [boost_left ha]; linarith [h.2]
  have h4 : 0 < right a q (boost a q k) := by rw [boost_right ha]; linarith [h.1]
  positivity

theorem boost_mono (ha : 0 < a) (q : ℝ) : StrictMono (boost a q) :=
  strictMono_of_deriv_pos fun k => by rw [(boost_deriv ha q k).deriv]; exact boost_rate_pos ha q k

theorem boost_surj (ha : 0 < a) (q : ℝ) : Function.Surjective (boost a q) := by
  have hc : Continuous (boost a q) := continuous_iff_continuousAt.2 fun k => (boost_deriv ha q k).continuousAt
  have h1 : ∀ k, 1 ≤ pairE a q k / (2 * rest a k) := fun k => by
    have he := rest_pos ha k
    rw [one_le_div (by positivity)]
    refine le_sqrt_of_sq_le ?_
    rw [mul_pow, rest_sq ha]; nlinarith [sq_nonneg q]
  have e : ∀ k, boost a q k = k * (pairE a q k / (2 * rest a k)) := fun k => by rw [boost]; ring
  refine hc.surjective (tendsto_atTop_mono' _ ?_ tendsto_id) (tendsto_atBot_mono' _ ?_ tendsto_id)
  · filter_upwards [eventually_ge_atTop 0] with k hk
    rw [e]; exact le_mul_of_one_le_right hk (h1 k)
  · filter_upwards [eventually_le_atBot 0] with k hk
    rw [e]; exact mul_le_of_one_le_right hk (h1 k)

/-- **The mixing in the pair's rest frame.** -/
theorem boost_mixing (ha : 0 < a) (q k : ℝ) :
    2 * (left a q (boost a q k) * right a q (boost a q k)) / (rest a k * pairE a q k) *
      (mix a q (boost a q k) / (left a q (boost a q k) + right a q (boost a q k))) =
      q ^ 2 * (1 - k ^ 2 / rest a k ^ 2) / (rest a k * pairE a q k ^ 2) := by
  have h := abs_lt.1 (abs_lt_pair ha q k)
  have he := (rest_pos ha k).ne'
  have hW := (pairE_pos ha q k).ne'
  have h1 := rest_sq ha k
  have h2 := pairE_sq ha q k
  have h3 : left a q (boost a q k) * right a q (boost a q k) ≠ 0 := by
    rw [boost_left ha, boost_right ha]
    exact mul_ne_zero (by linarith [h.2]) (by linarith [h.1])
  have h4 : pairE a q k ^ 2 = q ^ 2 + 4 * rest a k ^ 2 := by rw [h2, h1]
  have h5 : left a q (boost a q k) * right a q (boost a q k) * mix a q (boost a q k) = q ^ 2 / 2 * (1 - k ^ 2 / rest a k ^ 2) := by
    rw [mix, mul_sub, mul_one, mul_div_cancel₀ _ h3, boost_left ha, boost_right ha, boost]
    have h6 : a = rest a k ^ 2 - k ^ 2 := by rw [h1]; ring
    generalize rest a k = e at *
    generalize pairE a q k = W at *
    rw [h6]
    field_simp
    linear_combination (e ^ 2 - k ^ 2) * h4
  rw [boost_sum ha]
  calc _ = 2 * (left a q (boost a q k) * right a q (boost a q k) * mix a q (boost a q k)) / (rest a k * pairE a q k ^ 2) := by field_simp
    _ = _ := by rw [h5]; ring

/-- **The sum along the field**, over all pairs with rest energy up to `2√c`. -/
theorem line_sum (ha : 0 < a) (q c : ℝ) :
    ∫⁻ z in {z | (left a q z + right a q z) ^ 2 - q ^ 2 ≤ 4 * c}, ENNReal.ofReal (mix a q z / (left a q z + right a q z)) =
      ∫⁻ k in {k | a + k ^ 2 ≤ c}, ENNReal.ofReal (q ^ 2 * (1 - k ^ 2 / rest a k ^ 2) / (rest a k * pairE a q k ^ 2)) := by
  have him : {z | (left a q z + right a q z) ^ 2 - q ^ 2 ≤ 4 * c} = boost a q '' {k | a + k ^ 2 ≤ c} := by
    ext z
    obtain ⟨k, rfl⟩ := boost_surj ha q z
    rw [(boost_mono ha q).injective.mem_set_image, mem_setOf_eq, mem_setOf_eq, boost_sum ha, pairE_sq ha]
    constructor <;> intro h <;> linarith
  have hm : MeasurableSet {k : ℝ | a + k ^ 2 ≤ c} := measurableSet_le (by fun_prop) (by fun_prop)
  rw [him, lintegral_image_eq_lintegral_abs_deriv_mul hm (fun k _ => (boost_deriv ha q k).hasDerivWithinAt) (boost_mono ha q).injective.injOn]
  refine lintegral_congr fun k => ?_
  rw [abs_of_pos (boost_rate_pos ha q k), ← ENNReal.ofReal_mul (boost_rate_pos ha q k).le, boost_mixing ha]

end RH.SpinSlip

end
