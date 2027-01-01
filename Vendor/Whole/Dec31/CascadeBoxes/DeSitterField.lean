import Mathlib

/-!
# The vacuum of de Sitter space is warm: `H/2π`, whatever the mass

Tom, 2026-12-31: "do all of it". The box is from Emad Mostaque's CASCADE (`Determination.freeFall`). In the tree: de Sitter space closes smoothly at `H/2π` (`RH.DeSitterHole.deSitter_temperature`), the accelerated observer and the hole with their particles counted (`unruh`, `hawking_number`). Here is a field on de Sitter space.

**In plain words.** An observer falls freely in an empty universe that expands at the rate `H`. What the vacuum of a field tells them about two moments depends on the two places only through one number, `cosh H(s − t)`. That number comes back to itself when the time is moved by `2πi/H`. So the field is in heat balance at `T = H/2π`, for every mass and every dimension, and at no other temperature.

* `fall`, `fall_dot`: a free fall on the hyperboloid, and the one number.
* `slit`: the plane without `[1, ∞)`, where a vacuum function of that number is analytic. `cosh_mem`: the strip `0 < Im z < 2π/H` is carried into it.
* `Balanced`: heat balance of a two-point function on a strip: analytic there, and `W(iβ − z) = W(z)`, which exchanges the order of the two moments.
* **`vacuum_balanced`**: every vacuum function is in balance at `β = 2π/H`. **`balanced_iff`**: if it grows without bound when the two moments meet, `2π/H` is the only one. `temperature`: `Λ = 3H² = 12π²T²`.
* `conformal`: the function of the massless conformal field is one, so the statement is not empty. With the acceleration `a` in the place of `H` the same theorem is the one for the accelerated observer in flat space (`rindler_dot`).

**What it is not.** That a given field has such a vacuum function: that it depends on the one number and is analytic off the slit is what is used of the vacuum. Detector rates and the equation of the field are not here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CascadeBoxes

open Set Filter Complex

open scoped Topology Real

/-- **A free fall** in de Sitter space of radius `1/H`, in the plane of the time and one direction. -/
def fall (H t : ℝ) : ℝ × ℝ := (Real.sinh (H * t) / H, Real.cosh (H * t) / H)

/-- The fall stays on the hyperboloid, and two of its moments have one number. -/
theorem fall_dot {H : ℝ} (hH : H ≠ 0) (s t : ℝ) : H ^ 2 * (-((fall H s).1 * (fall H t).1) + (fall H s).2 * (fall H t).2) = Real.cosh (H * (s - t)) := by
  rw [mul_sub, Real.cosh_sub]; simp only [fall]; field_simp; ring

/-- For an observer of acceleration `a` in flat space the distance of two moments is a function of the same number. -/
theorem rindler_dot {a : ℝ} (ha : a ≠ 0) (s t : ℝ) : -((fall a s).1 - (fall a t).1) ^ 2 + ((fall a s).2 - (fall a t).2) ^ 2 = 2 / a ^ 2 * (1 - Real.cosh (a * (s - t))) := by
  rw [show a * (s - t) = a * s - a * t by ring, Real.cosh_sub]; simp only [fall]
  have h1 := Real.cosh_sq (a * s)
  have h2 := Real.cosh_sq (a * t)
  field_simp
  linear_combination h1 + h2

/-- The plane without the half-line from `1`. -/
def slit : Set ℂ := {w | ¬(w.im = 0 ∧ 1 ≤ w.re)}

/-- The strip. -/
def strip (β : ℝ) : Set ℂ := {z | z.im ∈ Ioo 0 β}

theorem isOpen_strip (β : ℝ) : IsOpen (strip β) := isOpen_Ioo.preimage continuous_im

theorem cosh_parts (x y : ℝ) : (cosh ((x : ℂ) + y * I)).re = Real.cosh x * Real.cos y ∧ (cosh ((x : ℂ) + y * I)).im = Real.sinh x * Real.sin y := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  constructor <;> simp [cosh_ofReal_re, sinh_ofReal_re, cos_ofReal_re, sin_ofReal_re]

theorem cosh_period (w : ℂ) : cosh (w + 2 * π * I) = cosh w := by
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_two_pi, Complex.sin_two_pi]; simp

/-- **The strip of height `2π/H` is carried off the slit.** -/
theorem cosh_mem {H : ℝ} (hH : 0 < H) {z : ℂ} (hz : z ∈ strip (2 * π / H)) : cosh (H * z) ∈ slit := by
  rintro ⟨h1, h2⟩
  have e : (H * z : ℂ) = ((H * z.re : ℝ) : ℂ) + ((H * z.im : ℝ) : ℂ) * I := by
    conv_lhs => rw [← re_add_im z]
    push_cast; ring
  have e1 : (cosh (H * z)).re = Real.cosh (H * z.re) * Real.cos (H * z.im) ∧ (cosh (H * z)).im = Real.sinh (H * z.re) * Real.sin (H * z.im) := by
    rw [e]; exact cosh_parts _ _
  have y0 : 0 < H * z.im := mul_pos hH hz.1
  have y1 : H * z.im < 2 * π := by have := hz.2; rw [lt_div_iff₀ hH] at this; linarith
  rw [e1.1] at h2
  rw [e1.2] at h1
  rcases mul_eq_zero.1 h1 with h | h
  · rw [Real.sinh_eq_zero.1 h, Real.cosh_zero, one_mul] at h2
    have h3 : Real.cos (H * z.im) = 1 := le_antisymm (Real.cos_le_one _) h2
    exact y0.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) y1).1 h3)
  · have h3 : H * z.im = π := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h4 | h4
      · exact (Real.sin_pos_of_pos_of_lt_pi y0 h4).ne' h
      · have h5 := Real.sin_pos_of_pos_of_lt_pi (x := H * z.im - π) (by linarith) (by linarith)
        rw [Real.sin_sub_pi, h, neg_zero] at h5
        exact lt_irrefl _ h5
    rw [h3, Real.cos_pi] at h2
    linarith [Real.cosh_pos (H * z.re)]

/-- **Heat balance of a two-point function** at the inverse temperature `β`. -/
def Balanced (β : ℝ) (W : ℂ → ℂ) : Prop := DifferentiableOn ℂ W (strip β) ∧ ∀ z ∈ strip β, W (β * I - z) = W z

/-- What the vacuum tells about two moments of the fall, a complex time `z` apart. -/
def vac (H : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ := F (cosh (H * z))

variable {H : ℝ} {F : ℂ → ℂ}

theorem isOpen_slit : IsOpen slit := by
  have : slit = {w : ℂ | w.im = 0 ∧ 1 ≤ w.re}ᶜ := rfl
  rw [this]
  exact ((isClosed_eq continuous_im continuous_const).inter (isClosed_le continuous_const continuous_re)).isOpen_compl

theorem vac_diff (hH : 0 < H) (hF : DifferentiableOn ℂ F slit) : DifferentiableOn ℂ (vac H F) (strip (2 * π / H)) :=
  hF.comp (by fun_prop : Differentiable ℂ fun z : ℂ => cosh (H * z)).differentiableOn fun _ hz => cosh_mem hH hz

theorem vac_period (hH : H ≠ 0) (z : ℂ) : vac H F ((2 * π / H : ℝ) * I - z) = vac H F z ∧ vac H F ((2 * π / H : ℝ) * I + z) = vac H F z := by
  have hc : (H : ℂ) ≠ 0 := by exact_mod_cast hH
  have e : ∀ w : ℂ, (H : ℂ) * ((2 * π / H : ℝ) * I + w) = H * w + 2 * π * I := fun w => by push_cast; field_simp; ring
  constructor
  · rw [vac, sub_eq_add_neg, e, cosh_period, mul_neg, Complex.cosh_neg, vac]
  · rw [vac, e, cosh_period, vac]

/-- **The vacuum of de Sitter space is in heat balance at `β = 2π/H`.** -/
theorem vacuum_balanced (hH : 0 < H) (hF : DifferentiableOn ℂ F slit) : Balanced (2 * π / H) (vac H F) :=
  ⟨vac_diff hH hF, fun z _ => (vac_period hH.ne' z).1⟩

/-- Near the meeting of the two moments the number goes to `1` off the slit. -/
theorem to_one (hH : 0 < H) : Tendsto (fun s : ℝ => cosh (H * (s * I))) (𝓝[>] 0) (𝓝[slit] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Continuous fun s : ℝ => cosh (H * (s * I)) := by fun_prop
    have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * π / H by positivity)] with s hs
    exact cosh_mem hH (show ((s : ℂ) * I).im ∈ Ioo 0 (2 * π / H) by simpa using hs)

/-- **At no other temperature**, if the vacuum function grows without bound when the two moments meet. -/
theorem balanced_iff (hH : 0 < H) (hF : DifferentiableOn ℂ F slit) (hs : Tendsto (fun w => ‖F w‖) (𝓝[slit] 1) atTop) {β : ℝ} (hβ : 0 < β) : Balanced β (vac H F) ↔ β = 2 * π / H := by
  constructor
  swap
  · rintro rfl; exact vacuum_balanced hH hF
  intro h
  have hP : 0 < 2 * π / H := by positivity
  have grow : Tendsto (fun s : ℝ => ‖vac H F (s * I)‖) (𝓝[>] 0) atTop := hs.comp (to_one hH)
  rcases lt_trichotomy β (2 * π / H) with hlt | heq | hgt
  · -- at the far edge the function is finite
    exfalso
    have hm : ((β : ℂ) * I) ∈ strip (2 * π / H) := by show ((β : ℂ) * I).im ∈ Ioo 0 (2 * π / H); simpa using ⟨hβ, hlt⟩
    have hc : ContinuousAt (vac H F) (β * I) := ((vac_diff hH hF).differentiableAt ((isOpen_strip _).mem_nhds hm)).continuousAt
    have h1 : Tendsto (fun s : ℝ => ‖vac H F (β * I - s * I)‖) (𝓝[>] 0) (𝓝 ‖vac H F (β * I)‖) := by
      have h2 : Tendsto (fun s : ℝ => (β : ℂ) * I - s * I) (𝓝[>] 0) (𝓝 (β * I)) := by
        have : Continuous fun s : ℝ => (β : ℂ) * I - s * I := by fun_prop
        have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      exact (hc.tendsto.comp h2).norm
    refine not_tendsto_nhds_of_tendsto_atTop (grow.congr' ?_) _ h1
    filter_upwards [Ioo_mem_nhdsGT hβ] with s hs
    rw [h.2 (s * I) (show ((s : ℂ) * I).im ∈ Ioo 0 β by simpa using hs)]
  · exact heq
  · -- the function would be finite where the moments meet again
    exfalso
    have hm : (((2 * π / H : ℝ) : ℂ) * I) ∈ strip β := by show (((2 * π / H : ℝ) : ℂ) * I).im ∈ Ioo 0 β; rw [mul_I_im, ofReal_re]; exact ⟨hP, hgt⟩
    have hc : ContinuousAt (vac H F) ((2 * π / H : ℝ) * I) := (h.1.differentiableAt ((isOpen_strip _).mem_nhds hm)).continuousAt
    have h1 : Tendsto (fun s : ℝ => ‖vac H F ((2 * π / H : ℝ) * I + s * I)‖) (𝓝[>] 0) (𝓝 ‖vac H F ((2 * π / H : ℝ) * I)‖) := by
      have h2 : Tendsto (fun s : ℝ => ((2 * π / H : ℝ) : ℂ) * I + s * I) (𝓝[>] 0) (𝓝 ((2 * π / H : ℝ) * I)) := by
        have : Continuous fun s : ℝ => ((2 * π / H : ℝ) : ℂ) * I + s * I := by fun_prop
        have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      exact (hc.tendsto.comp h2).norm
    exact not_tendsto_nhds_of_tendsto_atTop (grow.congr fun s => by rw [(vac_period hH.ne' (s * I)).2]) _ h1

/-- **The temperature and the constant of the universe**: with `Λ = 3H²` and `T = 1/β`, balance means `Λ = 12π²T²`. -/
theorem temperature (hH : 0 < H) (hF : DifferentiableOn ℂ F slit) (hs : Tendsto (fun w => ‖F w‖) (𝓝[slit] 1) atTop) {T : ℝ} (hT : 0 < T) :
    (Balanced (1 / T) (vac H F) ↔ T = H / (2 * π)) ∧ (Balanced (1 / T) (vac H F) ↔ 3 * H ^ 2 = 12 * π ^ 2 * T ^ 2) := by
  have h1 : Balanced (1 / T) (vac H F) ↔ T = H / (2 * π) := by
    rw [balanced_iff hH hF hs (by positivity), div_eq_div_iff hT.ne' hH.ne', eq_div_iff (by positivity)]
    constructor <;> intro h <;> linarith
  refine ⟨h1, h1.trans ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [h]; field_simp; ring
  · rw [eq_div_iff (by positivity)]
    have h2 : (T * (2 * π)) ^ 2 = H ^ 2 := by nlinarith
    exact (pow_left_inj₀ (by positivity) hH.le two_ne_zero).1 h2

/-- **The massless conformal field** has such a vacuum function: `c/(1 − w)`. -/
theorem conformal {c : ℂ} (hc : c ≠ 0) : DifferentiableOn ℂ (fun w : ℂ => c / (1 - w)) slit ∧ Tendsto (fun w : ℂ => ‖c / (1 - w)‖) (𝓝[slit] 1) atTop := by
  have hne : ∀ w ∈ slit, (1 : ℂ) - w ≠ 0 := fun w hw h => hw (by rw [← sub_eq_zero.1 h]; simp)
  refine ⟨fun w hw => ((differentiableAt_const _).div ((differentiableAt_const _).sub differentiableAt_id) (hne w hw)).differentiableWithinAt, ?_⟩
  have h1 : Tendsto (fun w : ℂ => ‖1 - w‖) (𝓝[slit] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun w : ℂ => ‖1 - w‖ := by fun_prop
      have := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := slit))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with w hw using norm_pos_iff.2 (hne w hw)
  have h2 := (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop (norm_pos_iff.2 hc)
  exact h2.congr fun w => by rw [norm_div]; rfl

end RH.CascadeBoxes

#print axioms RH.CascadeBoxes.balanced_iff
#print axioms RH.CascadeBoxes.temperature
#print axioms RH.CascadeBoxes.conformal
