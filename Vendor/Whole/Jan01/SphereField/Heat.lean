import Vendor.Whole.Dec31.ThermalFlow.Kms
import Vendor.Whole.Dec31.CascadeBoxes.DeSitterField

/-!
# Heat balance of a correlation, and why it holds at one temperature only

**In plain words.** `RH.ThermalFlow.Kms` says what it means that a state is in heat balance with a clock: for every pair of observables the correlation runs on through imaginary time and comes back after `β` in the other order. Here this is said for one correlation `W t` by itself (`Heat`),
so that it makes sense for a field, whose energies need not be a list. A correlation of the form `∫ cosh((a + it)x) dμ(x)` is in heat balance at `β = 2a`. If it is not constant, at no other.

* `Edge`, `kms_iff_edge`: `Kms` is the statement `Edge` for each pair of observables. `Heat`: the same for a correlation with its own reversal.
* **`one_temperature`**: a correlation that is largest at `t = 0` and is in heat balance at two temperatures is constant.
* `wave`, **`wave_heat`**, `wave_balanced`, **`wave_heat_iff`**: the correlations of a mirror circle.

**What it teaches.** Uniqueness needs no divergence at short times (`balanced_iff` asks for one). If there were two temperatures, the correlation would reach its largest size inside the strip, and an analytic function that does so is constant.

**What it is not.** A statement about all observables of the field: one correlation is one-particle data. For a free field the others are made of it; that step is not here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SphereField

open Set Filter Complex MeasureTheory RH.ThermalFlow RH.CascadeBoxes

open scoped Topology Real

/-- A function on the strip of height `β` with the two edges `W` and `W'`. -/
def Edge (β : ℝ) (W W' : ℝ → ℂ) : Prop := ∃ F : ℂ → ℂ, ContinuousOn F {z | z.im ∈ Icc 0 β} ∧ DifferentiableOn ℂ F {z | z.im ∈ Ioo 0 β} ∧
  (∃ C, ∀ z : ℂ, z.im ∈ Icc 0 β → ‖F z‖ ≤ C) ∧ ∀ t : ℝ, F t = W t ∧ F (t + β * I) = W' t

/-- **Heat balance with a clock is this, for each pair of observables.** -/
theorem kms_iff_edge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (U : ℝ → H ≃ₗᵢ[ℂ] H) (β : ℝ) (φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ) :
    Kms U β φ ↔ ∀ a b : H →L[ℂ] H, Edge β (fun t => φ (a * flow U t b)) fun t => φ (flow U t b * a) := Iff.rfl

/-- **Heat balance of a correlation** `W t = ⟨φ(0) φ(t)⟩` that depends on the lapse of time only: in the other order it is `W (−t)`. -/
def Heat (β : ℝ) (W : ℝ → ℂ) : Prop := Edge β W fun t => W (-t)

/-- **No correlation is warm at two temperatures**, unless it is constant. -/
theorem one_temperature {W : ℝ → ℂ} (hW : ∀ t, ‖W t‖ ≤ ‖W 0‖) {β γ : ℝ} (hβ : 0 < β) (h : β < γ) (h1 : Heat β W) (h2 : Heat γ W) (t : ℝ) : W t = W 0 := by
  obtain ⟨F, c1, d1, ⟨C, b1⟩, e1⟩ := h1
  obtain ⟨G, c2, d2, ⟨D, b2⟩, e2⟩ := h2
  have s1 : {z : ℂ | z.im ∈ Icc 0 β} ⊆ {z | z.im ∈ Icc 0 γ} := fun z hz => ⟨hz.1, hz.2.trans h.le⟩
  have s2 : {z : ℂ | z.im ∈ Ioo 0 β} ⊆ {z | z.im ∈ Ioo 0 γ} := fun z hz => ⟨hz.1, hz.2.trans h⟩
  have same := zero_of_edge hβ (F := fun z => G z - F z) ((c2.mono s1).sub c1) ((d2.mono s2).sub d1) (C := D + C)
    (fun z hz => (norm_sub_le _ _).trans (add_le_add (b2 z (s1 hz)) (b1 z hz))) fun t => by rw [(e2 t).1, (e1 t).1, sub_self]
  have i1 : ((β : ℂ) * I).im = β := by simp
  have top : ‖G (β * I)‖ = ‖W 0‖ := by
    rw [sub_eq_zero.1 (same (β * I) (by rw [i1]; exact ⟨hβ.le, le_rfl⟩))]
    have := (e1 0).2
    rw [ofReal_zero, zero_add] at this
    rw [this]; show ‖W (-0)‖ = _; rw [neg_zero]
  have hγ := hβ.trans h
  have op : IsOpen {z : ℂ | z.im ∈ Ioo 0 γ} := isOpen_Ioo.preimage continuous_im
  have cl : closure {z : ℂ | z.im ∈ Ioo 0 γ} = {z | z.im ∈ Icc 0 γ} := by
    have := Complex.closure_preimage_im (Ioo 0 γ)
    rw [closure_Ioo hγ.ne] at this; exact this
  have dc : DiffContOnCl ℂ G {z : ℂ | z.im ∈ Ioo 0 γ} := ⟨d2, by rw [cl]; exact c2⟩
  have all : ∀ z : ℂ, z.im ∈ Icc 0 γ → ‖G z‖ ≤ ‖W 0‖ := fun z hz => by
    refine PhragmenLindelof.horizontal_strip (a := 0) (b := γ) (C := ‖W 0‖) dc ⟨0, by positivity, 0, ?_⟩ (fun w hw => ?_) (fun w hw => ?_) hz.1 hz.2
    · refine Asymptotics.IsBigO.of_bound D ?_
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
      have hw : w.im ∈ Ioo 0 γ := hw
      simpa using b2 w (Ioo_subset_Icc_self hw)
    · rw [show w = ((w.re : ℝ) : ℂ) by apply Complex.ext <;> simp [hw], (e2 _).1]; exact hW _
    · rw [show w = ((w.re : ℝ) : ℂ) + γ * I by apply Complex.ext <;> simp [hw], (e2 _).2]; exact hW _
  have mx : IsMaxOn (norm ∘ G) {z : ℂ | z.im ∈ Ioo 0 γ} (β * I) := fun z hz => by
    show ‖G z‖ ≤ ‖G (β * I)‖; rw [top]; exact all z (Ioo_subset_Icc_self hz)
  have pc : IsPreconnected {z : ℂ | z.im ∈ Ioo 0 γ} := ((convex_Ioo 0 γ).linear_preimage imLm).isPreconnected
  have ec := Complex.eqOn_closure_of_isPreconnected_of_isMaxOn_norm pc op dc (show ((β : ℂ) * I) ∈ {z : ℂ | z.im ∈ Ioo 0 γ} by show ((β : ℂ) * I).im ∈ Ioo 0 γ; rw [i1]; exact ⟨hβ, h⟩) mx
  rw [cl] at ec
  have r : ∀ s : ℝ, W s = G (β * I) := fun s => by
    rw [← (e2 s).1]; exact ec (show ((s : ℂ)).im ∈ Icc 0 γ by rw [ofReal_im]; exact ⟨le_rfl, hγ.le⟩)
  rw [r, r]

/-! ## The correlations of a circle with a mirror -/

/-- The correlation at the complex time `z` with the weights `μ` on the energies. -/
def wave (a : ℝ) (μ : Measure ℝ) (z : ℂ) : ℂ := ∫ x, cosh ((a + I * z) * (x : ℂ)) ∂μ

section wave
variable {a : ℝ} {μ : Measure ℝ}

theorem cosh_norm_le (w : ℂ) : ‖cosh w‖ ≤ Real.cosh w.re := by
  rw [Complex.cosh, norm_div, Complex.norm_ofNat, Real.cosh_eq]
  refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans ?_) (by norm_num)
  rw [norm_exp, norm_exp, neg_re]

theorem wave_bound {z : ℂ} (hz : z.im ∈ Icc 0 (2 * a)) (x : ℝ) : ‖cosh ((a + I * z) * (x : ℂ))‖ ≤ Real.cosh (a * x) := by
  refine (cosh_norm_le _).trans ?_
  have e : ((a + I * z) * (x : ℂ)).re = (a - z.im) * x := by simp [mul_re, sub_eq_add_neg]
  rw [e, Real.cosh_le_cosh, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_le]
  have ha : 0 ≤ a := by have := hz.1.trans hz.2; linarith
  rw [abs_of_nonneg ha]
  exact ⟨by linarith [hz.2], by linarith [hz.1]⟩

variable (hi : Integrable (fun x => Real.cosh (a * x)) μ)
include hi

theorem wave_int {z : ℂ} (hz : z.im ∈ Icc 0 (2 * a)) : Integrable (fun x : ℝ => cosh ((a + I * z) * (x : ℂ))) μ :=
  hi.mono' (by fun_prop) (ae_of_all _ (wave_bound hz))

theorem wave_cont : ContinuousOn (wave a μ) {z | z.im ∈ Icc 0 (2 * a)} :=
  continuousOn_of_dominated (fun z _ => by fun_prop) (fun z hz => ae_of_all _ (wave_bound hz)) hi (ae_of_all _ fun x => by fun_prop)

theorem wave_le {z : ℂ} (hz : z.im ∈ Icc 0 (2 * a)) : ‖wave a μ z‖ ≤ ∫ x, Real.cosh (a * x) ∂μ := norm_integral_le_of_norm_le hi (ae_of_all _ (wave_bound hz))

theorem wave_diff : DifferentiableOn ℂ (wave a μ) {z | z.im ∈ Ioo 0 (2 * a)} := by
  intro z hz
  have ha : 0 < a := by have := hz.1.trans hz.2; linarith
  have i1 : ∀ s : ℝ, |s| ≤ a → s ∈ ProbabilityTheory.integrableExpSet id μ := fun s hs => by
    refine (hi.const_mul 2).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.cosh (s * x) ≤ Real.cosh (a * x) := Real.cosh_le_cosh.2 (by rw [abs_mul, abs_mul, abs_of_pos ha]; exact mul_le_mul_of_nonneg_right hs (abs_nonneg _))
    have h2 := Real.exp_pos (-(s * x))
    rw [Real.cosh_eq (s * x)] at h1
    show Real.exp (s * x) ≤ _; linarith
  have hin : Ioo (-a) a ⊆ interior (ProbabilityTheory.integrableExpSet id μ) := interior_maximal (fun s hs => i1 s (abs_le.2 ⟨hs.1.le, hs.2.le⟩)) isOpen_Ioo
  have e : wave a μ =ᶠ[𝓝 z] fun z => (ProbabilityTheory.complexMGF id μ (a + I * z) + ProbabilityTheory.complexMGF id μ (-(a + I * z))) / 2 := by
    filter_upwards [(isOpen_Ioo.preimage continuous_im).mem_nhds hz] with w hw
    have r : ((a : ℂ) + I * w).re = a - w.im := by simp [sub_eq_add_neg]
    have c1 : Integrable (fun x : ℝ => cexp ((a + I * w) * x)) μ := by
      refine (i1 (a - w.im) (abs_le.2 ⟨by linarith [hw.2], by linarith [hw.1]⟩)).mono' (by fun_prop) (ae_of_all _ fun x => le_of_eq ?_)
      rw [norm_exp, re_mul_ofReal, r]; rfl
    have c2 : Integrable (fun x : ℝ => cexp (-(a + I * w) * x)) μ := by
      refine (i1 (-(a - w.im)) (abs_le.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩)).mono' (by fun_prop) (ae_of_all _ fun x => le_of_eq ?_)
      rw [norm_exp, re_mul_ofReal, neg_re, r]; rfl
    show wave a μ w = ((∫ x : ℝ, cexp ((a + I * w) * (id x : ℝ)) ∂μ) + ∫ x : ℝ, cexp (-(a + I * w) * (id x : ℝ)) ∂μ) / 2
    simp only [id]
    rw [← integral_add c1 c2, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show cosh _ = _
    rw [Complex.cosh]; simp only [neg_mul]
  refine (DifferentiableAt.congr_of_eventuallyEq ?_ e).differentiableWithinAt
  have r : ((a : ℂ) + I * z).re = a - z.im := by simp [sub_eq_add_neg]
  have d1 := (ProbabilityTheory.hasDerivAt_complexMGF (X := id) (μ := μ) (z := a + I * z) (hin (by rw [r]; exact ⟨by linarith [hz.2], by linarith [hz.1]⟩))).differentiableAt
  have d2 := (ProbabilityTheory.hasDerivAt_complexMGF (X := id) (μ := μ) (z := -(a + I * z)) (hin (by rw [neg_re, r]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩))).differentiableAt
  have l : DifferentiableAt ℂ (fun z : ℂ => (a : ℂ) + I * z) z := by fun_prop
  exact ((d1.comp z l).add (d2.comp z l.neg)).div_const 2

omit hi in
/-- It comes back after `2a`, in the other order. -/
theorem wave_back (z : ℂ) : wave a μ ((2 * a : ℝ) * I - z) = wave a μ z := by
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show cosh _ = cosh _
  rw [← Complex.cosh_neg]
  congr 1; push_cast; linear_combination (-(2 * a * (x : ℂ))) * I_mul_I

/-- The same, as the balance of `RH.CascadeBoxes`. -/
theorem wave_balanced : Balanced (2 * a) (wave a μ) := ⟨wave_diff hi, fun z _ => wave_back z⟩

/-- **It is in heat balance at `β = 2a`.** -/
theorem wave_heat : Heat (2 * a) fun t => wave a μ t :=
  ⟨wave a μ, wave_cont hi, wave_diff hi, ⟨_, fun _ hz => wave_le hi hz⟩, fun t => ⟨rfl, by
    rw [← wave_back]; congr 1; push_cast; ring⟩⟩

theorem wave_top (t : ℝ) (ha : 0 ≤ a) : ‖wave a μ t‖ ≤ ‖wave a μ (0 : ℝ)‖ := by
  have e : wave a μ (0 : ℝ) = ((∫ x, Real.cosh (a * x) ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show cosh _ = _
    push_cast; rw [mul_zero, add_zero]
  rw [e, norm_real, Real.norm_of_nonneg (integral_nonneg fun x => (Real.cosh_pos _).le)]
  exact wave_le hi (by rw [ofReal_im]; exact ⟨le_rfl, by linarith⟩)

/-- **At no other temperature**, if it is not the same all along the imaginary times. -/
theorem wave_heat_iff (ha : 0 < a) {s : ℝ} (hs : s ∈ Icc 0 (2 * a)) (hne : wave a μ (s * I) ≠ wave a μ 0) {β : ℝ} (hβ : 0 < β) : Heat β (fun t => wave a μ t) ↔ β = 2 * a := by
  constructor
  swap
  · rintro rfl; exact wave_heat hi
  intro h
  by_contra hb
  have con : ∀ t : ℝ, wave a μ t = wave a μ (0 : ℝ) := fun t => by
    rcases lt_or_gt_of_ne hb with h1 | h1
    · exact one_temperature (W := fun t => wave a μ t) (fun t => wave_top hi t ha.le) hβ h1 h (wave_heat hi) t
    · exact one_temperature (W := fun t => wave a μ t) (fun t => wave_top hi t ha.le) (by linarith) h1 (wave_heat hi) h t
  have z := zero_of_edge (by linarith : 0 < 2 * a) (F := fun z => wave a μ z - wave a μ (0 : ℝ)) ((wave_cont hi).sub continuousOn_const) ((wave_diff hi).sub (differentiableOn_const _))
    (C := (∫ x, Real.cosh (a * x) ∂μ) + ‖wave a μ (0 : ℝ)‖) (fun z hz => (norm_sub_le _ _).trans (by linarith [wave_le hi hz])) (fun t => by rw [con, sub_self]) (s * I) (by simpa using hs)
  exact hne (by rw [sub_eq_zero.1 z, ofReal_zero])

end wave

end RH.SphereField
