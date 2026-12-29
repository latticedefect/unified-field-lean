import Vendor.Whole.Dec28.TwistedTime.Existence
import Vendor.Whole.Dec24.GravityLaw.Friedmann

/-!
# The torus glued by the sheet swap is twisted exactly when the universe never turns

Tom, 2026-12-28: "where is the twisting ?", then "Prove it".

Boyle and Turok's universe with cosmological constant `λ`, curvature `κ` and radiation `r` satisfies `a'² = (λ a⁴ − 3κ a² + r)/3` in conformal time, with
the bang at `0`: `a(0) = 0`, `a'(0) = √(r/3)`. `IsComplexUniverse λ κ r a` says that `a` is that scale factor as a meromorphic function of complex time.
Making its two sheets `a` and `−a` one glues the time torus along the shifts `glued a`.

* **`exists_complexUniverse`**: it exists for `λ, r > 0` off Einstein's static universe and its mirror `(3κ)² = 4λr`, and `IsComplexUniverse.same`: it is
  unique.
* `IsComplexUniverse.exists_periodPair`, `IsComplexUniverse.exists_swap`: its periods are a lattice of rank two, and some complex time carries `a` to `−a`.
* **`twisted_iff`**: the gluing is twisted if and only if `(3κ)² < 4λr`.
* `half_loops`: then the swap is half a loop along time and half a loop along imaginary time, both at once.
* **`twisted_iff_never_turns`**: for `Λ, K, ρ₀ > 0` that is: if and only if no solution of Einstein's equations with these constants ever turns.
* `swap_real_iff`, `swap_imag_iff`: ordinary time alone performs the swap exactly for `3κ > 2√(λr)`, imaginary time alone exactly for
  `3κ < −2√(λr)`.

**Triviality check.** `Twisted` is defined from the periods of `a` and does not mention `λ, κ, r`. The discriminant enters through the values of `a` half
way along a shift, in `ComplexTime.lean`. The hypotheses are met: `exists_complexUniverse`.

That `a` along ordinary time is Einstein's universe on both sides of the bang is `RealTime.lean`. The periods in closed form are
`Loop.lean` and `Periods.lean`; Turok and Boyle's gravitational entropy is `GravitationalEntropy.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwistedTime

open Complex Filter Topology RH.SheetSwap
open RH.GravityLaw.Friedmann (IsUniverse radConst)

/-- **The scale factor of the universe `λ, κ, r` over complex conformal time**: meromorphic, with the bang at `0`, and a solution of Boyle and Turok's
equation `a'² = turning λ κ r (a²)/3` off isolated points. -/
structure IsComplexUniverse (lam κ r : ℝ) (a : ℂ → ℂ) : Prop where
  mero : ∀ x, MeromorphicAt a x
  analytic : AnalyticAt ℂ a 0
  bang : a 0 = 0
  rate : deriv a 0 = (√(r / 3) : ℝ)
  friedmann : ∀ x, ∀ᶠ z in 𝓝[≠] x, deriv a z ^ 2 = turning (lam : ℂ) κ r (a z ^ 2) / 3

/-- The unit of size, `(r/λ)^{1/4}`. -/
def unitA (lam r : ℝ) : ℝ := √√(r / lam)

/-- The unit of time: `unitT · unitA = √(r/3)`. -/
def unitT (lam r : ℝ) : ℝ := √(r / 3) / unitA lam r

/-- The curvature in those units, `3κ/√(λr)`. -/
def curv (lam κ r : ℝ) : ℝ := 3 * κ / √(lam * r)

section Units

variable {lam κ r : ℝ}

theorem unitA_pos (hl : 0 < lam) (hr : 0 < r) : 0 < unitA lam r := Real.sqrt_pos.2 (Real.sqrt_pos.2 (div_pos hr hl))

theorem unitT_pos (hl : 0 < lam) (hr : 0 < r) : 0 < unitT lam r := div_pos (Real.sqrt_pos.2 (by positivity)) (unitA_pos hl hr)

theorem unitA_sq (lam r : ℝ) : unitA lam r ^ 2 = √(r / lam) := Real.sq_sqrt (Real.sqrt_nonneg _)

theorem unitT_mul (hl : 0 < lam) (hr : 0 < r) : unitT lam r * unitA lam r = √(r / 3) := div_mul_cancel₀ _ (unitA_pos hl hr).ne'

theorem lam_unitA (hl : 0 < lam) (hr : 0 < r) : lam * unitA lam r ^ 4 = r := by
  rw [show unitA lam r ^ 4 = (unitA lam r ^ 2) ^ 2 by ring, unitA_sq, Real.sq_sqrt (div_pos hr hl).le]
  field_simp

theorem kap_unitA (hl : 0 < lam) (hr : 0 < r) : 3 * κ * unitA lam r ^ 2 = curv lam κ r * r := by
  have h1 : √(r / lam) * √(lam * r) = r := by
    rw [← Real.sqrt_mul (div_pos hr hl).le, show r / lam * (lam * r) = r ^ 2 by field_simp, Real.sqrt_sq hr.le]
  have h2 : √(lam * r) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hl hr)).ne'
  rw [unitA_sq, curv, div_mul_eq_mul_div, eq_div_iff h2, mul_assoc, h1]

theorem curv_sq (hl : 0 < lam) (hr : 0 < r) : curv lam κ r ^ 2 = (3 * κ) ^ 2 / (lam * r) := by
  rw [curv, div_pow, Real.sq_sqrt (mul_pos hl hr).le]

theorem curv_sq_lt (hl : 0 < lam) (hr : 0 < r) : curv lam κ r ^ 2 < 4 ↔ (3 * κ) ^ 2 < 4 * lam * r := by
  rw [curv_sq hl hr, div_lt_iff₀ (mul_pos hl hr), mul_assoc]

theorem curv_sq_ne (hl : 0 < lam) (hr : 0 < r) (h : (3 * κ) ^ 2 ≠ 4 * lam * r) : curv lam κ r ^ 2 ≠ 4 := by
  rw [curv_sq hl hr, Ne, div_eq_iff (mul_pos hl hr).ne', ← mul_assoc]
  exact h

/-- **In its own units every universe is `a'² = a⁴ − K a² + 1`** with `K = 3κ/√(λr)`. -/
theorem IsComplexUniverse.isAeon (hl : 0 < lam) (hr : 0 < r) {a : ℂ → ℂ} (ha : IsComplexUniverse lam κ r a) :
    IsAeon (curv lam κ r) fun z => (unitA lam r : ℂ)⁻¹ * a ((unitT lam r : ℂ)⁻¹ * z) := by
  have hA : (unitA lam r : ℂ) ≠ 0 := ofReal_ne_zero.2 (unitA_pos hl hr).ne'
  have hT : (unitT lam r : ℂ) ≠ 0 := ofReal_ne_zero.2 (unitT_pos hl hr).ne'
  have hd : ∀ z, deriv (fun z => (unitA lam r : ℂ)⁻¹ * a ((unitT lam r : ℂ)⁻¹ * z)) z =
      (unitA lam r : ℂ)⁻¹ * ((unitT lam r : ℂ)⁻¹ * deriv a ((unitT lam r : ℂ)⁻¹ * z)) := fun z => by
    rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
  have e1 : (unitT lam r : ℂ) * unitA lam r = (√(r / 3) : ℝ) := by exact_mod_cast unitT_mul hl hr
  have e2 : ((unitT lam r : ℂ) * unitA lam r) ^ 2 = r / 3 := by
    rw [e1]; exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ r / 3)
  have e3 : (lam : ℂ) * (unitA lam r : ℂ) ^ 4 = r := by exact_mod_cast lam_unitA hl hr
  have e4 : 3 * (κ : ℂ) * (unitA lam r : ℂ) ^ 2 = curv lam κ r * r := by exact_mod_cast kap_unitA hl hr
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  refine ⟨fun x => ?_, ?_, ?_, ?_, fun x => ?_⟩
  · exact (MeromorphicAt.const _ x).mul ((ha.mero _).comp_analyticAt (f := a) (g := fun z => (unitT lam r : ℂ)⁻¹ * z) (by fun_prop))
  · refine analyticAt_const.mul (AnalyticAt.comp (g := a) (f := fun z => (unitT lam r : ℂ)⁻¹ * z) ?_ (by fun_prop))
    simpa using ha.analytic
  · simp [ha.bang]
  · rw [hd, mul_zero, ha.rate, ← e1]
    field_simp
  · have hc := tendsto_punctured (φ := fun z : ℂ => (unitT lam r : ℂ)⁻¹ * z) (continuous_const.mul continuous_id)
      (mul_right_injective₀ (inv_ne_zero hT)) x
    filter_upwards [hc.eventually (ha.friedmann _)] with z hz
    rw [hd]
    generalize a ((unitT lam r : ℂ)⁻¹ * z) = y at hz ⊢
    generalize deriv a ((unitT lam r : ℂ)⁻¹ * z) = d at hz ⊢
    generalize (unitT lam r : ℂ) = T at *
    generalize (unitA lam r : ℂ) = A at *
    unfold turning at hz
    have h1 : (A⁻¹ * (T⁻¹ * d)) ^ 2 = (lam * y ^ 4 - 3 * κ * y ^ 2 + r) / r := by
      have : (A⁻¹ * (T⁻¹ * d)) ^ 2 = d ^ 2 / (T * A) ^ 2 := by field_simp
      rw [this, e2, hz]
      field_simp
    rw [h1]
    have h2 : (lam : ℂ) * y ^ 4 = r * (A⁻¹ * y) ^ 4 := by rw [← e3]; field_simp
    have h3 : 3 * (κ : ℂ) * y ^ 2 = curv lam κ r * r * (A⁻¹ * y) ^ 2 := by rw [← e4]; field_simp
    rw [h2, h3]
    field_simp

end Units

variable {lam κ r : ℝ} {a : ℂ → ℂ}

/-- The shifts in the two units of time. -/
theorem shift_units (hl : 0 < lam) (hr : 0 < r) (a : ℂ → ℂ) (ε ω : ℂ) :
    Shift a ε ω ↔ Shift (fun z => (unitA lam r : ℂ)⁻¹ * a ((unitT lam r : ℂ)⁻¹ * z)) ε (unitT lam r * ω) := by
  have hA : (unitA lam r : ℂ) ≠ 0 := ofReal_ne_zero.2 (unitA_pos hl hr).ne'
  have hT : (unitT lam r : ℂ) ≠ 0 := ofReal_ne_zero.2 (unitT_pos hl hr).ne'
  constructor
  · intro h x
    filter_upwards [(h.comp (φ := fun z => (unitT lam r : ℂ)⁻¹ * z) (continuous_const.mul continuous_id)
      (mul_right_injective₀ (inv_ne_zero hT))) x] with z hz
    rw [mul_add, inv_mul_cancel_left₀ hT, hz]; ring
  · intro h x
    filter_upwards [(h.comp (φ := fun z => (unitT lam r : ℂ) * z) (continuous_const.mul continuous_id)
      (mul_right_injective₀ hT)) x] with z hz
    rw [← mul_add, inv_mul_cancel_left₀ hT, inv_mul_cancel_left₀ hT] at hz
    refine mul_left_cancel₀ (inv_ne_zero hA) (hz.trans ?_); ring

theorem glued_units (hl : 0 < lam) (hr : 0 < r) (a : ℂ → ℂ) (ω : ℂ) :
    ω ∈ glued a ↔ (unitT lam r : ℂ) * ω ∈ glued fun z => (unitA lam r : ℂ)⁻¹ * a ((unitT lam r : ℂ)⁻¹ * z) :=
  or_congr (shift_units hl hr a 1 ω) (shift_units hl hr a (-1) ω)

theorem twisted_units (hl : 0 < lam) (hr : 0 < r) (a : ℂ → ℂ) :
    Twisted a ↔ Twisted fun z => (unitA lam r : ℂ)⁻¹ * a ((unitT lam r : ℂ)⁻¹ * z) := by
  have hT : (unitT lam r : ℂ) ≠ 0 := ofReal_ne_zero.2 (unitT_pos hl hr).ne'
  have hre : ∀ ω : ℂ, (unitT lam r : ℂ) * ((ω.re : ℝ) : ℂ) = ((((unitT lam r : ℂ) * ω).re : ℝ) : ℂ) := fun ω => by
    rw [re_ofReal_mul]; push_cast; ring
  constructor
  · rintro ⟨ω, h1, h2⟩
    exact ⟨_, (glued_units hl hr a ω).1 h1, fun h => h2 ((glued_units hl hr a _).2 (by rwa [hre]))⟩
  · rintro ⟨ω, h1, h2⟩
    refine ⟨(unitT lam r : ℂ)⁻¹ * ω, (glued_units hl hr a _).2 (by rwa [mul_inv_cancel_left₀ hT]), fun h => h2 ?_⟩
    have h3 := (glued_units hl hr a _).1 h
    rwa [hre, mul_inv_cancel_left₀ hT] at h3

namespace IsComplexUniverse

/-- **There is one scale factor over complex time.** -/
theorem same (hl : 0 < lam) (hr : 0 < r) {b : ℂ → ℂ} (ha : IsComplexUniverse lam κ r a) (hb : IsComplexUniverse lam κ r b) : Same a b := by
  have hA : (unitA lam r : ℂ) ≠ 0 := ofReal_ne_zero.2 (unitA_pos hl hr).ne'
  have hT : (unitT lam r : ℂ) ≠ 0 := ofReal_ne_zero.2 (unitT_pos hl hr).ne'
  have h := ((ha.isAeon hl hr).same (hb.isAeon hl hr)).comp (φ := fun z => (unitT lam r : ℂ) * z)
    (continuous_const.mul continuous_id) (mul_right_injective₀ hT)
  intro x
  filter_upwards [h x] with z hz
  rw [inv_mul_cancel_left₀ hT] at hz
  exact mul_left_cancel₀ (inv_ne_zero hA) hz

variable (hl : 0 < lam) (hr : 0 < r) (hne : (3 * κ) ^ 2 ≠ 4 * lam * r)
include hl hr hne

/-- **Time is a torus**: the periods of the scale factor are a lattice of rank two. -/
theorem exists_periodPair (ha : IsComplexUniverse lam κ r a) : ∃ L : PeriodPair, ∀ ω, Shift a 1 ω ↔ ω ∈ L.lattice := by
  have hT : (unitT lam r : ℂ) ≠ 0 := ofReal_ne_zero.2 (unitT_pos hl hr).ne'
  obtain ⟨L, hL⟩ := (ha.isAeon hl hr).exists_periodPair (by exact_mod_cast curv_sq_ne hl hr hne)
  refine ⟨L.scale (Units.mk0 _ hT)⁻¹, fun ω => ?_⟩
  rw [shift_units hl hr, hL, PeriodPair.mem_lattice, PeriodPair.mem_lattice]
  refine exists₂_congr fun m n => ?_
  simp only [PeriodPair.scale_ω₁, PeriodPair.scale_ω₂, Units.val_inv_eq_inv_val, Units.val_mk0]
  constructor
  · intro h
    refine mul_left_cancel₀ hT (Eq.trans ?_ h)
    field_simp
  · intro h
    rw [← h]
    field_simp

/-- **The two sheets are one shift apart**: some complex time carries `a` to `−a`. -/
theorem exists_swap (ha : IsComplexUniverse lam κ r a) : ∃ s, Shift a (-1) s := by
  have hT : (unitT lam r : ℂ) ≠ 0 := ofReal_ne_zero.2 (unitT_pos hl hr).ne'
  obtain ⟨s, hs⟩ := (ha.isAeon hl hr).exists_swap (by exact_mod_cast curv_sq_ne hl hr hne)
  exact ⟨(unitT lam r : ℂ)⁻¹ * s, (shift_units hl hr a _ _).2 (by rwa [mul_inv_cancel_left₀ hT])⟩

/-- **The torus glued by the sheet swap is twisted exactly when `(3κ)² < 4λr`**, Boyle and Turok's close to flat. -/
theorem twisted_iff (ha : IsComplexUniverse lam κ r a) : Twisted a ↔ (3 * κ) ^ 2 < 4 * lam * r := by
  have hA := ha.isAeon hl hr
  have hK := curv_sq_ne hl hr hne
  rw [twisted_units hl hr, hA.twisted_iff (hA.exists_swap (by exact_mod_cast hK)) hK, curv_sq_lt hl hr]

/-- **Ordinary time alone performs the sheet swap exactly for `3κ > 2√(λr)`**: the universe that recollapses is on the other sheet after its crunch. -/
theorem swap_real_iff (ha : IsComplexUniverse lam κ r a) : (∃ t : ℝ, Shift a (-1) t) ↔ 2 * √(lam * r) < 3 * κ := by
  have hA := ha.isAeon hl hr
  have hK := curv_sq_ne hl hr hne
  have hT : (unitT lam r : ℂ) ≠ 0 := ofReal_ne_zero.2 (unitT_pos hl hr).ne'
  rw [← lt_div_iff₀ (Real.sqrt_pos.2 (mul_pos hl hr)), ← curv, ← hA.swap_real_iff (hA.exists_swap (by exact_mod_cast hK)) hK]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨unitT lam r * t, by push_cast; exact (shift_units hl hr a _ _).1 ht⟩
  · rintro ⟨t, ht⟩
    refine ⟨(unitT lam r)⁻¹ * t, (shift_units hl hr a _ _).2 ?_⟩
    push_cast
    rwa [mul_inv_cancel_left₀ hT]

/-- **Imaginary time alone performs the sheet swap exactly for `3κ < −2√(λr)`.** -/
theorem swap_imag_iff (ha : IsComplexUniverse lam κ r a) : (∃ t : ℝ, Shift a (-1) ((t : ℂ) * I)) ↔ 3 * κ < -2 * √(lam * r) := by
  have hA := ha.isAeon hl hr
  have hK := curv_sq_ne hl hr hne
  have hT : (unitT lam r : ℂ) ≠ 0 := ofReal_ne_zero.2 (unitT_pos hl hr).ne'
  rw [← div_lt_iff₀ (Real.sqrt_pos.2 (mul_pos hl hr)), ← curv, ← hA.swap_imag_iff (hA.exists_swap (by exact_mod_cast hK)) hK]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨unitT lam r * t, ?_⟩
    have h := (shift_units hl hr a _ _).1 ht
    push_cast
    rwa [mul_assoc]
  · rintro ⟨t, ht⟩
    refine ⟨(unitT lam r)⁻¹ * t, (shift_units hl hr a _ _).2 ?_⟩
    push_cast
    rwa [mul_assoc, mul_inv_cancel_left₀ hT]

omit hne in
/-- **For `(3κ)² < 4λr` the sheet swap is half a loop along time and half a loop along imaginary time, both at once.** Neither half is a shift by itself. -/
theorem half_loops (hlt : (3 * κ) ^ 2 < 4 * lam * r) (ha : IsComplexUniverse lam κ r a) :
    ∃ ρ τ : ℝ, Shift a (-1) ((ρ : ℂ) + (τ : ℂ) * I) ∧ Shift a 1 (2 * (ρ : ℂ)) ∧ Shift a 1 (2 * ((τ : ℂ) * I)) ∧
      (ρ : ℂ) ∉ glued a ∧ (τ : ℂ) * I ∉ glued a := by
  have hA := ha.isAeon hl hr
  have hK := (curv_sq_lt hl hr).2 hlt
  have hT : (unitT lam r : ℂ) ≠ 0 := ofReal_ne_zero.2 (unitT_pos hl hr).ne'
  obtain ⟨ρ, τ, h1, h2, h3, h4, h5⟩ := hA.half_loops (hA.exists_swap (by exact_mod_cast hK.ne)) hK
  refine ⟨(unitT lam r)⁻¹ * ρ, (unitT lam r)⁻¹ * τ, (shift_units hl hr a _ _).2 ?_, (shift_units hl hr a _ _).2 ?_,
    (shift_units hl hr a _ _).2 ?_, fun h => h4 ?_, fun h => h5 ?_⟩
  · convert h1 using 1; push_cast; field_simp
  · convert h2 using 1; push_cast; field_simp
  · convert h3 using 1; push_cast; field_simp
  · have h6 := (glued_units hl hr a _).1 h
    push_cast at h6
    rwa [mul_inv_cancel_left₀ hT] at h6
  · have h6 := (glued_units hl hr a _).1 h
    push_cast at h6
    rwa [mul_assoc, mul_inv_cancel_left₀ hT] at h6

end IsComplexUniverse

/-- A scale factor in its own units gives one in dark energy, curvature and radiation. -/
theorem IsAeon.toUniverse (hl : 0 < lam) (hr : 0 < r) {b : ℂ → ℂ} (hb : IsAeon (curv lam κ r) b) :
    IsComplexUniverse lam κ r fun z => (unitA lam r : ℂ) * b ((unitT lam r : ℂ) * z) := by
  have hA : (unitA lam r : ℂ) ≠ 0 := ofReal_ne_zero.2 (unitA_pos hl hr).ne'
  have hT : (unitT lam r : ℂ) ≠ 0 := ofReal_ne_zero.2 (unitT_pos hl hr).ne'
  have e1 : (unitT lam r : ℂ) * unitA lam r = (√(r / 3) : ℝ) := by exact_mod_cast unitT_mul hl hr
  have e2 : ((unitT lam r : ℂ) * unitA lam r) ^ 2 = r / 3 := by
    rw [e1]; exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ r / 3)
  have e3 : (lam : ℂ) * (unitA lam r : ℂ) ^ 4 = r := by exact_mod_cast lam_unitA hl hr
  have e4 : 3 * (κ : ℂ) * (unitA lam r : ℂ) ^ 2 = curv lam κ r * r := by exact_mod_cast kap_unitA hl hr
  have hd : ∀ z, deriv (fun z => (unitA lam r : ℂ) * b ((unitT lam r : ℂ) * z)) z =
      (unitA lam r : ℂ) * ((unitT lam r : ℂ) * deriv b ((unitT lam r : ℂ) * z)) := fun z => by
    rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul]
  refine ⟨fun x => ?_, ?_, ?_, ?_, fun x => ?_⟩
  · exact (MeromorphicAt.const _ x).mul ((hb.mero _).comp_analyticAt (f := b) (g := fun z => (unitT lam r : ℂ) * z) (by fun_prop))
  · refine analyticAt_const.mul (AnalyticAt.comp (g := b) (f := fun z => (unitT lam r : ℂ) * z) ?_ (by fun_prop))
    simpa using hb.analytic
  · simp [hb.bang]
  · rw [hd, mul_zero, hb.rate, ← e1]; ring
  · have hc := tendsto_punctured (φ := fun z : ℂ => (unitT lam r : ℂ) * z) (continuous_const.mul continuous_id)
      (mul_right_injective₀ hT) x
    filter_upwards [hc.eventually (hb.friedmann _)] with z hz
    rw [hd]
    generalize b ((unitT lam r : ℂ) * z) = y at hz ⊢
    generalize deriv b ((unitT lam r : ℂ) * z) = d at hz ⊢
    unfold turning
    linear_combination (d ^ 2) * e2 + (r / 3 : ℂ) * hz - (y ^ 4 / 3) * e3 + (y ^ 2 / 3) * e4

/-- **The scale factor over complex time exists** for `λ, r > 0` and `(3κ)² ≠ 4λr`. -/
theorem exists_complexUniverse (hl : 0 < lam) (hr : 0 < r) (hne : (3 * κ) ^ 2 ≠ 4 * lam * r) : ∃ a, IsComplexUniverse lam κ r a := by
  obtain ⟨b, hb⟩ := exists_aeon (K := (curv lam κ r : ℂ)) (by exact_mod_cast curv_sq_ne hl hr hne)
  exact ⟨_, hb.toUniverse hl hr⟩

/-- **The gluing is twisted exactly when the universe never turns.** For a positive cosmological constant, curvature and radiation: the torus of the
scale factor over complex time, glued by `a ↦ −a`, is twisted if and only if no solution of Einstein's equations with these constants has `a' = 0`. -/
theorem twisted_iff_never_turns {Λ K G ρ₀ : ℝ} (hL : 0 < Λ) (hK : 0 < K) (hr : 0 < radConst G ρ₀) (hne : (3 * K) ^ 2 ≠ 4 * Λ * radConst G ρ₀)
    (ha : IsComplexUniverse Λ K (radConst G ρ₀) a) :
    Twisted a ↔ ∀ (u : ℝ → ℝ) (J : Set ℝ), IsUniverse Λ K G ρ₀ u J → ∀ t ∈ J, deriv u t ≠ 0 :=
  (ha.twisted_iff hL hr hne).trans (RH.GravityLaw.Friedmann.close_to_flat_universe_iff hL hK)

end RH.TwistedTime
