import Vendor.Whole.Jan02.LightCircle.OneColour
import Vendor.Whole.Dec24.GravityLaw.Gowdy.Ricci

/-!
# Light is gravity's second polarisation: Bonnor's dictionary on the Gowdy metrics

A Gowdy metric has two polarisations, `P` and `Q`. Here the second is off, and there is light with the potential `ψ(τ, θ)` along one circle of the torus.

* `partP`, `partL`: the partner, `P ↦ (τ − P)/2`, `λ ↦ (λ + τ − 2P)/4`, with `Q = ψ`. `back_part`, `part_back`: it can be undone, so every vacuum Gowdy metric is a partner.
* `st`, `stress_light`: the stress of the light. `yang_iff`: Maxwell's equations are one divergence.
* `combine`: at each point Einstein's equations with light are combinations of the vacuum equations of the partner.
* **`lit_iff_vacuum`**: `(P, ψ, λ)` solves Einstein's equations with light as their source, and light its own, exactly if the partner solves Einstein's vacuum equations.

**Triviality check.** W. B. Bonnor, 1954 and 1961, for static and stationary fields; for Gowdy's metrics it is known. Here it is for every open set and all `C²` functions, in the
tree's metric.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightCircle

open Filter Topology RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Gowdy RH.GaugeUniverse
open scoped Matrix

variable {P ψ lam : Coord 2 → ℝ} {V : Set (Coord 2)}

/-! ## 1. The partner -/

/-- The first polarisation of the partner. -/
def partP (P : Coord 2 → ℝ) (r : Coord 2) : ℝ := (r 0 - P r) / 2

/-- The `λ` of the partner. -/
def partL (P lam : Coord 2 → ℝ) (r : Coord 2) : ℝ := (lam r + r 0 - 2 * P r) / 4

/-- And back. -/
def backP (P : Coord 2 → ℝ) (r : Coord 2) : ℝ := r 0 - 2 * P r
@[inherit_doc backP]
def backL (P lam : Coord 2 → ℝ) (r : Coord 2) : ℝ := 4 * lam r + r 0 - 4 * P r

theorem part_back (P lam : Coord 2 → ℝ) : partP (backP P) = P ∧ partL (backP P) (backL P lam) = lam :=
  ⟨funext fun r => by unfold partP backP; ring, funext fun r => by unfold partL backP backL; ring⟩

theorem back_part (P lam : Coord 2 → ℝ) : backP (partP P) = P ∧ backL (partP P) (partL P lam) = lam :=
  ⟨funext fun r => by unfold partP backP; ring, funext fun r => by unfold partL partP backL; ring⟩

/-- Derivatives of a combination with the time. -/
theorem lin_first {F G : Coord 2 → ℝ} {r : Coord 2} (hF : DifferentiableAt ℝ F r) (hG : DifferentiableAt ℝ G r) (a b c : ℝ) (i : Fin 2) :
    coordPartial i (fun q => a * F q + b * G q + c * q 0) r = a * coordPartial i F r + b * coordPartial i G r + c * (if i = 0 then 1 else 0) := by
  have h0 : DifferentiableAt ℝ (fun q : Coord 2 => q 0) r := differentiableAt_apply 0 r
  rw [coordPartial_add ((hF.const_mul a).fun_add (hG.const_mul b)) (h0.const_mul c), coordPartial_add (hF.const_mul a) (hG.const_mul b), coordPartial_const_mul,
    coordPartial_const_mul, coordPartial_const_mul, coordPartial_coord]

theorem lin_second {F G : Coord 2 → ℝ} {r : Coord 2} (hF : ContDiffAt ℝ 2 F r) (hG : ContDiffAt ℝ 2 G r) (a b c : ℝ) (i j : Fin 2) :
    coordPartial j (coordPartial i fun q => a * F q + b * G q + c * q 0) r = a * coordPartial j (coordPartial i F) r + b * coordPartial j (coordPartial i G) r := by
  have e : coordPartial i (fun q => a * F q + b * G q + c * q 0) =ᶠ[𝓝 r] fun q => a * coordPartial i F q + b * coordPartial i G q + c * (if i = 0 then 1 else 0) := by
    filter_upwards [eventually_differentiableAt hF, eventually_differentiableAt hG] with q h1 h2
    exact lin_first h1 h2 a b c i
  have d1 := (differentiableAt_coordPartial hF i).const_mul a
  have d2 := (differentiableAt_coordPartial hG i).const_mul b
  rw [coordPartial_congr e, coordPartial_add (d1.fun_add d2) (differentiableAt_const _), coordPartial_add d1 d2, coordPartial_const_mul, coordPartial_const_mul, coordPartial_const, add_zero]

theorem partP_eq (P : Coord 2 → ℝ) : partP P = fun q => -(1 / 2) * P q + 0 * P q + 1 / 2 * q 0 := funext fun q => by unfold partP; ring
theorem partL_eq (P lam : Coord 2 → ℝ) : partL P lam = fun q => 1 / 4 * lam q + -(1 / 2) * P q + 1 / 4 * q 0 := funext fun q => by unfold partL; ring

theorem smooth_partP {n : WithTop ℕ∞} {r : Coord 2} (hP : ContDiffAt ℝ n P r) : ContDiffAt ℝ n (partP P) r := by
  have h0 : ContDiffAt ℝ n (fun q : Coord 2 => q 0) r := contDiffAt_apply ℝ ℝ 0 r |>.of_le le_top
  exact (h0.sub hP).div_const 2

theorem smooth_partL {n : WithTop ℕ∞} {r : Coord 2} (hP : ContDiffAt ℝ n P r) (hL : ContDiffAt ℝ n lam r) : ContDiffAt ℝ n (partL P lam) r := by
  have h0 : ContDiffAt ℝ n (fun q : Coord 2 => q 0) r := contDiffAt_apply ℝ ℝ 0 r |>.of_le le_top
  exact ((hL.add h0).sub (contDiffAt_const.mul hP)).div_const 4

/-! ## 2. Light along one circle -/

/-- The potential `ψ dσ`. -/
def along (ψ : Coord 2 → ℝ) : Fin 4 → Coord 4 → ℝ := ![fun _ => 0, fun _ => 0, fun p => ψ (base p), fun _ => 0]

/-- Its field: `a = ψ_τ`, `b = ψ_θ`. -/
def fm (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, a, 0; 0, 0, b, 0; -a, -b, 0, 0; 0, 0, 0, 0]

theorem curl_along {p : Coord 4} (h : DifferentiableAt ℝ ψ (base p)) : curl (along ψ) p = fm (coordPartial 0 ψ (base p)) (coordPartial 1 ψ (base p)) := by
  have d := (hasPD_base h).part
  ext μ ν
  rw [curl, Matrix.of_apply]
  fin_cases μ <;> fin_cases ν <;> simp [along, fm, d, coordPartial_const]

/-- The metric with one polarisation, in the jet. -/
theorem jt_zero (P lam : Coord 2 → ℝ) (p : Coord 4) : (jt P (fun _ => 0) lam p).Q = 0 := rfl

/-- The stress of the light in the jet. -/
def st (t : Jet) (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![t.S⁻¹ * t.E⁻¹ * (a ^ 2 + t.S ^ 2 * b ^ 2) / 2, t.S⁻¹ * t.E⁻¹ * (a * b), 0, 0; t.S⁻¹ * t.E⁻¹ * (a * b), t.S⁻¹ * t.E⁻¹ * (t.S⁻¹ ^ 2 * a ^ 2 + b ^ 2) / 2, 0, 0;
    0, 0, t.W⁻¹ * (b ^ 2 - t.S⁻¹ ^ 2 * a ^ 2) / 2, 0; 0, 0, 0, t.W⁻¹ * t.E⁻¹ ^ 2 * (t.S⁻¹ ^ 2 * a ^ 2 - b ^ 2) / 2]

theorem stress_algebra {t : Jet} (hQ : t.Q = 0) (hE : t.E ≠ 0) (hS : t.S ≠ 0) (hW : t.W ≠ 0) (a b : ℝ) (k j : Fin 4) :
    (fm a b * gmInv t * (fm a b)ᵀ) k j - 1 / 4 * gm t k j * ∑ α, ∑ γ, gmInv t α γ * (fm a b * gmInv t * (fm a b)ᵀ) α γ = st t a b k j := by
  have e : fm a b * gmInv t * (fm a b)ᵀ = !![t.S⁻¹ * t.E⁻¹ * a ^ 2, t.S⁻¹ * t.E⁻¹ * (a * b), 0, 0; t.S⁻¹ * t.E⁻¹ * (a * b), t.S⁻¹ * t.E⁻¹ * b ^ 2, 0, 0;
      0, 0, t.W⁻¹ * (b ^ 2 - t.S⁻¹ ^ 2 * a ^ 2), 0; 0, 0, 0, 0] := by
    ext k j
    fin_cases k <;> fin_cases j <;> simp [fm, gmInv, hQ, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  rw [e]
  fin_cases k <;> fin_cases j <;> simp [gm, gmInv, st, hQ, Fin.sum_univ_four] <;> field_simp <;> ring

/-- **The stress of the light.** -/
theorem stress_light {p : Coord 4} (h : DifferentiableAt ℝ ψ (base p)) (k j : Fin 4) :
    gaugeStress 1 (gowdy P (fun _ => 0) lam) (one (along ψ)) p k j = st (jt P (fun _ => 0) lam p) (coordPartial 0 ψ (base p)) (coordPartial 1 ψ (base p)) k j := by
  rw [stress_one, curl_along h, inverseMetric_gowdy, gowdy_eq]
  exact stress_algebra (jt_zero _ _ _) (jt_E_ne _ _ _ _) (jt_S_ne _ _ _ _) (jt_W_ne _ _ _ _) _ _ k j

/-- It has no trace. -/
theorem st_trace {t : Jet} (hQ : t.Q = 0) (hE : t.E ≠ 0) (hS : t.S ≠ 0) (a b : ℝ) : ∑ k, ∑ j, gmInv t k j * st t a b k j = 0 := by
  simp [gmInv, st, hQ, Fin.sum_univ_four]
  field_simp; ring

/-- With a source that has no trace, Einstein's equations say that the Ricci tensor is twice the source. -/
theorem einstein_iff {g : MetricField 4} {T : Matrix (Fin 4) (Fin 4) ℝ} {p : Coord 4} (hg : ∑ k, ∑ j, inverseMetric g p k j * g p k j = 4)
    (hT : ∑ k, ∑ j, inverseMetric g p k j * T k j = 0) :
    (∀ k j, einsteinTensor g k j p + 0 * g p k j = 2 * T k j) ↔ ∀ k j, ricci g k j p = 2 * T k j := by
  have sum2 : ∀ c : ℝ, ∑ k, ∑ j, inverseMetric g p k j * (2 * T k j + c * g p k j) = c * 4 := fun c => by
    have : ∑ k, ∑ j, inverseMetric g p k j * (2 * T k j + c * g p k j) = 2 * ∑ k, ∑ j, inverseMetric g p k j * T k j + c * ∑ k, ∑ j, inverseMetric g p k j * g p k j := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this, hT, hg]; ring
  constructor
  · intro h
    have e : ∀ k j, ricci g k j p = 2 * T k j + 1 / 2 * scalarCurvature g p * g p k j := fun k j => by have := h k j; rw [einsteinTensor] at this; linarith
    have hR : scalarCurvature g p = 0 := by
      have h1 : scalarCurvature g p = 1 / 2 * scalarCurvature g p * 4 := by
        conv_lhs => rw [scalarCurvature]
        simp only [e]
        exact sum2 _
      linarith
    intro k j
    rw [e, hR]; ring
  · intro h k j
    have hR : scalarCurvature g p = 0 := by
      rw [scalarCurvature]
      have := sum2 0
      simp only [zero_mul, add_zero] at this
      simp only [h]; exact this
    rw [einsteinTensor, hR, h]; ring

theorem gowdy_trace (P Q lam : Coord 2 → ℝ) (p : Coord 4) : ∑ k, ∑ j, inverseMetric (gowdy P Q lam) p k j * gowdy P Q lam p k j = 4 := by
  rw [inverseMetric_gowdy, gowdy_eq]
  have hE := jt_E_ne P Q lam p
  have hS := jt_S_ne P Q lam p
  have hW := jt_W_ne P Q lam p
  generalize jt P Q lam p = t at *
  simp [gmInv, gm, Fin.sum_univ_four]
  field_simp; ring

/-- **Light's own equations on any metric are one divergence.** -/
theorem yang_iff {g : MetricField 4} {A : Fin 4 → Coord 4 → ℝ} {U : Set (Coord 4)} : IsYangMillsOn g (one A) U ↔
    ∀ p ∈ U, ∀ ν, ∑ μ, coordPartial μ (fun q => √|(g q).det| * (inverseMetric g q * curl A q * (inverseMetric g q)ᵀ) μ ν) p = 0 := by
  refine ⟨fun h p hp ν => ?_, maxwell_one⟩
  have h1 := h p hp 0 ν
  have hc : ∀ μ, cross (fun a => one A a μ p) (fun a => raised g (one A) a μ ν p) 0 = 0 := fun μ => by simp [cross, one, raised_one]
  simp only [hc, add_zero] at h1
  refine (Finset.sum_congr rfl fun μ _ => ?_).trans h1
  congr 1
  funext q
  rw [raised_one, if_pos rfl]

theorem gm_det {t : Jet} (hQ : t.Q = 0) (hE : t.E ≠ 0) (hS : 0 < t.S) (hW : 0 < t.W) : √|(gm t).det| = t.W * t.S ^ 2 := by
  have e : (gm t).det = -(t.W * t.S ^ 2) ^ 2 := by
    rw [gm, hQ]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    field_simp
  rw [e, abs_neg, abs_sq, Real.sqrt_sq (by positivity)]

/-- What light carries: `−e^τ e^{−P} ψ_τ` through time and `e^{−τ} e^{−P} ψ_θ` round the circle. -/
def carried (t : Jet) (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, -(t.S⁻¹ * t.E⁻¹ * a), 0; 0, 0, t.S * t.E⁻¹ * b, 0; t.S⁻¹ * t.E⁻¹ * a, -(t.S * t.E⁻¹ * b), 0, 0; 0, 0, 0, 0]

theorem carried_eq {q : Coord 4} (h : DifferentiableAt ℝ ψ (base q)) (μ ν : Fin 4) :
    √|(gowdy P (fun _ => 0) lam q).det| * (inverseMetric (gowdy P (fun _ => 0) lam) q * curl (along ψ) q * (inverseMetric (gowdy P (fun _ => 0) lam) q)ᵀ) μ ν =
      carried (jt P (fun _ => 0) lam q) (coordPartial 0 ψ (base q)) (coordPartial 1 ψ (base q)) μ ν := by
  have hQ := jt_zero P lam q
  have hE := jt_E_ne P (fun _ => 0) lam q
  have hS : 0 < (jt P (fun _ => 0) lam q).S := Real.exp_pos _
  have hW : 0 < (jt P (fun _ => 0) lam q).W := Real.exp_pos _
  rw [gowdy_eq, gm_det hQ hE hS hW, curl_along h, inverseMetric_gowdy]
  have hS' := hS.ne'
  have hW' := hW.ne'
  generalize jt P (fun _ => 0) lam q = t at *
  fin_cases μ <;> fin_cases ν <;> simp [carried, fm, gmInv, hQ, Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp

/-- Maxwell's equation for the light, in the jet: the left side of the partner's second field equation. -/
theorem div_carried {p : Coord 4} (hP : DifferentiableAt ℝ P (base p)) (hψ : ContDiffAt ℝ 2 ψ (base p)) :
    (∀ ν, ∑ μ, coordPartial μ (fun q => √|(gowdy P (fun _ => 0) lam q).det| *
      (inverseMetric (gowdy P (fun _ => 0) lam) q * curl (along ψ) q * (inverseMetric (gowdy P (fun _ => 0) lam) q)ᵀ) μ ν) p = 0) ↔
      coordPartial 0 (coordPartial 0 ψ) (base p) - Real.exp (-p 0) ^ 2 * coordPartial 1 (coordPartial 1 ψ) (base p) + coordPartial 0 ψ (base p) -
        (coordPartial 0 P (base p) * coordPartial 0 ψ (base p) - Real.exp (-p 0) ^ 2 * (coordPartial 1 P (base p) * coordPartial 1 ψ (base p))) = 0 := by
  have hb := continuous_base.continuousAt (x := p)
  set t := jt P (fun _ => 0) lam p with ht
  have hE : t.E ≠ 0 := jt_E_ne _ _ _ _
  have hS : t.S ≠ 0 := jt_S_ne _ _ _ _
  have tS : Real.exp (-p 0) = t.S := rfl
  have a1 := hasPD_base (differentiableAt_coordPartial hψ 0)
  have b1 := hasPD_base (differentiableAt_coordPartial hψ 1)
  have h02 : HasPD (fun q => -((jt P (fun _ => 0) lam q).S⁻¹ * (jt P (fun _ => 0) lam q).E⁻¹ * coordPartial 0 ψ (base q)))
      (-(t.S⁻¹ * t.E⁻¹ * (coordPartial 0 ψ (base p) - coordPartial 0 P (base p) * coordPartial 0 ψ (base p) + coordPartial 0 (coordPartial 0 ψ) (base p)))) _ p :=
    (((hasPD_Si (P := P) (Q := fun _ => 0) (lam := lam)).mul (hasPD_Ei hP)).mul a1).neg.congr (by simp only [← ht]; simp only [jt, ht]; ring) rfl
  have h12 : HasPD (fun q => (jt P (fun _ => 0) lam q).S * (jt P (fun _ => 0) lam q).E⁻¹ * coordPartial 1 ψ (base q)) _
      (t.S * t.E⁻¹ * (coordPartial 1 (coordPartial 1 ψ) (base p) - coordPartial 1 P (base p) * coordPartial 1 ψ (base p))) p :=
    (((hasPD_S (P := P) (Q := fun _ => 0) (lam := lam)).mul (hasPD_Ei hP)).mul b1).congr rfl (by simp only [← ht]; simp only [jt, ht]; ring)
  have h20 := h02.neg
  have h21 := h12.neg
  have near : ∀ μ ν, coordPartial μ (fun q => √|(gowdy P (fun _ => 0) lam q).det| *
      (inverseMetric (gowdy P (fun _ => 0) lam) q * curl (along ψ) q * (inverseMetric (gowdy P (fun _ => 0) lam) q)ᵀ) μ ν) p =
      coordPartial μ (fun q => carried (jt P (fun _ => 0) lam q) (coordPartial 0 ψ (base q)) (coordPartial 1 ψ (base q)) μ ν) p := fun μ ν =>
    coordPartial_congr ((hb.eventually (eventually_differentiableAt hψ)).mono fun q hq => carried_eq (P := P) (lam := lam) hq μ ν) μ
  have zero : ∀ (ν : Fin 4), ν ≠ 2 → ∑ μ, coordPartial μ (fun q => carried (jt P (fun _ => 0) lam q) (coordPartial 0 ψ (base q)) (coordPartial 1 ψ (base q)) μ ν) p = 0 := fun ν hν => by
    rw [Fin.sum_univ_four]
    fin_cases ν
    · have e : coordPartial 2 (fun q => (jt P (fun _ => 0) lam q).S⁻¹ * (jt P (fun _ => 0) lam q).E⁻¹ * coordPartial 0 ψ (base q)) p = 0 := by
        have := h20.part 2; simpa using this
      simpa [carried, coordPartial_const] using e
    · have e : coordPartial 2 (fun q => -((jt P (fun _ => 0) lam q).S * (jt P (fun _ => 0) lam q).E⁻¹ * coordPartial 1 ψ (base q))) p = 0 := by
        have := h21.part 2; simpa using this
      simpa [carried, coordPartial_const] using e
    · exact absurd rfl hν
    · simp [carried, coordPartial_const]
  have two : ∑ μ, coordPartial μ (fun q => carried (jt P (fun _ => 0) lam q) (coordPartial 0 ψ (base q)) (coordPartial 1 ψ (base q)) μ 2) p =
      -(t.S⁻¹ * t.E⁻¹) * (coordPartial 0 (coordPartial 0 ψ) (base p) - t.S ^ 2 * coordPartial 1 (coordPartial 1 ψ) (base p) + coordPartial 0 ψ (base p) -
        (coordPartial 0 P (base p) * coordPartial 0 ψ (base p) - t.S ^ 2 * (coordPartial 1 P (base p) * coordPartial 1 ψ (base p)))) := by
    rw [Fin.sum_univ_four]
    have e0 := h02.part 0
    have e1 := h12.part 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
    have c0 : ∀ q : Coord 4, carried (jt P (fun _ => 0) lam q) (coordPartial 0 ψ (base q)) (coordPartial 1 ψ (base q)) 0 2 = -((jt P (fun _ => 0) lam q).S⁻¹ * (jt P (fun _ => 0) lam q).E⁻¹ * coordPartial 0 ψ (base q)) := fun q => rfl
    have c1 : ∀ q : Coord 4, carried (jt P (fun _ => 0) lam q) (coordPartial 0 ψ (base q)) (coordPartial 1 ψ (base q)) 1 2 = (jt P (fun _ => 0) lam q).S * (jt P (fun _ => 0) lam q).E⁻¹ * coordPartial 1 ψ (base q) := fun q => rfl
    have c2 : ∀ q : Coord 4, carried (jt P (fun _ => 0) lam q) (coordPartial 0 ψ (base q)) (coordPartial 1 ψ (base q)) 2 2 = 0 := fun q => rfl
    have c3 : ∀ q : Coord 4, carried (jt P (fun _ => 0) lam q) (coordPartial 0 ψ (base q)) (coordPartial 1 ψ (base q)) 3 2 = 0 := fun q => rfl
    simp only [c0, c1, c2, c3, coordPartial_const, e0, e1]
    field_simp; ring
  simp only [near, tS]
  have hc : -(t.S⁻¹ * t.E⁻¹) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (inv_ne_zero hS) (inv_ne_zero hE))
  constructor
  · intro h
    have := h 2
    rw [two] at this
    exact (mul_eq_zero.1 this).resolve_left hc
  · intro h ν
    by_cases hν : ν = 2
    · subst hν; rw [two, h, mul_zero]
    · exact zero ν hν

/-! ## 3. The dictionary -/

/-- **At each point Einstein's equations with light are combinations of the vacuum equations of the partner**: `t` is the jet of the metric with light, `v` of its partner. -/
theorem combine {t v : Jet} {a b : ℝ} (hQ : t.Q = 0) (hQ0 : t.Q0 = 0) (hQ1 : t.Q1 = 0) (hQ00 : t.Q00 = 0) (hQ11 : t.Q11 = 0) (hE : t.E ≠ 0) (hS : t.S ≠ 0) (hW : t.W ≠ 0)
    (vE : v.E ≠ 0) (vW : v.W ≠ 0) (eS : v.S = t.S) (eE : v.E ^ 2 = t.S⁻¹ * t.E⁻¹) (e0 : v.P0 = (1 - t.P0) / 2) (e1 : v.P1 = -t.P1 / 2) (e00 : v.P00 = -t.P00 / 2)
    (e11 : v.P11 = -t.P11 / 2) (q0 : v.Q0 = a) (q1 : v.Q1 = b) (l0 : v.L0 = (t.L0 + 1 - 2 * t.P0) / 4) (l1 : v.L1 = (t.L1 - 2 * t.P1) / 4)
    (l00 : v.L00 = (t.L00 - 2 * t.P00) / 4) (l11 : v.L11 = (t.L11 - 2 * t.P11) / 4) :
    ((∀ k j, ric t k j = 2 * st t a b k j) ∧ v.Q00 - t.S ^ 2 * v.Q11 + a - (t.P0 * a - t.S ^ 2 * (t.P1 * b)) = 0) ↔ ∀ k j, ric v k j = 0 := by
  have vS : v.S ≠ 0 := by rw [eS]; exact hS
  have hwP : wP t = t.P00 - t.S ^ 2 * t.P11 := by rw [wP, hQ0, hQ1]; ring
  have hwQ : wQ t = 0 := by rw [wQ, hQ0, hQ1, hQ00, hQ11]; ring
  have vwP : wP v = -(t.P00 - t.S ^ 2 * t.P11) / 2 - t.S⁻¹ * t.E⁻¹ * (a ^ 2 - t.S ^ 2 * b ^ 2) := by rw [wP, eS, eE, e00, e11, q0, q1]; ring
  have vwQ : wQ v = v.Q00 - t.S ^ 2 * v.Q11 + a - (t.P0 * a - t.S ^ 2 * (t.P1 * b)) := by rw [wQ, eS, e0, e1, q0, q1]; ring
  have c : v.E * v.S⁻¹ * v.W⁻¹ / 2 ≠ 0 := by positivity
  -- the three equations in the plane of time and the circle
  have r00 : 4 * ric v 0 0 = (ric t 0 0 - 2 * st t a b 0 0) + wP v := by
    rw [vwP]
    show 4 * ((2 * v.L0 + v.L00 - v.S ^ 2 * v.L11) / 4 - (v.P0 ^ 2 + v.E ^ 2 * v.Q0 ^ 2) / 2) =
      (2 * t.L0 + t.L00 - t.S ^ 2 * t.L11) / 4 - (t.P0 ^ 2 + t.E ^ 2 * t.Q0 ^ 2) / 2 - 2 * (t.S⁻¹ * t.E⁻¹ * (a ^ 2 + t.S ^ 2 * b ^ 2) / 2) + _
    rw [eS, eE, e0, q0, l0, l00, l11, hQ0]; ring
  have r01 : 4 * ric v 0 1 = ric t 0 1 - 2 * st t a b 0 1 := by
    show 4 * ((v.L1 - 2 * (v.P1 * v.P0 + v.E ^ 2 * (v.Q1 * v.Q0))) / 4) = (t.L1 - 2 * (t.P1 * t.P0 + t.E ^ 2 * (t.Q1 * t.Q0))) / 4 - 2 * (t.S⁻¹ * t.E⁻¹ * (a * b))
    rw [eE, e0, e1, q0, q1, l1, hQ0]; ring
  have r11 : 4 * ric v 1 1 = (ric t 1 1 - 2 * st t a b 1 1) - t.S⁻¹ ^ 2 * wP v := by
    rw [vwP]
    show 4 * ((v.L11 - v.S⁻¹ ^ 2 * v.L00) / 4 - (v.P1 ^ 2 + v.E ^ 2 * v.Q1 ^ 2) / 2) =
      (t.L11 - t.S⁻¹ ^ 2 * t.L00) / 4 - (t.P1 ^ 2 + t.E ^ 2 * t.Q1 ^ 2) / 2 - 2 * (t.S⁻¹ * t.E⁻¹ * (t.S⁻¹ ^ 2 * a ^ 2 + b ^ 2) / 2) - _
    rw [eS, eE, e1, q1, l00, l11, hQ1]; field_simp; ring
  have r22 : ric t 2 2 - 2 * st t a b 2 2 = -(t.E * t.S⁻¹ * t.W⁻¹) * wP v := by
    rw [vwP]
    show t.E * t.S⁻¹ * t.W⁻¹ / 2 * wP t - 2 * (t.W⁻¹ * (b ^ 2 - t.S⁻¹ ^ 2 * a ^ 2) / 2) = _
    rw [hwP]; field_simp; ring
  have r33 : ric t 3 3 - 2 * st t a b 3 3 = t.E⁻¹ * t.S⁻¹ * t.W⁻¹ * wP v := by
    rw [vwP]
    show t.S⁻¹ * t.W⁻¹ / 2 * ((t.E * t.Q ^ 2 - t.E⁻¹) * wP t + 2 * t.E * t.Q * wQ t) - 2 * (t.W⁻¹ * t.E⁻¹ ^ 2 * (t.S⁻¹ ^ 2 * a ^ 2 - b ^ 2) / 2) = _
    rw [hwP, hQ]; field_simp; ring
  rw [← vwQ]
  constructor
  · rintro ⟨h, hq⟩
    have hp : wP v = 0 := by
      have h22 := r22
      rw [h 2 2, sub_self] at h22
      have : -(t.E * t.S⁻¹ * t.W⁻¹) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hE (inv_ne_zero hS)) (inv_ne_zero hW))
      exact (mul_eq_zero.1 h22.symm).resolve_left this
    have z00 : ric v 0 0 = 0 := by have := r00; rw [h 0 0, hp] at this; linarith
    have z01 : ric v 0 1 = 0 := by have := r01; rw [h 0 1] at this; linarith
    have z11 : ric v 1 1 = 0 := by have := r11; rw [h 1 1, hp] at this; linarith
    intro k j
    fin_cases k <;> fin_cases j
    · exact z00
    · exact z01
    · rfl
    · rfl
    · exact z01
    · exact z11
    · rfl
    · rfl
    · rfl
    · rfl
    · show v.E * v.S⁻¹ * v.W⁻¹ / 2 * wP v = 0; rw [hp, mul_zero]
    · show v.E * v.S⁻¹ * v.W⁻¹ / 2 * (v.Q * wP v + wQ v) = 0; rw [hp, hq]; ring
    · rfl
    · rfl
    · show v.E * v.S⁻¹ * v.W⁻¹ / 2 * (v.Q * wP v + wQ v) = 0; rw [hp, hq]; ring
    · show v.S⁻¹ * v.W⁻¹ / 2 * ((v.E * v.Q ^ 2 - v.E⁻¹) * wP v + 2 * v.E * v.Q * wQ v) = 0; rw [hp, hq]; ring
  · intro h
    have hp : wP v = 0 := (mul_eq_zero.1 (h 2 2 : v.E * v.S⁻¹ * v.W⁻¹ / 2 * wP v = 0)).resolve_left c
    have hq : wQ v = 0 := by
      have := (mul_eq_zero.1 (h 2 3 : v.E * v.S⁻¹ * v.W⁻¹ / 2 * (v.Q * wP v + wQ v) = 0)).resolve_left c
      rwa [hp, mul_zero, zero_add] at this
    refine ⟨fun k j => ?_, hq⟩
    have z00 : ric t 0 0 = 2 * st t a b 0 0 := by have := r00; rw [h 0 0, hp] at this; linarith
    have z01 : ric t 0 1 = 2 * st t a b 0 1 := by have := r01; rw [h 0 1] at this; linarith
    have z11 : ric t 1 1 = 2 * st t a b 1 1 := by have := r11; rw [h 1 1, hp] at this; linarith
    have z22 : ric t 2 2 = 2 * st t a b 2 2 := by have := r22; rw [hp] at this; linarith
    have z33 : ric t 3 3 = 2 * st t a b 3 3 := by have := r33; rw [hp] at this; linarith
    have z23 : t.E * t.S⁻¹ * t.W⁻¹ / 2 * (t.Q * wP t + wQ t) = 2 * 0 := by rw [hQ, hwQ]; ring
    fin_cases k <;> fin_cases j
    · exact z00
    · exact z01
    · exact (mul_zero (2 : ℝ)).symm
    · exact (mul_zero (2 : ℝ)).symm
    · exact z01
    · exact z11
    · exact (mul_zero (2 : ℝ)).symm
    · exact (mul_zero (2 : ℝ)).symm
    · exact (mul_zero (2 : ℝ)).symm
    · exact (mul_zero (2 : ℝ)).symm
    · exact z22
    · exact z23
    · exact (mul_zero (2 : ℝ)).symm
    · exact (mul_zero (2 : ℝ)).symm
    · exact z23
    · exact z33

/-- **Light is gravity's second polarisation.** On an open set `V` of the `(τ, θ)` plane, for `C²` functions: the Gowdy metric with the one polarisation `P` solves Einstein's
equations with the light `ψ dσ` as their source, and the light solves Maxwell's equations on it, exactly if the Gowdy metric with the polarisations `(τ − P)/2` and `ψ` solves
Einstein's vacuum equations. -/
theorem lit_iff_vacuum (hP : ∀ r ∈ V, ContDiffAt ℝ 2 P r) (hψ : ∀ r ∈ V, ContDiffAt ℝ 2 ψ r) (hL : ∀ r ∈ V, ContDiffAt ℝ 2 lam r) :
    IsLit (gowdy P (fun _ => 0) lam) 0 (along ψ) (base ⁻¹' V) ↔ IsVacuum (gowdy (partP P) ψ (partL P lam)) (base ⁻¹' V) := by
  rw [IsLit, yang_iff, EinsteinEquation, IsVacuum, ← forall₂_and]
  refine forall₂_congr fun p hp => ?_
  have h1 := hP _ hp
  have h2 := hψ _ hp
  have h3 := hL _ hp
  have d1 : DifferentiableAt ℝ P (base p) := h1.differentiableAt (by norm_num)
  have d2 : DifferentiableAt ℝ ψ (base p) := h2.differentiableAt (by norm_num)
  have d3 : DifferentiableAt ℝ lam (base p) := h3.differentiableAt (by norm_num)
  have tr : ∑ k, ∑ j, inverseMetric (gowdy P (fun _ => 0) lam) p k j * gaugeStress 1 (gowdy P (fun _ => 0) lam) (one (along ψ)) p k j = 0 := by
    simp only [stress_light d2, inverseMetric_gowdy]
    exact st_trace (jt_zero _ _ _) (jt_E_ne _ _ _ _) (jt_S_ne _ _ _ _) _ _
  rw [einstein_iff (gowdy_trace _ _ _ _) tr, div_carried d1 h2]
  simp only [stress_light d2, ricci_gowdy h1 contDiffAt_const h3, ricci_gowdy (smooth_partP h1) h2 (smooth_partL h1 h3)]
  have z : ∀ i, coordPartial i (fun _ : Coord 2 => (0 : ℝ)) = fun _ => 0 := fun i => funext fun r => coordPartial_const _ _ _
  have b0 : base p 0 = p 0 := rfl
  refine combine (v := jt (partP P) ψ (partL P lam) p) rfl ?_ ?_ ?_ ?_ (jt_E_ne _ _ _ _) (jt_S_ne _ _ _ _) (jt_W_ne _ _ _ _) (jt_E_ne _ _ _ _) (jt_W_ne _ _ _ _) rfl ?_ ?_ ?_ ?_ ?_ rfl rfl
    ?_ ?_ ?_ ?_
  · simp only [jt, z]
  · simp only [jt, z]
  · simp only [jt, z]
  · simp only [jt, z]
  · simp only [jt, partP, ← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add, b0]; congr 1; push_cast; ring
  · simp only [jt, partP_eq, lin_first d1 d1]; simp; ring
  · simp only [jt, partP_eq, lin_first d1 d1]; simp; ring
  · simp only [jt, partP_eq, lin_second h1 h1]; ring
  · simp only [jt, partP_eq, lin_second h1 h1]; ring
  · simp only [jt, partL_eq, lin_first d3 d1]; simp; ring
  · simp only [jt, partL_eq, lin_first d3 d1]; simp; ring
  · simp only [jt, partL_eq, lin_second h3 h1]; ring
  · simp only [jt, partL_eq, lin_second h3 h1]; ring

end RH.LightCircle

end

#print axioms RH.LightCircle.lit_iff_vacuum
