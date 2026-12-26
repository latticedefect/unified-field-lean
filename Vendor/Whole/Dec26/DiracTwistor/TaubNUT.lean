import Vendor.Whole.Dec25.HalphenFlow.Graviton
import Vendor.Whole.Dec24.GravityLaw.Covariance

/-!
# The self-dual hole at rest is a Ricci flow

Tom, 2026-12-26: "do all 3", the third being self-dual holes.

`flow_ricci_flat` and `self_dual` (`Vendor/Whole/Dec25/HalphenFlow/`) make a four-dimensional vacuum whose curvature has one hand out of every Ricci flow of a closed universe. `nutFlow m` is the flow with two equal
sides, `√V/(4mt)` twice and `2m/√V`, `V = 1 + 8m²t`.

* `nutFlow_flow`: it is a Ricci flow, for all `t > 0`.
* `quad_taubNUT`: its space has the length element `V (dR² + R² dΩ²) + V⁻¹ (2m)² (dψ + cos θ dφ)²`, `R = 1/(4mt)`, `V = 1 + 2m/R`: the self-dual Taub–NUT space, a hole at rest whose twist equals its mass, in imaginary time.
* **`taubNUT_vacuum`**, **`taubNUT_self_dual`**, `taubNUT_curved`: the tree's theorems for this flow.
* **`taubNUT_strength`**: the strength of the curvature per unit area across the axis is `−4m/(R + 2m)³`.

**What it teaches.** The time of the flow is one over the distance from the hole. Far away is the start of the flow, where the closed universe is large; the centre is its end.

**Triviality check.** Taub–NUT was not in the tree. Vacuum and self-duality are the tree's; the solution of the flow, the length element and the strength are computed here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open RH.GravityLaw RH.GravityLaw.BianchiNine RH.HalphenFlow
open Real (sin cos exp log)
open scoped Matrix

/-- **The flow of a closed universe with two equal sides**: logarithms of the sides, `e^{2c₀} = e^{2c₁} = √V/(4mt)`, `e^{2c₂} = 2m/√V`, `V = 1 + 8m²t`. -/
def nutFlow (m t : ℝ) : Fin 3 → ℝ :=
  ![(log (1 + 8 * m ^ 2 * t) / 2 - log (4 * m * t)) / 2, (log (1 + 8 * m ^ 2 * t) / 2 - log (4 * m * t)) / 2, (log (2 * m) - log (1 + 8 * m ^ 2 * t) / 2) / 2]

variable {m t : ℝ}

/-- `V = 1 + 8m²t`, which is `1 + 2m/R` at the distance `R = 1/(4mt)`. -/
def nutV (m t : ℝ) : ℝ := 1 + 8 * m ^ 2 * t

theorem nutV_pos (hm : 0 < m) (ht : 0 < t) : 0 < nutV m t := by unfold nutV; positivity

theorem nut_side0 (hm : 0 < m) (ht : 0 < t) : side (nutFlow m) t 0 = √(nutV m t) / (4 * m * t) ∧ side (nutFlow m) t 1 = √(nutV m t) / (4 * m * t) := by
  have hV := nutV_pos hm ht
  have h : exp (2 * ((log (1 + 8 * m ^ 2 * t) / 2 - log (4 * m * t)) / 2)) = √(nutV m t) / (4 * m * t) := by
    rw [show 2 * ((log (1 + 8 * m ^ 2 * t) / 2 - log (4 * m * t)) / 2) = log (nutV m t) / 2 - log (4 * m * t) by unfold nutV; ring, Real.exp_sub, Real.exp_half, Real.exp_log hV,
      Real.exp_log (by positivity)]
  exact ⟨h, h⟩

theorem nut_side2 (hm : 0 < m) (ht : 0 < t) : side (nutFlow m) t 2 = 2 * m / √(nutV m t) := by
  have hV := nutV_pos hm ht
  show exp (2 * ((log (2 * m) - log (1 + 8 * m ^ 2 * t) / 2) / 2)) = _
  rw [show 2 * ((log (2 * m) - log (1 + 8 * m ^ 2 * t) / 2) / 2) = log (2 * m) - log (nutV m t) / 2 by unfold nutV; ring, Real.exp_sub, Real.exp_half, Real.exp_log hV,
    Real.exp_log (by positivity)]

/-- **It moves by the Ricci flow.** -/
theorem nutFlow_flow (hm : 0 < m) : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ i, HasDerivAt (fun s => nutFlow m s i) (wallForce (nutFlow m t) i) t := by
  intro t ht i
  have ht : 0 < t := ht
  have hV := nutV_pos hm ht
  have hq : √(nutV m t) ^ 2 = nutV m t := Real.sq_sqrt hV.le
  have hq0 : √(nutV m t) ≠ 0 := (Real.sqrt_pos.2 hV).ne'
  obtain ⟨f0, f1, f2⟩ := two_force (nutFlow m t)
  have s0 := (nut_side0 hm ht).1
  have s1 := (nut_side0 hm ht).2
  have s2 := nut_side2 hm ht
  unfold side at s0 s1 s2
  rw [s0, s1, s2] at f0 f1 f2
  have dV : HasDerivAt (fun s => 1 + 8 * m ^ 2 * s) (8 * m ^ 2) t := by simpa using ((hasDerivAt_id' t).const_mul (8 * m ^ 2)).const_add 1
  have dT : HasDerivAt (fun s => 4 * m * s) (4 * m) t := by simpa using (hasDerivAt_id' t).const_mul (4 * m)
  have lV := dV.log (show (1 + 8 * m ^ 2 * t) ≠ 0 from hV.ne')
  have lT := dT.log (by positivity)
  have hVd : 1 + 8 * m ^ 2 * t = nutV m t := rfl
  rw [hVd] at lV
  have d0 : HasDerivAt (fun s => (log (1 + 8 * m ^ 2 * s) / 2 - log (4 * m * s)) / 2) ((8 * m ^ 2 / nutV m t / 2 - 4 * m / (4 * m * t)) / 2) t := ((lV.div_const 2).sub lT).div_const 2
  have d2 : HasDerivAt (fun s => (log (2 * m) - log (1 + 8 * m ^ 2 * s) / 2) / 2) (-(8 * m ^ 2 / nutV m t / 2) / 2) t := ((lV.div_const 2).const_sub (log (2 * m))).div_const 2
  have alg1 : ∀ L : ℝ, L ≠ 0 → rate (L / (4 * m * t)) (L / (4 * m * t)) (2 * m / L) = 4 * m ^ 2 / L ^ 2 - 1 / t := fun L hL => by unfold rate; field_simp; ring
  have r1 : rate (√(nutV m t) / (4 * m * t)) (√(nutV m t) / (4 * m * t)) (2 * m / √(nutV m t)) = 4 * m ^ 2 / nutV m t - 1 / t := (alg1 _ hq0).trans (by rw [hq])
  have r2 : rate (√(nutV m t) / (4 * m * t)) (2 * m / √(nutV m t)) (√(nutV m t) / (4 * m * t)) = 4 * m ^ 2 / nutV m t - 1 / t := (rate_symm _ _ _).trans r1
  have r3 : rate (2 * m / √(nutV m t)) (√(nutV m t) / (4 * m * t)) (√(nutV m t) / (4 * m * t)) = -(4 * m ^ 2 / nutV m t) := by
    unfold rate; rw [sub_self, div_pow, hq]; ring
  rw [r1] at f0
  rw [r2] at f1
  rw [r3] at f2
  have e0 : (8 * m ^ 2 / nutV m t / 2 - 4 * m / (4 * m * t)) / 2 = (4 * m ^ 2 / nutV m t - 1 / t) / 2 := by field_simp; ring
  fin_cases i
  · exact d0.congr_deriv (by rw [e0]; show _ = wallForce (nutFlow m t) 0; linarith)
  · exact d0.congr_deriv (by rw [e0]; show _ = wallForce (nutFlow m t) 1; linarith)
  · exact d2.congr_deriv (by rw [show -(8 * m ^ 2 / nutV m t / 2) / 2 = -(4 * m ^ 2 / nutV m t) / 2 by ring]; show _ = wallForce (nutFlow m t) 2; linarith)

/-- **The hole at rest with equal mass and twist, in imaginary time**: the tree's four-dimensional space of this flow. -/
abbrev taubNUT (m : ℝ) : MetricField 4 := instanton (nutFlow m)

/-- **It is a vacuum.** -/
theorem taubNUT_vacuum (hm : 0 < m) : IsVacuum (taubNUT m) (eulerSlab (Set.Ioi 0)) := flow_ricci_flat isOpen_Ioi (nutFlow_flow hm)

/-- **Its curvature has one hand.** -/
theorem taubNUT_self_dual (hm : 0 < m) (ht : 0 < t) : SelfDual (nutFlow m) t := self_dual isOpen_Ioi (nutFlow_flow hm) ht

/-- **The strength of its curvature**, per unit area across the axis: `−4m/(R + 2m)³` at the distance `R = 1/(4mt)`. -/
theorem taubNUT_strength (hm : 0 < m) (ht : 0 < t) :
    strength (side (nutFlow m) t 2) (side (nutFlow m) t 0) (side (nutFlow m) t 1) / (side (nutFlow m) t 0 * side (nutFlow m) t 1) = -(4 * m) / (1 / (4 * m * t) + 2 * m) ^ 3 := by
  have hV := nutV_pos hm ht
  have hq : √(nutV m t) ^ 2 = nutV m t := Real.sq_sqrt hV.le
  have hq0 : √(nutV m t) ≠ 0 := (Real.sqrt_pos.2 hV).ne'
  rw [(nut_side0 hm ht).1, (nut_side0 hm ht).2, nut_side2 hm ht]
  have hR : 1 / (4 * m * t) + 2 * m = √(nutV m t) ^ 2 / (4 * m * t) := by rw [hq, nutV]; field_simp; ring
  rw [hR]
  have ht' : 8 * m ^ 2 * t = √(nutV m t) ^ 2 - 1 := by rw [hq, nutV]; ring
  unfold strength bend
  set L := √(nutV m t)
  field_simp
  have ht2 : t = (L ^ 2 - 1) / (8 * m ^ 2) := by field_simp; linarith
  rw [ht2]
  field_simp
  ring

/-- It is curved everywhere. -/
theorem taubNUT_curved (hm : 0 < m) (ht : 0 < t) : ¬ ∀ d e, curv (nutFlow m) t d e = 0 := by
  rw [flat_iff_round isOpen_Ioi (nutFlow_flow hm) ht]
  rintro ⟨_, h⟩
  have hV := nutV_pos hm ht
  have hq : √(nutV m t) ^ 2 = nutV m t := Real.sq_sqrt hV.le
  have hq0 := Real.sqrt_pos.2 hV
  have e : side (nutFlow m) t 1 = side (nutFlow m) t 2 := by unfold side; rw [h]
  rw [(nut_side0 hm ht).2, nut_side2 hm ht, div_eq_div_iff (by positivity) hq0.ne', ← sq, hq, nutV] at e
  nlinarith

/-- **Its length element**: `V (dR² + R² dΩ²) + 4m² V⁻¹ (dψ + cos θ dφ)²` with `R = 1/(4mt)`. -/
theorem quad_taubNUT (hm : 0 < m) {x : Coord 4} (ht : 0 < x 0) (v : Coord 4) : quad (taubNUT m) x v =
    nutV m (x 0) / (16 * m ^ 2 * x 0 ^ 4) * v 0 ^ 2 + nutV m (x 0) / (16 * m ^ 2 * x 0 ^ 2) * (v 1 ^ 2 + sin (x 1) ^ 2 * v 2 ^ 2) + 4 * m ^ 2 / nutV m (x 0) * (v 3 + cos (x 1) * v 2) ^ 2 := by
  have hV := nutV_pos hm ht
  have hq : √(nutV m (x 0)) ^ 2 = nutV m (x 0) := Real.sq_sqrt hV.le
  have hq0 : √(nutV m (x 0)) ≠ 0 := (Real.sqrt_pos.2 hV).ne'
  have sq : ∀ i, exp (2 * (2 * nutFlow m (x 0) i)) = side (nutFlow m) (x 0) i ^ 2 := fun i => by unfold side; rw [← Real.exp_nat_mul]; congr 1
  have hN : 2 * exp (∑ k, 2 * nutFlow m (x 0) k) = 2 * side (nutFlow m) (x 0) 0 * side (nutFlow m) (x 0) 1 * side (nutFlow m) (x 0) 2 := lapse_eq (nutFlow m) (x 0)
  show v ⬝ᵥ (euclidNine _ _ x *ᵥ v) = _
  rw [quad_euclidNine]
  simp only [sq, hN]
  rw [(nut_side0 hm ht).1, (nut_side0 hm ht).2, nut_side2 hm ht]
  have hc : cos (x 3) ^ 2 = 1 - sin (x 3) ^ 2 := by rw [← Real.sin_sq_add_cos_sq (x 3)]; ring
  have e1 : (2 * (√(nutV m (x 0)) / (4 * m * x 0)) * (√(nutV m (x 0)) / (4 * m * x 0)) * (2 * m / √(nutV m (x 0)))) ^ 2 = nutV m (x 0) / (16 * m ^ 2 * x 0 ^ 4) := by
    have h : ∀ L : ℝ, L ≠ 0 → (2 * (L / (4 * m * x 0)) * (L / (4 * m * x 0)) * (2 * m / L)) ^ 2 = L ^ 2 / (16 * m ^ 2 * x 0 ^ 4) := fun L hL => by field_simp; ring
    rw [h _ hq0, hq]
  have e2 : (√(nutV m (x 0)) / (4 * m * x 0)) ^ 2 = nutV m (x 0) / (16 * m ^ 2 * x 0 ^ 2) := by rw [div_pow, hq]; ring
  have e3 : (2 * m / √(nutV m (x 0))) ^ 2 = 4 * m ^ 2 / nutV m (x 0) := by rw [div_pow, hq]; ring
  rw [e1, e2, e3]
  linear_combination (nutV m (x 0) / (16 * m ^ 2 * x 0 ^ 2) * (v 1 ^ 2 + sin (x 1) ^ 2 * v 2 ^ 2)) * hc

/-- It is a metric in the sense the change of coordinates needs. -/
theorem taubNUT_metric (hm : 0 < m) : Covariance.IsMetricOn (taubNUT m) (eulerSlab (Set.Ioi 0)) where
  smooth x hx := by
    have ht : 0 < x 0 := hx.1
    have d0 : ContDiffAt ℝ 2 (fun q : Coord 4 => q 0) x := (contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt
    have hV := nutV_pos hm ht
    have l1 : ContDiffAt ℝ 2 (fun q : Coord 4 => log (1 + 8 * m ^ 2 * q 0)) x := (contDiffAt_const.add (contDiffAt_const.mul d0)).log hV.ne'
    have l2 : ContDiffAt ℝ 2 (fun q : Coord 4 => log (4 * m * q 0)) x := (contDiffAt_const.mul d0).log (by positivity)
    have c : ∀ i, ContDiffAt ℝ 2 (fun q : Coord 4 => nutFlow m (q 0) i) x := fun i => by
      fin_cases i
      · exact ((l1.div_const 2).sub l2).div_const 2
      · exact ((l1.div_const 2).sub l2).div_const 2
      · exact (contDiffAt_const.sub (l1.div_const 2)).div_const 2
    have e : ∀ i, ContDiffAt ℝ 2 (fun q : Coord 4 => exp (2 * (2 * nutFlow m (q 0) i))) x := fun i => (contDiffAt_const.mul (contDiffAt_const.mul (c i))).exp
    have hN : ContDiffAt ℝ 2 (fun q : Coord 4 => (2 * exp (∑ k, 2 * nutFlow m (q 0) k)) ^ 2) x :=
      (contDiffAt_const.mul (ContDiffAt.sum fun i _ => contDiffAt_const.mul (c i)).exp).pow 2
    have cf : Covariance.SmoothM 2 coframe x := fun a b => ((contDiff_coframe a b).of_le le_top).contDiffAt
    refine (cf.transpose.mul (G := frameMetricE (fun t => 2 * exp (∑ k, 2 * nutFlow m t k)) fun i t => 2 * nutFlow m t i) fun a b => ?_).mul cf
    fin_cases a <;> fin_cases b <;> first | exact contDiffAt_const | exact hN | exact e _
  symm x _ := by
    have hd : (frameMetricE (fun t => 2 * exp (∑ k, 2 * nutFlow m t k)) (fun i t => 2 * nutFlow m t i) x)ᵀ = frameMetricE (fun t => 2 * exp (∑ k, 2 * nutFlow m t k)) (fun i t => 2 * nutFlow m t i) x := by
      ext a b; fin_cases a <;> fin_cases b <;> rfl
    show (_ * _ * _)ᵀ = _ * _ * _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hd, Matrix.mul_assoc]
  nondeg x hx h0 := by
    obtain ⟨v, hv, h⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have := euclidNine_posDef (N := fun t => 2 * exp (∑ k, 2 * nutFlow m t k)) (b := fun i t => 2 * nutFlow m t i) (x := x) (by positivity) hx.2 hv
    have h' : euclidNine (fun t => 2 * exp (∑ k, 2 * nutFlow m t k)) (fun i t => 2 * nutFlow m t i) x *ᵥ v = 0 := h
    rw [h', dotProduct_zero] at this
    exact lt_irrefl _ this

end RH.DiracTwistor
