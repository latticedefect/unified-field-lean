import Vendor.Whole.Dec25.RootIILimit.FlipLaw

/-!
# The energy is the third metric function: one law read on the metric and on the lattice

The Gowdy metric is `e^((τ−λ)/2)(−e^(−2τ) dτ² + dθ²) + e^(−τ)(…)`. The first equation for `λ` says that `λ_τ` is the energy density of `(P, Q)`.

**Classical**, for a solution `P`, `Q` of the field equations with period `ℓ` and `λ` with the two equations for `λ`:
* `circle_lambda`: `d/dτ ∮λ = 2E`, `E = energy P Q ℓ` the wave-map energy of the circle. **`circle_lambda_law`**: `d/dτ ∮λ_τ = −2 ∮ e^(−2τ)(P_θ² + e^(2P) Q_θ²)`.
* `circle_lambda_wave`: the same law as the integral of `lambda_wave` (`Gowdy/Ricci.lean`) over the circle, for `λ` periodic: `∮λ_ττ = −2 ∮ e^(−2τ)(…)`.
* `circle_size`: along the time, `log g_θθ` has the derivative `(1 − λ_τ)/2`. So with `s = −τ`, in which the torus of symmetry grows, the circle grows at the rate
  `(energy density − 1)/2`.

**Lattice**, with `a = L/(n+1)`, in units where the lattice Hamiltonian is divided by `ħ`: `∮(density) dθ ↔ 2 ħ · rate · energyN`.
* `lamDot`: the mean over the circle of the expected energy density, `(1/L) · 2ħ · rate · energyN`. **`lamDot_eq`**: it is
  `(1/L) ∑_i a (Z (ħ/a)² ⟨|∇_i|²⟩ + Z⁻¹ e^(−2τ) ⟨d(z_i, z_{i+1})²⟩/a²)`: the momentum density is `ħ∇_i/a`, the difference quotient is `d/a`, and no other power of `n` is left; `Z = 1` is
  the classical normalisation.
* `latLam q τ = ∫_0^τ lamDot`: the lattice's third metric function (its mean over the circle), **defined** by the first equation for `λ`.
* **`lattice_lambda_law`**: it satisfies the integrated second-order law in expectation, `d²/dτ² = −2 · (1/L) ∑_i a Z⁻¹ e^(−2τ) ⟨d(z_i, z_{i+1})²⟩/a²`. This is `gowdy_first_law`: the energy
  law of the quantum lattice and the law of the metric function are one identity.
* **`heat_lambda`**: `λ` of the state exceeds `λ` of the lowest states by `(2ħ/L) ∫ heat`: the flips are the part of the metric function that is not the zero-point energy.
* `circle_expands`: in the direction `s = −τ` the lattice's `log g_θθ = (τ − λ)/2` grows at the rate `(lamDot − 1)/2`.

What is by definition and what is not: that `λ_τ` is the energy density is Einstein's equation classically and the definition on the lattice. The second-order law is a theorem in both, and
the lattice one uses no classical limit. Not here: `λ` at each point of the circle, the equation for `λ_θ` (the momentum constraint), and that `latLam` tends to the classical `λ` as `ħ → 0`.

Used by name: `hasDerivAt_energy`, `energy`, `gradient` (`Gowdy/Energy.lean`), `lambda_wave`, `LambdaEquations` (`Gowdy/Ricci.lean`), `gowdy` (`Gowdy/Metric.lean`), `gowdy_first_law`
(`FlipLaw.lean`), `energyN` (`ManyPoints/Coupled.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open RH.GravityLaw.Gowdy (IsGowdySolution LambdaEquations pt late)

open scoped Topology InnerProductSpace NNReal Real ComplexConjugate

/-! ## 1. The metric -/

section classical

variable {P Q lam : Coord 2 → ℝ} {T0 ℓ : ℝ}

theorem contDiff_pt (t : ℝ) : ContDiff ℝ 2 fun y : ℝ => pt t y := by
  have e : (fun y : ℝ => pt t y) = fun y => ![t, y] := rfl
  rw [e]
  exact contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop

/-- **The law of `λ` over the circle**: `d/dτ ∮λ_τ = −2 ∮ e^(−2τ)(P_θ² + e^(2P) Q_θ²)`. -/
theorem circle_lambda_law (hG : IsGowdySolution P Q T0 ℓ) (hlam : LambdaEquations P Q lam (late T0)) {t : ℝ} (ht : T0 < t) :
    HasDerivAt (fun s => ∫ x in (0 : ℝ)..ℓ, coordPartial 0 lam (pt s x)) (-2 * ∫ x in (0 : ℝ)..ℓ, Gowdy.gradient P Q (pt t x)) t := by
  have h1 := (Gowdy.hasDerivAt_energy hG ht).const_mul 2
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [Gowdy.energy, ← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul]
  exact intervalIntegral.integral_congr fun x _ => (hlam (pt s x) hs).1

/-- `∮λ_τ` is twice the wave-map energy. -/
theorem circle_lambda_energy (hlam : LambdaEquations P Q lam (late T0)) {t : ℝ} (ht : T0 < t) :
    ∫ x in (0 : ℝ)..ℓ, coordPartial 0 lam (pt t x) = 2 * Gowdy.energy P Q ℓ t := by
  rw [Gowdy.energy, ← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul]
  exact intervalIntegral.integral_congr fun x _ => (hlam (pt t x) ht).1

/-- **`d/dτ ∮λ = 2E`.** -/
theorem circle_lambda (smL : ∀ r ∈ late T0, ContDiffAt ℝ 2 lam r) (hlam : LambdaEquations P Q lam (late T0)) {t : ℝ} (ht : T0 < t) :
    HasDerivAt (fun s => ∫ x in (0 : ℝ)..ℓ, lam (pt s x)) (2 * Gowdy.energy P Q ℓ t) t := by
  set T1 := (T0 + t) / 2 with hT1
  have hT : T0 < T1 := by rw [hT1]; linarith
  have hTt : T1 < t := by rw [hT1]; linarith
  have cpt : Continuous fun r : ℝ × ℝ => pt r.1 r.2 :=
    continuous_pi fun i => by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
  have cL : ∀ s, T0 < s → Continuous fun x => lam (pt s x) := fun s hs => Gowdy.continuous_theta fun x => (smL _ hs).continuousAt
  have cd : ∀ r ∈ late T0, ContinuousAt (coordPartial 0 lam) r := fun r hr => (Calculus.differentiableAt_coordPartial (smL r hr) 0).continuousAt
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := T1) (b := t + 1)).prod (isCompact_uIcc (a := (0 : ℝ)) (b := ℓ))).exists_bound_of_continuousOn
    (f := fun r : ℝ × ℝ => coordPartial 0 lam (pt r.1 r.2)) fun r hr =>
      (ContinuousAt.comp (f := fun r : ℝ × ℝ => pt r.1 r.2) (cd _ (show T0 < r.1 from hT.trans_le hr.1.1)) cpt.continuousAt).continuousWithinAt
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := ℓ)
    (F := fun s x => lam (pt s x)) (F' := fun s x => coordPartial 0 lam (pt s x)) (x₀ := t) (s := Ioo T1 (t + 1)) (bound := fun _ => C)
    (Ioo_mem_nhds hTt (by linarith))
    (by filter_upwards [lt_mem_nhds ht] with s hs using (cL s hs).aestronglyMeasurable)
    ((cL t ht).intervalIntegrable _ _) (Gowdy.continuous_theta fun x => cd _ ht).aestronglyMeasurable
    (Eventually.of_forall fun x hx s hs => hC (s, x) ⟨⟨hs.1.le, hs.2.le⟩, uIoc_subset_uIcc hx⟩)
    (continuous_const.intervalIntegrable _ _)
    (Eventually.of_forall fun x _ s hs => Gowdy.hasDerivAt_tau ((smL _ (show T0 < s from hT.trans hs.1)).differentiableAt (by norm_num)))
  exact key.2.congr_deriv (circle_lambda_energy hlam ht)

/-- **The wave equation of `λ` over the circle**, for `λ` periodic: the `θ`-derivatives integrate to `0`. -/
theorem circle_lambda_wave (hG : IsGowdySolution P Q T0 ℓ) (smL : ∀ r ∈ late T0, ContDiffAt ℝ 2 lam r)
    (perL : ∀ t x, T0 < t → lam (pt t (x + ℓ)) = lam (pt t x)) (hlam : LambdaEquations P Q lam (late T0)) {t : ℝ} (ht : T0 < t) :
    ∫ x in (0 : ℝ)..ℓ, coordPartial 0 (coordPartial 0 lam) (pt t x) = -2 * ∫ x in (0 : ℝ)..ℓ, Gowdy.gradient P Q (pt t x) := by
  have l23 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have mem : ∀ x, pt t x ∈ late T0 := fun _ => ht
  set f : ℝ → ℝ := fun y => lam (pt t y) with hf
  have cf : ContDiff ℝ 2 f := contDiff_iff_contDiffAt.2 fun y => (smL _ (mem y)).comp y (contDiff_pt t).contDiffAt
  have d1 : deriv f = fun y => coordPartial 1 lam (pt t y) := funext fun y =>
    (Gowdy.hasDerivAt_theta ((smL _ (mem y)).differentiableAt (by norm_num))).deriv
  have h2 : ∀ y, HasDerivAt (deriv f) (coordPartial 1 (coordPartial 1 lam) (pt t y)) y := fun y => by
    rw [d1]; exact Gowdy.hasDerivAt_theta (Calculus.differentiableAt_coordPartial (smL _ (mem y)) 1)
  have cf' : ContDiff ℝ 1 (deriv f) := by
    have : ContDiff ℝ (1 + 1) f := by norm_num; exact cf
    exact (contDiff_succ_iff_deriv.1 this).2.2
  have c2 : Continuous fun y => coordPartial 1 (coordPartial 1 lam) (pt t y) := by
    rw [← funext fun y => (h2 y).deriv]
    exact cf'.continuous_deriv le_rfl
  have hper : deriv f ℓ = deriv f 0 := by
    have e : (fun y => f (y + ℓ)) = f := funext fun y => perL t y ht
    have h := deriv_comp_add_const f ℓ 0
    rw [e, zero_add] at h
    exact h.symm
  have h3 : ∫ y in (0 : ℝ)..ℓ, coordPartial 1 (coordPartial 1 lam) (pt t y) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => h2 y) (c2.intervalIntegrable _ _), hper, sub_self]
  have h4 : ∀ y, coordPartial 0 (coordPartial 0 lam) (pt t y) =
      Real.exp (-2 * t) * coordPartial 1 (coordPartial 1 lam) (pt t y) + -2 * Gowdy.gradient P Q (pt t y) := fun y => by
    have h := Gowdy.lambda_wave (Gowdy.isOpen_late T0) (mem y) ((hG.smP _ (mem y)).of_le l23) ((hG.smQ _ (mem y)).of_le l23) (hG.eqs _ (mem y)) hlam
    have e0 : pt t y 0 = t := rfl
    rw [e0] at h
    rw [Gowdy.gradient, e0]
    linear_combination h
  have cg : Continuous fun y => Gowdy.gradient P Q (pt t y) := by
    refine Gowdy.continuous_theta fun y => ?_
    have p1 := (Calculus.differentiableAt_coordPartial ((hG.smP _ (mem y)).of_le l23) 1).continuousAt
    have q1 := (Calculus.differentiableAt_coordPartial ((hG.smQ _ (mem y)).of_le l23) 1).continuousAt
    have p0 := (hG.smP _ (mem y)).continuousAt
    have e : ContinuousAt (fun r : Coord 2 => Real.exp (-2 * r 0)) (pt t y) :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0))).continuousAt
    exact e.mul ((p1.pow 2).add ((Real.continuous_exp.continuousAt.comp (p0.const_mul 2)).mul (q1.pow 2)))
  simp only [h4]
  rw [intervalIntegral.integral_add ((c2.const_mul _).intervalIntegrable _ _) ((cg.const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h3, mul_zero, zero_add]

/-- **The size of the circle**: `log g_θθ` changes with `τ` at the rate `(1 − energy density)/2`. -/
theorem circle_size (smL : ∀ r ∈ late T0, ContDiffAt ℝ 2 lam r) (hlam : LambdaEquations P Q lam (late T0)) {t : ℝ} (ht : T0 < t) (x : ℝ) :
    HasDerivAt (fun s => Real.log (Gowdy.gowdy P Q lam ![s, x, 0, 0] 1 1)) ((1 - Gowdy.density P Q (pt t x)) / 2) t := by
  have e : (fun s => Real.log (Gowdy.gowdy P Q lam ![s, x, 0, 0] 1 1)) = fun s => (s - lam (pt s x)) / 2 := funext fun s => by
    show Real.log (Real.exp ((s - lam (pt s x)) / 2)) = _
    rw [Real.log_exp]
  rw [e, ← (hlam (pt t x) ht).1]
  exact ((hasDerivAt_id t).sub (Gowdy.hasDerivAt_tau ((smL _ (show T0 < t from ht)).differentiableAt (by norm_num)))).div_const 2

end classical

/-! ## 2. The lattice -/

variable {κ : Type*} (T : WaveSystem κ) (L : ℝ) (Z : ℝ → ℕ → ℝ) (ħ : ℝ) (n : ℕ)

/-- **The mean over the circle of the expected energy density** of the lattice at the time `t`: `(2ħ/L) · rate · energyN`, with the rate `ħZ(n+1)/2L` and the coupling
`e^(−2t)/(ħZ)²` of the Gowdy metric. -/
def lamDot (t : ℝ) (q : QN (n + 1)) : ℝ :=
  2 * ħ / L * (ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) * energyN (n + 1) (Real.exp (-2 * t) / (ħ * Z ħ n) ^ 2) q)

/-- The spacing of the lattice. -/
def spacing : ℝ := L / ((n : ℝ) + 1)

/-- The mean over the circle of the expected gradient density: `(1/L) ∑_i a · Z⁻¹ e^(−2t) ⟨(d(z_i, z_{i+1})/a)²⟩`. -/
def gradMean (t : ℝ) (x : HN (n + 1)) : ℝ :=
  1 / L * (spacing L n * ((Z ħ n)⁻¹ * (Real.exp (-2 * t) * ∫ z, (∑ i, (gap i z / spacing L n) ^ 2) * ‖x z‖ ^ 2 ∂muN (n + 1))))

variable {L Z ħ n} (hħ : 0 < ħ) (hZ : 0 < Z ħ n) (hL : 0 < L)

include hħ hZ hL in
/-- The gradient density is the coupling energy, with the lattice's rate. -/
theorem gradMean_eq (t : ℝ) (x : HN (n + 1)) :
    gradMean L Z ħ n t x = 2 * ħ / L * (ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) * (Real.exp (-2 * t) / (ħ * Z ħ n) ^ 2) * meanV x) := by
  have e : ∫ z, (∑ i, (gap i z / spacing L n) ^ 2) * ‖x z‖ ^ 2 ∂muN (n + 1) = (spacing L n ^ 2)⁻¹ * meanV x := by
    rw [meanV, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [coupling, div_pow, ← Finset.sum_div]
    ring
  rw [gradMean, e, spacing]
  field_simp

include hħ hZ hL in
/-- **The normalisation, with the powers of `n` written out**: the momentum density is `ħ∇_i/a`, the difference quotient is `d(z_i, z_{i+1})/a`, and the mean energy density is
`(1/L) ∑_i a (Z ⟨|ħ∇_i/a|²⟩ + Z⁻¹ e^(−2t) ⟨(d/a)²⟩)`. -/
theorem lamDot_eq (t : ℝ) (q : QN (n + 1)) : lamDot L Z ħ n t q =
    1 / L * (spacing L n * (Z ħ n * ((ħ / spacing L n) ^ 2 * ∑ i, (‖(q : GS (n + 1)) (some (i, true))‖ ^ 2 + ‖(q : GS (n + 1)) (some (i, false))‖ ^ 2)))) +
      gradMean L Z ħ n t (embN (n + 1) q) := by
  rw [gradMean_eq hħ hZ hL, lamDot, energyN, spacing, meanV]
  field_simp

variable (L Z ħ n) in
/-- **The lattice's third metric function**, averaged over the circle: defined by the first equation for `λ`, `λ_τ` = the expected energy density, with value `0` at the time `0`. -/
def latLam (q : ℝ → QN (n + 1)) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, lamDot L Z ħ n s (q s)

section flow

variable {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V) {σ : ℝ} {x : HN (n + 1)} (hx : ‖x‖ = 1)
  {q : ℝ → QN (n + 1)} (hq : ∀ τ, embN (n + 1) (q τ) = V τ σ x)
include hħ hZ hL hV hx hq

/-- The mean energy density falls at twice the gradient density. -/
theorem lamDot_deriv (τ : ℝ) : HasDerivAt (fun t => lamDot L Z ħ n t (q t)) (-2 * gradMean L Z ħ n τ (V τ σ x)) τ := by
  have h := (gowdy_first_law T (mul_pos hħ hZ) hL hV hx hq τ).1.const_mul (2 * ħ / L)
  exact h.congr_deriv (by rw [gradMean_eq hħ hZ hL]; ring)

/-- **The lattice's metric function satisfies the law of the classical one**, integrated over the circle and in expectation: `λ_τ` is the energy density and `λ_ττ` is `−2` times the
gradient density. Compare `circle_lambda`, `circle_lambda_law`. -/
theorem lattice_lambda_law (τ : ℝ) : HasDerivAt (latLam L Z ħ n q) (lamDot L Z ħ n τ (q τ)) τ ∧
    HasDerivAt (deriv (latLam L Z ħ n q)) (-2 * gradMean L Z ħ n τ (V τ σ x)) τ := by
  have hc : Continuous fun t => lamDot L Z ħ n t (q t) := continuous_iff_continuousAt.2 fun t => (lamDot_deriv T hħ hZ hL hV hx hq t).continuousAt
  have h : ∀ t, HasDerivAt (latLam L Z ħ n q) (lamDot L Z ħ n t (q t)) t := fun t => (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  refine ⟨h τ, ?_⟩
  rw [funext fun t => (h t).deriv]
  exact lamDot_deriv T hħ hZ hL hV hx hq τ

/-- **The heat is the part of the metric function above that of the lowest states**: `λ_τ` is the zero-point part plus `(2ħ/L)` times the heat, and the excess never falls. -/
theorem heat_lambda (τ : ℝ) :
    HasDerivAt (fun t => latLam L Z ħ n q t - ∫ s in (0 : ℝ)..t, 2 * ħ / L * (ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) * lamN T (n + 1) 0 (Real.exp (-2 * s) / (ħ * Z ħ n) ^ 2)))
      (2 * ħ / L * (ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) * enN T n (Real.exp (-2 * τ) / (ħ * Z ħ n) ^ 2) (q τ))) τ ∧
    0 ≤ 2 * ħ / L * (ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) * enN T n (Real.exp (-2 * τ) / (ħ * Z ħ n) ^ 2) (q τ)) := by
  have hf := fun t => gowdy_first_law T (mul_pos hħ hZ) hL hV hx hq t
  have hc : Continuous fun s => 2 * ħ / L * (ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) * lamN T (n + 1) 0 (Real.exp (-2 * s) / (ħ * Z ħ n) ^ 2)) :=
    continuous_iff_continuousAt.2 fun t => ((hf t).2.1.const_mul (2 * ħ / L)).continuousAt
  have h1 := (lattice_lambda_law T hħ hZ hL hV hx hq τ).1.sub (hc.integral_hasStrictDerivAt 0 τ).hasDerivAt
  refine ⟨h1.congr_deriv ?_, mul_nonneg (by positivity) (hf τ).2.2.2⟩
  rw [lamDot, enN, hq, LinearIsometryEquiv.norm_map, hx]
  ring

/-- **In the direction in which the torus of symmetry grows, `s = −τ`, the lattice's circle grows at the rate `(energy density − 1)/2`**: `log g_θθ = (τ − λ)/2`, as in `circle_size`. -/
theorem circle_expands (s : ℝ) : HasDerivAt (fun s => (-s - latLam L Z ħ n q (-s)) / 2) ((lamDot L Z ħ n (-s) (q (-s)) - 1) / 2) s := by
  have h1 := (lattice_lambda_law T hħ hZ hL hV hx hq (-s)).1
  have h2 := h1.scomp s (hasDerivAt_neg s)
  exact (((hasDerivAt_neg s).sub h2).div_const 2).congr_deriv (by simp; ring)

end flow

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.circle_lambda
#print axioms RH.GravityLaw.RootIILimit.circle_lambda_law
#print axioms RH.GravityLaw.RootIILimit.circle_lambda_wave
#print axioms RH.GravityLaw.RootIILimit.circle_size
#print axioms RH.GravityLaw.RootIILimit.lamDot_eq
#print axioms RH.GravityLaw.RootIILimit.lattice_lambda_law
#print axioms RH.GravityLaw.RootIILimit.heat_lambda
#print axioms RH.GravityLaw.RootIILimit.circle_expands
