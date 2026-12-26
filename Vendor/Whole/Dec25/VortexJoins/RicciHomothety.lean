import Vendor.Whole.Dec24.GravityLaw.TwoDim
import Vendor.Whole.Dec24.GravityLaw.Gowdy.WaveMap
import Vendor.Whole.Dec24.GravityLaw.Gowdy.Homogeneous
import Vendor.Whole.Dec24.GravityLaw.KerrVacuum
import Vendor.Whole.Nov21.WidenRicci.WidenRicci

/-!
# Einstein metrics under the Ricci flow: the target of gravity expands, and the field equations do not see it

`IsRicciFlow G I U` is the equation `∂_t g = −2 Ric(g)` for a family of metric fields, in the tree's own `MetricField` and
`ricci` (`GravityLaw/Defs.lean`). In the tree "Ricci flow" was until now a step on a graph (`RicciBrandt`, `RicciHorth`) or
a linear function of one number (ym_gap's `flow`, `RH.WidenRicci.ricciTime`); none of those is this equation.

**What is proved here.**

* `isRicciFlow_of_isEinstein`: if `Ric = λ g` on `U`, then `(1 − 2λt) g` solves the flow at every time with `1 − 2λt ≠ 0`.
  `isRicciFlow_smul_iff`: among the rescalings `c(t) g` with `c ≠ 0` the solutions are those with `c' = −2λ`. This compares
  rescalings only; uniqueness of the flow among all metrics is not claimed. `not_isRicciFlow_at_zero`: at the time where the
  factor vanishes the equation fails, so the restriction on the times is needed.
* `isRicciFlow_const_iff`: a metric stands still exactly when it is Ricci-flat.
* `gowdyTarget_ricciFlow`, `gowdyTarget_posDef_iff`: `dP² + e^{2P} dQ²` flows as `(1 + 2t)` times itself, and is positive
  definite exactly for `t > −1/2`. The equation alone does not start the flow there: it holds for `t < −1/2` too, for a
  negative definite field.
* `smul_halfPlane`, `halfPlane_ricciFlow`, `tile_area_flow`, `exists_waves_of_flow`: the billiard's half-plane at time `t` is
  the half-plane of curvature `−1/(1 + 2t)`, its tile has area `(1 + 2t)π/6`, and the Hecke waves keep their shapes while each
  eigenvalue is divided by `1 + 2t`. These make theorems about a metric out of the docstrings of `ricciTime` and `ricciEigen`.
* **`fieldEquations_iff_flowed_target`**: the classical Gowdy field equations are the wave-map equation into the target at
  every flow time `t ≠ −1/2`, the same equations each time. The expansion of the target is invisible to these two wave equations, and only to them: the equations for `λ` have
  sources quadratic in the target metric, which scale by `1 + 2t`, so classical gravity does see the size of the target
  (`kasner_lambda_scaled`, `RicciLambda.lean`, the independent checker's lemma: Kasner's `P = vτ` with `λ` driven by the scaled
  target is a vacuum only if `t = 0` or `v = 0`). The equivalence holds for any target and any nonzero constant factor
  (`isWaveMap_smul_target_iff`); `1 + 2t` is only a label in it.
* `gowdy_fixed_iff`, `kasner_fixed`, `kerr_fixed`: the four-dimensional Gowdy metric stands still exactly when it solves the
  field equations; Kasner's and Kerr's metrics stand still.

The contracting side, the unit three-sphere, is in `RoundThree.lean` beside this file.

**Used by name.** `ricci_smul`, `christoffel_smul`, `inverseMetric_smul` (`GravityLaw/Calculus/Curvature.lean`);
`isEinstein_gowdyTarget`, `isEinstein_halfPlane`, `halfPlane_apply` (`TwoDim/HalfPlane.lean`); `metricArea_tile_kappa`
(`TwoDim/Area.lean`); `exists_waves_of_metric` (`TwoDim/BilliardWave.lean`); `isWaveMap_gowdyTarget_iff`
(`Gowdy/WaveMap.lean`); `gowdy_isVacuum_iff` (`Gowdy/Ricci.lean`); `kasner_isVacuum` (`Gowdy/Homogeneous.lean`);
`kerr_isVacuum` (`KerrVacuum/Vacuum.lean`); `ricciEigen` (`Nov21/WidenRicci/WidenRicci.lean`).

**How thin it is.** Section 1 is a few lines on top of `ricci_smul`: the Ricci tensor does not see a constant factor, so the
flow is one linear equation for that factor. `isWaveMap_smul_target_iff` is as short: the tension uses only the target's
Christoffel symbols. The content is in the theorems used, `isEinstein_gowdyTarget` above all. New are the definition of the
flow and the joins.

**What it does not say.**

* Nothing in the tree ties the gravity lattice's `Z`, `ħ` or `n` to this flow. That the running of that lattice's coupling is
  the Ricci flow of the target is not proved, and Friedan's theorem on sigma models is not in Lean.
* The four-dimensional Gowdy metric, when it solves Einstein's equations, is itself Ricci-flat and does not move. Only the
  target expands. The growth of the Gowdy circle in time (`Dec25/RootIILimit/FlipMetric.lean`) is Einstein's equation for `λ`,
  another expansion.
* On the gauge side, forward flow time is toward the **coarser** lattice; toward the finer one the metric grows. In ym_gap
  (`YMGap/RicciFlow.lean`, Lean 4.32, not importable at this pin and not ported) `hatBeta_coarse` says that one block step of
  the leading term `hatBeta` is exactly the linear flow `β₀ − 2ρt`, and `transfer_ricci` that a history's coupling follows it up
  to the drift of the stage, not that it equals it. There the Ricci form of a general group is Milnor's formula taken as a
  definition; that it is the Ricci tensor of the bi-invariant metric is not in Lean.
-/

set_option autoImplicit false

noncomputable section

namespace RH.VortexJoins

open RH.GravityLaw RH.GravityLaw.Calculus
open RH.GravityLaw.TwoDim (gowdyTarget isEinstein_gowdyTarget halfPlane halfPlane_apply upperHalf metricArea
  metricArea_tile_kappa toCoord cpt exists_waves_of_metric)
open RH.GravityLaw.Gowdy (tension IsWaveMap isWaveMap_gowdyTarget_iff source pqMap base base3 FieldEquations
  LambdaEquations gowdy gowdy_isVacuum_iff kasner_isVacuum)
open RH.BilliardBound (tile HeckeWave)
open scoped BigOperators Matrix

variable {m n : ℕ}

/-! ## 1. The flow, and Einstein metrics under it -/

/-- The Ricci flow `∂_t g = −2 Ric(g)` of a family of metric fields, at the times in `I` and the points of `U`. -/
def IsRicciFlow (G : ℝ → MetricField n) (I : Set ℝ) (U : Set (Coord n)) : Prop :=
  ∀ t ∈ I, ∀ p ∈ U, ∀ k j, HasDerivAt (fun s => G s p k j) (-2 * ricci (G t) k j p) t

/-- The metric `(1 − 2λt) g`. -/
def homothety (g : MetricField n) (lam t : ℝ) : MetricField n := (1 - 2 * lam * t) • g

/-- The rescaled metric `c g` of an Einstein metric is Einstein with constant `λ/c`. -/
theorem isEinstein_smul {g : MetricField n} {lam c : ℝ} {U : Set (Coord n)} (hc : c ≠ 0) (h : IsEinstein g lam U) :
    IsEinstein (c • g) (lam / c) U := by
  intro p hp k j
  rw [ricci_smul hc, h p hp k j]
  simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp

/-- **Rescalings of an Einstein metric that solve the flow**: `c(t) g` does so exactly when `c' = −2λ`. -/
theorem isRicciFlow_smul_iff {g : MetricField n} {lam : ℝ} {U : Set (Coord n)} (h : IsEinstein g lam U)
    (hne : ∃ p ∈ U, ∃ k j, g p k j ≠ 0) {c : ℝ → ℝ} {I : Set ℝ} (hc : ∀ t ∈ I, c t ≠ 0) :
    IsRicciFlow (fun t => c t • g) I U ↔ ∀ t ∈ I, HasDerivAt c (-2 * lam) t := by
  constructor
  · intro H t ht
    obtain ⟨p, hp, k, j, ha⟩ := hne
    have h1 := H t ht p hp k j
    rw [ricci_smul (hc t ht), h p hp k j] at h1
    have h2 := h1.mul_const (g p k j)⁻¹
    refine (h2.congr_deriv (by field_simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    field_simp
  · intro H t ht p hp k j
    show HasDerivAt (fun s => c s * g p k j) (-2 * ricci (c t • g) k j p) t
    rw [ricci_smul (hc t ht), h p hp k j]
    exact ((H t ht).mul_const (g p k j)).congr_deriv (by ring)

theorem hasDerivAt_factor (lam t : ℝ) : HasDerivAt (fun s : ℝ => 1 - 2 * lam * s) (-2 * lam) t :=
  (((hasDerivAt_id' t).const_mul (2 * lam)).const_sub 1).congr_deriv (by ring)

/-- **An Einstein metric, `Ric = λ g`, flows by homothety**: `(1 − 2λt) g`, at the times where the factor is not zero. -/
theorem isRicciFlow_of_isEinstein {g : MetricField n} {lam : ℝ} {U : Set (Coord n)} (h : IsEinstein g lam U) :
    IsRicciFlow (homothety g lam) {t | 1 - 2 * lam * t ≠ 0} U := by
  intro t ht p hp k j
  show HasDerivAt (fun s => (1 - 2 * lam * s) * g p k j) (-2 * ricci ((1 - 2 * lam * t) • g) k j p) t
  rw [ricci_smul ht, h p hp k j]
  exact ((hasDerivAt_factor lam t).mul_const (g p k j)).congr_deriv (by ring)

/-- The Ricci tensor of the zero field is zero (by the convention that the inverse of a singular matrix is zero). -/
theorem ricci_zero (k j : Fin n) (p : Coord n) : ricci (0 : MetricField n) k j p = 0 := by
  have h : ∀ a b c : Fin n, christoffel (0 : MetricField n) a b c = fun _ => 0 := by
    intro a b c
    funext q
    simp [christoffel]
  simp [ricci, riemann, h]

/-- **The restriction on the times is needed**: at the time where the factor vanishes the equation fails, if `λ ≠ 0` and `g`
is not zero on `U`. -/
theorem not_isRicciFlow_at_zero {g : MetricField n} {lam : ℝ} {U : Set (Coord n)} (hlam : lam ≠ 0)
    (hne : ∃ p ∈ U, ∃ k j, g p k j ≠ 0) {t : ℝ} (ht : 1 - 2 * lam * t = 0) :
    ¬ IsRicciFlow (homothety g lam) {t} U := by
  intro H
  obtain ⟨p, hp, k, j, ha⟩ := hne
  have h1 : HasDerivAt (fun s => (1 - 2 * lam * s) * g p k j) (-2 * ricci ((1 - 2 * lam * t) • g) k j p) t :=
    H t rfl p hp k j
  rw [ht, zero_smul, ricci_zero] at h1
  have h2 := h1.unique ((hasDerivAt_factor lam t).mul_const (g p k j))
  simp [hlam, ha] at h2

/-- **A metric stands still under the flow exactly when it is a vacuum metric.** -/
theorem isRicciFlow_const_iff {g : MetricField n} {I : Set ℝ} {U : Set (Coord n)} (hI : I.Nonempty) :
    IsRicciFlow (fun _ => g) I U ↔ IsVacuum g U := by
  constructor
  · intro H p hp k j
    obtain ⟨t, ht⟩ := hI
    have := (H t ht p hp k j).unique (hasDerivAt_const t (g p k j))
    linarith
  · intro H t _ p hp k j
    rw [H p hp k j, mul_zero]
    exact hasDerivAt_const t (g p k j)

/-! ## 2. The target of the Gowdy wave map expands -/

/-- **The Gowdy target `dP² + e^{2P} dQ²` under the Ricci flow is `(1 + 2t)(dP² + e^{2P} dQ²)`.** -/
theorem gowdyTarget_ricciFlow :
    IsRicciFlow (fun t => (1 + 2 * t) • gowdyTarget) {t | t ≠ -1 / 2} Set.univ := by
  have h := isRicciFlow_of_isEinstein isEinstein_gowdyTarget
  have e : homothety gowdyTarget (-1) = fun t => (1 + 2 * t) • gowdyTarget := by
    funext t
    unfold homothety
    congr 1
    ring
  rw [e] at h
  exact fun t ht => h t fun h0 => ht (by linarith)

theorem posDef_gowdyTarget (p : Coord 2) : (gowdyTarget p).PosDef := by
  refine Matrix.PosDef.diagonal fun i => ?_
  fin_cases i
  · exact one_pos
  · exact Real.exp_pos _

/-- `(1 + 2t)` times the Gowdy target is positive definite exactly for `t > −1/2`. -/
theorem gowdyTarget_posDef_iff (t : ℝ) (p : Coord 2) : ((1 + 2 * t) • gowdyTarget p).PosDef ↔ -1 / 2 < t := by
  constructor
  · intro h
    have h1 := h.diag_pos (i := 0)
    simp [gowdyTarget] at h1
    linarith
  · intro h
    exact (posDef_gowdyTarget p).smul (by linarith)

/-- At flow time `t` the target is Einstein with constant `−1/(1 + 2t)`. -/
theorem isEinstein_gowdyTarget_flow {t : ℝ} (ht : t ≠ -1 / 2) :
    IsEinstein ((1 + 2 * t) • gowdyTarget) (-1 / (1 + 2 * t)) Set.univ :=
  isEinstein_smul (fun h0 => ht (by linarith)) isEinstein_gowdyTarget

/-- The flowed half-plane is the half-plane of curvature `−1/(1 + 2t)`. -/
theorem smul_halfPlane (t : ℝ) : (1 + 2 * t) • halfPlane 1 = halfPlane (1 + 2 * t)⁻¹ := by
  funext p
  ext i j
  simp only [Pi.smul_apply, Matrix.smul_apply, halfPlane_apply, smul_eq_mul]
  split_ifs
  · rw [one_mul, one_div, one_div, mul_inv, inv_inv]
  · simp

/-- The half-plane metric of the billiard under the flow, on `{y > 0}`. -/
theorem halfPlane_ricciFlow :
    IsRicciFlow (fun t => (1 + 2 * t) • halfPlane 1) {t | t ≠ -1 / 2} upperHalf := by
  have h := isRicciFlow_of_isEinstein (RH.GravityLaw.TwoDim.isEinstein_halfPlane one_pos)
  have e : homothety (halfPlane 1) (-1) = fun t => (1 + 2 * t) • halfPlane 1 := by
    funext t
    unfold homothety
    congr 1
    ring
  rw [e] at h
  exact fun t ht => h t fun h0 => ht (by linarith)

/-- **The area of the billiard's tile grows as `(1 + 2t) π/6`.** -/
theorem tile_area_flow {t : ℝ} (ht : -1 / 2 < t) :
    metricArea ((1 + 2 * t) • halfPlane 1) (toCoord '' tile) = ENNReal.ofReal ((1 + 2 * t) * (Real.pi / 6)) := by
  have h : 0 < 1 + 2 * t := by linarith
  rw [smul_halfPlane, metricArea_tile_kappa (inv_pos.2 h), div_inv_eq_mul, mul_comm]

/-! ## 3. What the flow changes and what it does not -/

/-- A constant factor `c` divides the wave operator by `c`. -/
theorem waveOpC_smul {c : ℝ} (hc : c ≠ 0) (g : MetricField n) (Φ : Coord n → ℂ) (p : Coord n) :
    waveOpC (c • g) Φ p = ((c⁻¹ : ℝ) : ℂ) * waveOpC g Φ p := by
  simp only [waveOpC, christoffel_smul hc, inverseMetric_smul hc, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Finset.mul_sum, mul_assoc]

/-- **The flow divides the billiard's eigenvalues by `1 + 2t`** (`RH.WidenRicci.ricciEigen`): the odd Hecke waves of
`exists_waves_of_metric`, the same functions at every time, solve `□ψ = −(¼ + (Im s)²)/(1 + 2t) · ψ` in the flowed metric. -/
theorem exists_waves_of_flow : ∃ (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ),
    (∀ j, HeckeWave (ψ j) (s j) (lam j)) ∧
    (∀ i j, i ≠ j → ∫ z in tile, (starRingEnd ℂ) (ψ i z) * ψ j z = 0) ∧
    ∀ t : ℝ, t ≠ -1 / 2 → ∀ j, ∀ p ∈ upperHalf,
      waveOpC ((1 + 2 * t) • halfPlane 1) (fun q => ψ j (cpt q)) p =
        -((RH.WidenRicci.ricciEigen t (1 / 4 + (s j).im ^ 2) : ℝ) : ℂ) * ψ j (cpt p) := by
  obtain ⟨ψ, s, lam, h1, h2, h3⟩ := exists_waves_of_metric
  refine ⟨ψ, s, lam, h1, h2, fun t ht j p hp => ?_⟩
  rw [waveOpC_smul (fun h0 => ht (by linarith)), h3 j p hp, RH.WidenRicci.ricciEigen]
  push_cast
  ring

/-- A constant factor on the target does not change the tension of a map. -/
theorem tension_smul_target {c : ℝ} (hc : c ≠ 0) (h : MetricField m) (g : MetricField n) (u : Coord m → Coord n)
    (a : Fin n) (p : Coord m) : tension h (c • g) u a p = tension h g u a p := by
  simp only [tension, christoffel_smul hc]

/-- A map is a wave map into `c g` exactly when it is one into `g`. -/
theorem isWaveMap_smul_target_iff {c : ℝ} (hc : c ≠ 0) (h : MetricField m) (g : MetricField n)
    (u : Coord m → Coord n) (U : Set (Coord m)) : IsWaveMap h (c • g) u U ↔ IsWaveMap h g u U := by
  simp only [IsWaveMap, tension_smul_target hc]

/-- **The classical Gowdy field equations are the same at every flow time**: at each `t ≠ −1/2` they are the wave-map
equation into the flowed target `(1 + 2t)(dP² + e^{2P} dQ²)`. -/
theorem fieldEquations_iff_flowed_target {P Q : Coord 2 → ℝ} {V : Set (Coord 2)}
    (hP : ∀ r ∈ V, ContDiffAt ℝ 2 P r) (hQ : ∀ r ∈ V, ContDiffAt ℝ 2 Q r) {t : ℝ} (ht : t ≠ -1 / 2) :
    IsWaveMap source ((1 + 2 * t) • gowdyTarget) (pqMap P Q) (base3 ⁻¹' V) ↔ FieldEquations P Q V := by
  rw [isWaveMap_smul_target_iff (fun h0 => ht (by linarith)), isWaveMap_gowdyTarget_iff hP hQ]

/-! ## 4. The four-dimensional vacuum metrics stand still -/

/-- **The four-dimensional Gowdy metric stands still under the flow exactly when it solves the field equations and the equations for `λ`.**
The theorem says nothing about the target. -/
theorem gowdy_fixed_iff {P Q lam : Coord 2 → ℝ} {V : Set (Coord 2)} (hV : IsOpen V)
    (hP : ∀ r ∈ V, ContDiffAt ℝ 2 P r) (hQ : ∀ r ∈ V, ContDiffAt ℝ 2 Q r) (hL : ∀ r ∈ V, ContDiffAt ℝ 2 lam r) :
    IsRicciFlow (fun _ => gowdy P Q lam) Set.univ (base ⁻¹' V) ↔
      FieldEquations P Q V ∧ LambdaEquations P Q lam V := by
  rw [isRicciFlow_const_iff Set.univ_nonempty, gowdy_isVacuum_iff hV hP hQ hL]

theorem kasner_fixed (v : ℝ) :
    IsRicciFlow (fun _ => gowdy (fun r => v * r 0) (fun _ => 0) (fun r => v ^ 2 * r 0)) Set.univ Set.univ :=
  (isRicciFlow_const_iff Set.univ_nonempty).2 (kasner_isVacuum v)

open RH.GravityLaw.KerrVacuum in
theorem kerr_fixed (M a : ℝ) : IsRicciFlow (fun _ => kerrCos M a) Set.univ (ansatzDomain a (kerrH M)) :=
  (isRicciFlow_const_iff Set.univ_nonempty).2 (kerr_isVacuum M a)

end RH.VortexJoins

#print axioms RH.VortexJoins.isEinstein_smul
#print axioms RH.VortexJoins.isRicciFlow_smul_iff
#print axioms RH.VortexJoins.isRicciFlow_of_isEinstein
#print axioms RH.VortexJoins.not_isRicciFlow_at_zero
#print axioms RH.VortexJoins.isRicciFlow_const_iff
#print axioms RH.VortexJoins.gowdyTarget_ricciFlow
#print axioms RH.VortexJoins.gowdyTarget_posDef_iff
#print axioms RH.VortexJoins.isEinstein_gowdyTarget_flow
#print axioms RH.VortexJoins.smul_halfPlane
#print axioms RH.VortexJoins.halfPlane_ricciFlow
#print axioms RH.VortexJoins.tile_area_flow
#print axioms RH.VortexJoins.waveOpC_smul
#print axioms RH.VortexJoins.exists_waves_of_flow
#print axioms RH.VortexJoins.isWaveMap_smul_target_iff
#print axioms RH.VortexJoins.fieldEquations_iff_flowed_target
#print axioms RH.VortexJoins.gowdy_fixed_iff
#print axioms RH.VortexJoins.kasner_fixed
#print axioms RH.VortexJoins.kerr_fixed
