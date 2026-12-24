import Vendor.Whole.Dec24.GravityLaw.Gowdy.Solution
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The energy of the circle of points

* `energy P Q ℓ τ = ½ ∫_0^ℓ (P_τ² + e^(−2τ) P_θ² + e^(2P)(Q_τ² + e^(−2τ) Q_θ²)) dθ`.
* `hasDerivAt_energy`: its `τ`-derivative is `−∫_0^ℓ e^(−2τ)(P_θ² + e^(2P) Q_θ²) dθ`; `energy_antitone`.
* `energy_tendsto`: as `τ → ∞` it tends to `½ ∫_0^ℓ v(θ)² dθ`, with `v(θ)` the asymptotic velocities.

On the proof path: the energy of the coupled points ends as the sum of the free energies of the single points.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Gowdy

open RH.GravityLaw RH.GravityLaw.Calculus
open scoped BigOperators Topology
open Filter Set MeasureTheory

/-! ## 1. For the first-order system -/

section Sys

variable {T0 ℓ : ℝ} {a1 a2 b1 b2 : Coord 2 → ℝ}

theorem continuous_theta {F : Coord 2 → ℝ} {t : ℝ} (hc : ∀ x, ContinuousAt F (pt t x)) : Continuous fun x => F (pt t x) := by
  have hpt : Continuous fun x => pt t x :=
    continuous_pi fun i => by fin_cases i <;> [exact continuous_const; exact continuous_id]
  exact continuous_iff_continuousAt.2 fun x => (hc x).comp hpt.continuousAt

theorem NullSys.contDiff_nsq (h : NullSys T0 ℓ a1 a2 b1 b2) (r : Coord 2) (hr : T0 < r 0) :
    ContDiffAt ℝ 2 (nsq a1 a2) r ∧ ContDiffAt ℝ 2 (nsq b1 b2) r :=
  ⟨((h.sa1 r hr).mul (h.sa1 r hr)).add ((h.sa2 r hr).mul (h.sa2 r hr)),
    ((h.sb1 r hr).mul (h.sb1 r hr)).add ((h.sb2 r hr).mul (h.sb2 r hr))⟩

/-- `∂_τ(|a|² + |b|²) = e^(−τ) ∂_θ(|a|² − |b|²) − |a − b|²`. -/
theorem NullSys.density_tau (h : NullSys T0 ℓ a1 a2 b1 b2) {r : Coord 2} (hr : T0 < r 0) :
    coordPartial 0 (nsq a1 a2) r + coordPartial 0 (nsq b1 b2) r =
      Real.exp (-r 0) * (coordPartial 1 (nsq a1 a2) r - coordPartial 1 (nsq b1 b2) r) - gap a1 a2 b1 b2 r := by
  have e1 := h.Dm_A hr
  have e2 : Dp (nsq b1 b2) r = -nsq b1 b2 r + (a1 r * b1 r + a2 r * b2 r) := by
    rw [Dp_nsq (h.db1 hr) (h.db2 hr), h.eb1 r hr, h.eb2 r hr]; unfold nsq; ring
  simp only [Dm, Dp] at e1 e2
  have e3 : gap a1 a2 b1 b2 r = nsq a1 a2 r + nsq b1 b2 r - 2 * (a1 r * b1 r + a2 r * b2 r) := by
    simp only [gap, nsq]; ring
  rw [e3]; linear_combination e1 + e2

theorem NullSys.hasDerivAt_total (h : NullSys T0 ℓ a1 a2 b1 b2) {t : ℝ} (ht : T0 < t) :
    HasDerivAt (fun s => ∫ x in (0 : ℝ)..ℓ, (nsq a1 a2 (pt s x) + nsq b1 b2 (pt s x)))
      (-∫ x in (0 : ℝ)..ℓ, gap a1 a2 b1 b2 (pt t x)) t := by
  set T1 := (T0 + t) / 2 with hT1
  have hT : T0 < T1 := by rw [hT1]; linarith
  have hTt : T1 < t := by rw [hT1]; linarith
  obtain ⟨C, g⟩ := h.exists_good hT
  have cA : ∀ s, T0 < s → ∀ x, ContinuousAt (nsq a1 a2) (pt s x) := fun s hs x => (h.diffA _ hs).continuousAt
  have cB : ∀ s, T0 < s → ∀ x, ContinuousAt (nsq b1 b2) (pt s x) := fun s hs x => (h.diffB _ hs).continuousAt
  have cd : ∀ s, T0 < s → ∀ x i, ContinuousAt (coordPartial i (nsq a1 a2)) (pt s x) ∧
      ContinuousAt (coordPartial i (nsq b1 b2)) (pt s x) := fun s hs x i =>
    ⟨(differentiableAt_coordPartial (h.contDiff_nsq _ hs).1 i).continuousAt,
      (differentiableAt_coordPartial (h.contDiff_nsq _ hs).2 i).continuousAt⟩
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := ℓ)
    (F := fun s x => nsq a1 a2 (pt s x) + nsq b1 b2 (pt s x))
    (F' := fun s x => coordPartial 0 (nsq a1 a2) (pt s x) + coordPartial 0 (nsq b1 b2) (pt s x))
    (x₀ := t) (s := Ioi T1) (bound := fun _ => 4 * C ^ 2 + 4 * C ^ 2) (Ioi_mem_nhds hTt)
    (by
      filter_upwards [lt_mem_nhds ht] with s hs
      exact ((continuous_theta (cA s hs)).add (continuous_theta (cB s hs))).aestronglyMeasurable)
    (((continuous_theta (cA t ht)).add (continuous_theta (cB t ht))).intervalIntegrable _ _)
    ((continuous_theta fun x => (cd t ht x 0).1).add (continuous_theta fun x => (cd t ht x 0).2)).aestronglyMeasurable
    (Eventually.of_forall fun x _ s hs => by
      have hs' : T1 ≤ s := le_of_lt hs
      have b1 := g.bA hT h s hs' x
      have b2 := g.bB hT h s hs' x
      have half : ∀ F : Coord 2 → ℝ, ∀ D : ℝ, |Dp F (pt s x)| ≤ D → |Dm F (pt s x)| ≤ D →
          |coordPartial 0 F (pt s x)| ≤ D := fun F D h1 h2 => by
        rw [coordPartial_zero_eq]
        rw [abs_le] at h1 h2 ⊢
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      exact (abs_add_le _ _).trans (add_le_add (half _ _ b1.2.1 b1.2.2) (half _ _ b2.2.1 b2.2.2)))
    (continuous_const.intervalIntegrable _ _)
    (Eventually.of_forall fun x _ s hs => by
      have hs' : T0 < s := hT.trans hs
      exact (hasDerivAt_tau (h.diffA (pt s x) hs')).fun_add (hasDerivAt_tau (h.diffB (pt s x) hs')))
  refine key.2.congr_deriv ?_
  have cG : Continuous fun x => gap a1 a2 b1 b2 (pt t x) :=
    continuous_theta fun x => (h.diffG (pt t x) ht).continuousAt
  have cX : Continuous fun x => coordPartial 1 (nsq a1 a2) (pt t x) - coordPartial 1 (nsq b1 b2) (pt t x) :=
    (continuous_theta fun x => (cd t ht x 1).1).sub (continuous_theta fun x => (cd t ht x 1).2)
  have hflux : ∫ x in (0 : ℝ)..ℓ, (coordPartial 1 (nsq a1 a2) (pt t x) - coordPartial 1 (nsq b1 b2) (pt t x)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => nsq a1 a2 (pt t x) - nsq b1 b2 (pt t x))
      (fun x _ => (hasDerivAt_theta (h.diffA (pt t x) ht)).fun_sub (hasDerivAt_theta (h.diffB (pt t x) ht)))
      (cX.intervalIntegrable _ _)]
    have p1 := h.pa1 t 0 ht
    have p2 := h.pa2 t 0 ht
    have p3 := h.pb1 t 0 ht
    have p4 := h.pb2 t 0 ht
    rw [zero_add] at p1 p2 p3 p4
    simp only [nsq, p1, p2, p3, p4, sub_self]
  have e : ∀ x, coordPartial 0 (nsq a1 a2) (pt t x) + coordPartial 0 (nsq b1 b2) (pt t x) =
      Real.exp (-t) * (coordPartial 1 (nsq a1 a2) (pt t x) - coordPartial 1 (nsq b1 b2) (pt t x)) -
        gap a1 a2 b1 b2 (pt t x) := fun x => h.density_tau (r := pt t x) ht
  simp only [e]
  rw [intervalIntegral.integral_sub ((cX.const_mul _).intervalIntegrable _ _) (cG.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hflux, mul_zero, zero_sub]

end Sys

/-! ## 2. For a Gowdy solution -/

variable {P Q : Coord 2 → ℝ} {T0 ℓ : ℝ}

/-- The wave-map energy of the circle at time `τ`. -/
def energy (P Q : Coord 2 → ℝ) (ℓ t : ℝ) : ℝ := 1 / 2 * ∫ x in (0 : ℝ)..ℓ, density P Q (pt t x)

/-- The part of the density that carries `θ`-derivatives: `e^(−2τ)(P_θ² + e^(2P) Q_θ²)`. -/
def gradient (P Q : Coord 2 → ℝ) (r : Coord 2) : ℝ :=
  Real.exp (-2 * r 0) * (coordPartial 1 P r ^ 2 + Real.exp (2 * P r) * coordPartial 1 Q r ^ 2)

theorem gradient_nonneg (P Q : Coord 2 → ℝ) (r : Coord 2) : 0 ≤ gradient P Q r := by unfold gradient; positivity

theorem density_eq_nsq (P Q : Coord 2 → ℝ) (r : Coord 2) :
    density P Q r = 1 / 2 * (nsq (Dp P) (velp P Q) r + nsq (Dm P) (velm P Q) r) := by
  simp only [density, nsq, velp, velm, Dp, Dm, exp_two, exp_neg_two]; ring

theorem gradient_eq_gap (P Q : Coord 2 → ℝ) (r : Coord 2) :
    gradient P Q r = 1 / 4 * gap (Dp P) (velp P Q) (Dm P) (velm P Q) r := by
  simp only [gradient, gap, nsq, velp, velm, Dp, Dm, exp_two, exp_neg_two]; ring

/-- **The energy law.** `dE/dτ = −∫_0^ℓ e^(−2τ)(P_θ² + e^(2P) Q_θ²) dθ`. -/
theorem hasDerivAt_energy (h : IsGowdySolution P Q T0 ℓ) {t : ℝ} (ht : T0 < t) :
    HasDerivAt (energy P Q ℓ) (-∫ x in (0 : ℝ)..ℓ, gradient P Q (pt t x)) t := by
  have k := (h.nullSys.hasDerivAt_total ht).const_mul (1 / 4)
  have e1 : energy P Q ℓ = fun s => 1 / 4 * ∫ x in (0 : ℝ)..ℓ,
      (nsq (Dp P) (velp P Q) (pt s x) + nsq (Dm P) (velm P Q) (pt s x)) := by
    funext s
    simp only [energy, density_eq_nsq, intervalIntegral.integral_const_mul]; ring
  rw [e1]
  refine k.congr_deriv ?_
  simp only [gradient_eq_gap, intervalIntegral.integral_const_mul]; ring

/-- **The energy does not increase toward the singularity.** -/
theorem energy_antitone (h : IsGowdySolution P Q T0 ℓ) : AntitoneOn (energy P Q ℓ) (Ioi T0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi _) (fun s hs => (hasDerivAt_energy h hs).continuousAt.continuousWithinAt)
    (fun s hs => (hasDerivAt_energy h (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
  rw [(hasDerivAt_energy h (interior_subset hs)).deriv, neg_nonpos]
  exact intervalIntegral.integral_nonneg h.pos.le fun x _ => gradient_nonneg _ _ _

/-- **The energy decouples.** There is a function `v` on the circle, the asymptotic velocity at each point, with
`E(τ) → ½ ∫_0^ℓ v(θ)² dθ` as `τ → ∞`. -/
theorem energy_tendsto (h : IsGowdySolution P Q T0 ℓ) :
    ∃ v : ℝ → ℝ, (∀ θ, FreeLimit P Q (v θ) (coneF θ)) ∧
      Tendsto (energy P Q ℓ) atTop (𝓝 (1 / 2 * ∫ x in (0 : ℝ)..ℓ, v x ^ 2)) := by
  choose v hv using fun θ => cone_asymptotic_velocity h θ
  refine ⟨v, hv, ?_⟩
  have hs := h.nullSys
  have hT : T0 < T0 + 1 := by linarith
  obtain ⟨C, g⟩ := hs.exists_good hT
  refine Tendsto.const_mul (1 / 2) ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 4 * C ^ 2) ?_ ?_
    (continuous_const.intervalIntegrable _ _) ?_
  · filter_upwards [eventually_gt_atTop T0] with t ht
    have c1 := continuous_theta fun x => (hs.diffA (pt t x) ht).continuousAt
    have c2 := continuous_theta fun x => (hs.diffB (pt t x) ht).continuousAt
    simp only [density_eq_nsq]
    exact ((c1.add c2).const_mul (1 / 2)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (T0 + 1)] with t ht
    refine Eventually.of_forall fun x _ => ?_
    have b1 := abs_le.1 (g.bA hT hs t ht x).1
    have b2 := abs_le.1 (g.bB hT hs t ht x).1
    rw [density_eq_nsq, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
  · refine Eventually.of_forall fun x _ => ?_
    have c := tendsto_center x
    have f := hv x
    have := ((f.velP.pow 2).add (f.gradP.pow 2)).add ((f.velQ.pow 2).add (f.gradQ.pow 2))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at this
    refine (this.comp c).congr fun t => ?_
    simp only [Function.comp, density, exp_two, exp_neg_two]; ring

end RH.GravityLaw.Gowdy
