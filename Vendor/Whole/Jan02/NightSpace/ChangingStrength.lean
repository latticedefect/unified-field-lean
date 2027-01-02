import Vendor.Whole.Dec24.GravityLaw.Identities.Bianchi
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# A strength that changes from place to place

**In plain words.** Suppose matter that is kept pulls with a strength `Ω` that is not the same everywhere. Is it still kept? The tree has the case of a constant (`RH.OneConstant.covDiv_smul`, `RH.MatterFalls.weigh_alike`). Here `Ω` may change. What is gained is the slope of `Ω` read by the matter. If the matter fills every direction, the strength must be constant. Light fills one direction only, and its strength may change across the rays but not along them.

* **`weight_div`**: `∇·(Ω T) = Ω ∇·T + T(∂Ω)`.
* **`full_iff`**: `T` kept and not degenerate at the place: `Ω T` is kept there exactly when `Ω` has no slope there.
* **`metric_iff`**: for `T = g`: a cosmological term is kept exactly when it has no slope.
* **`ray_iff`**: for a stream of light or of dust, `T = k k`, kept and not zero: exactly when `Ω` does not change along `k`.

**What it teaches.** How much a strength may change is read from the rank of the matter it multiplies. One stream leaves `n − 1` directions free; matter that presses in every direction leaves none.

**What it is not.** `Ω` is a given function with no law of its own; a field that carries energy is not here. The result is classical.

**Triviality check.** `weight_div` is the product rule. `full_iff` uses that both the metric and the stress can be undone; `ray_iff` fails without `k ≠ 0`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightSpace.ChangingStrength

open scoped BigOperators Topology Matrix
open Filter RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Covariance RH.GravityLaw.Identities

variable {n : ℕ} {g T : MetricField n} {Ω : Coord n → ℝ} {p : Coord n} {V : Set (Coord n)}

/-- The slope of `Ω`, index up. -/
def climb (g : MetricField n) (Ω : Coord n → ℝ) (p : Coord n) (k : Fin n) : ℝ := ∑ i, coordPartial i Ω p * inverseMetric g p i k

/-- **What matter gains when its strength changes.** -/
theorem weight_div (hΩ : DifferentiableAt ℝ Ω p) (hT : DiffM T p) (j : Fin n) :
    covDiv g (fun q => Ω q • T q) j p = Ω p * covDiv g T j p + ∑ k, climb g Ω p k * T p k j := by
  have c : ∀ i k, covDeriv g (fun q => Ω q • T q) i k j p = Ω p * covDeriv g T i k j p + coordPartial i Ω p * T p k j := fun i k => by
    have s1 : ∑ s, christoffel g s i k p * (Ω p • T p) s j = Ω p * ∑ s, christoffel g s i k p * T p s j := by
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have s2 : ∑ s, christoffel g s i j p * (Ω p • T p) k s = Ω p * ∑ s, christoffel g s i j p * T p k s := by
      simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [covDeriv, covDeriv, s1, s2, show (fun q => (Ω q • T q) k j) = fun q => Ω q * T q k j from rfl, coordPartial_mul hΩ (hT k j)]
    ring
  have r : ∑ k, climb g Ω p k * T p k j = ∑ i, ∑ k, inverseMetric g p i k * (coordPartial i Ω p * T p k j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [climb, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [r, covDiv, covDiv, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [c]; ring

/-- The slope with the index up is zero exactly when the slope is. -/
theorem climb_zero_iff (hg : (g p).det ≠ 0) : climb g Ω p = 0 ↔ ∀ i, coordPartial i Ω p = 0 := by
  constructor
  · intro h i
    have hi : ((g p)⁻¹).det ≠ 0 := (Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 hg)).ne_zero
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hi (v := fun i => coordPartial i Ω p) h) i
  · intro h; funext k; simp [climb, h]

/-- **Matter in every direction allows no change of strength.** -/
theorem full_iff (hg : (g p).det ≠ 0) (hΩ : DifferentiableAt ℝ Ω p) (hT : DiffM T p) (kept : ∀ j, covDiv g T j p = 0) (full : (T p).det ≠ 0) :
    (∀ j, covDiv g (fun q => Ω q • T q) j p = 0) ↔ ∀ i, coordPartial i Ω p = 0 := by
  rw [← climb_zero_iff hg]
  simp only [weight_div hΩ hT, kept, mul_zero, zero_add]
  constructor
  · intro h
    exact Matrix.eq_zero_of_vecMul_eq_zero full (funext h)
  · intro h j; simp [h]

/-- **A cosmological term is kept exactly when it has no slope.** -/
theorem metric_iff (hV : IsOpen V) (hg : IsMetricOn g V) (hp : p ∈ V) (hΩ : DifferentiableAt ℝ Ω p) :
    (∀ j, covDiv g (fun q => Ω q • g q) j p = 0) ↔ ∀ i, coordPartial i Ω p = 0 :=
  full_iff (hg.nondeg p hp) hΩ ((hg.smooth p hp).diffM (by norm_num)) (fun j => by simp [covDiv, covDeriv_metric hV hg hp]) (hg.nondeg p hp)

/-- The stress of a stream with the velocity `k`, index down. -/
def ray (k : Coord n → Coord n) : MetricField n := fun q => Matrix.of fun a b => k q a * k q b

/-- The velocity with its index up. -/
def lift (g : MetricField n) (k : Coord n → Coord n) (p : Coord n) (i : Fin n) : ℝ := ∑ a, inverseMetric g p i a * k p a

/-- What a stream gains: the change of the strength along it, times the velocity. -/
theorem ray_div {k : Coord n → Coord n} (hΩ : DifferentiableAt ℝ Ω p) (hk : ∀ a, DifferentiableAt ℝ (fun q => k q a) p) (j : Fin n) :
    covDiv g (fun q => Ω q • ray k q) j p = Ω p * covDiv g (ray k) j p + (∑ i, lift g k p i * coordPartial i Ω p) * k p j := by
  have hT : DiffM (ray k) p := fun a b => (hk a).fun_mul (hk b)
  rw [weight_div hΩ hT]
  congr 1
  simp only [climb, ray, Matrix.of_apply, lift, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The strength of a stream may change across it and not along it.** -/
theorem ray_iff {k : Coord n → Coord n} (hΩ : DifferentiableAt ℝ Ω p) (hk : ∀ a, DifferentiableAt ℝ (fun q => k q a) p) (kept : ∀ j, covDiv g (ray k) j p = 0) (h0 : k p ≠ 0) :
    (∀ j, covDiv g (fun q => Ω q • ray k q) j p = 0) ↔ ∑ i, lift g k p i * coordPartial i Ω p = 0 := by
  simp only [ray_div hΩ hk, kept, mul_zero, zero_add]
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
    exact (mul_eq_zero.1 (h j)).resolve_right hj
  · intro h j; rw [h, zero_mul]

end RH.NightSpace.ChangingStrength

#print axioms RH.NightSpace.ChangingStrength.weight_div
#print axioms RH.NightSpace.ChangingStrength.climb_zero_iff
#print axioms RH.NightSpace.ChangingStrength.full_iff
#print axioms RH.NightSpace.ChangingStrength.metric_iff
#print axioms RH.NightSpace.ChangingStrength.ray_div
#print axioms RH.NightSpace.ChangingStrength.ray_iff
