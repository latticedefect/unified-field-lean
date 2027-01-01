import Vendor.Whole.Jan01.ClosedSums.Closed
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec30.EinsteinLimit.VacCheck

/-!
# The momentum constraint is Gauss's law on the circle

Of Einstein's equations for a Gowdy universe one is for the third function `λ` along the circle: `∂_θ λ = flux`, the momentum. `RH.GravityLaw.Root.total_flux_zero` and `vacuumPair_of_flux` say that it can be met exactly when the momentum round the circle is zero.

* `ring_closes`: on a ring of `n` places, with charges in any abelian group, `l (i + 1) − l i = p i` can be solved all the way round exactly when `∑ p = 0`. It is `current_iff` with the ring as the space: `l` is the current.
* `circle_closes`: the same on a circle.
* **`momentum_closes`**: a solution of the two field equations completes to a solution of all of Einstein's vacuum equations exactly when **at one time** the momentum is the derivative of a function on the circle. So the constraint is the closing of the ring, and nothing else, and one time is enough.
* **`lambda_unique`**: that `λ` is fixed up to one constant, a change of the unit of length in the `t`–`θ` plane. As the field of a source is (`field_unique`).

**What it teaches.** In all three, charge, colour and momentum, the source is the boundary of something: of the lines of the field, of the strings, of the stretching of the metric. A circle has no boundary, so the source has no sum.

**Triviality check.** `momentum_closes` is `vacuumPair_iff` with `circle_closes` put in. `circle_closes` is the fundamental theorem of calculus. New is that the condition, known here as an integral, is the solvability of the one equation on one circle; and `lambda_unique`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ClosedSums

open Finset
open scoped Classical

/-! ## The ring -/

theorem ring_joined (n : ℕ) [NeZero n] (x y : ZMod n) : Joined (fun i : ZMod n => i) (fun i => i + 1) Set.univ x y := by
  have h : ∀ (k : ℕ) (x : ZMod n), Joined (fun i : ZMod n => i) (fun i => i + 1) Set.univ x (x + k) := fun k => by
    induction k with
    | zero => intro x; rw [Nat.cast_zero, add_zero]; exact .refl x
    | succ k ih => intro x; rw [Nat.cast_succ, ← add_assoc]; exact (ih x).trans _ _ _ (joined_arrow (src := fun i : ZMod n => i) (tgt := fun i => i + 1) (Set.mem_univ (x + (k : ZMod n))))
  have := h (y - x).val x
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

/-- **Steps round a ring close exactly when they sum to zero.** -/
theorem ring_closes {A : Type*} [AddCommGroup A] {n : ℕ} [NeZero n] (p : ZMod n → A) : (∃ l : ZMod n → A, ∀ i, l (i + 1) - l i = p i) ↔ ∑ i, p i = 0 := by
  have e : ∀ (j : ZMod n → A) (i : ZMod n), div (fun i : ZMod n => i) (fun i => i + 1) j i = j i - j (i - 1) := fun j i => by
    have : ∀ e : ZMod n, e + 1 = i ↔ e = i - 1 := fun e => eq_sub_iff_add_eq.symm
    simp only [div, this, sum_sub_distrib]
    congr 1
    · exact (Finset.sum_eq_single i (fun x _ h => if_neg h) (fun h => absurd (mem_univ _) h)).trans (if_pos rfl)
    · exact (Finset.sum_eq_single (i - 1) (fun x _ h => if_neg h) (fun h => absurd (mem_univ _) h)).trans (if_pos rfl)
  rw [← balanced_iff_sum (ring_joined n) p, ← current_iff]
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨fun i => l (i + 1), fun i hi => absurd (Set.mem_univ i) hi, funext fun i => by rw [e, sub_add_cancel, hl]⟩
  · rintro ⟨j, -, hj⟩
    exact ⟨fun i => j (i - 1), fun i => by beta_reduce; rw [add_sub_cancel_right, ← e, hj]⟩

/-! ## The circle -/

open MeasureTheory Set in
/-- **A rate round a circle has a function on the circle exactly when its integral is zero.** -/
theorem circle_closes {L : ℝ} {q : ℝ → ℝ} (hq : Continuous q) (hp : ∀ x, q (x + L) = q x) : (∃ l : ℝ → ℝ, (∀ x, HasDerivAt l (q x) x) ∧ ∀ x, l (x + L) = l x) ↔ ∫ x in (0 : ℝ)..L, q x = 0 := by
  constructor
  · rintro ⟨l, h1, h2⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h1 x) (hq.intervalIntegrable _ _)]
    have := h2 0
    rw [zero_add] at this
    rw [this, sub_self]
  · intro h
    refine ⟨fun x => ∫ t in (0 : ℝ)..x, q t, fun x => intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable _ _) (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt, fun x => ?_⟩
    have e := Function.Periodic.intervalIntegral_add_eq (f := q) (T := L) hp x 0
    rw [zero_add, h] at e
    show ∫ t in (0 : ℝ)..(x + L), q t = ∫ t in (0 : ℝ)..x, q t
    rw [← intervalIntegral.integral_add_adjacent_intervals (hq.intervalIntegrable 0 x) (hq.intervalIntegrable x (x + L)), e, add_zero]

open Set RH.GravityLaw RH.GravityLaw.EinsteinLimit RH.GravityLaw.Calculus in
open RH.GravityLaw.Gowdy (FieldEquations LambdaEquations) in
/-- **Einstein's equations for a Gowdy universe are the two field equations and the closing of one circle**: that at one time the momentum is the derivative of a function on the circle. -/
theorem momentum_closes {P P' : Coord 2 → ℝ} {L a b t : ℝ} (hL : 0 < L) (hP : ∀ r : Coord 2, r 0 ∈ Ioo a b → ContDiffAt ℝ 2 P r) (hP' : ∀ r : Coord 2, r 0 ∈ Ioo a b → ContDiffAt ℝ 2 P' r)
    (pP : ∀ t x, P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) (pP' : ∀ t x, P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x)) (ht : t ∈ Ioo a b) :
    VacuumPair L P P' {r | r 0 ∈ Ioo a b} ↔ FieldEquations P P' {r | r 0 ∈ Ioo a b} ∧ ∃ l : ℝ → ℝ, (∀ θ, HasDerivAt l (Gowdy.flux P P' (Gowdy.pt t θ)) θ) ∧ ∀ θ, l (θ + L) = l θ := by
  have hm : ∀ θ, Gowdy.pt t θ ∈ {r : Coord 2 | r 0 ∈ Ioo a b} := fun _ => ht
  rw [vacuumPair_iff hL hP hP' pP pP' ht, circle_closes (Gowdy.continuous_theta fun θ => (contDiffAt_density (hP _ (hm θ)) (hP' _ (hm θ))).2.continuousAt) fun θ => ?_]
  have e := pt_add (Gowdy.pt t θ) L
  simp only [Gowdy.pt_zero, Gowdy.pt_one] at e
  rw [← e]
  simp only [Gowdy.flux, coordPartial_add_period pP, coordPartial_add_period pP']
  rw [e, pP]

open Set RH.GravityLaw RH.GravityLaw.EinsteinLimit RH.GravityLaw.Calculus in
open RH.GravityLaw.Gowdy (LambdaEquations) in
/-- **The third function of the metric is fixed up to a constant** by the other two. -/
theorem lambda_unique {P P' lam lam' : Coord 2 → ℝ} {a b : ℝ} (h1 : ∀ r : Coord 2, r 0 ∈ Ioo a b → DifferentiableAt ℝ lam r) (h2 : ∀ r : Coord 2, r 0 ∈ Ioo a b → DifferentiableAt ℝ lam' r)
    (e1 : LambdaEquations P P' lam {r | r 0 ∈ Ioo a b}) : LambdaEquations P P' lam' {r | r 0 ∈ Ioo a b} ↔ ∃ k, ∀ r : Coord 2, r 0 ∈ Ioo a b → lam' r = lam r + k := by
  constructor
  · intro e2
    have hd : ∀ r ∈ {r : Coord 2 | r 0 ∈ Ioo a b}, HasFDerivAt (fun r => lam' r - lam r) (0 : Coord 2 →L[ℝ] ℝ) r := fun r hr => by
      refine ((h2 r hr).hasFDerivAt.fun_sub (h1 r hr).hasFDerivAt).congr_fderiv ?_
      ext x
      show fderiv ℝ lam' r x - fderiv ℝ lam r x = 0
      rw [fderiv_two, fderiv_two, (e1 r hr).1, (e1 r hr).2, (e2 r hr).1, (e2 r hr).2, sub_self]
    rcases {r : Coord 2 | r 0 ∈ Ioo a b}.eq_empty_or_nonempty with h | ⟨r₀, h₀⟩
    · exact ⟨0, fun r hr => absurd (show r ∈ {r : Coord 2 | r 0 ∈ Ioo a b} from hr) (by rw [h]; exact notMem_empty r)⟩
    · refine ⟨lam' r₀ - lam r₀, fun r hr => ?_⟩
      have h3 : lam' r - lam r = lam' r₀ - lam r₀ := (isOpen_slab a b).is_const_of_fderiv_eq_zero (convex_slab a b).isPreconnected (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt) (fun r hr => (hd r hr).fderiv) hr h₀
      linarith
  · rintro ⟨k, hk⟩ r hr
    have e : lam' =ᶠ[nhds r] fun r => lam r + k := Filter.eventually_of_mem ((isOpen_slab a b).mem_nhds hr) hk
    have f : ∀ i, coordPartial i lam' r = coordPartial i lam r := fun i => by rw [coordPartial, e.fderiv_eq, fderiv_add_const]; rfl
    rw [f, f]; exact e1 r hr

end RH.ClosedSums
