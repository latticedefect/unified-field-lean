import Vendor.Whole.Dec29.SpinSlip.PullSource
import Vendor.Whole.Dec29.DimensionVelocity.Rungs
import Vendor.Whole.Nov16.HorizonWindow

/-!
# Gravity's pull on light is the swap, and it is relative: a difference of two counts

**Status: speculative and exploratory** as far as `α` goes (Tom, 2026-12-29, on all the `α` work). The theorems are proved mathematics. No value of `α` is derived.

Tom, 2026-12-29: "so it the swap"; "its all relative man don't get stuck on 4". Both are so. `PullSource.lean` has light's pull as `4 − D`. The four is light's own, two and two. What pulls is a difference.

**What the tree had**, used here by name.
* The relative difference `(x − y)/(x + y)`, `YangMills.SurfaceGravity.velocity`, which is the gravity at the outer horizon of a hole, `2κ₊r₊` (`velocity_eq_kappaOut`); that it is a velocity, with Einstein's rule and a rapidity (`RH.DimensionVelocity.velocity_eq_tanh`, `Dec29/DimensionVelocity/Spread.lean`, after Tom's "the projection is the relative difference in the dimensions"); its Doppler factor (`doppler_velocity`).
* The swap: `D ↦ 4 − D` exchanges the small and the large hole (`RH.HorizonWindow.rungTemp_reflect`), is the functional equation's `s ↦ 1 − s` (`RH.HawkingPage.rungDefinite_reflect`), and in the modulus is Boyle and Turok's exchange of the two sheets, `m ↦ 1/m` (`RH.HartnollTurok.cay_swap`).

**1. The pull is a difference.** Let a field's strength have `k` legs, as light's `F` has two; what is dual to it has the other `D − k`.
* **`cost_legs`**: shrunk by `s` with its phases kept, the field costs `s^(k − (D − k))` as much, whatever quadratic form of its derivative the cost is. `light_legs`: for light that is `4 − D`.
* **`pull_is_gravity`**: for each dimension the pull is the relative difference of the two counts, and that is `2κ₊r₊` of the hole whose two roots are `k` and `D − k`. No pull, a cold hole, and as many legs as the dual are one condition.
* **`dual_inverts`**: going to the dual turns the pull round, and takes `1/α` to its inverse. That is the exchange of electric and magnetic, and the tree's one inversion, `u ↦ 1/u`.
* **`only_relative`**: the relative difference does not change when both counts are multiplied by one number.

**2. The two sheets.** Let `D` be here and `D'` the pull, the dimension on the other side.
* **`cost_is_space`**: a field here scales as the space of the other side does.
* **`sheets_relative`**: `1/α` here, `c/D'`, and there, `c/D`, have the ratio `D/D'`: the Doppler factor of the relative difference. The swap turns the velocity round. The sum `D + D'` is not in it.
* `sheets_modulus`: this ratio is Boyle and Turok's modulus `m`. `sheets_add`: the two `α` add up to `(D + D')/c`.
* **`swap_selects`**: the swap leaves alone only `D = D'`, no velocity.
* `ladder_swap`: on the tree's ladder, where the two sides add up to four, both sides are one rung, and at a prime `p` the two horizons are `p^(D/4)` and `p^(D'/4)`.
* **`lights_relative`**: in the tree's gravity, with `n` kinds of light, the ratio of the two sides is `2n − 1`.

**In numbers, outside Lean.** Twelve kinds of light have the two sides as `23` to `1`. The measured hypercharge at Planck's scale asks for `203` to `1`.

**What it teaches.** Light is balanced where it and its dual are alike, and gravity shows in it as the difference. What is asked of a theory of `α` is one ratio: how much more there is on this side than on the other. The swap alone has only the ratio one, which on the ladder is `1/α = c/2`, about `0.54` for hypercharge, far from nature.

**Put in:** what `PullSource.lean` puts in.

**Triviality check.** `cost_legs` is a change of variables; `k − (D − k)` is `2k − D` written as a difference, and `pull_is_gravity` puts the tree's theorem to it. That the pull is the horizon's gravity of a hole is an identity between formulas: no such hole is said to be there. `sheets_relative` is arithmetic.

What is not here: a reason for the ratio.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinSlip

open Real Set MeasureTheory Filter Topology
open YangMills.SurfaceGravity (velocity kappaOut velocity_eq_kappaOut velocity_eq_zero_iff)
open RH.DimensionVelocity (doppler doppler_velocity velocity_eq_tanh)

/-! ## A field with any number of legs -/

/-- The pull on a field whose strength has `k` legs in `D` dimensions: its legs less those of its dual. -/
def legPull (k D : ℝ) : ℝ := k - (D - k)

section Legs

variable {D : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The same field shrunk by `s`; its potential has `j` legs, so that its phase over a piece of `j` dimensions stays as it is. -/
def shrinkLegs (j : ℕ) (s : ℝ) (φ : (Fin D → ℝ) → V) : (Fin D → ℝ) → V := fun x => s ^ j • φ (s • x)

/-- What the field costs, by a form `Q` of its derivative. -/
def costBy (Q : ((Fin D → ℝ) →L[ℝ] V) → ℝ) (φ : (Fin D → ℝ) → V) : ℝ := ∫ x, Q (fderiv ℝ φ x)

/-- **The pull is a difference**: a field whose strength has `k = j + 1` legs, shrunk by `s`, costs `s^(k − (D − k))` as much, for every quadratic cost. -/
theorem cost_legs {Q : ((Fin D → ℝ) →L[ℝ] V) → ℝ} (hQ : ∀ (r : ℝ) T, Q (r • T) = r ^ 2 * Q T) (j : ℕ) {s : ℝ} (hs : 0 < s) (φ : (Fin D → ℝ) → V) :
    costBy Q (shrinkLegs j s φ) = s ^ legPull ((j : ℝ) + 1) D * costBy Q φ := by
  have hd : ∀ x, fderiv ℝ (shrinkLegs j s φ) x = s ^ (j + 1) • fderiv ℝ φ (s • x) := fun x => by
    have e : shrinkLegs j s φ = s ^ j • fun x => φ (s • x) := rfl
    rw [e, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_smul, pow_succ]
  have h2 := Measure.integral_comp_smul_of_nonneg (volume : Measure (Fin D → ℝ)) (fun y => Q (fderiv ℝ φ y)) s (hR := hs.le)
  rw [Module.finrank_fin_fun, smul_eq_mul] at h2
  unfold costBy
  simp only [hd, hQ]
  rw [integral_const_mul, h2, ← mul_assoc]
  congr 1
  rw [legPull, show (j : ℝ) + 1 - ((D : ℝ) - ((j : ℝ) + 1)) = ((2 * (j + 1) : ℕ) : ℝ) - (D : ℝ) by push_cast; ring, rpow_sub hs, rpow_natCast, rpow_natCast, div_eq_mul_inv, ← pow_mul, mul_comm 2]

end Legs

/-- For light, two legs, it is `4 − D`: the four is two and two. -/
theorem light_legs (D : ℝ) : legPull 2 D = pullOf D := by rw [legPull, pullOf]; ring

/-- **The pull is a hole's gravity.** For each dimension it is the relative difference of the two counts, `2κ₊r₊` of the hole with the roots `k` and `D − k`; and it is zero exactly when the field has as many legs as its dual, where the hole is cold. -/
theorem pull_is_gravity {k D : ℝ} (hk : 0 < k) (hD : k < D) :
    legPull k D / D = velocity k (D - k) ∧ legPull k D / D = 2 * kappaOut k (D - k) * k ∧ (legPull k D = 0 ↔ k = D - k) := by
  have h : legPull k D / D = velocity k (D - k) := by rw [legPull, velocity]; ring_nf
  refine ⟨h, by rw [h, velocity_eq_kappaOut hk (sub_pos.2 hD)], ?_⟩
  rw [legPull, sub_eq_zero]

/-- **The dual turns it round**: the dual of the field is pulled as hard the other way, and if `u` obeys the one law, `1/u` obeys the other. -/
theorem dual_inverts (k D : ℝ) {u : ℝ → ℝ} {t : ℝ} (hu : u t ≠ 0) (h : HasDerivAt u (legPull k D * u t) t) :
    legPull (D - k) D = -legPull k D ∧ HasDerivAt (fun t => (u t)⁻¹) (legPull (D - k) D * (u t)⁻¹) t := by
  have e : legPull (D - k) D = -legPull k D := by rw [legPull, legPull]; ring
  refine ⟨e, (h.fun_inv hu).congr_deriv ?_⟩
  rw [e]; field_simp

/-- **Only the relative counts**: multiplied by one number, both counts have the same relative difference. -/
theorem only_relative {r : ℝ} (hr : r ≠ 0) (x y : ℝ) : velocity (r * x) (r * y) = velocity x y := by
  rw [velocity, velocity, ← mul_sub, ← mul_add, mul_div_mul_left _ _ hr]

/-! ## The two sides -/

/-- **A field here scales as space does on the other side**: when `D` and `D'` together are light's two and two, light shrunk by `s` in `D` dimensions costs more by the factor by which a region of `D'` dimensions grows when it is stretched by `s`. -/
theorem cost_is_space {D D' : ℕ} (h : D + D' = 2 + 2) {s : ℝ} (hs : 0 < s) (A : Pot D) (K : Set (Fin D' → ℝ)) :
    cost (shrink s A) = s ^ D' * cost A ∧ volume ((fun x => s • x) '' K) = ENNReal.ofReal (s ^ D') * volume K := by
  constructor
  · have e : (4 : ℝ) - D = D' := by
      have : (D : ℝ) + D' = 2 + 2 := by exact_mod_cast h
      linarith
    rw [cost_shrink hs, e, rpow_natCast]
  · have h1 := Measure.addHaar_image_homothety (volume : Measure (Fin D' → ℝ)) 0 s K
    rw [Module.finrank_fin_fun, abs_of_pos (pow_pos hs _)] at h1
    have e : (AffineMap.homothety (0 : Fin D' → ℝ) s : (Fin D' → ℝ) → (Fin D' → ℝ)) = fun x => s • x := by funext x; simp [AffineMap.homothety_apply]
    rwa [e] at h1

/-- **The strengths on the two sides are related by a velocity.** `1/α` is `c/D'` here, where the dimension is `D` and the pull `D'`, and `c/D` there. Their ratio is the Doppler factor of the relative difference, whose rapidity is half the logarithm of `D/D'`; the swap turns the velocity round. How much `D` and `D'` are together is not in it. -/
theorem sheets_relative {c D D' : ℝ} (hc : 0 < c) (h : 0 < D) (h' : 0 < D') :
    c / D' / (c / D) = doppler (velocity D D') ∧ velocity D D' = tanh (RH.BoostRotation.rapidity (D / D')) ∧ velocity D' D = -velocity D D' := by
  refine ⟨?_, (velocity_eq_tanh h h').1, ?_⟩
  · rw [doppler_velocity h h']; field_simp
  · rw [velocity, velocity, ← neg_div, neg_sub, add_comm]

/-- **It is Boyle and Turok's modulus**, `m = s/(1 − s)` with `s` this side's part of the whole; the swap takes it to `1/m`. -/
theorem sheets_modulus {D D' : ℝ} (h : 0 < D) (h' : 0 < D') :
    RH.HartnollTurok.cay ((D / (D + D') : ℝ) : ℂ) = ((D / D' : ℝ) : ℂ) ∧ RH.HartnollTurok.cay ((D' / (D + D') : ℝ) : ℂ) = 1 / RH.HartnollTurok.cay ((D / (D + D') : ℝ) : ℂ) := by
  have hs : D + D' ≠ 0 := by positivity
  have e : D' / (D + D') = 1 - D / (D + D') := by field_simp; ring
  constructor
  · have e2 : D / (D + D') / (1 - D / (D + D')) = D / D' := by rw [← e]; field_simp
    rw [RH.HartnollTurok.cay, ← e2]; push_cast; rfl
  · rw [← RH.HartnollTurok.cay_swap, e]; push_cast; rfl

/-- The two `α` add up to the whole over `c`. -/
theorem sheets_add (c D D' : ℝ) : 1 / (c / D') + 1 / (c / D) = (D + D') / c := by
  rw [one_div_div, one_div_div, ← add_div, add_comm]

/-- **The swap by itself selects one thing, no difference**: the two sides have the same strength exactly when they are alike, and then there is no velocity between them. -/
theorem swap_selects {c D D' : ℝ} (hc : 0 < c) (h : 0 < D) (h' : 0 < D') : (c / D' = c / D ↔ D = D') ∧ (velocity D D' = 0 ↔ D = D') := by
  refine ⟨?_, velocity_eq_zero_iff h h'⟩
  rw [div_eq_div_iff h'.ne' h.ne', mul_right_inj' hc.ne']

/-- **On the tree's ladder**, where the two sides together are four: the pull's pull is the dimension; both sides are one rung, with one temperature, and definite together; and at a prime `p` the two horizons of the rung are `p^(D/4)` and `p^(pull/4)`. -/
theorem ladder_swap {p : ℝ} (hp : 0 < p) (D : ℝ) :
    pullOf (pullOf D) = D ∧ RH.HorizonWindow.rungTemp (pullOf D) = RH.HorizonWindow.rungTemp D ∧ (RH.FoldOrbits.RungDefinite (pullOf D) ↔ RH.FoldOrbits.RungDefinite D) ∧
      ∀ t : ℝ, 1 - (p ^ (D / 4) + p ^ (pullOf D / 4)) * t + p * t ^ 2 = (1 - p ^ (D / 4) * t) * (1 - p ^ (pullOf D / 4) * t) := by
  have h : p ^ (D / 4) * p ^ (pullOf D / 4) = p := by
    rw [← rpow_add hp, show D / 4 + pullOf D / 4 = 1 by rw [pullOf]; ring, rpow_one]
  exact ⟨by rw [pullOf, pullOf]; ring, RH.HorizonWindow.rungTemp_reflect D, RH.HawkingPage.rungDefinite_reflect D, fun t => by linear_combination -(t ^ 2) * h⟩

/-- **In the tree's gravity the two sides stand as `2n − 1` to one**, `n` the number of kinds of light (`pull_of_lights`: the pull is `2/n`); for twelve, `23` to one. -/
theorem lights_relative {n D : ℝ} (hn : 0 < n) (h : pullOf D = 2 / n) : D / pullOf D = 2 * n - 1 ∧ (n = 12 → D / pullOf D = 23) := by
  have e : D = 4 - 2 / n := by rw [pullOf] at h; linarith
  have e2 : D / pullOf D = 2 * n - 1 := by rw [h, e]; field_simp; ring
  exact ⟨e2, fun h12 => by rw [e2, h12]; norm_num⟩

end RH.SpinSlip

end
