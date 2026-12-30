import Vendor.Whole.Dec29.SpinSlip.RayCount
import Vendor.Whole.Dec26.TwinNode.TrappedLight

/-!
# Mass is two rays of light, one from each side

**Status: speculative and exploratory** as far as `α` goes (Tom, 2026-12-29, on all the `α` work). The theorems are proved mathematics. No value of `α` is derived.

Tom, 2026-12-29: "all thre if you can": the three ray ideas. This is the third, "Trapped light", "see if mass is light lost to the other side"; and earlier, 2026-12-26: "this is really just about trapping light I realize into mass".

**What the tree had**, used here by name. A ray of light as a matrix `light w` with determinant nothing, and an event `event t x y z` with the determinant `t² − x² − y² − z²` (`RH.PenroseSky`). In the close-packed crystal a step of light sent round a five-fold node comes back the other way in time, and the two steps add to one of interval
`−4` (`RH.TwinNode.light_into_mass`). The relative difference as a velocity. `RayCount.lean`: the two sides of light, and `swings`.

**1. When two rays make a mass.**
* **`two_rays`**: rays from the points `w`, `w'` of the sky with the energies `a`, `b` add to an event with the determinant `ab |w − w'|²`: the product of the energies and the square of the distance between them on the sky.
* **`pair_sign`**: so two rays that both go forward make a mass, unless they are one ray; and **a ray that goes forward with one that goes back in time makes none**: its interval is that of a place, not of a time.
* **`crystal_is_place`**: that is the case in `light_into_mass`. The interval `−4` is negative, and in that crystal positive is time-like (`RH.ColourStack.interval`, `step_null`): light turned back in time and its return add to a step in space. As a particle it is what passes between two charges, a push, and not a body.
* **`crystal_mass`**: the tree has the mass too, a file earlier: steps of light that all go up. Two different ones have a positive interval, and three make the colourless state with the interval `12` (`RH.ColourStack.baryon_mass`), with all of it in the pairs (`mass_from_pairs`). That is light trapped into mass, and it needs no turning back.

**2. One ray from each side.** Take the two sides of light as the energies of two opposite rays, `D` ahead and `D'` behind.
* **`mass_of_sides`**: together they are a body with the energy `D + D'`, the momentum `D − D'`, and the mass squared `4DD'`.
* **`side_velocity`**: it moves with the velocity `(D − D')/(D + D')`: the relative difference of the two sides, which the tree has had all along, is how fast the mass made of them goes. `mass_share`: its mass over its energy is `√(1 − v²)`. **`light_is_one_sided`**: it is light exactly when one side is empty.
So mass is not light lost to the other side. It is light that has both.

**3. What it gains.** **`mass_swings`**: a body at rest or not swings `D − 1` ways, one more than a ray, and that is just what a ray has in one dimension more. **`mass_pull`**: so mass is pulled one less than light: `−1` in four dimensions.

**Does it tip the two sides?** No. `mass_of_sides` holds for every `D` and `D'`; it says what the two sides are when they are caught together, and gives no ratio. *In numbers, outside Lean*: for `203` to one the mass would be `0.14` of the energy, for `23` to one `0.40`.

**What it teaches.** Tom's sentence holds with one word changed: trapping light into mass takes two rays that both go on, one from each side, and the velocity of the mass is how unequal the sides are.

**Put in:** that the two sides are energies of rays; in `RayCount.lean` they are patches of the sky.

**Triviality check.** `two_rays` is the determinant of a sum of two matrices of rank one, and `mass_of_sides` is `(x + y)² − (x − y)² = 4xy`, which is also the tree's `λ² − 4q`. That a massive particle has the swings of light in one dimension more is known from Kaluza and Klein.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinSlip

open Matrix
open RH.PenroseSky (event event_det light light_eq)
open YangMills.SurfaceGravity (velocity)

/-! ## Two rays -/

/-- **Two rays add to a mass**: the energies' product times the square of the distance on the sky. -/
theorem two_rays (a b : ℝ) (w w' : ℂ) : ((a : ℂ) • light w + (b : ℂ) • light w').det = ((a * b * Complex.normSq (w - w') : ℝ) : ℂ) := by
  rw [RH.PenroseSky.det2]
  simp only [light, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, map_sub]
  push_cast; ring

/-- **The sign**: a mass exactly when both rays go the same way in time and are not one ray; a place, not a time, exactly when one of them goes back. -/
theorem pair_sign (a b : ℝ) (w w' : ℂ) : (0 < ((a : ℂ) • light w + (b : ℂ) • light w').det.re ↔ 0 < a * b ∧ w ≠ w') ∧ (((a : ℂ) • light w + (b : ℂ) • light w').det.re < 0 ↔ a * b < 0 ∧ w ≠ w') := by
  rw [two_rays, Complex.ofReal_re]
  rcases eq_or_ne w w' with h | h
  · simp [h]
  · have hp : 0 < Complex.normSq (w - w') := Complex.normSq_pos.2 (sub_ne_zero.2 h)
    exact ⟨by rw [mul_pos_iff_of_pos_right hp]; simp [h], fun hh => ⟨neg_of_mul_neg_left hh hp.le, h⟩, fun hh => mul_neg_of_neg_of_pos hh.1 hp⟩

open RH.ColourStack RH.ColourGlue RH.EisensteinCount RH.TwistedNode in
/-- **In the crystal light turned back in time adds to a step in space**: each step of light going up has a partner of light going down over its shadow turned round the node, and the sum has negative interval: no body goes along it. From the tree's `light_into_mass`. -/
theorem crystal_is_place : ∀ x ∈ steps.filter (fun x => height x = 1), ∃ y ∈ steps.filter (fun x => height x = -1), interval x = 0 ∧ interval y = 0 ∧ interval (x + y) < 0 := by
  intro x hx
  obtain ⟨y, hy, -, h1, h2, -, -, -, h3⟩ := RH.TwinNode.light_into_mass x hx
  exact ⟨y, hy, h1, h2, by rw [h3]; norm_num⟩

/- The grh-compact port makes `Classical.decEq` an instance (see `RH.GlobalShtuka`); keep the computable ones. -/
attribute [local instance 10000] ZMod.decidableEq instDecidableEqFin Int.instDecidableEq instDecidableEqProd Fintype.decidablePiFintype instDecidableNot in
open RH.ColourStack RH.ColourGlue RH.EisensteinCount RH.TwistedNode in
/-- **And light going up with light going up is a mass**: two different steps of light up in time add to a positive interval, and three different ones to the tree's colourless state with the interval `12` (`baryon_mass`). -/
theorem crystal_mass : (∀ x ∈ steps.filter (fun x => height x = 1), ∀ y ∈ steps.filter (fun x => height x = 1), x ≠ y → 0 < interval (x + y)) ∧
    ∀ x ∈ steps.filter (fun x => height x = 1), ∀ y ∈ steps.filter (fun x => height x = 1), ∀ z ∈ steps.filter (fun x => height x = 1), x ≠ y → y ≠ z → x ≠ z → interval (x + y + z) = 12 :=
  ⟨by decide +kernel, fun x hx y hy z hz h1 h2 h3 => (baryon_mass x hx y hy z hz h1 h2 h3).1⟩

/-! ## One from each side -/

/-- **A ray ahead with the energy `D` and a ray behind with the energy `D'` are one body** with the energy `D + D'`, the momentum `D − D'` and the mass squared `4DD'`. -/
theorem mass_of_sides (D D' : ℝ) : event D 0 0 D + event D' 0 0 (-D') = event (D + D') 0 0 (D - D') ∧ (event D 0 0 D).det = 0 ∧ (event D' 0 0 (-D')).det = 0 ∧ (event (D + D') 0 0 (D - D')).det = ((4 * D * D' : ℝ) : ℂ) := by
  refine ⟨?_, by rw [event_det]; push_cast; ring, by rw [event_det]; push_cast; ring, by rw [event_det]; push_cast; ring⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [event] <;> ring

/-- **Its velocity is the relative difference of the two sides**, and it is what the tree calls `velocity`; what its mass is of its energy is `√(1 − v²)`. -/
theorem side_velocity {D D' : ℝ} (h : 0 < D) (h' : 0 < D') : (D - D') / (D + D') = velocity D D' ∧ √(4 * D * D') / (D + D') = √(1 - velocity D D' ^ 2) := by
  have hs : 0 < D + D' := by positivity
  refine ⟨rfl, ?_⟩
  have e : 1 - velocity D D' ^ 2 = 4 * D * D' / (D + D') ^ 2 := by rw [velocity]; field_simp; ring
  rw [e, Real.sqrt_div (by positivity), Real.sqrt_sq hs.le]

/-- **It is light exactly when one side is empty.** -/
theorem light_is_one_sided (D D' : ℝ) : (event (D + D') 0 0 (D - D')).det = 0 ↔ D = 0 ∨ D' = 0 := by
  rw [(mass_of_sides D D').2.2.2, Complex.ofReal_eq_zero, mul_eq_zero, mul_eq_zero, or_iff_right (four_ne_zero' ℝ)]

/-! ## The swings of a mass -/

/-- **A mass swings one way more than light**: `D − 1` ways across a momentum that is not a ray; as many as light has in one dimension more (`swings`). -/
theorem mass_swings {D : ℕ} {p : Fin D → ℂ} (hp : ∑ i, p i * p i ≠ 0) {k : Fin (D + 1) → ℂ} (h0 : k ≠ 0) (hk : ∑ i, k i * k i = 0) :
    Module.finrank ℂ (acrossRay p) = D - 1 ∧ Module.finrank ℂ (acrossRay k ⧸ (ℂ ∙ k).submoduleOf (acrossRay k)) = Module.finrank ℂ (acrossRay p) := by
  set φ : (Fin D → ℂ) →ₗ[ℂ] ℂ := ∑ i, p i • (LinearMap.proj i : (Fin D → ℂ) →ₗ[ℂ] ℂ) with hφ
  have hap : φ p = ∑ i, p i * p i := by simp [hφ, LinearMap.sum_apply]
  have hne : φ ≠ 0 := fun h => hp (by rw [← hap, h, LinearMap.zero_apply])
  have h1 : Module.finrank ℂ (LinearMap.range φ) + Module.finrank ℂ (LinearMap.ker φ) = D := (LinearMap.finrank_range_add_finrank_ker φ).trans (Module.finrank_fin_fun ℂ)
  have h2 : Module.finrank ℂ (LinearMap.range φ) = 1 := by rw [LinearMap.range_eq_top.2 (LinearMap.surjective hne), finrank_top, Module.finrank_self]
  have h3 : Module.finrank ℂ (acrossRay p) = D - 1 := by
    have h4 : Module.finrank ℂ (LinearMap.ker φ) = D - 1 := by omega
    exact h4
  exact ⟨h3, by rw [swings h0 hk, h3]; omega⟩

/-- **So mass is pulled one less than light**: what `D − 1` swings lack of two. -/
theorem mass_pull (D : ℝ) : 2 - (D - 1) = pullOf D - 1 ∧ 2 - ((4 : ℝ) - 1) = -1 := by rw [pullOf]; exact ⟨by ring, by norm_num⟩

end RH.SpinSlip

end
