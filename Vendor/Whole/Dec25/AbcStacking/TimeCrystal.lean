import Vendor.Whole.Dec25.HoleQuasicrystal.HoleQuasicrystal

/-!
# A spinning hole is a time crystal, and its spin is the handedness of an ABC stack

Tom, 2026-12-25: "yeah its a time crsytal and chirlaity abc stacking".

A crystal in time: the law is the same at every moment, and the state is not, but repeats. `HoleQuasicrystal.lean` has the state: the spiral of the angles of the horizon of a
Myers–Perry hole.

* `law_any_time`: the metric of the hole is unchanged by every shift of the time.
* **`shifts_iff`**: the spiral is unchanged by the shift `s` exactly when `s` is a time at which it closes. **`time_crystal`**: with one rate `Ω ≠ 0` those are the multiples of
  `2π/Ω`: a **time crystal**. **`time_quasicrystal`**: with two incommensurate rates only `s = 0`, though by `returns` it always nearly repeats: a **time quasicrystal**.
* **`spin_stacks`**: looked at three times a turn, one plane of the hole takes the three positions `0, 2π/3, 4π/3` in turn, the layers `A, B, C` of a close packing
  (`layer`); `abc_period`: neighbours always differ, and the pattern repeats after exactly three, while the step from one to the next is the same every time.
* **`mirror_spin`**, **`spin_stacks_neg`**: the mirror hole, with every spin reversed, is a hole of the same mass and horizon, turns the other way, and stacks `A, C, B`. **The handedness of the
  stack is the direction of the spin.** `abc_ne_acb`: the two stacks are different.

**Triviality check.** `shifts_iff` is the group law of the torus. `abc_period` is `3 ∣ k`. `mirror_spin` is the oddness of `Ω = −a/(r² + a²)`. The joins are the content: the three layers of the
crystallographer and the sign of the spin of a vacuum hole.

What is not here. In F. Wilczek's sense a time crystal is a state of least energy that moves; nothing is said here about energy, and the hole's horizon is a direction in a metric, not a
moving body: what repeats is the position of the angles along the horizon's own time. "Three times a turn" is a choice of when to look.
-/

set_option autoImplicit false

noncomputable section

namespace RH.AbcStacking

open RH.GravityLaw RH.GravityLaw.MyersPerryVacuum RH.HoleQuasicrystal
open Real Set

variable {n : ℕ}

/-! ## 1. The law and the state -/

/-- **The law is the same at every moment**: the shift of the time is a symmetry of the metric of the hole. -/
theorem law_any_time (μ : ℝ) (a : Fin n → ℝ) (c : SphereChart n) : IsKilling (mpMetric μ a c) (fun _ => orbit 1 0) univ :=
  isKilling_orbit μ a c 1 0

/-- **The state is not**: the spiral is unchanged by the shift `s` exactly when it closes at the time `s`. -/
theorem shifts_iff (Ω : Fin n → ℝ) (s : ℝ) : (∀ t, spiral Ω (t + s) = spiral Ω t) ↔ spiral Ω s = 0 := by
  constructor
  · intro h
    have := h 0
    rwa [zero_add, spiral_zero] at this
  · intro h t
    rw [spiral_add, h, add_zero]

/-- **One spin, a time crystal**: the shifts that leave the spiral unchanged are the multiples of one period `2π/Ω`. -/
theorem time_crystal {w : ℝ} (hw : w ≠ 0) (s : ℝ) : (∀ t, spiral ![w] (t + s) = spiral ![w] t) ↔ ∃ k : ℤ, s = k * (2 * π / w) := by
  rw [shifts_iff]
  have e : spiral ![w] s = 0 ↔ ((w * s : ℝ) : Circ) = 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by fin_cases i; exact h⟩
  rw [e, coe_zero_iff]
  refine exists_congr fun k => ?_
  constructor
  · intro h; field_simp; linear_combination h
  · intro h; rw [h]; field_simp

/-- **Two incommensurate spins, a time quasicrystal**: no shift leaves the spiral unchanged. -/
theorem time_quasicrystal {w₁ w₂ : ℝ} (h : Irrational (w₁ / w₂)) (s : ℝ) :
    (∀ t, spiral ![w₁, w₂] (t + s) = spiral ![w₁, w₂] t) ↔ s = 0 := by
  rw [shifts_iff]
  exact ⟨never_closes h, fun h => by rw [h, spiral_zero]⟩

/-! ## 2. Three layers -/

/-- The position of the layer `k`: `k` thirds of a turn. Layers `0, 1, 2` are `A, B, C`. -/
def layer (k : ℤ) : Circ := ((2 * π / 3 * k : ℝ) : Circ)

theorem layer_eq_iff (k l : ℤ) : layer k = layer l ↔ (3 : ℤ) ∣ k - l := by
  have hpi := Real.pi_ne_zero
  rw [layer, layer, ← sub_eq_zero, ← AddCircle.coe_sub, coe_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have : ((k - l : ℤ) : ℝ) = 3 * m := by
      push_cast
      field_simp at hm
      linear_combination hm
    exact_mod_cast this
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have : ((k - l : ℤ) : ℝ) = 3 * m := by exact_mod_cast hm
    push_cast at this
    field_simp
    linear_combination this

/-- **`ABCABC…`**: neighbours differ, and the stack repeats after `m` layers exactly when `3 ∣ m`; the step from each layer to the next is the same third of a turn. -/
theorem abc_period : (∀ k, layer (k + 1) ≠ layer k) ∧ (∀ m : ℤ, (∀ k, layer (k + m) = layer k) ↔ (3 : ℤ) ∣ m) ∧
    ∀ k, layer (k + 1) - layer k = layer 1 := by
  refine ⟨fun k h => ?_, fun m => ?_, fun k => ?_⟩
  · rw [layer_eq_iff] at h; omega
  · constructor
    · intro h; have := (layer_eq_iff _ _).1 (h 0); simpa using this
    · intro h k; rw [layer_eq_iff]; simpa using h
  · rw [layer, layer, layer, ← AddCircle.coe_sub]
    congr 1
    push_cast; ring

/-- `ABC…` and `ACB…` are different stacks. -/
theorem abc_ne_acb : (fun k : ℤ => layer k) ≠ fun k => layer (-k) := by
  intro h
  have := (layer_eq_iff _ _).1 (congrFun h 1)
  omega

/-- **The spin stacks the layers**: a plane that turns at the rate `Ωᵢ > 0`, looked at three times a turn, takes the positions `A, B, C, A, B, C, …`. -/
theorem spin_stacks (Ω : Fin n → ℝ) {i : Fin n} (h : 0 < Ω i) (k : ℤ) : spiral Ω (k * (2 * π / (3 * |Ω i|))) i = layer k := by
  rw [abs_of_pos h]
  show ((Ω i * (k * (2 * π / (3 * Ω i))) : ℝ) : Circ) = _
  rw [layer]
  congr 1
  field_simp

/-- **The other spin stacks them the other way**: `A, C, B, A, C, B, …`. -/
theorem spin_stacks_neg (Ω : Fin n → ℝ) {i : Fin n} (h : Ω i < 0) (k : ℤ) : spiral Ω (k * (2 * π / (3 * |Ω i|))) i = layer (-k) := by
  rw [abs_of_neg h]
  show ((Ω i * (k * (2 * π / (3 * -Ω i))) : ℝ) : Circ) = _
  rw [layer]
  congr 1
  have : Ω i ≠ 0 := h.ne
  push_cast
  field_simp

/-- **The mirror hole**: with every spin reversed the horizon function is the same and every rate changes its sign. -/
theorem mirror_spin (μ : ℝ) (a : Fin n → ℝ) (r : ℝ) : horizonFn μ (-a) r = horizonFn μ a r ∧ mpOm (-a) r = -mpOm a r := by
  constructor
  · simp [horizonFn]
  · funext i; simp [mpOm]; ring

/-- **A hole and its mirror image stack `ABC` and `ACB`.** There is a vacuum hole in four dimensions, with outer horizon `r = 1`, whose horizon looked at three times a turn runs through the
layers `ABC…`; its mirror image, with the same horizon, runs through them as `ACB…`. -/
theorem hole_and_mirror : ∃ (μ τ : ℝ) (a : Fin 1 → ℝ), 0 < μ ∧ 0 < τ ∧ horizonFn μ a 1 = 0 ∧ horizonFn μ (-a) 1 = 0 ∧
    (∀ r, 1 < r → 0 < horizonFn μ a r ∧ 0 < horizonFn μ (-a) r) ∧
      (∀ k : ℤ, spiral (mpOm a 1) (k * τ) 0 = layer k) ∧ ∀ k : ℤ, spiral (mpOm (-a) 1) (k * τ) 0 = layer (-k) := by
  obtain ⟨μ, κ, a, hμ, hκ, h1, h2, h3⟩ := every_spiral_occurs one_pos fun _ : Fin 1 => (1 : ℝ)
  have hw : mpOm a 1 0 = κ := by rw [h3]; ring
  have hw' : mpOm (-a) 1 0 = -κ := by rw [(mirror_spin μ a 1).2, Pi.neg_apply, hw]
  have hpi := Real.pi_pos
  refine ⟨μ, 2 * π / (3 * κ), a, hμ, by positivity, h1, by rw [(mirror_spin μ a 1).1]; exact h1,
    fun r hr => ⟨h2 r hr, by rw [(mirror_spin μ a r).1]; exact h2 r hr⟩, fun k => ?_, fun k => ?_⟩
  · have := spin_stacks (mpOm a 1) (i := 0) (by rw [hw]; exact hκ) k
    rwa [hw, abs_of_pos hκ] at this
  · have := spin_stacks_neg (mpOm (-a) 1) (i := 0) (by rw [hw']; linarith) k
    rwa [hw', abs_neg, abs_of_pos hκ] at this

end RH.AbcStacking

#print axioms RH.AbcStacking.law_any_time
#print axioms RH.AbcStacking.shifts_iff
#print axioms RH.AbcStacking.time_crystal
#print axioms RH.AbcStacking.time_quasicrystal
#print axioms RH.AbcStacking.abc_period
#print axioms RH.AbcStacking.abc_ne_acb
#print axioms RH.AbcStacking.spin_stacks
#print axioms RH.AbcStacking.spin_stacks_neg
#print axioms RH.AbcStacking.mirror_spin
#print axioms RH.AbcStacking.hole_and_mirror
