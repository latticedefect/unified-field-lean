import Vendor.Whole.Dec25.PositiveGeometry.Amplituhedron

/-!
# Gluing leaves exactly one number free, and that number is the coupling

Tom, 2026-12-26: "just stick with the penrose grassmianan amplitudedrone work", "and see if you can find it": the coupling `α`.

The tree of an amplitude is glued from the smallest piece, three particles meeting. For the amplitudes of the polygon (`Tri`, the triangulations of `Amplituhedron.lean`) that piece is a triangle, and `√α` is its weight: one emission or one absorption.

* **`one_free_number`**: a weight that respects gluing is `g` to the number of triangles, `g` the weight of one triangle.
* **`every_coupling`**: and every `g` gives such a weight.
* **`form_with_coupling`**: with the weight on, the canonical form is still the same for every triangulation, for every `g`. The geometry does not see it.
* `golden_never`: `2^a φ^b` is never `137`. At the golden cell all twenty minors of the jitterbug are `±2φ⁻¹` or `±2φ⁻²` (`golden_sizes`), so no product or quotient of them is `137` or `1/137`.

**What it teaches.** This is where `α` is in the amplituhedron's world, and why it is not a number there. Gluing builds everything from the triangle and fixes everything but the triangle's own weight. It is the same freedom as in
`RH.DiracTwistor.electron_bound`, where there is a bound state for every `α`. To pick the value something must be added that is not gluing: a condition that changes when all triangles are made heavier. `SelfAdjust.lean` tries one,
a coupling that has to agree with itself: it holds the value still and does not choose it.

**Triviality check.** `one_free_number` is an induction of one line, and `form_with_coupling` holds because all triangulations of a polygon have the same number of triangles. What they say is still the answer to the question: any geometry
whose rule is gluing has this freedom. That the weight of a triangle is `√α` is a reading.

What is not here: loops, where the power of `α` counts the loops; the value of `α`; several kinds of particles, where gluing relates their weights to each other.
-/

set_option autoImplicit false

noncomputable section

namespace RH.JitterbugPhase

open Real RH.PositiveGeometry
open scoped goldenRatio

variable {F : Type*} [Field F]

/-- The number of triangles of a triangulation. -/
def triangles : Tri → ℕ
  | .side => 0
  | .tri l r => 1 + triangles l + triangles r

/-- A polygon with `N` sides beside its base has `N − 1` triangles, however it is cut. -/
theorem triangles_eq : ∀ T : Tri, triangles T + 1 = T.sides
  | .side => rfl
  | .tri l r => by have h1 := triangles_eq l; have h2 := triangles_eq r; simp only [triangles, Tri.sides]; omega

/-- A weight that gluing respects: a side costs nothing, and gluing a triangle to two pieces multiplies the three weights. -/
def Glues (w : Tri → F) : Prop := w .side = 1 ∧ ∀ l r, w (.tri l r) = w (.tri .side .side) * w l * w r

/-- **Gluing leaves one number free**: a weight that respects gluing is `g` to the number of triangles, `g` the weight of one triangle. -/
theorem one_free_number {w : Tri → F} (h : Glues w) : ∀ T : Tri, w T = w (.tri .side .side) ^ triangles T
  | .side => by rw [h.1, triangles, pow_zero]
  | .tri l r => by rw [h.2, one_free_number h l, one_free_number h r, triangles, pow_add, pow_add, pow_one]

/-- **And every number will do.** -/
theorem every_coupling (g : F) : Glues (fun T : Tri => g ^ triangles T) ∧ g ^ triangles (.tri .side .side) = g := by
  refine ⟨⟨by simp [triangles], fun l r => ?_⟩, by simp [triangles]⟩
  simp only [triangles, pow_add, pow_one, add_zero, pow_zero, mul_one]

/-- **The geometry does not see it**: with the weight on, the canonical form of a polygon is still the same for every triangulation, for every `g`. -/
theorem form_with_coupling (g : F) (Y : Fin 3 → F) (Z : ℕ → Fin 3 → F) {N : ℕ} (h : ∀ a b, a < b → b ≤ N → br Y (Z a) (Z b) ≠ 0) {T T' : Tri} (hT : T.sides = N) (hT' : T'.sides = N) :
    g ^ triangles T * T.form Y Z 0 = g ^ triangles T' * T'.form Y Z 0 := by
  have e : triangles T = triangles T' := by have h1 := triangles_eq T; have h2 := triangles_eq T'; omega
  rw [e, Tri.form_eq Y Z h hT hT']

/-- The golden numbers with powers of two never make `137`. -/
theorem golden_never (a b : ℤ) : (2 : ℝ) ^ a * φ ^ b ≠ 137 := fun h => by
  have irr : ∀ n : ℕ, Irrational (φ ^ (n + 1)) := fun n => by
    rw [← goldenRatio_mul_fib_succ_add_fib n]
    exact (goldenRatio_irrational.mul_natCast (Nat.fib_pos.2 n.succ_pos).ne').add_natCast _
  have h2 : φ ^ b = ((137 * (2 : ℚ) ^ (-a) : ℚ) : ℝ) := by
    push_cast; rw [zpow_neg, ← h]; field_simp
  rcases b with n | n
  · rcases n with _ | n
    · rw [Int.ofNat_eq_natCast, Nat.cast_zero, zpow_zero, mul_one] at h
      have h7 : (128 : ℝ) < 2 ^ a := by rw [h]; norm_num
      have h8 : (2 : ℝ) ^ a < 256 := by rw [h]; norm_num
      rw [show (128 : ℝ) = 2 ^ (7 : ℤ) by norm_num, zpow_lt_zpow_iff_right₀ (by norm_num)] at h7
      rw [show (256 : ℝ) = 2 ^ (8 : ℤ) by norm_num, zpow_lt_zpow_iff_right₀ (by norm_num)] at h8
      omega
    · rw [Int.ofNat_eq_natCast, zpow_natCast] at h2
      exact irr n ⟨_, h2.symm⟩
  · rw [zpow_negSucc] at h2
    exact (irr n).inv ⟨_, h2.symm⟩

end RH.JitterbugPhase
