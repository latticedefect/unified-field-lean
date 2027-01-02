import Vendor.Whole.Dec24.GravityLaw.CoverGowdy
import Vendor.Whole.Jan02.NightLight.ShapeVector

/-!
# A Hecke cover of a universe is a boost of its shape at every place, and for a prime the rapidity is the time by which the cover is early

A Gowdy universe has a torus over each place of its circle, with the shape `z = Q + i e^{−P}`. Its covers of degree `n` are universes again, `(a z + b)/d` with `ad = n`, seen on a circle `n` times as long and earlier by `log n`.

**What the tree had**, used by name. The covers and their shapes (`RH.GravityLaw.HoleLattice.degP`, `degQ`, `deg_isGowdySolution`), and that they keep the universe's momentum (`RH.NightSpace.CoverMomentum.prime_momentum`, cited). Hecke's step on the crystal as a boost and a shear: `RH.NightLight.HeckeBoost.hecke_is_boost`, cited, and there over whole numbers.

* **`universe_on_shell`**: at each place and time the vector of the universe's shape has the square `−2`: a universe is at each place a point of one mass shell.
* **`cover_is_boost`**: the vector of the cover `(a, b, d)` is that of the universe, at the stretched place and the time `log (ad)` later, moved by the boost `d/a` and the shear `b/d`.
* **`prime_covers`**: for a prime `p` the covers `(1, j, p)` are the boost by `p` and the shear by `j/p`, and the cover `(p, 0, 1)` is the boost by `1/p`.
* **`rapidity_le_clock`**, **`rapidity_is_clock`**: the rapidity of the boost, `log (d/a)`, is in size at most the time `log (ad)` by which the cover is early, and it is that time exactly when `a = 1` or `d = 1`. So for a prime it is so for each of the `p + 1` covers: both are `log p`.

**What it teaches.** To cover a universe by a prime is to boost it, and the boost is as large as the time it takes. A cover of composite degree that is as broad as it is long, `a = d`, takes time and boosts nothing.

**What it is not.** The boost is one of the shapes, in the space `A₁ ⊕ U` where the tori live, and not of the universe's own space.

**Triviality check.** The shape of the cover was in the tree; new is that the map to the shell turns it into a boost, and the comparison of the two logarithms.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.CoverBoost

open RH.GravityLaw RH.GravityLaw.HoleLattice RH.NightLight.ShapeVector

/-- The vector of a universe's torus at a time and place. -/
def shapeVec (P Q : Coord 2 → ℝ) (r : Coord 2) : ℝ × ℝ × ℝ := vec (Q r) (Real.exp (-P r))

/-- **A universe is at each place on the shell.** -/
theorem universe_on_shell (P Q : Coord 2 → ℝ) (r : Coord 2) : form (shapeVec P Q r) (shapeVec P Q r) = -2 := on_shell _ (Real.exp_pos _).ne'

/-- **The cover is a boost and a shear.** -/
theorem cover_is_boost (P Q : Coord 2 → ℝ) {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (b : ℝ) (r : Coord 2) :
    shapeVec (degP P a d) (degQ Q a d b) r = shear (b / d) (boost ((d : ℝ) / a) (shapeVec P Q (zoom (Real.log ((a : ℝ) * d)) r))) := by
  have hq : (0 : ℝ) < (a : ℝ) / d := by positivity
  have e : Real.exp (-(degP P a d r)) = (a : ℝ) / d * Real.exp (-P (zoom (Real.log ((a : ℝ) * d)) r)) := by
    show Real.exp (-(P (zoom (Real.log ((a : ℝ) * d)) r) - Real.log ((a : ℝ) / d))) = _
    rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hq]
  have f : degQ Q a d b r = (a : ℝ) / d * Q (zoom (Real.log ((a : ℝ) * d)) r) + b / d := by
    show Real.exp (Real.log ((a : ℝ) / d)) * Q (zoom (Real.log ((a : ℝ) * d)) r) + b / d = _
    rw [Real.exp_log hq]
  rw [shapeVec, e, f, moved hq.ne' (Real.exp_pos _).ne', inv_div]; rfl

/-- **The `p + 1` covers of a prime degree.** -/
theorem prime_covers (P Q : Coord 2 → ℝ) {p : ℕ} (hp : p.Prime) (r : Coord 2) :
    (∀ j : ℕ, shapeVec (degP P 1 p) (degQ Q 1 p (j : ℝ)) r = shear ((j : ℝ) / p) (boost (p : ℝ) (shapeVec P Q (zoom (Real.log p) r)))) ∧
      shapeVec (degP P p 1) (degQ Q p 1 0) r = boost ((p : ℝ)⁻¹) (shapeVec P Q (zoom (Real.log p) r)) := by
  constructor
  · intro j
    have h := cover_is_boost P Q one_pos hp.pos (j : ℝ) r
    rwa [Nat.cast_one, one_mul, div_one] at h
  · have h := cover_is_boost P Q hp.pos one_pos 0 r
    rw [Nat.cast_one, mul_one, zero_div, one_div] at h
    rw [h]; simp [shear]

/-- The rapidity of a cover's boost is at most the time by which it is early. -/
theorem rapidity_le_clock {a d : ℕ} (ha : 0 < a) (hd : 0 < d) : |Real.log ((d : ℝ) / a)| ≤ Real.log ((a : ℝ) * d) := by
  have a0 : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have d0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have a1 : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha)
  have d1 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  rw [Real.log_div d0 a0, Real.log_mul a0 d0, abs_le]; constructor <;> linarith

/-- **The rapidity is the time exactly when the cover is stretched one way only**, so for every cover of a prime degree. -/
theorem rapidity_is_clock {a d : ℕ} (ha : 0 < a) (hd : 0 < d) : |Real.log ((d : ℝ) / a)| = Real.log ((a : ℝ) * d) ↔ a = 1 ∨ d = 1 := by
  have a0 : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have d0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have a1 : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha)
  have d1 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
  have z : ∀ {n : ℕ}, 0 < n → Real.log (n : ℝ) = 0 → n = 1 := fun {n} hn h => by
    have := Real.eq_one_of_pos_of_log_eq_zero (by exact_mod_cast hn) h
    exact_mod_cast this
  rw [Real.log_div d0 a0, Real.log_mul a0 d0]
  constructor
  · intro h
    rcases abs_cases (Real.log (d : ℝ) - Real.log (a : ℝ)) with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl (z ha (by linarith))
    · exact Or.inr (z hd (by linarith))
  · rintro (rfl | rfl)
    · simp [abs_of_nonneg d1]
    · simp [abs_of_nonneg a1]

end RH.NightLight.CoverBoost

#print axioms RH.NightLight.CoverBoost.universe_on_shell
#print axioms RH.NightLight.CoverBoost.cover_is_boost
#print axioms RH.NightLight.CoverBoost.prime_covers
#print axioms RH.NightLight.CoverBoost.rapidity_le_clock
#print axioms RH.NightLight.CoverBoost.rapidity_is_clock
