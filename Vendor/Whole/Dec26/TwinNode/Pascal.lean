import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Pascal's hexagon on the circle, and the regular hexagon at infinity

Tom, 2026-12-26: "isn't there some weird thing where you can get a hexagon from just pentagon points", "no all 3", "related".

Five points fix a conic, and Pascal's theorem (1640) says that for six points of a conic the three meeting points of opposite sides of the hexagon are on one line; with five of them given,
that line finds the sixth with a ruler alone. Here it is on the unit circle of `ℂ`, where a node's neighbours sit.

* `meet x y u v = (xy(u + v) − uv(x + y))/(xy − uv)`: where the chords `xy` and `uv` meet (`meet_on_chords`), with its conjugate `meetBar` (`meet_conj`).
* **`pascal_identity`**, **`pascal`**: for six points of the unit circle, with `X = ab ∩ de`, `Y = bc ∩ ef`, `Z = cd ∩ fa`, `(Y − X) · conj (Z − X)` is real: `X`, `Y`, `Z` are on one line.
* **`hexagon_at_infinity`**: on the six neighbours `ζ^k` of a point of the hexagonal layer, `ζ⁶ = 1`, the denominators vanish: opposite sides are parallel and Pascal's line is at
  infinity. Cut a sector out, as at a five-fold node, and the five neighbours that are left fix the circle while the hexagon they would make with a sixth point has its line in
  the plane.

**Triviality check.** `pascal_identity` is a polynomial identity once the denominators are cleared, checked first with exact symbolic algebra and random points; Pascal's
theorem is classical. New in the tree: the statement, and its reading beside `TwistedNode.lean`.

What is not here: Pascal for every conic, which is the same statement after a projective map; Brianchon's dual; the construction of the sixth point as a function of five.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinNode

open Complex ComplexConjugate

/-- Where the chords `xy` and `uv` of the unit circle meet. -/
def meet (x y u v : ℂ) : ℂ := (x * y * (u + v) - u * v * (x + y)) / (x * y - u * v)

/-- Its conjugate, for points of the unit circle. -/
def meetBar (x y u v : ℂ) : ℂ := ((x + y) - (u + v)) / (x * y - u * v)

theorem conj_eq_inv {x : ℂ} (hx : ‖x‖ = 1) : conj x = x⁻¹ := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hx]
  simp

theorem ne_zero_of_norm {x : ℂ} (hx : ‖x‖ = 1) : x ≠ 0 := fun h => by rw [h, norm_zero] at hx; exact zero_ne_one hx

theorem meet_conj {x y u v : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : x * y - u * v ≠ 0) :
    conj (meet x y u v) = meetBar x y u v := by
  have x0 := ne_zero_of_norm hx
  have y0 := ne_zero_of_norm hy
  have u0 := ne_zero_of_norm hu
  have v0 := ne_zero_of_norm hv
  have h' : u * v - x * y ≠ 0 := fun k => h (by linear_combination -k)
  unfold meet meetBar
  rw [map_div₀, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, map_add, map_add, conj_eq_inv hx, conj_eq_inv hy,
    conj_eq_inv hu, conj_eq_inv hv]
  field_simp
  ring

/-- The meeting point is on both chords: `z + xy z̄ = x + y` and `z + uv z̄ = u + v`. -/
theorem meet_on_chords {x y u v : ℂ} (h : x * y - u * v ≠ 0) :
    meet x y u v + x * y * meetBar x y u v = x + y ∧ meet x y u v + u * v * meetBar x y u v = u + v := by
  unfold meet meetBar
  constructor <;> field_simp <;> ring

/-- **Pascal's identity.** For the hexagon `abcdef`, with `X = ab ∩ de`, `Y = bc ∩ ef`, `Z = cd ∩ fa`. -/
theorem pascal_identity (a b c d e f : ℂ) (h1 : a * b - d * e ≠ 0) (h2 : b * c - e * f ≠ 0) (h3 : c * d - f * a ≠ 0) :
    (meet b c e f - meet a b d e) * (meetBar c d f a - meetBar a b d e) -
      (meet c d f a - meet a b d e) * (meetBar b c e f - meetBar a b d e) = 0 := by
  unfold meet meetBar
  rw [div_sub_div _ _ h2 h1, div_sub_div _ _ h3 h1, div_sub_div _ _ h3 h1, div_sub_div _ _ h2 h1, div_mul_div_comm, div_mul_div_comm,
    sub_eq_zero, div_eq_div_iff (mul_ne_zero (mul_ne_zero h2 h1) (mul_ne_zero h3 h1)) (mul_ne_zero (mul_ne_zero h3 h1) (mul_ne_zero h2 h1))]
  ring

/-- **Pascal's theorem on the circle**: for six points of the unit circle the three meeting points of opposite sides of the hexagon are on one line. -/
theorem pascal {a b c d e f : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (h1 : a * b - d * e ≠ 0) (h2 : b * c - e * f ≠ 0) (h3 : c * d - f * a ≠ 0) :
    ((meet b c e f - meet a b d e) * conj (meet c d f a - meet a b d e)).im = 0 := by
  have k := pascal_identity a b c d e f h1 h2 h3
  rw [← meet_conj hc hd hf ha h3, ← meet_conj ha hb hd he h1, ← meet_conj hb hc he hf h2, ← map_sub, ← map_sub] at k
  set w := (meet b c e f - meet a b d e) * conj (meet c d f a - meet a b d e)
  have kw : w - conj w = 0 := by
    simp only [w, map_mul, conj_conj]
    linear_combination k
  rw [Complex.sub_conj] at kw
  have : ((2 * w.im : ℝ) : ℂ) = 0 := by simpa using kw
  have : 2 * w.im = 0 := by exact_mod_cast this
  linarith

/-- **The regular hexagon is Pascal's at infinity**: on the six points `ζ^k` with `ζ⁶ = 1` the opposite sides are parallel, so no two of them
meet in the plane. -/
theorem hexagon_at_infinity {ζ : ℂ} (h : ζ ^ 6 = 1) :
    1 * ζ - ζ ^ 3 * ζ ^ 4 = 0 ∧ ζ * ζ ^ 2 - ζ ^ 4 * ζ ^ 5 = 0 ∧ ζ ^ 2 * ζ ^ 3 - ζ ^ 5 * 1 = 0 := by
  exact ⟨by linear_combination (-ζ) * h, by linear_combination (-ζ ^ 3) * h, by ring⟩

end RH.TwinNode

#print axioms RH.TwinNode.meet_conj
#print axioms RH.TwinNode.meet_on_chords
#print axioms RH.TwinNode.pascal_identity
#print axioms RH.TwinNode.pascal
#print axioms RH.TwinNode.hexagon_at_infinity
