import Mathlib
import Vendor.FLT.Definitions.Def_ModularCurve_ModuliPoint

/-!
# The equal-mass sunrise is the curve of `X₁(6)`, singular at its Landau points; Laporta's four-loop curve is its 2-isogenous quotient

Tom, 2027-01-01: "build the sunrise X₁(6) join"; before it, "wasn't there a bunch of monster and feynemann diagrams in this and
larportas C". The fresh_start notes 57:74 and 58:156–168 (the ledger `dag/plans/2027-01-01_fresh_start_second_reading.md`, item 9),
and the October work on `C₄` (`intake/raw/thesis_other/QED_G2_THREAD.md`, "Where `f` lives").

The two-loop sunrise with three propagators of mass `m` and external momentum `p` has Feynman parameters `a, b, c`, first Symanzik
polynomial `U = ab + bc + ca` and second `F = m²(a + b + c) U − p² abc`. With `t = p²/m²` the graph hypersurface `F = 0` is the plane
cubic `sunrise t a b c = (a + b + c)(ab + bc + ca) − t abc = 0`.

## What is proved

* **`sunrise_to_curve`**: a point of the cubic with `abc ≠ 0` goes to the Weierstrass curve `E_t : y² = x³ + (t² − 6t − 3)x² + 16tx`
  (`curve t`) by `x = −4U/c²`, `y = 4(a − b)U(a + c)(b + c)/(abc³)`.
* **`curve_Δ`**, **`singular_iff`**, `curve_c₄`: `Δ(E_t) = 2¹² t² (t − 1)³ (t − 9)`, so `E_t` is singular exactly at `p² = 0`, at the
  three pseudo-thresholds `p² = (mᵢ + mⱼ − mₖ)²`, which coincide at `p² = m²` (hence the cube), and at the threshold `p² = (3m)²`: the
  singular fibres are the Landau singularities of the graph.
* **`shell_three_lines`**: on the electron's shell, `t = 1`, the cubic is `(a + b)(b + c)(c + a)`, three lines; so the sunrise masters
  at `p² = m²` carry no elliptic function. **`threshold_node`**: at the threshold, `t = 9`, it vanishes to second order at `(1, 1, 1)`,
  with quadratic part `(x − y)² + (y − z)² + (z − x)²`: a node.
* **`two_nsmul`**, **`three_nsmul`**, **`addOrderOf_six`**: for `t ≠ 0, 1, 9` and `2 ≠ 0`, `P = (4t, 4t(t − 1))` is a point of `E_t`
  with `2P = (4, 4t − 4)`, `3P = (0, 0)` and order exactly `6`.
* **`sunrisePair`**, **`sunrise_j`**: so `(E_t, P)` is a `ModularCurve.Gamma0Pair 6` of the FLT tree, a point of its moduli of level 6,
  with `j = (t − 3)³(t³ − 9t² + 3t − 3)³ / (t²(t − 1)³(t − 9))`. The units mod 6 are `±1` and `−1` is an automorphism of every curve,
  so this moduli point is the point `(E_t, P)` of `Y₁(6)`: the sunrise is the family of `X₁(6)` (Bloch–Vanhove).
* **`two_isogeny`**, `quotient_Δ`, `quotient_c₄`: `(x, y) ↦ (y²/x², y(16t − x²)/x²)` takes `E_t` to its quotient by the 2-torsion
  point `3P = (0, 0)`, `E'_t : y² = x³ − 2(t² − 6t − 3)x² + (t − 1)³(t − 9)x`, with `Δ = 2¹² t (t − 1)⁶ (t − 9)²`: fibres `I₁, I₆, I₂`
  at `0, 1, 9` and `I₃` at `∞`.
* **`c4_to_quotient`**, **`quotient_to_c4`**: the curve of Laporta's four-loop elliptic constants, `w² = b(b − 4)(b² − 2(s + 1)b +
  (s − 1)²)` (the October reading), is birational over the base field to `E'_s` at the same `s`: `X = (s − 1)²(b − 4)/b`,
  `Y = −4(s − 1)² w/b²`, and back. So `C₄`'s curve is the sunrise curve's 2-isogenous quotient, at every `s`, over any field.
* **`quotient_same_j`**: `E'_s` has the `j` of `E_{(s − 9)/(s − 1)}`: the quotient is the sunrise curve at the momentum moved by
  `s ↦ (s − 9)/(s − 1)`, which exchanges the electron shell with `∞` and the threshold with `0`. `C₄`'s range `s ∈ [1, 9]` runs from
  the shell to the threshold, cusp to cusp.
* **`sunrise_is_X1_6`**: all of it in one statement.

**What it teaches.** The sunrise's elliptic curve is not chosen: its singular fibres are the graph's thresholds, its torsion point of
order 6 makes it the modular curve `X₁(6)`, and on the electron's own shell it breaks into lines, which is why three-loop QED needs
no elliptic functions there. Four loops bring the same curve back through one 2-isogeny, with the shell and the threshold exchanged.

**Triviality check.** `sunrise_to_curve`, `two_isogeny`, `c4_to_quotient`, `quotient_to_c4` are polynomial identities modulo the curve
(one quotient each, found in Sage and checked here by `ring`); the content is which curves they join. The order 6 is a computation with
Mathlib's group law. That `(E_t, P)` is a moduli point is the FLT tree's definition applied to it.

**What is not here.** That the maps are isogenies (group homomorphisms) rather than maps of curves; the periods: the sunrise integral
as the elliptic dilogarithm on `E_t`, Laporta's constants as periods of `f = (η₁η₂η₃η₆)²` (the October numerics, `[C]`); the
Kerr ISCO product `(r² − 6Mr − 3M²)² − 64M³r = (r − M)³(r − 9M)` has the same factorisation as `Δ`'s, and nothing joins them.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Sunrise

open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K]

/-! ## 1. The graph polynomial and its curve -/

/-- The first Symanzik polynomial of the sunrise. -/
def symU (a b c : K) : K := a * b + b * c + c * a

/-- The second Symanzik polynomial over `m²`, at `t = p²/m²`: the equal-mass sunrise cubic. -/
def sunrise (t a b c : K) : K := (a + b + c) * symU a b c - t * (a * b * c)

/-- The sunrise's Weierstrass curve `y² = x³ + (t² − 6t − 3)x² + 16tx`. -/
def curve (t : K) : WeierstrassCurve K := ⟨0, t ^ 2 - 6 * t - 3, 0, 16 * t, 0⟩

theorem curve_Δ (t : K) : (curve t).Δ = 4096 * t ^ 2 * (t - 1) ^ 3 * (t - 9) := by
  simp only [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem curve_c₄ (t : K) : (curve t).c₄ = 16 * ((t - 3) * (t ^ 3 - 9 * t ^ 2 + 3 * t - 3)) := by
  simp only [curve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem four096_ne (h2 : (2 : K) ≠ 0) : (4096 : K) ≠ 0 := by
  rw [show (4096 : K) = 2 ^ 12 by norm_num]; exact pow_ne_zero _ h2

/-- **The singular fibres are the Landau points**: `Δ = 0` exactly at `p² = 0`, at the pseudo-threshold `p² = m²`, and at the
threshold `p² = 9m²`. -/
theorem singular_iff (h2 : (2 : K) ≠ 0) (t : K) : (curve t).Δ = 0 ↔ t = 0 ∨ t = 1 ∨ t = 9 := by
  rw [curve_Δ]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h9
    · rcases mul_eq_zero.1 h with h | h1
      · rcases mul_eq_zero.1 h with h | h0
        · exact absurd h (four096_ne h2)
        · exact Or.inl (pow_eq_zero_iff two_ne_zero |>.1 h0)
      · exact Or.inr (Or.inl (sub_eq_zero.1 (pow_eq_zero_iff three_ne_zero |>.1 h1)))
    · exact Or.inr (Or.inr (sub_eq_zero.1 h9))
  · rintro (rfl | rfl | rfl) <;> ring

/-- **The cubic goes to the curve.** -/
theorem sunrise_to_curve {t a b c : K} (h : sunrise t a b c = 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (curve t).toAffine.Equation (-4 * symU a b c / c ^ 2) (4 * (a - b) * symU a b c * (a + c) * (b + c) / (a * b * c ^ 3)) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  show (4 * (a - b) * symU a b c * (a + c) * (b + c) / (a * b * c ^ 3)) ^ 2 + 0 * (-4 * symU a b c / c ^ 2) *
      (4 * (a - b) * symU a b c * (a + c) * (b + c) / (a * b * c ^ 3)) + 0 * (4 * (a - b) * symU a b c * (a + c) * (b + c) / (a * b * c ^ 3)) =
    (-4 * symU a b c / c ^ 2) ^ 3 + (t ^ 2 - 6 * t - 3) * (-4 * symU a b c / c ^ 2) ^ 2 + 16 * t * (-4 * symU a b c / c ^ 2) + 0
  set X := -4 * symU a b c with hX
  set Y := 4 * (a - b) * symU a b c * (a + c) * (b + c) with hY
  have key : Y ^ 2 - a ^ 2 * b ^ 2 * (X ^ 3 + (t ^ 2 - 6 * t - 3) * X ^ 2 * c ^ 2 + 16 * t * X * c ^ 4) =
      (16*a^3*b^3*c*t + 32*a^3*b^2*c^2*t + 32*a^2*b^3*c^2*t + 16*a^3*b*c^3*t + 32*a^2*b^2*c^3*t + 16*a*b^3*c^3*t +
        16*a^4*b^3 + 16*a^3*b^4 + 48*a^4*b^2*c + 16*a^3*b^3*c + 48*a^2*b^4*c + 48*a^4*b*c^2 + 48*a*b^4*c^2 + 16*a^4*c^3 +
        16*a^3*b*c^3 - 64*a^2*b^2*c^3 + 16*a*b^3*c^3 + 16*b^4*c^3 + 16*a^3*c^4 - 16*a^2*b*c^4 - 16*a*b^2*c^4 + 16*b^3*c^4) *
        sunrise t a b c := by
    rw [hX, hY]; unfold sunrise symU; ring
  rw [h, mul_zero] at key
  have e : (Y / (a * b * c ^ 3)) ^ 2 + 0 * (X / c ^ 2) * (Y / (a * b * c ^ 3)) + 0 * (Y / (a * b * c ^ 3)) -
      ((X / c ^ 2) ^ 3 + (t ^ 2 - 6 * t - 3) * (X / c ^ 2) ^ 2 + 16 * t * (X / c ^ 2) + 0) =
      (Y ^ 2 - a ^ 2 * b ^ 2 * (X ^ 3 + (t ^ 2 - 6 * t - 3) * X ^ 2 * c ^ 2 + 16 * t * X * c ^ 4)) / (a ^ 2 * b ^ 2 * c ^ 6) := by
    field_simp; ring
  rw [key, zero_div] at e
  exact sub_eq_zero.1 e

/-- **On the electron's shell the cubic is three lines.** -/
theorem shell_three_lines (a b c : K) : sunrise 1 a b c = (a + b) * (b + c) * (c + a) := by
  unfold sunrise symU; ring

/-- **At the threshold it has a node at `(1, 1, 1)`**: no constant or linear term, and quadratic part `(x − y)² + (y − z)² + (z − x)²`. -/
theorem threshold_node (x y z : K) :
    sunrise 9 (1 + x) (1 + y) (1 + z) = ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) +
      (x ^ 2 * y + x * y ^ 2 + x ^ 2 * z - 6 * x * y * z + y ^ 2 * z + x * z ^ 2 + y * z ^ 2) := by
  unfold sunrise symU; ring

/-! ## 2. The point of order six -/

section six

variable [DecidableEq K] {t : K}

theorem some_congr' {W : WeierstrassCurve.Affine K} {x y x' y' : K} (hx : x = x') (hy : y = y') (h : W.Nonsingular x y)
    (h' : W.Nonsingular x' y') : (Point.some x y h : W.Point) = Point.some x' y' h' := by
  subst hx; subst hy; rfl

theorem curve_Δ_ne (h2 : (2 : K) ≠ 0) (h0 : t ≠ 0) (h1 : t ≠ 1) (h9 : t ≠ 9) : (curve t).Δ ≠ 0 := fun h => by
  rcases (singular_iff h2 t).1 h with h | h | h
  · exact h0 h
  · exact h1 h
  · exact h9 h

theorem nonsingular_of (h2 : (2 : K) ≠ 0) (h0 : t ≠ 0) (h1 : t ≠ 1) (h9 : t ≠ 9) {x y : K}
    (h : y ^ 2 = x ^ 3 + (t ^ 2 - 6 * t - 3) * x ^ 2 + 16 * t * x) : (curve t).toAffine.Nonsingular x y :=
  ((curve t).toAffine.equation_iff_nonsingular_of_Δ_ne_zero (curve_Δ_ne h2 h0 h1 h9)).mp (by
    rw [WeierstrassCurve.Affine.equation_iff]
    show y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + (t ^ 2 - 6 * t - 3) * x ^ 2 + 16 * t * x + 0
    linear_combination h)

variable (h2 : (2 : K) ≠ 0) (h0 : t ≠ 0) (h1 : t ≠ 1) (h9 : t ≠ 9)
include h2 h0 h1 h9

/-- The point `P = (4t, 4t(t − 1))`. -/
def pointP : (curve t).toAffine.Point := .some (4 * t) (4 * t * (t - 1)) (nonsingular_of h2 h0 h1 h9 (by ring))

/-- `2P = (4, 4t − 4)`, of order 3. -/
def pointQ : (curve t).toAffine.Point := .some 4 (4 * t - 4) (nonsingular_of h2 h0 h1 h9 (by ring))

/-- `3P = (0, 0)`, the 2-torsion point. -/
def pointR : (curve t).toAffine.Point := .some 0 0 (nonsingular_of h2 h0 h1 h9 (by ring))

theorem two_nsmul : (2 : ℕ) • pointP h2 h0 h1 h9 = pointQ h2 h0 h1 h9 := by
  have h1' : t - 1 ≠ 0 := sub_ne_zero.2 h1
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 ^ 2 by norm_num]; exact pow_ne_zero _ h2
  have hy0 : 4 * t * (t - 1) ≠ 0 := mul_ne_zero (mul_ne_zero h4 h0) h1'
  have hyne : 4 * t * (t - 1) ≠ (curve t).toAffine.negY (4 * t) (4 * t * (t - 1)) := by
    show 4 * t * (t - 1) ≠ -(4 * t * (t - 1)) - 0 * (4 * t) - 0
    intro h
    exact hy0 (by have : 2 * (4 * t * (t - 1)) = 0 := by linear_combination h
                  exact (mul_eq_zero.1 this).resolve_left h2)
  rw [_root_.two_nsmul, pointP, Point.add_self_of_Y_ne hyne, pointQ]
  have hl : (curve t).toAffine.slope (4 * t) (4 * t) (4 * t * (t - 1)) (4 * t * (t - 1)) = t + 1 := by
    rw [slope_of_Y_ne rfl hyne]
    show (3 * (4 * t) ^ 2 + 2 * (t ^ 2 - 6 * t - 3) * (4 * t) + 16 * t - 0 * (4 * t * (t - 1))) /
      (4 * t * (t - 1) - (-(4 * t * (t - 1)) - 0 * (4 * t) - 0)) = t + 1
    have hden : 4 * t * (t - 1) - (-(4 * t * (t - 1)) - 0 * (4 * t) - 0) = 2 * (4 * t * (t - 1)) := by ring
    rw [hden, div_eq_iff (mul_ne_zero h2 hy0)]
    ring
  refine some_congr' ?_ ?_ _ _
  · simp only [WeierstrassCurve.Affine.addX, hl]
    show (t + 1) ^ 2 + 0 * (t + 1) - (t ^ 2 - 6 * t - 3) - 4 * t - 4 * t = 4
    ring
  · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, hl]
    show -((t + 1) * ((t + 1) ^ 2 + 0 * (t + 1) - (t ^ 2 - 6 * t - 3) - 4 * t - 4 * t - 4 * t) + 4 * t * (t - 1)) -
      0 * ((t + 1) ^ 2 + 0 * (t + 1) - (t ^ 2 - 6 * t - 3) - 4 * t - 4 * t) - 0 = 4 * t - 4
    ring

theorem three_nsmul : (3 : ℕ) • pointP h2 h0 h1 h9 = pointR h2 h0 h1 h9 := by
  have h1' : t - 1 ≠ 0 := sub_ne_zero.2 h1
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 ^ 2 by norm_num]; exact pow_ne_zero _ h2
  have hx : (4 : K) ≠ 4 * t := by
    intro h; apply h1'; have : 4 * (t - 1) = 0 := by linear_combination -h
    exact (mul_eq_zero.1 this).resolve_left h4
  rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, two_nsmul h2 h0 h1 h9, pointQ, pointP, Point.add_of_X_ne hx, pointR]
  have hl : (curve t).toAffine.slope 4 (4 * t) (4 * t - 4) (4 * t * (t - 1)) = t - 1 := by
    rw [slope_of_X_ne hx, div_eq_iff (sub_ne_zero.2 hx)]
    ring
  refine some_congr' ?_ ?_ _ _
  · simp only [WeierstrassCurve.Affine.addX, hl]
    show (t - 1) ^ 2 + 0 * (t - 1) - (t ^ 2 - 6 * t - 3) - 4 - 4 * t = 0
    ring
  · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, hl]
    show -((t - 1) * ((t - 1) ^ 2 + 0 * (t - 1) - (t ^ 2 - 6 * t - 3) - 4 - 4 * t - 4) + (4 * t - 4)) -
      0 * ((t - 1) ^ 2 + 0 * (t - 1) - (t ^ 2 - 6 * t - 3) - 4 - 4 * t) - 0 = 0
    ring

theorem six_nsmul : (6 : ℕ) • pointP h2 h0 h1 h9 = 0 := by
  rw [show (6 : ℕ) = 3 + 3 from rfl, add_nsmul, three_nsmul h2 h0 h1 h9, pointR]
  exact Point.add_self_of_Y_eq (by show (0 : K) = -0 - 0 * 0 - 0; ring)

/-- **`P` has order exactly 6.** -/
theorem addOrderOf_six : addOrderOf (pointP h2 h0 h1 h9) = 6 := by
  rw [addOrderOf_eq_iff (by norm_num)]
  refine ⟨six_nsmul h2 h0 h1 h9, fun m hm hm0 => ?_⟩
  have h6 := six_nsmul h2 h0 h1 h9
  interval_cases m
  · rw [one_nsmul, pointP]; exact Point.some_ne_zero _
  · rw [two_nsmul h2 h0 h1 h9, pointQ]; exact Point.some_ne_zero _
  · rw [three_nsmul h2 h0 h1 h9, pointR]; exact Point.some_ne_zero _
  · have e : (4 : ℕ) • pointP h2 h0 h1 h9 = -((2 : ℕ) • pointP h2 h0 h1 h9) :=
      eq_neg_of_add_eq_zero_left (by rw [← add_nsmul]; exact h6)
    rw [e, two_nsmul h2 h0 h1 h9, pointQ, neg_ne_zero]; exact Point.some_ne_zero _
  · have e : (5 : ℕ) • pointP h2 h0 h1 h9 = -pointP h2 h0 h1 h9 :=
      eq_neg_of_add_eq_zero_left (by rw [← succ_nsmul]; exact h6)
    rw [e, pointP, neg_ne_zero]; exact Point.some_ne_zero _

/-- **The sunrise at `t` is a point of the FLT tree's moduli of level 6**: the curve `E_t` with its point `P` of order 6. -/
def sunrisePair : ModularCurve.Gamma0Pair 6 K where
  toCurve := curve t
  isElliptic := ⟨isUnit_iff_ne_zero.2 (curve_Δ_ne h2 h0 h1 h9)⟩
  gen := pointP h2 h0 h1 h9
  addOrderOf_gen := addOrderOf_six h2 h0 h1 h9

/-- **Its `j`-invariant**: `(t − 3)³(t³ − 9t² + 3t − 3)³ / (t²(t − 1)³(t − 9))`. -/
theorem sunrise_j :
    ModularCurve.ModuliPoint.j (Quot.mk _ (sunrisePair h2 h0 h1 h9) : ModularCurve.ModuliPoint 6 K) =
      (t - 3) ^ 3 * (t ^ 3 - 9 * t ^ 2 + 3 * t - 3) ^ 3 / (t ^ 2 * (t - 1) ^ 3 * (t - 9)) := by
  rw [ModularCurve.ModuliPoint.j_mk]
  have hΔ := curve_Δ_ne h2 h0 h1 h9
  haveI : (curve t).IsElliptic := ⟨isUnit_iff_ne_zero.2 hΔ⟩
  show (curve t).j = _
  unfold WeierstrassCurve.j
  rw [Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', curve_Δ, curve_c₄]
  have h1' : t - 1 ≠ 0 := sub_ne_zero.2 h1
  have h9' : t - 9 ≠ 0 := sub_ne_zero.2 h9
  have h4 := four096_ne h2
  field_simp
  ring

end six

/-! ## 3. The 2-isogenous quotient, and Laporta's four-loop curve -/

/-- The quotient of `E_t` by its 2-torsion point `(0, 0)`: `y² = x³ − 2(t² − 6t − 3)x² + (t − 1)³(t − 9)x`. -/
def quotientCurve (s : K) : WeierstrassCurve K := ⟨0, -2 * (s ^ 2 - 6 * s - 3), 0, (s - 1) ^ 3 * (s - 9), 0⟩

theorem quotient_Δ (s : K) : (quotientCurve s).Δ = 4096 * s * (s - 1) ^ 6 * (s - 9) ^ 2 := by
  simp only [quotientCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

theorem quotient_c₄ (s : K) : (quotientCurve s).c₄ = 16 * ((s + 3) * (s ^ 3 - 15 * s ^ 2 + 75 * s + 3)) := by
  simp only [quotientCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

/-- **The 2-isogeny**: `(x, y) ↦ (y²/x², y(16s − x²)/x²)` takes `E_s` to its quotient. -/
theorem two_isogeny {s x y : K} (h : (curve s).toAffine.Equation x y) (hx : x ≠ 0) :
    (quotientCurve s).toAffine.Equation (y ^ 2 / x ^ 2) (y * (16 * s - x ^ 2) / x ^ 2) := by
  rw [WeierstrassCurve.Affine.equation_iff] at h ⊢
  change y ^ 2 + 0 * x * y + 0 * y = x ^ 3 + (s ^ 2 - 6 * s - 3) * x ^ 2 + 16 * s * x + 0 at h
  show (y * (16 * s - x ^ 2) / x ^ 2) ^ 2 + 0 * (y ^ 2 / x ^ 2) * (y * (16 * s - x ^ 2) / x ^ 2) + 0 * (y * (16 * s - x ^ 2) / x ^ 2) =
    (y ^ 2 / x ^ 2) ^ 3 + -2 * (s ^ 2 - 6 * s - 3) * (y ^ 2 / x ^ 2) ^ 2 + (s - 1) ^ 3 * (s - 9) * (y ^ 2 / x ^ 2) + 0
  have key : (y * (16 * s - x ^ 2)) ^ 2 * x ^ 2 - (y ^ 6 - 2 * (s ^ 2 - 6 * s - 3) * y ^ 4 * x ^ 2 + (s - 1) ^ 3 * (s - 9) * y ^ 2 * x ^ 4) =
      (x ^ 2 * y ^ 2 * s ^ 2 - x ^ 3 * y ^ 2 - 6 * x ^ 2 * y ^ 2 * s - 3 * x ^ 2 * y ^ 2 - y ^ 4 - 16 * x * y ^ 2 * s) *
        (y ^ 2 - (x ^ 3 + (s ^ 2 - 6 * s - 3) * x ^ 2 + 16 * s * x)) := by ring
  have hh : y ^ 2 - (x ^ 3 + (s ^ 2 - 6 * s - 3) * x ^ 2 + 16 * s * x) = 0 := by linear_combination h
  rw [hh, mul_zero] at key
  have e : (y * (16 * s - x ^ 2) / x ^ 2) ^ 2 + 0 * (y ^ 2 / x ^ 2) * (y * (16 * s - x ^ 2) / x ^ 2) + 0 * (y * (16 * s - x ^ 2) / x ^ 2) -
      ((y ^ 2 / x ^ 2) ^ 3 + -2 * (s ^ 2 - 6 * s - 3) * (y ^ 2 / x ^ 2) ^ 2 + (s - 1) ^ 3 * (s - 9) * (y ^ 2 / x ^ 2) + 0) =
      ((y * (16 * s - x ^ 2)) ^ 2 * x ^ 2 - (y ^ 6 - 2 * (s ^ 2 - 6 * s - 3) * y ^ 4 * x ^ 2 + (s - 1) ^ 3 * (s - 9) * y ^ 2 * x ^ 4)) /
        x ^ 6 := by
    field_simp; ring
  rw [key, zero_div] at e
  exact sub_eq_zero.1 e

/-- The curve of Laporta's four-loop elliptic constants, `w² = b(b − 4)(b² − 2(s + 1)b + (s − 1)²)`. -/
def c4Quartic (s b : K) : K := b * (b - 4) * (b ^ 2 - 2 * (s + 1) * b + (s - 1) ^ 2)

/-- **Laporta's curve goes to the sunrise's quotient at the same `s`.** -/
theorem c4_to_quotient {s b w : K} (h : w ^ 2 = c4Quartic s b) (hb : b ≠ 0) :
    (quotientCurve s).toAffine.Equation ((s - 1) ^ 2 * (b - 4) / b) (-4 * (s - 1) ^ 2 * w / b ^ 2) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  show (-4 * (s - 1) ^ 2 * w / b ^ 2) ^ 2 + 0 * ((s - 1) ^ 2 * (b - 4) / b) * (-4 * (s - 1) ^ 2 * w / b ^ 2) +
      0 * (-4 * (s - 1) ^ 2 * w / b ^ 2) =
    ((s - 1) ^ 2 * (b - 4) / b) ^ 3 + -2 * (s ^ 2 - 6 * s - 3) * ((s - 1) ^ 2 * (b - 4) / b) ^ 2 +
      (s - 1) ^ 3 * (s - 9) * ((s - 1) ^ 2 * (b - 4) / b) + 0
  unfold c4Quartic at h
  have key : (-4 * (s - 1) ^ 2 * w) ^ 2 - b * (((s - 1) ^ 2 * (b - 4)) ^ 3 - 2 * (s ^ 2 - 6 * s - 3) * ((s - 1) ^ 2 * (b - 4)) ^ 2 * b +
      (s - 1) ^ 3 * (s - 9) * ((s - 1) ^ 2 * (b - 4)) * b ^ 2) =
      16 * (s - 1) ^ 4 * (w ^ 2 - b * (b - 4) * (b ^ 2 - 2 * (s + 1) * b + (s - 1) ^ 2)) := by ring
  rw [h, sub_self, mul_zero] at key
  have e : (-4 * (s - 1) ^ 2 * w / b ^ 2) ^ 2 + 0 * ((s - 1) ^ 2 * (b - 4) / b) * (-4 * (s - 1) ^ 2 * w / b ^ 2) +
      0 * (-4 * (s - 1) ^ 2 * w / b ^ 2) -
      (((s - 1) ^ 2 * (b - 4) / b) ^ 3 + -2 * (s ^ 2 - 6 * s - 3) * ((s - 1) ^ 2 * (b - 4) / b) ^ 2 +
        (s - 1) ^ 3 * (s - 9) * ((s - 1) ^ 2 * (b - 4) / b) + 0) =
      ((-4 * (s - 1) ^ 2 * w) ^ 2 - b * (((s - 1) ^ 2 * (b - 4)) ^ 3 - 2 * (s ^ 2 - 6 * s - 3) * ((s - 1) ^ 2 * (b - 4)) ^ 2 * b +
        (s - 1) ^ 3 * (s - 9) * ((s - 1) ^ 2 * (b - 4)) * b ^ 2)) / b ^ 4 := by
    field_simp; ring
  rw [key, zero_div] at e
  exact sub_eq_zero.1 e

/-- **And back**: a point of the quotient with `X ≠ (s − 1)²` comes from Laporta's curve. -/
theorem quotient_to_c4 {s X Y : K} (h : (quotientCurve s).toAffine.Equation X Y) (hX : X ≠ (s - 1) ^ 2) :
    (-4 * (s - 1) ^ 2 * Y / ((s - 1) ^ 2 - X) ^ 2) ^ 2 = c4Quartic s (4 * (s - 1) ^ 2 / ((s - 1) ^ 2 - X)) := by
  rw [WeierstrassCurve.Affine.equation_iff] at h
  change Y ^ 2 + 0 * X * Y + 0 * Y = X ^ 3 + -2 * (s ^ 2 - 6 * s - 3) * X ^ 2 + (s - 1) ^ 3 * (s - 9) * X + 0 at h
  have hD : (s - 1) ^ 2 - X ≠ 0 := sub_ne_zero.2 (Ne.symm hX)
  unfold c4Quartic
  have key : 16 * (s - 1) ^ 4 * Y ^ 2 - 4 * (s - 1) ^ 2 * (4 * (s - 1) ^ 2 - 4 * ((s - 1) ^ 2 - X)) *
      ((4 * (s - 1) ^ 2) ^ 2 - 2 * (s + 1) * (4 * (s - 1) ^ 2) * ((s - 1) ^ 2 - X) + (s - 1) ^ 2 * ((s - 1) ^ 2 - X) ^ 2) =
      16 * (s - 1) ^ 4 * (Y ^ 2 - (X ^ 3 - 2 * (s ^ 2 - 6 * s - 3) * X ^ 2 + (s - 1) ^ 3 * (s - 9) * X)) := by ring
  have hh : Y ^ 2 - (X ^ 3 - 2 * (s ^ 2 - 6 * s - 3) * X ^ 2 + (s - 1) ^ 3 * (s - 9) * X) = 0 := by linear_combination h
  rw [hh, mul_zero] at key
  rw [← sub_eq_zero]
  have e : (-4 * (s - 1) ^ 2 * Y / ((s - 1) ^ 2 - X) ^ 2) ^ 2 -
      4 * (s - 1) ^ 2 / ((s - 1) ^ 2 - X) * (4 * (s - 1) ^ 2 / ((s - 1) ^ 2 - X) - 4) *
        ((4 * (s - 1) ^ 2 / ((s - 1) ^ 2 - X)) ^ 2 - 2 * (s + 1) * (4 * (s - 1) ^ 2 / ((s - 1) ^ 2 - X)) + (s - 1) ^ 2) =
      (16 * (s - 1) ^ 4 * Y ^ 2 - 4 * (s - 1) ^ 2 * (4 * (s - 1) ^ 2 - 4 * ((s - 1) ^ 2 - X)) *
        ((4 * (s - 1) ^ 2) ^ 2 - 2 * (s + 1) * (4 * (s - 1) ^ 2) * ((s - 1) ^ 2 - X) + (s - 1) ^ 2 * ((s - 1) ^ 2 - X) ^ 2)) /
        ((s - 1) ^ 2 - X) ^ 4 := by
    field_simp; ring
  rw [e, key, zero_div]

/-- **The quotient has the `j` of the sunrise curve at `(s − 9)/(s − 1)`**, as `c₄³ Δ' = c₄'³ Δ`. -/
theorem quotient_same_j {s : K} (hs : s - 1 ≠ 0) :
    (quotientCurve s).c₄ ^ 3 * (curve ((s - 9) / (s - 1))).Δ = (curve ((s - 9) / (s - 1))).c₄ ^ 3 * (quotientCurve s).Δ := by
  rw [quotient_c₄, quotient_Δ, curve_c₄, curve_Δ]
  field_simp
  ring

/-! ## 4. The theorem -/

/-- **The equal-mass sunrise is the curve of `X₁(6)`; Laporta's four-loop curve is its 2-isogenous quotient.** Over any field with
`2 ≠ 0`, at a momentum `t = p²/m²` off the Landau points: the graph cubic maps to `E_t`; `E_t` is singular exactly at `p² = 0, m², 9m²`;
on the shell the cubic is three lines; `P = (4t, 4t(t − 1))` has order 6, so `(E_t, P)` is a point of the FLT tree's moduli of level
6 with the stated `j`; the 2-isogeny takes `E_t` to its quotient `E'_t`; Laporta's curve at `s = t` maps onto `E'_t`; and `E'_t` has
the `j` of `E_{(t − 9)/(t − 1)}`. -/
theorem sunrise_is_X1_6 [DecidableEq K] (h2 : (2 : K) ≠ 0) {t : K} (h0 : t ≠ 0) (h1 : t ≠ 1) (h9 : t ≠ 9) :
    (∀ a b c : K, sunrise t a b c = 0 → a ≠ 0 → b ≠ 0 → c ≠ 0 →
      (curve t).toAffine.Equation (-4 * symU a b c / c ^ 2) (4 * (a - b) * symU a b c * (a + c) * (b + c) / (a * b * c ^ 3))) ∧
    (∀ u : K, (curve u).Δ = 0 ↔ u = 0 ∨ u = 1 ∨ u = 9) ∧
    (∀ a b c : K, sunrise 1 a b c = (a + b) * (b + c) * (c + a)) ∧
    addOrderOf (pointP h2 h0 h1 h9) = 6 ∧
    ModularCurve.ModuliPoint.j (Quot.mk _ (sunrisePair h2 h0 h1 h9) : ModularCurve.ModuliPoint 6 K) =
      (t - 3) ^ 3 * (t ^ 3 - 9 * t ^ 2 + 3 * t - 3) ^ 3 / (t ^ 2 * (t - 1) ^ 3 * (t - 9)) ∧
    (∀ x y : K, (curve t).toAffine.Equation x y → x ≠ 0 →
      (quotientCurve t).toAffine.Equation (y ^ 2 / x ^ 2) (y * (16 * t - x ^ 2) / x ^ 2)) ∧
    (∀ b w : K, w ^ 2 = c4Quartic t b → b ≠ 0 →
      (quotientCurve t).toAffine.Equation ((t - 1) ^ 2 * (b - 4) / b) (-4 * (t - 1) ^ 2 * w / b ^ 2)) ∧
    (quotientCurve t).c₄ ^ 3 * (curve ((t - 9) / (t - 1))).Δ = (curve ((t - 9) / (t - 1))).c₄ ^ 3 * (quotientCurve t).Δ :=
  ⟨fun _ _ _ h ha hb hc => sunrise_to_curve h ha hb hc, singular_iff h2, shell_three_lines, addOrderOf_six h2 h0 h1 h9,
    sunrise_j h2 h0 h1 h9, fun _ _ h hx => two_isogeny h hx, fun _ _ h hb => c4_to_quotient h hb,
    quotient_same_j (sub_ne_zero.2 h1)⟩

end RH.Sunrise

end
