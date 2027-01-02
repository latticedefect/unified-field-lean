import Vendor.Whole.Jan01.PlaneSeven.ReductionTwo

/-!
# At the other prime over 2 the reduction of `ω` is the Verschiebung

Tom, 2027-01-01: "prove the reduction at the other prime is the Verschiebung".

`2 = α ᾱ` in `ℤ[α]`, `α² − α + 2 = 0`, `ᾱ = 1 − α`. At the prime `(2, α)` the complex multiplication `ω` reduces to the Frobenius `π` (`ReductionTwo.reduction_is_frobenius`).
At the other prime `(2, ᾱ)`, where `α ↦ 1`, the formula of `ReductionTwo` is `0/0`: its numerators and denominator all lie in `(2, ᾱ)`. Dividing out `ᾱ` twice, with
`2 = αᾱ`, `4 = α²ᾱ²` and `α + 1 = ᾱ(α − 1)`, gives the same map with the denominator `D = α²x + α − 1`:
`x ↦ (x² − α)/D`, `y ↦ (y(αx² + (α + 1)x + α²) + x³ + x² − 2x − 1)/D²`.
Its coefficients are in `ℤ[α]` and at `α = 1` in characteristic 2 it is `x ↦ (x² + 1)/x`, `y ↦ (y(x² + 1) + x³ + x² + 1)/x²`: **the Verschiebung** `V = 1 − π`, the dual of the
Frobenius, separable, with kernel the point `(0, 1)`.

**Used by name.** `RH.PlaneSeven.omega_formula` (the tree's `ω` on 49a1, with `ω² − ω + 2 = 0`), `frobenius_two`, `formula_map`, `E49_map`; Mathlib's group law
(`Affine.Point.add_of_X_ne`, `add_self_of_Y_ne`, `slope_of_X_ne`, `slope_of_Y_ne`).

**Proved here.**
* `Dp`, `Xp`, `Yp`: the formula at `(2, ᾱ)`; **`forms_agree`**: `w = ᾱ² D`, `Xn = ᾱ² Xp`, `Yn = ᾱ⁴ Yp` modulo `α² − α + 2`; **`omega_formula'`**: so in every characteristic
  but 2 the tree's `ω` is also given by `Dp, Xp, Yp`, wherever `D ≠ 0`.
* `red2'`: the reduction `ℤ[α] → 𝔽₂` at `(2, ᾱ)`, `α ↦ 1`, with `ᾱ ↦ 0` and `2 ↦ 0` (`red2'_prime`).
* `verschiebung = 1 − π` on the points of 49a1 over a field of characteristic 2; **`verschiebung_dual`**: `Vπ = πV = 2`, from `π² − π + 2 = 0`.
* **`verschiebung_formula`**: for every point `(x, y)` with `x ≠ 0`, `V(x, y)` is the point `(X, Y)` with `D X = Xp`, `D² Y = Yp` at `α = 1`: the chord through `(x, y)` and
  `−π(x, y) = (x², y² + x²)` when `x ≠ 1`, the tangent at `(1, y)` when `x = 1` (there `−π P = P` and `V P = 2P = (0, 1)`). The identities are exact combinations of the slope, the
  curve and `2 = 0`. **`verschiebung_kernel`**: at `x = 0`, where `D = 0`, the point is `(0, 1)` and `V` kills it.
* **`reduction_is_verschiebung`**: the statements together.

**Triviality and what is not here.** As in `ReductionTwo`, the reduction is of the formula with integral coefficients; no Néron model is built. So the two primes over 2 see `ω`
as the two factors of `2 = πV`: at `(2, α)` the Frobenius, at `(2, ᾱ)` the Verschiebung.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneSeven

open WeierstrassCurve Polynomial

/-! ## The formula at `(2, ᾱ)` -/

section formula

variable {R : Type*} [CommRing R]

/-- The denominator at `(2, ᾱ)`, `D = α²x + α − 1`. -/
def Dp (a x : R) : R := a ^ 2 * x + a - 1

/-- The numerator of the `x`-coordinate, `x² − α`. -/
def Xp (a x : R) : R := x ^ 2 - a

/-- The numerator of the `y`-coordinate, `y(αx² + (α + 1)x + α²) + x³ + x² − 2x − 1`. -/
def Yp (a x y : R) : R := y * (a * x ^ 2 + (a + 1) * x + a ^ 2) + (x ^ 3 + x ^ 2 - 2 * x - 1)

theorem formula_map' {S : Type*} [CommRing S] (f : R →+* S) (a x y : R) :
    f (Dp a x) = Dp (f a) (f x) ∧ f (Xp a x) = Xp (f a) (f x) ∧ f (Yp a x y) = Yp (f a) (f x) (f y) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Dp, Xp, Yp, map_ofNat]

/-- **The two forms agree**: `w = ᾱ² D`, `Xn = ᾱ² Xp`, `Yn = ᾱ⁴ Yp`. -/
theorem forms_agree {a : R} (ha : a ^ 2 - a + 2 = 0) (x y : R) :
    wD a x = (1 - a) ^ 2 * Dp a x ∧ Xn a x = (1 - a) ^ 2 * Xp a x ∧ Yn a x y = (1 - a) ^ 4 * Yp a x y := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [wD, Dp]
    linear_combination (-x * a ^ 2 + (x - 1) * a + 2 * x + 2) * ha
  · simp only [Xn, Xp]
  · simp only [Yn, Yp]
    linear_combination (-y * a ^ 4 + (-x ^ 2 * y - x * y + 3 * y) * a ^ 3 + (3 * x ^ 2 * y + 3 * x * y - 3 * y) * a ^ 2 +
      (-3 * x ^ 2 * y - 3 * x * y + y) * a + x ^ 2 * y + x * y) * ha

end formula

/-- **The tree's `ω` in the form at `(2, ᾱ)`.** -/
theorem omega_formula' {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] (h2 : (2 : κ) ≠ 0) {a : κ} (ha : a ^ 2 - a + 2 = 0)
    [(RH.OggShtuka.cm7 κ).IsElliptic] :
    ∃ ω : (RH.OggShtuka.cm7 κ).toAffine.Point →+ (RH.OggShtuka.cm7 κ).toAffine.Point,
      ω ∈ WeierstrassCurve.rationalHomSet κ (RH.OggShtuka.cm7 κ) (RH.OggShtuka.cm7 κ) ∧
      (∀ P, ω (ω P) + (2 : ℤ) • P = ω P) ∧
      ∀ (x y : κ) (h : (RH.OggShtuka.cm7 κ).toAffine.Nonsingular (4 * x - 1) (8 * y + 4 * x)), Dp a x ≠ 0 →
        ∃ (X Y : κ) (h' : (RH.OggShtuka.cm7 κ).toAffine.Nonsingular (4 * X - 1) (8 * Y + 4 * X)),
          ω (.some _ _ h) = .some _ _ h' ∧ Dp a x * X = Xp a x ∧ Dp a x ^ 2 * Y = Yp a x y := by
  obtain ⟨ω, hωr, hrel, hf⟩ := omega_formula h2 ha
  have hab : (1 - a) ≠ 0 := by
    intro h0
    apply h2
    have : a = 1 := by linear_combination -h0
    subst this
    linear_combination ha
  refine ⟨ω, hωr, hrel, fun x y h hD => ?_⟩
  obtain ⟨fw, fX, fY⟩ := forms_agree ha x y
  obtain ⟨X, Y, h', e, hX, hY⟩ := hf x y h (by rw [fw]; exact mul_ne_zero (pow_ne_zero 2 hab) hD)
  refine ⟨X, Y, h', e, ?_, ?_⟩
  · have h1 : (1 - a) ^ 2 * (Dp a x * X - Xp a x) = 0 := by linear_combination hX - X * fw + fX
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 hab))
  · have h1 : (1 - a) ^ 4 * (Dp a x ^ 2 * Y - Yp a x y) = 0 := by
      linear_combination hY - Y * (wD a x + (1 - a) ^ 2 * Dp a x) * fw + fY
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero 4 hab))

/-- The reduction at the prime `(2, ᾱ)`: `α ↦ 1`. -/
def red2' : ZAlpha →+* ZMod 2 := AdjoinRoot.lift (Int.castRingHom (ZMod 2)) 1 (by simp; rfl)

theorem red2'_prime : red2' (AdjoinRoot.root _) = 1 ∧ red2' (1 - AdjoinRoot.root _) = 0 ∧ red2' 2 = 0 := by
  have h : red2' (AdjoinRoot.root _) = 1 := AdjoinRoot.lift_root _
  refine ⟨h, by rw [map_sub, map_one, h, sub_self], by rw [map_ofNat]; rfl⟩

/-! ## The Verschiebung of 49a1 in characteristic 2 -/

section at2

variable {k : Type} [Field k] [DecidableEq k] [Algebra (ZMod 2) k]

/-- **The Verschiebung** `V = 1 − π`. -/
def verschiebung : AddMonoid.End ((E49 (ZMod 2)).baseChange k).toAffine.Point := 1 - WeilPos.frobeniusPoint k (E49 (ZMod 2))

theorem verschiebung_apply (P : ((E49 (ZMod 2)).baseChange k).toAffine.Point) : verschiebung P = P - WeilPos.frobeniusPoint k (E49 (ZMod 2)) P := rfl

omit [DecidableEq k] in
theorem w2_a : ((E49 (ZMod 2)).baseChange k).a₁ = 1 ∧ ((E49 (ZMod 2)).baseChange k).a₂ = -1 ∧ ((E49 (ZMod 2)).baseChange k).a₃ = 0 ∧ ((E49 (ZMod 2)).baseChange k).a₄ = -2 ∧ ((E49 (ZMod 2)).baseChange k).a₆ = -1 := by
  rw [show (E49 (ZMod 2)).baseChange k = E49 k from E49_map _]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

omit [DecidableEq k] in
theorem w2_eqn {x y : k} (h : ((E49 (ZMod 2)).baseChange k).toAffine.Nonsingular x y) : y ^ 2 + x * y = x ^ 3 - x ^ 2 - 2 * x - 1 := by
  have e := (((E49 (ZMod 2)).baseChange k).toAffine.equation_iff x y).1 h.1
  obtain ⟨h1, h2, h3, h4, h6⟩ := w2_a (k := k)
  rw [h1, h2, h3, h4, h6] at e
  linear_combination e

omit [DecidableEq k] in
theorem pt_eq {X Y X' Y' : k} (h₁ : ((E49 (ZMod 2)).baseChange k).toAffine.Nonsingular X Y) (h₂ : ((E49 (ZMod 2)).baseChange k).toAffine.Nonsingular X' Y') (e1 : X = X') (e2 : Y = Y') :
    (Affine.Point.some X Y h₁ : ((E49 (ZMod 2)).baseChange k).toAffine.Point) = .some X' Y' h₂ := by
  subst e1 e2
  rfl

theorem frob_some {x y : k} (h : ((E49 (ZMod 2)).baseChange k).toAffine.Nonsingular x y) :
    ∃ H : ((E49 (ZMod 2)).baseChange k).toAffine.Nonsingular (x ^ 2) (y ^ 2), WeilPos.frobeniusPoint k (E49 (ZMod 2)) (.some x y h) = .some _ _ H := by
  have hc : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  obtain ⟨H, hH⟩ : ∃ H, WeilPos.frobeniusPoint k (E49 (ZMod 2)) (.some x y h) =
      .some (x ^ Fintype.card (ZMod 2)) (y ^ Fintype.card (ZMod 2)) H := ⟨_, rfl⟩
  have e1 : x ^ Fintype.card (ZMod 2) = x ^ 2 := by rw [hc]
  have e2 : y ^ Fintype.card (ZMod 2) = y ^ 2 := by rw [hc]
  exact ⟨e1 ▸ e2 ▸ H, hH.trans (pt_eq _ _ e1 e2)⟩

/-- **The kernel**: at `x = 0` the point is `(0, 1)`, fixed by the Frobenius, and `V` kills it. -/
theorem verschiebung_kernel {y : k} (h : ((E49 (ZMod 2)).baseChange k).toAffine.Nonsingular 0 y) : y = 1 ∧ verschiebung (.some 0 y h) = 0 := by
  have h2 := two_eq_zero_k (k := k)
  have e := w2_eqn h
  have hy : y = 1 := by
    have : (y - 1) ^ 2 = 0 := by linear_combination e - y * h2
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  refine ⟨hy, ?_⟩
  obtain ⟨H, hF⟩ := frob_some h
  rw [verschiebung_apply, hF, sub_eq_zero]
  exact pt_eq _ _ (by ring) (by rw [hy]; ring)

/-- **The Verschiebung is the reduced formula**: for `x ≠ 0`, `V(x, y) = (X, Y)` with `D X = Xp`, `D² Y = Yp` at `α = 1`. -/
theorem verschiebung_formula {x y : k} (h : ((E49 (ZMod 2)).baseChange k).toAffine.Nonsingular x y) (hx : x ≠ 0) :
    ∃ (X Y : k) (h' : ((E49 (ZMod 2)).baseChange k).toAffine.Nonsingular X Y), verschiebung (.some x y h) = .some X Y h' ∧
      Dp 1 x * X = Xp 1 x ∧ Dp 1 x ^ 2 * Y = Yp 1 x y := by
  have h2 := two_eq_zero_k (k := k)
  have e := w2_eqn h
  obtain ⟨a1, a2, a3, a4, a6⟩ := w2_a (k := k)
  obtain ⟨H, hF⟩ := frob_some h
  rw [verschiebung_apply]
  by_cases hx1 : x = 1
  · subst hx1
    -- `−πP = P`, and `V P = 2P`
    have hnegF : -WeilPos.frobeniusPoint k (E49 (ZMod 2)) (.some 1 y h) = .some 1 y h := by
      rw [hF, Affine.Point.neg_some]
      refine pt_eq _ _ (by ring) ?_
      simp only [Affine.negY, a1, a3]
      linear_combination -e + h2
    rw [sub_eq_add_neg, hnegF]
    have hd : y - ((E49 (ZMod 2)).baseChange k).toAffine.negY 1 y ≠ 0 := by
      simp only [Affine.negY, a1, a3]
      intro hc
      exact one_ne_zero (α := k) (by linear_combination hc - y * h2)
    have hy : y ≠ ((E49 (ZMod 2)).baseChange k).toAffine.negY 1 y := fun hc => hd (sub_eq_zero.2 hc)
    rw [Affine.Point.add_self_of_Y_ne hy]
    refine ⟨_, _, _, rfl, ?_, ?_⟩ <;>
    · have hL : ((E49 (ZMod 2)).baseChange k).toAffine.slope 1 1 y y * (y - ((E49 (ZMod 2)).baseChange k).toAffine.negY 1 y) =
          3 * 1 ^ 2 + 2 * ((E49 (ZMod 2)).baseChange k).a₂ * 1 + ((E49 (ZMod 2)).baseChange k).a₄ - ((E49 (ZMod 2)).baseChange k).a₁ * y := by
        rw [Affine.slope_of_Y_ne rfl hy, div_mul_cancel₀ _ hd]
      have hd' : (2 * y + 1 : k) ≠ 0 := by
        intro hc
        exact one_ne_zero (α := k) (by linear_combination hc - y * h2)
      generalize ((E49 (ZMod 2)).baseChange k).toAffine.slope 1 1 y y = L at hL ⊢
      simp only [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, a1, a2, a3, a4] at hL ⊢
      have hL' : L * (2 * y + 1) = -1 - y := by linear_combination hL
      first
      | (have h1 : (2 * y + 1) ^ 2 * (Dp 1 1 * (L ^ 2 + 1 * L - -1 - 1 - 1) - Xp 1 1) = 0 := by
            simp only [Dp, Xp]
            linear_combination (2 * L * y + L + y) * hL' + (-5) * e + 7 * h2
         exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 hd')))
      | (have h1 : (2 * y + 1) ^ 3 * (Dp 1 1 ^ 2 * (-(L * (L ^ 2 + 1 * L - -1 - 1 - 1 - 1) + y) - 1 * (L ^ 2 + 1 * L - -1 - 1 - 1) - 0) -
            Yp 1 1 y) = 0 := by
            simp only [Dp, Yp]
            linear_combination (-4*L^2*y^2 - 4*L^2*y - L^2 - 6*L*y^2 - 5*L*y - L + 7*y^2 + 8*y + 2) * hL' +
              (-40*y^2 - 11*y + 110) * e + (-40*y - 165) * h2
         exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero 3 hd')))
  · -- the chord through `P` and `−πP = (x², y² + x²)`
    have hne : x ≠ x ^ 2 := by
      intro hc
      have : x * (1 - x) = 0 := by linear_combination hc
      rcases mul_eq_zero.1 this with h0 | h0
      · exact hx h0
      · exact hx1 (by linear_combination -h0)
    have hd : x - x ^ 2 ≠ 0 := sub_ne_zero.2 hne
    rw [sub_eq_add_neg, hF, Affine.Point.neg_some, Affine.Point.add_of_X_ne hne]
    refine ⟨_, _, _, rfl, ?_, ?_⟩ <;>
    · have hL : ((E49 (ZMod 2)).baseChange k).toAffine.slope x (x ^ 2) y (((E49 (ZMod 2)).baseChange k).toAffine.negY (x ^ 2) (y ^ 2)) * (x - x ^ 2) =
          y - ((E49 (ZMod 2)).baseChange k).toAffine.negY (x ^ 2) (y ^ 2) := by
        rw [Affine.slope_of_X_ne hne, div_mul_cancel₀ _ hd]
      generalize ((E49 (ZMod 2)).baseChange k).toAffine.slope x (x ^ 2) y (((E49 (ZMod 2)).baseChange k).toAffine.negY (x ^ 2) (y ^ 2)) = L at hL ⊢
      simp only [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, a1, a2, a3] at hL ⊢
      have hL' : L * (x - x ^ 2) = y + y ^ 2 + x ^ 2 := by linear_combination hL
      first
      | (have h1 : (x - x ^ 2) ^ 2 * (Dp 1 x * (L ^ 2 + 1 * L - -1 - x - x ^ 2) - Xp 1 x) = 0 := by
            simp only [Dp, Xp]
            linear_combination (-L*x^3 + L*x^2 + x^2 + x*y^2 + x*y) * hL' +
              (x^4 + x^3 - x^2*y - 3*x^2 + x*y^2 + 2*x*y) * e +
              (-x^5*y - x^5 + x^4*y - x^4 + 2*x^3*y + 2*x^3 - x^2*y + 2*x^2 - x*y) * h2
         exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 hd)))
      | (have h1 : (x - x ^ 2) ^ 3 * (Dp 1 x ^ 2 * (-(L * (L ^ 2 + 1 * L - -1 - x - x ^ 2 - x) + y) - 1 * (L ^ 2 + 1 * L - -1 - x - x ^ 2) - 0) -
            Yp 1 x y) = 0 := by
            simp only [Dp, Yp]
            linear_combination (-L^2*x^6 + 2*L^2*x^5 - L^2*x^4 - L*x^6 + 3*L*x^5 + L*x^4*y^2 + L*x^4*y - 2*L*x^4 - L*x^3*y^2 -
              L*x^3*y + x^8 - 4*x^6 + 4*x^5 - 2*x^4 - 2*x^3*y^2 - 2*x^3*y - x^2*y^4 - 2*x^2*y^3 - x^2*y^2) * hL' +
              (-2*x^7 + 2*x^6*y + 5*x^6 - x^5*y^2 - 3*x^5*y + 4*x^5 - x^4*y^2 - 4*x^4*y - 9*x^4 + x^3*y^3 + 3*x^3*y^2 + 3*x^3*y -
              3*x^3 - x^2*y^4 - 3*x^2*y^3 - 2*x^2*y^2 + 2*x^2*y + 2*x^2) * e +
              (-x^10 + x^9*y + 5*x^9 - x^8 - 7*x^7*y - 12*x^7 + 2*x^6*y + x^6 + 11*x^5*y + 7*x^5 - x^4*y + 6*x^4 - 5*x^3*y - x^2*y -
              x^2) * h2
         exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (pow_ne_zero 3 hd)))

/-- **`V` is the dual of the Frobenius**: `Vπ = πV = 2`. -/
theorem verschiebung_dual [IsAlgClosed k] [Algebra.IsAlgebraic (ZMod 2) k] :
    verschiebung (k := k) * WeilPos.frobeniusPoint k (E49 (ZMod 2)) = 2 ∧ WeilPos.frobeniusPoint k (E49 (ZMod 2)) * verschiebung (k := k) = 2 := by
  have e : WeilPos.frobeniusPoint k (E49 (ZMod 2)) * WeilPos.frobeniusPoint k (E49 (ZMod 2)) =
      WeilPos.frobeniusPoint k (E49 (ZMod 2)) - 2 := eq_sub_of_add_eq frobenius_two
  constructor
  · rw [verschiebung, sub_mul, one_mul, e]
    abel
  · rw [verschiebung, mul_sub, mul_one, e]
    abel

end at2

/-- **At the other prime over 2 the reduction of `ω` is the Verschiebung.** The formula of `ω` in the form at `(2, ᾱ)` has coefficients in `ℤ[α]`; in every characteristic but 2
it is the tree's complex multiplication; reduced at `(2, ᾱ)`, `α ↦ 1`, it is `V = 1 − π`, the dual of the Frobenius. -/
theorem reduction_is_verschiebung :
    (red2' (AdjoinRoot.root _) = 1 ∧ red2' (1 - AdjoinRoot.root _) = 0 ∧ red2' 2 = 0) ∧
    (∀ (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] (_ : (2 : κ) ≠ 0) (a : κ) (_ : a ^ 2 - a + 2 = 0)
      [(RH.OggShtuka.cm7 κ).IsElliptic],
      ∃ ω : (RH.OggShtuka.cm7 κ).toAffine.Point →+ (RH.OggShtuka.cm7 κ).toAffine.Point,
        ω ∈ WeierstrassCurve.rationalHomSet κ (RH.OggShtuka.cm7 κ) (RH.OggShtuka.cm7 κ) ∧
        (∀ P, ω (ω P) + (2 : ℤ) • P = ω P) ∧
        ∀ (x y : κ) (h : (RH.OggShtuka.cm7 κ).toAffine.Nonsingular (4 * x - 1) (8 * y + 4 * x)), Dp a x ≠ 0 →
          ∃ (X Y : κ) (h' : (RH.OggShtuka.cm7 κ).toAffine.Nonsingular (4 * X - 1) (8 * Y + 4 * X)),
            ω (.some _ _ h) = .some _ _ h' ∧ Dp a x * X = Xp a x ∧ Dp a x ^ 2 * Y = Yp a x y) ∧
    (∀ (k : Type) [Field k] [DecidableEq k] [Algebra (ZMod 2) k] (x y : k)
      (h : ((E49 (ZMod 2)).baseChange k).toAffine.Nonsingular x y), x ≠ 0 →
      let a : k := algebraMap (ZMod 2) k (red2' (AdjoinRoot.root _))
      ∃ (X Y : k) (h' : ((E49 (ZMod 2)).baseChange k).toAffine.Nonsingular X Y), verschiebung (k := k) (.some x y h) = .some X Y h' ∧
        Dp a x * X = Xp a x ∧ Dp a x ^ 2 * Y = Yp a x y) ∧
    (∀ (k : Type) [Field k] [DecidableEq k] [Algebra (ZMod 2) k] [IsAlgClosed k] [Algebra.IsAlgebraic (ZMod 2) k],
      verschiebung (k := k) * WeilPos.frobeniusPoint k (E49 (ZMod 2)) = 2 ∧ WeilPos.frobeniusPoint k (E49 (ZMod 2)) * verschiebung (k := k) = 2) := by
  refine ⟨red2'_prime, fun κ _ _ _ h2 a ha _ => omega_formula' h2 ha, ?_, fun _ _ _ _ _ _ => verschiebung_dual⟩
  intro k _ _ _ x y h hx
  simp only [red2'_prime.1, map_one]
  exact verschiebung_formula h hx

end RH.PlaneSeven
