import Mathlib

/-!
# Points of `y² = x³ + Ax + B` over a finite field, and the quadratic twist

Over a finite field of odd characteristic, `#E(𝔽_q) = q + 1 + ∑ₓ χ(x³ + Ax + B)` (`card_shortCurve`), from
`#{y : y² = a} = χ(a) + 1` (Mathlib's `quadraticChar_card_sqrts`). With `x ↦ dx`, `x³ − d²x = d³(x³ − x)`, so the trace of
`y² = x³ − d²x` is `χ(d)` times that of `y² = x³ − x` (`trace_twist`). The quadratic character is carried by field
isomorphisms (`quadraticChar_map`).
-/

set_option autoImplicit false

open WeierstrassCurve

namespace RH.CongruentNumber

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `y² = x³ + Ax + B`. -/
def shortCurve (A B : F) : WeierstrassCurve F := ⟨0, 0, 0, A, B⟩

omit [Fintype F] [DecidableEq F] in
theorem shortCurve_equation (A B x y : F) :
    (shortCurve A B).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + A * x + B := by
  rw [Affine.equation_iff]; simp [shortCurve]

/-- `#{(x, y) : y² = g(x)} = ∑ₓ (χ(g x) + 1)`. -/
theorem card_sqrt_pairs (hF : ringChar F ≠ 2) (g : F → F) :
    (Fintype.card {p : F × F // p.2 ^ 2 = g p.1} : ℤ) = ∑ x : F, (quadraticChar F (g x) + 1) := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← quadraticChar_card_sqrts hF (g x), Finset.sum_boole]
  congr 2
  ext y; simp

omit [DecidableEq F] in
theorem card_point_nonsingular (W : WeierstrassCurve F) :
    Nat.card W.toAffine.Point = Nat.card {xy : F × F // W.toAffine.Nonsingular xy.1 xy.2} + 1 := by
  classical
  rw [Nat.card_congr (Affine.nonsingularPointEquiv _)]
  show Nat.card (Option _) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Nat.card_eq_fintype_card]

/-- **Points of `y² = x³ + Ax + B` over a finite field of odd characteristic**: `q + 1 + ∑ₓ χ(x³ + Ax + B)`. -/
theorem card_shortCurve (hF : ringChar F ≠ 2) (A B : F) [(shortCurve A B).IsElliptic] :
    (Nat.card (shortCurve A B).toAffine.Point : ℤ) =
      Fintype.card F + 1 + ∑ x : F, quadraticChar F (x ^ 3 + A * x + B) := by
  classical
  rw [card_point_nonsingular]
  have e : {xy : F × F // (shortCurve A B).toAffine.Nonsingular xy.1 xy.2} ≃
      {p : F × F // p.2 ^ 2 = p.1 ^ 3 + A * p.1 + B} :=
    Equiv.subtypeEquivRight fun xy => by
      rw [← Affine.equation_iff_nonsingular, shortCurve_equation]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  push_cast
  rw [card_sqrt_pairs hF (fun x => x ^ 3 + A * x + B), Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

/-- The trace `q + 1 − #E(𝔽_q)`. -/
noncomputable def trace (W : WeierstrassCurve F) : ℤ := Fintype.card F + 1 - Nat.card W.toAffine.Point

theorem trace_shortCurve (hF : ringChar F ≠ 2) (A B : F) [(shortCurve A B).IsElliptic] :
    trace (shortCurve A B) = -∑ x : F, quadraticChar F (x ^ 3 + A * x + B) := by
  rw [trace, card_shortCurve hF]; ring

/-- **The quadratic twist on traces**: for `d ≠ 0`, `a(y² = x³ − d²x) = χ(d) a(y² = x³ − x)`. -/
theorem trace_twist (hF : ringChar F ≠ 2) {d : F} (hd : d ≠ 0)
    [(shortCurve (-d ^ 2) (0 : F)).IsElliptic] [(shortCurve (-1 : F) 0).IsElliptic] :
    trace (shortCurve (-d ^ 2) (0 : F)) = quadraticChar F d * trace (shortCurve (-1 : F) 0) := by
  rw [trace_shortCurve hF, trace_shortCurve hF]
  have hd3 : quadraticChar F d ^ 3 = quadraticChar F d := by
    rw [pow_succ, quadraticChar_sq_one hd, one_mul]
  have hsum : ∑ x : F, quadraticChar F (x ^ 3 + -d ^ 2 * x + 0) =
      ∑ x : F, quadraticChar F d * quadraticChar F (x ^ 3 + -1 * x + 0) := by
    refine Fintype.sum_equiv (Equiv.mulLeft₀ d hd).symm _ _ fun x => ?_
    have hx : x = d * (Equiv.mulLeft₀ d hd).symm x := by simp [Equiv.mulLeft₀, hd]
    conv_lhs => rw [hx]
    rw [show (d * (Equiv.mulLeft₀ d hd).symm x) ^ 3 + -d ^ 2 * (d * (Equiv.mulLeft₀ d hd).symm x) + 0 =
      d ^ 3 * (((Equiv.mulLeft₀ d hd).symm x) ^ 3 + -1 * (Equiv.mulLeft₀ d hd).symm x + 0) by ring,
      map_mul, map_pow, hd3]
  rw [hsum, ← Finset.mul_sum]
  ring

/-- The quadratic character is carried by ring isomorphisms of finite fields. -/
theorem quadraticChar_map {F' : Type*} [Field F'] [Fintype F'] [DecidableEq F'] (φ : F ≃+* F') (a : F) :
    quadraticChar F' (φ a) = quadraticChar F a := by
  rw [quadraticChar_apply, quadraticChar_apply, quadraticCharFun, quadraticCharFun]
  have h0 : φ a = 0 ↔ a = 0 := map_eq_zero_iff φ φ.injective
  have hs : IsSquare (φ a) ↔ IsSquare a := by
    constructor
    · rintro ⟨r, hr⟩; exact ⟨φ.symm r, by apply φ.injective; simp [hr]⟩
    · rintro ⟨r, hr⟩; exact ⟨φ r, by rw [hr, map_mul]⟩
  simp only [h0, hs]

end RH.CongruentNumber
