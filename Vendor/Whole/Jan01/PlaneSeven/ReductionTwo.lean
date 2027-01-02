import Vendor.Whole.Jan01.PlaneSeven.FrobeniusTwo

/-!
# The reduction of `ω` at 2 is the Frobenius

Tom, 2027-01-01: "prove the reduction of ω at 2 is the Frobenius".

`ω` is the complex multiplication of the `−7` curve, `ω² − ω + 2 = 0`, the image of the loop of cell 12 (`FrobeniusTwo.omega_is_loop`). The tree builds it on `cm7` as Vélu's
2-isogeny with kernel `(t, 0)`, then a scaling by `u` (`RH.OggShtuka.cm7_omega`). Take `t = α − 4` and `u = α`, where `α² − α + 2 = 0`: then `t² + 7t + 14 = α² − α + 2` and
`u² = 2 + t`. Written on the good model 49a1 (`E49`, `cm7 = (1/2, 1/4, −1/2, −1/8) • E49`, a point `(x, y)` of `E49` being the point `(4x − 1, 8y + 4x)` of `cm7`),
with `ᾱ = 1 − α` and `w = 4x + 3 − α`, it is
`x ↦ ᾱ² (x² − α) / w`, `y ↦ ᾱ³ (y (2x² + (3 − α) x + 2α) + ᾱ (x³ + x² − 2x − 1)) / w²`.
The coefficients lie in `ℤ[α]`, with no 2 in a denominator: the curve has good reduction at 2 and so does `ω`. Reducing modulo the prime `(2, α)` of `ℤ[α]` sets `α = 0`, `ᾱ = 1`,
`w = 1`, and the formula becomes `(x², y²)`: **the Frobenius**.

**Used by name.** `RH.OggShtuka.cm7_omega`, `cm7_omega_charPoly`, `charPoly_apply`; `WeilPos.frobeniusPoint`; `RH.PlaneSeven.E49`, `frobenius_two`.

**Proved here.**
* `wD`, `Xn`, `Yn`: the formula, given by integer polynomials in `α, x, y` over every commutative ring; **`formula_map`**: it commutes with every map of rings. So reducing the
  coefficients is applying a map of rings.
* **`omega_formula`**: over every algebraically closed field with `2 ≠ 0`, of any characteristic, for every root `α` of `X² − X + 2`, the tree's `ω` (a rational endomorphism with
  `ω² − ω + 2 = 0`) sends the point `(x, y)` of 49a1 to `(X, Y)` with `w X = Xn`, `w² Y = Yn`, wherever `w ≠ 0`. The identities are exact: `4α²(wX − Xn)` and
  `8α³(w²Y − Yn)` are combinations of Vélu's equations and `α² − α + 2`. **The sign.** The tree gives `ω² − sω + 2 = 0` with `s = ±1`; here `s = +1`. The point
  `P = (√−7, y₀) = (2α − 1, y₀)` of `cm7`, `y₀² = −28(3α + 2)`, has `ωP = −P` by Vélu's formula. With `s = −1` the relation would give `2P = 0`, so `y₀ = 0`, and then
  `28 = 9(α² − α + 2) − (3α − 5)(3α + 2) = 0`, impossible away from 2 and 7. (Points of order a power of 2 cannot decide `s`, which is odd.)
* `ZAlpha = ℤ[X]/(X² − X + 2)`, **`red2`**: its map to `𝔽₂` with `α ↦ 0`, whose kernel contains `2` and `α` (`red2_prime`); `toField`: its map to any field with a root `α`.
* **`omega_reduces_to_frobenius`**: over every field of characteristic 2 containing `𝔽₂`, on 49a1 the formula at `α = 0` is `w = 1`, `Xn = x²`, `Yn = y²`, and the Frobenius
  `WeilPos.frobeniusPoint` sends `(x, y)` to that point.
* **`reduction_is_frobenius`**: the statements together.

**The other prime over 2.** `2 = αᾱ`, and the prime `(2, ᾱ)` sets `α = 1`: there the formula of `ω` is `0/0`, and it is the conjugate `ω̄ = 1 − ω`, the same formula with the root
`ᾱ` (`omega_formula` holds for both roots), that reduces to the Frobenius. So at each prime over 2 the one of `ω, ω̄` in that prime reduces to the Frobenius, and the other to its
dual `1 − π` (proved in `VerschiebungTwo.reduction_is_verschiebung`).

**Triviality and what is not here.** The reduction is of the formula: the formula of the reduced curve's Frobenius is the reduction of `ω`'s. That the reduction of an endomorphism is
computed by reducing its formula is the definition for a curve with good reduction and a formula with integral coefficients; a Néron model is not built. The sign `s = +1` in
characteristic 0 and the trace `a₂ = 1` of the Frobenius at 2 (`frobenius_two`) agree, as the reduction says they must.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneSeven

open WeierstrassCurve Polynomial

/-! ## The formula of `ω` on 49a1 -/

section formula

variable {R : Type*} [CommRing R]

/-- The denominator `w = 4x + 3 − α`. -/
def wD (a x : R) : R := 4 * x + 3 - a

/-- The numerator of the `x`-coordinate, `ᾱ² (x² − α)`. -/
def Xn (a x : R) : R := (1 - a) ^ 2 * (x ^ 2 - a)

/-- The numerator of the `y`-coordinate, `ᾱ³ (y (2x² + (3 − α) x + 2α) + ᾱ (x³ + x² − 2x − 1))`. -/
def Yn (a x y : R) : R := (1 - a) ^ 3 * (y * (2 * x ^ 2 + (3 - a) * x + 2 * a) + (1 - a) * (x ^ 3 + x ^ 2 - 2 * x - 1))

/-- **The formula commutes with maps of rings**: reducing its coefficients is applying the map. -/
theorem formula_map {S : Type*} [CommRing S] (f : R →+* S) (a x y : R) :
    f (wD a x) = wD (f a) (f x) ∧ f (Xn a x) = Xn (f a) (f x) ∧ f (Yn a x y) = Yn (f a) (f x) (f y) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [wD, Xn, Yn, map_ofNat]

end formula

theorem E49_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (E49 R).map f = E49 S := by
  ext <;> simp [E49, map_ofNat]

/-! ## In every characteristic but 2: the formula is the tree's `ω` -/

/-- **The tree's complex multiplication on 49a1.** -/
theorem omega_formula {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] (h2 : (2 : κ) ≠ 0) {a : κ} (ha : a ^ 2 - a + 2 = 0)
    [(RH.OggShtuka.cm7 κ).IsElliptic] :
    ∃ ω : (RH.OggShtuka.cm7 κ).toAffine.Point →+ (RH.OggShtuka.cm7 κ).toAffine.Point,
      ω ∈ WeierstrassCurve.rationalHomSet κ (RH.OggShtuka.cm7 κ) (RH.OggShtuka.cm7 κ) ∧
      (∀ P, ω (ω P) + (2 : ℤ) • P = ω P) ∧
      ∀ (x y : κ) (h : (RH.OggShtuka.cm7 κ).toAffine.Nonsingular (4 * x - 1) (8 * y + 4 * x)), wD a x ≠ 0 →
        ∃ (X Y : κ) (h' : (RH.OggShtuka.cm7 κ).toAffine.Nonsingular (4 * X - 1) (8 * Y + 4 * X)),
          ω (.some _ _ h) = .some _ _ h' ∧ wD a x * X = Xn a x ∧ wD a x ^ 2 * Y = Yn a x y := by
  have ht : (a - 4) ^ 2 + 7 * (a - 4) + 14 = 0 := by linear_combination ha
  have hu : a ^ 2 = 2 + (a - 4) := by linear_combination ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply h2
    linear_combination ha
  have h4 : (4 : κ) ≠ 0 := by
    rw [show (4 : κ) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have h8 : (8 : κ) ≠ 0 := by
    rw [show (8 : κ) = 2 * 4 by norm_num]
    exact mul_ne_zero h2 h4
  obtain ⟨ω, hωr, hωP⟩ := RH.OggShtuka.cm7_omega h2 ht hu
  refine ⟨ω, hωr, ?_, ?_⟩
  · let ωE : AddMonoid.End ((RH.OggShtuka.cm7 κ).baseChange κ).toAffine.Point := ω
    obtain ⟨s, hs, hrel⟩ := RH.OggShtuka.cm7_omega_charPoly h2 ht ωE hωr hωP
    have hrelP : ∀ P : (RH.OggShtuka.cm7 κ).toAffine.Point, ω (ω P) - s • ω P + (2 : ℤ) • P = 0 :=
      fun P => RH.OggShtuka.charPoly_apply ωE s 2 hrel P
    rcases hs with rfl | rfl
    · intro P
      have := hrelP P
      rw [one_smul] at this
      rw [← sub_eq_zero, ← this]
      abel
    · exfalso
      -- the point `(√−7, y₀)`, on which `ω` is `−1`
      have h7 : (7 : κ) ≠ 0 := RH.OggShtuka.cm7_seven_ne_zero
      have h28 : (28 : κ) ≠ 0 := by
        rw [show (28 : κ) = 2 * 2 * 7 by norm_num]
        exact mul_ne_zero (mul_ne_zero h2 h2) h7
      obtain ⟨y0, hy0⟩ := IsAlgClosed.exists_pow_nat_eq (-28 * (3 * a + 2) : κ) two_pos
      have hE : (RH.OggShtuka.cm7 κ).toAffine.Nonsingular (2 * a - 1) y0 := by
        rw [← (RH.OggShtuka.cm7 κ).toAffine.equation_iff_nonsingular, Affine.equation_iff]
        simp only [RH.OggShtuka.cm7]
        linear_combination hy0 - 4 * (2 * a - 1) * ha
      have hw0 : (2 * a - 1) - (a - 4) ≠ 0 := by
        intro h0
        have : (2 : κ) * 7 = 0 := by linear_combination ha - (a - 4) * h0
        exact h7 ((mul_eq_zero.1 this).resolve_left h2)
      have hy0ne : y0 ≠ 0 := by
        rintro rfl
        have h32 : 3 * a + 2 = 0 := by
          have : (28 : κ) * (3 * a + 2) = 0 := by linear_combination hy0
          exact (mul_eq_zero.1 this).resolve_left h28
        exact h28 (by linear_combination 9 * ha - (3 * a - 5) * h32)
      have h22 : (2 : κ) + (a - 4) ≠ 0 := by
        rw [show (2 : κ) + (a - 4) = a ^ 2 by linear_combination -ha]
        exact pow_ne_zero 2 ha0
      obtain ⟨X7, Y7, h', e, hX, hY⟩ := hωP _ _ hE (sub_ne_zero.1 hw0)
      have hX7 : X7 = 2 * a - 1 := by
        have h1 : (2 + (a - 4)) * ((2 * a - 1) - (a - 4)) * (X7 - (2 * a - 1)) = 0 := by
          linear_combination hX - (2 * a + 1) * ha
        exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (mul_ne_zero h22 hw0))
      have hY' : a ^ 3 * (((2 * a - 1) - (a - 4)) ^ 2 * Y7) =
          y0 * (((2 * a - 1) - (a - 4)) ^ 2 + 7 * (3 * (a - 4) + 11)) := by
        rw [hY, ← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha0, one_pow, one_mul]
      have hY7 : Y7 = -y0 := by
        have h1 : a ^ 3 * ((2 * a - 1) - (a - 4)) ^ 2 * (Y7 + y0) = 0 := by
          linear_combination hY' + y0 * (a ^ 3 + 7 * a ^ 2 + 14 * a + 1) * ha
        exact eq_neg_of_add_eq_zero_left
          ((mul_eq_zero.1 h1).resolve_left (mul_ne_zero (pow_ne_zero 3 ha0) (pow_ne_zero 2 hw0)))
      subst hX7 hY7
      have hneg : ω (.some _ _ hE) = -(.some _ _ hE) := by
        rw [e, Affine.Point.neg_some]
        congr 1
        simp [WeierstrassCurve.Affine.negY, RH.OggShtuka.cm7]
      have hr := hrelP (.some _ _ hE)
      rw [hneg, map_neg, hneg, neg_neg, neg_one_zsmul, neg_neg, two_zsmul] at hr
      have hPP : (Affine.Point.some _ _ hE : (RH.OggShtuka.cm7 κ).toAffine.Point) + .some _ _ hE = 0 := by
        rw [← hr]
        abel
      have hPn := eq_neg_of_add_eq_zero_left hPP
      rw [Affine.Point.neg_some] at hPn
      have hy := (Affine.Point.some.inj hPn).2
      simp only [WeierstrassCurve.Affine.negY, RH.OggShtuka.cm7] at hy
      apply hy0ne
      have : (2 : κ) * y0 = 0 := by linear_combination hy
      exact (mul_eq_zero.1 this).resolve_left h2
  · intro x y h hw
    have hne : 4 * x - 1 ≠ a - 4 := by
      intro e
      apply hw
      simp only [wD]
      linear_combination e
    obtain ⟨X7, Y7, h', e, hX, hY⟩ := hωP _ _ h hne
    obtain ⟨X, rfl⟩ : ∃ X, X7 = 4 * X - 1 := ⟨(X7 + 1) / 4, by field_simp; ring⟩
    obtain ⟨Y, rfl⟩ : ∃ Y, Y7 = 8 * Y + 4 * X := ⟨(Y7 - 4 * X) / 8, by field_simp; ring⟩
    refine ⟨X, Y, h', e, ?_, ?_⟩
    · have h1 : (4 * a ^ 2) * (wD a x * X - Xn a x) = 0 := by
        simp only [wD, Xn]
        linear_combination hX + (-4*X*a + 16*X*x + 12*X + 4*a^3 - 4*a^2*x^2 - 4*a^2 + 4*a*x^2 - 8*a + 8*x^2 - 1) * ha
      have := (mul_eq_zero.1 h1).resolve_left (mul_ne_zero h4 (pow_ne_zero 2 ha0))
      linear_combination this
    · have hY' : a ^ 3 * ((4 * x - 1 - (a - 4)) ^ 2 * (8 * Y + 4 * X)) =
          (8 * y + 4 * x) * ((4 * x - 1 - (a - 4)) ^ 2 + 7 * (3 * (a - 4) + 11)) := by
        rw [hY, ← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha0, one_pow, one_mul]
      have h1 : (8 * a ^ 3) * (wD a x ^ 2 * Y - Yn a x y) = 0 := by
        simp only [wD, Yn]
        linear_combination hY' - a * (4 * x + 3 - a) * hX + (-4*X*a^3 + 32*X*a^2*x + 24*X*a^2 - 64*X*a*x^2 - 96*X*a*x - 36*X*a -
          8*a^5*x^3 - 8*a^5*x^2 - 8*a^5*x*y + 16*a^5*x + 16*a^5*y + 8*a^5 + 24*a^4*x^3 + 16*a^4*x^2*y + 24*a^4*x^2 + 40*a^4*x*y -
          48*a^4*x - 32*a^4*y - 24*a^4 - 8*a^3*x^3 - 32*a^3*x^2*y - 8*a^3*x^2 - 40*a^3*x*y + 16*a^3*x - 16*a^3*y + 8*a^3 -
          24*a^2*x^3 - 16*a^2*x^2*y - 24*a^2*x^2 - 40*a^2*x*y + 48*a^2*x + 32*a^2*y + 23*a^2 - 16*a*x^3 + 32*a*x^2*y - 16*a*x^2 +
          16*a*x*y + 36*a*x + 64*a*y + 3*a + 32*x^3 + 64*x^2*y + 48*x^2 + 96*x*y + 4*x + 8*y) * ha
      have := (mul_eq_zero.1 h1).resolve_left (mul_ne_zero h8 (pow_ne_zero 3 ha0))
      linear_combination this

/-! ## The ring `ℤ[α]` and its primes over 2 -/

/-- `ℤ[α]`, `α² − α + 2 = 0`: the ring of integers of `ℚ(√−7)`. -/
abbrev ZAlpha : Type := AdjoinRoot (X ^ 2 - X + 2 : ℤ[X])

/-- The reduction at the prime `(2, α)`: `α ↦ 0`. -/
def red2 : ZAlpha →+* ZMod 2 := AdjoinRoot.lift (Int.castRingHom (ZMod 2)) 0 (by simp; rfl)

theorem red2_prime : red2 (AdjoinRoot.root _) = 0 ∧ red2 2 = 0 :=
  ⟨AdjoinRoot.lift_root _, by rw [map_ofNat]; rfl⟩

/-- The map to a field with a root `α`. -/
def toField {κ : Type} [Field κ] (a : κ) (ha : a ^ 2 - a + 2 = 0) : ZAlpha →+* κ :=
  AdjoinRoot.lift (Int.castRingHom κ) a (by simp; linear_combination ha)

theorem toField_root {κ : Type} [Field κ] (a : κ) (ha : a ^ 2 - a + 2 = 0) : toField a ha (AdjoinRoot.root _) = a :=
  AdjoinRoot.lift_root _

/-! ## In characteristic 2: the reduced formula is the Frobenius -/

section at2

variable {k : Type} [Field k] [DecidableEq k] [Algebra (ZMod 2) k]

omit [DecidableEq k] in
theorem two_eq_zero_k : (2 : k) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) k) 2, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]

/-- **The reduction of `ω` at `(2, α)` is the Frobenius**: on 49a1 over a field of characteristic 2, the formula at `α = 0` is `(x², y²)`, and `WeilPos.frobeniusPoint` is that map. -/
theorem omega_reduces_to_frobenius (x y : k) (h : ((E49 (ZMod 2)).baseChange k).toAffine.Nonsingular x y) :
    wD 0 x = 1 ∧ Xn 0 x = x ^ 2 ∧ Yn 0 x y = y ^ 2 ∧
      ∃ h' : ((E49 (ZMod 2)).baseChange k).toAffine.Nonsingular (Xn 0 x) (Yn 0 x y),
        WeilPos.frobeniusPoint k (E49 (ZMod 2)) (.some x y h) = .some _ _ h' := by
  have h2 := two_eq_zero_k (k := k)
  have he := h.1
  rw [show (E49 (ZMod 2)).baseChange k = E49 k from E49_map _, Affine.equation_iff] at he
  simp only [E49] at he
  have hw : wD 0 x = 1 := by simp only [wD]; linear_combination (2 * x + 1) * h2
  have hX : Xn 0 x = x ^ 2 := by simp only [Xn]; ring
  have hY : Yn 0 x y = y ^ 2 := by
    simp only [Yn]
    linear_combination -he + (x ^ 2 * y + 2 * x * y + x ^ 2) * h2
  refine ⟨hw, hX, hY, ?_⟩
  have hc : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  obtain ⟨H, hH⟩ : ∃ H, WeilPos.frobeniusPoint k (E49 (ZMod 2)) (.some x y h) =
      .some (x ^ Fintype.card (ZMod 2)) (y ^ Fintype.card (ZMod 2)) H := ⟨_, rfl⟩
  have hs : ∀ {X Y X' Y' : k} (h₁ : ((E49 (ZMod 2)).baseChange k).toAffine.Nonsingular X Y)
      (h₂ : ((E49 (ZMod 2)).baseChange k).toAffine.Nonsingular X' Y'), X = X' → Y = Y' →
      (Affine.Point.some X Y h₁ : ((E49 (ZMod 2)).baseChange k).toAffine.Point) = .some X' Y' h₂ := by
    rintro _ _ _ _ _ _ rfl rfl
    rfl
  have e1 : x ^ Fintype.card (ZMod 2) = Xn 0 x := by rw [hc, hX]
  have e2 : y ^ Fintype.card (ZMod 2) = Yn 0 x y := by rw [hc, hY]
  exact ⟨e1 ▸ e2 ▸ H, hH.trans (hs _ _ e1 e2)⟩

end at2

/-- **The reduction of `ω` at 2 is the Frobenius.** The formula of `ω` on 49a1 has coefficients in `ℤ[α]` and commutes with maps of rings; in every characteristic but 2 it
is the tree's complex multiplication, with `ω² − ω + 2 = 0`; reduced at the prime `(2, α)` it is the Frobenius, whose characteristic polynomial is the loop's. -/
theorem reduction_is_frobenius :
    (red2 (AdjoinRoot.root _) = 0 ∧ red2 2 = 0) ∧
    (∀ (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] (_ : (2 : κ) ≠ 0) (a : κ) (ha : a ^ 2 - a + 2 = 0)
      [(RH.OggShtuka.cm7 κ).IsElliptic],
      ∃ ω : (RH.OggShtuka.cm7 κ).toAffine.Point →+ (RH.OggShtuka.cm7 κ).toAffine.Point,
        ω ∈ WeierstrassCurve.rationalHomSet κ (RH.OggShtuka.cm7 κ) (RH.OggShtuka.cm7 κ) ∧
        (∀ P, ω (ω P) + (2 : ℤ) • P = ω P) ∧
        ∀ (x y : κ) (h : (RH.OggShtuka.cm7 κ).toAffine.Nonsingular (4 * x - 1) (8 * y + 4 * x)),
          wD (toField a ha (AdjoinRoot.root _)) x ≠ 0 →
          ∃ (X Y : κ) (h' : (RH.OggShtuka.cm7 κ).toAffine.Nonsingular (4 * X - 1) (8 * Y + 4 * X)),
            ω (.some _ _ h) = .some _ _ h' ∧ wD (toField a ha (AdjoinRoot.root _)) x * X = Xn (toField a ha (AdjoinRoot.root _)) x ∧
              wD (toField a ha (AdjoinRoot.root _)) x ^ 2 * Y = Yn (toField a ha (AdjoinRoot.root _)) x y) ∧
    (∀ (k : Type) [Field k] [DecidableEq k] [Algebra (ZMod 2) k] (x y : k)
      (h : ((E49 (ZMod 2)).baseChange k).toAffine.Nonsingular x y),
      let a : k := algebraMap (ZMod 2) k (red2 (AdjoinRoot.root _))
      wD a x = 1 ∧ ∃ h' : ((E49 (ZMod 2)).baseChange k).toAffine.Nonsingular (Xn a x) (Yn a x y),
        WeilPos.frobeniusPoint k (E49 (ZMod 2)) (.some x y h) = .some _ _ h') ∧
    (∀ (k : Type) [Field k] [DecidableEq k] [Algebra (ZMod 2) k] [IsAlgClosed k] [Algebra.IsAlgebraic (ZMod 2) k],
      WeilPos.frobeniusPoint k (E49 (ZMod 2)) * WeilPos.frobeniusPoint k (E49 (ZMod 2)) + 2 = WeilPos.frobeniusPoint k (E49 (ZMod 2))) := by
  refine ⟨red2_prime, ?_, ?_, fun _ _ _ _ _ _ => frobenius_two⟩
  · intro κ _ _ _ h2 a ha _
    obtain ⟨ω, hωr, hrel, hf⟩ := omega_formula h2 ha
    rw [toField_root]
    exact ⟨ω, hωr, hrel, hf⟩
  · intro k _ _ _ x y h
    simp only [red2_prime.1, map_zero]
    obtain ⟨hw, -, -, h', e⟩ := omega_reduces_to_frobenius x y h
    exact ⟨hw, h', e⟩

end RH.PlaneSeven
