import Vendor.Whole.Dec23.DeuringBridge.DeuringEnd
import Vendor.Whole.Dec15.CdData.HeClass
import Vendor.Whole.Dec15.CdData.Families
import Vendor.Whole.Dec14.CdBalance.CdBalance
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_ratPointHom_frobenius_comp_ratPointHom_frobenius_eq_comp_nsmul_of_forall_nsmul_eq_zero
import Vendor.FLT.Theorems.Thm_CerednikDrinfeld_image_kernelIdealSet_ratPointHom_frobenius_eq_setOf_padicValRat_nrd
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_frobenius_conjugate_dualPair_mem_rationalHomSet
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_comp_mem_rationalHomSet
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_ne_zero_and_char_nsmul_eq_zero_of_comp_self_add_smul_eq_smul_of_dvd_of_not_dvd
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_IsMaximalOrder_exists_mem_padicValRat_nrd_eq_one_of_isDefiniteRamifiedExactlyAt
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_Affine_Point_exists_zsmul_eq_of_isAlgClosed
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_addEquiv_point_variableChange
import Vendor.FLT.Definitions.Def_WeierstrassCurve_PointAddEquivOfEq

/-!
# Deuring's Frobenius criterion from the Fermat tree's Frobenius theorems

Over an algebraically closed field `κ` of characteristic `p`, algebraic over `𝔽_p`, a supersingular curve `X` has
`j(X)^p = j(X)` exactly when its endomorphism ring contains a square root of `−p` (`RH.OggShtuka.DeuringFrobenius`'s
equivalence), here at `2` and at every odd `p` with a definite algebra ramified exactly at `p`.

The inputs are the Fermat tree's theorems in the record: `[p] = ε ∘ Frob ∘ Frob` with `ε` a rational isomorphism
(`exists_ratPointHom_frobenius_comp_ratPointHom_frobenius_eq_comp_nsmul_of_forall_nsmul_eq_zero`); the kernel ideal of
Frobenius is the prime `P = {h ∈ Λ : p ∣ nrd h}` (`image_kernelIdealSet_ratPointHom_frobenius_eq_setOf_padicValRat_nrd`);
a rational `β` with `β² + q = tβ`, `p ∣ q`, `p ∤ t` has a point of order `p`
(`exists_ne_zero_and_char_nsmul_eq_zero_of_comp_self_add_smul_eq_smul_of_dvd_of_not_dvd`); and `DeuringEnd`
(`deuringEnd_of_flt`) for the matching of the endomorphism ring with a maximal order.

* **rational isomorphisms from equal `j`** (`exists_rational_iso_of_j_eq`): a change of variables and its inverse are
  rational maps;
* **the forward direction** (`sqrtNeg_of_j_frob`): `j^p = j` gives an isomorphism `μ : X^{(p)} ≅ X`, and `φ = μ ∘ Frob`
  is an endomorphism in the kernel ideal `P`; `[p] = ε ∘ Frob²` makes `nrd θ(φ)` divide `p²`, and an element of `P` of
  norm exactly `p` rules out `p²`, so `nrd θ(φ) = p`; then `p` divides its trace (no point of order `p`) and the trace is
  below `2√p` (the algebra is definite), so it is `0` at `p ≥ 5` and `φ² = −p`; at `p = 3`, `(2φ − t)² = −3`;
* **the converse** (`j_frob_of_sqrtNeg`): `φ² = −p` puts `θ(φ)` in `P`, so `φ = β ∘ Frob`; on `X^{(p)}`,
  `(Frob ∘ β)² = −p` puts `Frob ∘ β` in its own `P`, so `Frob ∘ β = β₁ ∘ Frob`; with `Frob ∘ Frob = ε' ∘ [p]` this makes
  `β₁ ∘ ε'` an inverse of `−β`; the Čerednik–Drinfeld matching then puts `X^{(p)}` and `X` at one supersingular place
  (`RH.CdData.classSet_eq_of_kernelIdealSet`), so `j(X)^p = j(X^{(p)}) = j(X)`;
* **the criterion** (`deuringFrobenius_of_flt`), and at every prime `p ≡ 3 mod 4` and every odd `p ≡ 2 mod 3` through
  the record's algebras `(−1, −p)` and `(−3, −p)` (`deuringFrobenius_three_mod_four`, `deuringFrobenius_two_mod_three`);
* **the prime `2`** (`sqrtNeg_two`, `deuringFrobenius_two`): the Hurwitz order has one class
  (`RH.CdBalance.classNumberOne_two`), so there is one supersingular place and every supersingular curve is a change of
  variables of `DeuringEvery`'s curve with endomorphism ring the Hurwitz order; `i + j` there squares to `−2`, and
  conjugation along a rational isomorphism keeps the endomorphism ring (`conj_mem_rationalEndSubring`).

* **Frobenius after any isomorphism** (`frob_iso_char`, `frob_iso_sq`): for every rational `μ : X^{(p)} ≅ X`, `μ ∘ Frob`
  has norm `p` in the order, and at `p ≥ 5` it squares to `−p`;
* **the Schwarzschild epoch at an inert prime** (`schwarzschild_quaternion`, `schwarzschild_quaternion_of_flt`): on
  `y² = x³ − x` at `p ≡ 3 mod 4`, `p ≥ 7`, supersingular over `κ`, the quarter turn `ι : (x, y) ↦ (−x, iy)` and Frobenius
  `π` have `ι² = −1`, `π² = −p`, `πι = −ιπ`, the relations of `i`, `j` in the record's algebra `(−1, −p)`;
* **the flux corner at `p ≡ 2 mod 3`** (`flux_quaternion`, `flux_quaternion_of_flt`): on `y² = x³ + 1` at `p ≥ 5`,
  supersingular over `κ`, the third turn `ρ : (x, y) ↦ (ζx, y)` and Frobenius have `ρ³ = 1`, `πρ = ρ²π`, `π² = −p`;
  `ρ ≠ 1` and the order has no zero divisors, so `ρ² + ρ + 1 = 0`, and `I = 2ρ + 1` has `I² = −3`, `πI = −Iπ`: the
  relations of `(−3, −p)`.

Not here: the primes `p ≡ 1 mod 12` other than those with an algebra in the record, which need a definite algebra
ramified exactly at `p`; supersingularity of `y² = x³ − x` and `y² = x³ + 1` over `κ` itself (the record has it over `𝔽_p`).
-/

set_option autoImplicit false

noncomputable section

open scoped Quaternion Pointwise
open QuaternionAlgebra WeierstrassCurve

namespace RH.OggShtuka

/-! ## 1. Rational maps given by an affine formula -/

section Formula

variable {κ : Type} [Field κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem evalEvalBC_self (q : Polynomial (Polynomial κ)) (x y : κ) :
    WeierstrassCurve.evalEvalBC κ q x y = q.evalEval x y := by
  simp [WeierstrassCurve.evalEvalBC]

/-- **A map given by `(x, y) ↦ (A x + r, B y + s x + t)` is rational.** -/
theorem rational_of_formula (W₁ W₂ : WeierstrassCurve κ) (α : W₁.toAffine.Point →+ W₂.toAffine.Point)
    (A r B s t : κ)
    (h : ∀ (x y : κ) (hxy : W₁.toAffine.Nonsingular x y),
      ∃ h' : W₂.toAffine.Nonsingular (A * x + r) (B * y + s * x + t), α (.some x y hxy) = .some _ _ h') :
    α ∈ WeierstrassCurve.rationalHomSet κ W₁ W₂ := by
  refine Or.inr ⟨Polynomial.C (Polynomial.C A * Polynomial.X + Polynomial.C r), 1,
    Polynomial.C (Polynomial.C B) * Polynomial.X + Polynomial.C (Polynomial.C s * Polynomial.X + Polynomial.C t), 1,
    ∅, Set.finite_empty, fun x y hxy _ => ?_⟩
  have e1 : WeierstrassCurve.evalEvalBC κ (1 : Polynomial (Polynomial κ)) x y = 1 := by
    rw [evalEvalBC_self]; simp [Polynomial.evalEval]
  have ex : WeierstrassCurve.evalEvalBC κ (Polynomial.C (Polynomial.C A * Polynomial.X + Polynomial.C r)) x y /
      WeierstrassCurve.evalEvalBC κ (1 : Polynomial (Polynomial κ)) x y = A * x + r := by
    rw [e1, div_one, evalEvalBC_self]; simp [Polynomial.evalEval]
  have ey : WeierstrassCurve.evalEvalBC κ (Polynomial.C (Polynomial.C B) * Polynomial.X +
      Polynomial.C (Polynomial.C s * Polynomial.X + Polynomial.C t)) x y /
      WeierstrassCurve.evalEvalBC κ (1 : Polynomial (Polynomial κ)) x y = B * y + s * x + t := by
    rw [e1, div_one, evalEvalBC_self]; simp [Polynomial.evalEval]; ring
  refine ⟨by rw [e1]; exact one_ne_zero, by rw [e1]; exact one_ne_zero, ?_⟩
  obtain ⟨h', he⟩ := h x y hxy
  have h'' : W₂.toAffine.Nonsingular
      (WeierstrassCurve.evalEvalBC κ (Polynomial.C (Polynomial.C A * Polynomial.X + Polynomial.C r)) x y /
        WeierstrassCurve.evalEvalBC κ (1 : Polynomial (Polynomial κ)) x y)
      (WeierstrassCurve.evalEvalBC κ (Polynomial.C (Polynomial.C B) * Polynomial.X +
        Polynomial.C (Polynomial.C s * Polynomial.X + Polynomial.C t)) x y /
        WeierstrassCurve.evalEvalBC κ (1 : Polynomial (Polynomial κ)) x y) := by
    rw [ex, ey]; exact h'
  exact ⟨h'', he.trans (Affine.Point.some_congr ex.symm ey.symm _ _)⟩

/-- **The inverse of a map given by an affine formula is rational.** -/
theorem rational_symm_of_formula (W₁ W₂ : WeierstrassCurve κ) (e : W₁.toAffine.Point ≃+ W₂.toAffine.Point)
    (A r B s t : κ) (hA : A ≠ 0) (hB : B ≠ 0)
    (h : ∀ (x y : κ) (hxy : W₁.toAffine.Nonsingular x y),
      ∃ h' : W₂.toAffine.Nonsingular (A * x + r) (B * y + s * x + t), e (.some x y hxy) = .some _ _ h') :
    e.symm.toAddMonoidHom ∈ WeierstrassCurve.rationalHomSet κ W₂ W₁ := by
  refine rational_of_formula W₂ W₁ e.symm.toAddMonoidHom A⁻¹ (-(r / A)) B⁻¹ (-(s / (A * B)))
    ((s * r / A - t) / B) ?_
  intro x y hxy
  have hQ := e.apply_symm_apply (.some x y hxy)
  generalize hq : e.symm (.some x y hxy) = Q at hQ
  rcases Q with _ | ⟨x₁, y₁, h₁⟩
  · exact absurd (hQ.symm.trans (map_zero e)) (Affine.Point.some_ne_zero _)
  · obtain ⟨h', he⟩ := h x₁ y₁ h₁
    rw [he, Affine.Point.some.injEq] at hQ
    obtain ⟨hx, hy⟩ := hQ
    have ex : x₁ = A⁻¹ * x + -(r / A) := by rw [← hx]; field_simp; ring
    have ey : y₁ = B⁻¹ * y + -(s / (A * B)) * x + (s * r / A - t) / B := by
      rw [← hy, ← hx]; field_simp; ring
    refine ⟨by rw [← ex, ← ey]; exact h₁, ?_⟩
    show e.symm (.some x y hxy) = _
    rw [hq]
    exact Affine.Point.some_congr ex ey _ _

/-- **Negation is rational.** -/
theorem neg_mem_rationalHomSet (W : WeierstrassCurve κ) :
    (-AddMonoidHom.id W.toAffine.Point) ∈ WeierstrassCurve.rationalHomSet κ W W := by
  refine rational_of_formula W W _ 1 0 (-1) (-W.a₁) (-W.a₃) fun x y hxy => ?_
  have e1 : (1 : κ) * x + 0 = x := by ring
  have e2 : (-1 : κ) * y + -W.a₁ * x + -W.a₃ = W.toAffine.negY x y := by simp [Affine.negY]; ring
  refine ⟨by rw [e1, e2]; exact (Affine.nonsingular_neg (W' := W.toAffine) x y).mpr hxy, ?_⟩
  · show -(Affine.Point.some x y hxy) = _
    rw [Affine.Point.neg_some]
    exact Affine.Point.some_congr (by ring) (by simp [Affine.negY]; ring) _ _

/-- **Equal `j` gives a rational isomorphism with a rational inverse** (a change of variables). -/
theorem exists_rational_iso_of_j_eq [IsAlgClosed κ] (W₁ W₂ : WeierstrassCurve κ) [W₁.IsElliptic] [W₂.IsElliptic]
    (hj : W₁.j = W₂.j) :
    ∃ e : W₁.toAffine.Point ≃+ W₂.toAffine.Point,
      e.toAddMonoidHom ∈ WeierstrassCurve.rationalHomSet κ W₁ W₂ ∧
        e.symm.toAddMonoidHom ∈ WeierstrassCurve.rationalHomSet κ W₂ W₁ := by
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq W₁ W₂ hj
  obtain ⟨e₀, he₀⟩ := WeierstrassCurve.exists_addEquiv_point_variableChange W₁ C
  set A : κ := (↑C.u⁻¹ : κ) ^ 2
  set B : κ := (↑C.u⁻¹ : κ) ^ 3
  have hA : A ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  have hB : B ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  have hform : ∀ (x y : κ) (hxy : W₁.toAffine.Nonsingular x y),
      ∃ h' : W₂.toAffine.Nonsingular (A * x + -(A * C.r)) (B * y + -(B * C.s) * x + B * (C.s * C.r - C.t)),
        (e₀.trans (pointAddEquivOfEq hC)) (.some x y hxy) = .some _ _ h' := by
    intro x y hxy
    obtain ⟨h', he⟩ := he₀ x y hxy
    have ex : (↑C.u⁻¹ : κ) ^ 2 * (x - C.r) = A * x + -(A * C.r) := by ring
    have ey : (↑C.u⁻¹ : κ) ^ 3 * (y - C.s * x + (C.s * C.r - C.t)) =
        B * y + -(B * C.s) * x + B * (C.s * C.r - C.t) := by ring
    have h'' : W₂.toAffine.Nonsingular (A * x + -(A * C.r)) (B * y + -(B * C.s) * x + B * (C.s * C.r - C.t)) := by
      rw [← ex, ← ey]; exact hC ▸ h'
    refine ⟨h'', ?_⟩
    rw [AddEquiv.trans_apply, he, pointAddEquivOfEq_some]
    exact Affine.Point.some_congr ex ey _ _
  exact ⟨e₀.trans (pointAddEquivOfEq hC), rational_of_formula W₁ W₂ _ _ _ _ _ _ hform,
    rational_symm_of_formula W₁ W₂ _ _ _ _ _ _ hA hB hform⟩

end Formula

/-! ## 2. Frobenius on points -/

section Frob

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

/-- **Frobenius is onto the points of the twist.** -/
theorem frob_surjective (X : WeierstrassCurve κ) :
    Function.Surjective (WeierstrassCurve.ratPointHom (frobenius κ p) (W₀ := X)) := by
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, rfl⟩
  · obtain ⟨x₀, rfl⟩ := surjective_frobenius κ p x
    obtain ⟨y₀, rfl⟩ := surjective_frobenius κ p y
    exact ⟨.some x₀ y₀ ((X.toAffine.map_nonsingular (frobenius κ p).injective x₀ y₀).mp h), rfl⟩

omit [IsAlgClosed κ] in
theorem frob_injective (X : WeierstrassCurve κ) :
    Function.Injective (WeierstrassCurve.ratPointHom (frobenius κ p) (W₀ := X)) :=
  WeierstrassCurve.ratPointMap_injective _

/-- **Frobenius is rational.** -/
theorem frob_mem_rationalHomSet (X : WeierstrassCurve κ) [X.IsElliptic] :
    WeierstrassCurve.ratPointHom (frobenius κ p) (W₀ := X) ∈
      WeierstrassCurve.rationalHomSet κ X (X.map (frobenius κ p)) :=
  (WeierstrassCurve.exists_frobenius_conjugate_dualPair_mem_rationalHomSet p X X (AddMonoidHom.id _)
    (WeierstrassCurve.id_mem_rationalHomSet κ X) (AddMonoidHom.id _) (WeierstrassCurve.id_mem_rationalHomSet κ X) 1
    (by simp) (by simp)).1

/-- **The Frobenius twist of a supersingular curve is supersingular.** -/
theorem frob_supersingular (X : WeierstrassCurve κ) (hss : ∀ P : X.toAffine.Point, p • P = 0 → P = 0) :
    ∀ P : (X.map (frobenius κ p)).toAffine.Point, p • P = 0 → P = 0 := by
  intro P hP
  obtain ⟨Q, rfl⟩ := frob_surjective p X P
  rw [← map_nsmul] at hP
  rw [hss Q ((frob_injective p X) (hP.trans (map_zero _).symm)), map_zero]

end Frob

/-! ## 3. Norm and trace in a definite algebra -/

section Quaternion

variable {a b : ℚ}

theorem nrd_nonneg (ha : a < 0) (hb : b < 0) (x : ℍ[ℚ, a, b]) : 0 ≤ nrd x := by
  simp only [nrd]
  nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK, mul_pos_of_neg_of_neg ha hb]

theorem nrd_eq_zero_iff (ha : a < 0) (hb : b < 0) (x : ℍ[ℚ, a, b]) : nrd x = 0 ↔ x = 0 := by
  constructor
  · intro h
    simp only [nrd] at h
    have hab := mul_pos_of_neg_of_neg ha hb
    have h0 : x.re ^ 2 = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
    have h1 : x.imI ^ 2 = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
    have h2 : x.imJ ^ 2 = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
    have h3 : x.imK ^ 2 = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
    ext <;> simp <;> [exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h0;
      exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h1; exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h2;
      exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h3]
  · rintro rfl; simp

/-- `4 nrd x − (2 Re x)² ≥ 0` in a definite algebra. -/
theorem disc_nonneg (ha : a < 0) (hb : b < 0) (x : ℍ[ℚ, a, b]) : 0 ≤ 4 * nrd x - (2 * x.re) ^ 2 := by
  simp only [nrd]
  nlinarith [sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK, mul_pos_of_neg_of_neg ha hb]

theorem re_two_smul_sub (x : ℍ[ℚ, a, b]) (c : ℚ) : ((2 : ℚ) • x - (↑c : ℍ[ℚ, a, b])).re = 2 * x.re - c := by
  simp

theorem nrd_two_smul_sub (x : ℍ[ℚ, a, b]) (c : ℚ) :
    nrd ((2 : ℚ) • x - (↑c : ℍ[ℚ, a, b])) = (2 * x.re - c) ^ 2 + 4 * (nrd x - x.re ^ 2) := by
  simp [nrd]; ring

/-- A pure quaternion squares to minus its norm. -/
theorem sq_of_re_eq_zero (x : ℍ[ℚ, a, b]) (h : x.re = 0) :
    x * x = (⟨-nrd x, 0, 0, 0⟩ : ℍ[ℚ, a, b]) := by
  ext <;> simp [nrd, h] <;> ring

end Quaternion

/-! ## 4. Endomorphisms as maps of points -/

section EndPoints

variable {κ : Type} [Field κ] [DecidableEq κ]

theorem end_mul_apply (X : WeierstrassCurve κ) (f g : ↥(WeierstrassCurve.rationalEndSubring κ X))
    (P : (X.baseChange κ).toAffine.Point) :
    ((f * g : ↥(WeierstrassCurve.rationalEndSubring κ X)) : AddMonoid.End (X.baseChange κ).toAffine.Point) P =
      (f : AddMonoid.End (X.baseChange κ).toAffine.Point) ((g : AddMonoid.End (X.baseChange κ).toAffine.Point) P) := rfl

theorem end_natCast_apply (X : WeierstrassCurve κ) (n : ℕ) (P : (X.baseChange κ).toAffine.Point) :
    ((n : ↥(WeierstrassCurve.rationalEndSubring κ X)) : AddMonoid.End (X.baseChange κ).toAffine.Point) P = n • P := by
  rw [Subring.coe_natCast, AddMonoid.End.natCast_apply]

theorem end_ext (X : WeierstrassCurve κ) {f g : ↥(WeierstrassCurve.rationalEndSubring κ X)}
    (h : ∀ P : (X.baseChange κ).toAffine.Point, (f : AddMonoid.End (X.baseChange κ).toAffine.Point) P = (g : AddMonoid.End (X.baseChange κ).toAffine.Point) P) : f = g :=
  Subtype.ext (AddMonoidHom.ext h)

end EndPoints

/-! ## 5. The forward direction: `j^p = j` gives a square root of `−p` -/

section Forward

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] {p : ℕ} [Fact p.Prime] [CharP κ p]

/-- **Frobenius after an isomorphism, in the quaternion order.** For `μ : X^{(p)} ≅ X` rational with rational inverse
and `φ = μ ∘ Frob`, the image of `φ` has norm `p` and trace `p s` with `s² ≤ 1`, `s ≠ 0` only at `p = 3`, and
`φ² − p s φ + p = 0`. On the proof path: the forward direction of `DeuringFrobenius` reads it off. -/
theorem frob_iso_char (hp2 : p ≠ 2) {a b : ℚ} (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (X : WeierstrassCurve κ) [X.IsElliptic] (hss : ∀ P : X.toAffine.Point, p • P = 0 → P = 0)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ)
    (θ : ↥(WeierstrassCurve.rationalEndSubring κ X) →+* ℍ[ℚ, a, b])
    (hθ : Function.Injective θ) (hθΛ : Set.range θ = (Λ : Set ℍ[ℚ, a, b]))
    (μ : (X.map (frobenius κ p)).toAffine.Point ≃+ X.toAffine.Point)
    (hμ : μ.toAddMonoidHom ∈ WeierstrassCurve.rationalHomSet κ (X.map (frobenius κ p)) X)
    (hμs : μ.symm.toAddMonoidHom ∈ WeierstrassCurve.rationalHomSet κ X (X.map (frobenius κ p)))
    (φ : ↥(WeierstrassCurve.rationalEndSubring κ X))
    (hφ : (φ : AddMonoid.End (X.baseChange κ).toAffine.Point) =
      μ.toAddMonoidHom.comp (WeierstrassCurve.ratPointHom (frobenius κ p) (W₀ := X))) :
    ∃ s : ℤ, s ^ 2 ≤ 1 ∧ (s ≠ 0 → p = 3) ∧
      φ * φ - ((p : ℤ) * s) • φ + (p : ↥(WeierstrassCurve.rationalEndSubring κ X)) = 0 ∧
      2 * (θ φ).re = (((p : ℤ) * s : ℤ) : ℚ) ∧ nrd (θ φ) = p := by
  classical
  have hp : p.Prime := Fact.out
  have ha := hdef.neg_left
  have hb := hdef.neg_right
  -- Frobenius, the twist, and the isomorphism `μ : X^{(p)} ≅ X`
  have hπ := frob_mem_rationalHomSet p X
  have hπW := frob_mem_rationalHomSet p (X.map (frobenius κ p))
  obtain ⟨ε, ε', hε, hε', -, -, hpε, -⟩ :=
    WeierstrassCurve.exists_ratPointHom_frobenius_comp_ratPointHom_frobenius_eq_comp_nsmul_of_forall_nsmul_eq_zero
      p X hss
  -- `φ = μ ∘ Frob` and `ψ = ε ∘ Frob ∘ μ⁻¹`, with `ψ φ = p`
  have hφ₀ := WeierstrassCurve.comp_mem_rationalHomSet κ X _ X hπ hμ
  have hψ₀ := WeierstrassCurve.comp_mem_rationalHomSet κ X _ X
    (WeierstrassCurve.comp_mem_rationalHomSet κ X _ _ hμs hπW) hε
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ↥(WeierstrassCurve.rationalEndSubring κ X),
      (ψ : AddMonoid.End (X.baseChange κ).toAffine.Point) = ε.comp ((WeierstrassCurve.ratPointHom (frobenius κ p)
        (W₀ := X.map (frobenius κ p))).comp μ.symm.toAddMonoidHom) :=
    ⟨⟨_, Subring.subset_closure hψ₀⟩, rfl⟩
  have hφP : ∀ Q, (φ : AddMonoid.End (X.baseChange κ).toAffine.Point) Q = μ (WeierstrassCurve.ratPointHom (frobenius κ p) (W₀ := X) Q) :=
    fun Q => (congrArg (fun f => f Q) hφ).trans rfl
  have hψP : ∀ Q, (ψ : AddMonoid.End (X.baseChange κ).toAffine.Point) Q = ε (WeierstrassCurve.ratPointHom (frobenius κ p) (W₀ := X.map (frobenius κ p))
      (μ.symm Q)) :=
    fun Q => (congrArg (fun f => f Q) hψ).trans rfl
  have hpP : ∀ Q : X.toAffine.Point, ε (WeierstrassCurve.ratPointHom (frobenius κ p) (W₀ := X.map (frobenius κ p))
      (WeierstrassCurve.ratPointHom (frobenius κ p) (W₀ := X) Q)) = p • Q := fun Q => by
    have := DFunLike.congr_fun hpε Q
    simp only [AddMonoidHom.smul_apply, AddMonoidHom.id_apply, AddMonoidHom.comp_apply] at this
    exact this.symm
  have hψφ : ψ * φ = (p : ↥(WeierstrassCurve.rationalEndSubring κ X)) := by
    refine end_ext X fun P => ?_
    rw [end_mul_apply, end_natCast_apply, hψP, hφP, AddEquiv.symm_apply_apply]
    exact hpP P
  -- integrality and norms in `Λ`
  have memΛ : ∀ y, θ y ∈ Λ := fun y => by rw [← SetLike.mem_coe, ← hθΛ]; exact ⟨y, rfl⟩
  have hint : ∀ z ∈ Λ, (∃ n : ℤ, 2 * z.re = n) ∧ ∃ n : ℤ, nrd z = n := fun z hz =>
    RH.CdBalance.trd_nrd_int_gen z (RH.MaximalLam1.isIntegral_of_isOrder_vendored hΛ.isOrder hz)
  have hθp : θ ψ * θ φ = (p : ℍ[ℚ, a, b]) := by rw [← map_mul, hψφ, map_natCast]
  have hnrdp : nrd (p : ℍ[ℚ, a, b]) = (p : ℚ) ^ 2 := by
    rw [← QuaternionAlgebra.coe_natCast, nrd_coe]
  obtain ⟨⟨t, ht⟩, ⟨n, hn⟩⟩ := hint (θ φ) (memΛ φ)
  obtain ⟨-, ⟨n₁, hn₁⟩⟩ := hint (θ ψ) (memΛ ψ)
  have hnn : (n₁ : ℚ) * n = (p : ℚ) ^ 2 := by
    rw [← hn, ← hn₁, ← RH.CdBalance.nrd_mul, hθp, hnrdp]
  have hnn' : n₁ * n = (p : ℤ) ^ 2 := by exact_mod_cast hnn
  have hn0 : 0 ≤ n := by exact_mod_cast hn ▸ nrd_nonneg ha hb (θ φ)
  have hn₁0 : 0 ≤ n₁ := by exact_mod_cast hn₁ ▸ nrd_nonneg ha hb (θ ψ)
  -- `θ φ` lies in the prime `P`, so `p ∣ nrd`
  have hK := CerednikDrinfeld.image_kernelIdealSet_ratPointHom_frobenius_eq_setOf_padicValRat_nrd p X hss a b hdef
    Λ hΛ θ hθ hθΛ
  have hφK : φ ∈ WeierstrassCurve.kernelIdealSet κ X (X.map (frobenius κ p))
      (WeierstrassCurve.ratPointHom (frobenius κ p) (W₀ := X)) := ⟨μ.toAddMonoidHom, hμ, hφ⟩
  have hγP : θ φ ∈ {h | h ∈ Λ ∧ (h = 0 ∨ 1 ≤ padicValRat p (QuaternionAlgebra.nrd h))} := by
    rw [← hK]; exact ⟨φ, hφK, rfl⟩
  have hγ0 : θ φ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hθp
    have := congrArg QuaternionAlgebra.re hθp
    simp at this
    exact hp.ne_zero (by exact_mod_cast this.symm)
  have hv : 1 ≤ padicValRat p (n : ℚ) := by
    rcases hγP.2 with h | h
    · exact absurd h hγ0
    · rwa [hn] at h
  -- `n ∣ p²` and `n ≠ 1`, `n ≠ p²`
  have hdvd : n.toNat ∣ p ^ 2 := by
    have : n ∣ (p : ℤ) ^ 2 := ⟨n₁, by rw [← hnn']; ring⟩
    rw [← Int.toNat_of_nonneg hn0] at this
    exact_mod_cast this
  obtain ⟨i, hi, hin⟩ := (Nat.dvd_prime_pow hp).1 hdvd
  have hncast : (n : ℚ) = ((p ^ i : ℕ) : ℚ) := by
    rw [← hin]; exact_mod_cast (Int.toNat_of_nonneg hn0).symm
  have hnp : n = p := by
    interval_cases i
    · exfalso
      rw [hncast] at hv
      simp at hv
    · have : (n : ℚ) = p := by rw [hncast]; simp
      exact_mod_cast this
    · exfalso
      obtain ⟨h, hhΛ, hh0, hhv⟩ :=
        QuaternionAlgebra.IsMaximalOrder.exists_mem_padicValRat_nrd_eq_one_of_isDefiniteRamifiedExactlyAt p hdef Λ hΛ
      have hhP : h ∈ {h | h ∈ Λ ∧ (h = 0 ∨ 1 ≤ padicValRat p (QuaternionAlgebra.nrd h))} :=
        ⟨hhΛ, Or.inr (by rw [hhv])⟩
      rw [← hK] at hhP
      obtain ⟨φ', ⟨ρ, hρ, hρe⟩, hφ'⟩ := hhP
      have hσ₀ := WeierstrassCurve.comp_mem_rationalHomSet κ X _ X hμs hρ
      obtain ⟨σ, hσ⟩ : ∃ σ : ↥(WeierstrassCurve.rationalEndSubring κ X),
          (σ : AddMonoid.End (X.baseChange κ).toAffine.Point) = ρ.comp μ.symm.toAddMonoidHom := ⟨⟨_, Subring.subset_closure hσ₀⟩, rfl⟩
      have hσP : ∀ Q, (σ : AddMonoid.End (X.baseChange κ).toAffine.Point) Q = ρ (μ.symm Q) := fun Q => (congrArg (fun f => f Q) hσ).trans rfl
      have hφ'P : ∀ Q, (φ' : AddMonoid.End (X.baseChange κ).toAffine.Point) Q = ρ (WeierstrassCurve.ratPointHom (frobenius κ p) (W₀ := X) Q) :=
        fun Q => (congrArg (fun f => f Q) hρe).trans rfl
      have hσφ : σ * φ = φ' := by
        refine end_ext X fun P => ?_
        rw [end_mul_apply, hσP, hφP, AddEquiv.symm_apply_apply, hφ'P]
      obtain ⟨-, ⟨m, hm⟩⟩ := hint (θ σ) (memΛ σ)
      have hnh : nrd h = (m : ℚ) * n := by
        rw [← hφ', ← hσφ, map_mul, RH.CdBalance.nrd_mul, hm, hn]
      have hnh0 : nrd h ≠ 0 := fun h0 => hh0 ((nrd_eq_zero_iff ha hb h).1 h0)
      have hm0 : (m : ℚ) ≠ 0 := by
        intro h0; rw [hnh, h0, zero_mul] at hnh0; exact hnh0 rfl
      have hn0' : (n : ℚ) ≠ 0 := by
        intro h0; rw [hnh, h0, mul_zero] at hnh0; exact hnh0 rfl
      rw [hnh, padicValRat.mul hm0 hn0', hncast] at hhv
      have hvm : 0 ≤ padicValRat p (m : ℚ) := by
        rw [padicValRat.of_int]; positivity
      have hvn : padicValRat p (((p ^ 2 : ℕ) : ℚ)) = 2 := by
        rw [padicValRat.of_nat, padicValNat.prime_pow]
        norm_num
      rw [hvn] at hhv
      linarith
  -- the characteristic equation, pulled back to the endomorphism ring
  have hchar : θ φ * θ φ - ((t : ℤ) : ℚ) • θ φ + algebraMap ℚ ℍ[ℚ, a, b] (p : ℚ) = 0 := by
    have := RH.CdBalance.sq_sub_gen (θ φ)
    rwa [ht, hn, hnp] at this
  have hcharE : φ * φ - t • φ + (p : ↥(WeierstrassCurve.rationalEndSubring κ X)) = 0 := by
    apply hθ
    rw [map_add, map_sub, map_mul, map_zsmul, map_natCast, map_zero, ← hchar, Int.cast_smul_eq_zsmul, map_natCast]
  have hE : φ * φ + (p : ↥(WeierstrassCurve.rationalEndSubring κ X)) = t • φ := by
    rw [← sub_eq_zero, ← hcharE]; abel
  have hcharP : (μ.toAddMonoidHom.comp (WeierstrassCurve.ratPointHom (frobenius κ p) (W₀ := X))).comp
      (μ.toAddMonoidHom.comp (WeierstrassCurve.ratPointHom (frobenius κ p) (W₀ := X))) +
        (p : ℤ) • AddMonoidHom.id _ =
      t • (μ.toAddMonoidHom.comp (WeierstrassCurve.ratPointHom (frobenius κ p) (W₀ := X))) := by
    have key₀ : ∀ Q : (X.baseChange κ).toAffine.Point,
        (φ : AddMonoid.End (X.baseChange κ).toAffine.Point) ((φ : AddMonoid.End (X.baseChange κ).toAffine.Point) Q) + p • Q = t • (φ : AddMonoid.End (X.baseChange κ).toAffine.Point) Q :=
      fun Q => congrArg (fun f : ↥(WeierstrassCurve.rationalEndSubring κ X) => (f : AddMonoid.End (X.baseChange κ).toAffine.Point) Q) hE
    ext P
    have key := key₀ P
    simp only [hφP] at key
    rw [hφP P] at key
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
      AddEquiv.coe_toAddMonoidHom, natCast_zsmul]
    exact key
  -- the trace is below `2√p`, and `p` divides it
  have hdisc := disc_nonneg ha hb (θ φ)
  rw [ht, hn, hnp] at hdisc
  push_cast at hdisc
  have htq : (t : ℚ) ^ 2 < 4 * p := by
    rcases lt_or_eq_of_le hdisc with h | h
    · linarith
    · exfalso
      have h' : t ^ 2 = 4 * (p : ℤ) := by exact_mod_cast (by linarith : (t : ℚ) ^ 2 = 4 * p)
      have hpt : (p : ℤ) ∣ t := Int.Prime.dvd_pow' hp (by rw [h']; exact dvd_mul_left _ _)
      obtain ⟨s, rfl⟩ := hpt
      have h4 : (p : ℤ) * s ^ 2 = 4 := by
        have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
        apply mul_left_cancel₀ hp0
        linear_combination h'
      have hp4 : (p : ℤ) ∣ 4 := ⟨s ^ 2, h4.symm⟩
      have hp4' : p ∣ 4 := by exact_mod_cast hp4
      have hle : p ≤ 4 := Nat.le_of_dvd (by norm_num) hp4'
      interval_cases p <;> first | omega | exact absurd hp (by norm_num)
  have htq' : t ^ 2 < 4 * (p : ℤ) := by exact_mod_cast htq
  have hirr : ∀ m : ℤ, m ^ 2 - t * m + (p : ℤ) ≠ 0 := fun m hm => by nlinarith [sq_nonneg (2 * m - t)]
  have hpt : (p : ℤ) ∣ t := by
    by_contra hnd
    obtain ⟨T, hT0, hTp⟩ := WeierstrassCurve.exists_ne_zero_and_char_nsmul_eq_zero_of_comp_self_add_smul_eq_smul_of_dvd_of_not_dvd
      p X hφ₀ t p hcharP hirr (dvd_refl _) hnd
    exact hT0 (hss T hTp)
  obtain ⟨s, rfl⟩ := hpt
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hs : s ^ 2 ≤ 1 := by
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    nlinarith
  refine ⟨s, hs, fun hs0 => ?_, hcharE, ht, by rw [hn, hnp]; push_cast; ring⟩
  have hs1 : s ^ 2 = 1 := by
    have h1 : -1 ≤ s := by nlinarith
    have h2 : s ≤ 1 := by nlinarith
    rcases (show s = -1 ∨ s = 1 by omega) with h | h <;> subst h <;> norm_num
  have : (p : ℤ) * 1 < 4 := by nlinarith
  omega

/-- **`j^p = j` gives a square root of `−p` in the endomorphism ring, at odd `p`.** For a supersingular `X` whose
endomorphism ring is matched by `θ` with a maximal order `Λ` of the definite algebra ramified exactly at `p`. -/
theorem sqrtNeg_of_j_frob (hp2 : p ≠ 2) {a b : ℚ} (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (X : WeierstrassCurve κ) [X.IsElliptic] (hss : ∀ P : X.toAffine.Point, p • P = 0 → P = 0)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ)
    (θ : ↥(WeierstrassCurve.rationalEndSubring κ X) →+* ℍ[ℚ, a, b])
    (hθ : Function.Injective θ) (hθΛ : Set.range θ = (Λ : Set ℍ[ℚ, a, b]))
    (hj : X.j ^ p = X.j) : EndHasSqrtNeg κ X p := by
  classical
  have hπ := frob_mem_rationalHomSet p X
  have hjW : (X.map (frobenius κ p)).j = X.j := by rw [j_frobeniusTwist κ p X, hj]
  obtain ⟨μ, hμ, hμs⟩ := exists_rational_iso_of_j_eq (X.map (frobenius κ p)) X hjW
  have hφ₀ := WeierstrassCurve.comp_mem_rationalHomSet κ X _ X hπ hμ
  obtain ⟨φ, hφ⟩ : ∃ φ : ↥(WeierstrassCurve.rationalEndSubring κ X),
      (φ : AddMonoid.End (X.baseChange κ).toAffine.Point) = μ.toAddMonoidHom.comp (WeierstrassCurve.ratPointHom (frobenius κ p) (W₀ := X)) :=
    ⟨⟨_, Subring.subset_closure hφ₀⟩, rfl⟩
  obtain ⟨s, hs, hs3, hcharE, ht, hnrd⟩ := frob_iso_char hp2 hdef X hss Λ hΛ θ hθ hθΛ μ hμ hμs φ hφ
  -- `t = 0`: `φ² = −p`
  by_cases hs0 : s = 0
  · subst hs0
    refine ⟨φ, ?_⟩
    rw [mul_zero, zero_smul, sub_zero] at hcharE
    exact eq_neg_of_add_eq_zero_left hcharE
  -- otherwise `p = 3` and `(2φ − t)² = −3`
  · have hs1 : s ^ 2 = 1 := by
      have h1 : -1 ≤ s := by nlinarith
      have h2 : s ≤ 1 := by nlinarith
      rcases (show s = -1 ∨ s = 1 by omega) with h | h <;> subst h <;> norm_num
    have hp3' : p = 3 := hs3 hs0
    subst hp3'
    set δ : ↥(WeierstrassCurve.rationalEndSubring κ X) := (2 : ℤ) • φ - ((3 * s : ℤ) : ↥(WeierstrassCurve.rationalEndSubring κ X)) with hδ
    refine ⟨δ, hθ ?_⟩
    have hθδ : θ δ = (2 : ℚ) • θ φ - (((3 * s : ℤ) : ℚ) : ℍ[ℚ, a, b]) := by
      rw [hδ, map_sub, map_zsmul, map_intCast, ← Int.cast_smul_eq_zsmul ℚ, QuaternionAlgebra.coe_intCast]
      norm_num
    have ht' : 2 * (θ φ).re = (((3 * s : ℤ) : ℚ)) := by rw [ht]; push_cast; ring
    have hre : (θ δ).re = 0 := by rw [hθδ, re_two_smul_sub, ht', sub_self]
    have hn' : nrd (θ φ) = 3 := by rw [hnrd]; norm_num
    have hnrdδ : nrd (θ δ) = 3 := by
      rw [hθδ, nrd_two_smul_sub, ← ht', sub_self, hn']
      have hs1' : (s : ℚ) ^ 2 = 1 := by exact_mod_cast hs1
      have hre2 : (θ φ).re ^ 2 = 9 / 4 * (s : ℚ) ^ 2 := by
        have : (θ φ).re = 3 * s / 2 := by push_cast at ht'; linarith
        rw [this]; ring
      rw [hre2, hs1']; norm_num
    rw [map_mul, sq_of_re_eq_zero _ hre, hnrdδ, map_neg, map_natCast]
    ext <;> simp

/-- **Frobenius after any isomorphism squares to `−p`, at `p ≥ 5`.** For a supersingular `X` and a rational
isomorphism `μ : X^{(p)} ≅ X` with rational inverse, `φ = μ ∘ Frob` has `φ² = −p`: its trace is `0`. -/
theorem frob_iso_sq (hp5 : 5 ≤ p) {a b : ℚ} (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (X : WeierstrassCurve κ) [X.IsElliptic] (hss : ∀ P : X.toAffine.Point, p • P = 0 → P = 0)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ)
    (θ : ↥(WeierstrassCurve.rationalEndSubring κ X) →+* ℍ[ℚ, a, b])
    (hθ : Function.Injective θ) (hθΛ : Set.range θ = (Λ : Set ℍ[ℚ, a, b]))
    (μ : (X.map (frobenius κ p)).toAffine.Point ≃+ X.toAffine.Point)
    (hμ : μ.toAddMonoidHom ∈ WeierstrassCurve.rationalHomSet κ (X.map (frobenius κ p)) X)
    (hμs : μ.symm.toAddMonoidHom ∈ WeierstrassCurve.rationalHomSet κ X (X.map (frobenius κ p))) :
    ∃ φ : ↥(WeierstrassCurve.rationalEndSubring κ X), (φ : AddMonoid.End (X.baseChange κ).toAffine.Point) =
      μ.toAddMonoidHom.comp (WeierstrassCurve.ratPointHom (frobenius κ p) (W₀ := X)) ∧
      φ * φ = -(p : ↥(WeierstrassCurve.rationalEndSubring κ X)) := by
  have hπ := frob_mem_rationalHomSet p X
  have hφ₀ := WeierstrassCurve.comp_mem_rationalHomSet κ X _ X hπ hμ
  obtain ⟨φ, hφ⟩ : ∃ φ : ↥(WeierstrassCurve.rationalEndSubring κ X),
      (φ : AddMonoid.End (X.baseChange κ).toAffine.Point) = μ.toAddMonoidHom.comp (WeierstrassCurve.ratPointHom (frobenius κ p) (W₀ := X)) :=
    ⟨⟨_, Subring.subset_closure hφ₀⟩, rfl⟩
  obtain ⟨s, -, hs3, hcharE, -, -⟩ := frob_iso_char (by omega) hdef X hss Λ hΛ θ hθ hθΛ μ hμ hμs φ hφ
  have hs0 : s = 0 := by
    by_contra h
    have := hs3 h
    omega
  subst hs0
  refine ⟨φ, hφ, ?_⟩
  rw [mul_zero, zero_smul, sub_zero] at hcharE
  exact eq_neg_of_add_eq_zero_left hcharE

end Forward

/-! ## 6. The converse: a square root of `−p` gives `j^p = j` -/

section Converse

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] {p : ℕ} [Fact p.Prime] [CharP κ p]

/-- **An endomorphism with square `−p` factors through Frobenius**: its image has norm `p`, so it lies in the kernel
ideal of Frobenius. -/
theorem frob_factor_of_sq {a b : ℚ} (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (Y : WeierstrassCurve κ) [Y.IsElliptic] (hss : ∀ P : Y.toAffine.Point, p • P = 0 → P = 0)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ)
    (θ : ↥(WeierstrassCurve.rationalEndSubring κ Y) →+* ℍ[ℚ, a, b])
    (hθ : Function.Injective θ) (hθΛ : Set.range θ = (Λ : Set ℍ[ℚ, a, b]))
    (φ : ↥(WeierstrassCurve.rationalEndSubring κ Y))
    (hφφ : φ * φ = -(p : ↥(WeierstrassCurve.rationalEndSubring κ Y))) :
    ∃ β : (Y.map (frobenius κ p)).toAffine.Point →+ Y.toAffine.Point,
      β ∈ WeierstrassCurve.rationalHomSet κ (Y.map (frobenius κ p)) Y ∧
      ∀ Q : Y.toAffine.Point, (φ : AddMonoid.End (Y.baseChange κ).toAffine.Point) Q =
        β (WeierstrassCurve.ratPointHom (frobenius κ p) (W₀ := Y) Q) := by
  have hp : p.Prime := Fact.out
  have ha := hdef.neg_left
  have hb := hdef.neg_right
  have hγγ : θ φ * θ φ = -(p : ℍ[ℚ, a, b]) := by rw [← map_mul, hφφ, map_neg, map_natCast]
  have hnrd : nrd (θ φ) = p := by
    have h1 : nrd (θ φ) * nrd (θ φ) = (p : ℚ) ^ 2 := by
      rw [← RH.CdBalance.nrd_mul, hγγ, nrd_neg, ← QuaternionAlgebra.coe_natCast, nrd_coe]
    have h0 := nrd_nonneg ha hb (θ φ)
    have hp0 : (0 : ℚ) < p := by exact_mod_cast hp.pos
    nlinarith [sq_nonneg (nrd (θ φ) - p), sq_nonneg (nrd (θ φ) + p)]
  have hK := CerednikDrinfeld.image_kernelIdealSet_ratPointHom_frobenius_eq_setOf_padicValRat_nrd p Y hss a b hdef
    Λ hΛ θ hθ hθΛ
  have hmem : θ φ ∈ {h | h ∈ Λ ∧ (h = 0 ∨ 1 ≤ padicValRat p (QuaternionAlgebra.nrd h))} := by
    refine ⟨by rw [← SetLike.mem_coe, ← hθΛ]; exact ⟨φ, rfl⟩, Or.inr ?_⟩
    rw [hnrd, padicValRat.self hp.one_lt]
  rw [← hK] at hmem
  obtain ⟨φ₁, ⟨β, hβ, hβe⟩, hφ₁⟩ := hmem
  exact ⟨β, hβ, fun Q => by rw [← hθ hφ₁]; exact (congrArg (fun f => f Q) hβe).trans rfl⟩

/-- **A square root of `−p` in the endomorphism ring gives `j^p = j`**, at every prime with a definite algebra
ramified exactly at `p`. On the proof path: it is the converse half of `DeuringFrobenius`, used by
`monster_of_containsSqrtNeg`. -/
theorem j_frob_of_sqrtNeg (hD : DeuringEvery)
    (hCD : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hfin : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0})
    [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ] {a b : ℚ} (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (X : WeierstrassCurve κ) [X.IsElliptic] (hss : ∀ P : X.toAffine.Point, p • P = 0 → P = 0)
    (hsq : EndHasSqrtNeg κ X p) : X.j ^ p = X.j := by
  classical
  have hp : p.Prime := Fact.out
  have ha := hdef.neg_left
  have hb := hdef.neg_right
  obtain ⟨φ, hφφ⟩ := hsq
  have hπ := frob_mem_rationalHomSet p X
  have hπW := frob_mem_rationalHomSet p (X.map (frobenius κ p))
  have hssW := frob_supersingular p X hss
  obtain ⟨Λ, θ, hΛ, hθ, hθΛ⟩ := deuringEnd_of_flt hD hCD hfin p κ a b hdef X hss
  obtain ⟨Λ', θ', hΛ', hθ', hθ'Λ⟩ := deuringEnd_of_flt hD hCD hfin p κ a b hdef (X.map (frobenius κ p)) hssW
  -- `φ = β ∘ Frob`, read as a map of points
  obtain ⟨β, hβ, hβX⟩ := frob_factor_of_sq hdef X hss Λ hΛ θ hθ hθΛ φ hφφ
  let φX : X.toAffine.Point → X.toAffine.Point := fun Q => (φ : AddMonoid.End (X.baseChange κ).toAffine.Point) Q
  have hβφ : ∀ Q, β (WeierstrassCurve.ratPointHom (frobenius κ p) (W₀ := X) Q) = φX Q := fun Q => (hβX Q).symm
  have hφφX : ∀ Q, φX (φX Q) = -(p • Q) := fun Q =>
    congrArg (fun f : ↥(WeierstrassCurve.rationalEndSubring κ X) =>
      (f : AddMonoid.End (X.baseChange κ).toAffine.Point) Q) hφφ
  have hφXn : ∀ Q, φX (p • Q) = p • φX Q := fun Q => map_nsmul (φ : AddMonoid.End (X.baseChange κ).toAffine.Point) p Q
  -- `τ = Frob ∘ β` on `X^{(p)}` has square `−p`, so `τ = β₁ ∘ Frob`
  have hτ₀ := WeierstrassCurve.comp_mem_rationalHomSet κ _ X _ hβ hπ
  let τ : ↥(WeierstrassCurve.rationalEndSubring κ (X.map (frobenius κ p))) := ⟨_, Subring.subset_closure hτ₀⟩
  have hττ : τ * τ = -(p : ↥(WeierstrassCurve.rationalEndSubring κ (X.map (frobenius κ p)))) := by
    refine end_ext _ fun P => ?_
    obtain ⟨Q, rfl⟩ := frob_surjective p X P
    show WeierstrassCurve.ratPointHom (frobenius κ p) (W₀ := X)
        (β (WeierstrassCurve.ratPointHom (frobenius κ p) (W₀ := X)
          (β (WeierstrassCurve.ratPointHom (frobenius κ p) (W₀ := X) Q)))) =
      -(p • WeierstrassCurve.ratPointHom (frobenius κ p) (W₀ := X) Q)
    rw [hβφ, hβφ, hφφX, map_neg, map_nsmul]
  obtain ⟨β₁, hβ₁, hβ₁X⟩ := frob_factor_of_sq hdef (X.map (frobenius κ p)) hssW Λ' hΛ' θ' hθ' hθ'Λ τ hττ
  have hτP : ∀ R, WeierstrassCurve.ratPointHom (frobenius κ p) (W₀ := X) (β R) =
      β₁ (WeierstrassCurve.ratPointHom (frobenius κ p) (W₀ := X.map (frobenius κ p)) R) := hβ₁X
  -- `Frob ∘ Frob = ε' ∘ [p]`, so `β₁ ∘ ε'` inverts `−β`
  obtain ⟨ε, ε', hε, hε', -, -, -, hππ⟩ :=
    WeierstrassCurve.exists_ratPointHom_frobenius_comp_ratPointHom_frobenius_eq_comp_nsmul_of_forall_nsmul_eq_zero
      p X hss
  have hππP : ∀ Q, WeierstrassCurve.ratPointHom (frobenius κ p) (W₀ := X.map (frobenius κ p))
      (WeierstrassCurve.ratPointHom (frobenius κ p) (W₀ := X) Q) = ε' (p • Q) := fun Q => by
    have := DFunLike.congr_fun hππ Q
    simpa only [AddMonoidHom.comp_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply] using this
  have hα := WeierstrassCurve.comp_mem_rationalHomSet κ X _ _ hε' hβ₁
  have hpne : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have key1 : ∀ P : X.toAffine.Point, β (β₁ (ε' P)) = -P := by
    intro P
    obtain ⟨Q, rfl⟩ := WeierstrassCurve.Affine.Point.exists_zsmul_eq_of_isAlgClosed X hpne P
    rw [natCast_zsmul, ← hππP, ← hτP, hβφ, hβφ, hφφX]
  have key2 : ∀ R : (X.map (frobenius κ p)).toAffine.Point, β₁ (ε' (β R)) = -R := by
    intro R
    obtain ⟨Q, rfl⟩ := frob_surjective p X R
    obtain ⟨Q₀, rfl⟩ := WeierstrassCurve.Affine.Point.exists_zsmul_eq_of_isAlgClosed X hpne Q
    rw [natCast_zsmul, hβφ, hφXn, ← hππP, ← hτP, hβφ, hφφX, map_neg, map_nsmul]
  -- the inverse pair `α = β₁ ∘ ε'`, `α' = −β`
  have hα' := WeierstrassCurve.comp_mem_rationalHomSet κ _ X X hβ (neg_mem_rationalHomSet X)
  have h1 : ((-AddMonoidHom.id X.toAffine.Point).comp β).comp (β₁.comp ε') = (1 : ℕ) • AddMonoidHom.id _ := by
    ext P
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.neg_apply, AddMonoidHom.id_apply, key1, neg_neg, one_smul]
  have h2 : (β₁.comp ε').comp ((-AddMonoidHom.id X.toAffine.Point).comp β) = (1 : ℕ) • AddMonoidHom.id _ := by
    ext R
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.neg_apply, AddMonoidHom.id_apply, map_neg, key2, neg_neg,
      one_smul]
  -- the Čerednik–Drinfeld matching puts `X^{(p)}` at the place of `X`
  have : Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ)) :=
    @Fintype.ofFinite _ (RH.CdData.finite_classSet_of_isOrder ha hb Λ hΛ.isOrder)
  have : Fintype ↥(ModularCurve.ssPlaces p 1 κ) := (hfin p 1 κ).fintype
  obtain ⟨Φ₁, hΦ, -⟩ := hCD (κ := κ) p X hss a b hdef Λ hΛ θ hθ hθΛ
  obtain ⟨VX, hVX, -, hVXj⟩ :=
    RH.CdData.exists_ssPlace_of_moduliPlace_one p X (mem_ssJSet_of_supersingular p X hss) ⊥ (by simp)
  obtain ⟨xX, hxX⟩ := ClassSet.mk_surjective (Φ₁.symm ⟨VX, hVX⟩)
  have hjX : X.j = ((Φ₁ (ClassSet.mk _ xX)).1).evalAt (ModularCurve.jGeomGen κ 1) := by
    rw [hxX, Equiv.apply_symm_apply]; exact hVXj.symm
  obtain ⟨⟨χX, hχX, hχX0, dX, hdX⟩, -⟩ := hΦ xX X hjX
  obtain ⟨VW, hVW, -, hVWj⟩ := RH.CdData.exists_ssPlace_of_moduliPlace_one p (X.map (frobenius κ p))
    (mem_ssJSet_of_supersingular p _ hssW) ⊥ (by simp)
  obtain ⟨xW, hxW⟩ := ClassSet.mk_surjective (Φ₁.symm ⟨VW, hVW⟩)
  have hjW : (X.map (frobenius κ p)).j = ((Φ₁ (ClassSet.mk _ xW)).1).evalAt (ModularCurve.jGeomGen κ 1) := by
    rw [hxW, Equiv.apply_symm_apply]; exact hVWj.symm
  obtain ⟨⟨χW, hχW, hχW0, dW, hdW⟩, -⟩ := hΦ xW (X.map (frobenius κ p)) hjW
  have hχ := WeierstrassCurve.comp_mem_rationalHomSet κ X X _ hχX hα
  have hψψ : ∀ y, ((-AddMonoidHom.id X.toAffine.Point).comp β) ((β₁.comp ε') y) = y := fun y => by
    have := DFunLike.congr_fun h1 y
    simpa using this
  have hχ0 : (β₁.comp ε').comp χX ≠ 0 := by
    intro h0
    apply hχX0
    ext P
    have h3 : (β₁.comp ε') (χX P) = 0 := DFunLike.congr_fun h0 P
    have h4 := hψψ (χX P)
    rw [h3, map_zero] at h4
    exact h4.symm
  have hker : WeierstrassCurve.kernelIdealSet κ X (X.map (frobenius κ p)) ((β₁.comp ε').comp χX) =
      WeierstrassCurve.kernelIdealSet κ X X χX := by
    ext f
    constructor
    · rintro ⟨ρ, hρ, hρe⟩
      exact ⟨ρ.comp (β₁.comp ε'), WeierstrassCurve.comp_mem_rationalHomSet κ X _ X hα hρ, by rw [hρe]; rfl⟩
    · rintro ⟨ρ, hρ, hρe⟩
      refine ⟨ρ.comp ((-AddMonoidHom.id X.toAffine.Point).comp β),
        WeierstrassCurve.comp_mem_rationalHomSet κ _ X X hα' hρ, ?_⟩
      rw [hρe]
      ext P
      exact (congrArg ρ (hψψ (χX P))).symm
  have hd : θ '' WeierstrassCurve.kernelIdealSet κ X (X.map (frobenius κ p)) ((β₁.comp ε').comp χX) =
      star '' ((dX • Submodule.ofFiniteIdele Λ xX : Submodule ℤ ℍ[ℚ, a, b]) : Set ℍ[ℚ, a, b]) := by
    rw [hker]; exact hdX
  have hcls := RH.CdData.classSet_eq_of_kernelIdealSet X (X.map (frobenius κ p)) Λ hΛ.isOrder.fg hΛ.isOrder.spanTop θ
    ((β₁.comp ε').comp χX) χW hχ hχ0 hχW hχW0 xX xW dX dW hd hdW
  rw [← j_frobeniusTwist κ p X, hjW, hcls, ← hjX]

end Converse

/-! ## 7. The criterion -/

/-- **Deuring's Frobenius criterion at an odd prime with a definite algebra ramified exactly at it.** Over an
algebraically closed field algebraic over `𝔽_p`, a supersingular curve has `j^p = j` exactly when its endomorphism ring
contains a square root of `−p`; from `DeuringEvery`, the Čerednik–Drinfeld matching and finiteness of the supersingular
places. On the proof path: it is `DeuringFrobenius` at such `p`, the node of the Ogg doors. -/
theorem deuringFrobenius_of_flt (hD : DeuringEvery)
    (hCD : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hfin : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0})
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) {a b : ℚ} (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p] [Algebra (ZMod p) κ]
    [Algebra.IsAlgebraic (ZMod p) κ] (X : WeierstrassCurve κ) [X.IsElliptic]
    (hss : ∀ P : X.toAffine.Point, p • P = 0 → P = 0) :
    X.j ^ p = X.j ↔ EndHasSqrtNeg κ X p := by
  refine ⟨fun hj => ?_, j_frob_of_sqrtNeg hD hCD hfin hdef X hss⟩
  obtain ⟨Λ, θ, hΛ, hθ, hθΛ⟩ := deuringEnd_of_flt hD hCD hfin p κ a b hdef X hss
  exact sqrtNeg_of_j_frob hp2 hdef X hss Λ hΛ θ hθ hθΛ hj

/-- **Deuring's Frobenius criterion at every prime `p ≡ 3 mod 4`**, through the record's algebra `(−1, −p)`. -/
theorem deuringFrobenius_three_mod_four (hD : DeuringEvery)
    (hCD : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hfin : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0})
    (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3)
    (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p] [Algebra (ZMod p) κ]
    [Algebra.IsAlgebraic (ZMod p) κ] (X : WeierstrassCurve κ) [X.IsElliptic]
    (hss : ∀ P : X.toAffine.Point, p • P = 0 → P = 0) :
    X.j ^ p = X.j ↔ EndHasSqrtNeg κ X p :=
  deuringFrobenius_of_flt hD hCD hfin p (by omega)
    (RH.CdData.isDefiniteRamifiedExactlyAt_neg_one_family p Fact.out hp4) κ X hss

/-- **Deuring's Frobenius criterion at every odd prime `p ≡ 2 mod 3`**, through the record's algebra `(−3, −p)`. -/
theorem deuringFrobenius_two_mod_three (hD : DeuringEvery)
    (hCD : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hfin : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0})
    (p : ℕ) [Fact p.Prime] (hp3 : p % 3 = 2) (hp2 : p ≠ 2)
    (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p] [Algebra (ZMod p) κ]
    [Algebra.IsAlgebraic (ZMod p) κ] (X : WeierstrassCurve κ) [X.IsElliptic]
    (hss : ∀ P : X.toAffine.Point, p • P = 0 → P = 0) :
    X.j ^ p = X.j ↔ EndHasSqrtNeg κ X p :=
  deuringFrobenius_of_flt hD hCD hfin p hp2
    (RH.CdData.isDefiniteRamifiedExactlyAt_neg_three_family p Fact.out hp3 hp2) κ X hss

/-! ## 8. The prime `2`: one supersingular curve, and `i + j` in the Hurwitz order -/

section Two

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]

/-- Conjugation `f ↦ μ⁻¹ ∘ f ∘ μ` of endomorphisms along `μ : X ≅ X₀`. -/
def conjEnd (X X₀ : WeierstrassCurve κ) (μ : (X.baseChange κ).toAffine.Point ≃+ (X₀.baseChange κ).toAffine.Point)
    (f : AddMonoid.End (X₀.baseChange κ).toAffine.Point) : AddMonoid.End (X.baseChange κ).toAffine.Point :=
  μ.symm.toAddMonoidHom.comp (f.comp μ.toAddMonoidHom)

omit [IsAlgClosed κ] in
theorem conjEnd_apply (X X₀ : WeierstrassCurve κ)
    (μ : (X.baseChange κ).toAffine.Point ≃+ (X₀.baseChange κ).toAffine.Point)
    (f : AddMonoid.End (X₀.baseChange κ).toAffine.Point) (P : (X.baseChange κ).toAffine.Point) :
    conjEnd X X₀ μ f P = μ.symm (f (μ P)) := rfl

omit [IsAlgClosed κ] in
/-- **Conjugation along a rational isomorphism keeps the endomorphism ring**: for `μ : X ≅ X₀` with `μ`, `μ⁻¹` rational,
`f ↦ μ⁻¹ ∘ f ∘ μ` sends the endomorphism ring of `X₀` into that of `X`. -/
theorem conj_mem_rationalEndSubring (X X₀ : WeierstrassCurve κ)
    (μ : (X.baseChange κ).toAffine.Point ≃+ (X₀.baseChange κ).toAffine.Point)
    (hμ : μ.toAddMonoidHom ∈ WeierstrassCurve.rationalHomSet κ X X₀)
    (hμs : μ.symm.toAddMonoidHom ∈ WeierstrassCurve.rationalHomSet κ X₀ X)
    {f : AddMonoid.End (X₀.baseChange κ).toAffine.Point} (hf : f ∈ WeierstrassCurve.rationalEndSubring κ X₀) :
    conjEnd X X₀ μ f ∈ WeierstrassCurve.rationalEndSubring κ X := by
  induction hf using Subring.closure_induction with
  | mem g hg =>
    exact Subring.subset_closure (WeierstrassCurve.comp_mem_rationalHomSet κ X X₀ X
      (WeierstrassCurve.comp_mem_rationalHomSet κ X X₀ X₀ hμ hg) hμs)
  | zero =>
    have : conjEnd X X₀ μ 0 = 0 := AddMonoidHom.ext fun P => by
      show μ.symm 0 = 0; exact map_zero _
    rw [this]; exact Subring.zero_mem _
  | one =>
    have : conjEnd X X₀ μ 1 = 1 := AddMonoidHom.ext fun P => by
      show μ.symm (μ P) = P; exact μ.symm_apply_apply P
    rw [this]; exact Subring.one_mem _
  | add g h _ _ hg hh =>
    have : conjEnd X X₀ μ (g + h) = conjEnd X X₀ μ g + conjEnd X X₀ μ h := AddMonoidHom.ext fun P => by
      show μ.symm (g (μ P) + h (μ P)) = μ.symm (g (μ P)) + μ.symm (h (μ P)); exact map_add _ _ _
    rw [this]; exact Subring.add_mem _ hg hh
  | neg g _ hg =>
    have : conjEnd X X₀ μ (-g) = -conjEnd X X₀ μ g := AddMonoidHom.ext fun P => by
      show μ.symm (-(g (μ P))) = -(μ.symm (g (μ P))); exact map_neg _ _
    rw [this]; exact Subring.neg_mem _ hg
  | mul g h _ _ hg hh =>
    have : conjEnd X X₀ μ (g * h) = conjEnd X X₀ μ g * conjEnd X X₀ μ h := AddMonoidHom.ext fun P => by
      show μ.symm (g (h (μ P))) = μ.symm (g (μ (μ.symm (h (μ P)))))
      rw [AddEquiv.apply_symm_apply]
    rw [this]; exact Subring.mul_mem _ hg hh

/-- **`(i + j)² = −2`, and `i + j` is a Hurwitz quaternion.** -/
theorem iAddJ_mem_sq :
    (basisOneIJK (-1 : ℚ) 0 (-1) 1 + basisOneIJK (-1 : ℚ) 0 (-1) 2) ∈ RH.CdBalance.hurwitzOrder ∧
      (basisOneIJK (-1 : ℚ) 0 (-1) 1 + basisOneIJK (-1 : ℚ) 0 (-1) 2) *
        (basisOneIJK (-1 : ℚ) 0 (-1) 1 + basisOneIJK (-1 : ℚ) 0 (-1) 2) = -(2 : ℍ[ℚ, -1, -1]) := by
  refine ⟨add_mem (RH.CdBalance.basisOneIJK_mem_hurwitzOrder 1) (RH.CdBalance.basisOneIJK_mem_hurwitzOrder 2), ?_⟩
  ext <;> simp [basisOneIJK, Module.Basis.coe_ofEquivFun]
  norm_num

/-- **At `2` the endomorphism ring of every supersingular curve contains `√−2`.** The Hurwitz order has one class
(`RH.CdBalance.classNumberOne_two`), so the Čerednik–Drinfeld matching has one supersingular place, every supersingular
curve has the `j` of `DeuringEvery`'s curve `X₀` with endomorphism ring the Hurwitz order, and `i + j` carried back along
the change of variables `X ≅ X₀` squares to `−2`. On the proof path: the forward half of `DeuringFrobenius` at `2`. -/
theorem sqrtNeg_two (hD : DeuringEvery)
    (hCD : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hfin : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0})
    [CharP κ 2] [Algebra (ZMod 2) κ] [Algebra.IsAlgebraic (ZMod 2) κ]
    (X : WeierstrassCurve κ) [X.IsElliptic] (hss : ∀ P : X.toAffine.Point, 2 • P = 0 → P = 0) :
    EndHasSqrtNeg κ X 2 := by
  classical
  have hdef := RH.CdData.isDefiniteRamifiedExactlyAt_two
  have hΛ := RH.CdBalance.isMaximalOrder_hurwitzOrder
  obtain ⟨X₀, hX₀, hss₀, θ₀, hθ₀, hθ₀Λ⟩ := hD (κ := κ) 2 (-1) (-1) hdef RH.CdBalance.hurwitzOrder hΛ
  have : Fintype (ClassSet (Submodule.finiteIdeleStabilizer RH.CdBalance.hurwitzOrder)) :=
    @Fintype.ofFinite _ (RH.CdData.finite_classSet_of_isOrder (by norm_num) (by norm_num) _ hΛ.isOrder)
  have : Fintype ↥(ModularCurve.ssPlaces 2 1 κ) := (hfin 2 1 κ).fintype
  obtain ⟨Φ₁, -, -⟩ := hCD (κ := κ) 2 X₀ hss₀ (-1) (-1) hdef RH.CdBalance.hurwitzOrder hΛ θ₀ hθ₀ hθ₀Λ
  -- one supersingular place, so one supersingular `j`
  have : Subsingleton (ClassSet (Submodule.finiteIdeleStabilizer RH.CdBalance.hurwitzOrder)) :=
    RH.CdBalance.classNumberOne_two
  have hsub : Subsingleton ↥(ModularCurve.ssPlaces 2 1 κ) := Φ₁.symm.injective.subsingleton
  obtain ⟨V, hV, -, hVj⟩ :=
    RH.CdData.exists_ssPlace_of_moduliPlace_one 2 X (mem_ssJSet_of_supersingular 2 X hss) ⊥ (by simp)
  obtain ⟨V₀, hV₀, -, hV₀j⟩ :=
    RH.CdData.exists_ssPlace_of_moduliPlace_one 2 X₀ (mem_ssJSet_of_supersingular 2 X₀ hss₀) ⊥ (by simp)
  have hVV : V = V₀ := congrArg Subtype.val (Subsingleton.elim (⟨V, hV⟩ : ↥(ModularCurve.ssPlaces 2 1 κ)) ⟨V₀, hV₀⟩)
  have hj : X.j = X₀.j := by rw [← hVj, ← hV₀j, hVV]
  obtain ⟨μ, hμ, hμs⟩ := exists_rational_iso_of_j_eq X X₀ hj
  -- `i + j` in the endomorphism ring of `X₀`
  obtain ⟨hηΛ, hηη⟩ := iAddJ_mem_sq
  obtain ⟨δ₀, hδ₀⟩ : (basisOneIJK (-1 : ℚ) 0 (-1) 1 + basisOneIJK (-1 : ℚ) 0 (-1) 2) ∈ Set.range θ₀ := by
    rw [hθ₀Λ]; exact hηΛ
  have hδδ : δ₀ * δ₀ = -(2 : ↥(WeierstrassCurve.rationalEndSubring κ X₀)) := by
    apply hθ₀
    rw [map_mul, hδ₀, hηη, map_neg, map_ofNat]
  have hδδP : ∀ Q : (X₀.baseChange κ).toAffine.Point,
      (δ₀ : AddMonoid.End (X₀.baseChange κ).toAffine.Point) ((δ₀ : AddMonoid.End (X₀.baseChange κ).toAffine.Point) Q) =
        -(2 • Q) :=
    fun Q => congrArg (fun f : ↥(WeierstrassCurve.rationalEndSubring κ X₀) =>
      (f : AddMonoid.End (X₀.baseChange κ).toAffine.Point) Q) hδδ
  -- carried back to `X`
  let μb : (X.baseChange κ).toAffine.Point ≃+ (X₀.baseChange κ).toAffine.Point := μ
  have hmem := conj_mem_rationalEndSubring X X₀ μb hμ hμs δ₀.2
  refine ⟨⟨conjEnd X X₀ μb δ₀, hmem⟩, end_ext X fun P => ?_⟩
  show μb.symm ((δ₀ : AddMonoid.End (X₀.baseChange κ).toAffine.Point)
      (μb (μb.symm ((δ₀ : AddMonoid.End (X₀.baseChange κ).toAffine.Point) (μb P))))) = -(2 • P)
  rw [AddEquiv.apply_symm_apply, hδδP, map_neg, map_nsmul, AddEquiv.symm_apply_apply]

/-- **Deuring's Frobenius criterion at `2`.** Over an algebraically closed field algebraic over `𝔽₂`, a supersingular
curve has `j² = j` exactly when its endomorphism ring contains `√−2`; here both hold. -/
theorem deuringFrobenius_two (hD : DeuringEvery)
    (hCD : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hfin : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0})
    [CharP κ 2] [Algebra (ZMod 2) κ] [Algebra.IsAlgebraic (ZMod 2) κ]
    (X : WeierstrassCurve κ) [X.IsElliptic] (hss : ∀ P : X.toAffine.Point, 2 • P = 0 → P = 0) :
    X.j ^ 2 = X.j ↔ EndHasSqrtNeg κ X 2 :=
  ⟨fun _ => sqrtNeg_two hD hCD hfin X hss,
    j_frob_of_sqrtNeg hD hCD hfin RH.CdData.isDefiniteRamifiedExactlyAt_two X hss⟩

end Two

/-! ## 9. The Schwarzschild epoch at an inert prime is the quaternion algebra `(−1, −p)` -/

section Schwarzschild

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] {p : ℕ} [Fact p.Prime] [CharP κ p]

/-- The Schwarzschild epoch's curve `y² = x³ − x` (BKL's `u = 1`, `j = 1728`). -/
def schCurve (κ : Type) [Field κ] : WeierstrassCurve κ := ⟨0, 0, 0, -1, 0⟩

omit [IsAlgClosed κ] [DecidableEq κ] [Fact p.Prime] in
theorem schCurve_isElliptic (hp2 : p ≠ 2) : (schCurve κ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  have h2 : (2 : κ) ≠ 0 := Ring.two_ne_zero (by rw [ringChar.eq κ p]; exact hp2)
  have hΔ : (schCurve κ).Δ = 2 ^ 6 := by
    simp [schCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    norm_num
  rw [hΔ]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ h2)

omit [IsAlgClosed κ] [DecidableEq κ] in
/-- Frobenius fixes the Schwarzschild curve: its coefficients are `0` and `−1`. -/
theorem schCurve_map_frobenius : (schCurve κ).map (frobenius κ p) = schCurve κ := by
  ext <;> simp [schCurve]

omit [IsAlgClosed κ] in
/-- **The quarter turn `ι : (x, y) ↦ (−x, i y)`**, `i² = −1`, a change of variables fixing the curve. -/
theorem exists_sch_iota (i : κ) (hi : i ^ 2 = -1) :
    ∃ ι : (schCurve κ).toAffine.Point ≃+ (schCurve κ).toAffine.Point,
      ∀ (x y : κ) (h : (schCurve κ).toAffine.Nonsingular x y),
        ∃ h' : (schCurve κ).toAffine.Nonsingular (-x) (i * y), ι (.some x y h) = .some _ _ h' := by
  have hi0 : i ≠ 0 := by
    intro h0; rw [h0] at hi; norm_num at hi
  set C : WeierstrassCurve.VariableChange κ := ⟨Units.mk0 i hi0, 0, 0, 0⟩ with hCdef
  have hu : ((C.u⁻¹ : κˣ) : κ) = -i := by
    rw [hCdef]
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp
    linear_combination hi
  have hC : C • schCurve κ = schCurve κ := by
    ext
    · rw [WeierstrassCurve.variableChange_a₁]; simp [schCurve, hCdef]
    · rw [WeierstrassCurve.variableChange_a₂]; simp [schCurve, hCdef]
    · rw [WeierstrassCurve.variableChange_a₃]; simp [schCurve, hCdef]
    · rw [WeierstrassCurve.variableChange_a₄, hu]
      simp only [schCurve, hCdef]
      linear_combination (1 - i ^ 2) * hi
    · rw [WeierstrassCurve.variableChange_a₆]; simp [schCurve, hCdef]
  obtain ⟨e, he⟩ := WeierstrassCurve.exists_addEquiv_point_variableChange (schCurve κ) C
  refine ⟨e.trans (pointAddEquivOfEq hC), fun x y h => ?_⟩
  obtain ⟨h', he'⟩ := he x y h
  have ex : ((C.u⁻¹ : κˣ) : κ) ^ 2 * (x - C.r) = -x := by
    rw [hu]; simp only [hCdef]; linear_combination x * hi
  have ey : ((C.u⁻¹ : κˣ) : κ) ^ 3 * (y - C.s * x + (C.s * C.r - C.t)) = i * y := by
    rw [hu]; simp only [hCdef]; linear_combination (-(i * y)) * hi
  have h'' : (schCurve κ).toAffine.Nonsingular (-x) (i * y) := by
    rw [← ex, ← ey]; exact hC ▸ h'
  refine ⟨h'', ?_⟩
  rw [AddEquiv.trans_apply, he', pointAddEquivOfEq_some]
  exact Affine.Point.some_congr ex ey _ _

omit [IsAlgClosed κ] in
theorem pointAddEquivOfEq_rational {W₁ W₂ : WeierstrassCurve κ} (h : W₁ = W₂) :
    (pointAddEquivOfEq h).toAddMonoidHom ∈ WeierstrassCurve.rationalHomSet κ W₁ W₂ ∧
      (pointAddEquivOfEq h).symm.toAddMonoidHom ∈ WeierstrassCurve.rationalHomSet κ W₂ W₁ := by
  subst h
  exact ⟨WeierstrassCurve.id_mem_rationalHomSet κ W₁, WeierstrassCurve.id_mem_rationalHomSet κ W₁⟩

/-- **The Schwarzschild epoch at an inert prime is a quaternion.** At `p ≡ 3 mod 4`, `p ≥ 7`, if `y² = x³ − x` is
supersingular over `κ`, its endomorphism ring contains the quarter turn `ι` and Frobenius `π` with `ι² = −1`, `π² = −p`
and `πι = −ιπ`: the relations of `i`, `j` in the record's algebra `(−1, −p)`. On the proof path: BKL's Schwarzschild bounce
read as a point of Hartnoll–Yang's quaternion model at level `p`. -/
theorem schwarzschild_quaternion (hp4 : p % 4 = 3) (hp5 : 5 ≤ p) {a b : ℚ} (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (hss : ∀ P : (schCurve κ).toAffine.Point, p • P = 0 → P = 0)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ)
    (θ : ↥(WeierstrassCurve.rationalEndSubring κ (schCurve κ)) →+* ℍ[ℚ, a, b])
    (hθ : Function.Injective θ) (hθΛ : Set.range θ = (Λ : Set ℍ[ℚ, a, b])) :
    ∃ ι π : ↥(WeierstrassCurve.rationalEndSubring κ (schCurve κ)),
      ι * ι = -1 ∧ π * π = -(p : ↥(WeierstrassCurve.rationalEndSubring κ (schCurve κ))) ∧ π * ι = -(ι * π) := by
  classical
  have hp : p.Prime := Fact.out
  have : (schCurve κ).IsElliptic := schCurve_isElliptic (by omega)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : κ) two_pos
  obtain ⟨ι, hι⟩ := exists_sch_iota i hi
  have hιr : ι.toAddMonoidHom ∈ WeierstrassCurve.rationalHomSet κ (schCurve κ) (schCurve κ) :=
    rational_of_formula _ _ _ (-1) 0 i 0 0 fun x y h => by
      obtain ⟨h', he⟩ := hι x y h
      have ex : -x = -1 * x + 0 := by ring
      have ey : i * y = i * y + 0 * x + 0 := by ring
      exact ⟨by rw [← ex, ← ey]; exact h', he.trans (Affine.Point.some_congr ex ey _ _)⟩
  obtain ⟨hr, hrs⟩ := pointAddEquivOfEq_rational (schCurve_map_frobenius (κ := κ) (p := p))
  obtain ⟨π, hπ, hππ⟩ := frob_iso_sq hp5 hdef (schCurve κ) hss Λ hΛ θ hθ hθΛ
    (pointAddEquivOfEq (schCurve_map_frobenius (κ := κ) (p := p))) hr hrs
  have hπP : ∀ (x y : κ) (h : (schCurve κ).toAffine.Nonsingular x y),
      (π : AddMonoid.End ((schCurve κ).baseChange κ).toAffine.Point) (.some x y h) =
        .some (x ^ p) (y ^ p) ((schCurve_map_frobenius (κ := κ) (p := p)) ▸
          ((schCurve κ).toAffine.map_nonsingular (frobenius κ p).injective x y).mpr h) := by
    intro x y h
    rw [hπ]
    show pointAddEquivOfEq _ (WeierstrassCurve.ratPointMap (frobenius κ p) (.some x y h)) = _
    rw [WeierstrassCurve.ratPointMap_some, pointAddEquivOfEq_some]
    rfl
  let ιE : ↥(WeierstrassCurve.rationalEndSubring κ (schCurve κ)) := ⟨ι.toAddMonoidHom, Subring.subset_closure hιr⟩
  have hip : i ^ p = -i := by
    obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 3 := ⟨p / 4, by omega⟩
    rw [hk, pow_add, pow_mul, show i ^ 4 = (i ^ 2) ^ 2 by ring, hi]
    norm_num
    linear_combination i * hi
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  let ιb : ((schCurve κ).baseChange κ).toAffine.Point ≃+ ((schCurve κ).baseChange κ).toAffine.Point := ι
  have hιb : ∀ (x y : κ) (h : ((schCurve κ).baseChange κ).toAffine.Nonsingular x y),
      ∃ h' : ((schCurve κ).baseChange κ).toAffine.Nonsingular (-x) (i * y), ιb (.some x y h) = .some _ _ h' :=
    fun x y h => hι x y h
  let πb := (π : AddMonoid.End ((schCurve κ).baseChange κ).toAffine.Point)
  have hπb : ∀ (x y : κ) (h : ((schCurve κ).baseChange κ).toAffine.Nonsingular x y),
      ∃ h' : ((schCurve κ).baseChange κ).toAffine.Nonsingular (x ^ p) (y ^ p), πb (.some x y h) = .some _ _ h' :=
    fun x y h => ⟨_, hπP x y h⟩
  have hneg : ∀ (x y : κ) (h : ((schCurve κ).baseChange κ).toAffine.Nonsingular x y),
      ∃ h' : ((schCurve κ).baseChange κ).toAffine.Nonsingular x (-y), -(Affine.Point.some x y h) = .some _ _ h' := by
    intro x y h
    rw [Affine.Point.neg_some]
    have ey : ((schCurve κ).baseChange κ).toAffine.negY x y = -y := by
      simp [Affine.negY, WeierstrassCurve.baseChange, schCurve]
    exact ⟨by rw [← ey]; exact (Affine.nonsingular_neg _ _).mpr h, Affine.Point.some_congr rfl ey _ _⟩
  refine ⟨ιE, π, end_ext _ fun P => ?_, hππ, end_ext _ fun P => ?_⟩
  · -- `ι² = −1`
    show ιb (ιb P) = -P
    rcases P with _ | ⟨x, y, h⟩
    · show ιb (ιb 0) = -0
      rw [map_zero, map_zero, neg_zero]
    · obtain ⟨h₁, e₁⟩ := hιb x y h
      obtain ⟨h₂, e₂⟩ := hιb _ _ h₁
      obtain ⟨h₃, e₃⟩ := hneg x y h
      rw [e₁, e₂, e₃]
      exact Affine.Point.some_congr (by ring) (by linear_combination y * hi) _ _
  · -- `πι = −ιπ`
    show πb (ιb P) = -(ιb (πb P))
    rcases P with _ | ⟨x, y, h⟩
    · show πb (ιb 0) = -(ιb (πb 0))
      rw [map_zero, map_zero, map_zero, neg_zero]
    · obtain ⟨h₁, e₁⟩ := hιb x y h
      obtain ⟨h₂, e₂⟩ := hπb _ _ h₁
      obtain ⟨h₃, e₃⟩ := hπb x y h
      obtain ⟨h₄, e₄⟩ := hιb _ _ h₃
      obtain ⟨h₅, e₅⟩ := hneg _ _ h₄
      rw [e₁, e₂, e₃, e₄, e₅]
      exact Affine.Point.some_congr (by rw [hodd.neg_pow]) (by rw [mul_pow, hip]; ring) _ _

end Schwarzschild

/-- **The Schwarzschild epoch at an inert prime, from the Fermat tree's statements.** At `p ≡ 3 mod 4`, `p ≥ 7`, over a
field algebraic over `𝔽_p`, a supersingular `y² = x³ − x` has in its endomorphism ring `ι`, `π` with `ι² = −1`, `π² = −p`,
`πι = −ιπ`, through the record's algebra `(−1, −p)` and `DeuringEnd`. -/
theorem schwarzschild_quaternion_of_flt (hD : DeuringEvery)
    (hCD : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hfin : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0})
    (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (hp5 : 5 ≤ p)
    (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p] [Algebra (ZMod p) κ]
    [Algebra.IsAlgebraic (ZMod p) κ] (hss : ∀ P : (schCurve κ).toAffine.Point, p • P = 0 → P = 0) :
    ∃ ι π : ↥(WeierstrassCurve.rationalEndSubring κ (schCurve κ)),
      ι * ι = -1 ∧ π * π = -(p : ↥(WeierstrassCurve.rationalEndSubring κ (schCurve κ))) ∧ π * ι = -(ι * π) := by
  have : (schCurve κ).IsElliptic := schCurve_isElliptic (p := p) (by omega)
  have hdef := RH.CdData.isDefiniteRamifiedExactlyAt_neg_one_family p Fact.out hp4
  obtain ⟨Λ, θ, hΛ, hθ, hθΛ⟩ := deuringEnd_of_flt hD hCD hfin p κ _ _ hdef (schCurve κ) hss
  exact schwarzschild_quaternion hp4 hp5 hdef hss Λ hΛ θ hθ hθΛ

/-! ## 10. The flux corner at `p ≡ 2 mod 3` is the quaternion algebra `(−3, −p)` -/

section Flux

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] {p : ℕ} [Fact p.Prime] [CharP κ p]

/-- The flux corner's curve `y² = x³ + 1` (`j = 0`, the curve of `RH.BilliardBound.fluxCurve`). -/
def fluxE (κ : Type) [Field κ] : WeierstrassCurve κ := ⟨0, 0, 0, 0, 1⟩

omit [IsAlgClosed κ] [DecidableEq κ] in
theorem fluxE_isElliptic (hp2 : p ≠ 2) (hp3 : p ≠ 3) : (fluxE κ).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff]
  have h2 : (2 : κ) ≠ 0 := Ring.two_ne_zero (by rw [ringChar.eq κ p]; exact hp2)
  have h3 : (3 : κ) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff κ p 3).1 (by exact_mod_cast h)
    have hp : p.Prime := Fact.out
    rcases (Nat.dvd_prime Nat.prime_three).1 this with h1 | h1
    · exact hp.one_lt.ne' h1
    · exact hp3 h1
  have hΔ : (fluxE κ).Δ = -(2 ^ 4 * 3 ^ 3) := by
    simp [fluxE, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    norm_num
  rw [hΔ]
  exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)))

omit [IsAlgClosed κ] [DecidableEq κ] in
theorem fluxE_map_frobenius : (fluxE κ).map (frobenius κ p) = fluxE κ := by
  ext <;> simp [fluxE]

omit [IsAlgClosed κ] in
/-- **The third turn `ρ : (x, y) ↦ (ζ x, y)`**, `ζ² + ζ + 1 = 0`, a change of variables fixing the curve. -/
theorem exists_flux_rho (ζ : κ) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ∃ ρ : (fluxE κ).toAffine.Point ≃+ (fluxE κ).toAffine.Point,
      ∀ (x y : κ) (h : (fluxE κ).toAffine.Nonsingular x y),
        ∃ h' : (fluxE κ).toAffine.Nonsingular (ζ * x) y, ρ (.some x y h) = .some _ _ h' := by
  have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  have hζ0 : ζ ≠ 0 := by
    intro h0; rw [h0] at hζ3; norm_num at hζ3
  set C : WeierstrassCurve.VariableChange κ := ⟨Units.mk0 ζ hζ0, 0, 0, 0⟩ with hCdef
  have hu : ((C.u⁻¹ : κˣ) : κ) = ζ ^ 2 := by
    rw [hCdef]
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp
    linear_combination -hζ3
  have hC : C • fluxE κ = fluxE κ := by
    ext
    · rw [WeierstrassCurve.variableChange_a₁]; simp [fluxE, hCdef]
    · rw [WeierstrassCurve.variableChange_a₂]; simp [fluxE, hCdef]
    · rw [WeierstrassCurve.variableChange_a₃]; simp [fluxE, hCdef]
    · rw [WeierstrassCurve.variableChange_a₄]; simp [fluxE, hCdef]
    · rw [WeierstrassCurve.variableChange_a₆, hu]
      simp only [fluxE, hCdef]
      linear_combination (ζ ^ 9 + ζ ^ 6 + ζ ^ 3 + 1) * hζ3
  obtain ⟨e, he⟩ := WeierstrassCurve.exists_addEquiv_point_variableChange (fluxE κ) C
  refine ⟨e.trans (pointAddEquivOfEq hC), fun x y h => ?_⟩
  obtain ⟨h', he'⟩ := he x y h
  have ex : ((C.u⁻¹ : κˣ) : κ) ^ 2 * (x - C.r) = ζ * x := by
    rw [hu]; simp only [hCdef]; linear_combination (ζ * x) * hζ3
  have ey : ((C.u⁻¹ : κˣ) : κ) ^ 3 * (y - C.s * x + (C.s * C.r - C.t)) = y := by
    rw [hu]; simp only [hCdef]; linear_combination (y * (ζ ^ 3 + 1)) * hζ3
  have h'' : (fluxE κ).toAffine.Nonsingular (ζ * x) y := by
    rw [← ex, ← ey]; exact hC ▸ h'
  refine ⟨h'', ?_⟩
  rw [AddEquiv.trans_apply, he', pointAddEquivOfEq_some]
  exact Affine.Point.some_congr ex ey _ _

/-- A definite algebra has no zero divisors. -/
theorem eq_zero_or_eq_zero_of_mul {a b : ℚ} (ha : a < 0) (hb : b < 0) {x y : ℍ[ℚ, a, b]} (h : x * y = 0) :
    x = 0 ∨ y = 0 := by
  have h1 := congrArg nrd h
  rw [RH.CdBalance.nrd_mul, nrd_zero] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact Or.inl ((nrd_eq_zero_iff ha hb x).1 h2)
  · exact Or.inr ((nrd_eq_zero_iff ha hb y).1 h2)

/-- **The flux corner at `p ≡ 2 mod 3` is a quaternion.** At `p ≡ 2 mod 3`, `p ≥ 5`, if `y² = x³ + 1` is supersingular
over `κ`, its endomorphism ring contains the third turn `ρ` and Frobenius `π` with `ρ³ = 1`, `ρ² + ρ + 1 = 0`, `π² = −p`
and `πρ = ρ²π`; so `I = 2ρ + 1` has `I² = −3` and `πI = −Iπ`: the relations of `i`, `j` in the record's algebra
`(−3, −p)`. On the proof path: the flux corner of the eight M-theory fluxes read as a point of Hartnoll–Yang's quaternion
model at level `p`. -/
theorem flux_quaternion (hp3 : p % 3 = 2) (hp5 : 5 ≤ p) {a b : ℚ} (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (hss : ∀ P : (fluxE κ).toAffine.Point, p • P = 0 → P = 0)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ)
    (θ : ↥(WeierstrassCurve.rationalEndSubring κ (fluxE κ)) →+* ℍ[ℚ, a, b])
    (hθ : Function.Injective θ) (hθΛ : Set.range θ = (Λ : Set ℍ[ℚ, a, b])) :
    ∃ ρ π : ↥(WeierstrassCurve.rationalEndSubring κ (fluxE κ)),
      ρ * ρ * ρ = 1 ∧ ρ * ρ + ρ + 1 = 0 ∧ π * π = -(p : ↥(WeierstrassCurve.rationalEndSubring κ (fluxE κ))) ∧
        π * ρ = ρ * ρ * π ∧ (2 * ρ + 1) * (2 * ρ + 1) = -3 ∧ π * (2 * ρ + 1) = -((2 * ρ + 1) * π) := by
  classical
  have hp : p.Prime := Fact.out
  have ha := hdef.neg_left
  have hb := hdef.neg_right
  have : (fluxE κ).IsElliptic := fluxE_isElliptic (p := p) (by omega) (by omega)
  have h2 : (2 : κ) ≠ 0 := Ring.two_ne_zero (by rw [ringChar.eq κ p]; omega)
  have h3 : (3 : κ) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff κ p 3).1 (by exact_mod_cast h)
    rcases (Nat.dvd_prime Nat.prime_three).1 this with h1 | h1 <;> omega
  -- a primitive cube root of unity
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : κ) two_pos
  set ζ : κ := (-1 + r) / 2 with hζdef
  have hζ : ζ ^ 2 + ζ + 1 = 0 := by
    rw [hζdef]; field_simp; linear_combination hr
  have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  have hζ1 : ζ ≠ 1 := by
    intro h1; rw [h1] at hζ; norm_num at hζ; exact h3 hζ
  have hζp : ζ ^ p = ζ ^ 2 := by
    obtain ⟨k, hk⟩ : ∃ k, p = 3 * k + 2 := ⟨p / 3, by omega⟩
    rw [hk, pow_add, pow_mul, hζ3, one_pow, one_mul]
  -- the third turn and Frobenius
  obtain ⟨ρ, hρ⟩ := exists_flux_rho ζ hζ
  have hρr : ρ.toAddMonoidHom ∈ WeierstrassCurve.rationalHomSet κ (fluxE κ) (fluxE κ) :=
    rational_of_formula _ _ _ ζ 0 1 0 0 fun x y h => by
      obtain ⟨h', he⟩ := hρ x y h
      have ex : ζ * x = ζ * x + 0 := by ring
      have ey : y = 1 * y + 0 * x + 0 := by ring
      exact ⟨by rw [← ex, ← ey]; exact h', he.trans (Affine.Point.some_congr ex ey _ _)⟩
  obtain ⟨hr₁, hrs₁⟩ := pointAddEquivOfEq_rational (fluxE_map_frobenius (κ := κ) (p := p))
  obtain ⟨π, hπ, hππ⟩ := frob_iso_sq hp5 hdef (fluxE κ) hss Λ hΛ θ hθ hθΛ
    (pointAddEquivOfEq (fluxE_map_frobenius (κ := κ) (p := p))) hr₁ hrs₁
  have hπP : ∀ (x y : κ) (h : (fluxE κ).toAffine.Nonsingular x y),
      (π : AddMonoid.End ((fluxE κ).baseChange κ).toAffine.Point) (.some x y h) =
        .some (x ^ p) (y ^ p) ((fluxE_map_frobenius (κ := κ) (p := p)) ▸
          ((fluxE κ).toAffine.map_nonsingular (frobenius κ p).injective x y).mpr h) := by
    intro x y h
    rw [hπ]
    show pointAddEquivOfEq _ (WeierstrassCurve.ratPointMap (frobenius κ p) (.some x y h)) = _
    rw [WeierstrassCurve.ratPointMap_some, pointAddEquivOfEq_some]
    rfl
  let ρE : ↥(WeierstrassCurve.rationalEndSubring κ (fluxE κ)) := ⟨ρ.toAddMonoidHom, Subring.subset_closure hρr⟩
  let ρb : ((fluxE κ).baseChange κ).toAffine.Point ≃+ ((fluxE κ).baseChange κ).toAffine.Point := ρ
  have hρb : ∀ (x y : κ) (h : ((fluxE κ).baseChange κ).toAffine.Nonsingular x y),
      ∃ h' : ((fluxE κ).baseChange κ).toAffine.Nonsingular (ζ * x) y, ρb (.some x y h) = .some _ _ h' :=
    fun x y h => hρ x y h
  let πb := (π : AddMonoid.End ((fluxE κ).baseChange κ).toAffine.Point)
  have hπb : ∀ (x y : κ) (h : ((fluxE κ).baseChange κ).toAffine.Nonsingular x y),
      ∃ h' : ((fluxE κ).baseChange κ).toAffine.Nonsingular (x ^ p) (y ^ p), πb (.some x y h) = .some _ _ h' :=
    fun x y h => ⟨_, hπP x y h⟩
  -- `ρ³ = 1`
  have hρ3 : ρE * ρE * ρE = 1 := by
    refine end_ext _ fun P => ?_
    show ρb (ρb (ρb P)) = P
    rcases P with _ | ⟨x, y, h⟩
    · show ρb (ρb (ρb 0)) = 0
      rw [map_zero, map_zero, map_zero]
    · obtain ⟨h₁, e₁⟩ := hρb x y h
      obtain ⟨h₂, e₂⟩ := hρb _ _ h₁
      obtain ⟨h₃, e₃⟩ := hρb _ _ h₂
      rw [e₁, e₂, e₃]
      exact Affine.Point.some_congr (by linear_combination x * hζ3) rfl _ _
  -- `πρ = ρ²π`
  have hπρ : π * ρE = ρE * ρE * π := by
    refine end_ext _ fun P => ?_
    show πb (ρb P) = ρb (ρb (πb P))
    rcases P with _ | ⟨x, y, h⟩
    · show πb (ρb 0) = ρb (ρb (πb 0))
      rw [map_zero, map_zero, map_zero, map_zero]
    · obtain ⟨h₁, e₁⟩ := hρb x y h
      obtain ⟨h₂, e₂⟩ := hπb _ _ h₁
      obtain ⟨h₃, e₃⟩ := hπb x y h
      obtain ⟨h₄, e₄⟩ := hρb _ _ h₃
      obtain ⟨h₅, e₅⟩ := hρb _ _ h₄
      rw [e₁, e₂, e₃, e₄, e₅]
      exact Affine.Point.some_congr (by rw [mul_pow, hζp]; ring) rfl _ _
  -- `ρ ≠ 1`: it moves `(2, 3)`
  have hρ1 : ρE ≠ 1 := by
    intro h1
    have hP₀ : ((fluxE κ).baseChange κ).toAffine.Nonsingular 2 3 := by
      show (fluxE κ).toAffine.Nonsingular 2 3
      rw [Affine.nonsingular_iff']
      refine ⟨by rw [Affine.equation_iff']; simp [fluxE]; norm_num, Or.inr ?_⟩
      simp [fluxE]
      exact ⟨h2, h3⟩
    obtain ⟨h₁, e₁⟩ := hρb 2 3 hP₀
    have := congrArg (fun f : ↥(WeierstrassCurve.rationalEndSubring κ (fluxE κ)) =>
      (f : AddMonoid.End ((fluxE κ).baseChange κ).toAffine.Point) (.some 2 3 hP₀)) h1
    change ρb (.some 2 3 hP₀) = .some 2 3 hP₀ at this
    rw [e₁, Affine.Point.some.injEq] at this
    apply hζ1
    have h22 : ζ * 2 = 1 * 2 := by rw [this.1, one_mul]
    exact mul_right_cancel₀ h2 h22
  -- `ρ² + ρ + 1 = 0`: `(ρ − 1)(ρ² + ρ + 1) = 0` in a domain
  have hq : ρE * ρE + ρE + 1 = 0 := by
    have hfac : (ρE - 1) * (ρE * ρE + ρE + 1) = 0 := by
      rw [show (ρE - 1) * (ρE * ρE + ρE + 1) = ρE * ρE * ρE - 1 by noncomm_ring, hρ3, sub_self]
    have h0 := congrArg θ hfac
    rw [map_mul, map_zero] at h0
    rcases eq_zero_or_eq_zero_of_mul ha hb h0 with h | h
    · exfalso
      apply hρ1
      have : ρE - 1 = 0 := hθ (by rw [h, map_zero])
      exact sub_eq_zero.1 this
    · exact hθ (by rw [h, map_zero])
  refine ⟨ρE, π, hρ3, hq, hππ, hπρ, ?_, ?_⟩
  · have key : (ρE + ρE + 1) * (ρE + ρE + 1) + (1 + 1 + 1) =
        (ρE * ρE + ρE + 1) + (ρE * ρE + ρE + 1) + (ρE * ρE + ρE + 1) + (ρE * ρE + ρE + 1) := by
      noncomm_ring
    rw [hq, add_zero, add_zero, add_zero] at key
    rw [two_mul, show (3 : ↥(WeierstrassCurve.rationalEndSubring κ (fluxE κ))) = 1 + 1 + 1 by norm_num]
    exact eq_neg_of_add_eq_zero_left key
  · have hsum : π * (ρE + ρE + 1) + (ρE + ρE + 1) * π = (ρE * ρE + ρE + 1) * π + (ρE * ρE + ρE + 1) * π := by
      rw [show π * (ρE + ρE + 1) = π * ρE + π * ρE + π by noncomm_ring, hπρ]
      noncomm_ring
    rw [hq, zero_mul, add_zero] at hsum
    rw [two_mul]
    exact eq_neg_of_add_eq_zero_left hsum

end Flux

/-- **The flux corner at `p ≡ 2 mod 3`, from the Fermat tree's statements.** At `p ≡ 2 mod 3`, `p ≥ 5`, over a field
algebraic over `𝔽_p`, a supersingular `y² = x³ + 1` has `ρ`, `π` in its endomorphism ring with the relations of
`flux_quaternion`, through the record's algebra `(−3, −p)` and `DeuringEnd`. -/
theorem flux_quaternion_of_flt (hD : DeuringEvery)
    (hCD : RHIntake.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
    (hfin : RHIntake.FLTInputs.ModularCurve_ssPlaces_finite.{0})
    (p : ℕ) [Fact p.Prime] (hp3 : p % 3 = 2) (hp5 : 5 ≤ p)
    (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p] [Algebra (ZMod p) κ]
    [Algebra.IsAlgebraic (ZMod p) κ] (hss : ∀ P : (fluxE κ).toAffine.Point, p • P = 0 → P = 0) :
    ∃ ρ π : ↥(WeierstrassCurve.rationalEndSubring κ (fluxE κ)),
      ρ * ρ * ρ = 1 ∧ ρ * ρ + ρ + 1 = 0 ∧ π * π = -(p : ↥(WeierstrassCurve.rationalEndSubring κ (fluxE κ))) ∧
        π * ρ = ρ * ρ * π ∧ (2 * ρ + 1) * (2 * ρ + 1) = -3 ∧ π * (2 * ρ + 1) = -((2 * ρ + 1) * π) := by
  have : (fluxE κ).IsElliptic := fluxE_isElliptic (p := p) (by omega) (by omega)
  have hdef := RH.CdData.isDefiniteRamifiedExactlyAt_neg_three_family p Fact.out hp3 (by omega)
  obtain ⟨Λ, θ, hΛ, hθ, hθΛ⟩ := deuringEnd_of_flt hD hCD hfin p κ _ _ hdef (fluxE κ) hss
  exact flux_quaternion hp3 hp5 hdef hss Λ hΛ θ hθ hθΛ

end RH.OggShtuka
