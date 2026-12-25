import Vendor.Whole.Nov21.ClosedPolynomial.ClosedPolynomial
import Vendor.Whole.Dec23.DeuringBridge.CMReductionSeven
import Vendor.Whole.Dec23.DeuringBridge.EpochSupersingular

/-!
# `hasse_3375`: the inert half is the tree's, the split half is `√−7` on `y² = x³ − 35x − 98`

`RH.ClosedPolynomial.hasse_3375` (`Vendor/Whole/Nov21/ClosedPolynomial/ClosedPolynomial.lean`, left as `sorry`): for a
prime `q ≥ 5`, `q ≠ 7`, the Hasse coefficient `[x^{q−1}] (x³ − 35x − 98)^{(q−1)/2}` vanishes mod `q` exactly when
`χ₋₇(q) = −1`.

* `chi7mZ_eq_neg_one_iff`: `χ₋₇(q) = −1` exactly when `−7` is not a square mod `q` (quadratic reciprocity,
  `legendreSym.quadratic_reciprocity'`, and `legendreSym.at_neg_one`).
* The inert half, `χ₋₇(q) = −1 → hasse = 0`, is the tree's `RH.OggShtuka.hasse_f3375` (Deuring: Frobenius anticommutes
  with the endomorphism `√−7` built from Vélu's 7-isogeny in `RH.OggShtuka.cm7_supersingular`).
* The split half, `−7` a square mod `q` → `hasse ≠ 0`, follows here from `SqrtNegSevenEnd`: a rational endomorphism `γ`
  of `y² = x³ − 35x − 98` over every algebraically closed field of characteristic `p ≠ 2, 7` with `γ ∘ γ = [−7]`. With
  `b² ≡ −7 mod q`, `β = b + γ` has `β² − 2bβ + (b² + 7) = 0`, `q ∣ b² + 7`, `q ∤ 2b`, and no integer root, so the Fermat
  tree's `WeierstrassCurve.exists_ne_zero_and_char_nsmul_eq_zero_of_comp_self_add_smul_eq_smul_of_dvd_of_not_dvd` gives a
  point of order `q` and `RH.OggShtuka.hasse_eq_zero_iff_noTorsion` a nonzero Hasse invariant (the shape of
  `RH.OggShtuka.cm8_ordinary`, `hasse_cm8_iff` for `j = 8000`).

So `hasse_3375_of_sqrtNegSevenEnd` is the record's statement with `SqrtNegSevenEnd` as its one hypothesis. What is left
is `SqrtNegSevenEnd` itself: `cm7_supersingular` constructs `√−7 = μ ∘ φ` inside its proof but proves only that Frobenius
anticommutes with it, not that it is rational nor that its square is `[−7]`. None of this uses RH.
-/

set_option autoImplicit false

noncomputable section

open Polynomial WeierstrassCurve

namespace RH.SorryFill.ClosedPolynomial

/-- **The missing input: `√−7` on `y² = x³ − 35x − 98`.** Over every algebraically closed field of characteristic
`p ≠ 2, 7` the curve has a rational endomorphism whose square is `[−7]`. -/
def SqrtNegSevenEnd : Prop :=
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] (p : ℕ) [Fact p.Prime] [CharP κ p], p ≠ 2 → p ≠ 7 →
    ∀ [(RH.OggShtuka.cm7 κ).IsElliptic],
      ∃ γ : (RH.OggShtuka.cm7 κ).toAffine.Point →+ (RH.OggShtuka.cm7 κ).toAffine.Point,
        γ ∈ WeierstrassCurve.rationalHomSet κ (RH.OggShtuka.cm7 κ) (RH.OggShtuka.cm7 κ) ∧
          γ.comp γ = (-7 : ℤ) • AddMonoidHom.id _

theorem zmod7_two_ne_zero : ((2 : ℤ) : ZMod 7) ≠ 0 := by decide
theorem zmod7_four_ne_zero : ((4 : ℤ) : ZMod 7) ≠ 0 := by decide
theorem zmod7_isSquare_two : IsSquare ((2 : ℤ) : ZMod 7) := ⟨3, by decide⟩
theorem zmod7_isSquare_four : IsSquare ((4 : ℤ) : ZMod 7) := ⟨2, by decide⟩
theorem zmod7_not_isSquare_three : ¬ IsSquare ((3 : ℤ) : ZMod 7) := by decide
theorem zmod7_not_isSquare_five : ¬ IsSquare ((5 : ℤ) : ZMod 7) := by decide
theorem zmod7_not_isSquare_six : ¬ IsSquare ((6 : ℤ) : ZMod 7) := by decide

/-- **`χ₋₇(q) = −1` exactly when `−7` is not a square mod `q`**, for an odd prime `q ≠ 7`: `(−7/q) = (−1/q)(7/q)` and
quadratic reciprocity `(7/q) = (−1/q)(q/7)`, so `(−7/q) = (q/7)`, which is `1` at `q ≡ 1, 2, 4 mod 7`. -/
theorem chi7mZ_eq_neg_one_iff (q : ℕ) [hq : Fact q.Prime] (hq2 : q ≠ 2) (hq7 : q ≠ 7) :
    RH.LevelJoin.HeckeTwo.chi7mZ q = -1 ↔ ¬ IsSquare (-7 : ZMod q) := by
  have h7 : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hq7' : (7 : ℕ) ≠ q := fun h => hq7 h.symm
  have hne : ((-7 : ℤ) : ZMod q) ≠ 0 := by
    intro h
    have h1 : ((7 : ℤ) : ZMod q) = 0 := by
      have := congrArg Neg.neg h
      simpa using this
    have : (q : ℤ) ∣ 7 := (ZMod.intCast_zmod_eq_zero_iff_dvd 7 q).1 h1
    have : q ∣ 7 := by exact_mod_cast this
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).1 this with h | h
    · exact hq.out.one_lt.ne' h
    · exact hq7 h
  -- the Legendre symbol of `−7` at `q` is that of `q` at `7`
  have hleg : legendreSym q (-7) = legendreSym 7 q := by
    have hmul : legendreSym q (-7) = legendreSym q (-1) * legendreSym q 7 := by
      rw [show (-7 : ℤ) = -1 * 7 by norm_num, legendreSym.mul]
    have hrec := legendreSym.quadratic_reciprocity' (p := 7) (q := q) (by norm_num) hq2
    simp only [Nat.cast_ofNat] at hrec
    rw [hmul, legendreSym.at_neg_one hq2, hrec, ZMod.χ₄_nat_eq_if_mod_four]
    have hq' : q % 2 = 1 := (hq.out.eq_two_or_odd).resolve_left hq2
    rw [if_neg (by omega), show 7 / 2 * (q / 2) = 3 * (q / 2) by norm_num]
    have h4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases h4 with h4 | h4
    · have he : Even (3 * (q / 2)) := Nat.even_mul.mpr (Or.inr ⟨q / 4, by omega⟩)
      rw [if_pos h4, he.neg_one_pow]
      ring
    · have ho : Odd (3 * (q / 2)) := Nat.odd_mul.mpr ⟨⟨1, rfl⟩, ⟨q / 4, by omega⟩⟩
      rw [if_neg (by omega), ho.neg_one_pow]
      ring
  have hsq : ¬ IsSquare (-7 : ZMod q) ↔ legendreSym q (-7) = -1 := by
    rw [legendreSym.eq_neg_one_iff]
    push_cast
    rfl
  rw [hsq, hleg, legendreSym.mod 7 (q : ℤ)]
  have hr0 : q % 7 ≠ 0 := by
    intro h0
    have : 7 ∣ q := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hq.out).1 this with h | h
    · norm_num at h
    · exact hq7 h.symm
  have hcast : ((q : ℤ) % ((7 : ℕ) : ℤ)) = ((q % 7 : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast]
  unfold RH.LevelJoin.HeckeTwo.chi7mZ
  rw [if_neg hr0]
  have hr : q % 7 < 7 := Nat.mod_lt _ (by norm_num)
  generalize q % 7 = r at hr hr0 ⊢
  have l1 : legendreSym 7 1 = 1 := legendreSym.at_one 7
  have l2 : legendreSym 7 2 = 1 := (legendreSym.eq_one_iff 7 zmod7_two_ne_zero).mpr zmod7_isSquare_two
  have l4 : legendreSym 7 4 = 1 := (legendreSym.eq_one_iff 7 zmod7_four_ne_zero).mpr zmod7_isSquare_four
  have l3 : legendreSym 7 3 = -1 := (legendreSym.eq_neg_one_iff 7).mpr zmod7_not_isSquare_three
  have l5 : legendreSym 7 5 = -1 := (legendreSym.eq_neg_one_iff 7).mpr zmod7_not_isSquare_five
  have l6 : legendreSym 7 6 = -1 := (legendreSym.eq_neg_one_iff 7).mpr zmod7_not_isSquare_six
  interval_cases r <;> simp_all


open RH.OggShtuka in
/-- **`y² = x³ − 35x − 98` is ordinary at the primes split in `ℚ(√−7)`, given `√−7`.** If `−7 ≡ a² mod p`, then
`β = a + γ` satisfies `β² − 2aβ + (a² + 7) = 0` with `p ∣ a² + 7`, `p ∤ 2a` and no integer root, and the Fermat tree's
`exists_ne_zero_and_char_nsmul_eq_zero_of_comp_self_add_smul_eq_smul_of_dvd_of_not_dvd` gives a point of order `p`. -/
theorem cm7_ordinary_of_sqrtNegSevenEnd (H : SqrtNegSevenEnd) {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    {p : ℕ} [hp : Fact p.Prime] [CharP κ p] (hp2 : p ≠ 2) (hp7 : p ≠ 7) (hsq : IsSquare (-7 : ZMod p)) :
    ∃ T : (cm7 κ).toAffine.Point, T ≠ 0 ∧ p • T = 0 := by
  have : (cm7 κ).IsElliptic := cm7_isElliptic hp2 hp7
  obtain ⟨γ, hγr, hγγ⟩ := H κ p hp2 hp7
  obtain ⟨s, hs⟩ := hsq
  set a : ℤ := (s.val : ℤ) with hadef
  have ha : ((a : ℤ) : ZMod p) ^ 2 = -7 := by
    rw [hadef, Int.cast_natCast, ZMod.natCast_zmod_val, sq, hs]
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hq : (p : ℤ) ∣ a ^ 2 + 7 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ha]
    ring
  have ht : ¬ (p : ℤ) ∣ 2 * a := by
    intro h
    rcases hpZ.dvd_or_dvd h with h' | h'
    · exact not_dvd_two_int hp2 h'
    · have h7 : (p : ℤ) ∣ 7 := (Int.dvd_add_right (dvd_pow h' two_ne_zero)).mp hq
      have h7' : p ∣ 7 := by exact_mod_cast h7
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).1 h7' with h1 | h1
      · exact hp.out.one_lt.ne' h1
      · exact hp7 h1
  let γE : AddMonoid.End ((cm7 κ).baseChange κ).toAffine.Point := γ
  have hγE : γE ∈ WeierstrassCurve.rationalEndSubring κ (cm7 κ) :=
    (WeierstrassCurve.mem_rationalEndSubring_iff_mem_rationalHomSet κ (cm7 κ) γE).2 hγr
  have hβE : ((a : AddMonoid.End ((cm7 κ).baseChange κ).toAffine.Point) + γE) ∈
      WeierstrassCurve.rationalEndSubring κ (cm7 κ) :=
    add_mem (intCast_mem _ a) hγE
  have hβr := (WeierstrassCurve.mem_rationalEndSubring_iff_mem_rationalHomSet κ (cm7 κ) _).1 hβE
  let β : (cm7 κ).toAffine.Point →+ (cm7 κ).toAffine.Point :=
    (a : AddMonoid.End ((cm7 κ).baseChange κ).toAffine.Point) + γE
  have hβP : ∀ P, β P = a • P + γ P := fun P =>
    congrArg (· + γ P) (AddMonoid.End.intCast_apply a P)
  have hγγP : ∀ P, γ (γ P) = (-7 : ℤ) • P := fun P => DFunLike.congr_fun hγγ P
  have hchar : β.comp β + (a ^ 2 + 7) • AddMonoidHom.id _ = (2 * a) • β := by
    ext P
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
      hβP, map_add, map_zsmul, hγγP]
    module
  exact WeierstrassCurve.exists_ne_zero_and_char_nsmul_eq_zero_of_comp_self_add_smul_eq_smul_of_dvd_of_not_dvd p
    (cm7 κ) hβr (2 * a) (a ^ 2 + 7) hchar (fun m hm => by nlinarith [sq_nonneg (m - a)]) hq ht

open RH.OggShtuka in
/-- The Hasse invariant of `cm7` is `4^{(q−1)/2}` times the record's coefficient. -/
theorem hasse_cm7_eq (q : ℕ) [Fact q.Prime] :
    (cm7 (ZMod q)).hasseInvariant q =
      4 ^ ((q - 1) / 2) * ((X ^ 3 - 35 * X - 98 : (ZMod q)[X]) ^ ((q - 1) / 2)).coeff (q - 1) := by
  have htt : (cm7 (ZMod q)).twoTorsionPolynomial.toPoly = C 4 * (X ^ 3 - 35 * X - 98) := by
    simp [WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, cm7, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, map_ofNat]
    ring
  rw [WeierstrassCurve.hasseInvariant, htt, mul_pow, ← C_pow, coeff_C_mul]

open RH.OggShtuka in
/-- **The split half, given `√−7`**: where `−7` is a square mod `q`, the Hasse invariant of `cm7` is nonzero. -/
theorem hasse_cm7_ne_zero_of_sqrtNegSevenEnd (H : SqrtNegSevenEnd) {q : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2)
    (hq7 : q ≠ 7) (hsq : IsSquare (-7 : ZMod q)) : (cm7 (ZMod q)).hasseInvariant q ≠ 0 := by
  intro hH
  have : (cm7 (ZMod q)).IsElliptic := cm7_isElliptic hq2 hq7
  classical
  have hss := noTorsion_of_finiteSubfields (cm7 (ZMod q)) (κ := AlgebraicClosure (ZMod q))
    ((hasse_eq_zero_iff_noTorsion hq2 _).1 hH)
  have hmap : (cm7 (ZMod q)).map (algebraMap (ZMod q) (AlgebraicClosure (ZMod q))) =
      cm7 (AlgebraicClosure (ZMod q)) := by
    ext <;> simp only [cm7, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_ofNat]
  rw [hmap] at hss
  have : CharP (AlgebraicClosure (ZMod q)) q :=
    charP_of_injective_algebraMap (algebraMap (ZMod q) (AlgebraicClosure (ZMod q))).injective q
  obtain ⟨T, hT0, hT⟩ := cm7_ordinary_of_sqrtNegSevenEnd H (κ := AlgebraicClosure (ZMod q)) hq2 hq7 hsq
  exact hT0 (hss T hT)

/-- **The record's `hasse_3375` with `SqrtNegSevenEnd` as its one hypothesis.** For a prime `q ≥ 5`, `q ≠ 7`,
`[x^{q−1}] (x³ − 35x − 98)^{(q−1)/2} = 0` in `𝔽_q` exactly when `χ₋₇(q) = −1`. The inert half is
`RH.OggShtuka.hasse_f3375`; the split half is `hasse_cm7_ne_zero_of_sqrtNegSevenEnd`. Not RH. -/
theorem hasse_3375_of_sqrtNegSevenEnd (H : SqrtNegSevenEnd) (q : ℕ) [Fact q.Prime] (hq : 5 ≤ q) (h7 : q ≠ 7) :
    RH.ClosedPolynomial.hasse q (RH.ClosedPolynomial.f3375 q) = 0 ↔ RH.LevelJoin.HeckeTwo.chi7mZ q = -1 := by
  have hq2 : q ≠ 2 := by omega
  rw [chi7mZ_eq_neg_one_iff q hq2 h7]
  unfold RH.ClosedPolynomial.hasse RH.ClosedPolynomial.f3375
  constructor
  · intro h hsq
    apply hasse_cm7_ne_zero_of_sqrtNegSevenEnd H hq2 h7 hsq
    rw [hasse_cm7_eq, h, mul_zero]
  · intro hns
    exact RH.OggShtuka.hasse_f3375 hns

/-- **The inert half of `hasse_3375`, unconditionally**: `χ₋₇(q) = −1` gives the vanishing (`RH.OggShtuka.hasse_f3375`
with `chi7mZ_eq_neg_one_iff`). Not RH. -/
theorem hasse_3375_inert (q : ℕ) [Fact q.Prime] (hq : 5 ≤ q) (h7 : q ≠ 7) (hχ : RH.LevelJoin.HeckeTwo.chi7mZ q = -1) :
    RH.ClosedPolynomial.hasse q (RH.ClosedPolynomial.f3375 q) = 0 := by
  have hq2 : q ≠ 2 := by omega
  unfold RH.ClosedPolynomial.hasse RH.ClosedPolynomial.f3375
  exact RH.OggShtuka.hasse_f3375 ((chi7mZ_eq_neg_one_iff q hq2 h7).1 hχ)

example : (SqrtNegSevenEnd → type_of% @RH.ClosedPolynomial.hasse_3375) := fun H => hasse_3375_of_sqrtNegSevenEnd H

end RH.SorryFill.ClosedPolynomial

#print axioms RH.SorryFill.ClosedPolynomial.chi7mZ_eq_neg_one_iff
#print axioms RH.SorryFill.ClosedPolynomial.hasse_3375_of_sqrtNegSevenEnd
#print axioms RH.SorryFill.ClosedPolynomial.hasse_3375_inert
