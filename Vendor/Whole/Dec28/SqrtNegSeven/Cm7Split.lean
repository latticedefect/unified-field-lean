import Vendor.Whole.Dec28.SqrtNegSeven.SqrtNegSeven
import Vendor.Whole.Nov20.LevelJoin.HeckeTwoTrace

/-!
# Deuring's criterion for `D = −7`, both directions

* `chi7mZ_eq_neg_one_iff`: `χ₋₇(q) = −1` exactly when `−7` is not a square mod `q` (quadratic reciprocity).
* `SqrtNegSevenEnd`, `cm7_ordinary_of_sqrtNegSevenEnd`, `hasse_cm7_eq`, `hasse_cm7_ne_zero_of_sqrtNegSevenEnd`: the split
  half from a rational `γ` with `γ ∘ γ = [−7]`. With `a² ≡ −7 mod p`, `β = a + γ` has `β² − 2aβ + (a² + 7) = 0`,
  `p ∣ a² + 7`, `p ∤ 2a`, and no integer root, so the Fermat tree's
  `exists_ne_zero_and_char_nsmul_eq_zero_of_comp_self_add_smul_eq_smul_of_dvd_of_not_dvd` gives a point of order `p`.
  (Moved here on 2026-12-28 from `Vendor/Whole/Dec24/SorryFill/Hasse3375.lean`, names unchanged, so that
  `Vendor/Whole/Nov21/ClosedPolynomial/ClosedPolynomial.lean` can import them.)
* **`sqrtNegSevenEnd`**: that statement is a theorem, by `RH.OggShtuka.exists_cm7_sqrt_neg_seven` (`γ = 2ω − 1` from the
  2-isogeny of the curve).
* `cm7_ordinary`, `cm28_ordinary`: `y² = x³ − 35x − 98` and `y² = x³ − 595x + 5586` have a point of order `p` where `−7` is
  a square mod `p`.
* `deuring_criterion_neg3375`, `deuring_criterion_16581375`: a curve with `j = −3375` or `16581375` in characteristic
  `p ≠ 2, 7` has no point of order `p` exactly when `−7` is not a square mod `p`.
* `hasse_cm7_iff`, **`hasse_f3375_iff`**: `[x^{q−1}] (x³ − 35x − 98)^{(q−1)/2} = 0` in `𝔽_q` exactly when `−7` is not a
  square mod `q`, both halves of the record's `RH.ClosedPolynomial.hasse_3375`.

None of this uses RH.
-/

set_option autoImplicit false

noncomputable section

open Polynomial WeierstrassCurve

namespace RH.SorryFill.ClosedPolynomial

/-- **`√−7` on `y² = x³ − 35x − 98`**, as a statement (proved below, `sqrtNegSevenEnd`). Over every algebraically closed field of characteristic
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

/-- **`SqrtNegSevenEnd` is a theorem**: `γ = 2ω − 1`, with `ω` the 2-isogeny of the curve to itself
(`RH.OggShtuka.exists_cm7_sqrt_neg_seven`). -/
theorem sqrtNegSevenEnd : SqrtNegSevenEnd := fun _ _ _ _ p _ _ hp2 _ _ =>
  RH.OggShtuka.exists_cm7_sqrt_neg_seven (RH.OggShtuka.two_ne_zero_of_charP (p := p) hp2)

end RH.SorryFill.ClosedPolynomial

namespace RH.OggShtuka

open RH.SorryFill.ClosedPolynomial

/-! ## The split half with no hypothesis -/

/-- **`y² = x³ − 35x − 98` is ordinary at the primes split in `ℚ(√−7)`**: where `−7` is a square mod `p`, `p ≠ 2, 7`, it has
a nonzero point of order `p` over every algebraically closed field of characteristic `p`. -/
theorem cm7_ordinary {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] {p : ℕ} [Fact p.Prime] [CharP κ p]
    (hp2 : p ≠ 2) (hp7 : p ≠ 7) (hsq : IsSquare (-7 : ZMod p)) :
    ∃ T : (cm7 κ).toAffine.Point, T ≠ 0 ∧ p • T = 0 :=
  cm7_ordinary_of_sqrtNegSevenEnd sqrtNegSevenEnd hp2 hp7 hsq

/-- **`y² = x³ − 595x + 5586` is ordinary at the primes split in `ℚ(√−7)`**: the dual of its 2-isogeny to
`y² = x³ − 560x + 6272 ≅ y² = x³ − 35x − 98` carries a point of order `p` back. -/
theorem cm28_ordinary {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] {p : ℕ} [Fact p.Prime] [CharP κ p]
    (hp2 : p ≠ 2) (hp7 : p ≠ 7) (hsq : IsSquare (-7 : ZMod p)) :
    ∃ T : (cm28 κ).toAffine.Point, T ≠ 0 ∧ p • T = 0 := by
  have h2 : (2 : κ) ≠ 0 := two_ne_zero_of_charP hp2
  have h7 : (7 : κ) ≠ 0 := seven_ne_zero_of_charP hp7
  have : (cm28 κ).IsElliptic := cm28_isElliptic hp2 hp7
  have hQ : (cm28 κ).toAffine.Equation 14 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp [cm28]
    norm_num
  have hgy : (cm28 κ).veluGy 14 0 = 0 := by simp [WeierstrassCurve.veluGy, cm28]
  have hV : (cm28 κ).veluQuotient2 14 0 = ⟨0, 0, 0, -560, 6272⟩ := by
    ext <;> simp [WeierstrassCurve.veluQuotient2, WeierstrassCurve.veluGx, WeierstrassCurve.b₂, cm28] <;> norm_num
  have hΔ : ((cm28 κ).veluQuotient2 14 0).Δ ≠ 0 := by
    rw [hV]
    have : (⟨0, 0, 0, -560, 6272⟩ : WeierstrassCurve κ).Δ = -(2 ^ 24 * 7 ^ 3) := by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]
      norm_num
    rw [this]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h7))
  obtain ⟨φ, -, -, ⟨φ', -, -, hφφ'⟩, -⟩ :=
    WeierstrassCurve.exists_coe_eq_veluPointMap2_and_mem_rationalHomSet_and_comp_eq_two_smul h2 (cm28 κ) hQ hgy hΔ
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-4 : κ) two_pos
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 2 h2 (by linear_combination hu)
  set C : WeierstrassCurve.VariableChange κ := ⟨Units.mk0 u hu0, 0, 0, 0⟩ with hCdef
  have hC : C • (cm28 κ).veluQuotient2 14 0 = cm7 κ := by
    rw [hV]
    ext
    · rw [WeierstrassCurve.variableChange_a₁]; simp [cm7, hCdef]
    · rw [WeierstrassCurve.variableChange_a₂]; simp [cm7, hCdef]
    · rw [WeierstrassCurve.variableChange_a₃]; simp [cm7, hCdef]
    · rw [WeierstrassCurve.variableChange_a₄]
      simp [cm7, hCdef]
      field_simp
      linear_combination (-35 * (u ^ 2 - 4)) * hu
    · rw [WeierstrassCurve.variableChange_a₆]
      simp [cm7, hCdef]
      field_simp
      linear_combination (98 * (u ^ 4 - 4 * u ^ 2 + 16)) * hu
  obtain ⟨e, -⟩ := WeierstrassCurve.exists_addEquiv_point_variableChange ((cm28 κ).veluQuotient2 14 0) C
  let μ := e.trans (pointAddEquivOfEq hC)
  let φ'' : ((cm28 κ).veluQuotient2 14 0).toAffine.Point →+ (cm28 κ).toAffine.Point := φ'
  refine ordinary_of_map φ'' φ 2 (not_dvd_two_int hp2) (fun Q => ?_)
    (ordinary_of_addEquiv μ.symm (cm7_ordinary hp2 hp7 hsq))
  have h' : φ (φ'' Q) = 2 • Q := DFunLike.congr_fun hφφ' Q
  rw [h', two_nsmul, two_zsmul]

/-! ## Deuring's criterion -/

/-- **Deuring's criterion for `j = −3375`**: over an algebraically closed field of characteristic `p ≠ 2, 7`, a curve with
`j = −3375` has no nonzero point of order `p` exactly when `−7` is not a square mod `p` (`p` inert in `ℚ(√−7)`). -/
theorem deuring_criterion_neg3375 {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] {p : ℕ} [Fact p.Prime]
    [CharP κ p] (hp2 : p ≠ 2) (hp7 : p ≠ 7) (W : WeierstrassCurve κ) [W.IsElliptic] (hj : W.j = -3375) :
    (∀ P : W.toAffine.Point, p • P = 0 → P = 0) ↔ ¬ IsSquare (-7 : ZMod p) := by
  refine ⟨fun hss hsq => ?_, jNeg3375_supersingular W hj⟩
  have : (cm7 κ).IsElliptic := cm7_isElliptic hp2 hp7
  obtain ⟨T, hT0, hT⟩ := ordinary_of_j_eq W (cm7 κ)
    (hj.trans (cm7_j (two_ne_zero_of_charP hp2) (seven_ne_zero_of_charP hp7)).symm) (cm7_ordinary hp2 hp7 hsq)
  exact hT0 (hss T hT)

/-- **Deuring's criterion for `j = 16581375`**, the CM epoch of discriminant `−28`: over an algebraically closed field of
characteristic `p ≠ 2, 7`, a curve with `j = 16581375` has no nonzero point of order `p` exactly when `−7` is not a square
mod `p`. -/
theorem deuring_criterion_16581375 {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] {p : ℕ} [Fact p.Prime]
    [CharP κ p] (hp2 : p ≠ 2) (hp7 : p ≠ 7) (W : WeierstrassCurve κ) [W.IsElliptic] (hj : W.j = 16581375) :
    (∀ P : W.toAffine.Point, p • P = 0 → P = 0) ↔ ¬ IsSquare (-7 : ZMod p) := by
  refine ⟨fun hss hsq => ?_, cm28Epoch_supersingular W hj⟩
  have : (cm28 κ).IsElliptic := cm28_isElliptic hp2 hp7
  obtain ⟨T, hT0, hT⟩ := ordinary_of_j_eq W (cm28 κ)
    (hj.trans (cm28_j (two_ne_zero_of_charP hp2) (seven_ne_zero_of_charP hp7)).symm) (cm28_ordinary hp2 hp7 hsq)
  exact hT0 (hss T hT)

/-! ## The record's `hasse_3375`, both halves -/

/-- **The Hasse invariant of `y² = x³ − 35x − 98` vanishes exactly at the primes inert in `ℚ(√−7)`.** -/
theorem hasse_cm7_iff {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (hq7 : q ≠ 7) :
    (cm7 (ZMod q)).hasseInvariant q = 0 ↔ ¬ IsSquare (-7 : ZMod q) :=
  ⟨fun h hsq => hasse_cm7_ne_zero_of_sqrtNegSevenEnd sqrtNegSevenEnd hq2 hq7 hsq h, hasse_cm7⟩

/-- **`[x^{q−1}] (x³ − 35x − 98)^{(q−1)/2} = 0` in `𝔽_q` exactly when `−7` is not a square mod `q`**, for every prime
`q ≠ 2, 7`. -/
theorem hasse_f3375_iff {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) (hq7 : q ≠ 7) :
    ((X ^ 3 - 35 * X - 98 : (ZMod q)[X]) ^ ((q - 1) / 2)).coeff (q - 1) = 0 ↔ ¬ IsSquare (-7 : ZMod q) := by
  refine ⟨fun h => ?_, hasse_f3375⟩
  rw [← hasse_cm7_iff hq2 hq7, hasse_cm7_eq, h, mul_zero]

end RH.OggShtuka

#print axioms RH.SorryFill.ClosedPolynomial.sqrtNegSevenEnd
#print axioms RH.OggShtuka.cm7_ordinary
#print axioms RH.OggShtuka.cm28_ordinary
#print axioms RH.OggShtuka.deuring_criterion_neg3375
#print axioms RH.OggShtuka.deuring_criterion_16581375
#print axioms RH.OggShtuka.hasse_cm7_iff
#print axioms RH.OggShtuka.hasse_f3375_iff
