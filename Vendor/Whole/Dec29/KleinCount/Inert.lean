import Vendor.Whole.Dec29.KleinCount.ECubed
import Vendor.Whole.Dec23.DeuringBridge.CMReductionSeven
import Vendor.Whole.Dec25.CongruentNumbers.PointCount
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_trace_frobenius_tateModule_eq_card_add_one_sub
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_card_torsion_of_isAlgClosed

/-!
# `#E(𝔽_p) = p + 1` at every prime inert in `ℚ(√−7)`, from the tree's supersingularity of `cm7`

Tom, 2026-12-29: "Prove a_p(E)=0 inert", "Turn the tree's cm7_supersingular into the count #E(F_p) = p + 1 at inert primes".

`E` is `RH.OggShtuka.cm7`, `y² = x³ − 35x − 98`, with CM by `ℤ[(1 + √−7)/2]`. The tree proves it supersingular at every prime `p` with
`−7` not a square mod `p` (`RH.OggShtuka.cm7_supersingular`). Inside that proof it builds an endomorphism `α`, Vélu's 7-isogeny followed
by the twist `u² = −7` back to `E`. With Frobenius `π`, it has `π α = −α π`, because `uᵖ = −u`.

* `cm7_exists_anticomm`: that `α`, exported. Its proof is `cm7_supersingular`'s, word for word, up to the last step, which now returns
  `α` instead of applying the no-torsion mechanism. Over an algebraically closed field of characteristic `p`,
  `π(α P) = −α(π P)`, and `α P = 0 → 7P = 0`.
* `trace_eq_zero_of_anticomm`: on a free module of finite rank over a domain of characteristic 0, if `S A = −A S` with `A` injective,
  then `tr S = 0`. In matrices: `adj(A) S A = −det(A) S`, and its trace is `det(A) tr S`; since `det A ≠ 0`, `tr S = 0`.
* `natCard_cm7`: if `−7` is not a square mod `p`, then `#E(𝔽_p) = p + 1`. The proof runs on the 2-adic Tate module of `E` over
  `𝔽̄_p`:
  - Galois Frobenius `σ` and the transported `α` anticommute there, and `α` is injective there, because its kernel is 7-torsion.
  - So `tr σ = 0`.
  - The FLT tree's `WeierstrassCurve.trace_frobenius_tateModule_eq_card_add_one_sub` says `tr σ = p + 1 − #E(𝔽_p)`.
* `aE_eq_zero`, `cm7Count_eq`: the same in `ECubed.lean`'s count, `a_p(E) = 0`.
* `not_isSquare_neg_seven`: `−7` is not a square mod `p` exactly when `p ≡ 3, 5, 6 (mod 7)`, by quadratic reciprocity.
  `aE_eq_zero_of_mod`: so `a_p(E) = 0` at every prime `p ≡ 3, 5, 6 (mod 7)`.
* `kleinCount_eq_three_aE_of_six`: at `p ≡ 6 (mod 7)`, where `χ(p) = 1`, the `E³` formula `#X(𝔽_p) = p + 1 − 3 a_p(E)` now holds with no
  hypothesis: both sides are `p + 1`.

What it means for `E³`. The trace formula `#X(𝔽_p) = p + 1 − a_p(E)(1 + χ(p) + χ(p)²)` is now proved at every prime `p ≢ 1 (mod 7)`:
- at `p ≡ 2, 4` the factor `1 + χ + χ²` is 0, and `kleinCount_of_not_one` gives the count;
- at `p ≡ 3, 5, 6`, `a_p(E) = 0` (this file).
Only `p ≡ 1 (mod 7)` is left: `KleinTraceIsThreeE`.
-/

set_option autoImplicit false

noncomputable section

open QuaternionAlgebra WeierstrassCurve RH.OggShtuka RH.RHCurves
open scoped Quaternion

namespace RH.KleinCount

/-! ## 1. The anticommuting endomorphism of `cm7`, exported -/

/-- Frobenius fixes `cm7`. -/
theorem cm7_map_frobenius {κ : Type} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p] :
    (cm7 κ).map (frobenius κ p) = cm7 κ := by
  ext <;> simp only [cm7, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_ofNat]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- **The endomorphism of `cm7` that anticommutes with Frobenius** at a prime inert in `ℚ(√−7)`: Vélu's 7-isogeny followed by the twist
`u² = −7`. The proof is `RH.OggShtuka.cm7_supersingular`'s, ending by returning `α`. -/
theorem cm7_exists_anticomm {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] {p : ℕ} [hp : Fact p.Prime]
    [CharP κ p] (hp7 : ¬ IsSquare (-7 : ZMod p)) :
    ∃ α : (cm7 κ).toAffine.Point →+ (cm7 κ).toAffine.Point,
      (∀ P, frobPt p (cm7 κ) (cm7_map_frobenius (κ := κ) (p := p)) (α P) =
        -(α (frobPt p (cm7 κ) (cm7_map_frobenius (κ := κ) (p := p)) P))) ∧
      (∀ P, α P = 0 → (7 : ℕ) • P = 0) := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hp7 ⟨1, rfl⟩
  have hp7' : p ≠ 7 := by
    rintro rfl
    exact hp7 ⟨0, by rw [mul_zero, neg_eq_zero]; exact_mod_cast ZMod.natCast_self 7⟩
  have h2 : (2 : κ) ≠ 0 := two_ne_zero_of_charP hp2
  have h7 : (7 : κ) ≠ 0 := seven_ne_zero_of_charP hp7'
  have : (cm7 κ).IsElliptic := cm7_isElliptic hp2 hp7'
  have hΔ : (cm7 κ).Δ ≠ 0 := by
    rw [cm7_Δ]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h7))
  -- the point `Q = (t, y)` and its multiples
  obtain ⟨t, ht⟩ : ∃ t : κ, t ^ 3 + 7 * t ^ 2 - 21 * t - 91 = 0 := by
    have hdeg : (Polynomial.X ^ 3 + 7 * Polynomial.X ^ 2 - 21 * Polynomial.X - 91 : Polynomial κ).natDegree = 3 := by
      compute_degree!
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root
      (Polynomial.X ^ 3 + 7 * Polynomial.X ^ 2 - 21 * Polynomial.X - 91 : Polynomial κ)
      (ne_of_gt (Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [hdeg]; norm_num)))
    exact ⟨t, by simpa using ht⟩
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 3 - 35 * t - 98) two_pos
  have hy0 : y ≠ 0 := seven_y_ne ht hy h2 h7
  have h4 : (4 : κ) ≠ 0 := by rw [show (4 : κ) = 2 ^ 2 by norm_num]; exact pow_ne_zero _ h2
  have h8 : (8 : κ) ≠ 0 := by rw [show (8 : κ) = 2 ^ 3 by norm_num]; exact pow_ne_zero _ h2
  have h16 : (16 : κ) ≠ 0 := by rw [show (16 : κ) = 2 ^ 4 by norm_num]; exact pow_ne_zero _ h2
  obtain ⟨X2, hX2⟩ : ∃ X2 : κ, 4 * X2 = -t ^ 2 - 6 * t + 7 := ⟨(-t ^ 2 - 6 * t + 7) / 4, by field_simp⟩
  obtain ⟨Y2, hY2⟩ : ∃ Y2 : κ, 16 * Y2 = y * (t ^ 2 + 2 * t - 47) :=
    ⟨y * (t ^ 2 + 2 * t - 47) / 16, by field_simp⟩
  obtain ⟨X3, hX3⟩ : ∃ X3 : κ, 4 * X3 = t ^ 2 + 2 * t - 35 := ⟨(t ^ 2 + 2 * t - 35) / 4, by field_simp⟩
  obtain ⟨Y3, hY3⟩ : ∃ Y3 : κ, 8 * Y3 = y * (t ^ 2 + 4 * t - 29) :=
    ⟨y * (t ^ 2 + 4 * t - 29) / 8, by field_simp⟩
  have hX2t : X2 ≠ t := seven_X2_ne ht hX2 h2 h7
  have hX3t : X3 ≠ t := seven_X3_ne ht hX3 h2 h7
  have hX3X2 : X3 ≠ X2 := seven_X3_ne_X2 ht hX2 hX3 h2 h7
  have hY30 : Y3 ≠ 0 := seven_Y3_ne ht hy hY3 h2 h7
  have hns : ∀ {a b : κ}, b ^ 2 = a ^ 3 - 35 * a - 98 → (cm7 κ).toAffine.Nonsingular a b := fun {a b} hab =>
    ((cm7 κ).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp (by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp only [cm7]
      linear_combination hab)
  have hQn := hns hy
  have hP2n := hns (seven_eq2 ht hy hX2 hY2 h2)
  have hP3n := hns (seven_eq3 ht hy hX3 hY3 h2)
  have ha1 : (cm7 κ).toAffine.a₁ = 0 := rfl
  have ha2 : (cm7 κ).toAffine.a₂ = 0 := rfl
  have ha3 : (cm7 κ).toAffine.a₃ = 0 := rfl
  have ha1' : (cm7 κ).a₁ = 0 := rfl
  have ha3' : (cm7 κ).a₃ = 0 := rfl
  set Q : (cm7 κ).toAffine.Point := .some t y hQn with hQdef
  set P2 : (cm7 κ).toAffine.Point := .some X2 Y2 hP2n with hP2def
  set P3 : (cm7 κ).toAffine.Point := .some X3 Y3 hP3n with hP3def
  have hyne : y ≠ (cm7 κ).toAffine.negY t y := by
    simp only [WeierstrassCurve.Affine.negY, cm7]
    intro h
    exact hy0 (cancel_left h2 (by linear_combination h))
  have h2Q : (2 : ℕ) • Q = P2 := by
    rw [two_nsmul, hQdef, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyne]
    set l1 := (cm7 κ).toAffine.slope t t y y with hl1def
    have hl1 : l1 * (2 * y) = 3 * t ^ 2 - 35 := by
      have h2y : y - (cm7 κ).toAffine.negY t y ≠ 0 := sub_ne_zero.mpr hyne
      rw [hl1def, WeierstrassCurve.Affine.slope_of_Y_ne rfl hyne, div_mul_eq_mul_div, div_eq_iff h2y]
      simp only [WeierstrassCurve.Affine.negY, cm7]
      ring
    have hx := seven_dbl_x ht hy hX2 hl1 h2 hy0
    have hyy := seven_dbl_y ht hy hX2 hY2 hl1 h2 hy0
    refine WeierstrassCurve.Affine.Point.some_congr ?_ ?_ _ _
    · simp only [WeierstrassCurve.Affine.addX, ha1, ha2]
      linear_combination hx
    · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.addX, ha1, ha2, ha3]
      linear_combination hyy - l1 * hx
  have h3Q : (3 : ℕ) • Q = P3 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, succ_nsmul, h2Q, hP2def, hQdef,
      WeierstrassCurve.Affine.Point.add_of_X_ne hX2t]
    set l2 := (cm7 κ).toAffine.slope X2 t Y2 y with hl2def
    have hl2 : l2 * (X2 - t) = Y2 - y := by
      rw [hl2def, WeierstrassCurve.Affine.slope_of_X_ne hX2t, div_mul_cancel₀ _ (sub_ne_zero.mpr hX2t)]
    have hx := seven_add_x ht hy hX2 hY2 hX3 hl2 h2 hX2t
    have hyy := seven_add_y ht hX2 hY2 hX3 hY3 hl2 h2 hX2t
    refine WeierstrassCurve.Affine.Point.some_congr ?_ ?_ _ _
    · simp only [WeierstrassCurve.Affine.addX, ha1, ha2]
      linear_combination hx
    · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.addX, ha1, ha2, ha3]
      linear_combination hyy - l2 * hx
  have hY3ne : Y3 ≠ (cm7 κ).toAffine.negY X3 Y3 := by
    simp only [WeierstrassCurve.Affine.negY, cm7]
    intro h
    exact hY30 (cancel_left h2 (by linear_combination h))
  have h6Q : (6 : ℕ) • Q = -Q := by
    rw [show (6 : ℕ) = 3 + 3 from rfl, add_nsmul, h3Q, hP3def, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hY3ne,
      hQdef, WeierstrassCurve.Affine.Point.neg_some]
    set l3 := (cm7 κ).toAffine.slope X3 X3 Y3 Y3 with hl3def
    have hl3 : l3 * (2 * Y3) = 3 * X3 ^ 2 - 35 := by
      have h2y : Y3 - (cm7 κ).toAffine.negY X3 Y3 ≠ 0 := sub_ne_zero.mpr hY3ne
      rw [hl3def, WeierstrassCurve.Affine.slope_of_Y_ne rfl hY3ne, div_mul_eq_mul_div, div_eq_iff h2y]
      simp only [WeierstrassCurve.Affine.negY, cm7]
      ring
    have hx := seven_dbl3_x ht hy hX3 hY3 hl3 h2 hY30
    have hyy := seven_dbl3_y ht hy hX3 hY3 hl3 h2 hY30
    refine WeierstrassCurve.Affine.Point.some_congr ?_ ?_ _ _
    · simp only [WeierstrassCurve.Affine.addX, ha1, ha2]
      linear_combination hx
    · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.addX, ha1, ha2, ha3]
      linear_combination hyy - l3 * hx
  have h7Q : (7 : ℕ) • Q = 0 := by
    rw [show (7 : ℕ) = 6 + 1 from rfl, succ_nsmul, h6Q, neg_add_cancel]
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hord : addOrderOf Q = 7 := addOrderOf_eq_prime h7Q (WeierstrassCurve.Affine.Point.some_ne_zero hQn)
  -- Vélu's 7-isogeny
  obtain ⟨φ, hker, hφ⟩ := WeierstrassCurve.exists_veluPointHom_oddOrderSummingSet_of_isAlgClosed (cm7 κ)
    (by norm_num : Nat.Prime 7) (by norm_num) (by exact_mod_cast h7) Q hord
  have hS : (cm7 κ).oddOrderSummingSet Q (7 / 2) = {(t, y), (X2, Y2), (X3, Y3)} := by
    rw [WeierstrassCurve.oddOrderSummingSet, show Finset.Icc 1 (7 / 2) = {1, 2, 3} by decide,
      Finset.image_insert, Finset.image_insert, Finset.image_singleton, one_nsmul, h2Q, h3Q]
    rfl
  have hTt : ∀ a b : κ, (cm7 κ).veluT a b = 6 * a ^ 2 - 70 := fun a b => by
    rw [WeierstrassCurve.veluT_eq]
    simp [cm7, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hUu : ∀ a b : κ, (cm7 κ).veluU a b = 4 * b ^ 2 := fun a b => by
    simp [WeierstrassCurve.veluU, WeierstrassCurve.veluGy, cm7]
    ring
  have hGx : ∀ a b : κ, (cm7 κ).veluGx a b = 3 * a ^ 2 - 35 := fun a b => by
    simp [WeierstrassCurve.veluGx, cm7]
    ring
  have hGy : ∀ a b : κ, (cm7 κ).veluGy a b = -(2 * b) := fun a b => by
    simp [WeierstrassCurve.veluGy, cm7]
  have hnot1 : (t, y) ∉ ({(X2, Y2), (X3, Y3)} : Finset (κ × κ)) := by
    simp [hX2t.symm, hX3t.symm]
  have hnot2 : (X2, Y2) ∉ ({(X3, Y3)} : Finset (κ × κ)) := by
    simp [hX3X2.symm]
  have hTS : (cm7 κ).veluTSum ((cm7 κ).oddOrderSummingSet Q (7 / 2)) = 336 := by
    rw [WeierstrassCurve.veluTSum, hS, Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton]
    simp only [hTt]
    exact seven_tsum ht hX2 hX3 h2
  have hWS : (cm7 κ).veluWSum ((cm7 κ).oddOrderSummingSet Q (7 / 2)) = -4816 := by
    rw [WeierstrassCurve.veluWSum, hS, Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton]
    simp only [WeierstrassCurve.veluW, hTt, hUu]
    exact seven_wsum ht hy hX2 hY2 hX3 hY3 h2
  have hVq : (cm7 κ).veluQuotient ((cm7 κ).oddOrderSummingSet Q (7 / 2)) = ⟨0, 0, 0, -1715, 33614⟩ := by
    ext <;> simp only [WeierstrassCurve.veluQuotient, hTS, hWS] <;> simp [cm7, WeierstrassCurve.b₂] <;> norm_num
  -- the twist by `−7`
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-7 : κ) two_pos
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply h7
    linear_combination hu
  have hfu : frobenius κ p u = -u :=
    frobenius_sqrt_of_not_isSquare (d := -7) (by simpa using hp7) (by simpa using hu)
  set C : WeierstrassCurve.VariableChange κ := ⟨Units.mk0 u hu0, 0, 0, 0⟩ with hCdef
  have hC : C • (cm7 κ).veluQuotient ((cm7 κ).oddOrderSummingSet Q (7 / 2)) = cm7 κ := by
    rw [hVq]
    ext
    · rw [WeierstrassCurve.variableChange_a₁]; simp [cm7, hCdef]
    · rw [WeierstrassCurve.variableChange_a₂]; simp [cm7, hCdef]
    · rw [WeierstrassCurve.variableChange_a₃]; simp [cm7, hCdef]
    · rw [WeierstrassCurve.variableChange_a₄]
      simp [cm7, hCdef]
      field_simp
      linear_combination (-35 * (u ^ 2 - 7)) * hu
    · rw [WeierstrassCurve.variableChange_a₆]
      simp [cm7, hCdef]
      field_simp
      linear_combination (98 * (u ^ 4 - 7 * u ^ 2 + 49)) * hu
  obtain ⟨e, he⟩ := WeierstrassCurve.exists_addEquiv_point_variableChange ((cm7 κ).veluQuotient ((cm7 κ).oddOrderSummingSet Q (7 / 2))) C
  let μ := e.trans (pointAddEquivOfEq hC)
  -- the closed forms of Vélu's maps
  have hfac := seven_factor ht hX2 hX3 h2
  have hroot : ∀ z : κ, z ^ 3 + 7 * z ^ 2 - 21 * z - 91 ≠ 0 → z - t ≠ 0 ∧ z - X2 ≠ 0 ∧ z - X3 ≠ 0 := by
    intro z hz
    rw [← hfac z] at hz
    refine ⟨fun h => hz ?_, fun h => hz ?_, fun h => hz ?_⟩ <;> rw [h] <;> ring
  have hVX : ∀ x : κ, x ^ 3 + 7 * x ^ 2 - 21 * x - 91 ≠ 0 → (cm7 κ).veluX ((cm7 κ).oddOrderSummingSet Q (7 / 2)) x =
      (x ^ 7 + 14 * x ^ 6 + 343 * x ^ 5 - 588 * x ^ 4 - 24353 * x ^ 3 - 120050 * x ^ 2 - 285719 * x - 422576) /
        (x ^ 3 + 7 * x ^ 2 - 21 * x - 91) ^ 2 := by
    intro x hx
    obtain ⟨d1, d2, d3⟩ := hroot x hx
    rw [WeierstrassCurve.veluX, hS, Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton]
    simp only [hTt, hUu]
    rw [frac3_x d1 d2 d3 (seven_veluX_num ht hy hX2 hY2 hX3 hY3 h2 x), hfac x]
  have hVY : ∀ x w : κ, x ^ 3 + 7 * x ^ 2 - 21 * x - 91 ≠ 0 → (cm7 κ).veluY ((cm7 κ).oddOrderSummingSet Q (7 / 2)) x w =
      w * (x ^ 9 + 21 * x ^ 8 - 252 * x ^ 7 + 1764 * x ^ 6 + 43806 * x ^ 5 + 519302 * x ^ 4 + 3834740 * x ^ 3
        + 15183924 * x ^ 2 + 27681129 * x + 8252237) / (x ^ 3 + 7 * x ^ 2 - 21 * x - 91) ^ 3 := by
    intro x w hx
    obtain ⟨d1, d2, d3⟩ := hroot x hx
    rw [WeierstrassCurve.veluY, hS, Finset.sum_insert hnot1, Finset.sum_insert hnot2, Finset.sum_singleton]
    simp only [hTt, hUu, hGx, hGy, ha1', ha3']
    rw [frac3_y (M := w * (x ^ 9 + 21 * x ^ 8 - 252 * x ^ 7 + 1764 * x ^ 6 + 43806 * x ^ 5 + 519302 * x ^ 4
      + 3834740 * x ^ 3 + 15183924 * x ^ 2 + 27681129 * x + 8252237)) d1 d2 d3, hfac x]
    linear_combination seven_veluY_num ht hy hX2 hY2 hX3 hY3 h2 x w
  -- the kernel `⟨Q⟩` is the set of points with `h(x) = 0`
  have hQK : Q ∈ AddSubgroup.zmultiples Q := AddSubgroup.mem_zmultiples Q
  have hP2K : P2 ∈ AddSubgroup.zmultiples Q := h2Q ▸ AddSubgroup.nsmul_mem _ hQK 2
  have hP3K : P3 ∈ AddSubgroup.zmultiples Q := h3Q ▸ AddSubgroup.nsmul_mem _ hQK 3
  have hpt : ∀ {a b : κ} (hab : (cm7 κ).toAffine.Nonsingular a b) (R : (cm7 κ).toAffine.Point) (c d : κ)
      (hcd : (cm7 κ).toAffine.Nonsingular c d), R = .some c d hcd → R ∈ AddSubgroup.zmultiples Q → a = c →
      (Affine.Point.some a b hab : (cm7 κ).toAffine.Point) ∈ AddSubgroup.zmultiples Q := by
    intro a b hab R c d hcd hR hRK hac
    rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hab.1 hcd.1 hac with hb | hb
    · rw [WeierstrassCurve.Affine.Point.some_congr hac hb hab hcd, ← hR]
      exact hRK
    · have : (Affine.Point.some a b hab : (cm7 κ).toAffine.Point) = -R := by
        rw [hR, WeierstrassCurve.Affine.Point.neg_some]
        exact WeierstrassCurve.Affine.Point.some_congr hac hb _ _
      rw [this]
      exact (AddSubgroup.zmultiples Q).neg_mem hRK
  have hxK : ∀ (x w : κ) (h : (cm7 κ).toAffine.Nonsingular x w), x ^ 3 + 7 * x ^ 2 - 21 * x - 91 = 0 →
      (Affine.Point.some x w h : (cm7 κ).toAffine.Point) ∈ AddSubgroup.zmultiples Q := by
    intro x w h hx
    rw [← hfac x] at hx
    rcases mul_eq_zero.1 hx with hx | hx3
    · rcases mul_eq_zero.1 hx with hx1 | hx2
      · exact hpt h Q t y hQn hQdef hQK (sub_eq_zero.1 hx1)
      · exact hpt h P2 X2 Y2 hP2n hP2def hP2K (sub_eq_zero.1 hx2)
    · exact hpt h P3 X3 Y3 hP3n hP3def hP3K (sub_eq_zero.1 hx3)
  have hroot2 : X2 ^ 3 + 7 * X2 ^ 2 - 21 * X2 - 91 = 0 := by rw [← hfac X2]; ring
  have hroot3 : X3 ^ 3 + 7 * X3 ^ 2 - 21 * X3 - 91 = 0 := by rw [← hfac X3]; ring
  have hKx : ∀ (x w : κ) (h : (cm7 κ).toAffine.Nonsingular x w),
      (Affine.Point.some x w h : (cm7 κ).toAffine.Point) ∈ AddSubgroup.zmultiples Q → x ^ 3 + 7 * x ^ 2 - 21 * x - 91 = 0 := by
    intro x w h hm
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 hm
    have hk7 : (k % 7) • Q = k • Q := by
      have := mod_addOrderOf_zsmul Q k
      rwa [hord] at this
    obtain ⟨n, hn, hkn⟩ : ∃ n : ℕ, n < 7 ∧ (k % 7 : ℤ) = n := ⟨(k % 7).toNat, by omega, by omega⟩
    have hP : n • Q = Affine.Point.some x w h := by rw [← natCast_zsmul, ← hkn, hk7, hk]
    have h4Q : (4 : ℕ) • Q = -P3 := by
      rw [← h3Q, eq_neg_iff_add_eq_zero, ← add_nsmul]
      exact h7Q
    have h5Q : (5 : ℕ) • Q = -P2 := by
      rw [← h2Q, eq_neg_iff_add_eq_zero, ← add_nsmul]
      exact h7Q
    interval_cases n
    · rw [zero_nsmul] at hP
      exact absurd hP.symm (WeierstrassCurve.Affine.Point.some_ne_zero h)
    · rw [one_nsmul, hQdef] at hP
      rw [← (WeierstrassCurve.Affine.Point.some.inj hP).1]
      exact ht
    · rw [h2Q, hP2def] at hP
      rw [← (WeierstrassCurve.Affine.Point.some.inj hP).1]
      exact hroot2
    · rw [h3Q, hP3def] at hP
      rw [← (WeierstrassCurve.Affine.Point.some.inj hP).1]
      exact hroot3
    · rw [h4Q, hP3def, WeierstrassCurve.Affine.Point.neg_some] at hP
      rw [← (WeierstrassCurve.Affine.Point.some.inj hP).1]
      exact hroot3
    · rw [h5Q, hP2def, WeierstrassCurve.Affine.Point.neg_some] at hP
      rw [← (WeierstrassCurve.Affine.Point.some.inj hP).1]
      exact hroot2
    · rw [h6Q, hQdef, WeierstrassCurve.Affine.Point.neg_some] at hP
      rw [← (WeierstrassCurve.Affine.Point.some.inj hP).1]
      exact ht
  -- Frobenius preserves the kernel
  have hF : (cm7 κ).map (frobenius κ p) = cm7 κ := by
    ext <;> simp only [cm7, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_ofNat]
  let π := frobPt p (cm7 κ) hF
  have hfrobh : ∀ z : κ, frobenius κ p (z ^ 3 + 7 * z ^ 2 - 21 * z - 91) =
      (z ^ p) ^ 3 + 7 * (z ^ p) ^ 2 - 21 * z ^ p - 91 := fun z => by
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, frobenius_def]
  have hπK : ∀ R ∈ AddSubgroup.zmultiples Q, π R ∈ AddSubgroup.zmultiples Q := by
    have hπQ : π Q ∈ AddSubgroup.zmultiples Q := by
      obtain ⟨hF', eF'⟩ := frobPt_some p (cm7 κ) hF t y hQn
      rw [hQdef, eF']
      exact hxK _ _ hF' (by rw [← hfrobh, ht, map_zero])
    intro R hR
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hR
    rw [map_zsmul]
    exact (AddSubgroup.zmultiples Q).zsmul_mem hπQ k
  have hπKinv : ∀ (x w : κ) (h : (cm7 κ).toAffine.Nonsingular x w),
      π (.some x w h) ∈ AddSubgroup.zmultiples Q → (Affine.Point.some x w h : (cm7 κ).toAffine.Point) ∈ AddSubgroup.zmultiples Q := by
    intro x w h hm
    obtain ⟨hF', eF'⟩ := frobPt_some p (cm7 κ) hF x w h
    rw [eF'] at hm
    apply hxK
    have h0 := hKx _ _ hF' hm
    rw [← hfrobh] at h0
    exact (frobenius κ p).injective (h0.trans (map_zero _).symm)
  -- the endomorphism and the mechanism
  let α : (cm7 κ).toAffine.Point →+ (cm7 κ).toAffine.Point := μ.toAddMonoidHom.comp φ
  refine ⟨α, fun P => ?_, fun P hP => ?_⟩
  · show π (μ (φ P)) = -(μ (φ (π P)))
    rcases P with _ | ⟨x, w, h⟩
    · show π (μ (φ 0)) = -(μ (φ (π 0)))
      simp only [map_zero, neg_zero]
    obtain ⟨hFp, eF⟩ := frobPt_some p (cm7 κ) hF x w h
    by_cases hPK : (Affine.Point.some x w h : (cm7 κ).toAffine.Point) ∈ AddSubgroup.zmultiples Q
    · have l1 : φ (.some x w h) = 0 := by rw [← AddMonoidHom.mem_ker, hker]; exact hPK
      have r1 : φ (π (.some x w h)) = 0 := by rw [← AddMonoidHom.mem_ker, hker]; exact hπK _ hPK
      rw [l1, r1]
      simp only [map_zero, neg_zero]
    · have hx : x ^ 3 + 7 * x ^ 2 - 21 * x - 91 ≠ 0 := fun h0 => hPK (hxK x w h h0)
      have hxp : (x ^ p) ^ 3 + 7 * (x ^ p) ^ 2 - 21 * x ^ p - 91 ≠ 0 := by
        rw [← hfrobh]
        exact fun h0 => hx ((frobenius κ p).injective (h0.trans (map_zero _).symm))
      have hπPK : (Affine.Point.some (x ^ p) (w ^ p) hFp : (cm7 κ).toAffine.Point) ∉ AddSubgroup.zmultiples Q := by
        rw [← eF]
        exact fun hm => hPK (hπKinv x w h hm)
      obtain ⟨h₁, l1⟩ := hφ x w h hPK
      obtain ⟨h₂, r1⟩ := hφ _ _ hFp hπPK
      rw [l1, eF, r1]
      obtain ⟨hl2, l2⟩ := he _ _ h₁
      obtain ⟨hr2, r2⟩ := he _ _ h₂
      show π (pointAddEquivOfEq hC (e _)) = -(pointAddEquivOfEq hC (e _))
      rw [l2, r2, pointAddEquivOfEq_some, pointAddEquivOfEq_some]
      obtain ⟨hl3, l3⟩ := frobPt_some p (cm7 κ) hF _ _ (hC ▸ hl2)
      rw [l3, WeierstrassCurve.Affine.Point.neg_some]
      refine WeierstrassCurve.Affine.Point.some_congr ?_ ?_ _ _
      · rw [hVX x hx, hVX (x ^ p) hxp]
        simp only [hCdef, Units.val_inv_eq_inv_val, Units.val_mk0, sub_zero]
        simp only [← frobenius_def, map_mul, map_add, map_sub, map_div₀, map_pow, map_inv₀, map_ofNat, hfu,
          inv_neg]
        ring
      · rw [hVY x w hx, hVY (x ^ p) (w ^ p) hxp]
        simp only [hCdef, Units.val_inv_eq_inv_val, Units.val_mk0, WeierstrassCurve.Affine.negY, cm7, zero_mul,
          sub_zero, add_zero, mul_zero]
        simp only [← frobenius_def, map_mul, map_add, map_sub, map_div₀, map_pow, map_inv₀, map_ofNat, hfu,
          inv_neg]
        ring
  · have h0 : φ P = 0 := (AddEquiv.map_eq_zero_iff μ).1 hP
    have hPK : P ∈ AddSubgroup.zmultiples Q := by rw [← hker]; exact h0
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 hPK
    rw [← hk, smul_comm, h7Q, zsmul_zero]

/-! ## 2. Anticommuting with an injective map kills the trace -/

/-- **If `S A = −A S` with `A` injective, `tr S = 0`**, on a free module of finite rank over a domain of characteristic 0. -/
theorem trace_eq_zero_of_anticomm {R M : Type*} [CommRing R] [IsDomain R] [CharZero R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] (S A : Module.End R M) (hA : Function.Injective A)
    (hSA : S * A = -(A * S)) : LinearMap.trace R M S = 0 := by
  classical
  let b := Module.Free.chooseBasis R M
  set MS := LinearMap.toMatrix b b S with hMS
  set MA := LinearMap.toMatrix b b A with hMA
  have hM : MS * MA = -(MA * MS) := by
    rw [hMS, hMA, ← LinearMap.toMatrix_mul, hSA, map_neg, LinearMap.toMatrix_mul]
  have hdet : MA.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := MA)).2 h0
    set x := b.equivFun.symm v with hx
    have hrx : ⇑(b.repr x) = v := by
      rw [← b.equivFun_apply, hx, LinearEquiv.apply_symm_apply]
    have hAx : b.repr (A x) = 0 := by
      ext i
      have := congrFun (LinearMap.toMatrix_mulVec_repr b b A x) i
      rw [hrx, ← hMA, hv] at this
      simpa using this.symm
    have hx0 : x = 0 := hA (b.repr.injective (hAx.trans (map_zero _).symm) |>.trans (map_zero A).symm)
    apply hv0
    rw [← hrx, hx0, map_zero]
    rfl
  have h1 : MA.adjugate * (MS * MA) = -(MA.det • MS) := by
    rw [hM, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have h2 : Matrix.trace (MA.adjugate * (MS * MA)) = MA.det * Matrix.trace MS := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul,
      Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  have h3 : (2 : R) * (MA.det * Matrix.trace MS) = 0 := by
    have := h2.symm.trans (by rw [h1, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul])
    linear_combination this
  have h4 : Matrix.trace MS = 0 :=
    ((mul_eq_zero.1 h3).resolve_left two_ne_zero |> mul_eq_zero.1).resolve_left hdet
  rw [LinearMap.trace_eq_matrix_trace R b S]
  exact h4

/-! ## 3. `#E(𝔽_p) = p + 1` at the inert primes -/

open WeierstrassCurve.Affine in
/-- **At every prime inert in `ℚ(√−7)`, `cm7` has `p + 1` points over `𝔽_p`.** -/
theorem natCard_cm7 {p : ℕ} [hp : Fact p.Prime] (hp7 : ¬ IsSquare (-7 : ZMod p)) :
    Nat.card (cm7 (ZMod p)).toAffine.Point = p + 1 := by
  classical
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hp7 ⟨1, rfl⟩
  have hp7' : p ≠ 7 := by
    rintro rfl
    exact hp7 ⟨0, by rw [mul_zero, neg_eq_zero]; exact_mod_cast ZMod.natCast_self 7⟩
  have : (cm7 (ZMod p)).IsElliptic := cm7_isElliptic hp2 hp7'
  let k := AlgebraicClosure (ZMod p)
  have : CharP k p := charP_of_injective_algebraMap (algebraMap (ZMod p) k).injective p
  let σ : k ≃ₐ[ZMod p] k := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) k
  have hσ : ∀ x : k, σ x = x ^ Fintype.card (ZMod p) := fun x => rfl
  have hσp : ∀ x : k, σ x = x ^ p := fun x => by rw [hσ, ZMod.card]
  set W := cm7 (ZMod p) with hWdef
  have hW : (W⁄k) = cm7 k := by
    ext <;> simp [hWdef, cm7, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_ofNat (algebraMap (ZMod p) k)]
  obtain ⟨α, hanti, hker⟩ := cm7_exists_anticomm (κ := k) hp7
  let e : (W⁄k).Point ≃+ (cm7 k).toAffine.Point := pointAddEquivOfEq hW
  have he : ∀ P : (W⁄k).Point, e (σ • P) = frobPt p (cm7 k) (cm7_map_frobenius (κ := k) (p := p)) (e P) := by
    intro P
    rcases P with _ | ⟨x, y, h⟩
    · change e (σ • (0 : (W⁄k).Point)) = frobPt p (cm7 k) _ (e 0)
      rw [Point.algEquiv_smul_def, Point.map_zero, map_zero, map_zero]
    · obtain ⟨h', eF⟩ := frobPt_some p (cm7 k) (cm7_map_frobenius (κ := k) (p := p)) x y (hW ▸ h)
      rw [Point.algEquiv_smul_def, Point.map_some]
      simp only [e, pointAddEquivOfEq_some, eF]
      simp only [Point.some.injEq]
      exact ⟨hσp x, hσp y⟩
  let α' : (W⁄k).Point →+ (W⁄k).Point := e.symm.toAddMonoidHom.comp (α.comp e.toAddMonoidHom)
  have hα' : ∀ P, σ • α' P = -(α' (σ • P)) := by
    intro P
    apply e.injective
    rw [he, map_neg]
    simp only [α', AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply, he, hanti]
  have hα'ker : ∀ P, α' P = 0 → (7 : ℕ) • P = 0 := by
    intro P hP
    have h0 : α (e P) = 0 := by
      have := congrArg e hP
      simpa [α'] using this
    apply e.injective
    rw [map_nsmul, hker _ h0, map_zero]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2k : ∀ n : ℕ, ((2 ^ n : ℕ) : k) ≠ 0 := fun n => by
    rw [Nat.cast_pow]
    exact pow_ne_zero _ (two_ne_zero_of_charP hp2)
  have hcard : ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ (W⁄k).Point ((2 ^ n : ℕ) : ℤ)) = (2 ^ n) ^ 2 := fun n =>
    WeierstrassCurve.card_torsion_of_isAlgClosed W (h2k n)
  have := TateModule.free hcard
  have := TateModule.finite hcard
  set S := TateModule.rep 2 (W⁄k).Point (k ≃ₐ[ZMod p] k) σ with hS
  set A := TateModule.rep 2 (W⁄k).Point (AddMonoid.End (W⁄k).Point) α' with hA
  have hSA : S * A = -(A * S) := LinearMap.ext fun x => Subtype.ext (funext fun n => by
    show σ • α' ((x : ℕ → (W⁄k).Point) n) = -(α' (σ • (x : ℕ → (W⁄k).Point) n))
    exact hα' _)
  have hAinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext
    funext n
    have h1 : α' ((x : ℕ → (W⁄k).Point) n) = 0 := congrArg (fun y : TateModule 2 (W⁄k).Point => (y : ℕ → (W⁄k).Point) n) hx
    have h7 := hα'ker _ h1
    have h2 := TateModule.torsion x n
    rw [natCast_zsmul] at h2
    have hg := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h7) (addOrderOf_dvd_of_nsmul_eq_zero h2)
    rw [Nat.Coprime.gcd_eq_one (Nat.Coprime.pow_right n (by norm_num : Nat.Coprime 7 2))] at hg
    have hd : addOrderOf ((x : ℕ → (W⁄k).Point) n) = 1 := Nat.dvd_one.1 hg
    exact AddMonoid.addOrderOf_eq_one_iff.1 hd
  have htr := trace_eq_zero_of_anticomm S A hAinj hSA
  have h2p : ((2 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h)
  rw [hS, WeierstrassCurve.trace_frobenius_tateModule_eq_card_add_one_sub W σ hσ 2 h2p] at htr
  have hz := Int.cast_eq_zero.1 htr
  rw [ZMod.card] at hz
  omega

/-! ## 4. In the count of `ECubed.lean` -/

/-- `cm7Count p` is the number of points of `cm7` over `𝔽_p`, for `p ≠ 2, 7`. -/
theorem cm7Count_eq_natCard {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (hp7 : p ≠ 7) :
    cm7Count p = Nat.card (cm7 (ZMod p)).toAffine.Point := by
  classical
  have hΔ : (cm7 (ZMod p)).Δ ≠ 0 := by
    rw [cm7_Δ]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (two_ne_zero_of_charP hp2))
      (pow_ne_zero _ (seven_ne_zero_of_charP hp7)))
  rw [RH.CongruentNumber.card_point_nonsingular, cm7Count]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← (cm7 (ZMod p)).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ, WeierstrassCurve.Affine.equation_iff]
  simp only [cm7]
  constructor <;> intro h <;> linear_combination h

/-- **`a_p(E) = 0` at every prime inert in `ℚ(√−7)`.** -/
theorem aE_eq_zero {p : ℕ} [hp : Fact p.Prime] (hp7 : ¬ IsSquare (-7 : ZMod p)) : aE p = 0 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hp7 ⟨1, rfl⟩
  have hp7' : p ≠ 7 := by
    rintro rfl
    exact hp7 ⟨0, by rw [mul_zero, neg_eq_zero]; exact_mod_cast ZMod.natCast_self 7⟩
  rw [aE, cm7Count_eq_natCard hp2 hp7', natCard_cm7 hp7]
  push_cast
  ring

/-- **`−7` is not a square mod `p` when `p ≡ 3, 5, 6 (mod 7)`**: the Jacobi symbol `(−7 | p)` depends only on `p mod 28`, and is
`−1` at the six odd residues `3, 5, 13, 17, 19, 27`. -/
theorem not_isSquare_neg_seven {p : ℕ} [hp : Fact p.Prime] (h : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) :
    ¬ IsSquare (-7 : ZMod p) := by
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have key : legendreSym p (-7) = -1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym, jacobiSym.mod_right (-7) hodd]
    have e : 4 * (-7 : ℤ).natAbs = 28 := by norm_num
    rw [e]
    obtain ⟨m, hm⟩ := hodd
    have h28 : p % 28 = 3 ∨ p % 28 = 5 ∨ p % 28 = 13 ∨ p % 28 = 17 ∨ p % 28 = 19 ∨ p % 28 = 27 := by omega
    rcases h28 with h | h | h | h | h | h <;> rw [h] <;> norm_num
  have := (legendreSym.eq_neg_one_iff (p := p) (a := -7)).1 key
  simpa using this

/-- **`a_p(E) = 0` at every prime `p ≡ 3, 5, 6 (mod 7)`.** -/
theorem aE_eq_zero_of_mod {p : ℕ} [Fact p.Prime] (h : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) : aE p = 0 :=
  aE_eq_zero (not_isSquare_neg_seven h)

/-- **The `E³` formula at `p ≡ 6 (mod 7)`, with no hypothesis**: `χ(p) = 1` there, and `#X(𝔽_p) = p + 1 − 3 a_p(E)`, both sides `p + 1`. -/
theorem kleinCount_eq_three_aE_of_six {p : ℕ} [Fact p.Prime] (h : p % 7 = 6) :
    (kleinCount p : ℤ) = p + 1 - 3 * aE p := by
  rw [aE_eq_zero_of_mod (Or.inr (Or.inr h)), kleinCount_of_not_one (by omega)]
  push_cast
  ring

end RH.KleinCount
