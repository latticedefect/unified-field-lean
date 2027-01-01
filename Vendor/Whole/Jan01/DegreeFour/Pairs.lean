import Mathlib
import Vendor.Whole.Jan01.DegreeFour.Basics

/-! # The norm pairs over `K = 𝔽_q(√ν)`, parametrised, and `4 |normPairs|` with no zero corrections

Ported from `Dec30/TwinPrime/QuarticParam.lean` (whole) and `QuarticCount.lean` (the discriminants on the two families, `Gxy`,
`four_card_normPairs`, the zero corrections), with `−1` replaced by any non-square `ν`.

The twin equation `nmQ ν s' v' = bump (nmQ ν s v)` is `TwinEq ν` (**`Pairs.nmQ_bump_iff`**). Its solutions are the two families
* `Ψ ν (λ, c₀, c₁)`, `λ, c₁ ≠ 0` (the pairs with `s ≠ s'`), and
* `Ψ₀ ν (c₀, w)`, `c₀ ≠ 0` (the pairs with `s = s' = 0`)   (**`Pairs.sum_V`**).
On them the discriminants are `𝔽_q*`-multiples of `A_g`, `A_h` and of `w − ι(c₀ + 1/(νc₀))`, `w + ι(c₀ − 1/(νc₀))`
(**`Pairs.Δq_Ψ₁`**, …), so `4 |normPairs|` is a sum of `(1 − χ_K − [· = 0])(1 − χ_K − [· = 0])` (**`Pairs.four_card_normPairs`**).

With `−1` a square (`q ≡ 1 mod 4`) there are no zero corrections (the template's `Z` is absent): on the main family with
`c₀ ≠ 0` neither `A_g` nor `A_h` vanishes, since `νc₀² ≠ ∓1` (`ν_mul_sq_ne`); with `c₀ = 0` both lie in `𝔽_q` and are not both
zero; on family 0 both elements are nonzero, and the norm law turns them into `B_g`, `B_h`. Hence
**`four_card_normPairs_expand`**. Used by name: `Basics` (`two_rootless`, `Δq_e`, `χK_alg`, `χK_e`, `ν_mul_sq_ne`, `e_sq`, …),
`QuarticNorm`'s `nmQ`, `Rootless`, `normPairs`, `QuarticReduction`'s `bump`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinPrime.QuarticNu

open RH.TwinPrime.Quartic (sqPoly ι hι σ σ_ι σ_alg σ_σ alg_inj e e_injective e_surjective card_K σ_e isSquare_alg
  not_isSquare_ν gq gq_eval nmQ Rootless normPairs bump χ_mem jac_mul jac_quad jac_two lin_sum quartic_sum
  tsum_sub_two tsum_add_two tsum_jac T_eq_two_iff PP D1)
open RH.TwinPrime.Octic (qc qc_apply kal L)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {ν : F} [hirr : Fact (Irreducible (sqPoly ν))]

local notation "𝕂" => AdjoinRoot (sqPoly ν)
local notation "χ" => quadraticChar F
local notation "χK" => quadraticChar 𝕂

namespace Pairs

/-! ## The twin equation and its two families -/

variable (ν) in
/-- The twin equation `N h = N g + 1` in coordinates. -/
def TwinEq (pp : PP F) : Prop :=
  2 * pp.2.2.1 - ν * pp.2.1 ^ 2 = 2 * pp.1.2.1 - ν * pp.1.1 ^ 2 ∧ pp.2.1 * pp.2.2.2 = pp.1.1 * pp.1.2.2 ∧
    pp.2.2.1 ^ 2 - ν * pp.2.2.2 ^ 2 = pp.1.2.1 ^ 2 - ν * pp.1.2.2 ^ 2 + 1

theorem nmQ_bump_iff (h2 : (2 : F) ≠ 0) (pp : PP F) :
    nmQ ν pp.2.1 pp.2.2 = bump (nmQ ν pp.1.1 pp.1.2) ↔ TwinEq ν pp := by
  have hν := ν_ne_zero (ν := ν)
  simp only [nmQ, bump, TwinEq, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2', h3⟩
    refine ⟨by linear_combination h1, ?_, by linear_combination h3⟩
    have : (-2 * ν) * (pp.2.1 * pp.2.2.2 - pp.1.1 * pp.1.2.2) = 0 := by linear_combination h2'
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero (neg_ne_zero.2 h2) hν))
  · rintro ⟨h1, h2', h3⟩
    exact ⟨by linear_combination h1, by linear_combination (-2 * ν) * h2', by linear_combination h3⟩

variable (ν) in
/-- `Ψ (λ, c₀, c₁)`: `A = −νλc₁²/2`, `w = −2(1 + νλc₀²)/(νλc₁²)`. -/
def Ψ (t : F × F × F) : PP F :=
  let A := -(ν * t.1 * t.2.2 ^ 2) / 2
  let w := -2 * (1 + ν * t.1 * t.2.1 ^ 2) / (ν * t.1 * t.2.2 ^ 2)
  ((-t.2.2 * (t.1 + 1) / 2, ((w - A) / 2, t.2.1 * (t.1 - 1) / 2)),
    (t.2.2 * (1 - t.1) / 2, ((w + A) / 2, t.2.1 * (1 + t.1) / 2)))

variable (ν) in
/-- `Ψ₀ (c₀, w)`. -/
def Ψ₀ (u : F × F) : PP F :=
  ((0, (u.2 / 2, (-(1 / (ν * u.1)) - u.1) / 2)), (0, (u.2 / 2, (u.1 - 1 / (ν * u.1)) / 2)))

/-- The inverse of `Ψ`. -/
def Φ (pp : PP F) : F × F × F :=
  (-(pp.2.1 + pp.1.1) / (pp.2.1 - pp.1.1), pp.2.2.2 - pp.1.2.2, pp.2.1 - pp.1.1)

/-- The inverse of `Ψ₀`. -/
def Φ₀ (pp : PP F) : F × F := (pp.2.2.2 - pp.1.2.2, 2 * pp.1.2.1)

theorem twinEq_Ψ (h2 : (2 : F) ≠ 0) {t : F × F × F} (hl : t.1 ≠ 0) (hc : t.2.2 ≠ 0) : TwinEq ν (Ψ ν t) := by
  have hν := ν_ne_zero (ν := ν)
  obtain ⟨l, c0, c1⟩ := t
  simp only at hl hc
  simp only [TwinEq, Ψ]
  refine ⟨?_, ?_, ?_⟩ <;> first | ring1 | (field_simp; ring1)

theorem twinEq_Ψ₀ (h2 : (2 : F) ≠ 0) {u : F × F} (hc : u.1 ≠ 0) : TwinEq ν (Ψ₀ ν u) := by
  have hν := ν_ne_zero (ν := ν)
  obtain ⟨c0, w⟩ := u
  simp only at hc
  simp only [TwinEq, Ψ₀]
  have hinv : ν * c0 * (1 / (ν * c0)) = 1 := mul_one_div_cancel (mul_ne_zero hν hc)
  have key : ((-(1 / (ν * c0)) - c0) / 2) ^ 2 - ((c0 - 1 / (ν * c0)) / 2) ^ 2 = c0 * (1 / (ν * c0)) := by
    rw [div_pow, div_pow, ← sub_div, div_eq_iff (pow_ne_zero 2 h2)]; ring
  exact ⟨trivial, by first | trivial | ring, by linear_combination ν * key + hinv⟩

theorem Ψ_sub (h2 : (2 : F) ≠ 0) (t : F × F × F) : (Ψ ν t).2.1 - (Ψ ν t).1.1 = t.2.2 := by
  obtain ⟨l, c0, c1⟩ := t
  simp only [Ψ]
  rw [div_sub_div_same, div_eq_iff h2]; ring

theorem Φ_Ψ (h2 : (2 : F) ≠ 0) {t : F × F × F} (hl : t.1 ≠ 0) (hc : t.2.2 ≠ 0) : Φ (Ψ ν t) = t := by
  obtain ⟨l, c0, c1⟩ := t
  simp only at hl hc
  simp only [Φ, Ψ, Prod.mk.injEq]
  have h : c1 * (1 - l) / 2 - -c1 * (l + 1) / 2 = c1 := by rw [div_sub_div_same, div_eq_iff h2]; ring
  refine ⟨?_, by rw [div_sub_div_same, div_eq_iff h2]; ring, h⟩
  have h' : c1 * (1 - l) / 2 + -c1 * (l + 1) / 2 = -(l * c1) := by rw [← add_div, div_eq_iff h2]; ring
  rw [h, div_eq_iff hc, h', neg_neg]

/-- On the pairs with `s ≠ s'`, `s + s' ≠ 0`. -/
theorem add_ne_zero_of_twinEq {pp : PP F} (h : TwinEq ν pp) (hs : pp.1.1 ≠ pp.2.1) (h2 : (2 : F) ≠ 0) :
    pp.2.1 + pp.1.1 ≠ 0 := by
  intro h0
  obtain ⟨h1, h2', h3⟩ := h
  have hs' : pp.2.1 = -pp.1.1 := by linear_combination h0
  have hs0 : pp.1.1 ≠ 0 := by intro hz; apply hs; rw [hs', hz, neg_zero]
  have ha1 : pp.2.2.1 = pp.1.2.1 := by
    have : (2 : F) * (pp.2.2.1 - pp.1.2.1) = 0 := by rw [hs'] at h1; linear_combination h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2)
  have ha2 : pp.2.2.2 = -pp.1.2.2 := by
    have : pp.1.1 * (pp.2.2.2 + pp.1.2.2) = 0 := by rw [hs'] at h2'; linear_combination -h2'
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left hs0)
  rw [ha1, ha2] at h3
  have : (1 : F) = 0 := by linear_combination -h3
  exact one_ne_zero this

theorem Ψ_Φ (h2 : (2 : F) ≠ 0) {pp : PP F} (h : TwinEq ν pp) (hs : pp.1.1 ≠ pp.2.1) : Ψ ν (Φ pp) = pp := by
  have hν := ν_ne_zero (ν := ν)
  have hd := add_ne_zero_of_twinEq h hs h2
  obtain ⟨⟨s, a1, a2⟩, ⟨s', a1', a2'⟩⟩ := pp
  simp only at hd hs
  obtain ⟨e1, e2, e3⟩ := h
  simp only at e1 e2 e3
  have hc : s' - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  set l := -(s' + s) / (s' - s) with hl
  have hl0 : l ≠ 0 := div_ne_zero (neg_ne_zero.2 hd) hc
  have hl' : l * (s' - s) = -(s' + s) := by rw [hl, div_mul_cancel₀ _ hc]
  have hlc : l * (a2' - a2) = a2' + a2 := by
    apply mul_right_cancel₀ hc
    rw [mul_right_comm, hl']
    linear_combination -2 * e2
  have hX : ν * l * (s' - s) ^ 2 = -2 * (a1' - a1) := by
    rw [show ν * l * (s' - s) ^ 2 = ν * (l * (s' - s)) * (s' - s) by ring, hl']
    linear_combination e1
  have hw : (a1' - a1) * (a1' + a1) = 1 + ν * l * (a2' - a2) ^ 2 := by
    linear_combination e3 - ν * (a2' - a2) * hlc
  have hA0 : a1' - a1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hX
    exact mul_ne_zero (mul_ne_zero hν hl0) (pow_ne_zero 2 hc) hX
  have hW : -2 * (1 + ν * l * (a2' - a2) ^ 2) / (ν * l * (s' - s) ^ 2) = a1' + a1 := by
    rw [hX, div_eq_iff (mul_ne_zero (neg_ne_zero.2 h2) hA0)]
    linear_combination 2 * hw
  have hAv : -(ν * l * (s' - s) ^ 2) / 2 = a1' - a1 := by
    rw [hX, div_eq_iff h2]; ring
  simp only [Ψ, Φ, ← hl, Prod.mk.injEq]
  rw [hW, hAv]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [div_eq_iff h2]; linear_combination -hl'
  · rw [div_eq_iff h2]; ring
  · rw [div_eq_iff h2]; linear_combination hlc
  · rw [div_eq_iff h2]; linear_combination -hl'
  · rw [div_eq_iff h2]; ring
  · rw [div_eq_iff h2]; linear_combination hlc

theorem Ψ₀_Φ₀ (h2 : (2 : F) ≠ 0) {pp : PP F} (h : TwinEq ν pp) (hs : pp.1.1 = pp.2.1) : Ψ₀ ν (Φ₀ pp) = pp := by
  have hν := ν_ne_zero (ν := ν)
  obtain ⟨⟨s, a1, a2⟩, ⟨s', a1', a2'⟩⟩ := pp
  simp only at hs
  subst hs
  obtain ⟨e1, e2, e3⟩ := h
  simp only at e1 e2 e3
  have ha1 : a1' = a1 := by
    have : (2 : F) * (a1' - a1) = 0 := by linear_combination e1
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2)
  subst ha1
  have hprod : -ν * (a2' - a2) * (a2' + a2) = 1 := by linear_combination e3
  have hc : a2' - a2 ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_mul] at hprod; exact zero_ne_one hprod
  have hs0 : s = 0 := by
    have : s * (a2' - a2) = 0 := by linear_combination e2
    exact (mul_eq_zero.1 this).resolve_right hc
  subst hs0
  have hinv : 1 / (ν * (a2' - a2)) = -(a2' + a2) := by
    rw [div_eq_iff (mul_ne_zero hν hc)]; linear_combination -hprod
  simp only [Ψ₀, Φ₀, hinv]
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
    simp only <;> rw [div_eq_iff h2] <;> ring

theorem Φ₀_Ψ₀ {u : F × F} (h2 : (2 : F) ≠ 0) (hc : u.1 ≠ 0) : Φ₀ (Ψ₀ ν u) = u := by
  obtain ⟨c0, w⟩ := u
  simp only [Φ₀, Ψ₀, Prod.mk.injEq]
  refine ⟨?_, by rw [mul_div_cancel₀ _ h2]⟩
  rw [div_sub_div_same, div_eq_iff h2]; ring

theorem Φ_mem (h2 : (2 : F) ≠ 0) {pp : PP F} (h : TwinEq ν pp) (hs : pp.1.1 ≠ pp.2.1) :
    (Φ pp).1 ≠ 0 ∧ (Φ pp).2.2 ≠ 0 :=
  ⟨div_ne_zero (neg_ne_zero.2 (add_ne_zero_of_twinEq h hs h2)) (sub_ne_zero.2 (Ne.symm hs)),
    sub_ne_zero.2 (Ne.symm hs)⟩

theorem Φ₀_mem (h2 : (2 : F) ≠ 0) {pp : PP F} (h : TwinEq ν pp) (hs : pp.1.1 = pp.2.1) : (Φ₀ pp).1 ≠ 0 := by
  obtain ⟨⟨s, a1, a2⟩, ⟨s', a1', a2'⟩⟩ := pp
  obtain ⟨e1, e2, e3⟩ := h
  simp only at hs e1 e2 e3 ⊢
  subst hs
  have ha1 : a1' = a1 := by
    have : (2 : F) * (a1' - a1) = 0 := by linear_combination e1
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2)
  subst ha1
  exact left_ne_zero_of_mul_eq_one (show (a2' - a2) * (-ν * (a2' + a2)) = 1 by linear_combination e3)

open Classical in
/-- **The pair space is the two families.** -/
theorem sum_V (h2 : (2 : F) ≠ 0) (G : PP F → ℤ) :
    ∑ pp ∈ univ.filter (fun pp : PP F => TwinEq ν pp), G pp =
      ∑ t ∈ univ.filter (fun t : F × F × F => t.1 ≠ 0 ∧ t.2.2 ≠ 0), G (Ψ ν t) +
        ∑ u ∈ univ.filter (fun u : F × F => u.1 ≠ 0), G (Ψ₀ ν u) := by
  rw [← sum_filter_add_sum_filter_not _ (fun pp : PP F => pp.1.1 ≠ pp.2.1)]
  congr 1
  · symm
    apply Finset.sum_nbij' (Ψ ν) Φ
    · intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht ⊢
      refine ⟨twinEq_Ψ h2 ht.1 ht.2, ?_⟩
      intro h; apply ht.2
      rw [← Ψ_sub (ν := ν) h2 t, h, sub_self]
    · intro pp hpp
      simp only [mem_filter, mem_univ, true_and] at hpp ⊢
      exact Φ_mem h2 hpp.1 hpp.2
    · intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht
      exact Φ_Ψ h2 ht.1 ht.2
    · intro pp hpp
      simp only [mem_filter, mem_univ, true_and] at hpp
      exact Ψ_Φ h2 hpp.1 hpp.2
    · intro t _; rfl
  · symm
    apply Finset.sum_nbij' (Ψ₀ ν) Φ₀
    · intro u hu
      simp only [mem_filter, mem_univ, true_and, not_not] at hu ⊢
      exact ⟨twinEq_Ψ₀ h2 hu, by simp [Ψ₀]⟩
    · intro pp hpp
      simp only [mem_filter, mem_univ, true_and, not_not] at hpp ⊢
      exact Φ₀_mem h2 hpp.1 hpp.2
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu
      exact Φ₀_Ψ₀ h2 hu
    · intro pp hpp
      simp only [mem_filter, mem_univ, true_and, not_not] at hpp
      exact Ψ₀_Φ₀ h2 hpp.1 hpp.2
    · intro u _; rfl

/-! ## Discriminants on the two families -/

theorem Ag_e (t : F × F × F) : (Ag t : 𝕂) =
    e (1 + ν * t.1 * (t.2.1 ^ 2 + ν * (t.2.2 ^ 2 * ((1 - t.1) / 4)) ^ 2),
      ν * t.1 * (2 * t.2.1 * (t.2.2 ^ 2 * ((1 - t.1) / 4)))) := by
  rw [Ag, e_sq, alg_mul_e, one_eq_e, e_sub_e]; congr 1; ext <;> simp only <;> ring

theorem Ah_e (t : F × F × F) : (Ah t : 𝕂) =
    e (1 + ν * t.1 * (t.2.1 ^ 2 + ν * (t.2.2 ^ 2 * (-(1 + t.1) / 4)) ^ 2),
      ν * t.1 * (2 * t.2.1 * (t.2.2 ^ 2 * (-(1 + t.1) / 4)))) := by
  rw [Ah, e_sq, alg_mul_e, one_eq_e, e_sub_e]; congr 1; ext <;> simp only <;> ring

theorem Δq_Ψ₁ (hF : ringChar F ≠ 2) {t : F × F × F} (hl : t.1 ≠ 0) (hc : t.2.2 ≠ 0) :
    (Δq (Ψ ν t).1 : 𝕂) = algebraMap F 𝕂 (4 / (ν * t.1 * t.2.2 ^ 2)) * Ag t := by
  obtain ⟨l, c0, c1⟩ := t
  simp only at hl hc
  have hν := ν_ne_zero (ν := ν)
  have h2 := Ring.two_ne_zero hF
  have h4 := four_ne_zero_F hF
  rw [Δq_e, Ag_e, alg_mul_e]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp only [Ψ] <;> field_simp <;> ring

theorem Δq_Ψ₂ (hF : ringChar F ≠ 2) {t : F × F × F} (hl : t.1 ≠ 0) (hc : t.2.2 ≠ 0) :
    (Δq (Ψ ν t).2 : 𝕂) = algebraMap F 𝕂 (4 / (ν * t.1 * t.2.2 ^ 2)) * Ah t := by
  obtain ⟨l, c0, c1⟩ := t
  simp only at hl hc
  have hν := ν_ne_zero (ν := ν)
  have h2 := Ring.two_ne_zero hF
  have h4 := four_ne_zero_F hF
  rw [Δq_e, Ah_e, alg_mul_e]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp only [Ψ] <;> field_simp <;> ring

theorem Δq_Ψ₀₁ (hF : ringChar F ≠ 2) (u : F × F) :
    (Δq (Ψ₀ ν u).1 : 𝕂) = algebraMap F 𝕂 (-2) * e (u.2, -u.1 - 1 / (ν * u.1)) := by
  have h2 := Ring.two_ne_zero hF
  rw [Δq_e, alg_mul_e]; congr 1; refine Prod.ext ?_ ?_ <;> simp only [Ψ₀] <;> field_simp <;> ring

theorem Δq_Ψ₀₂ (hF : ringChar F ≠ 2) (u : F × F) :
    (Δq (Ψ₀ ν u).2 : 𝕂) = algebraMap F 𝕂 (-2) * e (u.2, u.1 - 1 / (ν * u.1)) := by
  have h2 := Ring.two_ne_zero hF
  rw [Δq_e, alg_mul_e]; congr 1; refine Prod.ext ?_ ?_ <;> simp only [Ψ₀] <;> field_simp <;> ring

/-! ## The reduction -/

open Classical in
/-- `G(x, y) = (1 − χ_K(x) − [x = 0])(1 − χ_K(y) − [y = 0])`. -/
def Gxy (x y : 𝕂) : ℤ := (1 - χK x - (if x = 0 then 1 else 0)) * (1 - χK y - (if y = 0 then 1 else 0))

theorem Gxy_scale (hF : ringChar F ≠ 2) {k : F} (hk : k ≠ 0) (x y : 𝕂) :
    Gxy (algebraMap F 𝕂 k * x) (algebraMap F 𝕂 k * y) = Gxy x y := by
  have hk' : algebraMap F 𝕂 k ≠ 0 := (map_ne_zero_iff _ (alg_inj (ν := ν))).2 hk
  simp only [Gxy, map_mul, χK_alg hF hk, one_mul, mul_eq_zero, hk', false_or]

open Classical in
/-- **`4 |normPairs|` as the sums over the two families.** -/
theorem four_card_normPairs (hF : ringChar F ≠ 2) :
    4 * ((normPairs (ν := ν)).card : ℤ) =
      ∑ t ∈ (D1 : Finset (F × F × F)), Gxy (Ag (ν := ν) t) (Ah t) +
        ∑ u ∈ univ.filter (fun u : F × F => u.1 ≠ 0),
          Gxy (e (u.2, -u.1 - 1 / (ν * u.1)) : 𝕂) (e (u.2, u.1 - 1 / (ν * u.1))) := by
  have h2 := Ring.two_ne_zero hF
  have hcard : 4 * ((normPairs (ν := ν)).card : ℤ) =
      ∑ pp ∈ univ.filter (fun pp : PP F => TwinEq ν pp), Gxy (Δq (ν := ν) pp.1) (Δq (ν := ν) pp.2) := by
    rw [normPairs, card_filter, Nat.cast_sum, mul_sum,
      ← sum_filter_add_sum_filter_not univ (fun pp : PP F => TwinEq ν pp)]
    have hz : ∑ pp ∈ univ.filter (fun pp : PP F => ¬ TwinEq ν pp),
        4 * (((if nmQ ν pp.2.1 pp.2.2 = bump (nmQ ν pp.1.1 pp.1.2) ∧
          Rootless (ν := ν) pp.1 ∧ Rootless (ν := ν) pp.2 then 1 else 0 : ℕ)) : ℤ) = 0 := by
      refine sum_eq_zero fun pp hpp => ?_
      rw [mem_filter] at hpp
      rw [if_neg (fun h => hpp.2 ((nmQ_bump_iff h2 pp).1 h.1))]; simp
    rw [hz, add_zero]
    refine sum_congr rfl fun pp hpp => ?_
    rw [mem_filter] at hpp
    have hn := (nmQ_bump_iff h2 pp).2 hpp.2
    simp only [Gxy]
    rw [← two_rootless (ν := ν) hF pp.1, ← two_rootless (ν := ν) hF pp.2]
    by_cases r1 : Rootless (ν := ν) pp.1 <;> by_cases r2 : Rootless (ν := ν) pp.2 <;> simp [hn, r1, r2]
  rw [hcard, sum_V h2]
  congr 1
  · rw [D1]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_filter] at ht
    rw [Δq_Ψ₁ hF ht.2.1 ht.2.2, Δq_Ψ₂ hF ht.2.1 ht.2.2, Gxy_scale hF (div_ne_zero (four_ne_zero_F hF)
      (mul_ne_zero (mul_ne_zero (ν_ne_zero (ν := ν)) ht.2.1) (pow_ne_zero 2 ht.2.2)))]
  · refine sum_congr rfl fun u _ => ?_
    rw [Δq_Ψ₀₁ hF, Δq_Ψ₀₂ hF, Gxy_scale hF (neg_ne_zero.2 h2)]

/-! ## No zero corrections -/

theorem Ag_c0 (l c1 : F) :
    (Ag (l, 0, c1) : 𝕂) = algebraMap F 𝕂 (1 + ν * l * (ν * (c1 ^ 2 * ((1 - l) / 4)) ^ 2)) := by
  rw [Ag_e, alg_eq_e]; congr 1; ext <;> simp only <;> ring

theorem Ah_c0 (l c1 : F) :
    (Ah (l, 0, c1) : 𝕂) = algebraMap F 𝕂 (1 + ν * l * (ν * (c1 ^ 2 * (-(1 + l) / 4)) ^ 2)) := by
  rw [Ah_e, alg_eq_e]; congr 1; ext <;> simp only <;> ring

theorem not_both_zero_c0 (hF : ringChar F ≠ 2) {l c1 : F} (hl : l ≠ 0) (hc : c1 ≠ 0) :
    ¬ (1 + ν * l * (ν * (c1 ^ 2 * ((1 - l) / 4)) ^ 2) = 0 ∧
      1 + ν * l * (ν * (c1 ^ 2 * (-(1 + l) / 4)) ^ 2) = 0) := by
  rintro ⟨h1, h2'⟩
  have hν := ν_ne_zero (ν := ν)
  have h4 := four_ne_zero_F hF
  have key : ν ^ 2 * l ^ 2 * c1 ^ 4 * ((4 : F)⁻¹) ^ 2 * 4 = 0 := by
    simp only [div_eq_mul_inv] at h1 h2'
    linear_combination -h1 + h2'
  simp [hν, hl, hc, h4] at key

theorem Ag_ne_zero (hF : ringChar F ≠ 2) (hm : χ (-1) = 1) {t : F × F × F} (hl : t.1 ≠ 0) (hc : t.2.2 ≠ 0)
    (h0 : t.2.1 ≠ 0) : (Ag t : 𝕂) ≠ 0 := by
  obtain ⟨l, c0, c1⟩ := t
  simp only at hl hc h0
  have hν := ν_ne_zero (ν := ν)
  have h2 := Ring.two_ne_zero hF
  have h4 := four_ne_zero_F hF
  rw [Ag_e, Ne, e_eq_zero_iff]
  rintro ⟨hre, him⟩
  simp only at hre him
  have hm0 : c1 ^ 2 * ((1 - l) / 4) = 0 :=
    (mul_eq_zero.1 (show (ν * l * (2 * c0)) * (c1 ^ 2 * ((1 - l) / 4)) = 0 by linear_combination him)).resolve_left
      (mul_ne_zero (mul_ne_zero hν hl) (mul_ne_zero h2 h0))
  have hl1 : l = 1 := by
    rcases div_eq_zero_iff.1 ((mul_eq_zero.1 hm0).resolve_left (pow_ne_zero 2 hc)) with h | h
    · linear_combination -h
    · exact absurd h h4
  rw [hm0, hl1] at hre
  exact (ν_mul_sq_ne (ν := ν) hm c0).2 (by linear_combination hre)

theorem Ah_ne_zero (hF : ringChar F ≠ 2) (hm : χ (-1) = 1) {t : F × F × F} (hl : t.1 ≠ 0) (hc : t.2.2 ≠ 0)
    (h0 : t.2.1 ≠ 0) : (Ah t : 𝕂) ≠ 0 := by
  obtain ⟨l, c0, c1⟩ := t
  simp only at hl hc h0
  have hν := ν_ne_zero (ν := ν)
  have h2 := Ring.two_ne_zero hF
  have h4 := four_ne_zero_F hF
  rw [Ah_e, Ne, e_eq_zero_iff]
  rintro ⟨hre, him⟩
  simp only at hre him
  have hm0 : c1 ^ 2 * (-(1 + l) / 4) = 0 :=
    (mul_eq_zero.1 (show (ν * l * (2 * c0)) * (c1 ^ 2 * (-(1 + l) / 4)) = 0 by linear_combination him)).resolve_left
      (mul_ne_zero (mul_ne_zero hν hl) (mul_ne_zero h2 h0))
  have hl1 : l = -1 := by
    rcases div_eq_zero_iff.1 ((mul_eq_zero.1 hm0).resolve_left (pow_ne_zero 2 hc)) with h | h
    · linear_combination -h
    · exact absurd h h4
  rw [hm0, hl1] at hre
  exact (ν_mul_sq_ne (ν := ν) hm c0).1 (by linear_combination -hre)

/-- On the main family the zero terms vanish. -/
theorem zero_main (hF : ringChar F ≠ 2) (hm : χ (-1) = 1) {t : F × F × F} (hl : t.1 ≠ 0) (hc : t.2.2 ≠ 0) :
    Gxy (Ag (ν := ν) t) (Ah t) = (1 - χK (Ag t)) * (1 - χK (Ah t)) := by
  obtain ⟨l, c0, c1⟩ := t
  simp only at hl hc
  by_cases h0 : c0 = 0
  · subst h0
    have hn := not_both_zero_c0 (ν := ν) hF hl hc
    simp only [Gxy]
    rw [Ag_c0, Ah_c0]
    by_cases ha : 1 + ν * l * (ν * (c1 ^ 2 * ((1 - l) / 4)) ^ 2) = 0
    · have hb : 1 + ν * l * (ν * (c1 ^ 2 * (-(1 + l) / 4)) ^ 2) ≠ 0 := fun hb => hn ⟨ha, hb⟩
      rw [χK_alg hF hb, if_neg ((map_ne_zero_iff _ (alg_inj (ν := ν))).2 hb)]; ring
    · rw [χK_alg hF ha, if_neg ((map_ne_zero_iff _ (alg_inj (ν := ν))).2 ha)]; ring
  · have hAg := Ag_ne_zero (ν := ν) hF hm (t := (l, c0, c1)) hl hc h0
    have hAh := Ah_ne_zero (ν := ν) hF hm (t := (l, c0, c1)) hl hc h0
    simp only [Gxy, if_neg hAg, if_neg hAh, sub_zero]

theorem χK_g (hF : ringChar F ≠ 2) (u : F × F) :
    χK (e (u.2, -u.1 - 1 / (ν * u.1))) = χ (Bg ν u) := by
  rw [χK_e hF, Bg]
  dsimp only
  congr 1; ring

theorem χK_h (hF : ringChar F ≠ 2) (u : F × F) :
    χK (e (u.2, u.1 - 1 / (ν * u.1))) = χ (Bh ν u) := by
  rw [χK_e hF, Bh]

/-- On family 0 the zero terms vanish, and the norm law gives `B_g`, `B_h`. -/
theorem zero_aux (hF : ringChar F ≠ 2) (hm : χ (-1) = 1) (u : F × F) (hu : u.1 ≠ 0) :
    Gxy (e (u.2, -u.1 - 1 / (ν * u.1)) : 𝕂) (e (u.2, u.1 - 1 / (ν * u.1))) =
      (1 - χ (Bg ν u)) * (1 - χ (Bh ν u)) := by
  have hν := ν_ne_zero (ν := ν)
  have hinv : ν * u.1 * (1 / (ν * u.1)) = 1 := mul_one_div_cancel (mul_ne_zero hν hu)
  have hg : (e (u.2, -u.1 - 1 / (ν * u.1)) : 𝕂) ≠ 0 := by
    rw [Ne, e_eq_zero_iff]; rintro ⟨-, h⟩
    exact (ν_mul_sq_ne (ν := ν) hm u.1).2 (by linear_combination (-(ν * u.1)) * h - hinv)
  have hh : (e (u.2, u.1 - 1 / (ν * u.1)) : 𝕂) ≠ 0 := by
    rw [Ne, e_eq_zero_iff]; rintro ⟨-, h⟩
    exact (ν_mul_sq_ne (ν := ν) hm u.1).1 (by linear_combination (ν * u.1) * h + hinv)
  simp only [Gxy, if_neg hg, if_neg hh, sub_zero, χK_g hF, χK_h hF]

end Pairs

theorem four_card_normPairs_expand (hF : ringChar F ≠ 2) (hm : χ (-1) = 1) :
    4 * ((normPairs (ν := ν)).card : ℤ) =
      ∑ t ∈ (D1 : Finset (F × F × F)), (1 - χK (Ag t)) * (1 - χK (Ah t)) +
        ∑ u ∈ univ.filter (fun u : F × F => u.1 ≠ 0), (1 - χ (Bg ν u)) * (1 - χ (Bh ν u)) := by
  rw [Pairs.four_card_normPairs hF]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    have ht' : t.1 ≠ 0 ∧ t.2.2 ≠ 0 := by simpa [D1] using ht
    exact Pairs.zero_main hF hm ht'.1 ht'.2
  · refine sum_congr rfl fun u hu => ?_
    exact Pairs.zero_aux hF hm u (by simpa using hu)

end RH.TwinPrime.QuarticNu

#print axioms RH.TwinPrime.QuarticNu.four_card_normPairs_expand
