import Mathlib
import Vendor.Whole.Dec30.TwinPrime.QuarticChar

/-!
# `q ≡ 3 mod 4`: the norm pairs, parametrized

Write a norm pair `(g, h)`, `N h = N g + 1`, as `h ± g` in coordinates: `A = a₁' − a₁`, `w = a₁ + a₁'`,
`c = (s' − s, a₂' − a₂)`, `d = (s' + s, a₂' + a₂)`. The equation becomes `A(2X² + w) + C(X) D(X) = 1`, which forces
`D(X) = λ C(−X)`. So the norm pairs are
* `Ψ (λ, c₀, c₁)`, `λ, c₁ ≠ 0` (the pairs with `s ≠ s'`), and
* `Ψ₀ (c₀, w)`, `c₀ ≠ 0` (the pairs with `s = s' = 0`)   (**`sum_V`**).

On them the discriminants are `𝔽_q*`-multiples of `1 − λγ²`, `1 − λγ'²` with `γ = c₀ + ι c₁²(1 − λ)/4`,
`γ' = c₀ − ι c₁²(1 + λ)/4`, and of `w + ι(1/c₀ − c₀)`, `w + ι(c₀ + 1/c₀)` (**`Δq_Ψ₁`**, …), so
**`four_card_normPairs`**: `4 |normPairs|` is a sum of `(1 − χ_K − [· = 0])(1 − χ_K − [· = 0])` over the two families.
-/

set_option autoImplicit false

noncomputable section

open Polynomial Finset

namespace RH.TwinPrime.Quartic

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section Three

variable [hirr : Fact (Irreducible (sqPoly (-1 : F)))]

local notation "𝕂" => AdjoinRoot (sqPoly (-1 : F))

/-- A point of the pair space: `((s, (a₁, a₂)), (s', (a₁', a₂')))`. -/
abbrev PP (F : Type) := (F × (F × F)) × (F × (F × F))

/-- The twin equation `N h = N g + 1` in coordinates. -/
def TwinEq (pp : PP F) : Prop :=
  2 * pp.2.2.1 + pp.2.1 ^ 2 = 2 * pp.1.2.1 + pp.1.1 ^ 2 ∧ pp.2.1 * pp.2.2.2 = pp.1.1 * pp.1.2.2 ∧
    pp.2.2.1 ^ 2 + pp.2.2.2 ^ 2 = pp.1.2.1 ^ 2 + pp.1.2.2 ^ 2 + 1

omit hirr [Fintype F] [DecidableEq F] in
theorem nmQ_bump_iff (h2 : (2 : F) ≠ 0) (pp : PP F) :
    nmQ (-1) pp.2.1 pp.2.2 = bump (nmQ (-1) pp.1.1 pp.1.2) ↔ TwinEq pp := by
  simp only [nmQ, bump, TwinEq, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2', h3⟩
    refine ⟨by linear_combination h1, ?_, by linear_combination h3⟩
    have : (2 : F) * (pp.2.1 * pp.2.2.2 - pp.1.1 * pp.1.2.2) = 0 := by linear_combination h2'
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2)
  · rintro ⟨h1, h2', h3⟩
    exact ⟨by linear_combination h1, by linear_combination 2 * h2', by linear_combination h3⟩

/-- `Ψ (λ, c₀, c₁)`. -/
def Ψ (t : F × F × F) : PP F :=
  let A := t.1 * t.2.2 ^ 2 / 2
  let w := 2 * (1 - t.1 * t.2.1 ^ 2) / (t.1 * t.2.2 ^ 2)
  ((-t.2.2 * (t.1 + 1) / 2, ((w - A) / 2, t.2.1 * (t.1 - 1) / 2)),
    (t.2.2 * (1 - t.1) / 2, ((w + A) / 2, t.2.1 * (1 + t.1) / 2)))

/-- `Ψ₀ (c₀, w)`. -/
def Ψ₀ (u : F × F) : PP F := ((0, (u.2 / 2, (1 / u.1 - u.1) / 2)), (0, (u.2 / 2, (u.1 + 1 / u.1) / 2)))

/-- The inverse of `Ψ`. -/
def Φ (pp : PP F) : F × F × F :=
  (-(pp.2.1 + pp.1.1) / (pp.2.1 - pp.1.1), pp.2.2.2 - pp.1.2.2, pp.2.1 - pp.1.1)

/-- The inverse of `Ψ₀`. -/
def Φ₀ (pp : PP F) : F × F := (pp.2.2.2 - pp.1.2.2, 2 * pp.1.2.1)

omit hirr [Fintype F] [DecidableEq F] in
theorem twinEq_Ψ (h2 : (2 : F) ≠ 0) {t : F × F × F} (hl : t.1 ≠ 0) (hc : t.2.2 ≠ 0) : TwinEq (Ψ t) := by
  obtain ⟨l, c0, c1⟩ := t
  simp only at hl hc
  simp only [TwinEq, Ψ]
  refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl | ring1 | (field_simp; ring1)

omit hirr [Fintype F] [DecidableEq F] in
theorem twinEq_Ψ₀ (h2 : (2 : F) ≠ 0) {u : F × F} (hc : u.1 ≠ 0) : TwinEq (Ψ₀ u) := by
  obtain ⟨c0, w⟩ := u
  simp only at hc
  simp only [TwinEq, Ψ₀]
  refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl | ring1 | (field_simp; ring1)

omit hirr [Fintype F] [DecidableEq F] in
theorem Φ_Ψ (h2 : (2 : F) ≠ 0) {t : F × F × F} (hl : t.1 ≠ 0) (hc : t.2.2 ≠ 0) : Φ (Ψ t) = t := by
  obtain ⟨l, c0, c1⟩ := t
  simp only at hl hc
  simp only [Φ, Ψ, Prod.mk.injEq]
  have h : c1 * (1 - l) / 2 - -c1 * (l + 1) / 2 = c1 := by field_simp; ring
  refine ⟨?_, by field_simp; ring, h⟩
  rw [h]; field_simp; ring

omit hirr [Fintype F] [DecidableEq F] in
theorem Φ₀_Ψ₀ {u : F × F} (h2 : (2 : F) ≠ 0) (hc : u.1 ≠ 0) : Φ₀ (Ψ₀ u) = u := by
  obtain ⟨c0, w⟩ := u
  simp only [Φ₀, Ψ₀, Prod.mk.injEq]
  refine ⟨by field_simp; ring, by field_simp⟩

omit hirr [Fintype F] [DecidableEq F] in
/-- On the pairs with `s ≠ s'`, `s + s' ≠ 0`. -/
theorem add_ne_zero_of_twinEq (h2 : (2 : F) ≠ 0) {pp : PP F} (h : TwinEq pp) (hs : pp.1.1 ≠ pp.2.1) :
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

omit hirr [Fintype F] [DecidableEq F] in
theorem Ψ_Φ (h2 : (2 : F) ≠ 0) {pp : PP F} (h : TwinEq pp) (hs : pp.1.1 ≠ pp.2.1) : Ψ (Φ pp) = pp := by
  have hd := add_ne_zero_of_twinEq h2 h hs
  obtain ⟨⟨s, a1, a2⟩, ⟨s', a1', a2'⟩⟩ := pp
  simp only at hd hs
  obtain ⟨e1, e2, e3⟩ := h
  simp only at e1 e2 e3
  have hc : s' - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs)
  set l := -(s' + s) / (s' - s) with hl
  have hl0 : l ≠ 0 := div_ne_zero (neg_ne_zero.2 hd) hc
  have hA : l * (s' - s) ^ 2 / 2 = a1' - a1 := by
    rw [hl]; field_simp; linear_combination -e1
  have hl' : l * (s' - s) = -(s' + s) := by rw [hl]; field_simp
  have hw : 1 - l * (a2' - a2) ^ 2 = (a1' - a1) * (a1' + a1) := by
    apply mul_left_cancel₀ hc
    linear_combination (-(s' - s)) * e3 + 2 * (a2' - a2) * e2 - (a2' - a2) ^ 2 * hl'
  have hA0 : a1' - a1 ≠ 0 := by
    rw [← hA]; exact div_ne_zero (mul_ne_zero hl0 (pow_ne_zero 2 hc)) h2
  have hW : 2 * (1 - l * (a2' - a2) ^ 2) / (l * (s' - s) ^ 2) = a1' + a1 := by
    rw [hw, show l * (s' - s) ^ 2 = 2 * (a1' - a1) by rw [← hA]; field_simp]
    field_simp
  simp only [Ψ, Φ, ← hl, Prod.mk.injEq]
  rw [hW, hA]
  refine ⟨⟨?_, by field_simp; ring, ?_⟩, ⟨?_, by field_simp; ring, ?_⟩⟩
  · rw [hl]; field_simp; ring
  · rw [hl]; field_simp; linear_combination -2 * e2
  · rw [hl]; field_simp; ring
  · rw [hl]; field_simp; linear_combination -2 * e2

omit hirr [Fintype F] [DecidableEq F] in
theorem Ψ₀_Φ₀ (h2 : (2 : F) ≠ 0) {pp : PP F} (h : TwinEq pp) (hs : pp.1.1 = pp.2.1) : Ψ₀ (Φ₀ pp) = pp := by
  obtain ⟨⟨s, a1, a2⟩, ⟨s', a1', a2'⟩⟩ := pp
  simp only at hs
  subst hs
  obtain ⟨e1, e2, e3⟩ := h
  simp only at e1 e2 e3
  have ha1 : a1' = a1 := by
    have : (2 : F) * (a1' - a1) = 0 := by linear_combination e1
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2)
  subst ha1
  have hprod : (a2' - a2) * (a2' + a2) = 1 := by linear_combination e3
  have hc : a2' - a2 ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  have hs0 : s = 0 := by
    have : s * (a2' - a2) = 0 := by linear_combination e2
    exact (mul_eq_zero.1 this).resolve_right hc
  subst hs0
  have hinv : 1 / (a2' - a2) = a2' + a2 := by
    rw [div_eq_iff hc]; linear_combination -hprod
  simp only [Ψ₀, Φ₀, Prod.mk.injEq, hinv]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> first | trivial | rfl | ring1 | (field_simp; ring1) | field_simp

omit hirr [Fintype F] in
theorem Φ_mem (h2 : (2 : F) ≠ 0) {pp : PP F} (h : TwinEq pp) (hs : pp.1.1 ≠ pp.2.1) :
    (Φ pp).1 ≠ 0 ∧ (Φ pp).2.2 ≠ 0 :=
  ⟨div_ne_zero (neg_ne_zero.2 (add_ne_zero_of_twinEq h2 h hs)) (sub_ne_zero.2 (Ne.symm hs)),
    sub_ne_zero.2 (Ne.symm hs)⟩

omit hirr [Fintype F] [DecidableEq F] in
theorem Φ₀_mem (h2 : (2 : F) ≠ 0) {pp : PP F} (h : TwinEq pp) (hs : pp.1.1 = pp.2.1) : (Φ₀ pp).1 ≠ 0 := by
  obtain ⟨⟨s, a1, a2⟩, ⟨s', a1', a2'⟩⟩ := pp
  obtain ⟨e1, e2, e3⟩ := h
  simp only at hs e1 e2 e3 ⊢
  subst hs
  have ha1 : a1' = a1 := by
    have : (2 : F) * (a1' - a1) = 0 := by linear_combination e1
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2)
  subst ha1
  exact left_ne_zero_of_mul_eq_one (show (a2' - a2) * (a2' + a2) = 1 by linear_combination e3)

open Classical in
/-- **The pair space is the two families.** -/
theorem sum_V (G : PP F → ℤ) :
    ∑ pp ∈ univ.filter (fun pp : PP F => TwinEq pp), G pp =
      ∑ t ∈ univ.filter (fun t : F × F × F => t.1 ≠ 0 ∧ t.2.2 ≠ 0), G (Ψ t) +
        ∑ u ∈ univ.filter (fun u : F × F => u.1 ≠ 0), G (Ψ₀ u) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_F (F := F)
  rw [← sum_filter_add_sum_filter_not _ (fun pp : PP F => pp.1.1 ≠ pp.2.1)]
  congr 1
  · symm
    apply Finset.sum_nbij' Ψ Φ
    · intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht ⊢
      refine ⟨twinEq_Ψ h2 ht.1 ht.2, ?_⟩
      obtain ⟨l, c0, c1⟩ := t
      simp only [Ψ] at ht ⊢
      intro h; apply ht.2
      have h' : (2 : F) * c1 = 0 := by field_simp at h; linear_combination -h
      exact (mul_eq_zero.1 h').resolve_left h2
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
    apply Finset.sum_nbij' Ψ₀ Φ₀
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

end Three

end RH.TwinPrime.Quartic
