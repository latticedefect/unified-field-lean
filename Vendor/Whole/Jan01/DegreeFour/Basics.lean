import Mathlib
import Vendor.Whole.Dec30.TwinPrime.QuarticCount
import Vendor.Whole.Dec30.TwinPrime.QuarticOctic

/-!
# The degree-4 twin count for `q ≡ 1 mod 4`: the field `K = 𝔽_q(√ν)`, its norm law, and the shared sums

Tom, 2027-01-01: "Close it" (`RH.TwinPrime.QuarticOctic.DegreeFourCount`).

`Dec30/TwinPrime/Quartic{Char, Main, Param, Sums, M3, Count}.lean` run the count with `K = 𝔽_q(i)`, which needs `−1` a non-square
(`q ≡ 3 mod 4`). Here `ν` is any non-square and `K = 𝔽_q(ι)`, `ι² = ν`, `e(a, b) = a + bι`. This file is the common ground of the
parts that follow (`Param`, `Pairs`, `Single`, `Product`, `Aux`, `Count`).

## Used by name

* `RH.TwinPrime.Quartic` (`QuarticNorm.lean`, general `ν`): `sqPoly`, `ι`, `hι`, `σ`, `σ_e`, `σ_σ`, `alg_inj`, `e`, `e_injective`,
  `e_surjective`, `card_K`, `isSquare_alg`, `not_isSquare_ν`, `gq_eval`, `Rootless`; its general sums `χ_mem`, `jac_quad`; `D1`.
* `RH.PlaneJoins.card_sq_eq`.
* `RH.TwinPrime.Octic`: `qc`, `kal`, `L`, `sum_sq_C`, `sum_sq_qc`, `qc_neg_one`, `psi_pow_four`, `qc_nu`.

## Here

* Without `ν`: `sum_D1`, `card_D1`, `sum_D0`, `sum_l_erase`, `card_erase_zero`; **`four_pow_psi`**:
  `Σ_{c ≠ 0} H(c⁴) = Σ_{u ≠ 0} (1 + χ(u) + χ₄(u) + χ̄₄(u)) H(u)`; `chi_neg_one`; **`psi_neg_four`**: `χ₄(−4) = 1`.
* On `K`: `χK_alg` (nonzero elements of `𝔽_q` are squares in `K`), `χK_σ`, `N_e`, `frob_e` (`(a + bι)^q = a − bι`), and the
  **norm law `χK_e`**: `χ_K(a + bι) = χ(a² − νb²)`. The discriminant `Δq`, `Δq_e`, **`rootless_iff_disc`**, `two_rootless`.
  Coordinates: `e_mul_e`, `e_sq`, `alg_mul_e`, `e_sub_e`, `e_add_e`, `one_eq_e`, `alg_eq_e`, `ι_eq_e`, `e_eq_zero_iff`, `sum_K`.
  Sums: `sum_K_jac`, `sum_c0`. `norm_ne_zero`, `χK_norm`.
* The bridge to the Källén form: **`χK_L`**: `χ_K(1 − κ(a + bι)²) = 𝓛(κa², κνb²)`; `Φc`, **`Φc_L`**; `Tz`, `Tz_cast`.
* The objects of the two families: `Ag`, `Ah` (main branch), `Bg`, `Bh` (the branch `s = s' = 0`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinPrime.QuarticNu

open RH.TwinPrime.Quartic (sqPoly ι hι σ σ_ι σ_alg σ_σ alg_inj e e_injective e_surjective card_K σ_e isSquare_alg
  not_isSquare_ν gq gq_eval Rootless χ_mem jac_quad D1)
open RH.TwinPrime.Octic (qc qc_apply kal L)

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ## Sums over the two domains -/

section Plain

theorem sum_D1 (f : F × F × F → ℤ) :
    ∑ t ∈ (D1 : Finset (F × F × F)), f t =
      ∑ l ∈ univ.erase (0 : F), ∑ c0 : F, ∑ c1 ∈ univ.erase (0 : F), f (l, c0, c1) := by
  rw [D1, sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [← filter_ne' univ (0 : F), sum_filter]
  refine sum_congr rfl fun l _ => ?_
  split_ifs with hl
  · refine sum_congr rfl fun c0 _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun c1 _ => ?_
    by_cases hc : c1 = 0 <;> simp [hl, hc]
  · simp [hl]

theorem sum_D0 (f : F × F → ℤ) :
    ∑ u ∈ univ.filter (fun u : F × F => u.1 ≠ 0), f u = ∑ c ∈ univ.erase (0 : F), ∑ w : F, f (c, w) := by
  rw [sum_filter, Fintype.sum_prod_type, ← filter_ne' univ (0 : F), sum_filter]
  refine sum_congr rfl fun c _ => ?_
  split_ifs <;> simp [*]

theorem sum_l_erase (h : F → ℤ) : ∑ l ∈ univ.erase (0 : F), h l = ∑ l : F, h l - h 0 := by
  rw [← sum_erase_add _ _ (mem_univ (0 : F))]; ring

theorem card_erase_zero : ((univ.erase (0 : F)).card : ℤ) = Fintype.card F - 1 := by
  rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub Fintype.card_pos]; simp

theorem card_D1 : ((D1 : Finset (F × F × F)).card : ℤ) = ((Fintype.card F : ℤ) - 1) ^ 2 * Fintype.card F := by
  rw [card_eq_sum_ones, Nat.cast_sum, sum_D1]
  simp only [Nat.cast_one, sum_const, nsmul_eq_mul, mul_one, card_univ, card_erase_zero]
  ring

theorem four_ne_zero_F (hF : ringChar F ≠ 2) : (4 : F) ≠ 0 := by
  rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero (Ring.two_ne_zero hF) (Ring.two_ne_zero hF)

/-! ## Fourth powers, with a quartic character -/

/-- **Fourth powers, `q ≡ 1 mod 4`**: `Σ_{c ≠ 0} H(c⁴) = Σ_{u ≠ 0} (1 + χ(u) + χ₄(u) + χ̄₄(u)) H(u)`. -/
theorem four_pow_psi (hF : ringChar F ≠ 2) (ψ : MulChar F ℂ) (hψ : ψ ^ 2 = qc F) (H : F → ℂ) :
    ∑ c ∈ univ.erase (0 : F), H (c ^ 4) = ∑ u ∈ univ.erase (0 : F), (1 + qc F u + ψ u + ψ⁻¹ u) * H u := by
  have hall : ∑ c : F, H (c ^ 4) = ∑ u : F, (1 + qc F u + ψ u + ψ⁻¹ u) * H u := by
    have h1 := Octic.sum_sq_C hF (fun y => H (y ^ 2))
    have h2 := Octic.sum_sq_C hF H
    have h3 := Octic.sum_sq_qc hF ψ hψ H
    calc ∑ c : F, H (c ^ 4) = ∑ c : F, H ((c ^ 2) ^ 2) := by
          refine sum_congr rfl fun c _ => ?_; rw [← pow_mul]
      _ = ∑ y : F, (1 + qc F y) * H (y ^ 2) := h1
      _ = ∑ y : F, H (y ^ 2) + ∑ y : F, qc F y * H (y ^ 2) := by
          rw [← sum_add_distrib]; refine sum_congr rfl fun y _ => ?_; ring
      _ = ∑ t : F, (1 + qc F t) * H t + ∑ t : F, (ψ t + ψ⁻¹ t) * H t := by rw [h2, h3]
      _ = _ := by rw [← sum_add_distrib]; refine sum_congr rfl fun t _ => ?_; ring
  rw [← sum_erase_add _ _ (mem_univ (0 : F)), ← sum_erase_add _ _ (mem_univ (0 : F))] at hall
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, MulChar.map_zero, add_zero, one_mul] at hall
  exact add_right_cancel hall

/-- With a quartic character, `−1` is a square. -/
theorem chi_neg_one (ψ : MulChar F ℂ) (hψ : ψ ^ 2 = qc F) : quadraticChar F (-1) = 1 := by
  have h := Octic.qc_neg_one ψ hψ
  rw [qc_apply] at h
  exact_mod_cast h

theorem psi_sq_apply (ψ : MulChar F ℂ) (hψ : ψ ^ 2 = qc F) (x : F) : ψ (x ^ 2) = qc F x := by
  rw [map_pow, ← MulChar.pow_apply' ψ two_ne_zero, hψ]

/-- **`χ₄(−4) = 1`**: `−4 = (1 + i)⁴`. -/
theorem psi_neg_four (hF : ringChar F ≠ 2) (ψ : MulChar F ℂ) (hψ : ψ ^ 2 = qc F) : ψ (-4) = 1 := by
  have hm := chi_neg_one ψ hψ
  obtain ⟨i, hi⟩ := (quadraticChar_one_iff_isSquare (neg_ne_zero.2 (one_ne_zero (α := F)))).1 hm
  have h4 : (-4 : F) = (1 + i) ^ 4 := by linear_combination (i ^ 2 + 4 * i + 5) * hi
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hne : (1 + i) ≠ 0 := by
    intro h0
    have h40 : (-4 : F) = 0 := by rw [h4, h0]; ring
    have h4' : (2 : F) * 2 = 0 := by linear_combination -h40
    exact h2 ((mul_eq_zero.1 h4').elim id id)
  rw [h4, map_pow, ← MulChar.pow_apply' ψ (by norm_num : (4 : ℕ) ≠ 0), Octic.psi_pow_four ψ hψ,
    MulChar.one_apply (Ne.isUnit hne)]

end Plain

/-! ## The field `K = 𝔽_q(√ν)` -/

section Nu

variable {ν : F} [hirr : Fact (Irreducible (sqPoly ν))]

local notation "𝕂" => AdjoinRoot (sqPoly ν)
local notation "χ" => quadraticChar F
local notation "χK" => quadraticChar 𝕂

theorem ν_ne_zero : ν ≠ 0 := fun h => not_isSquare_ν (ν := ν) ⟨0, by rw [h, mul_zero]⟩

theorem χ_ν : χ ν = -1 := quadraticChar_neg_one_iff_not_isSquare.2 (not_isSquare_ν (ν := ν))

/-- With `−1` a square, `ν x²` is never `1` or `−1`. -/
theorem ν_mul_sq_ne (hm : χ (-1) = 1) (x : F) : ν * x ^ 2 ≠ 1 ∧ ν * x ^ 2 ≠ -1 := by
  have key : ∀ s : F, χ s = 1 → ν * x ^ 2 ≠ s := by
    intro s hs h
    have hx : x ≠ 0 := by
      intro hx0
      rw [← h, hx0] at hs
      simp at hs
    have h1 : χ (ν * x ^ 2) = -1 := by rw [map_mul, χ_ν, quadraticChar_sq_one' hx, mul_one]
    rw [h, hs] at h1
    exact absurd h1 (by norm_num)
  exact ⟨key 1 (MulChar.map_one _), key (-1) hm⟩

theorem psi_ν_sq (ψ : MulChar F ℂ) (hψ : ψ ^ 2 = qc F) : ψ (ν ^ 2) = -1 ∧ ψ⁻¹ (ν ^ 2) = -1 :=
  ⟨by rw [psi_sq_apply ψ hψ, Octic.qc_nu ν (not_isSquare_ν (ν := ν))],
    by rw [QuarticOctic.psi_inv_sq_apply ψ hψ, Octic.qc_nu ν (not_isSquare_ν (ν := ν))]⟩

theorem two_ne_zero_K (hF : ringChar F ≠ 2) : (2 : 𝕂) ≠ 0 := by
  have := (map_ne_zero_iff _ (alg_inj (ν := ν))).2 (Ring.two_ne_zero hF)
  rwa [map_ofNat] at this

theorem ringChar_K (hF : ringChar F ≠ 2) : ringChar 𝕂 ≠ 2 := by
  intro h; apply two_ne_zero_K (ν := ν) hF
  have := ringChar.Nat.cast_ringChar (R := 𝕂); rw [h] at this; exact_mod_cast this

/-- Every nonzero element of `𝔽_q` is a square in `K`. -/
theorem χK_alg (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0) : χK (algebraMap F 𝕂 a) = 1 :=
  (quadraticChar_one_iff_isSquare ((map_ne_zero_iff _ (alg_inj (ν := ν))).2 ha)).2 (isSquare_alg hF a)

theorem χK_σ (z : 𝕂) : χK (σ z) = χK z := by
  by_cases hz : z = 0
  · rw [hz, map_zero]
  have hsz : σ z ≠ 0 := fun h => hz (by rw [← σ_σ z, h, map_zero])
  have hiff : IsSquare (σ z) ↔ IsSquare z :=
    ⟨fun ⟨r, hr⟩ => ⟨σ r, by rw [← map_mul, ← hr, σ_σ]⟩, fun ⟨r, hr⟩ => ⟨σ r, by rw [hr, map_mul]⟩⟩
  by_cases hs : IsSquare z
  · rw [(quadraticChar_one_iff_isSquare hz).2 hs, (quadraticChar_one_iff_isSquare hsz).2 (hiff.2 hs)]
  · rw [quadraticChar_neg_one_iff_not_isSquare.2 hs, quadraticChar_neg_one_iff_not_isSquare.2 (mt hiff.1 hs)]

/-- The norm: `(a + bι)(a − bι) = a² − νb²`. -/
theorem N_e (ab : F × F) : (e ab : 𝕂) * σ (e ab) = algebraMap F 𝕂 (ab.1 ^ 2 - ν * ab.2 ^ 2) := by
  rw [σ_e]; simp only [e, map_sub, map_mul, map_pow, map_neg]
  linear_combination (-(algebraMap F 𝕂 ab.2) ^ 2) * hι (ν := ν)

/-- **Frobenius is the conjugation**: `(a + bι)^q = a − bι`. -/
theorem frob_e (hF : ringChar F ≠ 2) (ab : F × F) : (e ab : 𝕂) ^ Fintype.card F = σ (e ab) := by
  obtain ⟨n, hp, hn⟩ := FiniteField.card F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨hp⟩
  have : CharP 𝕂 (ringChar F) := charP_of_injective_algebraMap (alg_inj (ν := ν)) (ringChar F)
  have hadd : ∀ x y : 𝕂, (x + y) ^ Fintype.card F = x ^ Fintype.card F + y ^ Fintype.card F := by
    intro x y; rw [hn]; exact add_pow_char_pow x y (ringChar F) n
  have hm : Fintype.card F = 2 * (Fintype.card F / 2) + 1 := by
    have := FiniteField.odd_card_of_char_ne_two hF; omega
  have hνq : ν ^ (Fintype.card F / 2) = -1 := by
    have h := quadraticChar_eq_pow_of_char_ne_two' hF ν
    rw [χ_ν] at h
    rw [← h]; simp
  have hιq : (ι : 𝕂) ^ Fintype.card F = -ι := by
    rw [hm, pow_succ, pow_mul, hι, ← map_pow, hνq, map_neg, map_one, neg_one_mul]
  rw [σ_e]; simp only [e]
  rw [hadd, mul_pow, ← map_pow, ← map_pow, FiniteField.pow_card, FiniteField.pow_card, hιq, map_neg]; ring

/-- **The norm law**: `χ_K(a + bι) = χ(a² − νb²)`. -/
theorem χK_e (hF : ringChar F ≠ 2) (ab : F × F) : χK (e ab) = χ (ab.1 ^ 2 - ν * ab.2 ^ 2) := by
  have hK := quadraticChar_eq_pow_of_char_ne_two' (ringChar_K (ν := ν) hF) (e ab)
  have hF' := quadraticChar_eq_pow_of_char_ne_two' hF (ab.1 ^ 2 - ν * ab.2 ^ 2)
  set m := Fintype.card F / 2 with hm'
  have hm : Fintype.card F = 2 * m + 1 := by
    have := FiniteField.odd_card_of_char_ne_two hF; omega
  have hc : Fintype.card 𝕂 / 2 = (Fintype.card F + 1) * m := by
    rw [card_K, hm, show (2 * m + 1) ^ 2 = 1 + 2 * ((2 * m + 1 + 1) * m) by ring,
      Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
    norm_num
  rw [hc, pow_mul, pow_succ, frob_e hF, mul_comm, N_e, ← map_pow, ← hF', map_intCast] at hK
  exact Int.cast_injOn_of_ringChar_ne_two (ringChar_K (ν := ν) hF) (χ_mem _) (χ_mem _) hK

/-! ## The discriminant -/

/-- The discriminant `(sι)² − 4v` of `g_{s,v}`. -/
def Δq (p : F × (F × F)) : 𝕂 := (algebraMap F 𝕂 p.1 * ι) ^ 2 - 4 * e p.2

/-- **`g_{s,v}` is rootless in `K` iff its discriminant is a non-square.** -/
theorem rootless_iff_disc (hF : ringChar F ≠ 2) (p : F × (F × F)) :
    Rootless (ν := ν) p ↔ χK (Δq p) = -1 := by
  rw [quadraticChar_neg_one_iff_not_isSquare]
  have h2 := two_ne_zero_K (ν := ν) hF
  constructor
  · rintro hr ⟨r, hr'⟩
    apply hr ((r - algebraMap F 𝕂 p.1 * ι) / 2)
    rw [gq_eval]
    simp only [Δq] at hr'
    have key : ((r - algebraMap F 𝕂 p.1 * ι) / 2) ^ 2 + algebraMap F 𝕂 p.1 * ι * ((r - algebraMap F 𝕂 p.1 * ι) / 2)
        + e p.2 = (r * r - ((algebraMap F 𝕂 p.1 * ι) ^ 2 - 4 * e p.2)) / 4 := by
      have h4 : (4 : 𝕂) ≠ 0 := by rw [show (4 : 𝕂) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
      field_simp; ring
    rw [key, ← hr', sub_self, zero_div]
  · intro hns x hx
    apply hns
    refine ⟨2 * x + algebraMap F 𝕂 p.1 * ι, ?_⟩
    rw [gq_eval] at hx
    simp only [Δq]
    linear_combination (-4 : 𝕂) * hx

open Classical in
/-- `2 [rootless] = 1 − χ_K(Δ) − [Δ = 0]`. -/
theorem two_rootless (hF : ringChar F ≠ 2) (p : F × (F × F)) :
    2 * (if Rootless (ν := ν) p then (1 : ℤ) else 0) =
      1 - χK (Δq p) - (if (Δq p : 𝕂) = 0 then 1 else 0) := by
  by_cases h0 : (Δq p : 𝕂) = 0
  · have : ¬ Rootless (ν := ν) p := by rw [rootless_iff_disc hF, h0, MulChar.map_zero]; norm_num
    rw [if_neg this, if_pos h0, h0, MulChar.map_zero]; norm_num
  · rw [if_neg h0]
    rcases quadraticChar_dichotomy h0 with h | h
    · have : ¬ Rootless (ν := ν) p := by rw [rootless_iff_disc hF, h]; norm_num
      rw [if_neg this, h]; norm_num
    · rw [if_pos ((rootless_iff_disc hF p).2 h), h]; norm_num

/-! ## Coordinates on `K` -/

theorem e_mul_e (a b c d : F) : (e (a, b) : 𝕂) * e (c, d) = e (a * c + ν * b * d, a * d + b * c) := by
  simp only [e, map_add, map_mul]
  linear_combination (algebraMap F 𝕂 b * algebraMap F 𝕂 d) * hι (ν := ν)

theorem e_sq (a b : F) : (e (a, b) : 𝕂) ^ 2 = e (a ^ 2 + ν * b ^ 2, 2 * a * b) := by
  rw [sq, e_mul_e]; congr 1
  exact Prod.ext (show a * a + ν * b * b = a ^ 2 + ν * b ^ 2 by ring) (show a * b + b * a = 2 * a * b by ring)

theorem alg_mul_e (r a b : F) : algebraMap F 𝕂 r * e (a, b) = e (r * a, r * b) := by
  simp only [e, map_mul]; ring

theorem one_eq_e : (1 : 𝕂) = e (1, 0) := by simp [e]

theorem alg_eq_e (a : F) : (algebraMap F 𝕂 a) = e (a, 0) := by simp [e]

theorem e_sub_e (a b c d : F) : (e (a, b) : 𝕂) - e (c, d) = e (a - c, b - d) := by
  simp only [e, map_sub]; ring

theorem e_add_e (a b c d : F) : (e (a, b) : 𝕂) + e (c, d) = e (a + c, b + d) := by
  simp only [e, map_add]; ring

theorem ι_eq_e : (ι : 𝕂) = e (0, 1) := by simp [e]

theorem e_eq_zero_iff (a b : F) : (e (a, b) : 𝕂) = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have := e_injective (h.trans (show (0 : 𝕂) = e (0, 0) by simp [e]))
    simpa using this
  · rintro ⟨rfl, rfl⟩; simp [e]

theorem Δq_e (p : F × (F × F)) : (Δq p : 𝕂) = e (ν * p.1 ^ 2 - 4 * p.2.1, -4 * p.2.2) := by
  simp only [Δq, e, mul_pow, hι, map_sub, map_neg, map_mul, map_pow, map_ofNat]; ring

/-- Sums over `K` are double sums over `𝔽_q`. -/
theorem sum_K (f : 𝕂 → ℤ) : ∑ z : 𝕂, f z = ∑ a : F, ∑ b : F, f (e (a, b)) := by
  rw [← Fintype.sum_prod_type' (fun a b => f (e (a, b)))]
  exact (Fintype.sum_bijective _ ⟨e_injective, e_surjective⟩ _ _ (fun _ => rfl)).symm

/-- `Σ_{z ∈ K} χ_K(1 − λ z²) = −1` for `λ ≠ 0`. -/
theorem sum_K_jac (hF : ringChar F ≠ 2) {l : F} (hl : l ≠ 0) : ∑ z : 𝕂, χK (1 - algebraMap F 𝕂 l * z ^ 2) = -1 := by
  have h := jac_quad (ringChar_K (ν := ν) hF) (a := -algebraMap F 𝕂 l) (b := 1)
    (neg_ne_zero.2 ((map_ne_zero_iff _ (alg_inj (ν := ν))).2 hl)) one_ne_zero
  rw [← map_neg, χK_alg hF (neg_ne_zero.2 hl)] at h
  rw [← h]; refine sum_congr rfl fun z _ => ?_; congr 1; rw [map_neg]; ring

/-- `Σ_{c₀} χ_K(1 − λ c₀²) = q − 1 − χ(λ)`. -/
theorem sum_c0 (hF : ringChar F ≠ 2) {l : F} (hl : l ≠ 0) :
    ∑ c : F, χK (1 - algebraMap F 𝕂 l * e (c, 0) ^ 2) = (Fintype.card F : ℤ) - 1 - χ l := by
  have e1 : ∀ c : F, χK (1 - algebraMap F 𝕂 l * e (c, 0) ^ 2) = 1 - (if l * c ^ 2 = 1 then 1 else 0) := by
    intro c
    rw [← alg_eq_e, ← map_pow, ← map_mul, ← map_one (algebraMap F 𝕂), ← map_sub]
    split_ifs with h
    · rw [h, sub_self, map_zero, MulChar.map_zero]; ring
    · rw [χK_alg hF (sub_ne_zero.2 (Ne.symm h))]; ring
  rw [sum_congr rfl fun c _ => e1 c, sum_sub_distrib, RH.PlaneJoins.card_sq_eq hF hl 1, mul_one]
  simp [card_univ]; ring

/-- The norm form `a² − νb²` vanishes only at `0`. -/
theorem norm_ne_zero {a b : F} (h : (a, b) ≠ (0, 0)) : a ^ 2 - ν * b ^ 2 ≠ 0 := by
  intro h0
  by_cases hb : b = 0
  · subst hb
    have ha : a = 0 := by simpa using h0
    exact h (by rw [ha])
  · have hsq : ν = (a / b) ^ 2 := by field_simp; linear_combination -h0
    exact not_isSquare_ν (ν := ν) ⟨a / b, by rw [← sq]; exact hsq⟩

/-- A nonzero element times its conjugate is a square in `K`. -/
theorem χK_norm (hF : ringChar F ≠ 2) {a b : F} (h : (e (a, b) : 𝕂) ≠ 0) : χK (e (a, b) * σ (e (a, b))) = 1 := by
  rw [N_e]
  apply χK_alg hF
  apply norm_ne_zero
  intro hab
  apply h
  rw [e_eq_zero_iff]
  simpa using hab

/-! ## The bridge to the Källén form -/

/-- **`χ_K(1 − κ(a + bι)²) = 𝓛(κa², κνb²)`**: the norm of `1 − κz²` is the Källén form. -/
theorem χK_L (hF : ringChar F ≠ 2) (κ a b : F) :
    ((χK (1 - algebraMap F 𝕂 κ * e (a, b) ^ 2) : ℤ) : ℂ) = L (κ * a ^ 2) (κ * ν * b ^ 2) := by
  have h : (1 : 𝕂) - algebraMap F 𝕂 κ * e (a, b) ^ 2 = e (1 - κ * (a ^ 2 + ν * b ^ 2), -(κ * (2 * a * b))) := by
    rw [e_sq, alg_mul_e, one_eq_e, e_sub_e]; congr 1
    exact Prod.ext rfl (zero_sub _)
  have key : (1 - κ * (a ^ 2 + ν * b ^ 2)) ^ 2 - ν * (-(κ * (2 * a * b))) ^ 2 =
      (1 - κ * a ^ 2 - κ * ν * b ^ 2) ^ 2 - 4 * (κ * a ^ 2) * (κ * ν * b ^ 2) := by ring
  rw [h, χK_e hF, L, qc_apply, kal]
  show ((χ ((1 - κ * (a ^ 2 + ν * b ^ 2)) ^ 2 - ν * (-(κ * (2 * a * b))) ^ 2) : ℤ) : ℂ) = _
  rw [key]

/-- `Φ(ζ, κ) = χ_K((1 − κζ²)(1 − κ(ζ − ι)²))`. -/
def Φc (ζ : 𝕂) (κ : F) : ℤ :=
  χK ((1 - algebraMap F 𝕂 κ * ζ ^ 2) * (1 - algebraMap F 𝕂 κ * (ζ - ι) ^ 2))

/-- **`Φ(a + bι, κ) = 𝓛(κa², κνb²) 𝓛(κa², κν(b − 1)²)`.** -/
theorem Φc_L (hF : ringChar F ≠ 2) (κ a b : F) :
    ((Φc (e (a, b) : 𝕂) κ : ℤ) : ℂ) = L (κ * a ^ 2) (κ * ν * b ^ 2) * L (κ * a ^ 2) (κ * ν * (b - 1) ^ 2) := by
  have h1 : (e (a, b) : 𝕂) - ι = e (a, b - 1) := by rw [ι_eq_e, e_sub_e, sub_zero]
  rw [Φc, map_mul, h1, Int.cast_mul, χK_L hF, χK_L hF]

variable (ν) in
/-- `T(κ) = Σ_{a, b} χ(b) χ_K(1 − κ(a + bι)²)`. -/
def Tz (κ : F) : ℤ := ∑ a : F, ∑ b : F, χ b * χK (1 - algebraMap F 𝕂 κ * e (a, b) ^ 2)

theorem Tz_cast (hF : ringChar F ≠ 2) (κ : F) :
    ((Tz ν κ : ℤ) : ℂ) = ∑ a, ∑ b, qc F b * L (κ * a ^ 2) (κ * ν * b ^ 2) := by
  simp only [Tz, Int.cast_sum, Int.cast_mul, χK_L hF, qc_apply]

/-! ## The two families -/

/-- `A_g = 1 − κ_λ (c₀ + ι c₁²(1 − λ)/4)²`, `κ_λ = −νλ`, at `t = (λ, c₀, c₁)`. -/
def Ag (t : F × F × F) : 𝕂 := 1 - algebraMap F 𝕂 (-(ν * t.1)) * e (t.2.1, t.2.2 ^ 2 * ((1 - t.1) / 4)) ^ 2

/-- `A_h = 1 − κ_λ (c₀ − ι c₁²(1 + λ)/4)²`. -/
def Ah (t : F × F × F) : 𝕂 := 1 - algebraMap F 𝕂 (-(ν * t.1)) * e (t.2.1, t.2.2 ^ 2 * (-(1 + t.1) / 4)) ^ 2

end Nu

/-- `B_g = w² − ν (c₀ + 1/(νc₀))²`, at `u = (c₀, w)`: the norm of `w − ι (c₀ + 1/(νc₀))`. -/
def Bg (ν : F) (u : F × F) : F := u.2 ^ 2 - ν * (u.1 + 1 / (ν * u.1)) ^ 2

/-- `B_h = w² − ν (c₀ − 1/(νc₀))²`. -/
def Bh (ν : F) (u : F × F) : F := u.2 ^ 2 - ν * (u.1 - 1 / (ν * u.1)) ^ 2

end RH.TwinPrime.QuarticNu

#print axioms RH.TwinPrime.QuarticNu.χK_e
#print axioms RH.TwinPrime.QuarticNu.χK_L
#print axioms RH.TwinPrime.QuarticNu.Φc_L
#print axioms RH.TwinPrime.QuarticNu.four_pow_psi
#print axioms RH.TwinPrime.QuarticNu.psi_neg_four
#print axioms RH.TwinPrime.QuarticNu.two_rootless
#print axioms RH.TwinPrime.QuarticNu.sum_c0
#print axioms RH.TwinPrime.QuarticNu.sum_K_jac
