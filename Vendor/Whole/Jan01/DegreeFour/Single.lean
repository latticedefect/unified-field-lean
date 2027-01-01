import Mathlib
import Vendor.Whole.Jan01.DegreeFour.Basics

/-! # The single sums of the main branch, `q ≡ 1 mod 4`: `M₁ + M₂ = 2q + 2 + R₁₂`

On the main branch `Ψ (λ, c₀, c₁)` of the twin count the discriminants are `𝔽_q*`-multiples of
`A_g = 1 − κ_λ (c₀ + ι c₁²(1 − λ)/4)²` and `A_h = 1 − κ_λ (c₀ − ι c₁²(1 + λ)/4)²`, `κ_λ = −νλ` (`Ag`, `Ah` in `Basics`).

* **`Single.sum_K1`**: for `κ, μ ≠ 0`, `Σ_{c₀, c₁ ≠ 0} χ_K(1 − κ (c₀ + ι c₁² μ)²) = −q + χ(κ) + χ(μ) T(κ)`, `T = Tz ν`.
* **`Single.sumAg`**: `M₁ = Σ_{D1} χ_K(A_g) = q + 1 − Σ_μ χ(μ + ν) T(μ)`;
  **`Single.sumAh`**: `M₂ = Σ_{D1} χ_K(A_h) = q + 1 − Σ_μ χ(ν − μ) T(μ)`.
* **`sumM₁₂`**: `M₁ + M₂ = 2q + 2 + R₁₂` in `ℂ`, `R₁₂ = QuarticOctic.R12 ν`.

Ported from `Dec30/TwinPrime/QuarticMain.lean` (`sum_K1`, `sum_mu_zero`, `sum_l_except`, `sumM₁`, `sumM₂`), where `ν = −1`
and `χ(−1) = −1` kill the odd part `Σ_y χ(y) χ_K(1 − κ(c₀ + ιy)²)`; here `χ(−1) = 1` and that part is kept: it is `Tz ν κ`.
Used by name: `sum_D1`, `sum_l_erase`, `card_erase_zero`, `four_ne_zero_F`, `ν_ne_zero`, `χ_ν`, `sum_K`, `sum_K_jac`,
`sum_c0`, `Tz`, `Tz_cast` (`Basics`); `RH.PlaneJoins.sum_sq_comp`; `RH.TwinPrime.QuarticOctic.R12`.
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

namespace Single

theorem sum_l_chi (hF : ringChar F ≠ 2) : ∑ l ∈ univ.erase (0 : F), χ l = 0 := by
  rw [sum_l_erase, quadraticChar_sum_zero hF, MulChar.map_zero]; ring

/-- A sum over `λ ≠ 0` whose terms agree with `Q` except at one `λ₀ ≠ 0`. -/
theorem sum_except {l0 : F} (hl0 : l0 ≠ 0) (h Q : F → ℤ) (hh : ∀ l, l ≠ 0 → l ≠ l0 → h l = Q l) :
    ∑ l ∈ univ.erase (0 : F), h l = ∑ l ∈ univ.erase (0 : F), Q l + (h l0 - Q l0) := by
  have hmem : l0 ∈ univ.erase (0 : F) := mem_erase.2 ⟨hl0, mem_univ _⟩
  rw [← sum_erase_add _ _ hmem, ← sum_erase_add (univ.erase (0 : F)) Q hmem,
    sum_congr rfl fun l hl => hh l (ne_of_mem_erase (mem_of_mem_erase hl)) (ne_of_mem_erase hl)]
  ring

/-- `Σ_{λ ≠ 0} (−q − χ(λ) + P(λ)) = −q(q − 1) + Σ_λ P(λ) − P(0)`. -/
theorem sumQ (hF : ringChar F ≠ 2) (P : F → ℤ) :
    ∑ l ∈ univ.erase (0 : F), (-(Fintype.card F : ℤ) - χ l + P l) =
      -(Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) + (∑ l : F, P l - P 0) := by
  rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, card_erase_zero, sum_l_chi hF, sum_l_erase]
  ring

/-- `χ(−νλ) = −χ(λ)` when `−1` is a square. -/
theorem chi_kappa (hm : χ (-1) = 1) (l : F) : χ (-(ν * l)) = -χ l := by
  rw [neg_eq_neg_one_mul, map_mul, map_mul, hm, χ_ν (ν := ν)]; ring

theorem chi_div_four (hF : ringChar F ≠ 2) (x : F) : χ (x / 4) = χ x := by
  have h2 : (2 : F)⁻¹ ≠ 0 := inv_ne_zero (Ring.two_ne_zero hF)
  rw [div_eq_mul_inv, map_mul, show (4 : F)⁻¹ = ((2 : F)⁻¹) ^ 2 by rw [inv_pow]; norm_num,
    quadraticChar_sq_one' h2, mul_one]

theorem chi_neg (hm : χ (-1) = 1) (x : F) : χ (-x) = χ x := by
  rw [neg_eq_neg_one_mul, map_mul, hm, one_mul]

theorem Tz_zero (hF : ringChar F ≠ 2) : Tz ν 0 = 0 := by
  have h1 : ∀ a b : F, χ b * χK (1 - algebraMap F 𝕂 0 * e (a, b) ^ 2) = χ b := by
    intro a b; rw [map_zero, zero_mul, sub_zero, MulChar.map_one, mul_one]
  simp only [Tz, h1, quadraticChar_sum_zero hF, sum_const_zero]

variable (ν) in
/-- `g(κ, c₀, y) = χ_K(1 − κ (c₀ + ιy)²)`. -/
def gK (κ c0 y : F) : ℤ := χK (1 - algebraMap F 𝕂 κ * e (c0, y) ^ 2)

/-- **`Σ_{c₀, c₁ ≠ 0} χ_K(1 − κ (c₀ + ι c₁² μ)²) = −q + χ(κ) + χ(μ) T(κ)`** for `κ, μ ≠ 0`. -/
theorem sum_K1 (hF : ringChar F ≠ 2) {κ μ : F} (hκ : κ ≠ 0) (hμ : μ ≠ 0) :
    ∑ c0 : F, ∑ c1 ∈ univ.erase (0 : F), χK (1 - algebraMap F 𝕂 κ * e (c0, c1 ^ 2 * μ) ^ 2) =
      -(Fintype.card F : ℤ) + χ κ + χ μ * Tz ν κ := by
  have step : ∀ c0 : F, ∑ c1 ∈ univ.erase (0 : F), gK ν κ c0 (c1 ^ 2 * μ) =
      ∑ y : F, gK ν κ c0 y + χ μ * ∑ y : F, χ y * gK ν κ c0 y - gK ν κ c0 0 := by
    intro c0
    have h := RH.PlaneJoins.sum_sq_comp hF hμ (gK ν κ c0)
    rw [← sum_erase_add _ _ (mem_univ (0 : F))] at h
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h
    have h2 : ∑ y : F, (1 + χ (μ * y)) * gK ν κ c0 y =
        ∑ y : F, gK ν κ c0 y + χ μ * ∑ y : F, χ y * gK ν κ c0 y := by
      rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun y _ => ?_; rw [map_mul]; ring
    have h3 : ∑ c1 ∈ univ.erase (0 : F), gK ν κ c0 (c1 ^ 2 * μ) =
        ∑ c1 ∈ univ.erase (0 : F), gK ν κ c0 (μ * c1 ^ 2) :=
      sum_congr rfl fun c1 _ => by rw [mul_comm]
    linarith
  have hJ : ∑ c0 : F, ∑ y : F, gK ν κ c0 y = -1 :=
    (sum_K (fun z => χK (1 - algebraMap F 𝕂 κ * z ^ 2))).symm.trans (sum_K_jac hF hκ)
  have h0 : ∑ c0 : F, gK ν κ c0 0 = (Fintype.card F : ℤ) - 1 - χ κ := sum_c0 hF hκ
  have hT : Tz ν κ = ∑ c0 : F, ∑ y : F, χ y * gK ν κ c0 y := rfl
  calc ∑ c0 : F, ∑ c1 ∈ univ.erase (0 : F), χK (1 - algebraMap F 𝕂 κ * e (c0, c1 ^ 2 * μ) ^ 2)
      = ∑ c0 : F, ∑ c1 ∈ univ.erase (0 : F), gK ν κ c0 (c1 ^ 2 * μ) := rfl
    _ = ∑ c0 : F, (∑ y : F, gK ν κ c0 y + χ μ * ∑ y : F, χ y * gK ν κ c0 y - gK ν κ c0 0) :=
        sum_congr rfl fun c0 _ => step c0
    _ = _ := by rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hJ, h0, hT]; ring

/-- The inner sum at the `λ` where `μ(λ) = 0`: `(q − 1)(q − 1 − χ(κ))`. -/
theorem mu_zero (hF : ringChar F ≠ 2) {κ : F} (hκ : κ ≠ 0) :
    ∑ c0 : F, ∑ c1 ∈ univ.erase (0 : F), χK (1 - algebraMap F 𝕂 κ * e (c0, c1 ^ 2 * 0) ^ 2) =
      ((Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) - 1 - χ κ) := by
  simp only [mul_zero, sum_const, nsmul_eq_mul]
  rw [← mul_sum, card_erase_zero, sum_c0 hF hκ]

/-! ### `M₁` -/

theorem termG (hF : ringChar F ≠ 2) (hm : χ (-1) = 1) {l : F} (hl : l ≠ 0) (hl1 : l ≠ 1) :
    ∑ c0 : F, ∑ c1 ∈ univ.erase (0 : F),
        χK (1 - algebraMap F 𝕂 (-(ν * l)) * e (c0, c1 ^ 2 * ((1 - l) / 4)) ^ 2) =
      -(Fintype.card F : ℤ) - χ l + χ (1 - l) * Tz ν (-(ν * l)) := by
  rw [sum_K1 hF (neg_ne_zero.2 (mul_ne_zero (ν_ne_zero (ν := ν)) hl))
    (div_ne_zero (sub_ne_zero.2 (Ne.symm hl1)) (four_ne_zero_F hF)), chi_kappa hm, chi_div_four hF]
  ring

theorem valG1 (hF : ringChar F ≠ 2) (hm : χ (-1) = 1) :
    ∑ c0 : F, ∑ c1 ∈ univ.erase (0 : F),
        χK (1 - algebraMap F 𝕂 (-(ν * 1)) * e (c0, c1 ^ 2 * ((1 - 1) / 4)) ^ 2) =
      ((Fintype.card F : ℤ) - 1) * Fintype.card F := by
  rw [show ((1 : F) - 1) / 4 = 0 by ring,
    mu_zero hF (neg_ne_zero.2 (mul_ne_zero (ν_ne_zero (ν := ν)) one_ne_zero)), chi_kappa hm, MulChar.map_one]
  ring

theorem reindexG : ∑ l : F, χ (1 - l) * Tz ν (-(ν * l)) = -∑ μ : F, χ (μ + ν) * Tz ν μ := by
  have hν := ν_ne_zero (ν := ν)
  have hb : Function.Bijective (fun l : F => -(ν * l)) := by
    refine ⟨fun a b hab => ?_, fun μ => ⟨-(μ / ν), ?_⟩⟩
    · have h' : -(ν * a) = -(ν * b) := hab
      exact mul_left_cancel₀ hν (neg_injective h')
    · show -(ν * -(μ / ν)) = μ
      rw [mul_neg, neg_neg]; field_simp
  rw [← sum_neg_distrib]
  refine Fintype.sum_bijective _ hb _ _ (fun l => ?_)
  show χ (1 - l) * Tz ν (-(ν * l)) = -(χ (-(ν * l) + ν) * Tz ν (-(ν * l)))
  rw [show -(ν * l) + ν = ν * (1 - l) by ring, map_mul, χ_ν (ν := ν)]; ring

/-- **`M₁ = Σ_{D1} χ_K(A_g) = q + 1 − Σ_μ χ(μ + ν) T(μ)`.** -/
theorem sumAg (hF : ringChar F ≠ 2) (hm : χ (-1) = 1) :
    ∑ t ∈ (D1 : Finset (F × F × F)), χK (Ag t) = (Fintype.card F : ℤ) + 1 - ∑ μ : F, χ (μ + ν) * Tz ν μ := by
  rw [sum_D1]
  have e1 := sum_except (F := F) one_ne_zero
    (fun l => ∑ c0 : F, ∑ c1 ∈ univ.erase (0 : F),
      χK (1 - algebraMap F 𝕂 (-(ν * l)) * e (c0, c1 ^ 2 * ((1 - l) / 4)) ^ 2))
    (fun l => -(Fintype.card F : ℤ) - χ l + χ (1 - l) * Tz ν (-(ν * l)))
    (fun l hl hl1 => termG hF hm hl hl1)
  refine e1.trans ?_
  have s := sumQ hF (fun l => χ (1 - l) * Tz ν (-(ν * l)))
  beta_reduce at s ⊢
  rw [s, valG1 hF hm, reindexG]
  simp only [sub_self, sub_zero, MulChar.map_zero, MulChar.map_one, zero_mul, mul_zero, neg_zero,
    Tz_zero hF]
  ring

/-! ### `M₂` -/

theorem termH (hF : ringChar F ≠ 2) (hm : χ (-1) = 1) {l : F} (hl : l ≠ 0) (hl1 : l ≠ -1) :
    ∑ c0 : F, ∑ c1 ∈ univ.erase (0 : F),
        χK (1 - algebraMap F 𝕂 (-(ν * l)) * e (c0, c1 ^ 2 * (-(1 + l) / 4)) ^ 2) =
      -(Fintype.card F : ℤ) - χ l + χ (1 + l) * Tz ν (-(ν * l)) := by
  rw [sum_K1 hF (neg_ne_zero.2 (mul_ne_zero (ν_ne_zero (ν := ν)) hl))
    (div_ne_zero (neg_ne_zero.2 (fun h => hl1 (by linear_combination h))) (four_ne_zero_F hF)),
    chi_kappa hm, chi_div_four hF, chi_neg hm]
  ring

theorem valH1 (hF : ringChar F ≠ 2) (hm : χ (-1) = 1) :
    ∑ c0 : F, ∑ c1 ∈ univ.erase (0 : F),
        χK (1 - algebraMap F 𝕂 (-(ν * -1)) * e (c0, c1 ^ 2 * (-(1 + -1) / 4)) ^ 2) =
      ((Fintype.card F : ℤ) - 1) * Fintype.card F := by
  rw [show (-(1 + -1 : F)) / 4 = 0 by ring,
    mu_zero hF (neg_ne_zero.2 (mul_ne_zero (ν_ne_zero (ν := ν)) (neg_ne_zero.2 one_ne_zero))), chi_kappa hm, hm]
  ring

theorem reindexH : ∑ l : F, χ (1 + l) * Tz ν (-(ν * l)) = -∑ μ : F, χ (ν - μ) * Tz ν μ := by
  have hν := ν_ne_zero (ν := ν)
  have hb : Function.Bijective (fun l : F => -(ν * l)) := by
    refine ⟨fun a b hab => ?_, fun μ => ⟨-(μ / ν), ?_⟩⟩
    · have h' : -(ν * a) = -(ν * b) := hab
      exact mul_left_cancel₀ hν (neg_injective h')
    · show -(ν * -(μ / ν)) = μ
      rw [mul_neg, neg_neg]; field_simp
  rw [← sum_neg_distrib]
  refine Fintype.sum_bijective _ hb _ _ (fun l => ?_)
  show χ (1 + l) * Tz ν (-(ν * l)) = -(χ (ν - -(ν * l)) * Tz ν (-(ν * l)))
  rw [show ν - -(ν * l) = ν * (1 + l) by ring, map_mul, χ_ν (ν := ν)]; ring

/-- **`M₂ = Σ_{D1} χ_K(A_h) = q + 1 − Σ_μ χ(ν − μ) T(μ)`.** -/
theorem sumAh (hF : ringChar F ≠ 2) (hm : χ (-1) = 1) :
    ∑ t ∈ (D1 : Finset (F × F × F)), χK (Ah t) = (Fintype.card F : ℤ) + 1 - ∑ μ : F, χ (ν - μ) * Tz ν μ := by
  rw [sum_D1]
  have e1 := sum_except (F := F) (neg_ne_zero.2 one_ne_zero)
    (fun l => ∑ c0 : F, ∑ c1 ∈ univ.erase (0 : F),
      χK (1 - algebraMap F 𝕂 (-(ν * l)) * e (c0, c1 ^ 2 * (-(1 + l) / 4)) ^ 2))
    (fun l => -(Fintype.card F : ℤ) - χ l + χ (1 + l) * Tz ν (-(ν * l)))
    (fun l hl hl1 => termH hF hm hl hl1)
  refine e1.trans ?_
  have s := sumQ hF (fun l => χ (1 + l) * Tz ν (-(ν * l)))
  beta_reduce at s ⊢
  rw [s, valH1 hF hm, reindexH]
  simp only [add_neg_cancel, add_zero, hm, MulChar.map_zero, MulChar.map_one, zero_mul, mul_zero,
    neg_zero, Tz_zero hF]
  ring

end Single

/-- **`M₁ + M₂ = 2q + 2 + R₁₂`** (`q ≡ 1 mod 4`): the single sums of the main branch. -/
theorem sumM₁₂ (hF : ringChar F ≠ 2) (hm : χ (-1) = 1) :
    ((∑ t ∈ (D1 : Finset (F × F × F)), χK (Ag t) : ℤ) : ℂ) +
        ((∑ t ∈ (D1 : Finset (F × F × F)), χK (Ah t) : ℤ) : ℂ) =
      2 * (Fintype.card F : ℂ) + 2 + QuarticOctic.R12 ν := by
  rw [Single.sumAg hF hm, Single.sumAh hF hm]
  simp only [QuarticOctic.R12, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one, Int.cast_sum,
    Int.cast_mul, Tz_cast hF, qc_apply]
  simp only [add_mul, sum_add_distrib]
  ring

end RH.TwinPrime.QuarticNu

#print axioms RH.TwinPrime.QuarticNu.sumM₁₂
