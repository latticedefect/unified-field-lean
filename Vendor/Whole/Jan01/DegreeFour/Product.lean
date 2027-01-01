import Mathlib
import Vendor.Whole.Jan01.DegreeFour.Basics

/-! # The degree-4 twin count for `q ≡ 1 mod 4`: the product sum `M₃` reduced to the plane minus the line, `U₂` and `U₄`

**`sumM₃_reduce`**: `M₃ = Σ_{D₁} χ_K(A_g A_h) = Σ_{η ≠ 1/2} Σ_{κ ≠ 0} Σ_ξ Φ(ξ + ηι, κ) + U₂ + U₄`.

Ported from `Dec30/TwinPrime/QuarticM3.lean` (`step_c0`, `step_c1`, `M3_eta`, `sumM₃`, for `ν = −1`), with `ν` inserted.
1. `step_c0`: with `r = c₁²/2`, `c₀ = ξ r`, `Σ_{c₀} χ_K(A_g A_h) = Σ_ξ Φ(ξ + ι(1 − λ)/2, −νλ c₁⁴/4)`.
2. `step_c1`: Basics' `four_pow_psi` (weights `1, χ, χ₄, χ̄₄`) and `u = −4κ/(νλ)` turn the sum over `c₁ ≠ 0` into a sum over
   `κ ≠ 0` with weight `W(κ, λ) = 1 − χ(κ)χ(λ) + χ̄₄(ν) χ₄(κ) χ̄₄(λ) + χ₄(ν) χ̄₄(κ) χ₄(λ)` (`χ(−4) = χ₄(−4) = 1`, `χ(ν) = −1`).
3. `M3_eta`: `λ = 1 − 2η`.
4. `ext_sum`: the three twisted parts vanish at `κ = 0` and `η = 1/2`, extend to all `κ, η`, and by `Φc_L` are the Källén sums:
   the `χ` part is `U₂`, the `χ₄`, `χ̄₄` parts together `U₄`. The untwisted part stays as it is.

Used by name: Basics (`sum_D1`, `four_pow_psi`, `psi_neg_four`, `ν_ne_zero`, `four_ne_zero_F`, `Φc`, `Φc_L`, `Ag`, `Ah`,
`alg_mul_e`, `e_sub_e`, `ι_eq_e`), `Octic.qc_nu`, `Octic.qc_inv_eq`, `Octic.U4c`, `QuarticOctic.U2`, `QuarticOctic.U4`.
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

namespace Product

/-- Step 1: `Σ_{c₀} χ_K(A_g A_h) = Σ_ξ Φ(ξ + ι(1 − λ)/2, −νλ c₁⁴/4)`. -/
theorem step_c0 (hF : ringChar F ≠ 2) {l c1 : F} (hc1 : c1 ≠ 0) :
    ∑ c0 : F, χK (Ag (l, c0, c1) * Ah (l, c0, c1)) =
      ∑ ξ : F, Φc (e (ξ, (1 - l) / 2) : 𝕂) (-(ν * l) * c1 ^ 4 / 4) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 := four_ne_zero_F hF
  set r : F := c1 ^ 2 / 2 with hr
  have hr0 : r ≠ 0 := div_ne_zero (pow_ne_zero 2 hc1) h2
  have hb : Function.Bijective fun ξ : F => ξ * r :=
    ⟨fun x y h => mul_right_cancel₀ hr0 h, fun y => ⟨y / r, by field_simp⟩⟩
  rw [← Fintype.sum_bijective _ hb (fun ξ => χK (Ag (l, ξ * r, c1) * Ah (l, ξ * r, c1)))
    (fun c0 => χK (Ag (l, c0, c1) * Ah (l, c0, c1))) (fun _ => rfl)]
  refine sum_congr rfl fun ξ _ => ?_
  have eg : (e (ξ * r, c1 ^ 2 * ((1 - l) / 4)) : 𝕂) = algebraMap F 𝕂 r * e (ξ, (1 - l) / 2) := by
    rw [alg_mul_e]; congr 1; refine Prod.ext ?_ ?_ <;> simp only [hr] <;> field_simp <;> ring
  have eh : (e (ξ * r, c1 ^ 2 * (-(1 + l) / 4)) : 𝕂) = algebraMap F 𝕂 r * (e (ξ, (1 - l) / 2) - ι) := by
    rw [ι_eq_e, e_sub_e, alg_mul_e]; congr 1; refine Prod.ext ?_ ?_ <;> simp only [hr] <;> field_simp <;> ring
  have hκ : algebraMap F 𝕂 (-(ν * l)) * algebraMap F 𝕂 r ^ 2 = algebraMap F 𝕂 (-(ν * l) * c1 ^ 4 / 4) := by
    rw [← map_pow, ← map_mul]; congr 1; simp only [hr]; field_simp; ring
  simp only [Ag, Ah, Φc, eg, eh, mul_pow, ← mul_assoc, hκ]

variable (ν) in
/-- The weight `W(κ, λ) = 1 − χ(κ)χ(λ) + χ̄₄(ν) χ₄(κ) χ̄₄(λ) + χ₄(ν) χ̄₄(κ) χ₄(λ)`. -/
def W (ψ : MulChar F ℂ) (κ l : F) : ℂ :=
  1 + -(qc F κ * qc F l) + ψ⁻¹ ν * (ψ κ * ψ⁻¹ l) + ψ ν * (ψ⁻¹ κ * ψ l)

/-- The weight of `four_pow_psi` at `u = −4κ/(νλ)`. -/
theorem weight (hF : ringChar F ≠ 2) (ψ : MulChar F ℂ) (hψ : ψ ^ 2 = qc F) {l : F} (hl : l ≠ 0) (κ : F) :
    1 + qc F (-4 * κ / (ν * l)) + ψ (-4 * κ / (ν * l)) + ψ⁻¹ (-4 * κ / (ν * l)) = W ν ψ κ l := by
  have hx : -4 * κ / (ν * l) = (-4) * κ * ν⁻¹ * l⁻¹ := by rw [div_eq_mul_inv, mul_inv]; ring
  have q4 : qc F (-4) = 1 := by
    rw [← hψ, MulChar.pow_apply' _ two_ne_zero, psi_neg_four hF ψ hψ, one_pow]
  have p4 : ψ (-4) = 1 := psi_neg_four hF ψ hψ
  have p4' : ψ⁻¹ (-4) = 1 := by rw [MulChar.inv_apply_eq_inv', psi_neg_four hF ψ hψ, inv_one]
  have qν : qc F ν = -1 := Octic.qc_nu ν (not_isSquare_ν (ν := ν))
  have e1 : qc F ν⁻¹ = qc F ν := by rw [← MulChar.inv_apply', Octic.qc_inv_eq]
  have e2 : qc F l⁻¹ = qc F l := by rw [← MulChar.inv_apply', Octic.qc_inv_eq]
  have e3 : ψ ν⁻¹ = ψ⁻¹ ν := by rw [← MulChar.inv_apply']
  have e4 : ψ l⁻¹ = ψ⁻¹ l := by rw [← MulChar.inv_apply']
  have e5 : ψ⁻¹ ν⁻¹ = ψ ν := by rw [← MulChar.inv_apply', inv_inv]
  have e6 : ψ⁻¹ l⁻¹ = ψ l := by rw [← MulChar.inv_apply', inv_inv]
  rw [hx]
  simp only [map_mul, q4, p4, p4', e1, e2, e3, e4, e5, e6, qν, W]
  ring

/-- Step 2: the sum over `c₁ ≠ 0` becomes a sum over `κ ≠ 0` with weight `W(κ, λ)`. -/
theorem step_c1 (hF : ringChar F ≠ 2) (ψ : MulChar F ℂ) (hψ : ψ ^ 2 = qc F) {l : F} (hl : l ≠ 0) (R : F → ℂ) :
    ∑ c1 ∈ univ.erase (0 : F), R (-(ν * l) * c1 ^ 4 / 4) = ∑ κ ∈ univ.erase (0 : F), W ν ψ κ l * R κ := by
  have h4 := four_ne_zero_F hF
  have hν := ν_ne_zero (ν := ν)
  have hνl : ν * l ≠ 0 := mul_ne_zero hν hl
  rw [four_pow_psi hF ψ hψ (fun x => R (-(ν * l) * x / 4))]
  apply Finset.sum_nbij' (fun u => -(ν * l) * u / 4) (fun κ => -4 * κ / (ν * l))
  · intro u hu; simp only [mem_erase, mem_univ, and_true] at hu ⊢
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.2 hνl) hu) h4
  · intro κ hκ; simp only [mem_erase, mem_univ, and_true] at hκ ⊢
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.2 h4) hκ) hνl
  · intro u _; field_simp
  · intro κ _; field_simp
  · intro u _
    have hu : -4 * (-(ν * l) * u / 4) / (ν * l) = u := by field_simp
    rw [← weight hF ψ hψ hl, hu]

/-- Step 3: `λ = 1 − 2η`. -/
theorem M3_eta (hF : ringChar F ≠ 2) (f : F → F → ℂ) :
    ∑ l ∈ univ.erase (0 : F), f l ((1 - l) / 2) = ∑ η ∈ univ.erase (1 / 2 : F), f (1 - 2 * η) η := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  symm
  apply Finset.sum_nbij' (fun η => 1 - 2 * η) (fun l => (1 - l) / 2)
  · intro η hη; simp only [mem_erase, mem_univ, and_true] at hη ⊢
    intro h; apply hη; field_simp; linear_combination -h
  · intro l hl; simp only [mem_erase, mem_univ, and_true] at hl ⊢
    intro h; apply hl; field_simp at h; linear_combination -h
  · intro η _; field_simp; ring
  · intro l _; field_simp; ring
  · intro η _
    have : (1 - (1 - 2 * η)) / 2 = η := by field_simp; ring
    simp only [this]

variable (ν) in
/-- `G(κ, η) = Σ_ξ Φ(ξ + ηι, κ)`, in `ℂ`. -/
def Gs (κ η : F) : ℂ := ((∑ ξ : F, Φc (e (ξ, η) : 𝕂) κ : ℤ) : ℂ)

/-- Step 4: a weight vanishing at `κ = 0` and `η = 1/2` extends the sum to all `κ, η`; by `Φc_L` it is a Källén sum. -/
theorem ext_sum (hF : ringChar F ≠ 2) (V : F → F → ℂ) (h0 : ∀ η, V 0 η = 0) (h1 : ∀ κ, V κ (1 / 2) = 0) :
    ∑ η ∈ univ.erase (1 / 2 : F), ∑ κ ∈ univ.erase (0 : F), V κ η * Gs ν κ η =
      ∑ a : F, ∑ b : F, ∑ κ : F,
        V κ b * (L (κ * a ^ 2) (κ * ν * b ^ 2) * L (κ * a ^ 2) (κ * ν * (b - 1) ^ 2)) := by
  simp only [Gs, Int.cast_sum, Φc_L hF, mul_sum]
  have hin : ∀ η : F, ∑ κ ∈ univ.erase (0 : F), ∑ ξ : F,
      V κ η * (L (κ * ξ ^ 2) (κ * ν * η ^ 2) * L (κ * ξ ^ 2) (κ * ν * (η - 1) ^ 2)) =
      ∑ κ : F, ∑ ξ : F, V κ η * (L (κ * ξ ^ 2) (κ * ν * η ^ 2) * L (κ * ξ ^ 2) (κ * ν * (η - 1) ^ 2)) :=
    fun η => sum_erase univ (by simp [h0])
  rw [sum_congr rfl fun η _ => hin η]
  rw [sum_erase univ (f := fun η => ∑ κ : F, ∑ ξ : F,
      V κ η * (L (κ * ξ ^ 2) (κ * ν * η ^ 2) * L (κ * ξ ^ 2) (κ * ν * (η - 1) ^ 2))) (by simp only [h1, zero_mul, sum_const_zero])]
  calc _ = ∑ η : F, ∑ a : F, ∑ κ : F,
        V κ η * (L (κ * a ^ 2) (κ * ν * η ^ 2) * L (κ * a ^ 2) (κ * ν * (η - 1) ^ 2)) :=
        sum_congr rfl fun η _ => sum_comm
    _ = _ := sum_comm

end Product

open Product in
theorem sumM₃_reduce (hF : ringChar F ≠ 2) (ψ : MulChar F ℂ) (hψ : ψ ^ 2 = qc F) :
    ((∑ t ∈ (D1 : Finset (F × F × F)), χK (Ag t * Ah t) : ℤ) : ℂ) =
      ((∑ η ∈ univ.erase (1 / 2 : F), ∑ κ ∈ univ.erase (0 : F), ∑ ξ : F, Φc (e (ξ, η) : 𝕂) κ : ℤ) : ℂ) +
        QuarticOctic.U2 ν + QuarticOctic.U4 ψ ν := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hhalf : (1 : F) - 2 * (1 / 2) = 0 := by rw [mul_one_div_cancel h2, sub_self]
  have hZ : ∑ t ∈ (D1 : Finset (F × F × F)), χK (Ag t * Ah t) =
      ∑ l ∈ univ.erase (0 : F), ∑ c1 ∈ univ.erase (0 : F),
        ∑ ξ : F, Φc (e (ξ, (1 - l) / 2) : 𝕂) (-(ν * l) * c1 ^ 4 / 4) := by
    rw [sum_D1]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun c1 hc1 => step_c0 hF (ne_of_mem_erase hc1)
  have hmain : ((∑ t ∈ (D1 : Finset (F × F × F)), χK (Ag t * Ah t) : ℤ) : ℂ) =
      ∑ η ∈ univ.erase (1 / 2 : F), ∑ κ ∈ univ.erase (0 : F), W ν ψ κ (1 - 2 * η) * Gs ν κ η := by
    calc ((∑ t ∈ (D1 : Finset (F × F × F)), χK (Ag t * Ah t) : ℤ) : ℂ)
        = ∑ l ∈ univ.erase (0 : F), ∑ κ ∈ univ.erase (0 : F), W ν ψ κ l * Gs ν κ ((1 - l) / 2) := by
          rw [hZ, Int.cast_sum]
          refine sum_congr rfl fun l hl => ?_
          rw [Int.cast_sum]
          exact step_c1 hF ψ hψ (ne_of_mem_erase hl) (fun κ => Gs ν κ ((1 - l) / 2))
      _ = _ := M3_eta hF (fun l η => ∑ κ ∈ univ.erase (0 : F), W ν ψ κ l * Gs ν κ η)
  have hsplit : ∑ η ∈ univ.erase (1 / 2 : F), ∑ κ ∈ univ.erase (0 : F), W ν ψ κ (1 - 2 * η) * Gs ν κ η =
      ∑ η ∈ univ.erase (1 / 2 : F), ∑ κ ∈ univ.erase (0 : F), Gs ν κ η +
        -(∑ η ∈ univ.erase (1 / 2 : F), ∑ κ ∈ univ.erase (0 : F), (qc F κ * qc F (1 - 2 * η)) * Gs ν κ η) +
        ψ⁻¹ ν * (∑ η ∈ univ.erase (1 / 2 : F), ∑ κ ∈ univ.erase (0 : F), (ψ κ * ψ⁻¹ (1 - 2 * η)) * Gs ν κ η) +
        ψ ν * (∑ η ∈ univ.erase (1 / 2 : F), ∑ κ ∈ univ.erase (0 : F), (ψ⁻¹ κ * ψ (1 - 2 * η)) * Gs ν κ η) := by
    simp only [mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun η _ => sum_congr rfl fun κ _ => ?_
    simp only [W]; ring
  have e2 : ∑ η ∈ univ.erase (1 / 2 : F), ∑ κ ∈ univ.erase (0 : F), (qc F κ * qc F (1 - 2 * η)) * Gs ν κ η =
      ∑ a : F, ∑ b : F, ∑ κ : F, qc F κ * qc F (1 - 2 * b) *
        (L (κ * a ^ 2) (κ * ν * b ^ 2) * L (κ * a ^ 2) (κ * ν * (b - 1) ^ 2)) :=
    ext_sum hF (fun κ η => qc F κ * qc F (1 - 2 * η))
      (fun η => by simp) (fun κ => by rw [hhalf]; simp)
  have e3 : ∑ η ∈ univ.erase (1 / 2 : F), ∑ κ ∈ univ.erase (0 : F), (ψ κ * ψ⁻¹ (1 - 2 * η)) * Gs ν κ η =
      ∑ a : F, ∑ b : F, ∑ κ : F, ψ κ * ψ⁻¹ (1 - 2 * b) *
        (L (κ * a ^ 2) (κ * ν * b ^ 2) * L (κ * a ^ 2) (κ * ν * (b - 1) ^ 2)) :=
    ext_sum hF (fun κ η => ψ κ * ψ⁻¹ (1 - 2 * η))
      (fun η => by simp) (fun κ => by rw [hhalf]; simp)
  have e4 : ∑ η ∈ univ.erase (1 / 2 : F), ∑ κ ∈ univ.erase (0 : F), (ψ⁻¹ κ * ψ (1 - 2 * η)) * Gs ν κ η =
      ∑ a : F, ∑ b : F, ∑ κ : F, ψ⁻¹ κ * ψ (1 - 2 * b) *
        (L (κ * a ^ 2) (κ * ν * b ^ 2) * L (κ * a ^ 2) (κ * ν * (b - 1) ^ 2)) :=
    ext_sum hF (fun κ η => ψ⁻¹ κ * ψ (1 - 2 * η))
      (fun η => by simp) (fun κ => by rw [hhalf]; simp)
  have e1 : ((∑ η ∈ univ.erase (1 / 2 : F), ∑ κ ∈ univ.erase (0 : F), ∑ ξ : F, Φc (e (ξ, η) : 𝕂) κ : ℤ) : ℂ) =
      ∑ η ∈ univ.erase (1 / 2 : F), ∑ κ ∈ univ.erase (0 : F), Gs ν κ η := by
    rw [Int.cast_sum]; exact sum_congr rfl fun η _ => Int.cast_sum _ _
  have hU2 : QuarticOctic.U2 ν = -(∑ a : F, ∑ b : F, ∑ κ : F, qc F κ * qc F (1 - 2 * b) *
      (L (κ * a ^ 2) (κ * ν * b ^ 2) * L (κ * a ^ 2) (κ * ν * (b - 1) ^ 2))) := rfl
  have i1 : (ψ ν)⁻¹ = ψ⁻¹ ν := (MulChar.inv_apply_eq_inv' ψ ν).symm
  have i2 : (ψ⁻¹ ν)⁻¹ = ψ ν := by rw [MulChar.inv_apply_eq_inv', inv_inv]
  have hU4 : QuarticOctic.U4 ψ ν = ψ⁻¹ ν * (∑ a : F, ∑ b : F, ∑ κ : F, ψ κ * ψ⁻¹ (1 - 2 * b) *
      (L (κ * a ^ 2) (κ * ν * b ^ 2) * L (κ * a ^ 2) (κ * ν * (b - 1) ^ 2))) +
      ψ ν * (∑ a : F, ∑ b : F, ∑ κ : F, ψ⁻¹ κ * ψ (1 - 2 * b) *
      (L (κ * a ^ 2) (κ * ν * b ^ 2) * L (κ * a ^ 2) (κ * ν * (b - 1) ^ 2))) := by
    rw [QuarticOctic.U4, Octic.U4c, Octic.U4c, inv_inv, i1, i2]
  rw [hmain, hsplit, e1, hU2, hU4, e2, e3, e4]
  ring

end RH.TwinPrime.QuarticNu

#print axioms RH.TwinPrime.QuarticNu.sumM₃_reduce
