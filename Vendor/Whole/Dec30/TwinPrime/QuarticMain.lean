import Mathlib
import Vendor.Whole.Dec30.TwinPrime.QuarticSums

/-!
# `q ≡ 3 mod 4`: the single sums of the main branch

On the branch `Ψ (λ, c₀, c₁)` the discriminants are `𝔽_q*`-multiples of
`A_g = 1 − λ (c₀ + ι c₁²(1 − λ)/4)²` and `A_h = 1 − λ (c₀ − ι c₁²(1 + λ)/4)²`.

* **`sum_K1`**: for `λ, μ ≠ 0`, `Σ_{c₀, c₁ ≠ 0} χ_K(1 − λ (c₀ + ι c₁² μ)²) = −q + χ(λ)` (Jacobsthal over `K`, the symmetry
  `y ↦ −y` under conjugation, and `#{c₀ : λ c₀² = 1} = 1 + χ(λ)`).
* **`sumM₁`**: `Σ χ_K(A_g) = 1 − q`; **`sumM₂`**: `Σ χ_K(A_h) = q + 1`.
-/

set_option autoImplicit false

noncomputable section

open Polynomial Finset

namespace RH.TwinPrime.Quartic

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section Three

variable [hirr : Fact (Irreducible (sqPoly (-1 : F)))]

local notation "𝕂" => AdjoinRoot (sqPoly (-1 : F))
local notation "χ" => quadraticChar F
local notation "χK" => quadraticChar 𝕂

/-! ## Coordinates on `K` -/

theorem e_mul_e (a b c d : F) : (e (a, b) : 𝕂) * e (c, d) = e (a * c - b * d, a * d + b * c) := by
  simp only [e, map_add, map_sub, map_mul]; linear_combination (algebraMap F 𝕂 b * algebraMap F 𝕂 d) * hι1 (F := F)

theorem e_sq (a b : F) : (e (a, b) : 𝕂) ^ 2 = e (a ^ 2 - b ^ 2, 2 * a * b) := by
  rw [sq, e_mul_e]; congr 1; ext <;> simp <;> ring

theorem alg_mul_e (r a b : F) : algebraMap F 𝕂 r * e (a, b) = e (r * a, r * b) := by
  simp only [e, map_mul]; ring

theorem one_eq_e : (1 : 𝕂) = e (1, 0) := by simp [e]

theorem alg_eq_e (a : F) : (algebraMap F 𝕂 a) = e (a, 0) := by simp [e]

theorem e_sub_e (a b c d : F) : (e (a, b) : 𝕂) - e (c, d) = e (a - c, b - d) := by
  simp only [e, map_sub]; ring

theorem ι_eq_e : (ι : 𝕂) = e (0, 1) := by simp [e]

theorem e_eq_zero_iff (a b : F) : (e (a, b) : 𝕂) = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have := e_injective (h.trans (show (0 : 𝕂) = e (0, 0) by simp [e]))
    simpa using this
  · rintro ⟨rfl, rfl⟩; simp [e]

/-- Sums over `K` are double sums over `𝔽_q`. -/
theorem sum_K (f : 𝕂 → ℤ) : ∑ z : 𝕂, f z = ∑ a : F, ∑ b : F, f (e (a, b)) := by
  rw [← Fintype.sum_prod_type' (fun a b => f (e (a, b)))]
  exact (Fintype.sum_bijective _ ⟨e_injective, e_surjective⟩ _ _ (fun _ => rfl)).symm

/-- `Σ_{z ∈ K} χ_K(1 − λ z²) = −1` for `λ ≠ 0`. -/
theorem sum_K_jac {l : F} (hl : l ≠ 0) : ∑ z : 𝕂, χK (1 - algebraMap F 𝕂 l * z ^ 2) = -1 := by
  have h := jac_quad (ringChar_K (F := F)) (a := -algebraMap F 𝕂 l) (b := 1)
    (neg_ne_zero.2 ((map_ne_zero_iff _ (alg_inj (ν := (-1 : F)))).2 hl)) one_ne_zero
  rw [← map_neg, χK_alg (neg_ne_zero.2 hl)] at h
  rw [← h]; refine sum_congr rfl fun z _ => ?_; congr 1; rw [map_neg]; ring

/-- `Σ_{c₀} χ_K(1 − λ c₀²) = q − 1 − χ(λ)`. -/
theorem sum_c0 {l : F} (hl : l ≠ 0) :
    ∑ c : F, χK (1 - algebraMap F 𝕂 l * e (c, 0) ^ 2) = (Fintype.card F : ℤ) - 1 - χ l := by
  have hF := ringChar_ne_two (F := F)
  have e1 : ∀ c : F, χK (1 - algebraMap F 𝕂 l * e (c, 0) ^ 2) = 1 - (if l * c ^ 2 = 1 then 1 else 0) := by
    intro c
    rw [← alg_eq_e, ← map_pow, ← map_mul, ← map_one (algebraMap F 𝕂), ← map_sub]
    split_ifs with h
    · rw [h, sub_self, map_zero, MulChar.map_zero]; ring
    · rw [χK_alg (sub_ne_zero.2 (Ne.symm h))]; ring
  rw [sum_congr rfl fun c _ => e1 c, sum_sub_distrib, RH.PlaneJoins.card_sq_eq hF hl 1, mul_one]
  simp [card_univ]; ring

theorem σ_one_sub (l : F) (a b : F) :
    σ ((1 : 𝕂) - algebraMap F 𝕂 l * e (a, b) ^ 2) = 1 - algebraMap F 𝕂 l * e (a, -b) ^ 2 := by
  rw [map_sub, map_one, map_mul, map_pow, σ_alg, σ_e]

/-- **`Σ_{c₀, c₁ ≠ 0} χ_K(1 − λ (c₀ + ι c₁² μ)²) = −q + χ(λ)`** for `λ, μ ≠ 0`. -/
theorem sum_K1 {l μ : F} (hl : l ≠ 0) (hμ : μ ≠ 0) :
    ∑ c0 : F, ∑ c1 ∈ univ.erase (0 : F), χK (1 - algebraMap F 𝕂 l * e (c0, c1 ^ 2 * μ) ^ 2) =
      -(Fintype.card F : ℤ) + χ l := by
  have hF := ringChar_ne_two (F := F)
  set g : F → F → ℤ := fun c0 y => χK (1 - algebraMap F 𝕂 l * e (c0, y) ^ 2) with hg
  have step : ∀ c0 : F, ∑ c1 ∈ univ.erase (0 : F), g c0 (c1 ^ 2 * μ) =
      ∑ y : F, g c0 y + χ μ * ∑ y : F, χ y * g c0 y - g c0 0 := by
    intro c0
    have h := RH.PlaneJoins.sum_sq_comp hF hμ (g c0)
    rw [← sum_erase_add _ _ (mem_univ (0 : F))] at h
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h
    rw [show (fun c1 => g c0 (c1 ^ 2 * μ)) = fun c1 => g c0 (μ * c1 ^ 2) by ext; ring_nf]
    have h2 : ∑ y : F, (1 + χ (μ * y)) * g c0 y = ∑ y : F, g c0 y + χ μ * ∑ y : F, χ y * g c0 y := by
      rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun y _ => ?_; rw [map_mul]; ring
    linarith
  have hodd : ∀ c0 : F, ∑ y : F, χ y * g c0 y = 0 := by
    intro c0
    have h := Fintype.sum_equiv (Equiv.neg F) (fun y => χ y * g c0 y) (fun y => -(χ y * g c0 y))
      (fun y => by
        simp only [Equiv.neg_apply, hg]
        have h1 : χ (-y) = -χ y := by rw [neg_eq_neg_one_mul, map_mul, χ_neg_one]; ring
        have h2 : χK (1 - algebraMap F 𝕂 l * e (c0, -y) ^ 2) = χK (1 - algebraMap F 𝕂 l * e (c0, y) ^ 2) := by
          rw [← σ_one_sub, χK_σ]
        rw [h1, h2]; ring)
    rw [sum_neg_distrib] at h; linarith
  simp only [hg] at step hodd
  rw [sum_congr rfl fun c0 _ => step c0, sum_sub_distrib, sum_add_distrib]
  simp only [hodd, mul_zero, sum_const_zero, add_zero]
  rw [← sum_K (fun z => χK (1 - algebraMap F 𝕂 l * z ^ 2)), sum_K_jac hl, sum_c0 hl]
  ring

/-! ## The main branch -/

/-- `A_g = 1 − λ (c₀ + ι c₁²(1 − λ)/4)²`. -/
def Ag (t : F × F × F) : 𝕂 := 1 - algebraMap F 𝕂 t.1 * e (t.2.1, t.2.2 ^ 2 * ((1 - t.1) / 4)) ^ 2

/-- `A_h = 1 − λ (c₀ − ι c₁²(1 + λ)/4)²`. -/
def Ah (t : F × F × F) : 𝕂 := 1 - algebraMap F 𝕂 t.1 * e (t.2.1, t.2.2 ^ 2 * (-(1 + t.1) / 4)) ^ 2

/-- The domain of `Ψ`. -/
def D1 : Finset (F × F × F) := univ.filter fun t => t.1 ≠ 0 ∧ t.2.2 ≠ 0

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

theorem sum_l_erase (h : F → ℤ) : ∑ l ∈ univ.erase (0 : F), h l = ∑ l : F, h l - h 0 := by
  rw [← sum_erase_add _ _ (mem_univ (0 : F))]; ring

theorem four_ne_zero_F : (4 : F) ≠ 0 := by
  rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero (two_ne_zero_F (F := F)) (two_ne_zero_F (F := F))

theorem sum_l_chi : ∑ l ∈ univ.erase (0 : F), χ l = 0 := by
  rw [sum_l_erase, quadraticChar_sum_zero (ringChar_ne_two (F := F)), MulChar.map_zero]; ring

theorem card_erase_zero : ((univ.erase (0 : F)).card : ℤ) = Fintype.card F - 1 := by
  rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub Fintype.card_pos]; simp

/-- The inner sum at a `λ` where `μ(λ) = 0`. -/
theorem sum_mu_zero {l : F} (hl : l ≠ 0) :
    ∑ c0 : F, ∑ c1 ∈ univ.erase (0 : F), χK (1 - algebraMap F 𝕂 l * e (c0, c1 ^ 2 * 0) ^ 2) =
      ((Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) - 1 - χ l) := by
  simp only [mul_zero, sum_const, nsmul_eq_mul]
  rw [← mul_sum, card_erase_zero, sum_c0 hl]

/-- A sum over `λ ≠ 0` whose terms are `−q + χ(λ)` except at one `λ₀ ≠ 0`. -/
theorem sum_l_except {l0 : F} (hl0 : l0 ≠ 0) (h : F → ℤ) (hh : ∀ l ∈ univ.erase (0 : F), l ≠ l0 →
    h l = -(Fintype.card F : ℤ) + χ l) :
    ∑ l ∈ univ.erase (0 : F), h l = h l0 + (-(Fintype.card F : ℤ) * (Fintype.card F - 2) - χ l0) := by
  have hmem : l0 ∈ univ.erase (0 : F) := mem_erase.2 ⟨hl0, mem_univ _⟩
  rw [← sum_erase_add _ _ hmem, add_comm]
  congr 1
  rw [sum_congr rfl fun l hl => hh l (mem_of_mem_erase hl) (ne_of_mem_erase hl), sum_add_distrib, sum_const,
    card_erase_of_mem hmem, nsmul_eq_mul]
  have hc := sum_l_chi (F := F)
  rw [← sum_erase_add _ _ hmem] at hc
  rw [Nat.cast_sub (by rw [card_erase_of_mem (mem_univ _), card_univ]; have := Fintype.one_lt_card (α := F); omega),
    card_erase_zero]
  push_cast
  linarith

/-- **`M₁ = Σ χ_K(A_g) = 1 − q`.** -/
theorem sumM₁ : ∑ t ∈ (D1 : Finset (F × F × F)), χK (Ag t) = 1 - Fintype.card F := by
  rw [sum_D1]
  simp only [Ag]
  rw [sum_l_except (one_ne_zero) _ (fun l hl hl1 => sum_K1 (ne_of_mem_erase hl)
    (div_ne_zero (sub_ne_zero.2 (Ne.symm hl1)) (four_ne_zero_F (F := F))))]
  simp only [sub_self, zero_div]
  rw [sum_mu_zero one_ne_zero, MulChar.map_one]
  ring

/-- **`M₂ = Σ χ_K(A_h) = q + 1`.** -/
theorem sumM₂ : ∑ t ∈ (D1 : Finset (F × F × F)), χK (Ah t) = Fintype.card F + 1 := by
  have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  rw [sum_D1]
  simp only [Ah]
  rw [sum_l_except hm1 _ (fun l hl hl1 => sum_K1 (ne_of_mem_erase hl)
    (div_ne_zero (neg_ne_zero.2 (fun h => hl1 (by linear_combination h))) (four_ne_zero_F (F := F))))]
  simp only [add_neg_cancel, neg_zero, zero_div]
  rw [sum_mu_zero hm1, χ_neg_one]
  ring

end Three

end RH.TwinPrime.Quartic
