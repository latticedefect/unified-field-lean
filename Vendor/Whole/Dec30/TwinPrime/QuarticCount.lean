import Mathlib
import Vendor.Whole.Dec30.TwinPrime.QuarticM3

/-!
# The degree-4 twin count over `𝔽_q[t]` for `q ≡ 3 mod 4`: `16 · N₂(q, 4) = q (q + 1)² (q − 3)`

Assembly. On the norm pairs `Ψ (λ, c₀, c₁)`, `Ψ₀ (c₀, w)` the discriminants are `𝔽_q*`-multiples of
`A_g, A_h` and of `B_g = w + ι(1/c₀ − c₀)`, `B_h = w + ι(c₀ + 1/c₀)` (**`Δq_Ψ₁`**, …). With
`2 [rootless] = 1 − χ_K(Δ) − [Δ = 0]` (`two_rootless`):

`4 |normPairs| = (|D₁| − M₁ − M₂ + M₃) − Z + (|D₀| − A₁ − A₂ + A₃)`,

`M₁ = 1 − q`, `M₂ = q + 1`, `M₃ = 4 − 2q`, `A₁ = q + 1`, `A₂ = 1 − q`, `A₃ = −q − 1`, and the zero correction
`Z = 2q + 2`: the only discriminant zeros where the other discriminant is not a nonzero square are
`λ = 1, c₀ = ±1`, where `χ_K(A_h) = χ(c₁⁴ + 16)` and `Σ_{c₁ ≠ 0} χ(c₁⁴ + 16) = −2`. So
`4 |normPairs| = (q + 1)²(q − 3)` and, by `four_card_depTwinQ` and `card_twin_quartic`,
**`sixteen_card_twin_quartic`**: `16 · N₂(q, 4) = q (q + 1)² (q − 3)`, i.e. `N₂(q, 4) = ((q + 1)/2)² · N₂(q, 2)`.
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

/-! ## Discriminants on the two families -/

theorem Δq_e (p : F × (F × F)) : (Δq p : 𝕂) = e (-p.1 ^ 2 - 4 * p.2.1, -4 * p.2.2) := by
  simp only [Δq, e, mul_pow, hι1, map_sub, map_neg, map_mul, map_pow, map_ofNat]; ring

theorem Ag_e (t : F × F × F) : (Ag t : 𝕂) =
    e (1 - t.1 * (t.2.1 ^ 2 - (t.2.2 ^ 2 * ((1 - t.1) / 4)) ^ 2), -(t.1 * (2 * t.2.1 * (t.2.2 ^ 2 * ((1 - t.1) / 4))))) := by
  rw [Ag, e_sq, alg_mul_e, one_eq_e, e_sub_e]; congr 1; ext <;> simp only <;> ring

theorem Ah_e (t : F × F × F) : (Ah t : 𝕂) =
    e (1 - t.1 * (t.2.1 ^ 2 - (t.2.2 ^ 2 * (-(1 + t.1) / 4)) ^ 2), -(t.1 * (2 * t.2.1 * (t.2.2 ^ 2 * (-(1 + t.1) / 4))))) := by
  rw [Ah, e_sq, alg_mul_e, one_eq_e, e_sub_e]; congr 1; ext <;> simp only <;> ring

theorem Δq_Ψ₁ {t : F × F × F} (hl : t.1 ≠ 0) (hc : t.2.2 ≠ 0) :
    (Δq (Ψ t).1 : 𝕂) = algebraMap F 𝕂 (-4 / (t.1 * t.2.2 ^ 2)) * Ag t := by
  obtain ⟨l, c0, c1⟩ := t
  simp only at hl hc
  have h2 := two_ne_zero_F (F := F)
  have h4 := four_ne_zero_F (F := F)
  have h16 : (16 : F) ≠ 0 := by rw [show (16 : F) = 4 * 4 by norm_num]; exact mul_ne_zero h4 h4
  rw [Δq_e, Ag_e, alg_mul_e]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp only [Ψ] <;> field_simp <;> ring

theorem Δq_Ψ₂ {t : F × F × F} (hl : t.1 ≠ 0) (hc : t.2.2 ≠ 0) :
    (Δq (Ψ t).2 : 𝕂) = algebraMap F 𝕂 (-4 / (t.1 * t.2.2 ^ 2)) * Ah t := by
  obtain ⟨l, c0, c1⟩ := t
  simp only at hl hc
  have h2 := two_ne_zero_F (F := F)
  have h4 := four_ne_zero_F (F := F)
  have h16 : (16 : F) ≠ 0 := by rw [show (16 : F) = 4 * 4 by norm_num]; exact mul_ne_zero h4 h4
  rw [Δq_e, Ah_e, alg_mul_e]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp only [Ψ] <;> field_simp <;> ring

theorem Δq_Ψ₀₁ (u : F × F) : (Δq (Ψ₀ u).1 : 𝕂) = algebraMap F 𝕂 (-2) * e (u.2, 1 / u.1 - u.1) := by
  have h2 := two_ne_zero_F (F := F)
  rw [Δq_e, alg_mul_e]; congr 1; refine Prod.ext ?_ ?_ <;> simp only [Ψ₀] <;> field_simp <;> ring

theorem Δq_Ψ₀₂ (u : F × F) : (Δq (Ψ₀ u).2 : 𝕂) = algebraMap F 𝕂 (-2) * e (u.2, u.1 + 1 / u.1) := by
  have h2 := two_ne_zero_F (F := F)
  rw [Δq_e, alg_mul_e]; congr 1; refine Prod.ext ?_ ?_ <;> simp only [Ψ₀] <;> field_simp <;> ring

/-! ## The reduction -/

open Classical in
/-- `G(x, y) = (1 − χ_K(x) − [x = 0])(1 − χ_K(y) − [y = 0])`. -/
def Gxy (x y : 𝕂) : ℤ := (1 - χK x - (if x = 0 then 1 else 0)) * (1 - χK y - (if y = 0 then 1 else 0))

theorem Gxy_scale {k : F} (hk : k ≠ 0) (x y : 𝕂) :
    Gxy (algebraMap F 𝕂 k * x) (algebraMap F 𝕂 k * y) = Gxy x y := by
  have hk' : algebraMap F 𝕂 k ≠ 0 := (map_ne_zero_iff _ (alg_inj (ν := (-1 : F)))).2 hk
  simp only [Gxy, map_mul, χK_alg hk, one_mul, mul_eq_zero, hk', false_or]

open Classical in
/-- **`4 |normPairs|` as the sums over the two families.** -/
theorem four_card_normPairs :
    4 * ((normPairs (ν := (-1 : F))).card : ℤ) =
      ∑ t ∈ (D1 : Finset (F × F × F)), Gxy (Ag t) (Ah t) +
        ∑ u ∈ univ.filter (fun u : F × F => u.1 ≠ 0), Gxy (e (u.2, 1 / u.1 - u.1)) (e (u.2, u.1 + 1 / u.1)) := by
  have h2 := two_ne_zero_F (F := F)
  have hcard : 4 * ((normPairs (ν := (-1 : F))).card : ℤ) =
      ∑ pp ∈ univ.filter (fun pp : PP F => TwinEq pp), Gxy (Δq pp.1) (Δq pp.2) := by
    rw [normPairs, card_filter, Nat.cast_sum, mul_sum, ← sum_filter_add_sum_filter_not univ (fun pp : PP F => TwinEq pp)]
    have hz : ∑ pp ∈ univ.filter (fun pp : PP F => ¬ TwinEq pp), 4 * (((if nmQ (-1) pp.2.1 pp.2.2 = bump (nmQ (-1) pp.1.1 pp.1.2) ∧
        Rootless (ν := (-1 : F)) pp.1 ∧ Rootless (ν := (-1 : F)) pp.2 then 1 else 0 : ℕ)) : ℤ) = 0 := by
      refine sum_eq_zero fun pp hpp => ?_
      rw [mem_filter] at hpp
      rw [if_neg (fun h => hpp.2 ((nmQ_bump_iff h2 pp).1 h.1))]; simp
    rw [hz, add_zero]
    refine sum_congr rfl fun pp hpp => ?_
    rw [mem_filter] at hpp
    have htw := (nmQ_bump_iff h2 pp).2 hpp.2
    simp only [Gxy]
    rw [← two_rootless pp.1, ← two_rootless pp.2]
    by_cases r1 : Rootless (ν := (-1 : F)) pp.1 <;> by_cases r2 : Rootless (ν := (-1 : F)) pp.2 <;> simp [htw, r1, r2]
  rw [hcard, sum_V]
  congr 1
  · rw [D1]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_filter] at ht
    rw [Δq_Ψ₁ ht.2.1 ht.2.2, Δq_Ψ₂ ht.2.1 ht.2.2, Gxy_scale (div_ne_zero (neg_ne_zero.2 (four_ne_zero_F (F := F)))
      (mul_ne_zero ht.2.1 (pow_ne_zero 2 ht.2.2)))]
  · refine sum_congr rfl fun u _ => ?_
    rw [Δq_Ψ₀₁, Δq_Ψ₀₂, Gxy_scale (neg_ne_zero.2 h2)]

/-! ## Zero corrections -/

theorem Ag_c0_zero (l c1 : F) : (Ag (l, 0, c1) : 𝕂) = algebraMap F 𝕂 (1 + l * (c1 ^ 2 * ((1 - l) / 4)) ^ 2) := by
  rw [Ag_e, alg_eq_e]; congr 1; ext <;> simp only <;> ring

theorem Ah_c0_zero (l c1 : F) : (Ah (l, 0, c1) : 𝕂) = algebraMap F 𝕂 (1 + l * (c1 ^ 2 * (-(1 + l) / 4)) ^ 2) := by
  rw [Ah_e, alg_eq_e]; congr 1; ext <;> simp only <;> ring

theorem not_both_zero_c0 {l c1 : F} (hl : l ≠ 0) (hc : c1 ≠ 0) :
    ¬ (1 + l * (c1 ^ 2 * ((1 - l) / 4)) ^ 2 = 0 ∧ 1 + l * (c1 ^ 2 * (-(1 + l) / 4)) ^ 2 = 0) := by
  rintro ⟨h1, h2'⟩
  have h4 := four_ne_zero_F (F := F)
  have h4' : (4 : F) * (l * (l * c1 ^ 4)) = 0 := by field_simp at h1 h2'; linear_combination -h1 + h2'
  have := (mul_eq_zero.1 h4').resolve_left h4
  rcases mul_eq_zero.1 this with h | h
  · exact hl h
  · rcases mul_eq_zero.1 h with h' | h'
    · exact hl h'
    · exact hc (pow_eq_zero_iff (by norm_num) |>.1 h')

theorem Ag_zero_iff {t : F × F × F} (hl : t.1 ≠ 0) (hc : t.2.2 ≠ 0) (h0 : t.2.1 ≠ 0) :
    (Ag t : 𝕂) = 0 ↔ t.1 = 1 ∧ t.2.1 ^ 2 = 1 := by
  obtain ⟨l, c0, c1⟩ := t
  simp only at hl hc h0 ⊢
  have h2 := two_ne_zero_F (F := F)
  have h4 := four_ne_zero_F (F := F)
  rw [Ag_e, e_eq_zero_iff]
  constructor
  · rintro ⟨hre, him⟩
    have hm : c1 ^ 2 * ((1 - l) / 4) = 0 := by
      have : l * (2 * c0) * (c1 ^ 2 * ((1 - l) / 4)) = 0 := by linear_combination -him
      rcases mul_eq_zero.1 this with h | h
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' hl
        · exact absurd ((mul_eq_zero.1 h').resolve_left h2) h0
      · exact h
    have hl1 : l = 1 := by
      rcases mul_eq_zero.1 hm with h | h
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) hc
      · field_simp at h; linear_combination -h
    subst hl1
    refine ⟨rfl, ?_⟩
    rw [hm] at hre; linear_combination -hre
  · rintro ⟨rfl, hc0⟩
    constructor
    · rw [hc0]; ring
    · ring

theorem Ah_ne_zero_of_c0 {t : F × F × F} (hl : t.1 ≠ 0) (hc : t.2.2 ≠ 0) (h0 : t.2.1 ≠ 0) : (Ah t : 𝕂) ≠ 0 := by
  obtain ⟨l, c0, c1⟩ := t
  simp only at hl hc h0 ⊢
  have h2 := two_ne_zero_F (F := F)
  have h4 := four_ne_zero_F (F := F)
  rw [Ah_e, Ne, e_eq_zero_iff]
  rintro ⟨hre, him⟩
  have hm : c1 ^ 2 * (-(1 + l) / 4) = 0 := by
    have : l * (2 * c0) * (c1 ^ 2 * (-(1 + l) / 4)) = 0 := by linear_combination -him
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h' | h'
      · exact absurd h' hl
      · exact absurd ((mul_eq_zero.1 h').resolve_left h2) h0
    · exact h
  rw [hm] at hre
  have hl1 : l = -1 := by
    rcases mul_eq_zero.1 hm with h | h
    · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) hc
    · field_simp at h; linear_combination -h
  subst hl1
  apply sq_ne_neg_one c0; linear_combination hre

open Classical in
/-- The pointwise zero correction on the main branch. -/
theorem zero_main {t : F × F × F} (hl : t.1 ≠ 0) (hc : t.2.2 ≠ 0) :
    Gxy (Ag t) (Ah t) = (1 - χK (Ag t)) * (1 - χK (Ah t)) -
      (if t.1 = 1 ∧ t.2.1 ^ 2 = 1 then 1 - χ (t.2.2 ^ 4 + 16) else 0) := by
  obtain ⟨l, c0, c1⟩ := t
  simp only at hl hc ⊢
  by_cases h0 : c0 = 0
  · subst h0
    have hn := not_both_zero_c0 hl hc
    rw [if_neg (by rintro ⟨-, h⟩; simp at h), sub_zero, Gxy, Ag_c0_zero, Ah_c0_zero]
    by_cases ha : 1 + l * (c1 ^ 2 * ((1 - l) / 4)) ^ 2 = 0
    · have hb : 1 + l * (c1 ^ 2 * (-(1 + l) / 4)) ^ 2 ≠ 0 := fun hb => hn ⟨ha, hb⟩
      rw [ha, χK_alg hb, if_neg ((map_ne_zero_iff _ (alg_inj (ν := (-1 : F)))).2 hb)]
      simp
    · rw [χK_alg ha, if_neg ((map_ne_zero_iff _ (alg_inj (ν := (-1 : F)))).2 ha)]
      by_cases hb : 1 + l * (c1 ^ 2 * (-(1 + l) / 4)) ^ 2 = 0
      · rw [hb]; simp
      · rw [χK_alg hb, if_neg ((map_ne_zero_iff _ (alg_inj (ν := (-1 : F)))).2 hb)]; norm_num
  · have hAh := Ah_ne_zero_of_c0 (t := (l, c0, c1)) hl hc h0
    simp only [Gxy, if_neg hAh, sub_zero]
    by_cases hz : l = 1 ∧ c0 ^ 2 = 1
    · have hAg0 : (Ag (l, c0, c1) : 𝕂) = 0 := (Ag_zero_iff (t := (l, c0, c1)) hl hc h0).2 hz
      rw [if_pos hz, if_pos hAg0, hAg0, MulChar.map_zero]
      obtain ⟨rfl, hc0⟩ := hz
      have hAhv : χK (Ah ((1 : F), c0, c1)) = χ (c1 ^ 4 + 16) := by
        rw [Ah_e, χK_e]
        simp only
        have h4 := four_ne_zero_F (F := F)
        rw [show (1 - 1 * (c0 ^ 2 - (c1 ^ 2 * (-(1 + 1) / 4)) ^ 2)) ^ 2 +
            (-(1 * (2 * c0 * (c1 ^ 2 * (-(1 + 1) / 4))))) ^ 2 = (c1 ^ 2 / 4) ^ 2 * (c1 ^ 4 + 16) by
              field_simp; linear_combination (128 * c1 ^ 4 + 256 * (c0 ^ 2 - 1)) * hc0]
        rw [map_mul, quadraticChar_sq_one' (div_ne_zero (pow_ne_zero 2 hc) (four_ne_zero_F (F := F))), one_mul]
      rw [hAhv]; ring
    · rw [if_neg hz, if_neg (fun h => hz ((Ag_zero_iff (t := (l, c0, c1)) hl hc h0).1 h))]; ring

open Classical in
theorem zero_aux (u : F × F) (hu : u.1 ≠ 0) :
    Gxy (e (u.2, 1 / u.1 - u.1)) (e (u.2, u.1 + 1 / u.1)) =
      (1 - χK (e (u.2, 1 / u.1 - u.1))) * (1 - χK (e (u.2, u.1 + 1 / u.1))) := by
  obtain ⟨c0, w⟩ := u
  simp only at hu ⊢
  have hh : (e (w, c0 + 1 / c0) : 𝕂) ≠ 0 := by
    rw [Ne, e_eq_zero_iff]; rintro ⟨-, h⟩
    apply sq_ne_neg_one c0; field_simp at h; linear_combination h
  simp only [Gxy, if_neg hh, sub_zero]
  by_cases hg : (e (w, 1 / c0 - c0) : 𝕂) = 0
  · rw [if_pos hg, hg, MulChar.map_zero]
    rw [e_eq_zero_iff] at hg
    obtain ⟨rfl, ht⟩ := hg
    have hc2 : c0 + 1 / c0 ≠ 0 := by
      intro h; apply sq_ne_neg_one c0; field_simp at h; linear_combination h
    rw [χK_e, show (0 : F) ^ 2 + (c0 + 1 / c0) ^ 2 = (c0 + 1 / c0) ^ 2 by ring, quadraticChar_sq_one' hc2]; ring
  · rw [if_neg hg]; ring

/-! ## The count -/

theorem sum_c1_four : ∑ c1 ∈ univ.erase (0 : F), χ (c1 ^ 4 + 16) = -2 := by
  have hF := ringChar_ne_two (F := F)
  have h16 : (16 : F) ≠ 0 := by
    rw [show (16 : F) = 4 * 4 by norm_num]; exact mul_ne_zero (four_ne_zero_F (F := F)) (four_ne_zero_F (F := F))
  rw [four_pow (fun x => χ (x + 16))]
  simp only [add_mul, one_mul, sum_add_distrib]
  have e1 : ∑ u ∈ univ.erase (0 : F), χ (u + 16) = -1 := by
    have := RH.PlaneJoins.sum_char_affine hF (one_ne_zero (α := F)) 16
    simp only [one_mul] at this
    rw [← sum_erase_add _ _ (mem_univ (0 : F)), zero_add,
      show (16 : F) = 4 ^ 2 by norm_num, quadraticChar_sq_one' (four_ne_zero_F (F := F))] at this
    rw [show (16 : F) = 4 ^ 2 by norm_num]; linarith
  have e2 : ∑ u ∈ univ.erase (0 : F), χ u * χ (u + 16) = -1 := by
    have := jac_mul hF h16
    rw [← sum_erase_add _ _ (mem_univ (0 : F)), zero_mul, MulChar.map_zero, add_zero] at this
    rw [← this]; refine sum_congr rfl fun u _ => by rw [map_mul]
  rw [e1, e2]; norm_num

/-- **`4 |normPairs| = (q + 1)² (q − 3)`.** -/
theorem four_card_normPairs_value :
    4 * ((normPairs (ν := (-1 : F))).card : ℤ) = ((Fintype.card F : ℤ) + 1) ^ 2 * (Fintype.card F - 3) := by
  classical
  rw [four_card_normPairs]
  have hmain : ∑ t ∈ (D1 : Finset (F × F × F)), Gxy (Ag t) (Ah t) =
      ∑ t ∈ (D1 : Finset (F × F × F)), (1 - χK (Ag t)) * (1 - χK (Ah t)) -
        ∑ t ∈ (D1 : Finset (F × F × F)), (if t.1 = 1 ∧ t.2.1 ^ 2 = 1 then 1 - χ (t.2.2 ^ 4 + 16) else 0) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun t ht => ?_
    rw [D1, mem_filter] at ht
    exact zero_main ht.2.1 ht.2.2
  have hexp : ∑ t ∈ (D1 : Finset (F × F × F)), (1 - χK (Ag t)) * (1 - χK (Ah t)) =
      ((D1 : Finset (F × F × F)).card : ℤ) - (1 - Fintype.card F) - (Fintype.card F + 1) + (4 - 2 * Fintype.card F) := by
    rw [← sumM₁, ← sumM₂, ← sumM₃]
    simp only [← sum_sub_distrib, ← sum_add_distrib, card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine sum_congr rfl fun t _ => ?_
    rw [map_mul]; ring
  have hcard : ((D1 : Finset (F × F × F)).card : ℤ) = ((Fintype.card F : ℤ) - 1) ^ 2 * Fintype.card F := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_D1]
    simp only [Nat.cast_one, sum_const, nsmul_eq_mul, mul_one, card_univ, card_erase_zero]
    ring
  have hZ : ∑ t ∈ (D1 : Finset (F × F × F)), (if t.1 = 1 ∧ t.2.1 ^ 2 = 1 then 1 - χ (t.2.2 ^ 4 + 16) else 0) =
      2 * Fintype.card F + 2 := by
    rw [sum_D1]
    rw [← sum_erase_add _ _ (mem_erase.2 ⟨one_ne_zero, mem_univ (1 : F)⟩)]
    rw [sum_eq_zero (fun l hl => sum_eq_zero fun c0 _ => sum_eq_zero fun c1 _ =>
      if_neg (fun h => ne_of_mem_erase hl h.1)), zero_add]
    simp only [true_and]
    rw [sum_comm]
    simp only [sum_ite, sum_const_zero, add_zero, sum_const]
    have hset : (univ.filter fun c0 : F => c0 ^ 2 = 1).card = 2 := by
      have h := RH.PlaneJoins.card_sq_eq (ringChar_ne_two (F := F)) (one_ne_zero (α := F)) 1
      simp only [one_mul, mul_one, MulChar.map_one] at h
      rw [sum_boole] at h
      have h' : ((univ.filter fun c0 : F => c0 ^ 2 = 1).card : ℤ) = 2 := by rw [h]; norm_num
      exact_mod_cast h'
    rw [sum_congr rfl fun c1 _ => by rw [hset]]
    simp only [nsmul_eq_mul]
    rw [← mul_sum, sum_sub_distrib, sum_const, sum_c1_four, nsmul_eq_mul, mul_one, card_erase_zero]
    push_cast; ring
  have hA : ∑ u ∈ univ.filter (fun u : F × F => u.1 ≠ 0),
      Gxy (e (u.2, 1 / u.1 - u.1)) (e (u.2, u.1 + 1 / u.1)) = (Fintype.card F : ℤ) ^ 2 - 2 * Fintype.card F - 3 := by
    rw [sum_congr rfl fun u hu => zero_aux u (mem_filter.1 hu).2]
    have hD0 : ∀ f : F × F → ℤ, ∑ u ∈ univ.filter (fun u : F × F => u.1 ≠ 0), f u =
        ∑ c ∈ univ.erase (0 : F), ∑ w : F, f (c, w) := by
      intro f
      rw [sum_filter, Fintype.sum_prod_type, ← filter_ne' univ (0 : F), sum_filter]
      refine sum_congr rfl fun c _ => ?_
      split_ifs <;> simp [*]
    rw [hD0]
    simp only [χK_e]
    have e1 := sumA₁ (F := F)
    have e2 := sumA₂ (F := F)
    have e3 := sumA₃ (F := F)
    have hexpA : ∀ c w : F, (1 - χ (w ^ 2 + (1 / c - c) ^ 2)) * (1 - χ (w ^ 2 + (c + 1 / c) ^ 2)) =
        1 - χ (w ^ 2 + (1 / c - c) ^ 2) - χ (w ^ 2 + (c + 1 / c) ^ 2) +
          χ ((w ^ 2 + (1 / c - c) ^ 2) * (w ^ 2 + (c + 1 / c) ^ 2)) := by
      intro c w; rw [map_mul]; ring
    simp only [hexpA, sum_add_distrib, sum_sub_distrib, e1, e2, e3, sum_const, card_univ, nsmul_eq_mul, mul_one,
      card_erase_zero]
    ring
  rw [hmain, hexp, hcard, hZ, hA]
  ring

end Three

/-! ## The theorem -/

open Classical in
/-- **The twin count of `𝔽_q[t]` in degree 4, `q ≡ 3 mod 4`**: `16 · N₂(q, 4) = q (q + 1)² (q − 3)`. -/
theorem sixteen_card_twin_quartic (hq : ¬ IsSquare (-1 : F)) :
    16 * ((univ.filter fun t : F × F × F × F => IsTwinPairFq (quarticPoly t)).card : ℤ) =
      Fintype.card F * ((Fintype.card F : ℤ) + 1) ^ 2 * (Fintype.card F - 3) := by
  haveI : Fact (Irreducible (sqPoly (-1 : F))) := ⟨sqPoly_irreducible hq⟩
  have hF := ringChar_ne_two (F := F)
  rw [card_twin_quartic (four_ne_zero_F (F := F))]
  have h1 := four_card_depTwinQ (ν := (-1 : F)) hF
  have h2 := four_card_normPairs_value (F := F)
  have h1' : 4 * ((depTwinQ : Finset (F × F × F)).card : ℤ) = (normPairs (ν := (-1 : F))).card := by exact_mod_cast h1
  calc 16 * ((Fintype.card F : ℤ) * ((depTwinQ : Finset (F × F × F)).card : ℤ))
      = Fintype.card F * (4 * (4 * ((depTwinQ : Finset (F × F × F)).card : ℤ))) := by ring
    _ = _ := by rw [h1', h2]; ring

end RH.TwinPrime.Quartic
