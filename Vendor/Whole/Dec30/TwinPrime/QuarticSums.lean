import Mathlib
import Vendor.Whole.Dec30.TwinPrime.QuarticParam

/-!
# `q ≡ 3 mod 4`: the character sums of the degree-4 count

General tools on a finite field `L` of odd characteristic:
* **`lin_sum`** (linearization): `Σ_u χ(u(u² + βu + α²)) = χ(α) Σ_{v ≠ 0} χ(v + v⁻¹ + β/α)`, by `u = αv`;
* **`quartic_sum`**: `Σ_x χ((x² − A)(x² − B)) = [A = B](q − 1) − [A ≠ B] + Σ_u χ(u(u − A)(u − B))`;
* the sums over `v + v⁻¹` (`tsum_sub_two`, `tsum_add_two`, `card_T_two`).

On `𝔽_q`, `q ≡ 3 mod 4`: **`four_pow`**, `Σ_{c ≠ 0} H(c⁴) = Σ_{u ≠ 0} (1 + χ(u)) H(u)`; and the sums of the branch
`Ψ₀`: `A₁ = q + 1`, `A₂ = 1 − q`, `A₃ = −q − 1` (**`sumA₁`**, **`sumA₂`**, **`sumA₃`**).
-/

set_option autoImplicit false

noncomputable section

open Polynomial Finset

namespace RH.TwinPrime.Quartic

section Gen

variable {L : Type} [Field L] [Fintype L] [DecidableEq L]

local notation "χL" => quadraticChar L

/-- **Linearization**: `Σ_u χ(u(u² + βu + α²)) = χ(α) Σ_{v ≠ 0} χ(v + v⁻¹ + β/α)`. -/
theorem lin_sum {α : L} (hα : α ≠ 0) (β : L) :
    ∑ u : L, χL (u * (u ^ 2 + β * u + α ^ 2)) = χL α * ∑ v ∈ univ.erase (0 : L), χL (v + v⁻¹ + β / α) := by
  have hb : Function.Bijective fun v : L => α * v :=
    ⟨fun x y h => mul_left_cancel₀ hα h, fun y => ⟨y / α, by field_simp⟩⟩
  rw [← Fintype.sum_bijective _ hb (fun v => χL (α * v * ((α * v) ^ 2 + β * (α * v) + α ^ 2)))
    (fun u => χL (u * (u ^ 2 + β * u + α ^ 2))) (fun _ => rfl)]
  rw [← Finset.sum_erase_add _ _ (mem_univ (0 : L)), mul_zero, zero_mul, MulChar.map_zero, add_zero, mul_sum]
  refine sum_congr rfl fun v hv => ?_
  have hv0 : v ≠ 0 := ne_of_mem_erase hv
  have e : α * v * ((α * v) ^ 2 + β * (α * v) + α ^ 2) = α * (α * v) ^ 2 * (v + v⁻¹ + β / α) := by
    field_simp; ring
  rw [e, map_mul, map_mul, quadraticChar_sq_one' (mul_ne_zero hα hv0), mul_one]

/-- `Σ_x χ((x² − A)(x² − B)) = (q − 1 or −1) + Σ_u χ(u(u − A)(u − B))`. -/
theorem quartic_sum (hL : ringChar L ≠ 2) (A B : L) :
    ∑ x : L, χL ((x ^ 2 - A) * (x ^ 2 - B)) =
      (if A = B then (Fintype.card L : ℤ) - 1 else -1) + ∑ u : L, χL (u * ((u - A) * (u - B))) := by
  have h := RH.PlaneJoins.sum_sq_comp hL (one_ne_zero (α := L)) (fun s => χL ((s - A) * (s - B)))
  simp only [one_mul] at h
  rw [h]
  simp only [add_mul, one_mul, sum_add_distrib]
  rw [jac_two hL A B]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  simp only [map_mul]

/-- `#{v ≠ 0 : v + v⁻¹ = 2} = 1`. -/
theorem T_eq_two_iff {v : L} (hv : v ≠ 0) : v + v⁻¹ = 2 ↔ v = 1 := by
  constructor
  · intro h
    have : (v - 1) ^ 2 = 0 := by field_simp at h; linear_combination h
    exact sub_eq_zero.1 (pow_eq_zero_iff (by norm_num) |>.1 this)
  · rintro rfl; norm_num

theorem T_eq_neg_two_iff {v : L} (hv : v ≠ 0) : v + v⁻¹ = -2 ↔ v = -1 := by
  constructor
  · intro h
    have : (v + 1) ^ 2 = 0 := by field_simp at h; linear_combination h
    exact eq_neg_of_add_eq_zero_left (pow_eq_zero_iff (by norm_num) |>.1 this)
  · rintro rfl; norm_num

/-- `Σ_{v ≠ 0} χ(v + v⁻¹ − 2) = −1`. -/
theorem tsum_sub_two (hL : ringChar L ≠ 2) : ∑ v ∈ univ.erase (0 : L), χL (v + v⁻¹ - 2) = -1 := by
  have e : ∀ v ∈ univ.erase (0 : L), χL (v + v⁻¹ - 2) = if v = 1 then 0 else χL v := by
    intro v hv
    have hv0 := ne_of_mem_erase hv
    split_ifs with h1
    · subst h1; norm_num
    · have : v + v⁻¹ - 2 = (v - 1) ^ 2 * v⁻¹ := by field_simp; ring
      rw [this, map_mul, quadraticChar_sq_one' (sub_ne_zero.2 h1), one_mul]
      have hinv : χL v⁻¹ * χL v = 1 := by rw [← map_mul, inv_mul_cancel₀ hv0, MulChar.map_one]
      rcases quadraticChar_dichotomy hv0 with h | h <;> rw [h] at hinv ⊢ <;> linarith
  rw [sum_congr rfl e, ← sum_erase_add _ _ (mem_erase.2 ⟨one_ne_zero, mem_univ (1 : L)⟩), if_pos rfl, add_zero]
  have hsum : ∑ v ∈ univ.erase (0 : L), χL v = 0 := by
    rw [← quadraticChar_sum_zero hL, ← sum_erase_add _ _ (mem_univ (0 : L)), MulChar.map_zero, add_zero]
  rw [← sum_erase_add _ _ (mem_erase.2 ⟨one_ne_zero, mem_univ (1 : L)⟩), MulChar.map_one] at hsum
  rw [sum_congr rfl fun v hv => if_neg (ne_of_mem_erase hv)]
  linarith

/-- `Σ_{v ≠ 0} χ(v + v⁻¹ + 2) = −χ(−1)`. -/
theorem tsum_add_two (hL : ringChar L ≠ 2) : ∑ v ∈ univ.erase (0 : L), χL (v + v⁻¹ + 2) = -χL (-1) := by
  have h2 : (2 : L) ≠ 0 := Ring.two_ne_zero hL
  have hm1 : (-1 : L) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hm1mem : (-1 : L) ∈ univ.erase (0 : L) := mem_erase.2 ⟨hm1, mem_univ _⟩
  have e : ∀ v ∈ univ.erase (0 : L), χL (v + v⁻¹ + 2) = if v = -1 then 0 else χL v := by
    intro v hv
    have hv0 := ne_of_mem_erase hv
    split_ifs with h1
    · subst h1; norm_num
    · have : v + v⁻¹ + 2 = (v + 1) ^ 2 * v⁻¹ := by field_simp; ring
      have h1' : v + 1 ≠ 0 := fun h => h1 (eq_neg_of_add_eq_zero_left h)
      rw [this, map_mul, quadraticChar_sq_one' h1', one_mul]
      have hinv : χL v⁻¹ * χL v = 1 := by rw [← map_mul, inv_mul_cancel₀ hv0, MulChar.map_one]
      rcases quadraticChar_dichotomy hv0 with h | h <;> rw [h] at hinv ⊢ <;> linarith
  rw [sum_congr rfl e, ← sum_erase_add _ _ hm1mem, if_pos rfl, add_zero]
  have hsum : ∑ v ∈ univ.erase (0 : L), χL v = 0 := by
    rw [← quadraticChar_sum_zero hL, ← sum_erase_add _ _ (mem_univ (0 : L)), MulChar.map_zero, add_zero]
  rw [← sum_erase_add _ _ hm1mem] at hsum
  rw [sum_congr rfl fun v hv => if_neg (ne_of_mem_erase hv)]
  linarith

/-- `Σ_{v ≠ 0} (q[v + v⁻¹ = c] − 1)`, the Jacobsthal sum `jac_two` along `v + v⁻¹`, is `1` for `c = ±2`. -/
theorem tsum_jac (hL : ringChar L ≠ 2) {c : L} (hc : c = 2 ∨ c = -2) :
    ∑ v ∈ univ.erase (0 : L), (if v + v⁻¹ = c then (Fintype.card L : ℤ) - 1 else -1) = 1 := by
  have h2 : (2 : L) ≠ 0 := Ring.two_ne_zero hL
  set v0 : L := if c = 2 then 1 else -1 with hv0def
  have hv0 : v0 ≠ 0 := by rw [hv0def]; split_ifs <;> simp
  have key : ∀ v ∈ univ.erase (0 : L), (v + v⁻¹ = c ↔ v = v0) := by
    intro v hv
    have hvz := ne_of_mem_erase hv
    rcases hc with rfl | rfl
    · rw [hv0def, if_pos rfl]; exact T_eq_two_iff hvz
    · have : (-2 : L) ≠ 2 := fun h => by
        have h4 : (2 : L) * 2 = 0 := by linear_combination -h
        exact h2 ((mul_eq_zero.1 h4).elim id id)
      rw [hv0def, if_neg this]; exact T_eq_neg_two_iff hvz
  rw [sum_congr rfl fun v hv => by rw [if_congr (key v hv) rfl rfl]]
  rw [← sum_erase_add _ _ (mem_erase.2 ⟨hv0, mem_univ v0⟩), if_pos rfl,
    sum_congr rfl fun v hv => if_neg (ne_of_mem_erase hv), sum_const, card_erase_of_mem (mem_erase.2 ⟨hv0, mem_univ v0⟩),
    card_erase_of_mem (mem_univ _), card_univ]
  simp only [nsmul_eq_mul, mul_neg, mul_one]
  rw [Nat.cast_sub (by have := Fintype.one_lt_card (α := L); omega), Nat.cast_sub Fintype.card_pos]
  push_cast; ring

end Gen

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section Three

variable [hirr : Fact (Irreducible (sqPoly (-1 : F)))]

local notation "𝕂" => AdjoinRoot (sqPoly (-1 : F))
local notation "χ" => quadraticChar F

theorem χ_neg_one : χ (-1) = -1 :=
  quadraticChar_neg_one_iff_not_isSquare.2 (not_isSquare_ν (ν := (-1 : F)))

theorem sq_ne_neg_one (c : F) : c ^ 2 ≠ -1 := fun h => not_isSquare_ν (ν := (-1 : F)) ⟨c, by rw [← h, sq]⟩

/-- **Fourth powers**, `q ≡ 3 mod 4`: `Σ_{c ≠ 0} H(c⁴) = Σ_{u ≠ 0} (1 + χ(u)) H(u)`. -/
theorem four_pow (H : F → ℤ) :
    ∑ c ∈ univ.erase (0 : F), H (c ^ 4) = ∑ u ∈ univ.erase (0 : F), (1 + χ u) * H u := by
  have hF := ringChar_ne_two (F := F)
  have hodd : ∑ y : F, χ y * H (y ^ 2) = 0 := by
    have h := Fintype.sum_equiv (Equiv.neg F) (fun y => χ y * H (y ^ 2)) (fun y => -(χ y * H (y ^ 2)))
      (fun y => by
        simp only [Equiv.neg_apply, neg_sq]
        rw [show -y = -1 * y by ring, map_mul, χ_neg_one]; ring)
    rw [sum_neg_distrib] at h
    linarith
  have hall : ∑ c : F, H (c ^ 4) = ∑ u : F, (1 + χ u) * H u := by
    have h1 := RH.PlaneJoins.sum_sq_comp hF (one_ne_zero (α := F)) (fun y => H (y ^ 2))
    have h2 := RH.PlaneJoins.sum_sq_comp hF (one_ne_zero (α := F)) H
    simp only [one_mul] at h1 h2
    rw [show (fun c : F => H (c ^ 4)) = fun c => H ((c ^ 2) ^ 2) by ext c; ring_nf, h1]
    rw [show ∑ y : F, (1 + χ y) * H (y ^ 2) = ∑ y : F, H (y ^ 2) by
      simp only [add_mul, one_mul, sum_add_distrib, hodd, add_zero], h2]
  rw [← sum_erase_add _ _ (mem_univ (0 : F)), ← sum_erase_add _ _ (mem_univ (0 : F))] at hall
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, MulChar.map_zero, add_zero, one_mul] at hall
  linarith

/-! ## The branch `Ψ₀` -/

/-- `Σ_w χ(w² + t²) = q[t = 0] − 1`. -/
theorem sum_w_sq (t : F) : ∑ w : F, χ (w ^ 2 + t ^ 2) = if t = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  have hF := ringChar_ne_two (F := F)
  split_ifs with ht
  · subst ht
    have := jac_two hF (0 : F) 0
    rw [if_pos rfl] at this
    simp only [sub_zero] at this
    rw [← this]; refine sum_congr rfl fun w _ => ?_; congr 1; ring
  · have := jac_quad hF (one_ne_zero (α := F)) (pow_ne_zero 2 ht)
    simpa using this

/-- `A₁ = Σ_{c₀ ≠ 0, w} χ(w² + (1/c₀ − c₀)²) = q + 1`. -/
theorem sumA₁ : ∑ c ∈ univ.erase (0 : F), ∑ w : F, χ (w ^ 2 + (1 / c - c) ^ 2) = Fintype.card F + 1 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_F (F := F)
  simp only [sum_w_sq]
  have hset : (univ.erase (0 : F)).filter (fun c => 1 / c - c = 0) = {1, -1} := by
    ext c
    simp only [mem_filter, mem_erase, mem_univ, and_true, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hc, h⟩
      have : (c - 1) * (c + 1) = 0 := by field_simp at h; linear_combination -h
      rcases mul_eq_zero.1 this with h' | h'
      · left; exact sub_eq_zero.1 h'
      · right; exact eq_neg_of_add_eq_zero_left h'
    · rintro (rfl | rfl) <;> refine ⟨by norm_num, by norm_num⟩
  have hne : (1 : F) ≠ -1 := fun h => h2 (by linear_combination h)
  rw [sum_ite, hset, sum_const, sum_const, card_pair hne, filter_not, hset]
  rw [card_sdiff_of_subset (by intro c hc; simp only [mem_insert, mem_singleton] at hc; rcases hc with rfl | rfl <;>
      simp [hne.symm, show (-1 : F) ≠ 0 from neg_ne_zero.2 one_ne_zero]), card_pair hne,
    card_erase_of_mem (mem_univ _), card_univ]
  simp only [nsmul_eq_mul]
  rw [Nat.cast_sub (by have := Fintype.one_lt_card (α := F); have := card_mod_four (F := F); omega),
    Nat.cast_sub Fintype.card_pos]
  push_cast; ring

/-- `A₂ = Σ_{c₀ ≠ 0, w} χ(w² + (c₀ + 1/c₀)²) = 1 − q`. -/
theorem sumA₂ : ∑ c ∈ univ.erase (0 : F), ∑ w : F, χ (w ^ 2 + (c + 1 / c) ^ 2) = 1 - Fintype.card F := by
  simp only [sum_w_sq]
  rw [sum_congr rfl fun c hc => if_neg (fun h => by
    have hc0 := ne_of_mem_erase hc
    apply sq_ne_neg_one c
    field_simp at h; linear_combination h)]
  rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
    Nat.cast_sub Fintype.card_pos]
  push_cast; ring

/-- `W(s) = Σ_{v ≠ 0} χ(v + v⁻¹ + s)`. -/
def Wsum (s : F) : ℤ := ∑ v ∈ univ.erase (0 : F), χ (v + v⁻¹ + s)

/-- `Σ_{s ≠ ±2} (χ(s + 2) + χ(s − 2)) W(s) = 0`. -/
theorem sum_s_W : ∑ s ∈ (univ.erase (2 : F)).erase (-2), (χ (s + 2) + χ (s - 2)) * Wsum s = 0 := by
  have hF := ringChar_ne_two (F := F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero_F (F := F)
  have hne : (-2 : F) ≠ 2 := fun h => by
    have h4 : (2 : F) * 2 = 0 := by linear_combination -h
    exact h2 ((mul_eq_zero.1 h4).elim id id)
  simp only [Wsum, mul_sum]
  rw [sum_comm]
  have inner : ∀ v : F, ∑ s ∈ (univ.erase (2 : F)).erase (-2), (χ (s + 2) + χ (s - 2)) * χ (v + v⁻¹ + s) =
      (if v + v⁻¹ = 2 then (Fintype.card F : ℤ) - 1 else -1) + (if v + v⁻¹ = -2 then (Fintype.card F : ℤ) - 1 else -1)
        - χ (v + v⁻¹ + 2) + χ (v + v⁻¹ - 2) := by
    intro v
    set T := v + v⁻¹
    have hall : ∑ s : F, (χ (s + 2) + χ (s - 2)) * χ (T + s) =
        (if T = 2 then (Fintype.card F : ℤ) - 1 else -1) + (if T = -2 then (Fintype.card F : ℤ) - 1 else -1) := by
      have j1 := jac_two hF (-2 : F) (-T)
      have j2 := jac_two hF (2 : F) (-T)
      rw [if_congr (show (-2 : F) = -T ↔ T = 2 from ⟨fun h => by linear_combination h, fun h => by rw [h]⟩) rfl rfl] at j1
      rw [if_congr (show (2 : F) = -T ↔ T = -2 from ⟨fun h => by linear_combination h, fun h => by rw [h]; ring⟩) rfl rfl] at j2
      rw [← j1, ← j2, ← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      rw [add_mul, ← map_mul, ← map_mul]
      congr 2 <;> ring
    rw [← sum_erase_add _ _ (mem_univ (2 : F)), ← sum_erase_add _ _ (mem_erase.2 ⟨hne, mem_univ (-2 : F)⟩)] at hall
    have e2 : (χ ((2 : F) + 2) + χ ((2 : F) - 2)) * χ (T + 2) = χ (T + 2) := by
      rw [sub_self, MulChar.map_zero, add_zero, show (2 : F) + 2 = 2 ^ 2 by ring,
        quadraticChar_sq_one' h2, one_mul]
    have em2 : (χ ((-2 : F) + 2) + χ ((-2 : F) - 2)) * χ (T + -2) = -χ (T - 2) := by
      rw [show (-2 : F) + 2 = 0 by ring, MulChar.map_zero, zero_add, show (-2 : F) - 2 = -1 * 2 ^ 2 by ring,
        map_mul, χ_neg_one, quadraticChar_sq_one' h2, ← sub_eq_add_neg]; ring
    rw [em2, e2] at hall
    linarith
  rw [sum_congr rfl fun v _ => inner v, sum_add_distrib, sum_sub_distrib, sum_add_distrib,
    tsum_jac hF (Or.inl rfl), tsum_jac hF (Or.inr rfl), tsum_add_two hF, tsum_sub_two hF, χ_neg_one]
  norm_num

/-- `Σ_{D ≠ 0} (1 + χ D) χ(1 − D) W(2(1 + D)/(1 − D)) = 0`. -/
theorem sum_D_W :
    ∑ D ∈ univ.erase (0 : F), (1 + χ D) * (χ (1 - D) * Wsum (2 * (1 + D) / (1 - D))) = 0 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_F (F := F)
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have h1mem : (1 : F) ∈ univ.erase (0 : F) := mem_erase.2 ⟨one_ne_zero, mem_univ _⟩
  rw [← sum_erase_add _ _ h1mem, sub_self, MulChar.map_zero, zero_mul, mul_zero, add_zero, ← sum_s_W (F := F)]
  apply Finset.sum_nbij' (fun D => 2 * (1 + D) / (1 - D)) (fun s => (s - 2) / (s + 2))
  · intro D hD
    simp only [mem_erase, mem_univ, and_true] at hD ⊢
    have hD1 : 1 - D ≠ 0 := sub_ne_zero.2 (Ne.symm hD.1)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [div_eq_iff hD1] at h
      apply h4; linear_combination h
    · rw [div_eq_iff hD1] at h
      have h' : (4 : F) * D = 0 := by linear_combination h
      exact hD.2 ((mul_eq_zero.1 h').resolve_left h4)
  · intro s hs
    simp only [mem_erase, mem_univ, and_true] at hs ⊢
    have hs2 : s + 2 ≠ 0 := fun h => hs.1 (by linear_combination h)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [div_eq_iff hs2] at h; apply h4; linear_combination -h
    · rw [div_eq_zero_iff] at h; rcases h with h | h
      · exact hs.2 (by linear_combination h)
      · exact hs2 h
  · intro D hD
    simp only [mem_erase, mem_univ, and_true] at hD
    have hD1 : 1 - D ≠ 0 := sub_ne_zero.2 (Ne.symm hD.1)
    have hden : 2 * (1 + D) / (1 - D) + 2 ≠ 0 := by
      rw [show 2 * (1 + D) / (1 - D) + 2 = 4 / (1 - D) by field_simp; ring]
      exact div_ne_zero h4 hD1
    have hsp : 2 * (1 + D) / (1 - D) + 2 = 4 / (1 - D) := by field_simp; ring
    have hsm : 2 * (1 + D) / (1 - D) - 2 = 4 * D / (1 - D) := by field_simp; ring
    rw [hsm, hsp]; field_simp
  · intro s hs
    simp only [mem_erase, mem_univ, and_true] at hs
    have hs2 : s + 2 ≠ 0 := fun h => hs.1 (by linear_combination h)
    have hp : 1 + (s - 2) / (s + 2) = 2 * s / (s + 2) := by field_simp; ring
    have hm : 1 - (s - 2) / (s + 2) = 4 / (s + 2) := by field_simp; ring
    rw [hp, hm]; field_simp; ring
  · intro D hD
    simp only [mem_erase, mem_univ, and_true] at hD
    have hD1 : 1 - D ≠ 0 := sub_ne_zero.2 (Ne.symm hD.1)
    set s := 2 * (1 + D) / (1 - D) with hs
    have hsp : s + 2 = 4 / (1 - D) := by rw [hs]; field_simp; ring
    have hsm : s - 2 = 4 * D / (1 - D) := by rw [hs]; field_simp; ring
    have hsq : ∀ x : F, x ≠ 0 → χ (x ^ 2) = 1 := fun x hx => quadraticChar_sq_one' hx
    have h4 : χ (4 : F) = 1 := by rw [show (4 : F) = 2 ^ 2 by norm_num]; exact hsq 2 h2
    have hinv : χ (1 - D)⁻¹ = χ (1 - D) := by
      have : (1 - D)⁻¹ = (1 - D) * ((1 - D)⁻¹) ^ 2 := by field_simp
      rw [this, map_mul, hsq _ (inv_ne_zero hD1), mul_one]
    rw [hsp, hsm, div_eq_mul_inv, div_eq_mul_inv, map_mul, map_mul, map_mul, h4, hinv]
    ring

/-- **`A₃ = Σ_{c₀ ≠ 0, w} χ((w² + (1/c₀ − c₀)²)(w² + (c₀ + 1/c₀)²)) = −q − 1`.** -/
theorem sumA₃ : ∑ c ∈ univ.erase (0 : F), ∑ w : F, χ ((w ^ 2 + (1 / c - c) ^ 2) * (w ^ 2 + (c + 1 / c) ^ 2)) =
    -(Fintype.card F : ℤ) - 1 := by
  have hF := ringChar_ne_two (F := F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero_F (F := F)
  have per : ∀ c ∈ univ.erase (0 : F), ∑ w : F, χ ((w ^ 2 + (1 / c - c) ^ 2) * (w ^ 2 + (c + 1 / c) ^ 2)) =
      -1 - (if c ^ 2 = 1 then 1 else 0) + χ (1 - c ^ 4) * Wsum (2 * (1 + c ^ 4) / (1 - c ^ 4)) := by
    intro c hc
    have hc0 := ne_of_mem_erase hc
    set t := 1 / c - c
    set t' := c + 1 / c
    have hq := quartic_sum hF (-t ^ 2) (-t' ^ 2)
    have hdiff : -t ^ 2 ≠ -t' ^ 2 := by
      intro h
      have h4c : (2 * 2 : F) * c ^ 2 = 0 := by simp only [t, t'] at h; field_simp at h; linear_combination h
      rcases mul_eq_zero.1 h4c with h' | h'
      · exact h2 ((mul_eq_zero.1 h').elim id id)
      · exact hc0 (pow_eq_zero_iff (by norm_num) |>.1 h')
    rw [if_neg hdiff] at hq
    rw [show (fun w : F => χ ((w ^ 2 + t ^ 2) * (w ^ 2 + t' ^ 2))) =
      fun w => χ ((w ^ 2 - -t ^ 2) * (w ^ 2 - -t' ^ 2)) by ext w; ring_nf, hq]
    have hu : ∀ u : F, u * ((u - -t ^ 2) * (u - -t' ^ 2)) = u * (u ^ 2 + (t ^ 2 + t' ^ 2) * u + (t * t') ^ 2) := by
      intro u; ring
    simp only [hu]
    have htt : t * t' = (1 - c ^ 4) / c ^ 2 := by simp only [t, t']; field_simp; ring
    by_cases hc1 : c ^ 2 = 1
    · rw [if_pos hc1]
      have ht0 : t = 0 := by simp only [t]; field_simp; linear_combination -hc1
      have h4 : c ^ 4 = 1 := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc1]; ring
      rw [h4, sub_self, MulChar.map_zero, zero_mul, add_zero, ht0]
      have ht' : t' ^ 2 ≠ 0 := by
        intro h
        have : t' = 0 := pow_eq_zero_iff (by norm_num) |>.1 h
        simp only [t'] at this; apply sq_ne_neg_one c; field_simp at this; linear_combination this
      have hsum : ∑ u : F, χ (u * (u ^ 2 + (0 ^ 2 + t' ^ 2) * u + (0 * t') ^ 2)) = -1 := by
        have e : ∀ u : F, χ (u * (u ^ 2 + (0 ^ 2 + t' ^ 2) * u + (0 * t') ^ 2)) =
            (if u = 0 then 0 else χ (u + t' ^ 2)) := by
          intro u; split_ifs with hu0
          · simp [hu0]
          · rw [show u * (u ^ 2 + (0 ^ 2 + t' ^ 2) * u + (0 * t') ^ 2) = u ^ 2 * (u + t' ^ 2) by ring,
              map_mul, quadraticChar_sq_one' hu0, one_mul]
        rw [sum_congr rfl fun u _ => e u, sum_ite, sum_const_zero, zero_add]
        have hall := RH.PlaneJoins.sum_char_affine hF (one_ne_zero (α := F)) (t' ^ 2)
        simp only [one_mul] at hall
        rw [← sum_filter_add_sum_filter_not univ (fun u : F => u = 0)] at hall
        rw [filter_eq' univ (0 : F), if_pos (mem_univ _), sum_singleton, zero_add,
          quadraticChar_sq_one' (fun h => ht' (by rw [h]; norm_num))] at hall
        linarith
      rw [hsum]; ring
    · rw [if_neg hc1, sub_zero]
      have ht0 : t ≠ 0 := by
        simp only [t]; intro h; apply hc1; field_simp at h; linear_combination -h
      have ht'0 : t' ≠ 0 := by
        simp only [t']; intro h; apply sq_ne_neg_one c; field_simp at h; linear_combination h
      rw [lin_sum (mul_ne_zero ht0 ht'0), htt]
      have hc4 : 1 - c ^ 4 ≠ 0 := by
        intro h; apply hc1
        have : (c ^ 2 - 1) * (c ^ 2 + 1) = 0 := by linear_combination -h
        rcases mul_eq_zero.1 this with h' | h'
        · exact sub_eq_zero.1 h'
        · exact absurd (eq_neg_of_add_eq_zero_left h') (sq_ne_neg_one c)
      have hχ : χ ((1 - c ^ 4) / c ^ 2) = χ (1 - c ^ 4) := by
        rw [div_eq_mul_inv, map_mul, show (c ^ 2)⁻¹ = (c⁻¹) ^ 2 by rw [inv_pow],
          quadraticChar_sq_one' (inv_ne_zero hc0), mul_one]
      have hs : (t ^ 2 + t' ^ 2) / ((1 - c ^ 4) / c ^ 2) = 2 * (1 + c ^ 4) / (1 - c ^ 4) := by
        simp only [t, t']; field_simp; ring
      rw [hχ, hs, Wsum]
  rw [sum_congr rfl per, sum_add_distrib, sum_sub_distrib]
  have hX : ∑ c ∈ univ.erase (0 : F), χ (1 - c ^ 4) * Wsum (2 * (1 + c ^ 4) / (1 - c ^ 4)) = 0 := by
    rw [four_pow (fun D => χ (1 - D) * Wsum (2 * (1 + D) / (1 - D)))]
    exact sum_D_W
  have hcount : ∑ c ∈ univ.erase (0 : F), (if c ^ 2 = 1 then (1 : ℤ) else 0) = 2 := by
    rw [sum_boole]
    have hne : (1 : F) ≠ -1 := fun h => h2 (by linear_combination h)
    have hset : (univ.erase (0 : F)).filter (fun c => c ^ 2 = 1) = {1, -1} := by
      ext c
      simp only [mem_filter, mem_erase, mem_univ, and_true, mem_insert, mem_singleton]
      constructor
      · rintro ⟨-, h⟩
        have : (c - 1) * (c + 1) = 0 := by linear_combination h
        rcases mul_eq_zero.1 this with h' | h'
        · left; exact sub_eq_zero.1 h'
        · right; exact eq_neg_of_add_eq_zero_left h'
      · rintro (rfl | rfl) <;> exact ⟨by norm_num, by norm_num⟩
    rw [hset, card_pair hne]; norm_num
  rw [hX, hcount, sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
    Nat.cast_sub Fintype.card_pos]
  push_cast; ring

end Three

end RH.TwinPrime.Quartic
