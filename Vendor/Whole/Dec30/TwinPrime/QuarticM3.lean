import Mathlib
import Vendor.Whole.Dec30.TwinPrime.QuarticMain

/-!
# `q ≡ 3 mod 4`: the product sum `M₃ = 4 − 2q`

`Φ(ζ, κ) = χ_K((1 − κζ²)(1 − κ(ζ − ι)²))`.
* **`line_sum`**: on the line `Im ζ = 1/2`, `ζ − ι = σζ`, so `Φ = χ_K(N(1 − κζ²)) = [1 − κζ² ≠ 0]`, and
  `Σ_{κ ≠ 0, ξ} Φ(ξ + ι/2, κ) = q(q − 1) − 1`.
* **`plane_sum`**: `Σ_{κ ≠ 0} Σ_{ζ ∈ K} Φ(ζ, κ) = q² − 3q + 3`. With `m² = κ` and `ζ ↦ mζ`, a shift by `mι/2`, the
  Legendre form `u(u − a²)(u − b²)` with `ab = 1 + κ/4`, `a² + b² = 2 − κ/2` in `𝔽_q`, and linearization `u = ab v`, each
  `κ ≠ −4` gives `−1 + Σ_{v ≠ 0} χ_K(v + v⁻¹ − t_κ)`, `t_κ = (2 − κ/2)/(1 + κ/4)`; summing over `t` uses
  `#{v ≠ 0 : v + v⁻¹ ∈ 𝔽_q} = 2q − 2`.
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

/-- `Φ(ζ, κ) = χ_K((1 − κζ²)(1 − κ(ζ − ι)²))`. -/
def Φc (ζ : 𝕂) (κ : F) : ℤ :=
  χK ((1 - algebraMap F 𝕂 κ * ζ ^ 2) * (1 - algebraMap F 𝕂 κ * (ζ - ι) ^ 2))

theorem χK_e_ne_zero {a b : F} (h : (e (a, b) : 𝕂) ≠ 0) : χK (e (a, b) * σ (e (a, b))) = 1 := by
  rw [N_e]
  apply χK_alg
  intro h0
  apply h
  rw [e_eq_zero_iff]
  have ha : a ^ 2 = -(b ^ 2) := by linear_combination h0
  by_contra hab
  rcases not_and_or.1 hab with ha0 | hb0
  · by_cases hb0 : b = 0
    · subst hb0; simp at ha; exact ha0 ha
    · apply sq_ne_neg_one (a / b); rw [div_pow, ha]; field_simp
  · apply sq_ne_neg_one (a / b); rw [div_pow, ha]; field_simp

/-- **The line `Im ζ = 1/2`.** -/
theorem line_sum : ∑ κ ∈ univ.erase (0 : F), ∑ ξ : F, Φc (e (ξ, 1 / 2)) κ =
    (Fintype.card F : ℤ) * (Fintype.card F - 1) - 1 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_F (F := F)
  have h4 : (4 : F) ≠ 0 := four_ne_zero_F (F := F)
  have hval : ∀ κ ξ : F, κ ≠ 0 → Φc (e (ξ, 1 / 2)) κ = if ξ = 0 ∧ κ = -4 then 0 else 1 := by
    intro κ ξ hκ
    have hx : (1 : 𝕂) - algebraMap F 𝕂 κ * e (ξ, 1 / 2) ^ 2 = e (1 - κ * (ξ ^ 2 - 1 / 4), -(κ * ξ)) := by
      rw [e_sq, alg_mul_e, one_eq_e, e_sub_e]
      congr 1
      refine Prod.ext ?_ ?_
      · simp only; field_simp; ring
      · simp only; field_simp; ring
    have hσ : (e (ξ, 1 / 2) : 𝕂) - ι = σ (e (ξ, 1 / 2)) := by
      rw [σ_e, ι_eq_e, e_sub_e, sub_zero]
      congr 2; field_simp; ring
    have hσx : (1 : 𝕂) - algebraMap F 𝕂 κ * (e (ξ, 1 / 2) - ι) ^ 2 =
        σ (e (1 - κ * (ξ ^ 2 - 1 / 4), -(κ * ξ))) := by
      rw [hσ, ← hx, map_sub, map_one, map_mul, map_pow, σ_alg]
    rw [Φc, hx, hσx]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      rw [show (e (1 - -4 * ((0 : F) ^ 2 - 1 / 4), -(-4 * 0)) : 𝕂) = 0 by
          rw [e_eq_zero_iff]; constructor
          · field_simp; ring
          · ring,
        zero_mul, MulChar.map_zero]
    · apply χK_e_ne_zero
      rw [Ne, e_eq_zero_iff]
      rintro ⟨h1, h0⟩
      have hξ : ξ = 0 := (mul_eq_zero.1 (neg_eq_zero.1 h0)).resolve_left hκ
      apply h; refine ⟨hξ, ?_⟩
      rw [hξ] at h1; field_simp at h1; linear_combination h1
  rw [sum_congr rfl fun κ hκ => sum_congr rfl fun ξ _ => hval κ ξ (ne_of_mem_erase hκ)]
  have hm4 : (-4 : F) ∈ univ.erase (0 : F) := mem_erase.2 ⟨neg_ne_zero.2 h4, mem_univ _⟩
  rw [← sum_erase_add _ _ hm4]
  have hrest : ∀ κ ∈ (univ.erase (0 : F)).erase (-4), ∑ ξ : F, (if ξ = 0 ∧ κ = -4 then (0 : ℤ) else 1) =
      Fintype.card F := by
    intro κ hκ
    rw [sum_congr rfl fun ξ _ => if_neg (fun h => ne_of_mem_erase hκ h.2)]; simp
  rw [sum_congr rfl hrest, sum_const, card_erase_of_mem hm4, card_erase_of_mem (mem_univ _), card_univ]
  have hm : ∑ ξ : F, (if ξ = 0 ∧ (-4 : F) = -4 then (0 : ℤ) else 1) = Fintype.card F - 1 := by
    simp only [and_true]
    rw [← sum_erase_add _ _ (mem_univ (0 : F)), if_pos rfl, add_zero,
      sum_congr rfl fun ξ hξ => if_neg (ne_of_mem_erase hξ), sum_const, card_erase_of_mem (mem_univ _), card_univ,
      nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [hm, nsmul_eq_mul, Nat.cast_sub (by have := Fintype.one_lt_card (α := F); have := card_mod_four (F := F); omega),
    Nat.cast_sub Fintype.card_pos]
  push_cast; ring

/-! ## The plane -/

theorem two_ne_zero_K' : (2 : 𝕂) ≠ 0 := two_ne_zero_K (F := F)

theorem ι_ne_zero : (ι : 𝕂) ≠ 0 := by
  intro h; have := hι1 (F := F); rw [h] at this; simp at this

/-- (7a) `Σ_ζ Φ(ζ, κ) = −1 + Σ_u χ_K(u(u² − (2 − κ/2)u + (1 + κ/4)²))`. -/
theorem plane_u {κ : F} (hκ : κ ≠ 0) :
    ∑ z : 𝕂, Φc z κ = -1 + ∑ u : 𝕂, χK (u * (u ^ 2 + algebraMap F 𝕂 (-(2 - κ / 2)) * u +
      algebraMap F 𝕂 (1 + κ / 4) ^ 2)) := by
  have h2 := two_ne_zero_K' (F := F)
  obtain ⟨m, hm⟩ := isSquare_alg (ν := (-1 : F)) (ringChar_ne_two (F := F)) κ
  have hm0 : m ≠ 0 := by
    rintro rfl; apply hκ; apply alg_inj (ν := (-1 : F)); rw [hm, map_zero]; ring
  set c : 𝕂 := m * ι with hc
  have hc0 : c ≠ 0 := mul_ne_zero hm0 (ι_ne_zero (F := F))
  have hc2 : c ^ 2 = -algebraMap F 𝕂 κ := by rw [hc, mul_pow, hι1, hm]; ring
  -- `ζ ↦ m ζ`
  have hb : Function.Bijective fun z : 𝕂 => m * z :=
    ⟨fun x y h => mul_left_cancel₀ hm0 h, fun y => ⟨y / m, by field_simp⟩⟩
  have step1 : ∑ z : 𝕂, Φc z κ = ∑ y : 𝕂, χK ((1 - y ^ 2) * (1 - (y - c) ^ 2)) := by
    rw [← Fintype.sum_bijective _ hb (fun z => χK ((1 - (m * z) ^ 2) * (1 - (m * z - c) ^ 2)))
      (fun y => χK ((1 - y ^ 2) * (1 - (y - c) ^ 2))) (fun _ => rfl)]
    refine sum_congr rfl fun z _ => ?_
    simp only [Φc]; congr 1; rw [hm, hc]; ring
  -- shift by `c/2`
  have step2 : ∑ y : 𝕂, χK ((1 - y ^ 2) * (1 - (y - c) ^ 2)) =
      ∑ x : 𝕂, χK ((x ^ 2 - (1 - c / 2) ^ 2) * (x ^ 2 - (1 + c / 2) ^ 2)) := by
    rw [← Fintype.sum_equiv (Equiv.addRight (c / 2)) (fun x => χK ((x ^ 2 - (1 - c / 2) ^ 2) * (x ^ 2 - (1 + c / 2) ^ 2)))
      (fun y => χK ((1 - y ^ 2) * (1 - (y - c) ^ 2))) (fun x => ?_)]
    simp only [Equiv.coe_addRight]
    have : x + c / 2 - c = x - c / 2 := by field_simp; ring
    rw [this]; congr 1; ring
  have hab : (1 - c / 2) ^ 2 ≠ (1 + c / 2) ^ 2 := by
    intro h
    have : (2 * 2 * 2 : 𝕂) * c = 0 := by field_simp at h; linear_combination -h
    exact hc0 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero (mul_ne_zero h2 h2) h2))
  rw [step1, step2, quartic_sum (ringChar_K (F := F)), if_neg hab]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  congr 1
  have h4K : (4 : 𝕂) ≠ 0 := by rw [show (4 : 𝕂) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hsum : (1 - c / 2) ^ 2 + (1 + c / 2) ^ 2 = algebraMap F 𝕂 (2 - κ / 2) := by
    rw [map_sub, map_div₀, map_ofNat]
    have e : (1 - c / 2) ^ 2 + (1 + c / 2) ^ 2 = 2 + c ^ 2 / 2 := by field_simp; ring
    rw [e, hc2]; ring
  have hprod : (1 - c / 2) * (1 + c / 2) = algebraMap F 𝕂 (1 + κ / 4) := by
    rw [map_add, map_div₀, map_one, map_ofNat]
    have e : (1 - c / 2) * (1 + c / 2) = 1 - c ^ 2 / 4 := by field_simp; ring
    rw [e, hc2]; ring
  rw [map_neg, ← hsum, ← hprod]; ring

/-- (7b) `κ ∉ {0, −4}`: the Legendre sum is `Σ_{v ≠ 0} χ_K(v + v⁻¹ − t_κ)`. -/
theorem plane_lin {κ : F} (hκ4 : 1 + κ / 4 ≠ 0) :
    ∑ u : 𝕂, χK (u * (u ^ 2 + algebraMap F 𝕂 (-(2 - κ / 2)) * u + algebraMap F 𝕂 (1 + κ / 4) ^ 2)) =
      ∑ v ∈ (univ : Finset 𝕂).erase 0, χK (v + v⁻¹ + algebraMap F 𝕂 (-((2 - κ / 2) / (1 + κ / 4)))) := by
  rw [lin_sum ((map_ne_zero_iff _ (alg_inj (ν := (-1 : F)))).2 hκ4), χK_alg hκ4, one_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [← map_div₀, neg_div]

/-- (7c) `κ = −4`: the Legendre sum is `−1`. -/
theorem plane_m4 :
    ∑ u : 𝕂, χK (u * (u ^ 2 + algebraMap F 𝕂 (-(2 - (-4 : F) / 2)) * u + algebraMap F 𝕂 (1 + (-4 : F) / 4) ^ 2)) =
      -1 := by
  have h4 := four_ne_zero_F (F := F)
  have h2 := two_ne_zero_F (F := F)
  have hK := ringChar_K (F := F)
  have e0 : (1 : F) + (-4 : F) / 4 = 0 := by field_simp; ring
  have e1 : -(2 - (-4 : F) / 2) = -4 := by field_simp; ring
  rw [e0, e1, map_zero]
  have e : ∀ u : 𝕂, χK (u * (u ^ 2 + algebraMap F 𝕂 (-4) * u + 0 ^ 2)) = if u = 0 then 0 else χK (u + algebraMap F 𝕂 (-4)) := by
    intro u; split_ifs with hu
    · simp [hu]
    · rw [show u * (u ^ 2 + algebraMap F 𝕂 (-4) * u + 0 ^ 2) = u ^ 2 * (u + algebraMap F 𝕂 (-4)) by ring,
        map_mul, quadraticChar_sq_one' hu, one_mul]
  rw [sum_congr rfl fun u _ => e u]
  have hall := RH.PlaneJoins.sum_char_affine hK (one_ne_zero (α := 𝕂)) (algebraMap F 𝕂 (-4))
  simp only [one_mul] at hall
  rw [← sum_erase_add _ _ (mem_univ (0 : 𝕂)), zero_add, χK_alg (neg_ne_zero.2 h4)] at hall
  rw [← sum_erase_add _ _ (mem_univ (0 : 𝕂)), if_pos rfl, add_zero,
    sum_congr rfl fun u hu => if_neg (ne_of_mem_erase hu)]
  linarith

/-! ## The sum over `t` -/

theorem sumsq_ne_zero {a b : F} (h : (a, b) ≠ (0, 0)) : a ^ 2 + b ^ 2 ≠ 0 := by
  intro h0
  have ha : a ^ 2 = -(b ^ 2) := by linear_combination h0
  apply h
  by_cases hb0 : b = 0
  · subst hb0; simp at ha; simp [ha]
  · exact absurd (show (a / b) ^ 2 = -1 by rw [div_pow, ha]; field_simp) (sq_ne_neg_one (a / b))

theorem inv_e {a b : F} (h : (a, b) ≠ (0, 0)) :
    (e (a, b) : 𝕂)⁻¹ = e (a / (a ^ 2 + b ^ 2), -b / (a ^ 2 + b ^ 2)) := by
  have hN := sumsq_ne_zero h
  apply inv_eq_of_mul_eq_one_right
  rw [e_mul_e, one_eq_e]; congr 1; refine Prod.ext ?_ ?_ <;> simp only <;> field_simp <;> ring

/-- `S(t) = Σ_{v ≠ 0} χ_K(v + v⁻¹ − t)`. -/
def Ssum (t : F) : ℤ := ∑ v ∈ (univ : Finset 𝕂).erase 0, χK (v + v⁻¹ + algebraMap F 𝕂 (-t))

theorem sum_t_line (p r : F) : ∑ t : F, χK (e (p, r) + algebraMap F 𝕂 (-t)) =
    if r = 0 then (Fintype.card F : ℤ) - 1 else -1 := by
  have e1 : ∀ t : F, χK (e (p, r) + algebraMap F 𝕂 (-t)) = χ ((p - t) ^ 2 + r ^ 2) := by
    intro t; rw [alg_eq_e, show (e (p, r) : 𝕂) + e (-t, 0) = e (p - t, r) by simp [e]; ring, χK_e]
  rw [sum_congr rfl fun t _ => e1 t, ← sum_w_sq r]
  exact Fintype.sum_equiv (Equiv.subLeft p) _ _ (fun t => by simp)

/-- **`Σ_t S(t) = (q − 1)²`.** -/
theorem sum_Ssum : ∑ t : F, Ssum t = ((Fintype.card F : ℤ) - 1) ^ 2 := by
  have hF := ringChar_ne_two (F := F)
  simp only [Ssum]
  rw [sum_comm]
  have hval : ∀ a b : F, (a, b) ≠ (0, 0) → ∑ t : F, χK (e (a, b) + (e (a, b))⁻¹ + algebraMap F 𝕂 (-t)) =
      (Fintype.card F : ℤ) * (if b = 0 ∨ a ^ 2 + b ^ 2 = 1 then 1 else 0) - 1 := by
    intro a b hab
    have hN := sumsq_ne_zero hab
    rw [inv_e hab, show (e (a, b) : 𝕂) + e (a / (a ^ 2 + b ^ 2), -b / (a ^ 2 + b ^ 2)) =
      e (a + a / (a ^ 2 + b ^ 2), b + -b / (a ^ 2 + b ^ 2)) by simp [e]; ring, sum_t_line]
    have hiff : b + -b / (a ^ 2 + b ^ 2) = 0 ↔ b = 0 ∨ a ^ 2 + b ^ 2 = 1 := by
      constructor
      · intro h
        have : b * (a ^ 2 + b ^ 2 - 1) = 0 := by field_simp at h; linear_combination h
        rcases mul_eq_zero.1 this with h' | h'
        · left; exact h'
        · right; linear_combination h'
      · rintro (h | h)
        · rw [h]; ring
        · rw [h]; ring
    by_cases hc : b = 0 ∨ a ^ 2 + b ^ 2 = 1
    · rw [if_pos (hiff.2 hc), if_pos hc]; ring
    · rw [if_neg (mt hiff.1 hc), if_neg hc]; ring
  have hK : ∑ v ∈ (univ : Finset 𝕂).erase 0, ∑ t : F, χK (v + v⁻¹ + algebraMap F 𝕂 (-t)) =
      ∑ a : F, ∑ b : F, (if (a, b) = (0, 0) then 0 else
        (Fintype.card F : ℤ) * (if b = 0 ∨ a ^ 2 + b ^ 2 = 1 then 1 else 0) - 1) := by
    calc ∑ v ∈ (univ : Finset 𝕂).erase 0, ∑ t : F, χK (v + v⁻¹ + algebraMap F 𝕂 (-t))
        = ∑ z : 𝕂, (if z = 0 then 0 else ∑ t : F, χK (z + z⁻¹ + algebraMap F 𝕂 (-t))) := by
          rw [← sum_erase_add _ _ (mem_univ (0 : 𝕂)), if_pos rfl, add_zero]
          exact sum_congr rfl fun v hv => (if_neg (ne_of_mem_erase hv)).symm
      _ = ∑ a : F, ∑ b : F, (if (e (a, b) : 𝕂) = 0 then 0 else
            ∑ t : F, χK (e (a, b) + (e (a, b))⁻¹ + algebraMap F 𝕂 (-t))) := sum_K _
      _ = _ := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          by_cases hab : (a, b) = (0, 0)
          · rw [if_pos hab, if_pos (by rw [e_eq_zero_iff]; simpa using hab)]
          · rw [if_neg hab, if_neg (by rw [e_eq_zero_iff]; simpa using hab), hval a b hab]
  rw [hK]
  have hsplit : ∀ a b : F, (if (a, b) = (0, 0) then (0 : ℤ) else
      (Fintype.card F : ℤ) * (if b = 0 ∨ a ^ 2 + b ^ 2 = 1 then 1 else 0) - 1) =
      (Fintype.card F : ℤ) * ((if b = 0 then 1 else 0) + (if a ^ 2 + b ^ 2 = 1 then 1 else 0) -
        (if a ^ 2 = 1 ∧ b = 0 then 1 else 0)) - 1 - (if (a, b) = (0, 0) then (Fintype.card F : ℤ) - 1 else 0) := by
    intro a b
    by_cases hab : (a, b) = (0, 0)
    · simp only [Prod.mk.injEq] at hab; obtain ⟨rfl, rfl⟩ := hab; simp
    · rw [if_neg hab, if_neg hab, sub_zero]
      by_cases hb : b = 0
      · subst hb; by_cases ha : a ^ 2 = 1 <;> simp [ha]
      · simp [hb]
  simp only [hsplit, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  have c1 : ∑ a : F, ∑ b : F, (if b = 0 then (1 : ℤ) else 0) = Fintype.card F := by simp
  have c2 : ∑ a : F, ∑ b : F, (if a ^ 2 + b ^ 2 = 1 then (1 : ℤ) else 0) = Fintype.card F + 1 := by
    have := RH.PlaneJoins.binCount hF (one_ne_zero (α := F)) (one_ne_zero (α := F)) 1
    simp only [one_mul, mul_one] at this
    rw [this, RH.PlaneJoins.nuQ, if_neg one_ne_zero, χ_neg_one]; ring
  have c3 : ∑ a : F, ∑ b : F, (if a ^ 2 = 1 ∧ b = 0 then (1 : ℤ) else 0) = 2 := by
    have h := RH.PlaneJoins.card_sq_eq hF (one_ne_zero (α := F)) 1
    simp only [one_mul, mul_one, MulChar.map_one] at h
    have h' : ∑ a : F, (if a ^ 2 = 1 then (1 : ℤ) else 0) = 2 := by rw [h]; norm_num
    rw [← h']
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : a ^ 2 = 1 <;> simp [ha]
  have c4 : ∑ a : F, ∑ b : F, (if (a, b) = ((0 : F), (0 : F)) then (Fintype.card F : ℤ) - 1 else 0) =
      Fintype.card F - 1 := by
    rw [← Fintype.sum_prod_type' (fun a b => if (a, b) = ((0 : F), (0 : F)) then (Fintype.card F : ℤ) - 1 else 0)]
    simp
  rw [c1, c2, c3, c4]
  simp [card_univ]; ring

/-! ## The plane, summed -/

/-- **`Σ_{κ ≠ 0} Σ_{ζ ∈ K} Φ(ζ, κ) = q² − 3q + 3`.** -/
theorem plane_sum : ∑ κ ∈ univ.erase (0 : F), ∑ z : 𝕂, Φc z κ =
    (Fintype.card F : ℤ) ^ 2 - 3 * Fintype.card F + 3 := by
  have h2 := two_ne_zero_F (F := F)
  have h4 := four_ne_zero_F (F := F)
  have hK := ringChar_K (F := F)
  rw [sum_congr rfl fun κ hκ => plane_u (ne_of_mem_erase hκ), sum_add_distrib, sum_const, card_erase_of_mem (mem_univ _),
    card_univ]
  have hm4 : (-4 : F) ∈ univ.erase (0 : F) := mem_erase.2 ⟨neg_ne_zero.2 h4, mem_univ _⟩
  rw [← sum_erase_add _ _ hm4, plane_m4]
  have hlin : ∀ κ ∈ (univ.erase (0 : F)).erase (-4),
      ∑ u : 𝕂, χK (u * (u ^ 2 + algebraMap F 𝕂 (-(2 - κ / 2)) * u + algebraMap F 𝕂 (1 + κ / 4) ^ 2)) =
        Ssum ((2 - κ / 2) / (1 + κ / 4)) := by
    intro κ hκ
    have hκ4 : 1 + κ / 4 ≠ 0 := by
      intro h; apply ne_of_mem_erase hκ; field_simp at h; linear_combination h
    rw [plane_lin hκ4, Ssum]
  rw [sum_congr rfl hlin]
  have hreidx : ∑ κ ∈ (univ.erase (0 : F)).erase (-4), Ssum ((2 - κ / 2) / (1 + κ / 4)) =
      ∑ t ∈ (univ.erase (2 : F)).erase (-2), Ssum t := by
    apply Finset.sum_nbij' (fun κ => (2 - κ / 2) / (1 + κ / 4)) (fun t => 4 * (2 - t) / (t + 2))
    · intro κ hκ
      simp only [mem_erase, mem_univ, and_true] at hκ ⊢
      have hκ4 : 1 + κ / 4 ≠ 0 := by intro h; apply hκ.1; field_simp at h; linear_combination h
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [div_eq_iff hκ4] at h; field_simp at h
        have h32 : (2 : F) ^ 5 = 0 := by linear_combination h
        exact h2 (pow_eq_zero_iff (by norm_num) |>.1 h32)
      · rw [div_eq_iff hκ4] at h; field_simp at h
        have h8 : (2 : F) ^ 3 * κ = 0 := by linear_combination -h
        exact hκ.2 ((mul_eq_zero.1 h8).resolve_left (pow_ne_zero 3 h2))
    · intro t ht
      simp only [mem_erase, mem_univ, and_true] at ht ⊢
      have ht2 : t + 2 ≠ 0 := fun h => ht.1 (by linear_combination h)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [div_eq_iff ht2] at h; field_simp at h
        have h4' : (2 : F) ^ 2 = 0 := by linear_combination h
        exact h2 (pow_eq_zero_iff (by norm_num) |>.1 h4')
      · rw [div_eq_zero_iff] at h; rcases h with h | h
        · rcases mul_eq_zero.1 h with h' | h'
          · exact h4 h'
          · exact ht.2 (by linear_combination -h')
        · exact ht2 h
    · intro κ hκ
      simp only [mem_erase, mem_univ, and_true] at hκ
      have hκ4 : 1 + κ / 4 ≠ 0 := by intro h; apply hκ.1; field_simp at h; linear_combination h
      have h4k : 4 + κ ≠ 0 := fun h => hκ.1 (by linear_combination h)
      have hden : (2 - κ / 2) / (1 + κ / 4) + 2 ≠ 0 := by
        rw [show (2 - κ / 2) / (1 + κ / 4) + 2 = 16 / (4 + κ) by field_simp; ring]
        refine div_ne_zero (by rw [show (16 : F) = 4 * 4 by norm_num]; exact mul_ne_zero h4 h4) ?_
        intro h; apply hκ.1; linear_combination h
      rw [div_eq_iff hden]; field_simp; ring
    · intro t ht
      simp only [mem_erase, mem_univ, and_true] at ht
      have ht2 : t + 2 ≠ 0 := fun h => ht.1 (by linear_combination h)
      have hd : 1 + 4 * (2 - t) / (t + 2) / 4 ≠ 0 := by
        rw [show 1 + 4 * (2 - t) / (t + 2) / 4 = 4 / (t + 2) by field_simp; ring]
        exact div_ne_zero h4 ht2
      rw [div_eq_iff hd]; field_simp; ring
    · intro κ _; rfl
  rw [hreidx]
  have h2mem : (2 : F) ∈ univ.erase (-2 : F) := mem_erase.2 ⟨fun h => h4 (by linear_combination h), mem_univ _⟩
  have hfull := sum_Ssum (F := F)
  rw [← sum_erase_add _ _ (mem_univ (-2 : F)), ← sum_erase_add _ _ h2mem] at hfull
  have hS2 : Ssum (2 : F) = -1 := by
    rw [Ssum]
    have := tsum_sub_two hK
    rw [← this]; refine sum_congr rfl fun v _ => ?_; rw [map_neg, map_ofNat]; ring_nf
  have hSm2 : Ssum (-2 : F) = -1 := by
    rw [Ssum]
    have := tsum_add_two hK
    rw [show χK (-1) = 1 by rw [show (-1 : 𝕂) = algebraMap F 𝕂 (-1) by simp]; exact χK_alg (neg_ne_zero.2 one_ne_zero)]
      at this
    rw [show ∑ v ∈ (univ : Finset 𝕂).erase 0, χK (v + v⁻¹ + algebraMap F 𝕂 (-(-2))) =
      ∑ v ∈ (univ : Finset 𝕂).erase 0, χK (v + v⁻¹ + 2) by
        refine sum_congr rfl fun v _ => ?_; rw [neg_neg, map_ofNat], this]
  have hset : (univ.erase (-2 : F)).erase 2 = (univ.erase (2 : F)).erase (-2) := by
    ext x; simp only [mem_erase, mem_univ, and_true]; tauto
  rw [hset, hS2, hSm2] at hfull
  rw [nsmul_eq_mul, Nat.cast_sub Fintype.card_pos]
  push_cast
  linarith

/-! ## `M₃` -/

theorem Φc_reflect (ξ η κ : F) : Φc (e (ξ, 1 - η)) κ = Φc (e (ξ, η)) κ := by
  have h1 : (e (ξ, 1 - η) : 𝕂) = σ (e (ξ, η)) + ι := by rw [σ_e, ι_eq_e]; simp [e]; ring
  simp only [Φc]
  rw [h1, ← χK_σ ((1 - algebraMap F 𝕂 κ * e (ξ, η) ^ 2) * (1 - algebraMap F 𝕂 κ * (e (ξ, η) - ι) ^ 2))]
  congr 1
  simp only [map_mul, map_sub, map_one, map_pow, σ_alg, σ_ι]; ring

/-- Step 1: `Σ_{c₀} χ_K(A_g A_h) = Σ_ξ Φ(ξ + ι(1 − λ)/2, λ c₁⁴/4)`. -/
theorem step_c0 {l c1 : F} (hc1 : c1 ≠ 0) :
    ∑ c0 : F, χK (Ag (l, c0, c1) * Ah (l, c0, c1)) = ∑ ξ : F, Φc (e (ξ, (1 - l) / 2)) (l * c1 ^ 4 / 4) := by
  have h2 := two_ne_zero_F (F := F)
  have h4 := four_ne_zero_F (F := F)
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
  have hκ : algebraMap F 𝕂 l * algebraMap F 𝕂 r ^ 2 = algebraMap F 𝕂 (l * c1 ^ 4 / 4) := by
    rw [← map_pow, ← map_mul]; congr 1; simp only [hr]; field_simp; ring
  simp only [Ag, Ah, Φc, eg, eh, mul_pow, ← mul_assoc, hκ]

/-- Step 2: the sum over `c₁ ≠ 0` becomes a sum over `κ ≠ 0` with weight `1 + χ(κ)χ(λ)`. -/
theorem step_c1 {l : F} (hl : l ≠ 0) (R : F → ℤ) :
    ∑ c1 ∈ univ.erase (0 : F), R (l * c1 ^ 4 / 4) = ∑ κ ∈ univ.erase (0 : F), (1 + χ κ * χ l) * R κ := by
  have h4 := four_ne_zero_F (F := F)
  have h2 := two_ne_zero_F (F := F)
  rw [four_pow (fun x => R (l * x / 4))]
  apply Finset.sum_nbij' (fun u => l * u / 4) (fun κ => 4 * κ / l)
  · intro u hu; simp only [mem_erase, mem_univ, and_true] at hu ⊢
    exact div_ne_zero (mul_ne_zero hl hu) h4
  · intro κ hκ; simp only [mem_erase, mem_univ, and_true] at hκ ⊢
    exact div_ne_zero (mul_ne_zero h4 hκ) hl
  · intro u _; field_simp
  · intro κ _; field_simp
  · intro u hu
    have hu0 := ne_of_mem_erase hu
    have : χ (l * u / 4) * χ l = χ u := by
      rw [← map_mul, show l * u / 4 * l = u * (l / 2) ^ 2 by field_simp; ring, map_mul,
        quadraticChar_sq_one' (div_ne_zero hl (two_ne_zero_F (F := F))), mul_one]
    rw [this]

/-- Step 3: `λ = 1 − 2η`. -/
theorem M3_eta : ∑ l ∈ univ.erase (0 : F), ∑ κ ∈ univ.erase (0 : F),
      (1 + χ κ * χ l) * ∑ ξ : F, Φc (e (ξ, (1 - l) / 2)) κ =
    ∑ η ∈ univ.erase (1 / 2 : F), ∑ κ ∈ univ.erase (0 : F), (1 + χ κ * χ (1 - 2 * η)) * ∑ ξ : F, Φc (e (ξ, η)) κ := by
  have h2 := two_ne_zero_F (F := F)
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

/-- Step 4: the twisted half vanishes, by `η ↦ 1 − η`. -/
theorem M3_twist : ∑ η ∈ univ.erase (1 / 2 : F), ∑ κ ∈ univ.erase (0 : F),
    χ κ * χ (1 - 2 * η) * ∑ ξ : F, Φc (e (ξ, η)) κ = 0 := by
  have h2 := two_ne_zero_F (F := F)
  set f : F → ℤ := fun η => ∑ κ ∈ univ.erase (0 : F), χ κ * χ (1 - 2 * η) * ∑ ξ : F, Φc (e (ξ, η)) κ with hf
  have hfr : ∀ η : F, f (1 - η) = -f η := by
    intro η
    simp only [hf]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun κ _ => ?_
    have hχ : χ (1 - 2 * (1 - η)) = -χ (1 - 2 * η) := by
      rw [show 1 - 2 * (1 - η) = -1 * (1 - 2 * η) by ring, map_mul, χ_neg_one]; ring
    rw [hχ, sum_congr rfl fun ξ _ => Φc_reflect ξ η κ]; ring
  have h := Finset.sum_nbij' (s := univ.erase (1 / 2 : F)) (t := univ.erase (1 / 2 : F)) (f := f) (g := fun η => -f η)
    (fun η => 1 - η) (fun η => 1 - η)
    (by intro η hη; simp only [mem_erase, mem_univ, and_true] at hη ⊢; intro h; apply hη
        field_simp at h ⊢; linear_combination -h)
    (by intro η hη; simp only [mem_erase, mem_univ, and_true] at hη ⊢; intro h; apply hη
        field_simp at h ⊢; linear_combination -h)
    (by intro η _; ring) (by intro η _; ring)
    (by intro η _; rw [show f η = -f (1 - η) by rw [hfr]; ring])
  rw [sum_neg_distrib] at h
  change ∑ η ∈ univ.erase (1 / 2 : F), f η = 0
  linarith

/-- Step 5: the plane minus the line. -/
theorem M3_plane_line : ∑ η ∈ univ.erase (1 / 2 : F), ∑ κ ∈ univ.erase (0 : F), ∑ ξ : F, Φc (e (ξ, η)) κ =
    ((Fintype.card F : ℤ) ^ 2 - 3 * Fintype.card F + 3) - ((Fintype.card F : ℤ) * (Fintype.card F - 1) - 1) := by
  have hκ : ∀ κ : F, ∑ η ∈ univ.erase (1 / 2 : F), ∑ ξ : F, Φc (e (ξ, η)) κ =
      ∑ z : 𝕂, Φc z κ - ∑ ξ : F, Φc (e (ξ, 1 / 2)) κ := by
    intro κ
    rw [sum_K (fun z => Φc z κ)]
    have hc : ∑ a : F, ∑ b : F, Φc (e (a, b)) κ = ∑ b : F, ∑ a : F, Φc (e (a, b)) κ := Finset.sum_comm
    rw [hc, ← sum_erase_add _ _ (mem_univ (1 / 2 : F))]; ring
  rw [Finset.sum_comm, sum_congr rfl fun κ _ => hκ κ, sum_sub_distrib, plane_sum, line_sum]

/-- **`M₃ = Σ χ_K(A_g A_h) = 4 − 2q`.** -/
theorem sumM₃ : ∑ t ∈ (D1 : Finset (F × F × F)), χK (Ag t * Ah t) = 4 - 2 * Fintype.card F := by
  rw [sum_D1]
  have hl_step : ∀ l ∈ univ.erase (0 : F), ∑ c0 : F, ∑ c1 ∈ univ.erase (0 : F), χK (Ag (l, c0, c1) * Ah (l, c0, c1)) =
      ∑ κ ∈ univ.erase (0 : F), (1 + χ κ * χ l) * ∑ ξ : F, Φc (e (ξ, (1 - l) / 2)) κ := by
    intro l hl
    rw [sum_comm, sum_congr rfl fun c1 hc1 => step_c0 (l := l) (ne_of_mem_erase hc1)]
    exact step_c1 (ne_of_mem_erase hl) (fun κ => ∑ ξ : F, Φc (e (ξ, (1 - l) / 2)) κ)
  rw [sum_congr rfl hl_step, M3_eta]
  simp only [add_mul, one_mul, sum_add_distrib]
  rw [M3_twist, add_zero, M3_plane_line]
  ring

end Three

end RH.TwinPrime.Quartic
