import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.QuadricLines
import Vendor.Whole.Dec30.TwinPrime.QuarticNorm

/-!
# `q ≡ 3 mod 4`: the quadratic character of `K = 𝔽_q(i)`

With `−1` not a square, `K = 𝔽_q[ι]`, `ι² = −1`. Tools for the degree-4 twin count:

* `χK_alg`: every nonzero element of `𝔽_q` is a square in `K`; `χK_σ`: conjugation keeps `χ_K`.
* **`χK_e`, the norm law**: `χ_K(a + bι) = χ(a² + b²)`, from Frobenius `ι^q = −ι` and Euler's criterion on both fields.
* Jacobsthal sums on any finite field of odd characteristic (`jac_mul`, `jac_quad`, `jac_two`), from the tree's
  `RH.PlaneJoins.jacobsthal`, `sum_sq_comp`, `sum_char_affine`.
* **`rootless_iff_disc`**: `g_{s,v}` has no root in `K` iff `χ_K(disc) = −1`.
-/

set_option autoImplicit false

noncomputable section

open Polynomial Finset

namespace RH.TwinPrime.Quartic

/-! ## Jacobsthal sums on a finite field of odd characteristic -/

section Jac

variable {L : Type} [Field L] [Fintype L] [DecidableEq L]

theorem χ_mem (a : L) : quadraticChar L a ∈ ({0, 1, -1} : Set ℤ) := by
  by_cases ha : a = 0
  · simp [ha]
  · rcases quadraticChar_dichotomy ha with h | h <;> simp [h]

theorem χ_neg_one_sq (hL : ringChar L ≠ 2) : quadraticChar L (-1) * quadraticChar L (-1) = 1 := by
  rw [← sq]; exact quadraticChar_sq_one (neg_ne_zero.2 one_ne_zero)

/-- `Σ_s χ(s (s + b)) = −1` for `b ≠ 0`. -/
theorem jac_mul (hL : ringChar L ≠ 2) {b : L} (hb : b ≠ 0) :
    ∑ s : L, quadraticChar L (s * (s + b)) = -1 := by
  have h := RH.PlaneJoins.jacobsthal hL (-b)
  have e : ∀ s : L, quadraticChar L (s * (s + b)) = quadraticChar L (-1) * quadraticChar L (s * (-b - s)) := by
    intro s; rw [← map_mul]; congr 1; ring
  rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.mul_sum, h, ← mul_assoc, χ_neg_one_sq hL,
    RH.PlaneJoins.nuQ, if_neg (neg_ne_zero.2 hb)]
  ring

/-- `Σ_z χ(a z² + b) = −χ(a)` for `a, b ≠ 0`. -/
theorem jac_quad (hL : ringChar L ≠ 2) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ z : L, quadraticChar L (a * z ^ 2 + b) = -quadraticChar L a := by
  rw [RH.PlaneJoins.sum_sq_comp hL ha (fun s => quadraticChar L (s + b))]
  simp only [add_mul, one_mul, Finset.sum_add_distrib]
  have h1 : ∑ s : L, quadraticChar L (s + b) = 0 := by
    have := RH.PlaneJoins.sum_char_affine hL (one_ne_zero (α := L)) b
    simpa using this
  have h2 : ∑ s : L, quadraticChar L (a * s) * quadraticChar L (s + b) =
      quadraticChar L a * ∑ s : L, quadraticChar L (s * (s + b)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_; rw [map_mul, map_mul, mul_assoc]
  rw [h1, h2, jac_mul hL hb]; ring

/-- `Σ_s χ((s − α)(s − β)) = −1` for `α ≠ β`, and `q − 1` for `α = β`. -/
theorem jac_two (hL : ringChar L ≠ 2) (α β : L) :
    ∑ s : L, quadraticChar L ((s - α) * (s - β)) = if α = β then (Fintype.card L : ℤ) - 1 else -1 := by
  have hshift : ∑ s : L, quadraticChar L ((s - α) * (s - β)) = ∑ s : L, quadraticChar L (s * (s + (α - β))) := by
    refine (Fintype.sum_equiv (Equiv.addRight α) (fun s => quadraticChar L (s * (s + (α - β))))
      (fun s => quadraticChar L ((s - α) * (s - β))) (fun s => ?_)).symm
    simp only [Equiv.coe_addRight]; congr 1; ring
  rw [hshift]
  split_ifs with h
  · subst h
    simp only [sub_self, add_zero]
    have hs1 : ∀ s : L, quadraticChar L (s * s) = if s = 0 then 0 else 1 := by
      intro s; split_ifs with hs
      · simp [hs]
      · rw [← sq]; exact quadraticChar_sq_one' hs
    rw [Finset.sum_congr rfl fun s _ => hs1 s, ← Finset.sum_erase_add _ _ (mem_univ (0 : L)), if_pos rfl,
      add_zero, Finset.sum_congr rfl fun s hs => if_neg (ne_of_mem_erase hs), Finset.sum_const,
      Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, nsmul_eq_mul, mul_one,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  · exact jac_mul hL (sub_ne_zero.2 h)

end Jac

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section Three

variable [hirr : Fact (Irreducible (sqPoly (-1 : F)))]

local notation "𝕂" => AdjoinRoot (sqPoly (-1 : F))

theorem hι1 : (ι : 𝕂) ^ 2 = -1 := by rw [hι]; simp

theorem card_mod_four : Fintype.card F % 4 = 3 := by
  have := not_isSquare_ν (ν := (-1 : F))
  rw [FiniteField.isSquare_neg_one_iff] at this; omega

theorem two_ne_zero_F : (2 : F) ≠ 0 := by
  intro h
  apply not_isSquare_ν (ν := (-1 : F))
  exact ⟨1, by linear_combination -h⟩

theorem ringChar_ne_two : ringChar F ≠ 2 := by
  intro h; apply two_ne_zero_F (F := F)
  have := ringChar.Nat.cast_ringChar (R := F); rw [h] at this; exact_mod_cast this

theorem two_ne_zero_K : (2 : 𝕂) ≠ 0 := by
  have := (map_ne_zero_iff _ (alg_inj (ν := (-1 : F)))).2 (two_ne_zero_F (F := F))
  rwa [map_ofNat] at this

theorem ringChar_K : ringChar 𝕂 ≠ 2 := by
  intro h; apply two_ne_zero_K (F := F)
  have := ringChar.Nat.cast_ringChar (R := 𝕂); rw [h] at this; exact_mod_cast this

theorem χK_alg {a : F} (ha : a ≠ 0) : quadraticChar 𝕂 (algebraMap F 𝕂 a) = 1 :=
  (quadraticChar_one_iff_isSquare ((map_ne_zero_iff _ (alg_inj (ν := (-1 : F)))).2 ha)).2
    (isSquare_alg ringChar_ne_two a)

theorem χK_σ (z : 𝕂) : quadraticChar 𝕂 (σ z) = quadraticChar 𝕂 z := by
  by_cases hz : z = 0
  · rw [hz, map_zero]
  have hsz : σ z ≠ 0 := fun h => hz (by rw [← σ_σ z, h, map_zero])
  have hiff : IsSquare (σ z) ↔ IsSquare z :=
    ⟨fun ⟨r, hr⟩ => ⟨σ r, by rw [← map_mul, ← hr, σ_σ]⟩, fun ⟨r, hr⟩ => ⟨σ r, by rw [hr, map_mul]⟩⟩
  by_cases hs : IsSquare z
  · rw [(quadraticChar_one_iff_isSquare hz).2 hs, (quadraticChar_one_iff_isSquare hsz).2 (hiff.2 hs)]
  · rw [quadraticChar_neg_one_iff_not_isSquare.2 hs, quadraticChar_neg_one_iff_not_isSquare.2 (mt hiff.1 hs)]

theorem N_e (ab : F × F) : (e ab : 𝕂) * σ (e ab) = algebraMap F 𝕂 (ab.1 ^ 2 + ab.2 ^ 2) := by
  rw [σ_e]; simp only [e, map_add, map_pow, map_neg]
  linear_combination (-(algebraMap F 𝕂 ab.2) ^ 2) * hι1 (F := F)

/-- **Frobenius is the conjugation**: `(a + bι)^q = a − bι`. -/
theorem frob_e (ab : F × F) : (e ab : 𝕂) ^ Fintype.card F = σ (e ab) := by
  obtain ⟨n, hp, hn⟩ := FiniteField.card F (ringChar F)
  haveI : Fact (ringChar F).Prime := ⟨hp⟩
  haveI : CharP 𝕂 (ringChar F) := charP_of_injective_algebraMap (alg_inj (ν := (-1 : F))) (ringChar F)
  have hadd : ∀ x y : 𝕂, (x + y) ^ Fintype.card F = x ^ Fintype.card F + y ^ Fintype.card F := by
    intro x y; rw [hn]; exact add_pow_char_pow x y (ringChar F) n
  have hm : Fintype.card F = 2 * (Fintype.card F / 2) + 1 := by have := card_mod_four (F := F); omega
  have hodd : Odd (Fintype.card F / 2) := by
    have := card_mod_four (F := F); exact Nat.odd_iff.2 (by omega)
  have hιq : (ι : 𝕂) ^ Fintype.card F = -ι := by
    rw [hm, pow_succ, pow_mul, hι1, hodd.neg_one_pow, neg_one_mul]
  rw [σ_e]; simp only [e]
  rw [hadd, mul_pow, ← map_pow, ← map_pow, FiniteField.pow_card, FiniteField.pow_card, hιq, map_neg]; ring

/-- **The norm law**: `χ_K(a + bι) = χ(a² + b²)`. -/
theorem χK_e (ab : F × F) : quadraticChar 𝕂 (e ab) = quadraticChar F (ab.1 ^ 2 + ab.2 ^ 2) := by
  have hK := quadraticChar_eq_pow_of_char_ne_two' (ringChar_K (F := F)) (e ab)
  have hF' := quadraticChar_eq_pow_of_char_ne_two' (ringChar_ne_two (F := F)) (ab.1 ^ 2 + ab.2 ^ 2)
  set m := Fintype.card F / 2 with hm'
  have hm : Fintype.card F = 2 * m + 1 := by have := card_mod_four (F := F); omega
  have hc : Fintype.card 𝕂 / 2 = (Fintype.card F + 1) * m := by
    rw [card_K, hm, show (2 * m + 1) ^ 2 = 1 + 2 * ((2 * m + 1 + 1) * m) by ring,
      Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
    norm_num
  rw [hc, pow_mul, pow_succ, frob_e, mul_comm, N_e, ← map_pow, ← hF', map_intCast] at hK
  exact Int.cast_injOn_of_ringChar_ne_two (ringChar_K (F := F)) (χ_mem _) (χ_mem _) hK

/-! ## The discriminant -/

/-- The discriminant `(sι)² − 4v` of `g_{s,v}`. -/
def Δq (p : F × (F × F)) : 𝕂 := (algebraMap F 𝕂 p.1 * ι) ^ 2 - 4 * e p.2

/-- **`g_{s,v}` is rootless in `K` iff its discriminant is a non-square.** -/
theorem rootless_iff_disc (p : F × (F × F)) :
    Rootless (ν := (-1 : F)) p ↔ quadraticChar 𝕂 (Δq p) = -1 := by
  rw [quadraticChar_neg_one_iff_not_isSquare]
  have h2 := two_ne_zero_K (F := F)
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
theorem two_rootless (p : F × (F × F)) :
    2 * (if Rootless (ν := (-1 : F)) p then (1 : ℤ) else 0) =
      1 - quadraticChar 𝕂 (Δq p) - (if Δq p = 0 then 1 else 0) := by
  by_cases h0 : (Δq p : 𝕂) = 0
  · have : ¬ Rootless (ν := (-1 : F)) p := by rw [rootless_iff_disc, h0, MulChar.map_zero]; norm_num
    rw [if_neg this, if_pos h0, h0, MulChar.map_zero]; norm_num
  · rw [if_neg h0]
    rcases quadraticChar_dichotomy h0 with h | h
    · have : ¬ Rootless (ν := (-1 : F)) p := by rw [rootless_iff_disc, h]; norm_num
      rw [if_neg this, h]; norm_num
    · rw [if_pos ((rootless_iff_disc p).2 h), h]; norm_num

end Three

end RH.TwinPrime.Quartic
