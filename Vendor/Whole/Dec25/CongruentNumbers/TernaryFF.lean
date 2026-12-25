import Mathlib

/-!
# Zeros of binary and ternary quadratic forms over `𝔽_p`

For `p` an odd prime and `χ` the quadratic character of `𝔽_p`:

* `sum_quadraticChar_sq_add`: `Σ_s χ(s² + e) = −1` for `e ≠ 0` (from Mathlib's Jacobi sum `J(χ, χ⁻¹) = −χ(−1)`).
* **`card_binary_zero`**: `αs² + βst + γt²` (not identically `0`) has `p + (p − 1) χ(β² − 4αγ)` zeros in `𝔽_p²`.
* `card_binary_eq`: `as² + bt² = k` has `p − χ(−ab)` solutions for `a, b, k ≠ 0`.
* **`card_ternary_zero`**: a nondegenerate diagonal ternary form `ax² + by² + cz²` has `p²` zeros in `𝔽_p³`.
* **`card_ternary_plane_zero`**: and `p + (p − 1) χ(−abc Q(w))` of them in the plane `B(·, w) = 0`, for `w ≠ 0`
  (`B(v, w) = a v₁w₁ + b v₂w₂ + c v₃w₃`, half the polar form).
-/

set_option autoImplicit false

namespace RH.CongruentNumber

open Finset

variable {p : ℕ} [Fact p.Prime]

local notation "χ" => quadraticChar (ZMod p)

theorem ringChar_ne_two (hp : p ≠ 2) : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp

/-- `#{x : x² = m} = χ(m) + 1`. -/
theorem card_sq_eq' (hp : p ≠ 2) (m : ZMod p) :
    ((univ.filter fun x : ZMod p => x ^ 2 = m).card : ℤ) = χ m + 1 := by
  rw [← quadraticChar_card_sqrts (ringChar_ne_two hp) m]
  congr 2
  ext x; simp

/-- `#{x : a x² = m} = 1 + χ(a m)` for `a ≠ 0`. -/
theorem card_mul_sq_eq (hp : p ≠ 2) {a : ZMod p} (ha : a ≠ 0) (m : ZMod p) :
    ((univ.filter fun x : ZMod p => a * x ^ 2 = m).card : ℤ) = 1 + χ (a * m) := by
  have e : (univ.filter fun x : ZMod p => a * x ^ 2 = m) = univ.filter fun x : ZMod p => x ^ 2 = a⁻¹ * m := by
    ext x; simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h; rw [← h]; field_simp
    · intro h; rw [h]; field_simp
  rw [e, card_sq_eq' hp, add_comm]
  congr 1
  rw [show χ (a * m) = χ (a ^ 2) * χ (a⁻¹ * m) by
    rw [← map_mul]; congr 1; rw [sq, mul_assoc, mul_inv_cancel_left₀ ha], quadraticChar_sq_one' ha, one_mul]

/-- `Σ_x χ(x) χ(1 − x) = −χ(−1)`. -/
theorem sum_quadraticChar_mul_one_sub (hp : p ≠ 2) : ∑ x : ZMod p, χ x * χ (1 - x) = -χ (-1) := by
  have h := jacobiSum_nontrivial_inv (quadraticChar_ne_one (ringChar_ne_two hp))
  rw [(quadraticChar_isQuadratic (ZMod p)).inv, jacobiSum] at h
  exact h

/-- **`Σ_s χ(s² + e) = −1` for `e ≠ 0`.** -/
theorem sum_quadraticChar_sq_add (hp : p ≠ 2) {e : ZMod p} (he : e ≠ 0) : ∑ s : ZMod p, χ (s ^ 2 + e) = -1 := by
  -- group by `y = s²`
  have h1 : ∑ s : ZMod p, χ (s ^ 2 + e) = ∑ y : ZMod p, ((univ.filter fun s : ZMod p => s ^ 2 = y).card : ℤ) * χ (y + e) := by
    rw [← Finset.sum_fiberwise univ (fun s : ZMod p => s ^ 2) (fun s => χ (s ^ 2 + e))]
    refine sum_congr rfl fun y _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => χ (y + e)) (fun s hs => by rw [(mem_filter.1 hs).2]), sum_const,
      nsmul_eq_mul]
  rw [h1]
  simp_rw [card_sq_eq' hp, add_mul, one_mul, sum_add_distrib]
  have h2 : ∑ y : ZMod p, χ (y + e) = 0 := by
    rw [show (∑ y : ZMod p, χ (y + e)) = ∑ y : ZMod p, χ y from
      Fintype.sum_equiv (Equiv.addRight e) _ _ (fun y => rfl)]
    exact quadraticChar_sum_zero (ringChar_ne_two hp)
  rw [h2, add_zero]
  -- `Σ_y χ(y) χ(y + e) = −1`, by `y = −e u`
  have h3 : ∑ y : ZMod p, χ y * χ (y + e) = ∑ u : ZMod p, χ (-e * u) * χ (-e * u + e) :=
    (Fintype.sum_equiv (Equiv.mulLeft₀ (-e) (neg_ne_zero.2 he)) _ _ (fun u => rfl)).symm
  rw [h3]
  have h4 : ∀ u : ZMod p, χ (-e * u) * χ (-e * u + e) = χ (-1) * (χ u * χ (1 - u)) := by
    intro u
    rw [← map_mul, ← map_mul, ← map_mul, show -e * u * (-e * u + e) = e ^ 2 * (-1 * (u * (1 - u))) by ring,
      map_mul, quadraticChar_sq_one' he, one_mul]
  simp_rw [h4]
  rw [← mul_sum, sum_quadraticChar_mul_one_sub hp]
  have : χ (-1) * χ (-1) = 1 := by
    rw [← map_mul, show (-1 : ZMod p) * -1 = 1 by ring, map_one]
  linarith

/-- `as² + bt² = k` has `p − χ(−ab)` solutions for `a, b, k ≠ 0`. -/
theorem card_binary_eq (hp : p ≠ 2) {a b k : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (hk : k ≠ 0) :
    ((univ.filter fun v : ZMod p × ZMod p => a * v.1 ^ 2 + b * v.2 ^ 2 = k).card : ℤ) = p - χ (-a * b) := by
  rw [card_filter, Fintype.sum_prod_type]
  push_cast
  have h1 : ∀ s : ZMod p, (∑ t : ZMod p, if a * s ^ 2 + b * t ^ 2 = k then (1 : ℤ) else 0) = 1 + χ (b * (k - a * s ^ 2)) := by
    intro s
    rw [← card_mul_sq_eq hp hb (k - a * s ^ 2), card_filter]
    push_cast
    refine sum_congr rfl fun t _ => ?_
    congr 1
    apply propext
    constructor <;> intro h <;> linear_combination h
  simp_rw [h1, sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  -- `Σ_s χ(b(k − a s²)) = −χ(−ab)`
  have h2 : ∀ s : ZMod p, χ (b * (k - a * s ^ 2)) = χ (-a * b) * χ (s ^ 2 + (-k / a)) := by
    intro s
    rw [← map_mul]
    congr 1
    field_simp
    ring
  simp_rw [h2]
  rw [← mul_sum, sum_quadraticChar_sq_add hp (by simp [ha, hk])]
  ring

/-- `Σ_t χ(t²) = p − 1`. -/
theorem sum_quadraticChar_sq : ∑ t : ZMod p, χ (t ^ 2) = (p : ℤ) - 1 := by
  have h : ∀ t : ZMod p, χ (t ^ 2) = if t = 0 then 0 else 1 := by
    intro t; split_ifs with ht
    · rw [ht]; simp
    · exact quadraticChar_sq_one' ht
  simp_rw [h]
  rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one, filter_ne' univ (0 : ZMod p),
    card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  have : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  push_cast [this]
  ring

theorem four_ne_zero' (hp : p ≠ 2) : (4 : ZMod p) ≠ 0 := by
  intro h
  have : ((4 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have h2 : p ∣ 2 ^ 2 := by simpa using this
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 ((Fact.out : p.Prime).dvd_of_dvd_pow h2))

theorem two_ne_zero' (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h; apply four_ne_zero' hp; rw [show (4 : ZMod p) = 2 * 2 by norm_num, h, zero_mul]

/-- `#{(u, t) : u² = Δ t²} = p + (p − 1) χ(Δ)`. -/
theorem card_sq_eq_mul_sq (hp : p ≠ 2) (Δ : ZMod p) :
    ((univ.filter fun v : ZMod p × ZMod p => v.1 ^ 2 = Δ * v.2 ^ 2).card : ℤ) = p + (p - 1) * χ Δ := by
  rw [card_filter, Fintype.sum_prod_type, sum_comm]
  push_cast
  have h1 : ∀ t : ZMod p, (∑ u : ZMod p, if u ^ 2 = Δ * t ^ 2 then (1 : ℤ) else 0) = χ (Δ * t ^ 2) + 1 := by
    intro t; rw [← card_sq_eq' hp, card_filter]; push_cast; rfl
  simp_rw [h1, map_mul, sum_add_distrib, ← mul_sum, sum_quadraticChar_sq, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, mul_one]
  ring

/-- Zeros of `αs² + βst + γt²` with `α ≠ 0`. -/
theorem card_binary_zero_of_ne (hp : p ≠ 2) {α β γ : ZMod p} (hα : α ≠ 0) :
    ((univ.filter fun v : ZMod p × ZMod p => α * v.1 ^ 2 + β * v.1 * v.2 + γ * v.2 ^ 2 = 0).card : ℤ) =
      p + (p - 1) * χ (β ^ 2 - 4 * α * γ) := by
  rw [← card_sq_eq_mul_sq hp]
  have h2 := two_ne_zero' hp
  have h4 := four_ne_zero' hp
  have h2α : 2 * α ≠ 0 := mul_ne_zero (two_ne_zero' hp) hα
  have h4α : 4 * α ≠ 0 := mul_ne_zero (four_ne_zero' hp) hα
  congr 1
  apply card_nbij' (fun v => (2 * α * v.1 + β * v.2, v.2)) (fun v => ((v.1 - β * v.2) / (2 * α), v.2))
  · rintro ⟨s, t⟩ hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
    linear_combination 4 * α * hv
  · rintro ⟨u, t⟩ hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
    have key : 4 * α * (α * ((u - β * t) / (2 * α)) ^ 2 + β * ((u - β * t) / (2 * α)) * t + γ * t ^ 2) =
        u ^ 2 - (β ^ 2 - 4 * α * γ) * t ^ 2 := by
      field_simp
      ring
    have : 4 * α * (α * ((u - β * t) / (2 * α)) ^ 2 + β * ((u - β * t) / (2 * α)) * t + γ * t ^ 2) = 0 := by
      rw [key, hv]; ring
    exact (mul_eq_zero.1 this).resolve_left h4α
  · rintro ⟨s, t⟩ _
    simp only [Prod.mk.injEq, and_true]
    field_simp
    ring
  · rintro ⟨u, t⟩ _
    simp only [Prod.mk.injEq, and_true]
    field_simp
    ring

/-- **Zeros of a binary form**: `αs² + βst + γt²`, not identically `0`, has `p + (p − 1) χ(β² − 4αγ)` zeros. -/
theorem card_binary_zero (hp : p ≠ 2) {α β γ : ZMod p} (h : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) :
    ((univ.filter fun v : ZMod p × ZMod p => α * v.1 ^ 2 + β * v.1 * v.2 + γ * v.2 ^ 2 = 0).card : ℤ) =
      p + (p - 1) * χ (β ^ 2 - 4 * α * γ) := by
  by_cases hα : α ≠ 0
  · exact card_binary_zero_of_ne hp hα
  push Not at hα
  by_cases hγ : γ ≠ 0
  · rw [show β ^ 2 - 4 * α * γ = β ^ 2 - 4 * γ * α by ring, ← card_binary_zero_of_ne hp hγ]
    congr 1
    apply card_nbij' Prod.swap Prod.swap
    · rintro ⟨s, t⟩ hv; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Prod.fst_swap,
        Prod.snd_swap] at hv ⊢; linear_combination hv
    · rintro ⟨s, t⟩ hv; simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Prod.fst_swap,
        Prod.snd_swap] at hv ⊢; linear_combination hv
    · intro v _; simp
    · intro v _; simp
  push Not at hγ
  have hβ : β ≠ 0 := by rcases h with h | h | h <;> simp_all
  subst hα hγ
  -- `βst = 0`: the two axes, `2p − 1` points
  have e : (univ.filter fun v : ZMod p × ZMod p => 0 * v.1 ^ 2 + β * v.1 * v.2 + 0 * v.2 ^ 2 = 0) =
      univ.filter fun v : ZMod p × ZMod p => v.1 * v.2 = 0 := by
    ext v; simp [hβ, mul_assoc]
  rw [e, show β ^ 2 - 4 * 0 * 0 = β ^ 2 by ring, quadraticChar_sq_one' hβ, card_filter, Fintype.sum_prod_type]
  push_cast
  have h1 : ∀ s : ZMod p, (∑ t : ZMod p, if s * t = 0 then (1 : ℤ) else 0) = if s = 0 then (p : ℤ) else 1 := by
    intro s
    split_ifs with hs
    · simp [hs, ZMod.card]
    · simp only [mul_eq_zero, hs, false_or]
      rw [sum_ite_eq' univ (0 : ZMod p) (fun _ => (1 : ℤ))]
      simp
  simp_rw [h1]
  rw [sum_ite, sum_const, sum_const, filter_eq' univ (0 : ZMod p), if_pos (mem_univ _), filter_ne' univ (0 : ZMod p),
    card_singleton, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  have : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  simp only [one_smul, nsmul_eq_mul, mul_one]
  push_cast [this]
  ring

theorem one_le_p : 1 ≤ p := (Fact.out : p.Prime).one_lt.le

/-- **A nondegenerate diagonal ternary form has `p²` zeros in `𝔽_p³`.** -/
theorem card_ternary_zero (hp : p ≠ 2) {a b c : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ((univ.filter fun v : ZMod p × ZMod p × ZMod p => a * v.1 ^ 2 + b * v.2.1 ^ 2 + c * v.2.2 ^ 2 = 0).card : ℤ) =
      (p : ℤ) ^ 2 := by
  rw [card_filter, Fintype.sum_prod_type]
  push_cast
  have hx : ∀ x : ZMod p, (∑ v : ZMod p × ZMod p, if a * x ^ 2 + b * v.1 ^ 2 + c * v.2 ^ 2 = 0 then (1 : ℤ) else 0) =
      if x = 0 then (p : ℤ) + (p - 1) * χ (-b * c) else p - χ (-b * c) := by
    intro x
    split_ifs with h0
    · subst h0
      have h := card_binary_zero hp (α := b) (β := 0) (γ := c) (Or.inl hb)
      rw [card_filter] at h
      push_cast at h
      rw [show (0 : ZMod p) ^ 2 - 4 * b * c = 2 ^ 2 * (-b * c) by ring, map_mul,
        quadraticChar_sq_one' (two_ne_zero' hp), one_mul] at h
      rw [← h]
      refine sum_congr rfl fun v _ => ?_
      congr 1
      apply propext
      constructor <;> intro h' <;> linear_combination h'
    · have h := card_binary_eq hp hb hc (k := -(a * x ^ 2)) (by simp [ha, h0])
      rw [card_filter] at h
      push_cast at h
      rw [show -b * c = -(b * c) by ring, ← show -b * c = -(b * c) by ring, ← h]
      refine sum_congr rfl fun v _ => ?_
      congr 1
      apply propext
      constructor <;> intro h' <;> linear_combination h'
  simp_rw [hx]
  rw [sum_ite, sum_const, sum_const, filter_eq' univ (0 : ZMod p), if_pos (mem_univ _), filter_ne' univ (0 : ZMod p),
    card_singleton, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  simp only [one_smul, nsmul_eq_mul]
  push_cast [one_le_p (p := p)]
  ring

/-- Zeros in the plane `B(·, w) = 0`, for `w₁ ≠ 0`. -/
theorem card_plane_zero_fst (hp : p ≠ 2) {a b c : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {w1 w2 w3 : ZMod p} (hw : w1 ≠ 0) :
    ((univ.filter fun v : ZMod p × ZMod p × ZMod p => a * v.1 ^ 2 + b * v.2.1 ^ 2 + c * v.2.2 ^ 2 = 0 ∧
        a * w1 * v.1 + b * w2 * v.2.1 + c * w3 * v.2.2 = 0).card : ℤ) =
      p + (p - 1) * χ (-(a * b * c) * (a * w1 ^ 2 + b * w2 ^ 2 + c * w3 ^ 2)) := by
  have haw : a * w1 ≠ 0 := mul_ne_zero ha hw
  have haw2 : a * w1 ^ 2 ≠ 0 := mul_ne_zero ha (pow_ne_zero 2 hw)
  have hne : b * (b * w2 ^ 2 + a * w1 ^ 2) ≠ 0 ∨ 2 * b * c * w2 * w3 ≠ 0 ∨ c * (c * w3 ^ 2 + a * w1 ^ 2) ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨h1, h2, h3⟩ := h
    have e1 : b * w2 ^ 2 + a * w1 ^ 2 = 0 := (mul_eq_zero.1 h1).resolve_left hb
    have e3 : c * w3 ^ 2 + a * w1 ^ 2 = 0 := (mul_eq_zero.1 h3).resolve_left hc
    have e2 : w2 * w3 = 0 := by
      have : 2 * b * c * (w2 * w3) = 0 := by rw [← h2]; ring
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (mul_ne_zero (two_ne_zero' hp) hb) hc)
    rcases mul_eq_zero.1 e2 with h0 | h0
    · rw [h0] at e1; exact haw2 (by linear_combination e1)
    · rw [h0] at e3; exact haw2 (by linear_combination e3)
  have hΔ : (2 * b * c * w2 * w3) ^ 2 - 4 * (b * (b * w2 ^ 2 + a * w1 ^ 2)) * (c * (c * w3 ^ 2 + a * w1 ^ 2)) =
      (2 * w1) ^ 2 * (-(a * b * c) * (a * w1 ^ 2 + b * w2 ^ 2 + c * w3 ^ 2)) := by ring
  rw [show χ (-(a * b * c) * (a * w1 ^ 2 + b * w2 ^ 2 + c * w3 ^ 2)) =
      χ ((2 * b * c * w2 * w3) ^ 2 - 4 * (b * (b * w2 ^ 2 + a * w1 ^ 2)) * (c * (c * w3 ^ 2 + a * w1 ^ 2))) by
    rw [hΔ, map_mul (quadraticChar (ZMod p)) ((2 * w1) ^ 2), quadraticChar_sq_one' (mul_ne_zero (two_ne_zero' hp) hw),
      one_mul],
    ← card_binary_zero hp hne]
  congr 1
  apply card_nbij' (fun v => (v.2.1, v.2.2)) (fun u => (-(b * w2 * u.1 + c * w3 * u.2) / (a * w1), u.1, u.2))
  · rintro ⟨x, y, z⟩ hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
    obtain ⟨hq, hl⟩ := hv
    linear_combination (a * w1 ^ 2) * hq + (b * w2 * y + c * w3 * z - a * w1 * x) * hl
  · rintro ⟨y, z⟩ hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
    have key : a * w1 ^ 2 * (a * (-(b * w2 * y + c * w3 * z) / (a * w1)) ^ 2 + b * y ^ 2 + c * z ^ 2) =
        b * (b * w2 ^ 2 + a * w1 ^ 2) * y ^ 2 + 2 * b * c * w2 * w3 * y * z + c * (c * w3 ^ 2 + a * w1 ^ 2) * z ^ 2 := by
      field_simp
      ring
    refine ⟨?_, ?_⟩
    · have : a * w1 ^ 2 * (a * (-(b * w2 * y + c * w3 * z) / (a * w1)) ^ 2 + b * y ^ 2 + c * z ^ 2) = 0 := by
        rw [key]; linear_combination hv
      exact (mul_eq_zero.1 this).resolve_left haw2
    · field_simp
      ring
  · rintro ⟨x, y, z⟩ hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv
    simp only [Prod.mk.injEq, and_true]
    field_simp
    linear_combination -hv.2
  · rintro ⟨y, z⟩ _
    rfl

/-- **Zeros of a nondegenerate diagonal ternary form in the plane `B(·, w) = 0`**, `w ≠ 0`: `p + (p − 1) χ(−abc Q(w))`. -/
theorem card_ternary_plane_zero (hp : p ≠ 2) {a b c : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {w1 w2 w3 : ZMod p} (hw : w1 ≠ 0 ∨ w2 ≠ 0 ∨ w3 ≠ 0) :
    ((univ.filter fun v : ZMod p × ZMod p × ZMod p => a * v.1 ^ 2 + b * v.2.1 ^ 2 + c * v.2.2 ^ 2 = 0 ∧
        a * w1 * v.1 + b * w2 * v.2.1 + c * w3 * v.2.2 = 0).card : ℤ) =
      p + (p - 1) * χ (-(a * b * c) * (a * w1 ^ 2 + b * w2 ^ 2 + c * w3 ^ 2)) := by
  rcases hw with h | h | h
  · exact card_plane_zero_fst hp ha hb hc h
  · have e := card_plane_zero_fst hp hb ha hc (w2 := w1) (w3 := w3) h
    rw [show -(b * a * c) * (b * w2 ^ 2 + a * w1 ^ 2 + c * w3 ^ 2) =
      -(a * b * c) * (a * w1 ^ 2 + b * w2 ^ 2 + c * w3 ^ 2) by ring] at e
    rw [← e]
    congr 1
    apply card_nbij' (fun v => (v.2.1, v.1, v.2.2)) (fun v => (v.2.1, v.1, v.2.2))
    · rintro ⟨x, y, z⟩ hv
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
      exact ⟨by linear_combination hv.1, by linear_combination hv.2⟩
    · rintro ⟨x, y, z⟩ hv
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
      exact ⟨by linear_combination hv.1, by linear_combination hv.2⟩
    · intro v _; rfl
    · intro v _; rfl
  · have e := card_plane_zero_fst hp hc hb ha (w1 := w3) (w2 := w2) (w3 := w1) h
    rw [show -(c * b * a) * (c * w3 ^ 2 + b * w2 ^ 2 + a * w1 ^ 2) =
      -(a * b * c) * (a * w1 ^ 2 + b * w2 ^ 2 + c * w3 ^ 2) by ring] at e
    rw [← e]
    congr 1
    apply card_nbij' (fun v => (v.2.2, v.2.1, v.1)) (fun v => (v.2.2, v.2.1, v.1))
    · rintro ⟨x, y, z⟩ hv
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
      exact ⟨by linear_combination hv.1, by linear_combination hv.2⟩
    · rintro ⟨x, y, z⟩ hv
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
      exact ⟨by linear_combination hv.1, by linear_combination hv.2⟩
    · intro v _; rfl
    · intro v _; rfl

end RH.CongruentNumber
