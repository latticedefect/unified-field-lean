import Vendor.Whole.Dec29.WeilFamily.JLine

/-!
# The tower identity in the weights with no cusp form: `Sym⁰`, `Sym²` and every odd `Sym^k`, over every `𝔽_q`

Tom, 2026-12-29: "one on weight-12 Eichler–Shimura from FLT's weight-2 version".

`RH.TowerCancellation.TowerLefschetz p` asks, for `Sym¹⁰`, that the Lefschetz sum
`Σ_{(A, B) ∈ 𝔽_q², 4A³ + 27B² ≠ 0} h₁₀(a_{A,B}, q)` be `(q − 1)(−1 − (αⁿ + βⁿ))`: the Eisenstein class contributes `−1`
and `τ`'s pair contributes `αⁿ + βⁿ`. In the weights `k + 2` with `S_{k+2}(SL₂(ℤ)) = 0` only the Eisenstein class is
left, and the same sum is `−(q − 1)`. The tree checks this in the kernel at `p ≤ 19`, `n = 1`
(`RH.RankinPower.exact_balance`). Here it is proved for every prime power `q = pⁿ`, `p ≥ 5`, in the first cases:

* `towerSumK k p n`: the Lefschetz sum of `Sym^k` over `𝔽_{pⁿ}` (`towerSumK 10 = towerSum`, by `rfl`);
* **`towerSumK_zero`**: `Σ 1 = pⁿ(pⁿ − 1)` (`H²_c` of the `j`-line, weight `2`);
* **`towerSumK_odd`**: `Σ h_k = 0` for every odd `k` (the quadratic twist `(A, B) ↦ (u²A, u³B)` by a non-square `u`
  negates every trace, `RH.WeilFamily.traceOfFrobenius_twist`);
* **`towerSumK_two`**: `Σ h₂ = −(pⁿ − 1)`, the tower identity in weight `4`, with only the Eisenstein `−1`.

The method is the fibre product. Put `G_t(x) = x³ + a x² + b x + c` for `t = (a, b, c)` and `T(t) = Σ_x χ(G_t(x))`. The
shift `x ↦ x + s` writes every monic cubic as a translate of exactly one `x³ + Ax + B`, so
`Σ_t T(t)^m = q Σ_{A,B} S(A, B)^m` with `S(A, B) = Σ_x χ(x³ + Ax + B)` (`sum_cubSum_pow`). For three distinct points
`x, y, z` the values `(G_t(x), G_t(y), G_t(z))` run over `𝔽_q³` once each as `t` does (`sum_eval_three`), so every
character sum over at most three points factors. The singular pairs are the cuspidal cubic `(−3c², 2c³)`
(`RH.WeilFamily.cuspEquiv`), where `S = −χ(3c)` for `c ≠ 0` and `S = 0` at `c = 0` (`charSum_cusp`).
-/

set_option autoImplicit false

noncomputable section

open Finset RH.TowerCancellation RH.LefschetzTau

namespace RH.WeilES

/-! ## `h₂` and `h₄` -/

theorem symTrace_two (a q : ℤ) : symTrace 2 a q = a ^ 2 - q := by
  simp only [symTrace]; ring

theorem symTrace_four (a q : ℤ) : symTrace 4 a q = a ^ 4 - 3 * q * a ^ 2 + q ^ 2 := by
  simp only [symTrace]; ring

section Field

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ## Character sums of one variable -/

theorem chi_mul_self (u : F) : quadraticChar F u * quadraticChar F u = if u = 0 then 0 else 1 := by
  split_ifs with h
  · simp [h]
  · rw [← sq, quadraticChar_sq_one h]

theorem sum_chi_mul_self : ∑ u : F, quadraticChar F u * quadraticChar F u = (Fintype.card F : ℤ) - 1 := by
  simp only [chi_mul_self]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.filter_ne' univ (0 : F), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  push_cast [Nat.cast_sub (Fintype.card_pos (α := F))]
  ring

theorem chi_cube (u : F) :
    quadraticChar F u * quadraticChar F u * quadraticChar F u = quadraticChar F u := by
  rw [chi_mul_self]
  split_ifs with h
  · simp [h]
  · ring

/-! ## The monic cubics and the shift -/

/-- The monic cubic `G_t(x) = x³ + a x² + b x + c` at `t = (a, b, c)`. -/
def cub (t : F × F × F) (x : F) : F := x ^ 3 + t.1 * x ^ 2 + t.2.1 * x + t.2.2

/-- `T(t) = Σ_x χ(G_t(x))`. -/
def cubSum (t : F × F × F) : ℤ := ∑ x : F, quadraticChar F (cub t x)

/-- `S(A, B) = Σ_x χ(x³ + Ax + B)`; for `4A³ + 27B² ≠ 0` it is `−a_{A,B}` (`RH.WeilFamily.traceOfFrobenius_shortW`). -/
def charSum (A B : F) : ℤ := ∑ x : F, quadraticChar F (x ^ 3 + A * x + B)

/-- The translate by `s` of `x³ + Ax + B` is `G_t` at `t = (3s, 3s² + A, s³ + As + B)`, with the same character sum. -/
theorem cubSum_shift (s A B : F) : cubSum (3 * s, 3 * s ^ 2 + A, s ^ 3 + A * s + B) = charSum A B := by
  unfold cubSum charSum
  exact Fintype.sum_equiv (Equiv.addRight s) _ _ fun x => by
    simp only [cub, Equiv.coe_addRight]
    congr 1
    ring

/-- `(s, A, B) ↦ (3s, 3s² + A, s³ + As + B)`: every monic cubic is one translate of one depressed cubic. -/
def shiftEquiv (h3 : (3 : F) ≠ 0) : F × F × F ≃ F × F × F where
  toFun u := (3 * u.1, 3 * u.1 ^ 2 + u.2.1, u.1 ^ 3 + u.2.1 * u.1 + u.2.2)
  invFun t := (t.1 / 3, t.2.1 - 3 * (t.1 / 3) ^ 2,
    t.2.2 - (t.1 / 3) ^ 3 - (t.2.1 - 3 * (t.1 / 3) ^ 2) * (t.1 / 3))
  left_inv u := by
    obtain ⟨s, A, B⟩ := u
    have hs : 3 * s / 3 = s := by field_simp
    simp only [hs, Prod.mk.injEq, true_and]
    constructor <;> ring
  right_inv t := by
    obtain ⟨a, b, c⟩ := t
    have ha : 3 * (a / 3) = a := by field_simp
    simp only [ha, Prod.mk.injEq, true_and]
    constructor <;> ring

/-- **`Σ_t T(t)^m = q Σ_{A,B} S(A, B)^m`.** -/
theorem sum_cubSum_pow (h3 : (3 : F) ≠ 0) (m : ℕ) :
    ∑ t : F × F × F, cubSum t ^ m = (Fintype.card F : ℤ) * ∑ A : F, ∑ B : F, charSum A B ^ m := by
  rw [← Fintype.sum_equiv (shiftEquiv h3) (fun u => charSum u.2.1 u.2.2 ^ m) _
    (fun u => by simp only [shiftEquiv, Equiv.coe_fn_mk, cubSum_shift])]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ## Three points: the values of a monic cubic are uniform -/

theorem cub_eval_injective {x y z : F} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Function.Injective (fun t : F × F × F => (cub t x, cub t y, cub t z)) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [cub, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have f1 : (a - a') * (x + y) + (b - b') = 0 := by
    have : (x - y) * ((a - a') * (x + y) + (b - b')) = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hxy)
  have f2 : (a - a') * (x + z) + (b - b') = 0 := by
    have : (x - z) * ((a - a') * (x + z) + (b - b')) = 0 := by linear_combination h1 - h3
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hxz)
  have ha : a - a' = 0 := by
    have : (y - z) * (a - a') = 0 := by linear_combination f1 - f2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hyz)
  have hb : b - b' = 0 := by linear_combination f1 - (x + y) * ha
  have hc : c - c' = 0 := by linear_combination h1 - x ^ 2 * ha - x * hb
  simp only [Prod.mk.injEq]
  exact ⟨sub_eq_zero.1 ha, sub_eq_zero.1 hb, sub_eq_zero.1 hc⟩

/-- **Three distinct points**: `Σ_t Φ(G_t(x), G_t(y), G_t(z)) = Σ_{u ∈ 𝔽_q³} Φ(u)`. -/
theorem sum_eval_three {x y z : F} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (Φ : F → F → F → ℤ) :
    ∑ t : F × F × F, Φ (cub t x) (cub t y) (cub t z) = ∑ u : F, ∑ v : F, ∑ w : F, Φ u v w := by
  have hb := Finite.injective_iff_bijective.1 (cub_eval_injective hxy hxz hyz)
  rw [Fintype.sum_bijective _ hb _ (fun u : F × F × F => Φ u.1 u.2.1 u.2.2) (fun t => rfl)]
  simp only [Fintype.sum_prod_type]

variable (hF : ringChar F ≠ 2)
include hF

theorem three_le_card : 3 ≤ Fintype.card F := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h01 : (0 : F) ≠ 1 := zero_ne_one
  have h0m : (0 : F) ≠ -1 := by rw [ne_eq, eq_comm, neg_eq_zero]; exact one_ne_zero
  have h1m : (1 : F) ≠ -1 := fun h => h2 (by linear_combination h)
  calc 3 = ({0, 1, -1} : Finset F).card := (Finset.card_eq_three.2 ⟨0, 1, -1, h01, h0m, h1m, rfl⟩).symm
    _ ≤ Fintype.card F := Finset.card_le_univ _

theorem exists_ne_ne (x y : F) : ∃ z, z ≠ x ∧ z ≠ y := by
  have hc : ({x, y} : Finset F).card < (Finset.univ : Finset F).card := by
    rw [Finset.card_univ]
    exact lt_of_le_of_lt Finset.card_le_two (lt_of_lt_of_le (by norm_num) (three_le_card hF))
  obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  exact ⟨z, hz⟩

/-- **Two distinct points**: `Σ_t Φ(G_t(x), G_t(y)) = q Σ_{u, v} Φ(u, v)`. -/
theorem sum_eval_two {x y : F} (hxy : x ≠ y) (Φ : F → F → ℤ) :
    ∑ t : F × F × F, Φ (cub t x) (cub t y) = (Fintype.card F : ℤ) * ∑ u : F, ∑ v : F, Φ u v := by
  obtain ⟨z, hzx, hzy⟩ := exists_ne_ne hF x y
  rw [sum_eval_three hxy (Ne.symm hzx) (Ne.symm hzy) (fun u v _ => Φ u v)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

/-- **One point**: `Σ_t Φ(G_t(x)) = q² Σ_u Φ(u)`. -/
theorem sum_eval_one (x : F) (Φ : F → ℤ) :
    ∑ t : F × F × F, Φ (cub t x) = (Fintype.card F : ℤ) ^ 2 * ∑ u : F, Φ u := by
  obtain ⟨y, hyx, -⟩ := exists_ne_ne hF x x
  rw [sum_eval_two hF (Ne.symm hyx) (fun u _ => Φ u)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← mul_assoc, sq]

/-! ## The second moment -/

/-- `Σ_t χ(G_t(x)) χ(G_t(y))` is `q²(q − 1)` on the diagonal and `0` off it. -/
theorem sum_chi_chi (x y : F) :
    ∑ t : F × F × F, quadraticChar F (cub t x) * quadraticChar F (cub t y) =
      if x = y then (Fintype.card F : ℤ) ^ 2 * ((Fintype.card F : ℤ) - 1) else 0 := by
  split_ifs with h
  · subst h
    rw [sum_eval_one hF x (fun u => quadraticChar F u * quadraticChar F u), sum_chi_mul_self]
  · rw [sum_eval_two hF h (fun u v => quadraticChar F u * quadraticChar F v)]
    simp only [← Finset.mul_sum, quadraticChar_sum_zero hF, mul_zero, Finset.sum_const_zero]

/-- **`Σ_t T(t)² = q³(q − 1)`.** -/
theorem sum_cubSum_sq : ∑ t : F × F × F, cubSum t ^ 2 = (Fintype.card F : ℤ) ^ 3 * ((Fintype.card F : ℤ) - 1) := by
  have e : ∀ t : F × F × F, cubSum t ^ 2 =
      ∑ x : F, ∑ y : F, quadraticChar F (cub t x) * quadraticChar F (cub t y) := fun t => by
    rw [cubSum, sq, Finset.sum_mul_sum]
  simp only [e]
  rw [Finset.sum_comm]
  simp only [fun x => Finset.sum_comm (s := (univ : Finset (F × F × F))) (t := (univ : Finset F))
    (f := fun t y => quadraticChar F (cub t x) * quadraticChar F (cub t y)), sum_chi_chi hF,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **`Σ_{A,B} S(A, B)² = q²(q − 1)`.** -/
theorem sum_charSum_sq (h3 : (3 : F) ≠ 0) :
    ∑ A : F, ∑ B : F, charSum A B ^ 2 = (Fintype.card F : ℤ) ^ 2 * ((Fintype.card F : ℤ) - 1) := by
  have h := (sum_cubSum_pow h3 2).symm.trans (sum_cubSum_sq hF)
  have hq : (Fintype.card F : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hq
  rw [h]
  ring

/-! ## The singular pairs: the cuspidal cubic -/

/-- **On the cuspidal cubic**: `S(−3c², 2c³) = −χ(3c)` for `c ≠ 0` (`x³ − 3c²x + 2c³ = (x − c)²(x + 2c)`) and
`S(0, 0) = 0`. -/
theorem charSum_cusp (c : F) :
    charSum (-3 * c ^ 2) (2 * c ^ 3) = if c = 0 then 0 else -quadraticChar F (3 * c) := by
  unfold charSum
  have hsum : ∑ x : F, quadraticChar F (x + 2 * c) = 0 := by
    exact (Fintype.sum_equiv (Equiv.addRight (2 * c)) _ (fun y => quadraticChar F y) (fun x => rfl)).trans
      (quadraticChar_sum_zero hF)
  split_ifs with hc
  · subst hc
    have e : ∀ x : F, quadraticChar F (x ^ 3 + -3 * 0 ^ 2 * x + 2 * 0 ^ 3) = quadraticChar F x := fun x => by
      rw [show x ^ 3 + -3 * (0 : F) ^ 2 * x + 2 * 0 ^ 3 = x ^ 3 by ring, map_pow, pow_succ, sq, chi_cube]
    simp only [e, quadraticChar_sum_zero hF]
  · have e : ∀ x : F, quadraticChar F (x ^ 3 + -3 * c ^ 2 * x + 2 * c ^ 3) =
        quadraticChar F (x + 2 * c) - if x = c then quadraticChar F (3 * c) else 0 := fun x => by
      rw [show x ^ 3 + -3 * c ^ 2 * x + 2 * c ^ 3 = (x - c) ^ 2 * (x + 2 * c) by ring, map_mul]
      split_ifs with hx
      · subst hx
        rw [sub_self, zero_pow two_ne_zero, quadraticChar_zero, zero_mul, show x + 2 * x = 3 * x by ring, sub_self]
      · rw [quadraticChar_sq_one' (sub_ne_zero.2 hx), one_mul, sub_zero]
    simp only [e, Finset.sum_sub_distrib, hsum, Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_sub]

/-- `S(−3c², 2c³)^m = 1` for `c ≠ 0` and even `m ≥ 2`; here `m = 2`. -/
theorem charSum_cusp_sq (h3 : (3 : F) ≠ 0) (c : F) :
    charSum (-3 * c ^ 2) (2 * c ^ 3) ^ 2 = if c = 0 then 0 else 1 := by
  rw [charSum_cusp hF]
  split_ifs with hc
  · ring
  · rw [neg_sq, quadraticChar_sq_one (mul_ne_zero h3 hc)]

/-- **Removing the singular pairs**: for any `g`, the sum of `g` over the pairs with `4A³ + 27B² ≠ 0` is the sum over all
pairs less the sum over the cuspidal cubic `c ↦ (−3c², 2c³)` (`RH.WeilFamily.cuspEquiv`). -/
theorem sum_nonsingular (h3 : (3 : F) ≠ 0) (g : F → F → ℤ) :
    ∑ A : F, ∑ B : F, (if 4 * A ^ 3 + 27 * B ^ 2 = 0 then 0 else g A B) =
      ∑ A : F, ∑ B : F, g A B - ∑ c : F, g (-3 * c ^ 2) (2 * c ^ 3) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hs : ∑ A : F, ∑ B : F, (if 4 * A ^ 3 + 27 * B ^ 2 = 0 then g A B else 0) =
      ∑ c : F, g (-3 * c ^ 2) (2 * c ^ 3) := by
    rw [← Fintype.sum_prod_type' (fun A B => if 4 * A ^ 3 + 27 * B ^ 2 = 0 then g A B else 0),
      ← Finset.sum_filter,
      Finset.sum_subtype (univ.filter fun ab : F × F => 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 = 0)
        (p := fun ab : F × F => 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 = 0) (by simp) (fun ab => g ab.1 ab.2)]
    exact (Fintype.sum_equiv (RH.WeilFamily.cuspEquiv h2 h3) _ _ (fun c => rfl)).symm
  rw [← hs, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun B _ => ?_
  split_ifs <;> ring

/-- The trace in the summand is `−S(A, B)`. -/
theorem sum_symTrace_eq_charSum (k : ℕ) (q : ℤ) :
    ∑ A : F, ∑ B : F, (if 4 * A ^ 3 + 27 * B ^ 2 = 0 then 0 else symTrace k (shortW A B).traceOfFrobenius q) =
      ∑ A : F, ∑ B : F, (if 4 * A ^ 3 + 27 * B ^ 2 = 0 then 0 else symTrace k (-charSum A B) q) := by
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
  split_ifs with h
  · rfl
  · rw [RH.WeilFamily.traceOfFrobenius_shortW hF A B h, charSum]

/-! ## The Lefschetz sums over a finite field -/

/-- **`Sym⁰`**: `#{4A³ + 27B² ≠ 0} = q(q − 1)`. -/
theorem sum_symTrace_zero (h3 : (3 : F) ≠ 0) (q : ℤ) :
    ∑ A : F, ∑ B : F, (if 4 * A ^ 3 + 27 * B ^ 2 = 0 then 0 else symTrace 0 (shortW A B).traceOfFrobenius q) =
      (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) := by
  have e : ∀ A B : F, (if 4 * A ^ 3 + 27 * B ^ 2 = 0 then (0 : ℤ) else symTrace 0 (shortW A B).traceOfFrobenius q) =
      if 4 * A ^ 3 + 27 * B ^ 2 = 0 then 0 else 1 := fun A B => by simp only [symTrace]
  simp only [e]
  rw [sum_nonsingular hF h3 (fun _ _ => (1 : ℤ))]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

/-- **Every odd `Sym^k` sums to zero**: the quadratic twist by a non-square `u` permutes the nonsingular pairs and
negates each trace, and `h_k(−a, q) = −h_k(a, q)` for odd `k`. -/
theorem sum_symTrace_odd {k : ℕ} (hk : Odd k) (q : ℤ) :
    ∑ A : F, ∑ B : F, (if 4 * A ^ 3 + 27 * B ^ 2 = 0 then 0 else symTrace k (shortW A B).traceOfFrobenius q) = 0 := by
  obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare hF
  have hu0 : u ≠ 0 := by rintro rfl; exact hu ⟨0, by ring⟩
  have hχ : quadraticChar F u = -1 := quadraticChar_neg_one_iff_not_isSquare.2 hu
  set f : F × F → ℤ := fun ab =>
    if 4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 = 0 then 0 else symTrace k (shortW ab.1 ab.2).traceOfFrobenius q with hf
  let e : F × F ≃ F × F := (Equiv.mulLeft₀ (u ^ 2) (pow_ne_zero 2 hu0)).prodCongr
    (Equiv.mulLeft₀ (u ^ 3) (pow_ne_zero 3 hu0))
  have hfe : ∀ ab : F × F, f (e ab) = -f ab := by
    rintro ⟨A, B⟩
    show f (u ^ 2 * A, u ^ 3 * B) = -f (A, B)
    simp only [hf]
    have hΔ : 4 * (u ^ 2 * A) ^ 3 + 27 * (u ^ 3 * B) ^ 2 = u ^ 6 * (4 * A ^ 3 + 27 * B ^ 2) := by ring
    by_cases h : 4 * A ^ 3 + 27 * B ^ 2 = 0
    · rw [if_pos (by rw [hΔ, h, mul_zero]), if_pos h, neg_zero]
    · rw [if_neg (by rw [hΔ]; exact mul_ne_zero (pow_ne_zero 6 hu0) h), if_neg h,
        RH.WeilFamily.traceOfFrobenius_twist hF hu0 A B h, hχ, neg_one_mul, RH.WeilFamily.symTrace_neg,
        hk.neg_one_pow, neg_one_mul]
  have hsum : ∑ ab : F × F, f ab = -∑ ab : F × F, f ab := by
    rw [← Finset.sum_neg_distrib, ← Fintype.sum_equiv e _ _ (fun ab => (hfe ab).symm)]
  have h0 : ∑ ab : F × F, f ab = 0 := by linarith
  rw [Fintype.sum_prod_type] at h0
  exact h0

/-- **`Sym²`, weight 4: `Σ h₂ = −(q − 1)`**, the Eisenstein `−1` and no cusp form. -/
theorem sum_symTrace_two (h3 : (3 : F) ≠ 0) :
    ∑ A : F, ∑ B : F, (if 4 * A ^ 3 + 27 * B ^ 2 = 0 then 0 else
      symTrace 2 (shortW A B).traceOfFrobenius (Fintype.card F : ℤ)) = -((Fintype.card F : ℤ) - 1) := by
  rw [sum_symTrace_eq_charSum hF, sum_nonsingular hF h3 (fun A B => symTrace 2 (-charSum A B) (Fintype.card F : ℤ))]
  simp only [symTrace_two, neg_sq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    sum_charSum_sq hF h3, charSum_cusp_sq hF h3]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.filter_ne' univ (0 : F), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  push_cast [Nat.cast_sub (Fintype.card_pos (α := F))]
  ring

end Field

/-! ## Over `𝔽_{pⁿ}` -/

variable (p n : ℕ) [Fact p.Prime]

/-- **The Lefschetz sum of `Sym^k` over `𝔽_{pⁿ}`**: `Σ h_k(a_{A,B}, pⁿ)` over the nonsingular `y² = x³ + Ax + B`, with the
instances of `RH.TowerCancellation.towerSum`. -/
noncomputable def towerSumK (k : ℕ) : ℤ :=
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p n) := Classical.decEq _
  ∑ A : GaloisField p n, ∑ B : GaloisField p n,
    if 4 * A ^ 3 + 27 * B ^ 2 = 0 then 0 else symTrace k (shortW A B).traceOfFrobenius ((p : ℤ) ^ n)

/-- `towerSumK 10` is `τ`'s tower sum. -/
theorem towerSumK_ten : towerSumK p n 10 = towerSum p n := rfl

theorem card_galoisField (hn : n ≠ 0) :
    letI : Fintype (GaloisField p n) := Fintype.ofFinite _
    (Fintype.card (GaloisField p n) : ℤ) = (p : ℤ) ^ n := by
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn]
  push_cast
  ring

/-- **`Sym⁰` over `𝔽_{pⁿ}`**: `pⁿ(pⁿ − 1)`. -/
theorem towerSumK_zero (hp : 5 ≤ p) (hn : n ≠ 0) :
    towerSumK p n 0 = (p : ℤ) ^ n * ((p : ℤ) ^ n - 1) := by
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p n) := Classical.decEq _
  unfold towerSumK
  rw [sum_symTrace_zero (RH.WeilFamily.galoisField_ringChar_ne_two p n hp)
    (RH.WeilFamily.galoisField_three_ne_zero p n hp), card_galoisField p n hn]

/-- **Every odd `Sym^k` over `𝔽_{pⁿ}` sums to `0`.** -/
theorem towerSumK_odd (hp : 5 ≤ p) {k : ℕ} (hk : Odd k) : towerSumK p n k = 0 := by
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p n) := Classical.decEq _
  exact sum_symTrace_odd (RH.WeilFamily.galoisField_ringChar_ne_two p n hp) hk _

/-- **The tower identity in weight 4, at every `p ≥ 5` and `n ≥ 1`**: `Σ h₂(a_{A,B}, pⁿ) = −(pⁿ − 1)`, the shape
`(pⁿ − 1)(−1 − 0)` of `TowerLefschetz` with no cusp form. -/
theorem towerSumK_two (hp : 5 ≤ p) (hn : n ≠ 0) : towerSumK p n 2 = -((p : ℤ) ^ n - 1) := by
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p n) := Classical.decEq _
  have h := sum_symTrace_two (RH.WeilFamily.galoisField_ringChar_ne_two p n hp)
    (RH.WeilFamily.galoisField_three_ne_zero p n hp)
  rw [card_galoisField p n hn] at h
  exact h

end RH.WeilES
