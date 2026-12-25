import Vendor.Whole.Dec25.GaussianFrobenius.GaussianFrobenius

/-!
# Eight divides the points of `y² = x³ − x`, and the leg and the sign of the Frobenius

`E : y² = x³ − x` over a finite field `F` of order `q ≡ 1 mod 4`, `i² = −1` in `F`.

* **`eight_dvd_card`**: `8 ∣ #E(F)`. The point `P = (i, 1 − i)` has `2P = (0, 0)` (Mathlib's doubling formula: the slope is
  `−(1 + i)`), so it has order `4`; `(0, 0)` is not a multiple of `Q = (1, 0)`, so in `E(F)/⟨Q⟩` the class of `P` has order `4`, and
  `#E(F) = 2 · #(E(F)/⟨Q⟩)`.
* **`trace_add_eight`**: so `a ≡ q + 1 mod 8`.
* **`frobenius_pinned`**: `a = 2A` with `A² + B² = q`, `A` odd and `2A ≡ q + 1 mod 8`, that is `A ≡ (q + 1)/2 mod 4`.
* **`two_sq_unique`**: for a prime `p`, two ways of writing `p = A² + B²` agree up to order and signs (no such lemma in Mathlib).
* **`trace_eq_of_two_sq`**, `trace_zmod`: for `q = p` prime, the trace of `y² = x³ − x` is `2A` for the one way `p = A² + B²` with `A`
  odd and `A ≡ (p + 1)/2 mod 4`. The leg is the odd one, the sign is fixed modulo `4`.
* `congruent_trace_zmod`: for `y² = x³ − d²x`, `p ∤ 2d`, the trace is `2 (d/p) A`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GaussianFrobenius

open Finset RH.CongruentNumber WeierstrassCurve

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

section eight

variable [hF : Fact (ringChar F ≠ 2)]

theorem ns {x y : F} (h : y ^ 2 = x ^ 3 - x) : (shortCurve (-1 : F) 0).toAffine.Nonsingular x y := by
  haveI : (shortCurve (-1 : F) 0).IsElliptic := isElliptic_one
  exact Affine.equation_iff_nonsingular.1 ((shortCurve_equation (-1) 0 x y).2 (by rw [h]; ring))

theorem add_self_two_torsion {x : F} (h : (0 : F) ^ 2 = x ^ 3 - x) :
    (Affine.Point.some x 0 (ns h) : (shortCurve (-1 : F) 0).toAffine.Point) + Affine.Point.some x 0 (ns h) = 0 :=
  Affine.Point.add_self_of_Y_eq (by simp [shortCurve])

/-- **`8 ∣ #E(F)`** for `y² = x³ − x` and `q ≡ 1 mod 4`. -/
theorem eight_dvd_card (hq : Fintype.card F % 4 = 1) : 8 ∣ Nat.card (shortCurve (-1 : F) 0).toAffine.Point := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF.out
  obtain ⟨i, hi⟩ : IsSquare (-1 : F) := FiniteField.isSquare_neg_one_iff.2 (by omega)
  have hi' : i ^ 2 = -1 := by rw [sq, ← hi]
  have hT : (0 : F) ^ 2 = 0 ^ 3 - 0 := by ring
  have hQ : (0 : F) ^ 2 = 1 ^ 3 - 1 := by ring
  have hPe : (1 - i) ^ 2 = i ^ 3 - i := by linear_combination (1 - i) * hi'
  set T : (shortCurve (-1 : F) 0).toAffine.Point := Affine.Point.some 0 0 (ns hT) with hTdef
  set Q : (shortCurve (-1 : F) 0).toAffine.Point := Affine.Point.some 1 0 (ns hQ) with hQdef
  set P : (shortCurve (-1 : F) 0).toAffine.Point := Affine.Point.some i (1 - i) (ns hPe) with hPdef
  have hTT : T + T = 0 := add_self_two_torsion hT
  have hQQ : Q + Q = 0 := add_self_two_torsion hQ
  have hT0 : T ≠ 0 := Affine.Point.some_ne_zero _
  have hQ0 : Q ≠ 0 := Affine.Point.some_ne_zero _
  have hQT : Q ≠ T := fun h => one_ne_zero (Affine.Point.some.inj h).1
  -- `2P = T`
  have hi1 : i ≠ 1 := fun h => by
    rw [h] at hi'
    exact h2 (by linear_combination hi')
  have hden : (1 - i) - (shortCurve (-1 : F) 0).toAffine.negY i (1 - i) ≠ 0 := by
    simp only [Affine.negY, shortCurve, zero_mul, sub_zero]
    intro h
    exact hi1 (by have : (2 : F) * (1 - i) = 0 := by linear_combination h
                  exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2)).symm)
  have hy : (1 - i) ≠ (shortCurve (-1 : F) 0).toAffine.negY i (1 - i) := fun h => hden (by rw [← h, sub_self])
  have hl : (shortCurve (-1 : F) 0).toAffine.slope i i (1 - i) (1 - i) = -(1 + i) := by
    rw [Affine.slope_of_Y_ne rfl hy, div_eq_iff hden]
    simp only [Affine.negY, shortCurve, zero_mul, sub_zero, mul_zero, add_zero]
    linear_combination hi'
  have hPP : P + P = T := by
    rw [hPdef, hTdef, Affine.Point.add_self_of_Y_ne hy]
    simp only [Affine.Point.some.injEq]
    have hx : (shortCurve (-1 : F) 0).toAffine.addX i i (-(1 + i)) = 0 := by
      simp only [Affine.addX, shortCurve, zero_mul, add_zero, sub_zero]
      linear_combination hi'
    refine ⟨by rw [hl, hx], ?_⟩
    rw [hl]
    simp only [Affine.addY, Affine.negAddY, Affine.negY]
    rw [hx]
    simp only [shortCurve, zero_mul, sub_zero]
    linear_combination -hi'
  -- the quotient by `⟨Q⟩`
  set H := AddSubgroup.zmultiples Q with hH
  have hQ2 : addOrderOf Q = 2 := addOrderOf_eq_prime (by rw [two_nsmul]; exact hQQ) hQ0
  have hTH : T ∉ H := by
    intro hmem
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 hmem
    rw [← mod_addOrderOf_zsmul, hQ2] at hk
    rcases Int.emod_two_eq_zero_or_one k with h | h
    · rw [Nat.cast_ofNat, h, zero_zsmul] at hk; exact hT0 hk.symm
    · rw [Nat.cast_ofNat, h, one_zsmul] at hk; exact hQT hk
  have hp : addOrderOf (QuotientAddGroup.mk' H P) = 2 ^ (1 + 1) := by
    refine addOrderOf_eq_prime_pow ?_ ?_
    · rw [← map_nsmul, pow_one, two_nsmul, hPP]
      intro h
      exact hTH ((QuotientAddGroup.eq_zero_iff T).1 h)
    · rw [← map_nsmul, show 2 ^ (1 + 1) = 2 + 2 by norm_num, add_nsmul, two_nsmul, hPP, hTT, map_zero]
  have h1 := addOrderOf_dvd_natCard (QuotientAddGroup.mk' H P)
  rw [hp] at h1
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H, Nat.card_zmultiples, hQ2]
  exact (show (8 : ℕ) = 2 ^ (1 + 1) * 2 by norm_num) ▸ Nat.mul_dvd_mul_right h1 2

/-- **`a ≡ q + 1 mod 8`.** -/
theorem trace_add_eight (hq : Fintype.card F % 4 = 1) :
    (8 : ℤ) ∣ (Fintype.card F : ℤ) + 1 - trace (shortCurve (-1 : F) 0) := by
  have h := eight_dvd_card hq (F := F)
  unfold trace
  rw [show (Fintype.card F : ℤ) + 1 - ((Fintype.card F : ℤ) + 1 - (Nat.card (shortCurve (-1 : F) 0).toAffine.Point : ℤ)) =
    (Nat.card (shortCurve (-1 : F) 0).toAffine.Point : ℤ) by ring]
  exact_mod_cast h

/-- **The leg and the sign**: `a = 2A`, `A² + B² = q`, `A` odd, `2A ≡ q + 1 mod 8`. -/
theorem frobenius_pinned (hq : Fintype.card F % 4 = 1) :
    ∃ A B : ℤ, A ^ 2 + B ^ 2 = Fintype.card F ∧ trace (shortCurve (-1 : F) 0) = 2 * A ∧ Odd A ∧
      (8 : ℤ) ∣ (Fintype.card F : ℤ) + 1 - 2 * A := by
  obtain ⟨π, hn, hπ⟩ := exists_gaussian_frobenius hq (F := F)
  have h8 := trace_add_eight hq (F := F)
  rw [hπ] at h8
  refine ⟨π.re, π.im, ?_, hπ, ?_, h8⟩
  · rw [← hn, Zsqrtd.norm_def]; ring
  · have hq' : ((Fintype.card F : ℕ) : ℤ) % 4 = 1 := by exact_mod_cast hq
    rw [Int.odd_iff]; omega

end eight

/-! ## Two squares, once -/

/-- **A prime is a sum of two squares in one way**, up to order and signs. -/
theorem two_sq_unique {p : ℕ} (hp : p.Prime) {A B C D : ℤ} (h1 : A ^ 2 + B ^ 2 = p) (h2 : C ^ 2 + D ^ 2 = p) :
    ((A = C ∨ A = -C) ∧ (B = D ∨ B = -D)) ∨ ((A = D ∨ A = -D) ∧ (B = C ∨ B = -C)) := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hpp : (p : ℤ) ^ 2 = (A ^ 2 + B ^ 2) * (C ^ 2 + D ^ 2) := by rw [h1, h2]; ring
  have e1 : (A * C + B * D) ^ 2 + (A * D - B * C) ^ 2 = (p : ℤ) ^ 2 := by rw [hpp]; ring
  have e2 : (A * C - B * D) ^ 2 + (A * D + B * C) ^ 2 = (p : ℤ) ^ 2 := by rw [hpp]; ring
  have e3 : (A * D - B * C) * (A * D + B * C) = p * (A ^ 2 - C ^ 2) := by
    have : (p : ℤ) * (A ^ 2 - C ^ 2) = A ^ 2 * (C ^ 2 + D ^ 2) - C ^ 2 * (A ^ 2 + B ^ 2) := by rw [h1, h2]; ring
    rw [this]; ring
  -- a multiple of `p` whose square is at most `p²` is `0` or `±p`
  have small : ∀ x : ℤ, (p : ℤ) ∣ x → x ^ 2 ≤ (p : ℤ) ^ 2 → x = 0 ∨ x = p ∨ x = -p := fun x hx hx2 => by
    obtain ⟨k, rfl⟩ := hx
    have hk : k ^ 2 ≤ 1 := by
      have : (p : ℤ) ^ 2 * k ^ 2 ≤ (p : ℤ) ^ 2 * 1 := by nlinarith
      exact le_of_mul_le_mul_left this (by positivity)
    have : k = 0 ∨ k = 1 ∨ k = -1 := by
      have h3 : -1 ≤ k ∧ k ≤ 1 := by constructor <;> nlinarith
      omega
    rcases this with rfl | rfl | rfl <;> simp
  have hpne : (p : ℤ) ≠ 0 := hp0.ne'
  -- `pC` and `pD` in terms of the two products
  have fC : (p : ℤ) * C = A * (A * C + B * D) - B * (A * D - B * C) := by rw [← h1]; ring
  have fD : (p : ℤ) * D = A * (A * D - B * C) + B * (A * C + B * D) := by rw [← h1]; ring
  have gC : (p : ℤ) * C = A * (A * C - B * D) + B * (A * D + B * C) := by rw [← h1]; ring
  have gD : (p : ℤ) * D = A * (A * D + B * C) - B * (A * C - B * D) := by rw [← h1]; ring
  have cancel : ∀ {x y : ℤ}, (p : ℤ) * x = (p : ℤ) * y → x = y := fun h => mul_left_cancel₀ hpne h
  have sq_pm : ∀ y : ℤ, y ^ 2 = (p : ℤ) ^ 2 → y = p ∨ y = -p := fun y hy => by
    rcases mul_eq_zero.1 (show (y - p) * (y + p) = 0 by linear_combination hy) with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have sq_z : ∀ y : ℤ, y ^ 2 = 0 → y = 0 := fun y hy => pow_eq_zero_iff (two_ne_zero) |>.1 hy
  rcases hpz.dvd_or_dvd (show (p : ℤ) ∣ (A * D - B * C) * (A * D + B * C) from ⟨_, e3⟩) with hd | hd
  · rcases small _ hd (by nlinarith [sq_nonneg (A * C + B * D)]) with h0 | h0 | h0
    · rcases sq_pm (A * C + B * D) (by rw [h0] at e1; linarith) with hy | hy
      · left
        exact ⟨Or.inl (cancel (show (p : ℤ) * C = p * A by rw [fC, hy, h0]; ring)).symm,
          Or.inl (cancel (show (p : ℤ) * D = p * B by rw [fD, hy, h0]; ring)).symm⟩
      · left
        have h3 := cancel (show (p : ℤ) * C = p * (-A) by rw [fC, hy, h0]; ring)
        have h4 := cancel (show (p : ℤ) * D = p * (-B) by rw [fD, hy, h0]; ring)
        exact ⟨Or.inr (by linarith), Or.inr (by linarith)⟩
    · have hy := sq_z (A * C + B * D) (by rw [h0] at e1; linarith)
      right
      have h3 := cancel (show (p : ℤ) * C = p * (-B) by rw [fC, hy, h0]; ring)
      have h4 := cancel (show (p : ℤ) * D = p * A by rw [fD, hy, h0]; ring)
      exact ⟨Or.inl h4.symm, Or.inr (by linarith)⟩
    · have hy := sq_z (A * C + B * D) (by rw [h0] at e1; linarith)
      right
      have h3 := cancel (show (p : ℤ) * C = p * B by rw [fC, hy, h0]; ring)
      have h4 := cancel (show (p : ℤ) * D = p * (-A) by rw [fD, hy, h0]; ring)
      exact ⟨Or.inr (by linarith), Or.inl h3.symm⟩
  · rcases small _ hd (by nlinarith [sq_nonneg (A * C - B * D)]) with h0 | h0 | h0
    · rcases sq_pm (A * C - B * D) (by rw [h0] at e2; linarith) with hy | hy
      · left
        have h3 := cancel (show (p : ℤ) * C = p * A by rw [gC, hy, h0]; ring)
        have h4 := cancel (show (p : ℤ) * D = p * (-B) by rw [gD, hy, h0]; ring)
        exact ⟨Or.inl h3.symm, Or.inr (by linarith)⟩
      · left
        have h3 := cancel (show (p : ℤ) * C = p * (-A) by rw [gC, hy, h0]; ring)
        have h4 := cancel (show (p : ℤ) * D = p * B by rw [gD, hy, h0]; ring)
        exact ⟨Or.inr (by linarith), Or.inl h4.symm⟩
    · have hy := sq_z (A * C - B * D) (by rw [h0] at e2; linarith)
      right
      have h3 := cancel (show (p : ℤ) * C = p * B by rw [gC, hy, h0]; ring)
      have h4 := cancel (show (p : ℤ) * D = p * A by rw [gD, hy, h0]; ring)
      exact ⟨Or.inl h4.symm, Or.inl h3.symm⟩
    · have hy := sq_z (A * C - B * D) (by rw [h0] at e2; linarith)
      right
      have h3 := cancel (show (p : ℤ) * C = p * (-B) by rw [gC, hy, h0]; ring)
      have h4 := cancel (show (p : ℤ) * D = p * (-A) by rw [gD, hy, h0]; ring)
      exact ⟨Or.inr (by linarith), Or.inr (by linarith)⟩

theorem odd_even_of_sq {A B q : ℤ} (h : A ^ 2 + B ^ 2 = q) (hq : q % 4 = 1) (hA : Odd A) : Even B := by
  rcases Int.even_or_odd B with hB | hB
  · exact hB
  · exfalso
    have h1 := Int.sq_mod_four_eq_one_of_odd hA
    have h2 := Int.sq_mod_four_eq_one_of_odd hB
    generalize A ^ 2 = a at h h1
    generalize B ^ 2 = b at h h2
    omega

/-- **The trace from the two squares** (`q = p` prime): `a = 2A` for the way `p = A² + B²` with `A` odd and `2A ≡ p + 1 mod 8`. -/
theorem trace_eq_of_two_sq [Fact (ringChar F ≠ 2)] (hp : (Fintype.card F).Prime) (hq : Fintype.card F % 4 = 1) {A B : ℤ}
    (h : A ^ 2 + B ^ 2 = Fintype.card F) (hA : Odd A) (h8 : (8 : ℤ) ∣ (Fintype.card F : ℤ) + 1 - 2 * A) :
    trace (shortCurve (-1 : F) 0) = 2 * A := by
  obtain ⟨A₀, B₀, h₀, ht, hA₀, h8₀⟩ := frobenius_pinned hq (F := F)
  rw [ht]
  have hq' : ((Fintype.card F : ℕ) : ℤ) % 4 = 1 := by exact_mod_cast hq
  have hB₀ := odd_even_of_sq h₀ hq' hA₀
  rw [Int.odd_iff] at hA hA₀
  obtain ⟨k, hk⟩ := hB₀
  rcases two_sq_unique hp h₀ h with ⟨h1 | h1, -⟩ | ⟨-, h1 | h1⟩
  · rw [h1]
  · exfalso; rw [h1] at hA₀ h8₀; omega
  · exfalso; rw [hk] at h1; omega
  · exfalso; rw [hk] at h1; omega

/-- **Over `ℤ/p`**: for a prime `p ≡ 1 mod 4` and `p = A² + B²` with `A` odd and `2A ≡ p + 1 mod 8`, the trace of `y² = x³ − x` is `2A`. -/
theorem trace_zmod {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) {A B : ℤ} (h : A ^ 2 + B ^ 2 = p) (hA : Odd A)
    (h8 : (8 : ℤ) ∣ (p : ℤ) + 1 - 2 * A) : trace (shortCurve (-1 : ZMod p) 0) = 2 * A := by
  haveI : Fact (ringChar (ZMod p) ≠ 2) := ⟨by rw [ZMod.ringChar_zmod_n]; omega⟩
  have hc : Fintype.card (ZMod p) = p := ZMod.card p
  exact trace_eq_of_two_sq (by rw [hc]; exact hp.out) (by rw [hc]; exact hp4) (by rw [hc]; exact h) hA (by rw [hc]; exact h8)

/-- **Every congruent-number curve over `ℤ/p`**: for `p ∤ 2d`, the trace of `y² = x³ − d²x` is `2 (d/p) A`. -/
theorem congruent_trace_zmod {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) {A B : ℤ} (h : A ^ 2 + B ^ 2 = p) (hA : Odd A)
    (h8 : (8 : ℤ) ∣ (p : ℤ) + 1 - 2 * A) {d : ZMod p} [hd : Fact (d ≠ 0)] :
    trace (shortCurve (-d ^ 2) (0 : ZMod p)) = 2 * quadraticChar (ZMod p) d * A := by
  haveI : Fact (ringChar (ZMod p) ≠ 2) := ⟨by rw [ZMod.ringChar_zmod_n]; omega⟩
  rw [trace_twist (Fact.out) hd.out, trace_zmod hp4 h hA h8]
  ring

/-- A check that the statement is not empty: over `ℤ/13`, `13 = 3² + 2²`, `2·3 ≡ 14 mod 8`, so the trace is `6` (and `#E = 8`). -/
theorem trace_thirteen : haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩; trace (shortCurve (-1 : ZMod 13) 0) = 6 := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  exact trace_zmod (A := 3) (B := 2) (by norm_num) (by norm_num) ⟨1, by norm_num⟩ (by norm_num)

end RH.GaussianFrobenius

#print axioms RH.GaussianFrobenius.eight_dvd_card
#print axioms RH.GaussianFrobenius.trace_add_eight
#print axioms RH.GaussianFrobenius.frobenius_pinned
#print axioms RH.GaussianFrobenius.two_sq_unique
#print axioms RH.GaussianFrobenius.trace_eq_of_two_sq
#print axioms RH.GaussianFrobenius.trace_zmod
#print axioms RH.GaussianFrobenius.congruent_trace_zmod
#print axioms RH.GaussianFrobenius.trace_thirteen
