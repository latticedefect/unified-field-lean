import Vendor.Whole.Dec25.SymSqEntire.Shimura.GaussInterface
import Vendor.Whole.Dec25.SymSqEntire.Shimura.EisFourierExpansion

/-!
# Twisted multiplicativity of `K(n, c)` and of the odd Gauss sum (`GaussTwist`)

`gaussTwist : GaussTwist` (the piece of `GaussInterface.lean`), with nothing assumed:

* `K(n, 2^a m) = K(n, 2^a) · g(n, m)` for `a ≥ 2`, `m` odd (`gaussK_twist`);
* `g(n, m k) = g(n, m) · g(n, k)` for `m, k` odd and coprime (`oddG_mul`),

where `g(n, m) = ε_m⁻¹ ∑_{y mod m} (y/m) e(ny/m)` is the interface's `oddG`. Both hold for every integer `n`, zero included,
and for `m = 1`.

## The proof

One reindexing serves both parts (`GaussTwistAux.sum_range_mul`): for coprime `A, B > 0`, `d = (B x + A y) mod AB` is a
bijection from `[0, A) × [0, B)` onto `[0, AB)` (injective by cancelling `B` modulo `A` and `A` modulo `B`, then onto by
counting). Under it `e(nd/AB) = e(nx/A) e(ny/B)` (`ee_mod`, `ee_split`).

* Part 1 (`A = 2^a`, `B = m`, `D = m x + 2^a y`). `d` is prime to `c = 2^a m` iff `x` is odd and `y` prime to `m`; else both
  sides vanish (`J(y | m) = 0`). `κ(c, d) = κ(c, D)` (`EisF.kappa_add_mul`). `J(2^a m | D) = J(2^a | D) J(m | D)`;
  `J(2^a | D) = J(2^a | m x) = J(2^a | m) J(2^a | x)` (`jacobi_natAbs_congr`: `2^a ∣ D − m x`, `4 ∣ 2^a`); reciprocity
  `J(m | D) = ± J(D | m)` and `J(D | m) = J(2^a y | m) = J(2^a | m) J(y | m)`. So `J(2^a | m)² = 1` drops out, and what is
  left, `± ε_D` with `D ≡ m x (mod 4)`, equals `ε_x ε_m⁻¹` in each of the four classes of `(m, x)` mod 4.
* Part 2 (`A = m`, `B = k`, `D = k x + m z`). `J(D | mk) = J(D | m) J(D | k) = J(k | m) J(x | m) · J(m | k) J(z | k)`, and
  `ε_{mk}⁻¹ J(k | m) J(m | k) = ε_m⁻¹ ε_k⁻¹` (reciprocity; both `≡ 3 (mod 4)`: `−1 = (−i)²`) (`eps_recip`).

Numerical check (to stdout, 2026-12-25, the Lean definitions verbatim): `n ∈ [−10, 10]`, `2 ≤ a ≤ 6`, odd `m ≤ 45`, and all
coprime odd pairs `m, k < 40` with `mk < 700`: 7770 comparisons, no failure.

**Used by name.** `gaussK`, `kappa`, `epsD` (`Interface.lean`), `oddG`, `GaussTwist` (`GaussInterface.lean`),
`EisF.kappa_add_mul` (`EisFourierExpansion.lean`), `jacobi_natAbs_congr` (`ThetaSymbol.lean`), all in
`Vendor/Whole/Dec25/SymSqEntire/Shimura/`; Mathlib's `jacobiSym.mul_left`, `mul_right`, `mod_left'`, `sq_one`,
`quadratic_reciprocity_if`, `eq_zero_iff_not_coprime`, `Nat.ModEq.cancel_left_of_coprime`, `Finset.sum_image`,
`Complex.exp_int_mul_two_pi_mul_I`. **New**: the reindexing, both identities, and `gaussTwist`.
-/

set_option autoImplicit false
noncomputable section

namespace RH.GravityLaw.SymSqEntireProof.Shimura

open Complex Finset

namespace GaussTwistAux

/-- `e(r) = exp(2πir)`, as it is written in `gaussK` and `oddG`. -/
def ee (r : ℝ) : ℂ := cexp (2 * Real.pi * I * (r : ℂ))

theorem ee_add (r s : ℝ) : ee (r + s) = ee r * ee s := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem ee_int (k : ℤ) : ee (k : ℝ) = 1 := by
  unfold ee
  rw [show 2 * (Real.pi : ℂ) * I * (((k : ℝ)) : ℂ) = k * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-- `e(n t / N)` depends only on `t` modulo `N`. -/
theorem ee_mod (n : ℤ) (t N : ℕ) (hN : 0 < N) :
    ee ((n : ℝ) * ((t % N : ℕ) : ℝ) / (N : ℝ)) = ee ((n : ℝ) * (t : ℝ) / (N : ℝ)) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h' : (t : ℝ) = ((t % N : ℕ) : ℝ) + (N : ℝ) * ((t / N : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div t N).symm
  have : (n : ℝ) * (t : ℝ) / N = (n : ℝ) * ((t % N : ℕ) : ℝ) / N + ((n * ((t / N : ℕ) : ℤ) : ℤ) : ℝ) := by
    rw [h', Int.cast_mul, Int.cast_natCast]
    field_simp
  rw [this, ee_add, ee_int, mul_one]

/-- `e(n (B x + A y) / AB) = e(n x / A) e(n y / B)`. -/
theorem ee_split (n : ℤ) (A B x y : ℕ) (hA : 0 < A) (hB : 0 < B) :
    ee ((n : ℝ) * ((B * x + A * y : ℕ) : ℝ) / ((A * B : ℕ) : ℝ)) =
      ee ((n : ℝ) * (x : ℝ) / (A : ℝ)) * ee ((n : ℝ) * (y : ℝ) / (B : ℝ)) := by
  rw [← ee_add]
  congr 1
  have hA' : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hA.ne'
  have hB' : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hB.ne'
  push_cast
  field_simp

/-- The Chinese remainder reindexing: for coprime `A, B > 0`, `(x, y) ↦ (B x + A y) mod AB` is a bijection
`[0, A) × [0, B) → [0, AB)`. -/
theorem sum_range_mul {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (h : Nat.Coprime A B) (F : ℕ → ℂ) :
    ∑ d ∈ range (A * B), F d = ∑ x ∈ range A, ∑ y ∈ range B, F ((B * x + A * y) % (A * B)) := by
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (B * p.1 + A * p.2) % (A * B)) ↑(range A ×ˢ range B) := by
    rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq hxy
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hp hq
    have e : B * x + A * y ≡ B * x' + A * y' [MOD A * B] := hxy
    have e1 : B * x ≡ B * x' [MOD A] := by
      have := e.of_mul_right B
      unfold Nat.ModEq at this ⊢
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at this
    have e2 : A * y ≡ A * y' [MOD B] := by
      have := e.of_mul_left A
      unfold Nat.ModEq at this ⊢
      rwa [add_comm (B * x), add_comm (B * x'), Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at this
    have f1 := Nat.ModEq.cancel_left_of_coprime h e1
    have f2 := Nat.ModEq.cancel_left_of_coprime (Nat.coprime_comm.1 h) e2
    unfold Nat.ModEq at f1 f2
    rw [Nat.mod_eq_of_lt hp.1, Nat.mod_eq_of_lt hq.1] at f1
    rw [Nat.mod_eq_of_lt hp.2, Nat.mod_eq_of_lt hq.2] at f2
    rw [f1, f2]
  have himg : (range A ×ˢ range B).image (fun p : ℕ × ℕ => (B * p.1 + A * p.2) % (A * B)) = range (A * B) := by
    apply Finset.eq_of_subset_of_card_le
    · intro d hd
      obtain ⟨p, -, rfl⟩ := mem_image.1 hd
      exact mem_range.2 (Nat.mod_lt _ (Nat.mul_pos hA hB))
    · rw [card_image_of_injOn hinj, card_product, card_range, card_range, card_range]
  have := Finset.sum_image (f := F) hinj
  rw [himg, Finset.sum_product] at this
  exact this

/-- `epsD` of a natural number, by its class mod 4. -/
theorem epsD_nat (t : ℕ) : epsD (t : ℤ) = if t % 4 = 1 then 1 else I := by
  unfold epsD
  have : ((t : ℤ) % 4 = 1) ↔ t % 4 = 1 := by omega
  simp only [this]

theorem epsD_one {t : ℕ} (h : t % 4 = 1) : epsD (t : ℤ) = 1 := by rw [epsD_nat, if_pos h]

theorem epsD_three {t : ℕ} (h : t % 4 = 3) : epsD (t : ℤ) = I := by rw [epsD_nat, if_neg (by omega)]

/-- One term of Part 1. -/
theorem term_twist (n : ℤ) (a m x y : ℕ) (ha : 2 ≤ a) (hm : Odd m) :
    (if Nat.Coprime ((m * x + 2 ^ a * y) % (2 ^ a * m)) (2 ^ a * m) then
        kappa ((2 ^ a * m : ℕ) : ℤ) (((m * x + 2 ^ a * y) % (2 ^ a * m) : ℕ) : ℤ) *
          ee ((n : ℝ) * (((m * x + 2 ^ a * y) % (2 ^ a * m) : ℕ) : ℝ) / ((2 ^ a * m : ℕ) : ℝ))
      else 0) =
      (if Nat.Coprime x (2 ^ a) then kappa ((2 ^ a : ℕ) : ℤ) (x : ℤ) * ee ((n : ℝ) * (x : ℝ) / ((2 ^ a : ℕ) : ℝ))
        else 0) *
        ((epsD (m : ℤ))⁻¹ * ((jacobiSym (y : ℤ) m : ℂ) * ee ((n : ℝ) * (y : ℝ) / (m : ℝ)))) := by
  have ha0 : 0 < a := by omega
  have hm0 : 0 < m := hm.pos
  have h2a : 0 < 2 ^ a := by positivity
  have hc0 : 0 < 2 ^ a * m := Nat.mul_pos h2a hm0
  have : NeZero m := ⟨hm0.ne'⟩
  have h4a : 4 ∣ 2 ^ a := by
    have := pow_dvd_pow 2 ha
    simpa using this
  have h2m : Nat.Coprime (2 ^ a) m := Nat.Coprime.pow_left a (Nat.coprime_two_left.2 hm)
  have hev : Even (2 ^ a * y) := (Nat.even_pow.2 ⟨even_two, ha0.ne'⟩).mul_right y
  have hpow : 2 ^ a = 4 * 2 ^ (a - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    congr 1
    omega
  set D := m * x + 2 ^ a * y with hD
  have hDodd : Odd D ↔ Odd x := by
    rw [hD]
    constructor
    · intro h
      exact (Nat.odd_mul.1 ((Nat.odd_add.1 h).2 hev)).2
    · intro h
      exact Nat.odd_add.2 ⟨fun _ => hev, fun _ => Nat.odd_mul.2 ⟨hm, h⟩⟩
  have hcopD : Nat.Coprime (D % (2 ^ a * m)) (2 ^ a * m) ↔ Nat.Coprime D (2 ^ a * m) := by
    show Nat.gcd _ _ = 1 ↔ Nat.gcd _ _ = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm]
  have hcopD2 : Nat.Coprime D (2 ^ a * m) ↔ Odd x ∧ Nat.Coprime y m := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff ha0, Nat.coprime_two_right, hDodd, hD,
      Nat.coprime_mul_left_add_left, Nat.coprime_mul_iff_left]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h2m, h.2⟩⟩
  have hGx : Nat.Coprime x (2 ^ a) ↔ Odd x := by
    rw [Nat.coprime_pow_right_iff ha0, Nat.coprime_two_right]
  by_cases hx : Odd x
  swap
  · rw [if_neg (fun h => hx ((hcopD2.1 (hcopD.1 h)).1)), if_neg (fun h => hx (hGx.1 h)), zero_mul]
  by_cases hy : Nat.Coprime y m
  swap
  · have hj : jacobiSym (y : ℤ) m = 0 := by
      rw [jacobiSym.eq_zero_iff_not_coprime, Int.gcd_natCast_natCast]
      exact hy
    rw [if_neg (fun h => hy ((hcopD2.1 (hcopD.1 h)).2)), hj]
    simp
  have : NeZero x := ⟨hx.pos.ne'⟩
  have hcop : Nat.Coprime D (2 ^ a * m) := hcopD2.2 ⟨hx, hy⟩
  rw [if_pos (hcopD.2 hcop), if_pos (hGx.2 hx)]
  -- the kappa and the exponentials
  have hcZ : (0 : ℤ) < ((2 ^ a * m : ℕ) : ℤ) := by exact_mod_cast hc0
  have hc4 : (4 : ℤ) ∣ ((2 ^ a * m : ℕ) : ℤ) := by exact_mod_cast (dvd_mul_of_dvd_left h4a m)
  have hisc : IsCoprime ((2 ^ a * m : ℕ) : ℤ) ((D % (2 ^ a * m) : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (Nat.coprime_comm.1 (hcopD.2 hcop))
  have hk : kappa ((2 ^ a * m : ℕ) : ℤ) ((D % (2 ^ a * m) : ℕ) : ℤ) = kappa ((2 ^ a * m : ℕ) : ℤ) (D : ℤ) := by
    rw [← EisF.kappa_add_mul hcZ hc4 hisc ((D / (2 ^ a * m) : ℕ) : ℤ)]
    congr 1
    exact_mod_cast Nat.div_add_mod' D (2 ^ a * m)
  have hee : ee ((n : ℝ) * ((D % (2 ^ a * m) : ℕ) : ℝ) / ((2 ^ a * m : ℕ) : ℝ)) =
      ee ((n : ℝ) * (x : ℝ) / ((2 ^ a : ℕ) : ℝ)) * ee ((n : ℝ) * (y : ℝ) / (m : ℝ)) := by
    rw [ee_mod n D _ hc0, hD, ee_split n (2 ^ a) m x y h2a hm0]
  rw [hk, hee]
  -- the symbols
  have hDo : (D : ℤ) % 2 = 1 := by
    have := Nat.odd_iff.1 (hDodd.2 hx)
    omega
  have hmxo : ((m * x : ℕ) : ℤ) % 2 = 1 := by
    have h := Nat.odd_iff.1 (Nat.odd_mul.2 ⟨hm, hx⟩)
    generalize m * x = t at h ⊢
    omega
  have j2D : jacobiSym ((2 ^ a : ℕ) : ℤ) D = jacobiSym ((2 ^ a : ℕ) : ℤ) (m * x) := by
    have := jacobi_natAbs_congr (c := ((2 ^ a : ℕ) : ℤ)) (d := (D : ℤ)) (d' := ((m * x : ℕ) : ℤ))
      (by exact_mod_cast h2a) (by exact_mod_cast h4a) hDo hmxo ⟨-(y : ℤ), by rw [hD]; push_cast; ring⟩
    simpa only [Int.natAbs_natCast] using this
  have hA : jacobiSym ((2 ^ a * m : ℕ) : ℤ) D =
      jacobiSym ((2 ^ a : ℕ) : ℤ) m * jacobiSym ((2 ^ a : ℕ) : ℤ) x * jacobiSym (m : ℤ) D := by
    rw [Nat.cast_mul, jacobiSym.mul_left, j2D, jacobiSym.mul_right]
  have hB := jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.1 hm) (Nat.odd_iff.1 (hDodd.2 hx))
  have hC : jacobiSym (D : ℤ) m = jacobiSym ((2 ^ a : ℕ) : ℤ) m * jacobiSym (y : ℤ) m := by
    rw [← jacobiSym.mul_left]
    apply jacobiSym.mod_left'
    rw [hD]
    push_cast
    rw [add_comm, Int.add_mul_emod_self_left]
  have hsq : jacobiSym ((2 ^ a : ℕ) : ℤ) m ^ 2 = 1 :=
    jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact h2m)
  have hsqC : ((jacobiSym ((2 ^ a : ℕ) : ℤ) m : ℤ) : ℂ) ^ 2 = 1 := by exact_mod_cast hsq
  have hD4 : D % 4 = m % 4 * (x % 4) % 4 := by
    rw [hD, hpow, mul_assoc, Nat.add_mul_mod_self_left, Nat.mul_mod]
  simp only [kappa, Int.natAbs_natCast]
  rw [hA]
  set j2m := jacobiSym ((2 ^ a : ℕ) : ℤ) m
  set j2x := jacobiSym ((2 ^ a : ℕ) : ℤ) x
  set jym := jacobiSym (y : ℤ) m
  set ex := ee ((n : ℝ) * (x : ℝ) / ((2 ^ a : ℕ) : ℝ))
  set ey := ee ((n : ℝ) * (y : ℝ) / (m : ℝ))
  rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hm) with h1 | h1 <;>
    rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hx) with h2 | h2
  · have h3 : D % 4 = 1 := by rw [hD4, h1, h2]
    rw [if_neg (by omega)] at hB
    rw [← hB, hC, epsD_one h3, epsD_one h1, epsD_one h2]
    simp only [Int.cast_mul, inv_one]
    linear_combination ((j2x : ℂ) * jym * ex * ey) * hsqC
  · have h3 : D % 4 = 3 := by rw [hD4, h1, h2]
    rw [if_neg (by omega)] at hB
    rw [← hB, hC, epsD_three h3, epsD_one h1, epsD_three h2]
    simp only [Int.cast_mul, inv_one]
    linear_combination (I * j2x * jym * ex * ey) * hsqC
  · have h3 : D % 4 = 3 := by rw [hD4, h1, h2]
    rw [if_pos ⟨h1, h3⟩] at hB
    rw [← hB, hC, epsD_three h3, epsD_three h1, epsD_one h2]
    simp only [Int.cast_mul, Int.cast_neg, Complex.inv_I]
    linear_combination (-I * j2x * jym * ex * ey) * hsqC
  · have h3 : D % 4 = 1 := by rw [hD4, h1, h2]
    rw [if_neg (by omega)] at hB
    rw [← hB, hC, epsD_one h3, epsD_three h1, epsD_three h2]
    simp only [Int.cast_mul, Complex.inv_I]
    linear_combination ((j2x : ℂ) * jym * ex * ey) * hsqC + ((j2x : ℂ) * jym * ex * ey) * Complex.I_sq

/-- One term of Part 2. -/
theorem term_odd (n : ℤ) (m k x z : ℕ) (hm : Odd m) (hk : Odd k) :
    (jacobiSym (((k * x + m * z) % (m * k) : ℕ) : ℤ) (m * k) : ℂ) *
        ee ((n : ℝ) * (((k * x + m * z) % (m * k) : ℕ) : ℝ) / ((m * k : ℕ) : ℝ)) =
      ((jacobiSym (k : ℤ) m * jacobiSym (m : ℤ) k : ℤ) : ℂ) *
        (((jacobiSym (x : ℤ) m : ℂ) * ee ((n : ℝ) * (x : ℝ) / (m : ℝ))) *
          ((jacobiSym (z : ℤ) k : ℂ) * ee ((n : ℝ) * (z : ℝ) / (k : ℝ)))) := by
  have hm0 : 0 < m := hm.pos
  have hk0 : 0 < k := hk.pos
  have : NeZero m := ⟨hm0.ne'⟩
  have : NeZero k := ⟨hk0.ne'⟩
  have hJ : jacobiSym (((k * x + m * z) % (m * k) : ℕ) : ℤ) (m * k) =
      (jacobiSym (k : ℤ) m * jacobiSym (m : ℤ) k) * (jacobiSym (x : ℤ) m * jacobiSym (z : ℤ) k) := by
    have e0 : jacobiSym (((k * x + m * z) % (m * k) : ℕ) : ℤ) (m * k) =
        jacobiSym ((k * x + m * z : ℕ) : ℤ) (m * k) := by
      apply jacobiSym.mod_left'
      push_cast
      exact Int.emod_emod _ _
    have e1 : jacobiSym ((k * x + m * z : ℕ) : ℤ) m = jacobiSym (k : ℤ) m * jacobiSym (x : ℤ) m := by
      rw [← jacobiSym.mul_left]
      apply jacobiSym.mod_left'
      push_cast
      rw [Int.add_mul_emod_self_left]
    have e2 : jacobiSym ((k * x + m * z : ℕ) : ℤ) k = jacobiSym (m : ℤ) k * jacobiSym (z : ℤ) k := by
      rw [← jacobiSym.mul_left]
      apply jacobiSym.mod_left'
      push_cast
      rw [add_comm, Int.add_mul_emod_self_left]
    rw [e0, jacobiSym.mul_right, e1, e2]
    ring
  rw [hJ, ee_mod n _ _ (Nat.mul_pos hm0 hk0), ee_split n m k x z hm0 hk0]
  push_cast
  ring

/-- `ε_{mk}⁻¹ J(k | m) J(m | k) = ε_m⁻¹ ε_k⁻¹` for coprime odd `m, k` (quadratic reciprocity). -/
theorem eps_recip (m k : ℕ) (hm : Odd m) (hk : Odd k) (hmk : Nat.Coprime m k) :
    (epsD ((m * k : ℕ) : ℤ))⁻¹ * ((jacobiSym (k : ℤ) m * jacobiSym (m : ℤ) k : ℤ) : ℂ) =
      (epsD (m : ℤ))⁻¹ * (epsD (k : ℤ))⁻¹ := by
  have hr := jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.1 hk) (Nat.odd_iff.1 hm)
  have hsq : jacobiSym (m : ℤ) k ^ 2 = 1 := jacobiSym.sq_one (by rw [Int.gcd_natCast_natCast]; exact hmk)
  have hsqC : ((jacobiSym (m : ℤ) k : ℤ) : ℂ) ^ 2 = 1 := by exact_mod_cast hsq
  set j := jacobiSym (m : ℤ) k
  rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hm) with h1 | h1 <;>
    rcases Nat.odd_mod_four_iff.1 (Nat.odd_iff.1 hk) with h2 | h2
  · have h3 : m * k % 4 = 1 := by rw [Nat.mul_mod, h1, h2]
    rw [if_neg (by omega)] at hr
    rw [← hr, epsD_one h3, epsD_one h1, epsD_one h2]
    simp only [Int.cast_mul, inv_one]
    linear_combination hsqC
  · have h3 : m * k % 4 = 3 := by rw [Nat.mul_mod, h1, h2]
    rw [if_neg (by omega)] at hr
    rw [← hr, epsD_three h3, epsD_one h1, epsD_three h2]
    simp only [Int.cast_mul, inv_one]
    linear_combination I⁻¹ * hsqC
  · have h3 : m * k % 4 = 3 := by rw [Nat.mul_mod, h1, h2]
    rw [if_neg (by omega)] at hr
    rw [← hr, epsD_three h3, epsD_three h1, epsD_one h2]
    simp only [Int.cast_mul, inv_one]
    linear_combination I⁻¹ * hsqC
  · have h3 : m * k % 4 = 1 := by rw [Nat.mul_mod, h1, h2]
    rw [if_pos ⟨h2, h1⟩] at hr
    rw [← hr, epsD_one h3, epsD_three h1, epsD_three h2]
    simp only [Int.cast_mul, Int.cast_neg, inv_one, Complex.inv_I]
    linear_combination (-1 : ℂ) * hsqC - Complex.I_sq

end GaussTwistAux

open GaussTwistAux

/-- **Part 1.** `K(n, 2^a m) = K(n, 2^a) g(n, m)` for `a ≥ 2` and `m` odd. -/
theorem gaussK_twist (n : ℤ) (a m : ℕ) (ha : 2 ≤ a) (hm : Odd m) :
    gaussK n (2 ^ a * m) = gaussK n (2 ^ a) * oddG n m := by
  have hm0 : 0 < m := hm.pos
  have h2a : 0 < 2 ^ a := by positivity
  have hcop : Nat.Coprime (2 ^ a) m := Nat.Coprime.pow_left a (Nat.coprime_two_left.2 hm)
  have key : (∑ d ∈ range (2 ^ a * m), if Nat.Coprime d (2 ^ a * m) then
        kappa ((2 ^ a * m : ℕ) : ℤ) (d : ℤ) * ee ((n : ℝ) * (d : ℝ) / ((2 ^ a * m : ℕ) : ℝ)) else 0) =
      (∑ x ∈ range (2 ^ a), if Nat.Coprime x (2 ^ a) then
        kappa ((2 ^ a : ℕ) : ℤ) (x : ℤ) * ee ((n : ℝ) * (x : ℝ) / ((2 ^ a : ℕ) : ℝ)) else 0) *
      ((epsD (m : ℤ))⁻¹ * ∑ y ∈ range m, (jacobiSym (y : ℤ) m : ℂ) * ee ((n : ℝ) * (y : ℝ) / (m : ℝ))) := by
    rw [sum_range_mul h2a hm0 hcop, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact term_twist n a m x y ha hm
  unfold gaussK oddG
  rw [Finset.sum_filter, Finset.sum_filter]
  exact key

/-- **Part 2.** `g(n, m k) = g(n, m) g(n, k)` for coprime odd `m, k`. -/
theorem oddG_mul (n : ℤ) (m k : ℕ) (hm : Odd m) (hk : Odd k) (hmk : Nat.Coprime m k) :
    oddG n (m * k) = oddG n m * oddG n k := by
  have hm0 : 0 < m := hm.pos
  have hk0 : 0 < k := hk.pos
  have key : ∑ y ∈ range (m * k), (jacobiSym (y : ℤ) (m * k) : ℂ) * ee ((n : ℝ) * (y : ℝ) / ((m * k : ℕ) : ℝ)) =
      ((jacobiSym (k : ℤ) m * jacobiSym (m : ℤ) k : ℤ) : ℂ) *
        ((∑ x ∈ range m, (jacobiSym (x : ℤ) m : ℂ) * ee ((n : ℝ) * (x : ℝ) / (m : ℝ))) *
          (∑ z ∈ range k, (jacobiSym (z : ℤ) k : ℂ) * ee ((n : ℝ) * (z : ℝ) / (k : ℝ)))) := by
    rw [sum_range_mul hm0 hk0 hmk, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    exact term_odd n m k x z hm hk
  have final : (epsD ((m * k : ℕ) : ℤ))⁻¹ *
        ∑ y ∈ range (m * k), (jacobiSym (y : ℤ) (m * k) : ℂ) * ee ((n : ℝ) * (y : ℝ) / ((m * k : ℕ) : ℝ)) =
      ((epsD (m : ℤ))⁻¹ * ∑ x ∈ range m, (jacobiSym (x : ℤ) m : ℂ) * ee ((n : ℝ) * (x : ℝ) / (m : ℝ))) *
        ((epsD (k : ℤ))⁻¹ * ∑ z ∈ range k, (jacobiSym (z : ℤ) k : ℂ) * ee ((n : ℝ) * (z : ℝ) / (k : ℝ))) := by
    rw [key, ← mul_assoc, eps_recip m k hm hk hmk]
    ring
  exact final

/-- **`GaussTwist`**, the first piece of `GaussInterface.lean`, with nothing assumed. -/
theorem gaussTwist : GaussTwist := ⟨gaussK_twist, oddG_mul⟩

end RH.GravityLaw.SymSqEntireProof.Shimura

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.gaussK_twist
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.oddG_mul
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.gaussTwist
