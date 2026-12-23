import Vendor.Whole.Dec22.HartnollAdelic.CMEpochs
import Vendor.Whole.Dec14.FreyStitch.Deuring
import Vendor.Whole.Dec14.FreyStitch.SpinCircle
import Vendor.Nov22.ErgoTemp

/-!
# The Schwarzschild epoch is supersingular exactly at the primes `ℓ ≡ 3 mod 4`

The Schwarzschild epoch of the BKL map is `u = 1` (`kasner_one`, `schwarzschild_j`, `schwarzschild_next`). Its Legendre curve
`y² = x(x − 1)(x + 1) = x³ − x` is `RH.FreyStitch.freyAB 1 1` (`schwarzschild_curve`).

* `hasse_schwarzschild`: over any commutative ring its Hasse invariant at `2m + 1` is `4ᵐ (−1)^{m − m/2} C(m, m/2)` for even `m`,
  and `0` for odd `m`: `(x³ − x)ᵐ = xᵐ (x² − 1)ᵐ` has only the powers `x^{m + 2k}`.
* `schwarzschild_hasse_eq_zero_iff`: over `𝔽_ℓ`, `ℓ` an odd prime, the Hasse invariant vanishes exactly when `ℓ ≡ 3 mod 4`.
* `schwarzschild_supersingular_iff_inert`: equivalently, exactly when `−1` is not a square mod `ℓ`, the primes inert in `ℤ[i]`.
* `schwarzschild_trace_dvd_iff`: `ℓ ∣ a_ℓ = ℓ + 1 − #E(𝔽_ℓ)` exactly when `ℓ ≡ 3 mod 4`.
* `schwarzschild_noTorsion`: for `ℓ ≡ 3 mod 4`, no nonzero point of `E(𝔽_ℓ)` has order `ℓ`.
* `schwarzschild_trace_eq_zero`: for `ℓ ≡ 3 mod 4`, `ℓ ≥ 5`, `a_ℓ = 0` (with `hasse_bound`).
* `schwarzschild_ergo_equator`: at such `ℓ` the epoch's matter frequency `a_ℓ` puts the ergosurface of the prime's Kerr hole
  (`RH.ErgoTemp.ergo_sq_eq_vendored`) at `2M`, the static limit on the equator.

Why it is here: it joins the Schwarzschild epoch of Hartnoll–Zhiboedov's interior (`RH.BilliardBound`) to the Hasse invariant,
point count and trace of `RH.FreyStitch` at every odd prime, and to the ergosphere of `RH.ErgoTemp`. No route uses it.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open Polynomial RH.FreyStitch

/-- **The Schwarzschild epoch's curve**: Legendre's curve `y² = x(x − 1)(x + 1)` at `λ = −1` is the Frey curve `E_{1,1}`. -/
theorem schwarzschild_curve {K : Type*} [Field K] :
    RH.CMCorners.legendreCurve (-1 : K) = freyAB 1 1 ∧ WeierstrassCurve.legendreCurve (-1 : K) = freyAB 1 1 := by
  refine ⟨?_, by rw [legendreCurve_eq_freyAB, neg_neg]⟩
  simp only [RH.CMCorners.legendreCurve, freyAB]
  congr 1 <;> ring

/-- **The Hasse invariant of `y² = x³ − x`**: at `2m + 1` it is `4ᵐ (−1)^{m − m/2} C(m, m/2)` if `m` is even, `0` if odd. -/
theorem hasse_schwarzschild {R : Type*} [CommRing R] (m : ℕ) :
    (freyAB (1 : R) 1).hasseInvariant (2 * m + 1) =
      4 ^ m * (if 2 ∣ m then (-1) ^ (m - m / 2) * (m.choose (m / 2) : R) else 0) := by
  have e : (freyAB (1 : R) 1).twoTorsionPolynomial.toPoly = C 4 * (X ^ 1 * expand R 2 (X + C (-1))) := by
    rw [twoTorsion_freyAB]
    simp only [map_add, map_neg, map_one, expand_X, pow_one]
    ring
  rw [WeierstrassCurve.hasseInvariant, e, show (2 * m + 1 - 1) / 2 = m by omega, show 2 * m + 1 - 1 = m + m by omega,
    mul_pow, ← C_pow, coeff_C_mul, mul_pow, ← pow_mul, one_mul, ← map_pow, coeff_X_pow_mul', if_pos le_add_self,
    Nat.add_sub_cancel, coeff_expand two_pos, coeff_X_add_C_pow]

/-- An odd prime is `2m + 1` with `m < ℓ`. -/
private theorem odd_prime_eq {ℓ : ℕ} (hℓ : ℓ.Prime) (h2 : ℓ ≠ 2) : ∃ m, ℓ = 2 * m + 1 := by
  obtain ⟨m, hm⟩ := hℓ.odd_of_ne_two h2
  exact ⟨m, hm⟩

private theorem two_ne_zero_zmod {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (h2 : ℓ ≠ 2) : (2 : ZMod ℓ) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact h2 ((Nat.prime_dvd_prime_iff_eq hℓ.out Nat.prime_two).1 h')

/-- **Supersingular exactly at `ℓ ≡ 3 mod 4`**: over `𝔽_ℓ`, `ℓ` an odd prime, the Hasse invariant of `y² = x³ − x` vanishes
exactly when `ℓ % 4 = 3`. -/
theorem schwarzschild_hasse_eq_zero_iff {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (h2 : ℓ ≠ 2) :
    (freyAB (1 : ZMod ℓ) 1).hasseInvariant ℓ = 0 ↔ ℓ % 4 = 3 := by
  obtain ⟨m, hm⟩ := odd_prime_eq hℓ.out h2
  have key := hasse_schwarzschild (R := ZMod ℓ) m
  rw [← hm] at key
  rw [key]
  have h4 : (4 : ZMod ℓ) ^ m ≠ 0 := pow_ne_zero _ (four_ne_zero_zmod h2)
  split_ifs with hdiv
  · constructor
    · intro h
      exfalso
      rcases mul_eq_zero.1 h with h | h
      · exact h4 h
      rcases mul_eq_zero.1 h with h | h
      · exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero) h
      · rw [ZMod.natCast_eq_zero_iff] at h
        have hdvd : m.choose (m / 2) ∣ m.factorial :=
          ⟨(m / 2).factorial * (m - m / 2).factorial, by
            rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial (Nat.div_le_self m 2)]⟩
        have := (hℓ.out.dvd_factorial).1 (h.trans hdvd)
        omega
    · intro h
      obtain ⟨k, hk⟩ := hdiv
      omega
  · simp only [mul_zero, true_iff]
    omega

/-- **Deuring's criterion for `ℤ[i]`, by hand**: `y² = x³ − x` is supersingular at the odd prime `ℓ` exactly when `−1` is not
a square mod `ℓ`, that is when `ℓ` is inert in `ℤ[i]`. -/
theorem schwarzschild_supersingular_iff_inert {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) :
    (freyAB (1 : ZMod ℓ) 1).hasseInvariant ℓ = 0 ↔ ¬ IsSquare (-1 : ZMod ℓ) := by
  rw [schwarzschild_hasse_eq_zero_iff h2, ZMod.exists_sq_eq_neg_one_iff, not_not]

/-- The discriminant of `y² = x³ − x` over `𝔽_ℓ` is `64 ≠ 0`. -/
theorem schwarzschild_Δ {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) : (freyAB (1 : ZMod ℓ) 1).Δ ≠ 0 := by
  rw [freyAB_Δ, show (16 : ZMod ℓ) * (1 * 1 * (1 + 1)) ^ 2 = 2 ^ 6 by norm_num]
  exact pow_ne_zero _ (two_ne_zero_zmod h2)

theorem schwarzschild_isElliptic {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) : (freyAB (1 : ZMod ℓ) 1).IsElliptic :=
  (WeierstrassCurve.isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr (schwarzschild_Δ h2))

/-- **`ℓ ∣ a_ℓ` exactly at `ℓ ≡ 3 mod 4`**, `a_ℓ = ℓ + 1 − #E(𝔽_ℓ)`. -/
theorem schwarzschild_trace_dvd_iff {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) :
    (ℓ : ℤ) ∣ ((ℓ : ℤ) + 1 - (Nat.card (freyAB (1 : ZMod ℓ) 1).toAffine.Point : ℤ)) ↔ ℓ % 4 = 3 := by
  have hΔ : (freyAB ((1 : ℤ) : ZMod ℓ) ((1 : ℤ) : ZMod ℓ)).Δ ≠ 0 := by
    simpa only [Int.cast_one] using schwarzschild_Δ (ℓ := ℓ) h2
  have h := freyAB_trace_dvd_iff h2 1 1 hΔ
  rw [← freyAB_hasse_eq_zero_iff h2 1 1] at h
  simp only [Int.cast_one] at h
  rw [h, schwarzschild_hasse_eq_zero_iff h2]

/-- **No `ℓ`-torsion at `ℓ ≡ 3 mod 4`**: no nonzero point of `y² = x³ − x` over `𝔽_ℓ` has order `ℓ`. -/
theorem schwarzschild_noTorsion {ℓ : ℕ} [Fact ℓ.Prime] (h2 : ℓ ≠ 2) (h3 : ℓ % 4 = 3) :
    ∀ P : (freyAB (1 : ZMod ℓ) 1).toAffine.Point, ℓ • P = 0 → P = 0 := by
  have := schwarzschild_isElliptic (ℓ := ℓ) h2
  refine noTorsion_of_hasse_eq_zero h2 _ ?_
  rw [ZMod.card]
  exact (schwarzschild_hasse_eq_zero_iff h2).2 h3

/-- **`a_ℓ = 0` at `ℓ ≡ 3 mod 4`, `ℓ ≥ 5`**: `ℓ` divides the trace and Hasse's bound `a_ℓ² ≤ 4ℓ < ℓ²` leaves only `0`. -/
theorem schwarzschild_trace_eq_zero {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (h5 : 5 ≤ ℓ) (h3 : ℓ % 4 = 3) :
    (freyAB (1 : ZMod ℓ) 1).traceOfFrobenius = 0 := by
  have h2 : ℓ ≠ 2 := by omega
  have := schwarzschild_isElliptic (ℓ := ℓ) h2
  have hb := hasse_bound (freyAB (1 : ZMod ℓ) 1)
  rw [Nat.card_zmod] at hb
  have hdvd := (schwarzschild_trace_dvd_iff h2).2 h3
  have e : (freyAB (1 : ZMod ℓ) 1).traceOfFrobenius =
      (ℓ : ℤ) + 1 - (Nat.card (freyAB (1 : ZMod ℓ) 1).toAffine.Point : ℤ) := by
    simp [WeierstrassCurve.traceOfFrobenius, WeierstrassCurve.card]
  rw [← e] at hdvd
  obtain ⟨k, hk⟩ := hdvd
  rw [hk] at hb ⊢
  have hl : (5 : ℤ) ≤ ℓ := by exact_mod_cast h5
  rcases eq_or_ne k 0 with h | h
  · rw [h, mul_zero]
  · exfalso
    have hk1 : 1 ≤ k ^ 2 := by
      have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      omega
    have hl0 : (0 : ℤ) ≤ ℓ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hk1 (sq_nonneg (ℓ : ℤ)), mul_pow (ℓ : ℤ) k 2]

/-- **The epoch on the ergosphere's equator**: for `ℓ ≡ 3 mod 4`, `ℓ ≥ 5`, the matter frequency `a_ℓ` of the Schwarzschild
epoch puts the ergosurface `M + √(M² − a²c²)` of the prime's Kerr hole (`M = (ℓ + 1)/4`, `a = √ℓ/2`, `c = a_ℓ/(2√ℓ)`) at
`2M`, the static limit on the equator. -/
theorem schwarzschild_ergo_equator {ℓ : ℕ} [Fact ℓ.Prime] (h5 : 5 ≤ ℓ) (h3 : ℓ % 4 = 3) :
    ((ℓ : ℝ) + 1) / 4 + Real.sqrt ((((ℓ : ℝ) + 1) / 4) ^ 2 - (Real.sqrt ℓ / 2) ^ 2 *
      (((freyAB (1 : ZMod ℓ) 1).traceOfFrobenius : ℝ) / (2 * Real.sqrt ℓ)) ^ 2) = 2 * (((ℓ : ℝ) + 1) / 4) := by
  have hpos : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  rw [RH.ErgoTemp.ergo_sq_eq_vendored hpos, schwarzschild_trace_eq_zero h5 h3, Int.cast_zero,
    show ((ℓ : ℝ) + 1) ^ 2 - 0 ^ 2 = ((ℓ : ℝ) + 1) ^ 2 by ring,
    show ((ℓ : ℝ) + 1) ^ 2 / 16 = (((ℓ : ℝ) + 1) / 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  ring

end RH.BilliardBound
