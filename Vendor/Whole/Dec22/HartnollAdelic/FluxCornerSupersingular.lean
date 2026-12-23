import Vendor.Whole.Dec22.HartnollAdelic.SchwarzschildSupersingular

/-!
# The flux corner `j = 0` is supersingular exactly at the primes `ℓ ≡ 2 mod 3`

The eight M-theory fluxes of `RH.FluxQuaternion` satisfy `q² = q − 1` (`flux_corner`), the `j = 0` corner. Here the curve of
that corner, `y² = x³ + 1` (`fluxCurve`).

* `fluxCurve_equation`, `fluxCurve_Δ`, `fluxCurve_j`: it is `y² = x³ + 1`, with discriminant `−432` and `j = 0`.
* `jLegendre_flux`: a root `w` of the flux equation `w² = w − 1` has Legendre `j(w) = 0`, and `u = −w` is where `kasner`'s
  denominator `1 + u + u²` vanishes (`kasner_den_flux`): the corner is no real epoch.
* `flux_automorphism`: for `w² = w − 1`, `w³ = −1`, `w⁶ = 1`, and `(x, y) ↦ (w² x, −y)` maps the curve to itself.
* `hasse_flux`: over any commutative ring its Hasse invariant at `2m + 1` is `4ᵐ C(m, 2m/3)` if `3 ∣ 2m`, and `0` otherwise, since
  `(x³ + 1)ᵐ` carries only the powers `x^{3k}`.
* `flux_hasse_eq_zero_iff`: over `𝔽_ℓ`, `ℓ ≥ 5` prime, the Hasse invariant vanishes exactly when `ℓ ≡ 2 mod 3`.
* `flux_no_corner_point`: for `ℓ ≡ 2 mod 3` no `w ∈ 𝔽_ℓ` has `w² = w − 1`, so the automorphism is not defined over `𝔽_ℓ`.
* `flux_trace_dvd_iff`, `flux_noTorsion`, `flux_trace_eq_zero`: `ℓ ∣ a_ℓ` exactly when `ℓ ≡ 2 mod 3`; there `E(𝔽_ℓ)` has no point
  of order `ℓ`, and `a_ℓ = 0` (`hasse_bound`).
* `flux_ergo_equator`: at those primes the corner's matter frequency puts the ergosurface of the prime's Kerr hole at `2M`.

Why it is here: it joins the flux corner of `RH.FluxQuaternion` to the Hasse invariant, point count and trace of
`RH.FreyStitch` at every prime, and to the ergosphere of `RH.ErgoTemp`, as `SchwarzschildSupersingular` does for `j = 1728`.
No route uses it.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open Polynomial RH.FreyStitch

/-- The curve of the flux corner, `y² = x³ + 1`. -/
def fluxCurve (R : Type*) [CommRing R] : WeierstrassCurve R := ⟨0, 0, 0, 0, 1⟩

theorem fluxCurve_equation {R : Type*} [CommRing R] (x y : R) :
    (fluxCurve R).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + 1 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [fluxCurve]

theorem fluxCurve_Δ {R : Type*} [CommRing R] : (fluxCurve R).Δ = -432 := by
  simp only [fluxCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

theorem fluxCurve_c₄ {R : Type*} [CommRing R] : (fluxCurve R).c₄ = 0 := by
  simp only [fluxCurve, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

/-- **`j = 0`.** -/
theorem fluxCurve_j {K : Type*} [Field K] [(fluxCurve K).IsElliptic] : (fluxCurve K).j = 0 := by
  rw [WeierstrassCurve.j, fluxCurve_c₄]
  simp

/-- **The corner is Legendre's `j = 0`**: `w² = w − 1` gives `j(w) = 0`. -/
theorem jLegendre_flux {K : Type*} [Field K] {w : K} (hw : w ^ 2 = w - 1) : RH.CMCorners.jLegendre w = 0 := by
  unfold RH.CMCorners.jLegendre
  rw [show w ^ 2 - w + 1 = 0 by linear_combination hw]
  simp

/-- **No real epoch**: for `w² = w − 1`, `u = −w` makes `kasner`'s denominator `1 + u + u²` vanish. -/
theorem kasner_den_flux {R : Type*} [CommRing R] {w : R} (hw : w ^ 2 = w - 1) : 1 + -w + (-w) ^ 2 = 0 := by
  linear_combination hw

/-- **The corner's symmetry**: for `w² = w − 1`, `w³ = −1`, `w⁶ = 1`, and `(x, y) ↦ (w² x, −y)` keeps `y² = x³ + 1`. -/
theorem flux_automorphism {R : Type*} [CommRing R] {w : R} (hw : w ^ 2 = w - 1) {x y : R}
    (h : (fluxCurve R).toAffine.Equation x y) :
    (fluxCurve R).toAffine.Equation (w ^ 2 * x) (-y) ∧ w ^ 3 = -1 ∧ w ^ 6 = 1 := by
  have h3 : w ^ 3 = -1 := by linear_combination (w + 1) * hw
  have h6 : w ^ 6 = 1 := by
    rw [show w ^ 6 = (w ^ 3) ^ 2 by ring, h3]
    ring
  refine ⟨?_, h3, h6⟩
  rw [fluxCurve_equation] at h ⊢
  rw [neg_sq, h, mul_pow, ← pow_mul, h6]
  ring

/-- **The Hasse invariant of `y² = x³ + 1`**: at `2m + 1` it is `4ᵐ C(m, 2m/3)` if `3 ∣ 2m`, else `0`. -/
theorem hasse_flux {R : Type*} [CommRing R] (m : ℕ) :
    (fluxCurve R).hasseInvariant (2 * m + 1) = 4 ^ m * (if 3 ∣ 2 * m then (m.choose (2 * m / 3) : R) else 0) := by
  have e : (fluxCurve R).twoTorsionPolynomial.toPoly = C 4 * expand R 3 (X + C 1) := by
    simp only [WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, fluxCurve, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, map_add, expand_X, expand_C]
    simp only [mul_zero, add_zero, map_zero, zero_mul, C_1]
    rw [show (0 : R) ^ 2 = 0 by ring, show (4 : R) * 1 = 4 by ring]
    simp only [map_zero, zero_mul, add_zero]
    ring
  rw [WeierstrassCurve.hasseInvariant, e, show (2 * m + 1 - 1) / 2 = m by omega,
    show 2 * m + 1 - 1 = 2 * m by omega, mul_pow, ← C_pow, coeff_C_mul, ← map_pow, coeff_expand (by norm_num : 0 < 3),
    coeff_X_add_C_pow]
  simp

private theorem not_dvd_small {ℓ : ℕ} (h5 : 5 ≤ ℓ) {n : ℕ} (hn : n = 2 ∨ n = 3) : ¬ ℓ ∣ n := by
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

/-- **Supersingular exactly at `ℓ ≡ 2 mod 3`**: over `𝔽_ℓ`, `ℓ ≥ 5` prime, the Hasse invariant of `y² = x³ + 1` vanishes exactly
when `ℓ % 3 = 2`. -/
theorem flux_hasse_eq_zero_iff {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (h5 : 5 ≤ ℓ) :
    (fluxCurve (ZMod ℓ)).hasseInvariant ℓ = 0 ↔ ℓ % 3 = 2 := by
  obtain ⟨m, hm⟩ := hℓ.out.odd_of_ne_two (by omega)
  have key := hasse_flux (R := ZMod ℓ) m
  rw [← hm] at key
  rw [key]
  have h4 : (4 : ZMod ℓ) ^ m ≠ 0 := pow_ne_zero _ (four_ne_zero_zmod (by omega))
  have h3 : ℓ % 3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hℓ.out).1 (Nat.dvd_of_mod_eq_zero h)
    omega
  split_ifs with hdiv
  · constructor
    · intro h
      exfalso
      rcases mul_eq_zero.1 h with h | h
      · exact h4 h
      · rw [ZMod.natCast_eq_zero_iff] at h
        have hdvd : m.choose (2 * m / 3) ∣ m.factorial :=
          ⟨(2 * m / 3).factorial * (m - 2 * m / 3).factorial, by
            rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial (by omega)]⟩
        have := (hℓ.out.dvd_factorial).1 (h.trans hdvd)
        omega
    · intro h
      omega
  · simp only [mul_zero, true_iff]
    omega

/-- **The corner has no point over `𝔽_ℓ` at those primes**: for `ℓ ≡ 2 mod 3`, `ℓ ≥ 5`, no `w ∈ 𝔽_ℓ` has `w² = w − 1`. -/
theorem flux_no_corner_point {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (h5 : 5 ≤ ℓ) (h2 : ℓ % 3 = 2) :
    ∀ w : ZMod ℓ, w ^ 2 ≠ w - 1 := by
  intro w hw
  have h3 : w ^ 3 = -1 := by linear_combination (w + 1) * hw
  have h6 : w ^ 6 = 1 := by
    rw [show w ^ 6 = (w ^ 3) ^ 2 by ring, h3]
    ring
  have hw0 : w ≠ 0 := by
    rintro rfl
    have : (0 : ZMod ℓ) = 1 := by linear_combination -h3
    exact zero_ne_one this
  have hodd := hℓ.out.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ : ∃ k, ℓ - 1 = 6 * k + 4 := ⟨(ℓ - 5) / 6, by obtain ⟨r, hr⟩ := hodd; omega⟩
  have hF := ZMod.pow_card_sub_one_eq_one hw0
  rw [hk, pow_add, pow_mul, h6, one_pow, one_mul, show w ^ 4 = w * w ^ 3 by ring, h3] at hF
  have hw1 : w = -1 := by linear_combination -hF
  rw [hw1] at hw
  have h30 : ((3 : ℕ) : ZMod ℓ) = 0 := by
    push_cast
    linear_combination hw
  rw [ZMod.natCast_eq_zero_iff] at h30
  exact not_dvd_small h5 (Or.inr rfl) h30

/-- The discriminant `−432` is a unit over `𝔽_ℓ`, `ℓ ≥ 5`. -/
theorem flux_isElliptic {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (h5 : 5 ≤ ℓ) : (fluxCurve (ZMod ℓ)).IsElliptic := by
  refine (WeierstrassCurve.isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr ?_)
  rw [fluxCurve_Δ]
  intro h
  have h' : ((432 : ℕ) : ZMod ℓ) = 0 := by
    push_cast
    linear_combination -h
  rw [ZMod.natCast_eq_zero_iff, show (432 : ℕ) = 2 ^ 4 * 3 ^ 3 by norm_num] at h'
  rcases (Nat.Prime.dvd_mul hℓ.out).1 h' with h | h
  · exact not_dvd_small h5 (Or.inl rfl) (hℓ.out.dvd_of_dvd_pow h)
  · exact not_dvd_small h5 (Or.inr rfl) (hℓ.out.dvd_of_dvd_pow h)

/-- The trace of Frobenius is the Hasse invariant mod `ℓ`. -/
theorem flux_trace_cast {ℓ : ℕ} [Fact ℓ.Prime] (h5 : 5 ≤ ℓ) :
    ((fluxCurve (ZMod ℓ)).traceOfFrobenius : ZMod ℓ) = (fluxCurve (ZMod ℓ)).hasseInvariant ℓ := by
  have := flux_isElliptic (ℓ := ℓ) h5
  have hc : ringChar (ZMod ℓ) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hN := natCard_points hc (fluxCurve (ZMod ℓ))
  rw [ZMod.card] at hN
  simp only [WeierstrassCurve.traceOfFrobenius, WeierstrassCurve.card, Nat.card_zmod]
  push_cast
  rw [hN, ZMod.natCast_self]
  ring

/-- **`ℓ ∣ a_ℓ` exactly at `ℓ ≡ 2 mod 3`.** -/
theorem flux_trace_dvd_iff {ℓ : ℕ} [Fact ℓ.Prime] (h5 : 5 ≤ ℓ) :
    (ℓ : ℤ) ∣ (fluxCurve (ZMod ℓ)).traceOfFrobenius ↔ ℓ % 3 = 2 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, flux_trace_cast h5, flux_hasse_eq_zero_iff h5]

/-- **No `ℓ`-torsion at `ℓ ≡ 2 mod 3`.** -/
theorem flux_noTorsion {ℓ : ℕ} [Fact ℓ.Prime] (h5 : 5 ≤ ℓ) (h2 : ℓ % 3 = 2) :
    ∀ P : (fluxCurve (ZMod ℓ)).toAffine.Point, ℓ • P = 0 → P = 0 := by
  have := flux_isElliptic (ℓ := ℓ) h5
  refine noTorsion_of_hasse_eq_zero (by omega) _ ?_
  rw [ZMod.card]
  exact (flux_hasse_eq_zero_iff h5).2 h2

/-- **`a_ℓ = 0` at `ℓ ≡ 2 mod 3`, `ℓ ≥ 5`.** -/
theorem flux_trace_eq_zero {ℓ : ℕ} [Fact ℓ.Prime] (h5 : 5 ≤ ℓ) (h2 : ℓ % 3 = 2) :
    (fluxCurve (ZMod ℓ)).traceOfFrobenius = 0 := by
  have := flux_isElliptic (ℓ := ℓ) h5
  have hb := hasse_bound (fluxCurve (ZMod ℓ))
  rw [Nat.card_zmod] at hb
  obtain ⟨k, hk⟩ := (flux_trace_dvd_iff h5).2 h2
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

/-- **The flux corner on the ergosphere's equator**: for `ℓ ≡ 2 mod 3`, `ℓ ≥ 5`, its matter frequency `a_ℓ` puts the
ergosurface `M + √(M² − a²c²)` of the prime's Kerr hole at `2M`. -/
theorem flux_ergo_equator {ℓ : ℕ} [Fact ℓ.Prime] (h5 : 5 ≤ ℓ) (h2 : ℓ % 3 = 2) :
    ((ℓ : ℝ) + 1) / 4 + Real.sqrt ((((ℓ : ℝ) + 1) / 4) ^ 2 - (Real.sqrt ℓ / 2) ^ 2 *
      (((fluxCurve (ZMod ℓ)).traceOfFrobenius : ℝ) / (2 * Real.sqrt ℓ)) ^ 2) = 2 * (((ℓ : ℝ) + 1) / 4) := by
  have hpos : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  rw [RH.ErgoTemp.ergo_sq_eq_vendored hpos, flux_trace_eq_zero h5 h2, Int.cast_zero,
    show ((ℓ : ℝ) + 1) ^ 2 - 0 ^ 2 = ((ℓ : ℝ) + 1) ^ 2 by ring,
    show ((ℓ : ℝ) + 1) ^ 2 / 16 = (((ℓ : ℝ) + 1) / 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  ring

end RH.BilliardBound
