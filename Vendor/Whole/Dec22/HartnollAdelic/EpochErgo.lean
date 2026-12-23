import Vendor.Whole.Dec22.HartnollAdelic.SchwarzschildSupersingular

/-!
# Every Kasner epoch is matter in every prime's ergoregion

An epoch with Kasner parameter `u` has the Legendre curve `y² = x(x − 1)(x + u)`, `WeierstrassCurve.legendreCurve (−u)`, with
`j = jLegendre (−u)` (`kasner_cubic`, `legendre_neg_j`).

* `legendre_isElliptic`: over a field of characteristic `≠ 2`, `y² = x(x − 1)(x − t)` is elliptic for `t ≠ 0, 1`.
* `legendre_in_ergoregion`: over a finite field with `q` elements, the trace of Frobenius `λ` of such a curve puts the
  ergosurface of the `q`-hole (`M = (q + 1)/4`, `a = √q/2`, `c = λ/(2√q)`) at or outside its outer horizon
  (`M² − a²c² ≥ M² − a²`). This is Hasse's bound (`RH.FreyStitch.hasse_bound`) read through `ergo_outside_iff_ramanujan`.
* `epoch_in_ergoregion`: for an integer epoch `u` and an odd prime `ℓ` dividing neither `u` nor `u + 1`, the epoch's curve over
  `𝔽_ℓ` is matter in the ergoregion of `ℓ`'s Kerr hole.

Why it is here: it joins the Kasner epochs of Hartnoll–Zhiboedov's interior (`kasner`, `RH.BilliardBound`) to the ergosphere
of `RH.ErgoTemp` at every prime, through `RH.FreyStitch`. No route uses it.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open RH.FreyStitch

/-- **Legendre's curve is elliptic** for `t ≠ 0, 1`, away from characteristic `2`. -/
theorem legendre_isElliptic {k : Type*} [Field k] (h2 : (2 : k) ≠ 0) {t : k} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    (WeierstrassCurve.legendreCurve t).IsElliptic := by
  rw [legendreCurve_eq_freyAB]
  refine (WeierstrassCurve.isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr ?_)
  rw [freyAB_Δ, show (16 : k) = 2 ^ 4 by norm_num]
  refine mul_ne_zero (pow_ne_zero 4 h2) (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero one_ne_zero (neg_ne_zero.2 h0)) ?_))
  intro h
  exact h1 (by linear_combination -h)

/-- **Hasse's bound puts the curve in the ergoregion**: over a finite field with `q` elements, for `t ≠ 0, 1`, the trace
`λ` of `y² = x(x − 1)(x − t)` has `M² − a²(λ/(2√q))² ≥ M² − a²` for the `q`-hole `M = (q + 1)/4`, `a = √q/2`. -/
theorem legendre_in_ergoregion {k : Type} [Field k] [Finite k] (h2 : (2 : k) ≠ 0) {t : k} (h0 : t ≠ 0) (h1 : t ≠ 1) :
    (((Nat.card k : ℝ) + 1) / 4) ^ 2 - (Real.sqrt (Nat.card k) / 2) ^ 2 *
        (((WeierstrassCurve.legendreCurve t).traceOfFrobenius : ℝ) / (2 * Real.sqrt (Nat.card k))) ^ 2 ≥
      (((Nat.card k : ℝ) + 1) / 4) ^ 2 - (Real.sqrt (Nat.card k) / 2) ^ 2 := by
  obtain ⟨r, hr⟩ := CharP.exists k
  have : Fact r.Prime := ⟨CharP.char_is_prime k r⟩
  have := legendre_isElliptic h2 h0 h1
  have hb := hasse_bound (WeierstrassCurve.legendreCurve t)
  have hq : (0 : ℝ) < Nat.card k := by exact_mod_cast Nat.card_pos
  refine (RH.ErgoTemp.ergo_outside_iff_ramanujan_vendored hq _).2 ?_
  exact_mod_cast hb

/-- **Every integer epoch is matter in `ℓ`'s ergoregion**: for an odd prime `ℓ` dividing neither `u` nor `u + 1`, the curve
`y² = x(x − 1)(x + u)` of the epoch `u` over `𝔽_ℓ` has its trace in the ergoregion of `ℓ`'s Kerr hole. -/
theorem epoch_in_ergoregion {u : ℤ} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (h2 : ℓ ≠ 2) (hu : ¬ (ℓ : ℤ) ∣ u)
    (hu1 : ¬ (ℓ : ℤ) ∣ u + 1) :
    (((ℓ : ℝ) + 1) / 4) ^ 2 - (Real.sqrt ℓ / 2) ^ 2 *
        (((WeierstrassCurve.legendreCurve (-(u : ZMod ℓ))).traceOfFrobenius : ℝ) / (2 * Real.sqrt ℓ)) ^ 2 ≥
      (((ℓ : ℝ) + 1) / 4) ^ 2 - (Real.sqrt ℓ / 2) ^ 2 := by
  have h2' : (2 : ZMod ℓ) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact h2 ((Nat.prime_dvd_prime_iff_eq hℓ.out Nat.prime_two).1 h')
  have h0 : -(u : ZMod ℓ) ≠ 0 := by
    rw [neg_ne_zero]
    intro h
    exact hu ((ZMod.intCast_zmod_eq_zero_iff_dvd u ℓ).1 h)
  have h1 : -(u : ZMod ℓ) ≠ 1 := by
    intro h
    apply hu1
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination -h
  have := legendre_in_ergoregion h2' h0 h1
  rwa [Nat.card_zmod] at this

end RH.BilliardBound
