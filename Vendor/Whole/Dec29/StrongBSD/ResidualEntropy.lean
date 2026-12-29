import Vendor.Whole.Dec29.StrongBSD.ShaDensities

/-!
# The residual entropy of the prime gas at the critical line

Tom, 2026-12-29: "build all 3 please".

The product of the densities over all the primes is the partition function of the prime gas: one Bose factor per prime, energy `log p`,
inverse temperature `σ`. Its continuation `Z(u) = densityL (curveL E) G (u)`, `u = σ + ½`, vanishes at the centre to order `rank + 1`
(`RH.DensityFabric.curve_density_product`). Its leading coefficient is `2 Ω R |Ш| ∏ c_p / (|T|² G(1))`, by strong BSD
(`RH.StrongBSD.density_leading`). So the logarithm of `Z` splits near the critical point into a universal part and a constant:

  `log |Z(u)| = (rank + 1) log |u − 1| + S₀ + o(1)`,  `S₀ = log 2 + log |Ω| + log |R| + log |Ш| + log ∏ c_p − 2 log |T| − log |G(1)|`.

The exponent counts the massless modes, the rank and the photon. `S₀` is the residual entropy, and it adds up term by term:
* `log 2`: the photon, the inverse of its residue `½`;
* `log |Ω|`: the archimedean phase-space volume, the real period;
* `log |R|`: the volume of the zero-mode lattice, the Néron–Tate regulator;
* `log |Ш| + log ∏ c_p − 2 log |T|`: Boltzmann's `log W` of the finite degeneracies, from the classes no local probe sees, the
  components at the bad primes, and the torsion divided out;
* `− log |G(1)|`: the bounded Euler factor at the finitely many primes where the densities' coefficients are not `a_p/√p`.

* **`residualEntropy`**: the sum above without `G`.
* **`log_norm_two_bsd`**: `log ‖2 Q‖ = residualEntropy`, each term finite because `Q ≠ 0` (`bsdQuotient_factors_ne_zero`).
* **`residual_entropy_of`**: `log ‖Z(u)‖ − (rank + 1) log ‖u − 1‖ → residualEntropy − log ‖G(1)‖` as `u → 1`, for `Z = densityL L G`
  with `L` a continuation of `L(E, s)`. Light layer: Mathlib and `Statement.lean` beneath it; `Curve.lean` takes `L = curveL E` and
  the presentation of the densities (`residual_entropy`).

**What is not trivial and what is.** `residual_entropy` is `density_leading` under `log ‖·‖`. The splitting needs every factor
nonzero, which is `bsdQuotient_ne_zero`: the order of `L(E, s)` at `1` is exactly the rank. The reading of `Z` as a partition function is
the density page's (`RH.DensityFabric.bose_doubling`, `condFrac`); the theorems are about these functions.
-/

set_option autoImplicit false

noncomputable section

namespace RH.StrongBSD

open Filter Topology

/-- **The residual entropy** `log 2 + log |Ω| + log |R| + log |Ш| + log ∏ c_p − 2 log |T|`. -/
def residualEntropy (E : WeierstrassCurve ℚ) [E.IsElliptic] (C : WeierstrassCurve.VariableChange ℚ) (t : Nat.Primes → ℕ)
    (b : LatticeBilinearForm E) (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) : ℝ :=
  Real.log 2 + Real.log |omegaIntegral ((C • E).baseChange ℝ)| + Real.log |regulator E b e| +
    Real.log (Nat.card (LocallyTrivialClasses E)) + Real.log (((∏ᶠ p, t p : ℕ)) : ℝ) -
    2 * Real.log (Nat.card (mordellWeilTorsion E))

variable {E : WeierstrassCurve ℚ} [E.IsElliptic]

/-- **`log ‖2 Q‖` is the residual entropy**, term by term. -/
theorem log_norm_two_bsd (hS : StrongBSD E) {C : WeierstrassCurve.VariableChange ℚ} (hC : IsGloballyMinimal (C • E))
    {t : Nat.Primes → ℕ} (ht : HasTamagawaNumbers E t) {b : LatticeBilinearForm E} (hb : IsNeronTatePairing E b)
    (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    Real.log ‖2 * (bsdQuotient E C t b e : ℂ)‖ = residualEntropy E C t b e := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := bsdQuotient_factors_ne_zero hS hC ht hb e
  have hn : ‖2 * (bsdQuotient E C t b e : ℂ)‖ = 2 * |bsdQuotient E C t b e| := by
    simp [Complex.norm_real]
  rw [hn, Real.log_mul two_ne_zero (abs_ne_zero.2 (bsdQuotient_ne_zero hS hC ht hb e))]
  unfold bsdQuotient residualEntropy
  rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast, Nat.abs_cast,
    Real.log_div (mul_ne_zero (mul_ne_zero (mul_ne_zero (abs_ne_zero.2 h1) (abs_ne_zero.2 h2)) h3) h4) (pow_ne_zero 2 h5),
    Real.log_mul (mul_ne_zero (mul_ne_zero (abs_ne_zero.2 h1) (abs_ne_zero.2 h2)) h3) h4,
    Real.log_mul (mul_ne_zero (abs_ne_zero.2 h1) (abs_ne_zero.2 h2)) h3,
    Real.log_mul (abs_ne_zero.2 h1) (abs_ne_zero.2 h2), Real.log_pow]
  push_cast
  ring

/-- **The residual entropy of the prime gas at the critical line.** For a continuation `L` of `L(E, s)` and `G` analytic and nonzero
at the centre, under strong BSD, `log ‖densityL L G (u)‖ − (rank + 1) log ‖u − 1‖ → residualEntropy − log ‖G(1)‖` as `u → 1`, for every
minimal model, Tamagawa numbers, pairing and basis. -/
theorem residual_entropy_of (hS : StrongBSD E) {L G : ℂ → ℂ} (hL : Continues E L) (hG : AnalyticAt ℂ G 1) (hG0 : G 1 ≠ 0)
    {C : WeierstrassCurve.VariableChange ℚ} (hC : IsGloballyMinimal (C • E)) {t : Nat.Primes → ℕ} (ht : HasTamagawaNumbers E t)
    {b : LatticeBilinearForm E} (hb : IsNeronTatePairing E b)
    (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    Tendsto (fun u => Real.log ‖densityL L G u‖ - ((Module.finrank ℤ E.toAffine.Point : ℝ) + 1) * Real.log ‖u - 1‖)
      (𝓝[≠] 1) (𝓝 (residualEntropy E C t b e - Real.log ‖G 1‖)) := by
  have hq := densityL_leading hS hL hG hG0 hC ht hb e
  have hQ := bsdQuotient_ne_zero hS hC ht hb e
  have hlim0 : 2 * (bsdQuotient E C t b e : ℂ) / G 1 ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 hQ)) hG0
  have hlog := hq.norm.log (norm_ne_zero_iff.2 hlim0)
  have hval : Real.log ‖2 * (bsdQuotient E C t b e : ℂ) / G 1‖ = residualEntropy E C t b e - Real.log ‖G 1‖ := by
    rw [norm_div, Real.log_div (norm_ne_zero_iff.2 (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 hQ)))
      (norm_ne_zero_iff.2 hG0), log_norm_two_bsd hS hC ht hb e]
  rw [hval] at hlog
  refine hlog.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hq.eventually_ne hlim0] with u hu hne
  obtain ⟨hZ, hP⟩ := div_ne_zero_iff.1 hne
  rw [norm_div, Real.log_div (norm_ne_zero_iff.2 hZ) (norm_ne_zero_iff.2 hP), norm_pow, Real.log_pow]
  push_cast
  ring

end RH.StrongBSD
