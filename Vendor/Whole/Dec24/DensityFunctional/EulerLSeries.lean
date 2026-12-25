import Vendor.Whole.Dec24.DensityFunctional.EllipticPresentation
import OAI.NumberTheory.RankCircuits.XL.Classic.Song
import OAI.NumberTheory.RankCircuits.XL.Reef.Pier
import OAI.NumberTheory.Transcendence.Modularity.GalEC.EulerProof

/-!
# Mathlib's `L`-series of an elliptic curve is the product of its local factors

Tom, 2026-12-24: "now do the Presentation for an elliptic curve". `EllipticPresentation.lean` ended with one hypothesis, `hLS`: that an `L`
which is the product of the curve's local factors right of `3/2` agrees there with Mathlib's `WeierstrassCurve.LSeries`. This file proves it
for every elliptic curve over `ℚ` and restates the rank theorem without it.

What is used, by name, from OpenAI's port (`Ports/OpenaiErh`, compiled 2026-12-24 for this file):
* `OAI.NumberTheory.RankCircuits.XL.Reef.Pier.exists_atlas`: every elliptic curve over `ℚ` has an `Atlas` (a trace at every prime with
  `a² ≤ 4p`, `|a| ≤ 1` at the bad primes, all but finitely many primes good) whose polynomial at every prime is Mathlib's local polynomial.
  Hasse's bound at every prime, `2` and `3` included, is their `XL.Reef.echo_hasse`. Modularity is not used.
* `OAI.NumberTheory.RankCircuits.XL.Classic.Atlas.euler`: right of `3/2` the product of the inverse polynomials of an atlas at `p^{−s}`
  converges to the `L`-series of its coefficients; `Atlas.tune_summable`: that series converges absolutely.
* `OAI.NumberTheory.Transcendence.Modularity.EC.LFunction_eq`: Mathlib's `WeierstrassCurve.LFunction`, a product over the prime ideals of
  `𝓞 ℚ`, is the Euler product over the rational primes of the curve's local pairs; `EC.localPolynomial_eq`; `eq_euler_iff`.

What is proved here.
* `lFunction_eq_coeff`: Mathlib's coefficients of `E` are those of any atlas with its local polynomials. The proof is that of OpenAI's
  private `atlas_coeff` in `OAI/NumberTheory/BSD/WeakBSD.lean`, a file which imports the rest of their rank proof (compiled here since
  2026-12-25, `WeakBSDProof.lean`).
* `lSeriesSummable`: Mathlib's `L`-series of `E` converges absolutely for `Re s > 3/2`.
* **`hasProd_localFactor_lSeries`**: for `Re s > 3/2` the product of the local factors of `E` converges to `E.LSeries s`.
* `isLFunction_eq_lSeries`, `IsLFunction.hasMeromorphicContinuation`: so an `L` with `HW.IsLFunction E L` agrees with `E.LSeries` right of
  `3/2`, and is a continuation in the sense of `RH.BsdRank`.
* **`rank_density_curve`**: for every elliptic curve `E` over `ℚ`, under `RH.BsdRank.WeakBSD`, every continuation `E'` of the excess of the
  curve's densities has `(s − 1) E'(s) → −rank E(ℚ)`.
* **`mordellWeil_rank_density_of_isLFunction`**: `mordellWeil_rank_density` without `hLS`, for `y² = x³ + Ax + B` and `RH.MordellWeil.rank`.

Hypotheses of this file, both proved since: `WeakBSD` (`RH.DensityFunctional.weakBSD_rat`, `WeakBSDProof.lean`) and an entire `L` which
is the product of the local factors (`isLFunction_curveL`, `EntireL.lean`). `mordellWeil_rank_density_unconditional` in `WeakBSDProof.lean` is
the statement with neither.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityFunctional

open Filter Topology
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW
open OAI.NumberTheory.RankCircuits.XL.Classic OAI.NumberTheory.Transcendence.Modularity

/-! ## 1. The coefficients -/

/-- **Mathlib's coefficients of `E` are those of its atlas.** -/
theorem lFunction_eq_coeff (E : WeierstrassCurve ℚ) [E.IsElliptic] (A : Atlas)
    (hp : ∀ q : Nat.Primes, (E.baseChange ℚ_[q]).localPolynomial ℤ_[q] = A.poly q) (n : ℕ) : E.LFunction n = A.coeff n := by
  have hpair (q : Nat.Primes) : EC.pair E q = (A.trace q, A.det q) := by
    have h := hp q
    rw [EC.localPolynomial_eq, Atlas.poly] at h
    have ht := congrArg (fun f : Polynomial ℤ => f.coeff 1) h
    have hd := congrArg (fun f : Polynomial ℤ => f.coeff 2) h
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow] at ht hd
    exact Prod.ext (by simpa [EC.pair] using ht) (by simpa [EC.pair] using hd)
  have he : (⟨A.coeff, A.coeff_zero⟩ : ArithmeticFunction ℤ) = euler A.trace A.det := by
    refine (eq_euler_iff ..).2 ⟨A.coeff_one, ?_⟩
    intro q m
    simp only [ArithmeticFunction.coe_mk, A.coeff_rec q m, mul_ite, mul_zero, sub_add_cancel]
  rw [EC.LFunction_eq]
  simp only [hpair]
  exact congrArg (fun f : ArithmeticFunction ℤ => f n) he.symm

/-! ## 2. The series is the product -/

/-- **Mathlib's `L`-series of an elliptic curve over `ℚ` converges absolutely for `Re s > 3/2`.** -/
theorem lSeriesSummable (E : WeierstrassCurve ℚ) [E.IsElliptic] {s : ℂ} (hs : 3 / 2 < s.re) :
    LSeriesSummable (fun n => (E.LFunction n : ℂ)) s := by
  obtain ⟨A, -, hp⟩ := XL.Reef.Pier.exists_atlas E
  simp_rw [lFunction_eq_coeff E A hp]
  exact A.tune_summable hs

/-- **Mathlib's `L`-series of an elliptic curve over `ℚ` is the product of its local factors for `Re s > 3/2`.** -/
theorem hasProd_localFactor_lSeries (E : WeierstrassCurve ℚ) [E.IsElliptic] {s : ℂ} (hs : 3 / 2 < s.re) :
    HasProd (localFactor E s) (E.LSeries s) := by
  obtain ⟨A, -, hp⟩ := XL.Reef.Pier.exists_atlas E
  change HasProd (localFactor E s) (LSeries (fun n => (E.LFunction n : ℂ)) s)
  unfold localFactor
  simp_rw [hp, lFunction_eq_coeff E A hp]
  exact A.euler hs

/-- An `L` which is the product of the local factors of `E` right of `3/2` agrees there with Mathlib's `L`-series. -/
theorem isLFunction_eq_lSeries {E : WeierstrassCurve ℚ} [E.IsElliptic] {L : ℂ → ℂ} (hL : IsLFunction E L) {s : ℂ}
    (hs : 3 / 2 < s.re) : L s = E.LSeries s :=
  (hL.2 s hs).unique (hasProd_localFactor_lSeries E hs)

/-- OpenAI's `IsLFunction` is a continuation of Mathlib's `L`-series in the sense of `RH.BsdRank`. -/
theorem IsLFunction.hasMeromorphicContinuation {E : WeierstrassCurve ℚ} [E.IsElliptic] {L : ℂ → ℂ} (hL : IsLFunction E L) :
    RH.BsdRank.HasMeromorphicContinuation E L :=
  ⟨fun x => (hL.1.analyticAt x).meromorphicAt, fun _ hs => isLFunction_eq_lSeries hL hs⟩

/-! ## 3. The rank on the densities, with no hypothesis on the series -/

/-- **The rank of an elliptic curve over `ℚ` is minus the residue of the excess of its densities.** Under `WeakBSD`, for every `L` that is
entire and is the product of the local factors of `E` right of `3/2`, there are tempered coefficients `c` whose excess has a continuation,
and every continuation `E'` has `(s − 1) E'(s) → −rank E(ℚ)`. -/
theorem rank_density_curve (E : WeierstrassCurve ℚ) [E.IsElliptic] (hBSD : RH.BsdRank.WeakBSD E.toAffine) {L : ℂ → ℂ}
    (hL : IsLFunction E L) :
    ∃ c : Nat.Primes → ℝ, (∀ p, |c p| ≤ 2) ∧ (∃ E' : ℂ → ℂ, Continues c 1 (1 / 2) E') ∧
      ∀ E' : ℂ → ℂ, Continues c 1 (1 / 2) E' →
        Tendsto (fun s => (s - 1) * E' s) (𝓝[≠] 1) (𝓝 (-((Module.finrank ℤ E.toAffine.Point : ℕ) : ℂ))) := by
  obtain ⟨c, G, hP, -⟩ := exists_presentation E hL
  obtain ⟨L₀, hL₀, h₀⟩ := hBSD
  have hord : meromorphicOrderAt L 1 = ((Module.finrank ℤ E.toAffine.Point : ℕ) : ℤ) := by
    rw [RH.BsdRank.order_unique (IsLFunction.hasMeromorphicContinuation hL) hL₀, h₀]
    rfl
  obtain ⟨hE, hlim⟩ := hP.residue (fun x => (hL.1.analyticAt x).meromorphicAt) hord
  refine ⟨c, hP.tempered, ⟨_, hE⟩, fun E' hE' => ?_⟩
  have h := hlim E' hE'
  rwa [Int.cast_natCast] at h

section MordellWeil

open Alpoge.Corollaries RH.MordellWeil

variable {A B : ℤ}

/-- **`mordellWeil_rank_density` without `hLS`.** For `y² = x³ + Ax + B`, under `WeakBSD`, for every `L` that is entire and is the product of
the local factors right of `3/2`, there are tempered coefficients `c` whose excess has a continuation, and every continuation `E'` has
`(s − 1) E'(s) → −rank A B`. -/
theorem mordellWeil_rank_density_of_isLFunction [(shortWeierstrass A B).IsElliptic]
    (hBSD : RH.BsdRank.WeakBSD (shortWeierstrass A B).toAffine) {L : ℂ → ℂ} (hL : IsLFunction (shortWeierstrass A B) L) :
    ∃ c : Nat.Primes → ℝ, (∀ p, |c p| ≤ 2) ∧ (∃ E' : ℂ → ℂ, Continues c 1 (1 / 2) E') ∧
      ∀ E' : ℂ → ℂ, Continues c 1 (1 / 2) E' →
        Tendsto (fun s => (s - 1) * E' s) (𝓝[≠] 1) (𝓝 (-((rank A B : ℕ) : ℂ))) :=
  mordellWeil_rank_density hBSD hL fun _ hs => isLFunction_eq_lSeries hL hs

end MordellWeil

end RH.DensityFunctional
