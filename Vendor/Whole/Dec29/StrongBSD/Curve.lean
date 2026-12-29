import Vendor.Whole.Dec29.StrongBSD.ResidualEntropy
import Vendor.Whole.Dec29.StrongBSD.CasselsTateAlternating
import Vendor.Whole.Dec28.DensityFabric.AllPrimes

/-!
# The strong-BSD joins on the tree's `curveL` (the heavy layer)

Tom, 2026-12-29: "make the joins light, statements in Mathlib-only files".

The light layer (`DensityLeading`, `ShaDensities`, `ResidualEntropy`, `TopologicalOrder`, `CasselsTate`, `CasselsDouble`,
`CasselsTateAlternating`) speaks of any continuation `L` of `L(E, s)` and imports only Mathlib, `Statement.lean`, the Leech-lattice
port's `IsotropicBound` and OpenAI's `Double`. It compiles in seconds. This file is the one place that imports the density fabric (and
with it the weakBSD cone, about 28,000 modules of the tree). It specializes the light theorems to `L = curveL E`, with the presentation
of the densities, Hohenberg–Kohn at each prime and weakBSD. The theorem names are the ones the density page and the records use.

* **`curveL_continues`**, **`leading_curveL`**, **`curveL_div_pow_tendsto`**, **`density_leading`**, **`residual_entropy`**: the light
  theorems at `curveL`, with the product of the densities converging to `densityL (curveL E) G` for `σ > 1`.
* **`leading_ne_zero`**: with no hypothesis, by weakBSD, the leading coefficient of `curveL E` at `1` is nonzero.
* **`sha_eq`**, **`sha_topological`**, **`analytic_sha_square`**, **`analytic_sha_double`**, **`analytic_sha_double_all`**: at `curveL`.
* **`localFactor_eq_inv_den`**, **`curveL_eq_of_den`**, **`coeff_eq_of_density`**, **`sha_from_densities`**, **`bsdQuotient_eq_of_den`**,
  **`exists_densities`**: the densities fix the local factors (Hohenberg–Kohn at one prime), the local factors fix `curveL`, and with
  strong BSD they fix the rank, the BSD quotient and `|Ш|`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.StrongBSD

open Filter Topology
open RH.Hammer.WeilCohnElkies (poissonK)
open OAI.NumberTheory.RankCircuits.HW (den basePow localFactor)

/-- The light layer's `densityL` is the density fabric's. -/
theorem densityL_eq (L G : ℂ → ℂ) : densityL L G = RH.DensityFabric.densityL L G := rfl

/-- **The tree's `curveL E` is an entire continuation of `L(E, s)` from `Re s > 3/2`.** -/
theorem curveL_continues (E : WeierstrassCurve ℚ) [E.IsElliptic] : Continues E (RH.DensityFunctional.curveL E) :=
  ⟨(RH.DensityFunctional.isLFunction_curveL E).1, fun _ hs => RH.DensityFunctional.curveL_eq_lSeries E hs⟩

variable {E : WeierstrassCurve ℚ} [E.IsElliptic]

/-- **Under strong BSD the leading coefficient of `curveL` at `1` is the BSD quotient.** -/
theorem leading_curveL (hS : StrongBSD E) {C : WeierstrassCurve.VariableChange ℚ} (hC : IsGloballyMinimal (C • E))
    {t : Nat.Primes → ℕ} (ht : HasTamagawaNumbers E t) {b : LatticeBilinearForm E} (hb : IsNeronTatePairing E b)
    (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    iteratedDeriv (Module.finrank ℤ E.toAffine.Point) (RH.DensityFunctional.curveL E) 1 /
        (Module.finrank ℤ E.toAffine.Point).factorial = (bsdQuotient E C t b e : ℂ) :=
  leading_of_continues hS (curveL_continues E) hC ht hb e

/-- **Under strong BSD, `L(E, s)/(s − 1)^rank → Ω R |Ш| ∏ c_p / |E(ℚ)_tors|²`.** -/
theorem curveL_div_pow_tendsto (hS : StrongBSD E) {C : WeierstrassCurve.VariableChange ℚ} (hC : IsGloballyMinimal (C • E))
    {t : Nat.Primes → ℕ} (ht : HasTamagawaNumbers E t) {b : LatticeBilinearForm E} (hb : IsNeronTatePairing E b)
    (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    Tendsto (fun s => RH.DensityFunctional.curveL E s / (s - 1) ^ Module.finrank ℤ E.toAffine.Point) (𝓝[≠] 1)
      (𝓝 (bsdQuotient E C t b e : ℂ)) :=
  div_pow_tendsto_of_continues hS (curveL_continues E) hC ht hb e

/-- **Strong BSD fixes the leading coefficient of the product of the densities at the centre.** For every elliptic curve over ℚ there
are tempered coefficients `c` (`√p c_p = a_p` at all but finitely many primes) and a factor `G`, analytic and nonzero at the centre,
such that the product of the densities converges to `densityL (curveL E) G` for `σ > 1`. Under `StrongBSD E`,
`densityL (curveL E) G (u)/(u − 1)^{rank+1} → 2 · Ω R |Ш| ∏ c_p / (|T|² G(1))` for every minimal model, Tamagawa numbers, pairing and
basis. -/
theorem density_leading (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (c : Nat.Primes → ℝ) (G : ℂ → ℂ), (∀ p, |c p| ≤ 2) ∧
      (∀ᶠ p : Nat.Primes in Filter.cofinite, ∃ a : ℤ, √((p : ℕ) : ℝ) * c p = a ∧
        ∀ s : ℂ, den E p s = 1 - (a : ℂ) * basePow p s + ((p : ℕ) : ℂ) * basePow p s ^ 2) ∧
      (∀ σ : ℝ, 1 < σ → HasProd (fun p : Nat.Primes => ((poissonK (((p : ℕ) : ℝ) ^ (-σ)) (Real.arccos (c p / 2)) : ℝ) : ℂ))
        (RH.DensityFabric.densityL (RH.DensityFunctional.curveL E) G ((σ + 1 / 2 : ℝ) : ℂ))) ∧
      AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧
      ∀ _ : StrongBSD E, ∀ C : WeierstrassCurve.VariableChange ℚ, IsGloballyMinimal (C • E) →
        ∀ t : Nat.Primes → ℕ, HasTamagawaNumbers E t → ∀ b : LatticeBilinearForm E, IsNeronTatePairing E b →
        ∀ e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E),
          Tendsto (fun u => RH.DensityFabric.densityL (RH.DensityFunctional.curveL E) G u /
              (u - 1) ^ (Module.finrank ℤ E.toAffine.Point + 1))
            (𝓝[≠] 1) (𝓝 (2 * (bsdQuotient E C t b e : ℂ) / G 1)) := by
  obtain ⟨c, G, hP, hfrob⟩ := RH.DensityFunctional.exists_presentation E (RH.DensityFunctional.isLFunction_curveL E)
  exact ⟨c, G, hP.tempered, hfrob, fun σ hσ => RH.DensityFabric.densityL_hasProd hP hσ, hP.centre, hP.centre_ne,
    fun hS C hC t ht b hb e => densityL_leading hS (curveL_continues E) hP.centre hP.centre_ne hC ht hb e⟩

/-- **The residual entropy of the prime gas at the critical line**, at `curveL` with the presentation of the densities. -/
theorem residual_entropy (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (c : Nat.Primes → ℝ) (G : ℂ → ℂ), (∀ p, |c p| ≤ 2) ∧
      (∀ σ : ℝ, 1 < σ → HasProd (fun p : Nat.Primes => ((poissonK (((p : ℕ) : ℝ) ^ (-σ)) (Real.arccos (c p / 2)) : ℝ) : ℂ))
        (RH.DensityFabric.densityL (RH.DensityFunctional.curveL E) G ((σ + 1 / 2 : ℝ) : ℂ))) ∧
      AnalyticAt ℂ G 1 ∧ G 1 ≠ 0 ∧
      ∀ _ : StrongBSD E, ∀ C : WeierstrassCurve.VariableChange ℚ, IsGloballyMinimal (C • E) →
        ∀ t : Nat.Primes → ℕ, HasTamagawaNumbers E t → ∀ b : LatticeBilinearForm E, IsNeronTatePairing E b →
        ∀ e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E),
          Tendsto (fun u => Real.log ‖RH.DensityFabric.densityL (RH.DensityFunctional.curveL E) G u‖ -
              ((Module.finrank ℤ E.toAffine.Point : ℝ) + 1) * Real.log ‖u - 1‖)
            (𝓝[≠] 1) (𝓝 (residualEntropy E C t b e - Real.log ‖G 1‖)) := by
  obtain ⟨c, G, hP, -⟩ := RH.DensityFunctional.exists_presentation E (RH.DensityFunctional.isLFunction_curveL E)
  exact ⟨c, G, hP.tempered, fun σ hσ => RH.DensityFabric.densityL_hasProd hP hσ, hP.centre, hP.centre_ne,
    fun hS C hC t ht b hb e => residual_entropy_of hS (curveL_continues E) hP.centre hP.centre_ne hC ht hb e⟩

/-- **The leading coefficient of `L(E, s)` at `1` is nonzero**, with no hypothesis: the order is exactly the rank (weakBSD). -/
theorem leading_ne_zero (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    iteratedDeriv (Module.finrank ℤ E.toAffine.Point) (RH.DensityFunctional.curveL E) 1 /
      (Module.finrank ℤ E.toAffine.Point).factorial ≠ 0 := by
  have han : AnalyticAt ℂ (RH.DensityFunctional.curveL E) 1 :=
    (RH.DensityFunctional.isLFunction_curveL E).1.analyticAt 1
  have hfin := RH.DensityFunctional.analyticOrderAt_curveL_ne_top E
  have hord : analyticOrderAt (RH.DensityFunctional.curveL E) 1 = (Module.finrank ℤ E.toAffine.Point : ℕ∞) := by
    rw [← RH.DensityFunctional.order_curveL_eq_finrank E]
    exact (Nat.cast_analyticOrderNatAt hfin).symm
  have hne := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero han).1 hord).2
  exact div_ne_zero hne (by exact_mod_cast (Module.finrank ℤ E.toAffine.Point).factorial_ne_zero)

/-- **`|Ш| = L*(E, 1) · |E(ℚ)_tors|² / (Ω R ∏ c_p)`** at `curveL`. -/
theorem sha_eq (hS : StrongBSD E) {C : WeierstrassCurve.VariableChange ℚ} (hC : IsGloballyMinimal (C • E))
    {t : Nat.Primes → ℕ} (ht : HasTamagawaNumbers E t) {b : LatticeBilinearForm E} (hb : IsNeronTatePairing E b)
    (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    ((Nat.card (LocallyTrivialClasses E) : ℝ) : ℂ) =
      iteratedDeriv (Module.finrank ℤ E.toAffine.Point) (RH.DensityFunctional.curveL E) 1 /
        (Module.finrank ℤ E.toAffine.Point).factorial * ((Nat.card (mordellWeilTorsion E) : ℝ) : ℂ) ^ 2 /
        ((omegaIntegral ((C • E).baseChange ℝ) * regulator E b e * (((∏ᶠ p, t p : ℕ)) : ℝ) : ℝ) : ℂ) :=
  sha_eq_of_continues hS (curveL_continues E) hC ht hb e

/-- **Ш as topological order**, at `curveL`. -/
theorem sha_topological (hS : StrongBSD E) {n : ℕ} (T : BFTheory E n) {C : WeierstrassCurve.VariableChange ℚ}
    (hC : IsGloballyMinimal (C • E)) {t : Nat.Primes → ℕ} (ht : HasTamagawaNumbers E t) {b : LatticeBilinearForm E}
    (hb : IsNeronTatePairing E b) (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    T.partition = (Nat.card (mwModN E n) : ℂ) ^ 2 *
      (iteratedDeriv (Module.finrank ℤ E.toAffine.Point) (RH.DensityFunctional.curveL E) 1 /
        (Module.finrank ℤ E.toAffine.Point).factorial * ((Nat.card (mordellWeilTorsion E) : ℝ) : ℂ) ^ 2 /
        ((omegaIntegral ((C • E).baseChange ℝ) * regulator E b e * (((∏ᶠ p, t p : ℕ)) : ℝ) : ℝ) : ℂ)) :=
  sha_topological_of hS (curveL_continues E) T hC ht hb e

/-- **The analytic order of Ш is a square**, at `curveL`. -/
theorem analytic_sha_square (hS : StrongBSD E) (P : CasselsTatePairing E) {C : WeierstrassCurve.VariableChange ℚ}
    (hC : IsGloballyMinimal (C • E)) {t : Nat.Primes → ℕ} (ht : HasTamagawaNumbers E t) {b : LatticeBilinearForm E}
    (hb : IsNeronTatePairing E b) (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    ∃ m : ℕ, iteratedDeriv (Module.finrank ℤ E.toAffine.Point) (RH.DensityFunctional.curveL E) 1 /
        (Module.finrank ℤ E.toAffine.Point).factorial * ((Nat.card (mordellWeilTorsion E) : ℝ) : ℂ) ^ 2 /
        ((omegaIntegral ((C • E).baseChange ℝ) * regulator E b e * (((∏ᶠ p, t p : ℕ)) : ℝ) : ℝ) : ℂ) = (m : ℂ) ^ 2 :=
  analytic_sha_square_of hS P (curveL_continues E) hC ht hb e

/-- **The analytic order of Ш is `|M|²` for `Ш ≃ M × M`**, at `curveL`. -/
theorem analytic_sha_double (hS : StrongBSD E) (P : CasselsTatePairingQ E) {C : WeierstrassCurve.VariableChange ℚ}
    (hC : IsGloballyMinimal (C • E)) {t : Nat.Primes → ℕ} (ht : HasTamagawaNumbers E t) {b : LatticeBilinearForm E}
    (hb : IsNeronTatePairing E b) (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    ∃ (M : Type) (_ : AddCommGroup M), Nonempty (LocallyTrivialClasses E ≃ M × M) ∧
      iteratedDeriv (Module.finrank ℤ E.toAffine.Point) (RH.DensityFunctional.curveL E) 1 /
        (Module.finrank ℤ E.toAffine.Point).factorial * ((Nat.card (mordellWeilTorsion E) : ℝ) : ℂ) ^ 2 /
        ((omegaIntegral ((C • E).baseChange ℝ) * regulator E b e * (((∏ᶠ p, t p : ℕ)) : ℝ) : ℝ) : ℂ) =
        (Nat.card M : ℂ) ^ 2 :=
  analytic_sha_double_of hS P (curveL_continues E) hC ht hb e

/-- **With strong BSD and the alternating Cassels–Tate pairing, the analytic order of Ш is `|M|²` for every curve**, at `curveL`. -/
theorem analytic_sha_double_all (h : CasselsTateAlternating) (hS : StrongBSD E) {C : WeierstrassCurve.VariableChange ℚ}
    (hC : IsGloballyMinimal (C • E)) {t : Nat.Primes → ℕ} (ht : HasTamagawaNumbers E t) {b : LatticeBilinearForm E}
    (hb : IsNeronTatePairing E b) (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    ∃ (M : Type) (_ : AddCommGroup M), Nonempty (LocallyTrivialClasses E ≃ M × M) ∧
      iteratedDeriv (Module.finrank ℤ E.toAffine.Point) (RH.DensityFunctional.curveL E) 1 /
        (Module.finrank ℤ E.toAffine.Point).factorial * ((Nat.card (mordellWeilTorsion E) : ℝ) : ℂ) ^ 2 /
        ((omegaIntegral ((C • E).baseChange ℝ) * regulator E b e * (((∏ᶠ p, t p : ℕ)) : ℝ) : ℝ) : ℂ) =
        (Nat.card M : ℂ) ^ 2 :=
  analytic_sha_double_all_of h hS (curveL_continues E) hC ht hb e

/-! ## The densities fix the `L`-function -/

theorem localFactor_eq_inv_den (E : WeierstrassCurve ℚ) (s : ℂ) (p : Nat.Primes) : localFactor E s p = (den E p s)⁻¹ := rfl

/-- **Two curves with the same local factor at every prime have the same `L`-function.** -/
theorem curveL_eq_of_den {E' : WeierstrassCurve ℚ} [E'.IsElliptic] (h : ∀ p s, den E p s = den E' p s) :
    RH.DensityFunctional.curveL E = RH.DensityFunctional.curveL E' := by
  have hl : ∀ s, localFactor E s = localFactor E' s := fun s => funext fun p => by
    rw [localFactor_eq_inv_den, localFactor_eq_inv_den, h p s]
  have hL : OAI.NumberTheory.RankCircuits.HW.IsLFunction E' (RH.DensityFunctional.curveL E) :=
    ⟨(RH.DensityFunctional.isLFunction_curveL E).1, fun s hs => by
      rw [← hl s]; exact (RH.DensityFunctional.isLFunction_curveL E).2 s hs⟩
  exact RH.DensityFunctional.eq_curveL hL

/-- **Hohenberg–Kohn at one prime**: where `√p c = a` with `|c| ≤ 2`, the value of the density at the angle `0` at one time `σ > 0`
fixes `a`. -/
theorem coeff_eq_of_density {p : Nat.Primes} {c c' : ℝ} {a a' : ℤ} (hc : |c| ≤ 2) (hc' : |c'| ≤ 2)
    (ha : √((p : ℕ) : ℝ) * c = a) (ha' : √((p : ℕ) : ℝ) * c' = a') {σ : ℝ} (hσ : 0 < σ)
    (hρ : poissonK (((p : ℕ) : ℝ) ^ (-σ)) (Real.arccos (c / 2)) = poissonK (((p : ℕ) : ℝ) ^ (-σ)) (Real.arccos (c' / 2))) :
    a = a' := by
  have hp1 : (1 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.2.one_lt
  have h0 : 0 < ((p : ℕ) : ℝ) ^ (-σ) := Real.rpow_pos_of_pos (by linarith) _
  have h1 : ((p : ℕ) : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  have hcos := RH.DensityFunctional.poissonK_cos_inj h0 h1 hρ
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  obtain ⟨c1', c2'⟩ := abs_le.1 hc'
  rw [Real.cos_arccos (by linarith) (by linarith), Real.cos_arccos (by linarith) (by linarith)] at hcos
  have hcc : c = c' := by linarith
  have : (a : ℝ) = a' := by rw [← ha, ← ha', hcc]
  exact_mod_cast this

/-- **The densities fix the `L`-function and the order of Ш.** Two curves whose densities agree at the angle `0` at every prime outside a
set `S` (where both local factors are `1 − a_p p^{−s} + p · p^{−2s}` with `√p c_p = a_p`, `|c_p| ≤ 2`), and whose local factors agree on
`S`, have the same `L`-function and the same rank. Under strong BSD for both, the order of Ш of the second is the first curve's BSD
quotient times `|T'|²/(Ω' R' ∏ c'_p)`. -/
theorem sha_from_densities {E' : WeierstrassCurve ℚ} [E'.IsElliptic] (hS : StrongBSD E) (hS' : StrongBSD E')
    (c c' : Nat.Primes → ℝ) (S : Set Nat.Primes)
    (hgood : ∀ p ∉ S, |c p| ≤ 2 ∧ |c' p| ≤ 2 ∧ ∃ a a' : ℤ, √((p : ℕ) : ℝ) * c p = a ∧ √((p : ℕ) : ℝ) * c' p = a' ∧
      (∀ s, den E p s = 1 - (a : ℂ) * basePow p s + ((p : ℕ) : ℂ) * basePow p s ^ 2) ∧
      (∀ s, den E' p s = 1 - (a' : ℂ) * basePow p s + ((p : ℕ) : ℂ) * basePow p s ^ 2))
    (hρ : ∀ p ∉ S, ∃ σ : ℝ, 0 < σ ∧
      poissonK (((p : ℕ) : ℝ) ^ (-σ)) (Real.arccos (c p / 2)) = poissonK (((p : ℕ) : ℝ) ^ (-σ)) (Real.arccos (c' p / 2)))
    (hbad : ∀ p ∈ S, ∀ s, den E p s = den E' p s) :
    RH.DensityFunctional.curveL E = RH.DensityFunctional.curveL E' ∧
      Module.finrank ℤ E.toAffine.Point = Module.finrank ℤ E'.toAffine.Point ∧
      ∀ C : WeierstrassCurve.VariableChange ℚ, IsGloballyMinimal (C • E) →
      ∀ t : Nat.Primes → ℕ, HasTamagawaNumbers E t → ∀ b : LatticeBilinearForm E, IsNeronTatePairing E b →
      ∀ e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E),
      ∀ C' : WeierstrassCurve.VariableChange ℚ, IsGloballyMinimal (C' • E') →
      ∀ t' : Nat.Primes → ℕ, HasTamagawaNumbers E' t' → ∀ b' : LatticeBilinearForm E', IsNeronTatePairing E' b' →
      ∀ e' : Module.Basis (Fin (Module.finrank ℤ E'.toAffine.Point)) ℤ (MordellWeilLattice E'),
        bsdQuotient E C t b e = bsdQuotient E' C' t' b' e' ∧
        (Nat.card (LocallyTrivialClasses E') : ℝ) = bsdQuotient E C t b e * (Nat.card (mordellWeilTorsion E') : ℝ) ^ 2 /
          (omegaIntegral ((C' • E').baseChange ℝ) * regulator E' b' e' * (((∏ᶠ p, t' p : ℕ)) : ℝ)) := by
  have hden : ∀ p s, den E p s = den E' p s := by
    intro p s
    by_cases hp : p ∈ S
    · exact hbad p hp s
    · obtain ⟨hc, hc', a, a', ha, ha', hE, hE'⟩ := hgood p hp
      obtain ⟨σ, hσ, e⟩ := hρ p hp
      have haa : a = a' := coeff_eq_of_density hc hc' ha ha' hσ e
      rw [hE, hE', haa]
  have hL := curveL_eq_of_den hden
  have hser : ∀ s : ℂ, 3 / 2 < s.re → E.LSeries s = E'.LSeries s := fun s hs => by
    rw [← RH.DensityFunctional.curveL_eq_lSeries E hs, ← RH.DensityFunctional.curveL_eq_lSeries E' hs, hL]
  obtain ⟨hr, h⟩ := sha_from_lseries hS hS' hser
  exact ⟨hL, hr, h⟩

/-- **Cassels' invariance, in the form "the `L`-function determines the BSD quotient"**: two curves with the same local factor at every
prime have the same rank and equal `Ω R |Ш| ∏ c_p / |T|²`. -/
theorem bsdQuotient_eq_of_den {E' : WeierstrassCurve ℚ} [E'.IsElliptic] (hS : StrongBSD E) (hS' : StrongBSD E')
    (h : ∀ p s, den E p s = den E' p s) :
    Module.finrank ℤ E.toAffine.Point = Module.finrank ℤ E'.toAffine.Point ∧
      ∀ C : WeierstrassCurve.VariableChange ℚ, IsGloballyMinimal (C • E) →
      ∀ t : Nat.Primes → ℕ, HasTamagawaNumbers E t → ∀ b : LatticeBilinearForm E, IsNeronTatePairing E b →
      ∀ e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E),
      ∀ C' : WeierstrassCurve.VariableChange ℚ, IsGloballyMinimal (C' • E') →
      ∀ t' : Nat.Primes → ℕ, HasTamagawaNumbers E' t' → ∀ b' : LatticeBilinearForm E', IsNeronTatePairing E' b' →
      ∀ e' : Module.Basis (Fin (Module.finrank ℤ E'.toAffine.Point)) ℤ (MordellWeilLattice E'),
        bsdQuotient E C t b e = bsdQuotient E' C' t' b' e' := by
  have hL := curveL_eq_of_den h
  have hser : ∀ s : ℂ, 3 / 2 < s.re → E.LSeries s = E'.LSeries s := fun s hs => by
    rw [← RH.DensityFunctional.curveL_eq_lSeries E hs, ← RH.DensityFunctional.curveL_eq_lSeries E' hs, hL]
  exact bsdQuotient_eq_of_lseries hS hS' hser

/-- **Every curve has such densities with `S` finite.** -/
theorem exists_densities (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ c : Nat.Primes → ℝ, (∀ p, |c p| ≤ 2) ∧ ∀ᶠ p : Nat.Primes in cofinite, ∃ a : ℤ, √((p : ℕ) : ℝ) * c p = a ∧
      ∀ s : ℂ, den E p s = 1 - (a : ℂ) * basePow p s + ((p : ℕ) : ℂ) * basePow p s ^ 2 := by
  obtain ⟨c, G, hP, hfrob⟩ := RH.DensityFunctional.exists_presentation E (RH.DensityFunctional.isLFunction_curveL E)
  exact ⟨c, hP.tempered, hfrob⟩

end RH.StrongBSD
