import Vendor.Whole.Dec29.StrongBSD.DensityLeading

/-!
# Ш from the leading coefficient (light layer)

Tom, 2026-12-29: "prove Ш from the densities", "make the joins light, statements in Mathlib-only files".

This file imports only `DensityLeading.lean` (Mathlib and `Statement.lean`). Strong BSD turns the leading coefficient of `L(E, s)` into
`Ω R |Ш| ∏ c_p / |E(ℚ)_tors|²`, so the `L`-function fixes the order of Ш. The step from the densities of the primes to the `L`-function
is Hohenberg–Kohn at each prime and the uniqueness of the Euler product; it uses the tree's density machinery and is in `Curve.lean`
(`coeff_eq_of_density`, `curveL_eq_of_den`, `sha_from_densities`).

* **`leading_ne_zero_of_continues`**: the order at `1` is exactly the rank, so the leading coefficient is nonzero.
* **`bsdQuotient_ne_zero`**, **`bsdQuotient_factors_ne_zero`**, **`omega_ne_zero`**, **`regulator_ne_zero`**, **`sha_card_ne_zero`**:
  so the BSD quotient and each of its factors are nonzero; the Néron–Tate pairing is nondegenerate on every basis.
* **`sha_eq_quotient`**, **`sha_eq_of_continues`**: `|Ш| = L*(E, 1) · |E(ℚ)_tors|² / (Ω R ∏ c_p)`.
* **`continuation_eq_of_lseries`**: two curves with the same `L`-series right of `3/2` have the same continuation.
* **`sha_from_lseries`**: then the same rank and the same BSD quotient, and `|Ш|` of one from the other's leading coefficient.
* **`bsdQuotient_eq_of_lseries`**: Cassels' invariance, in the form "the `L`-series determines `Ω R |Ш| ∏ c_p / |T|²`".

**What it teaches.** Ш is invisible to every local probe, and its size is still fixed by the leading coefficient of the `L`-function,
which the densities of the primes fix.
-/

set_option autoImplicit false

noncomputable section

namespace RH.StrongBSD

open Filter Topology

variable {E : WeierstrassCurve ℚ} [E.IsElliptic]

/-- **The leading coefficient at `1` is nonzero**: the order is exactly the rank. -/
theorem leading_ne_zero_of_continues (hS : StrongBSD E) {L : ℂ → ℂ} (hL : Continues E L) :
    iteratedDeriv (Module.finrank ℤ E.toAffine.Point) L 1 / (Module.finrank ℤ E.toAffine.Point).factorial ≠ 0 := by
  have hne := ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hL.1.analyticAt 1)).1 (order_of_continues hS hL)).2
  exact div_ne_zero hne (by exact_mod_cast (Module.finrank ℤ E.toAffine.Point).factorial_ne_zero)

/-- **Under strong BSD the BSD quotient is nonzero**, for every minimal model, Tamagawa numbers, pairing and basis. -/
theorem bsdQuotient_ne_zero (hS : StrongBSD E) {C : WeierstrassCurve.VariableChange ℚ} (hC : IsGloballyMinimal (C • E))
    {t : Nat.Primes → ℕ} (ht : HasTamagawaNumbers E t) {b : LatticeBilinearForm E} (hb : IsNeronTatePairing E b)
    (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    bsdQuotient E C t b e ≠ 0 := by
  obtain ⟨L, hL⟩ := exists_continues hS
  have h := leading_ne_zero_of_continues hS hL
  rw [leading_of_continues hS hL hC ht hb e] at h
  exact_mod_cast h

theorem bsdQuotient_factors_ne_zero (hS : StrongBSD E) {C : WeierstrassCurve.VariableChange ℚ} (hC : IsGloballyMinimal (C • E))
    {t : Nat.Primes → ℕ} (ht : HasTamagawaNumbers E t) {b : LatticeBilinearForm E} (hb : IsNeronTatePairing E b)
    (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    omegaIntegral ((C • E).baseChange ℝ) ≠ 0 ∧ regulator E b e ≠ 0 ∧
      (Nat.card (LocallyTrivialClasses E) : ℝ) ≠ 0 ∧ (((∏ᶠ p, t p : ℕ)) : ℝ) ≠ 0 ∧
      (Nat.card (mordellWeilTorsion E) : ℝ) ≠ 0 := by
  have h := bsdQuotient_ne_zero hS hC ht hb e
  unfold bsdQuotient at h
  obtain ⟨h1, h2⟩ := div_ne_zero_iff.1 h
  obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 h1
  obtain ⟨h5, h6⟩ := mul_ne_zero_iff.1 h3
  obtain ⟨h7, h8⟩ := mul_ne_zero_iff.1 h5
  exact ⟨h7, h8, h6, h4, fun h0 => h2 (by rw [h0]; ring)⟩

/-- **The real period is nonzero.** -/
theorem omega_ne_zero (hS : StrongBSD E) {C : WeierstrassCurve.VariableChange ℚ} (hC : IsGloballyMinimal (C • E))
    {t : Nat.Primes → ℕ} (ht : HasTamagawaNumbers E t) {b : LatticeBilinearForm E} (hb : IsNeronTatePairing E b)
    (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    omegaIntegral ((C • E).baseChange ℝ) ≠ 0 :=
  (bsdQuotient_factors_ne_zero hS hC ht hb e).1

/-- **The Néron–Tate pairing is nondegenerate**: its Gram determinant on every basis is nonzero. -/
theorem regulator_ne_zero (hS : StrongBSD E) {C : WeierstrassCurve.VariableChange ℚ} (hC : IsGloballyMinimal (C • E))
    {t : Nat.Primes → ℕ} (ht : HasTamagawaNumbers E t) {b : LatticeBilinearForm E} (hb : IsNeronTatePairing E b)
    (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    regulator E b e ≠ 0 :=
  (bsdQuotient_factors_ne_zero hS hC ht hb e).2.1

theorem sha_card_ne_zero (hS : StrongBSD E) {C : WeierstrassCurve.VariableChange ℚ} (hC : IsGloballyMinimal (C • E))
    {t : Nat.Primes → ℕ} (ht : HasTamagawaNumbers E t) {b : LatticeBilinearForm E} (hb : IsNeronTatePairing E b)
    (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    (Nat.card (LocallyTrivialClasses E) : ℝ) ≠ 0 :=
  (bsdQuotient_factors_ne_zero hS hC ht hb e).2.2.1

/-- **`|Ш| = Q · |T|² / (Ω R ∏ c_p)`** for the BSD quotient `Q`. -/
theorem sha_eq_quotient (hS : StrongBSD E) {C : WeierstrassCurve.VariableChange ℚ} (hC : IsGloballyMinimal (C • E))
    {t : Nat.Primes → ℕ} (ht : HasTamagawaNumbers E t) {b : LatticeBilinearForm E} (hb : IsNeronTatePairing E b)
    (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    (Nat.card (LocallyTrivialClasses E) : ℝ) = bsdQuotient E C t b e * (Nat.card (mordellWeilTorsion E) : ℝ) ^ 2 /
      (omegaIntegral ((C • E).baseChange ℝ) * regulator E b e * (((∏ᶠ p, t p : ℕ)) : ℝ)) := by
  obtain ⟨h1, h2, -, h4, h5⟩ := bsdQuotient_factors_ne_zero hS hC ht hb e
  unfold bsdQuotient
  field_simp

/-- **`|Ш| = L*(E, 1) · |E(ℚ)_tors|² / (Ω R ∏ c_p)`** for a continuation `L`. -/
theorem sha_eq_of_continues (hS : StrongBSD E) {L : ℂ → ℂ} (hL : Continues E L) {C : WeierstrassCurve.VariableChange ℚ}
    (hC : IsGloballyMinimal (C • E)) {t : Nat.Primes → ℕ} (ht : HasTamagawaNumbers E t) {b : LatticeBilinearForm E}
    (hb : IsNeronTatePairing E b) (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    ((Nat.card (LocallyTrivialClasses E) : ℝ) : ℂ) =
      iteratedDeriv (Module.finrank ℤ E.toAffine.Point) L 1 / (Module.finrank ℤ E.toAffine.Point).factorial *
        ((Nat.card (mordellWeilTorsion E) : ℝ) : ℂ) ^ 2 /
        ((omegaIntegral ((C • E).baseChange ℝ) * regulator E b e * (((∏ᶠ p, t p : ℕ)) : ℝ) : ℝ) : ℂ) := by
  rw [leading_of_continues hS hL hC ht hb e, sha_eq_quotient hS hC ht hb e]
  push_cast
  ring

/-- **Two curves with the same `L`-series right of `3/2` have the same continuation.** -/
theorem continuation_eq_of_lseries {E' : WeierstrassCurve ℚ} [E'.IsElliptic] (hS' : StrongBSD E') {L L' : ℂ → ℂ}
    (hL : Continues E L) (hL' : Continues E' L') (hser : ∀ s : ℂ, 3 / 2 < s.re → E.LSeries s = E'.LSeries s) : L = L' := by
  obtain ⟨-, -, -, -, -, -, -, -, ⟨M, -, hM⟩, -⟩ := hS'
  have h1 : Continues E' L := ⟨hL.1, fun s hs => (hL.2 s hs).trans (hser s hs)⟩
  rw [hM L h1, hM L' hL']

/-- **The `L`-series fixes the rank, the BSD quotient and `|Ш|`.** Two curves with the same `L`-series right of `3/2`, under strong BSD
for both, have the same rank and equal BSD quotients, and the order of Ш of the second is the first curve's quotient times
`|T'|²/(Ω' R' ∏ c'_p)`. -/
theorem sha_from_lseries {E' : WeierstrassCurve ℚ} [E'.IsElliptic] (hS : StrongBSD E) (hS' : StrongBSD E')
    (hser : ∀ s : ℂ, 3 / 2 < s.re → E.LSeries s = E'.LSeries s) :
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
  obtain ⟨L, hL⟩ := exists_continues hS
  have hL' : Continues E' L := ⟨hL.1, fun s hs => (hL.2 s hs).trans (hser s hs)⟩
  have hr : Module.finrank ℤ E.toAffine.Point = Module.finrank ℤ E'.toAffine.Point := by
    have h := (order_of_continues hS hL).symm.trans (order_of_continues hS' hL')
    exact_mod_cast h
  refine ⟨hr, fun C hC t ht b hb e C' hC' t' ht' b' hb' e' => ?_⟩
  have h1 := leading_of_continues hS hL hC ht hb e
  have h2 := leading_of_continues hS' hL' hC' ht' hb' e'
  have h12 : iteratedDeriv (Module.finrank ℤ E'.toAffine.Point) L 1 / (Module.finrank ℤ E'.toAffine.Point).factorial =
      iteratedDeriv (Module.finrank ℤ E.toAffine.Point) L 1 / (Module.finrank ℤ E.toAffine.Point).factorial := by
    rw [hr]
  have hq : bsdQuotient E C t b e = bsdQuotient E' C' t' b' e' := by
    exact_mod_cast h1.symm.trans (h12.symm.trans h2)
  exact ⟨hq, by rw [hq]; exact sha_eq_quotient hS' hC' ht' hb' e'⟩

/-- **Cassels' invariance, in the form "the `L`-series determines the BSD quotient".** -/
theorem bsdQuotient_eq_of_lseries {E' : WeierstrassCurve ℚ} [E'.IsElliptic] (hS : StrongBSD E) (hS' : StrongBSD E')
    (hser : ∀ s : ℂ, 3 / 2 < s.re → E.LSeries s = E'.LSeries s) :
    Module.finrank ℤ E.toAffine.Point = Module.finrank ℤ E'.toAffine.Point ∧
      ∀ C : WeierstrassCurve.VariableChange ℚ, IsGloballyMinimal (C • E) →
      ∀ t : Nat.Primes → ℕ, HasTamagawaNumbers E t → ∀ b : LatticeBilinearForm E, IsNeronTatePairing E b →
      ∀ e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E),
      ∀ C' : WeierstrassCurve.VariableChange ℚ, IsGloballyMinimal (C' • E') →
      ∀ t' : Nat.Primes → ℕ, HasTamagawaNumbers E' t' → ∀ b' : LatticeBilinearForm E', IsNeronTatePairing E' b' →
      ∀ e' : Module.Basis (Fin (Module.finrank ℤ E'.toAffine.Point)) ℤ (MordellWeilLattice E'),
        bsdQuotient E C t b e = bsdQuotient E' C' t' b' e' := by
  obtain ⟨hr, h⟩ := sha_from_lseries hS hS' hser
  exact ⟨hr, fun C hC t ht b hb e C' hC' t' ht' b' hb' e' => (h C hC t ht b hb e C' hC' t' ht' b' hb' e').1⟩

end RH.StrongBSD
