import Vendor.Whole.Dec29.StrongBSD.DensityLeading

/-!
# Ш from the densities

Tom, 2026-12-29: "prove Ш from the densities", "build all 3 please".

Hohenberg–Kohn says the densities of the primes fix the system (`RH.DensityFunctional.hohenberg_kohn`, on `poissonK_cos_inj`). For an
elliptic curve over ℚ the system is its `L`-function. Strong BSD (OpenAI's `strong_bsd`, stated here word for word as
`RH.StrongBSD.StrongBSD`) turns the `L`-function's leading coefficient into `Ω R |Ш| ∏ c_p / |E(ℚ)_tors|²`. So the densities fix the
order of the Tate–Shafarevich group, the one part of the arithmetic that no local measurement sees. Its classes are trivial at every prime
and at `∞` (`IsLocallyTrivialCocycle`).

* **`leading_ne_zero`**: with no hypothesis, `L(E, s)` has a nonzero leading coefficient at `1`: its order is exactly the rank (weakBSD,
  `order_curveL_eq_finrank`).
* **`bsdQuotient_ne_zero`**, **`omega_ne_zero`**, **`regulator_ne_zero`**, **`sha_card_ne_zero`**: so under strong BSD the BSD quotient is
  nonzero. In particular the real period is nonzero and the Néron–Tate pairing is nondegenerate on every basis.
* **`sha_eq`**: `|Ш| = L*(E, 1) · |E(ℚ)_tors|² / (Ω R ∏ c_p)`.
* **`curveL_eq_of_den`**: two curves with the same local factor at every prime have the same `L`-function.
* **`coeff_eq_of_density`**: at a prime where `√p c_p = a_p` with `|c_p| ≤ 2`, one value of the density at the angle `0`, at any time
  `σ > 0`, fixes `a_p` (Hohenberg–Kohn at one prime).
* **`sha_from_densities`**: take two curves whose densities agree at every prime outside a set `S`, where both local factors are
  `1 − a_p p^{−s} + p · p^{−2s}`, and whose local factors agree on `S`. They have the same `L`-function and the same rank. The order of
  `Ш` of the second is the first curve's BSD quotient times `|T'|²/(Ω' R' ∏ c'_p)`. For every curve such densities exist with `S`
  finite (`RH.DensityFunctional.exists_presentation`).
* **`bsdQuotient_eq_of_den`**: Cassels' invariance in the form `L`-function determines BSD quotient. Two curves with the same local
  factors have equal `Ω R |Ш| ∏ c_p / |T|²`. Isogenous curves have the same local factors (their Tate modules agree); that step is not
  in the tree.

**What it teaches.** Ш is invisible to every local probe, by definition, yet its size is a functional of the local densities. This is
the density-functional principle in its strongest form: the density determines even the data that no single prime sees. The rest of
the BSD quotient is local or geometric. `Ω` is the archimedean volume, `R` the volume of the zero-mode lattice, `c_p` the degeneracies at
the bad primes, `|T|²` the symmetry divided out. Ш is what is left once those are taken out of the leading coefficient.

**What is not trivial and what is.** `sha_eq` is algebra on strong BSD once `bsdQuotient_ne_zero` is known; the nonvanishing is the
point, and it comes from the order being exactly the rank. `curveL_eq_of_den` is uniqueness of the entire Euler product.
`coeff_eq_of_density` is Hohenberg–Kohn at one prime.
-/

set_option autoImplicit false

noncomputable section

namespace RH.StrongBSD

open Filter Topology
open RH.DensityFabric
open RH.Hammer.WeilCohnElkies (poissonK)
open OAI.NumberTheory.RankCircuits.HW (den basePow localFactor)

variable {E : WeierstrassCurve ℚ} [E.IsElliptic]

/-! ## 1. Ш from the leading coefficient -/

/-- **The leading coefficient of `L(E, s)` at `1` is nonzero**, with no hypothesis: the order is exactly the rank. -/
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

/-- **Under strong BSD the BSD quotient is nonzero**, for every minimal model, Tamagawa numbers, pairing and basis. -/
theorem bsdQuotient_ne_zero (hS : StrongBSD E) {C : WeierstrassCurve.VariableChange ℚ} (hC : IsGloballyMinimal (C • E))
    {t : Nat.Primes → ℕ} (ht : HasTamagawaNumbers E t) {b : LatticeBilinearForm E} (hb : IsNeronTatePairing E b)
    (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    bsdQuotient E C t b e ≠ 0 := by
  have h := leading_ne_zero E
  rw [leading_curveL hS hC ht hb e] at h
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

/-- **`|Ш| = L*(E, 1) · |E(ℚ)_tors|² / (Ω R ∏ c_p)`**: the order of the Tate–Shafarevich group from the leading coefficient of the
`L`-function. -/
theorem sha_eq (hS : StrongBSD E) {C : WeierstrassCurve.VariableChange ℚ} (hC : IsGloballyMinimal (C • E))
    {t : Nat.Primes → ℕ} (ht : HasTamagawaNumbers E t) {b : LatticeBilinearForm E} (hb : IsNeronTatePairing E b)
    (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    ((Nat.card (LocallyTrivialClasses E) : ℝ) : ℂ) =
      iteratedDeriv (Module.finrank ℤ E.toAffine.Point) (RH.DensityFunctional.curveL E) 1 /
        (Module.finrank ℤ E.toAffine.Point).factorial * ((Nat.card (mordellWeilTorsion E) : ℝ) : ℂ) ^ 2 /
        ((omegaIntegral ((C • E).baseChange ℝ) * regulator E b e * (((∏ᶠ p, t p : ℕ)) : ℝ) : ℝ) : ℂ) := by
  rw [leading_curveL hS hC ht hb e, sha_eq_quotient hS hC ht hb e]
  push_cast
  ring

/-! ## 2. The densities fix the `L`-function -/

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
  have hr : Module.finrank ℤ E.toAffine.Point = Module.finrank ℤ E'.toAffine.Point := by
    rw [← RH.DensityFunctional.order_curveL_eq_finrank E, ← RH.DensityFunctional.order_curveL_eq_finrank E', hL]
  refine ⟨hL, hr, fun C hC t ht b hb e C' hC' t' ht' b' hb' e' => ?_⟩
  have h1 := leading_curveL hS hC ht hb e
  have h2 := leading_curveL hS' hC' ht' hb' e'
  have h12 : iteratedDeriv (Module.finrank ℤ E'.toAffine.Point) (RH.DensityFunctional.curveL E') 1 /
      (Module.finrank ℤ E'.toAffine.Point).factorial =
      iteratedDeriv (Module.finrank ℤ E.toAffine.Point) (RH.DensityFunctional.curveL E) 1 /
      (Module.finrank ℤ E.toAffine.Point).factorial := by
    rw [hL, hr]
  have hq : bsdQuotient E C t b e = bsdQuotient E' C' t' b' e' := by
    exact_mod_cast h1.symm.trans (h12.symm.trans h2)
  exact ⟨hq, by rw [hq]; exact sha_eq_quotient hS' hC' ht' hb' e'⟩

/-- **Cassels' invariance, in the form "the `L`-function determines the BSD quotient"**: two curves with the same local factor at every
prime have the same rank and equal `Ω R |Ш| ∏ c_p / |T|²` for every choice of models, Tamagawa numbers, pairings and bases. -/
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
  obtain ⟨-, hr, h⟩ := sha_from_densities hS hS' (fun _ => 0) (fun _ => 0) Set.univ (fun p hp => absurd (Set.mem_univ p) hp)
    (fun p hp => absurd (Set.mem_univ p) hp) (fun p _ => h p)
  exact ⟨hr, fun C hC t ht b hb e C' hC' t' ht' b' hb' e' => (h C hC t ht b hb e C' hC' t' ht' b' hb' e').1⟩

/-- **Every curve has such densities with `S` finite**: tempered `c` with `√p c_p = a_p` and the local factor
`1 − a_p p^{−s} + p · p^{−2s}` at all but finitely many primes. -/
theorem exists_densities (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ c : Nat.Primes → ℝ, (∀ p, |c p| ≤ 2) ∧ ∀ᶠ p : Nat.Primes in cofinite, ∃ a : ℤ, √((p : ℕ) : ℝ) * c p = a ∧
      ∀ s : ℂ, den E p s = 1 - (a : ℂ) * basePow p s + ((p : ℕ) : ℂ) * basePow p s ^ 2 := by
  obtain ⟨c, G, hP, hfrob⟩ := RH.DensityFunctional.exists_presentation E (RH.DensityFunctional.isLFunction_curveL E)
  exact ⟨c, hP.tempered, hfrob⟩

end RH.StrongBSD
