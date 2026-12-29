import Vendor.Whole.Dec29.StrongBSD.CasselsDouble

/-!
# OpenAI's alternating Cassels–Tate pairing, named

Tom, 2026-12-29: "can we just bring what we need in a a hypothesis", "Name it".

For every elliptic curve over ℚ, Ш carries the Cassels–Tate pairing into `ℚ/ℤ`, nondegenerate and alternating. The principal
polarization of the origin line bundle makes it alternating. This is OpenAI's theorem (December 25, `BSD/Common/AV/CasselsElliptic.lean`):
`EC.origin_class`, `EC.exists_cross_pairing`, `Biext.ct_alternating`, giving `AV.double_sha_of_dim_one` and `AV.square_sha_of_dim_one`.
Here it is stated on the tree's Ш (`LocallyTrivialClasses`) as the named statement `CasselsTateAlternating`, the way strong BSD is
`StrongBSD E`.

* **`CasselsTateAlternating`**: every elliptic curve over ℚ has a `CasselsTatePairingQ`.
* **`sha_double_all`**: then for every curve `Ш ≃ M × M` and `|Ш| = |M|²`; **`sha_isSquare_all`**: `|Ш|` is a square.
* **`analytic_sha_double_all_of`**: with strong BSD, `L*(E, 1) · |T|² / (Ω R ∏ c_p) = |M|²` for every curve.
* **`bf_partition_square_all`**: every BF theory of `TopologicalOrder.lean` has partition function `(|E(ℚ)/n| · |L|)²`.

Their proof's import cone is 718 modules, of which 361 are built here. It is not compiled on our pin.
-/

set_option autoImplicit false

noncomputable section

namespace RH.StrongBSD

/-- **The alternating Cassels–Tate pairing for every elliptic curve over ℚ**: Ш is a finite abelian group with an alternating pairing
into `ℚ/ℤ`, nondegenerate. OpenAI's theorem (`AV.double_sha_of_dim_one`, December 25), stated on the tree's Ш. -/
def CasselsTateAlternating : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], Nonempty (CasselsTatePairingQ E)

/-- **Ш ≅ M × M for every elliptic curve over ℚ**, and `|Ш| = |M|²`. -/
theorem sha_double_all (h : CasselsTateAlternating) (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (M : Type) (_ : AddCommGroup M), Nonempty (LocallyTrivialClasses E ≃ M × M) ∧
      Nat.card (LocallyTrivialClasses E) = Nat.card M ^ 2 := by
  obtain ⟨P⟩ := h E
  obtain ⟨M, i, -, he, hM⟩ := sha_double P
  exact ⟨M, i, he, hM⟩

/-- **`|Ш|` is a square for every elliptic curve over ℚ.** -/
theorem sha_isSquare_all (h : CasselsTateAlternating) (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    IsSquare (Nat.card (LocallyTrivialClasses E)) := by
  obtain ⟨P⟩ := h E
  exact sha_isSquare P.toReal

/-- **With strong BSD, the analytic order of Ш is `|M|²` for every elliptic curve over ℚ**, `Ш ≃ M × M`. -/
theorem analytic_sha_double_all_of (h : CasselsTateAlternating) {E : WeierstrassCurve ℚ} [E.IsElliptic] (hS : StrongBSD E)
    {L : ℂ → ℂ} (hL : Continues E L)
    {C : WeierstrassCurve.VariableChange ℚ} (hC : IsGloballyMinimal (C • E)) {t : Nat.Primes → ℕ} (ht : HasTamagawaNumbers E t)
    {b : LatticeBilinearForm E} (hb : IsNeronTatePairing E b)
    (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    ∃ (M : Type) (_ : AddCommGroup M), Nonempty (LocallyTrivialClasses E ≃ M × M) ∧
      iteratedDeriv (Module.finrank ℤ E.toAffine.Point) L 1 /
        (Module.finrank ℤ E.toAffine.Point).factorial * ((Nat.card (mordellWeilTorsion E) : ℝ) : ℂ) ^ 2 /
        ((omegaIntegral ((C • E).baseChange ℝ) * regulator E b e * (((∏ᶠ p, t p : ℕ)) : ℝ) : ℝ) : ℂ) =
        (Nat.card M : ℂ) ^ 2 := by
  obtain ⟨P⟩ := h E
  exact analytic_sha_double_of hS P hL hC ht hb e

/-- **The BF partition function is a square for every elliptic curve over ℚ.** -/
theorem bf_partition_square_all (h : CasselsTateAlternating) {E : WeierstrassCurve ℚ} [E.IsElliptic] {n : ℕ} (T : BFTheory E n) :
    ∃ m : ℕ, T.partition = (m : ℂ) ^ 2 := by
  obtain ⟨P⟩ := h E
  obtain ⟨L, hL⟩ := bf_partition_square T P.toReal
  exact ⟨_, hL⟩

end RH.StrongBSD
