import Vendor.Whole.Dec29.StrongBSD.OAIDouble
import Vendor.Whole.Dec29.StrongBSD.CasselsTate

/-!
# Ш ≅ M × M: two copies, the charges `e` and the fluxes `m`

Tom, 2026-12-29: "Ш ≅ M × M. Prove the strong form, two copies e and m, as OpenAI's Double does".

The Cassels–Tate pairing takes values in `ℚ/ℤ`. With it, OpenAI's `Double.alternating` (ported unchanged in `OAIDouble.lean`) splits
Ш as `M × M`. In the toric code the anyons are `e × m`, with `e ≅ m ≅ ℤ/n` and braiding the alternating pairing. Here
`e ≅ m ≅ M`, built as `⊕ (ℤ/n_i)` from the successive pairs `⟨x_i, y_i⟩ = 1/n_i`.

* **`qToR`**, **`qToR_injective`**: `ℚ/ℤ ↪ ℝ/ℤ`.
* **`CasselsTatePairingQ`**: Ш as a finite abelian group with an alternating pairing into `ℚ/ℤ`, nondegenerate on the right (OpenAI's
  hypotheses). **`toReal`**: the same pairing in `ℝ/ℤ`, a `CasselsTatePairing` of `CasselsTate.lean` (left nondegeneracy from skewness).
* **`sha_double`**: `Ш ≃ M × M` and `|Ш| = |M|²`.
* **`sector_sizes`**: each copy `M` has the size of a Lagrangian `L = L^⊥` of `CasselsTate.lean`, `|M| = |L|`. Two
  descriptions of one sector: half of Ш as a subgroup, and one factor of a splitting.
* **`analytic_sha_double_of`**: under strong BSD, `L*(E, 1) · |T|² / (Ω R ∏ c_p) = |M|²`, with Ш ≃ M × M.

**What is not trivial and what is.** The content is OpenAI's induction (`OAIDouble.Double.alternating`). `qToR_injective` is
`ℤ = ℚ ∩ ℤ`. `sector_sizes` compares two square roots of `|Ш|`. For elliptic curves the pairing is OpenAI's: their
`AV.square_sha_of_dim_one` builds it alternating from the origin line bundle, in the strong-BSD cone that is not compiled here.
`CasselsTatePairingQ` is that input.
-/

set_option autoImplicit false

noncomputable section

namespace RH.StrongBSD

open OAIDouble

/-! ## `ℚ/ℤ` inside `ℝ/ℤ` -/

/-- **`ℚ/ℤ → ℝ/ℤ`**, induced by `ℚ ⊆ ℝ`. -/
def qToR : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.map (AddSubgroup.zmultiples (1 : ℚ)) (AddSubgroup.zmultiples (1 : ℝ))
    ((Rat.castHom ℝ : ℚ →+* ℝ) : ℚ →+ ℝ) (by
      rw [AddSubgroup.zmultiples_le, AddSubgroup.mem_comap]
      simpa using AddSubgroup.mem_zmultiples (1 : ℝ))

/-- **It is injective**: a rational that is an integer in `ℝ` is an integer. -/
theorem qToR_injective : Function.Injective qToR := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h1 : ((q : ℝ) : AddCircle (1 : ℝ)) = 0 := hx
  rw [AddCircle.coe_eq_zero_iff] at h1
  obtain ⟨n, hn⟩ := h1
  change ((q : ℚ) : AddCircle (1 : ℚ)) = 0
  rw [AddCircle.coe_eq_zero_iff]
  refine ⟨n, ?_⟩
  have h2 : ((n : ℚ) : ℝ) = (q : ℝ) := by
    rw [Rat.cast_intCast]
    simpa [zsmul_eq_mul] using hn
  have h3 : (n : ℚ) = q := Rat.cast_injective h2
  simpa [zsmul_eq_mul] using h3

/-! ## The Cassels–Tate pairing in `ℚ/ℤ` -/

/-- **A Cassels–Tate pairing on Ш, valued in `ℚ/ℤ`**: Ш as a finite abelian group with an alternating pairing, nondegenerate on the
right, OpenAI's hypotheses for `Double.alternating`. -/
structure CasselsTatePairingQ (E : WeierstrassCurve ℚ) [E.IsElliptic] where
  G : Type
  [add : AddCommGroup G]
  [fin : Fintype G]
  equiv : LocallyTrivialClasses E ≃ G
  pair : G →+ G →+ OAIDouble.QModZ
  alternating : ∀ a, pair a a = 0
  nondegenerate : ∀ y, (∀ x, pair x y = 0) → y = 0

attribute [instance] CasselsTatePairingQ.add CasselsTatePairingQ.fin

variable {E : WeierstrassCurve ℚ} [E.IsElliptic]

/-- **The same pairing in `ℝ/ℤ`**, a `CasselsTatePairing`. Left nondegeneracy follows from the right by skewness. -/
def CasselsTatePairingQ.toReal (P : CasselsTatePairingQ E) : CasselsTatePairing E where
  G := P.G
  equiv := P.equiv
  pair := (AddMonoidHom.compHom qToR).comp P.pair
  alternating a := by
    show qToR (P.pair a a) = 0
    rw [P.alternating a, map_zero]
  nondegenerate a ha := P.nondegenerate a fun x => by
    have h0 : P.pair a x = 0 := qToR_injective (by rw [map_zero]; exact ha x)
    have h := P.alternating (x + a)
    simp only [map_add, AddMonoidHom.add_apply, P.alternating x, P.alternating a, zero_add, add_zero, h0] at h
    exact h

/-- **Ш ≅ M × M**: two copies, the charges and the fluxes; `|Ш| = |M|²`. -/
theorem sha_double (P : CasselsTatePairingQ E) :
    ∃ (M : Type) (_ : AddCommGroup M), Nonempty (P.G ≃+ M × M) ∧ Nonempty (LocallyTrivialClasses E ≃ M × M) ∧
      Nat.card (LocallyTrivialClasses E) = Nat.card M ^ 2 := by
  obtain ⟨M, i, ⟨e⟩⟩ := OAIDouble.Double.alternating P.pair P.alternating P.nondegenerate
  refine ⟨M, i, ⟨e⟩, ⟨P.equiv.trans e.toEquiv⟩, ?_⟩
  rw [Nat.card_congr (P.equiv.trans e.toEquiv), Nat.card_prod, sq]

/-- **Each copy has the size of a Lagrangian**: `Ш ≃ M × M` and a Lagrangian `L = L^⊥` of the same pairing in `ℝ/ℤ`, with `|M| = |L|`
and `|Ш/L| = |L|`. -/
theorem sector_sizes (P : CasselsTatePairingQ E) :
    ∃ (M : Type) (_ : AddCommGroup M) (L : AddSubgroup P.toReal.G), Nonempty (LocallyTrivialClasses E ≃ M × M) ∧
      Nat.card M = Nat.card L ∧ Nat.card (P.toReal.G ⧸ L) = Nat.card L := by
  obtain ⟨M, i, -, he, hM⟩ := sha_double P
  obtain ⟨L, hq, hL⟩ := sha_card_eq_sq P.toReal
  refine ⟨M, i, L, he, Nat.pow_left_injective two_ne_zero (hM.symm.trans hL), hq⟩

/-- **The analytic order of Ш is `|M|²` for `Ш ≃ M × M`**: under strong BSD, `L*(E, 1) · |T|² / (Ω R ∏ c_p) = |M|²`. -/
theorem analytic_sha_double_of (hS : StrongBSD E) (P : CasselsTatePairingQ E) {L : ℂ → ℂ} (hL : Continues E L)
    {C : WeierstrassCurve.VariableChange ℚ}
    (hC : IsGloballyMinimal (C • E)) {t : Nat.Primes → ℕ} (ht : HasTamagawaNumbers E t) {b : LatticeBilinearForm E}
    (hb : IsNeronTatePairing E b) (e : Module.Basis (Fin (Module.finrank ℤ E.toAffine.Point)) ℤ (MordellWeilLattice E)) :
    ∃ (M : Type) (_ : AddCommGroup M), Nonempty (LocallyTrivialClasses E ≃ M × M) ∧
      iteratedDeriv (Module.finrank ℤ E.toAffine.Point) L 1 /
        (Module.finrank ℤ E.toAffine.Point).factorial * ((Nat.card (mordellWeilTorsion E) : ℝ) : ℂ) ^ 2 /
        ((omegaIntegral ((C • E).baseChange ℝ) * regulator E b e * (((∏ᶠ p, t p : ℕ)) : ℝ) : ℝ) : ℂ) =
        (Nat.card M : ℂ) ^ 2 := by
  obtain ⟨M, i, -, he, hM⟩ := sha_double P
  refine ⟨M, i, he, ?_⟩
  rw [← sha_eq_of_continues hS hL hC ht hb e, hM]
  norm_cast

end RH.StrongBSD
