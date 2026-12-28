import Vendor.Whole.Dec27.GLnPolarized.AlpogeBridge
import Vendor.Whole.Nov07.ESWeilFromWeil

/-!
# The Weil conjectures give Alpöge's three root conditions

Tom, 2026-12-28: "Write the join", "Derive RootsPure, RootsIntegral and RootsIn from WeilConjecturesStatement's A_i; port
keeps building".

The Riemann hypothesis for the standard and Rankin–Selberg `L`-functions of a regular algebraic polarized cuspidal `π` on
`GL_n` (`RH.GLnPolarized.zeros_on_line_of_pure`, `rankinSelberg_zeros_on_line`, `Join.lean`) needs OpenAI's `IsPure` for
`π`'s Galois representation, and `RH.GLnPolarized.Alpoge.isPure_of_frobEig` (`AlpogeBridge.lean`) reduces that to three
conditions on the Frobenius roots `B` at almost every place: `RootsPure` (every conjugate of every root has size
`q^{w/2}`), `RootsIntegral`, `RootsIn E'` (power sums in one number field). `RootsPure` is Ramanujan for `π`.

The Weil conjectures (`WeilConjecturesStatement`, the LeanEval form of AxiomMath/Weil's `weil_conjectures`) give, for every
smooth proper geometrically irreducible `X` of dimension `d` over a field with `q` elements, multisets `A i`, `i ≤ 2d`,
stable under every automorphism of `ℂ`, of algebraic integers of absolute value `√(q^i)`. Here:

* `rootsPure_of_stable`: every sub-multiset of such an `A i` is `RootsPure q i`. A ring endomorphism `τ` of `ℂ` agrees on
  algebraic numbers with an automorphism `σ` (OpenAI's `aut_on_algebraic`), and `σ` maps `A i` to itself;
* `rootsIntegral_of_le`: and `RootsIntegral`;
* `rootsIn_bot_of_stable`: the whole `A i` is `RootsIn ⊥`, its power sums rational (OpenAI's `moments_iff`: power sums in
  `E` iff stable under the automorphisms fixing `E`);
* `weil_roots`: the three conditions for every `A i` of every `X`, with the trace formula;
* `InCohomology q w B`: the input left, named: `B` sits inside the weight-`w` multiset of some such variety over a field
  with `q` elements (for every multiset the statement admits for it);
* `isPure_of_inCohomology`: with the Weil conjectures, Frobenius roots `InCohomology` at almost every place, with power sums
  in one number field `E'` (`π`'s coefficient field), give `IsPure`; `isPure_of_eq_cohomology`: when the roots are the whole
  weight-`w` multiset, `E' = ℚ` and no field hypothesis is left.

So Ramanujan for `π`, as the root conditions ask it, is the Weil conjectures plus `InCohomology`: `π`'s Frobenius roots
occur in the cohomology of a variety (for `GL_n`, of a unitary Shimura variety: Harris–Taylor, Shin, Caraiani). The tree
has neither that occurrence nor another proof of the purity; `Vendor/Whole/Dec27/SyntheticRR/HilbertPolya.lean` is the
operator of `ζ`'s zeros, built from them, and does not touch Satake parameters.

`RH.WeilDischarge.weilConjectures` (`Vendor/Whole/Dec28/WeilDischarge`, AxiomMath's theorem through `Ports/AxiomWeil`) is
the hypothesis `hW` here, once the port compiles.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry
open NumberField IsDedekindDomain Filter
open Formalism.ConjugateSelfDual (G Qbar normV)
open OAI.NumberTheory.BirchSwinnertonDyer OAI.NumberTheory.BirchSwinnertonDyer.BSD
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian (Galois)
open RH.GLnPolarized.Alpoge (RootsPure RootsIntegral RootsIn realization isPure_of_frobEig)

namespace RH.GLnPolarized.WeilRoots

/-! ## 1. One Weil multiset -/

/-- **Purity from the Weil conjectures' form.** Let `Λ` be stable under every automorphism of `ℂ`, of algebraic integers of
absolute value `√(q^w)`. Then every conjugate of every element of a sub-multiset `B ≤ Λ` has size `q^{w/2}`. -/
theorem rootsPure_of_stable {q w : ℕ} {Λ : Multiset ℂ} (hstab : ∀ φ : ℂ ≃+* ℂ, Λ.map φ = Λ)
    (habs : ∀ α ∈ Λ, IsIntegral ℤ α ∧ ‖α‖ = √((q : ℝ) ^ w)) {B : Multiset ℂ} (hB : B ≤ Λ) :
    RootsPure q w B := by
  intro x hx τ
  have hxΛ : x ∈ Λ := Multiset.mem_of_le hB hx
  have halg : IsAlgebraic ℚ x := ((habs x hxΛ).1.tower_top (A := ℚ)).isAlgebraic
  obtain ⟨σ, hσ⟩ := aut_on_algebraic τ
  rw [← hσ x halg]
  have hσx : σ x ∈ Λ := by
    rw [← hstab σ]
    exact Multiset.mem_map_of_mem _ hxΛ
  rw [(habs _ hσx).2, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  ring_nf

/-- **Integrality from the Weil conjectures' form**: a sub-multiset of a multiset of algebraic integers. -/
theorem rootsIntegral_of_le {q w : ℕ} {Λ : Multiset ℂ}
    (habs : ∀ α ∈ Λ, IsIntegral ℤ α ∧ ‖α‖ = √((q : ℝ) ^ w)) {B : Multiset ℂ} (hB : B ≤ Λ) :
    RootsIntegral B :=
  fun x hx => (habs x (Multiset.mem_of_le hB hx)).1

/-- **One number field, `ℚ`, from stability**: a multiset stable under every automorphism of `ℂ` has rational power sums. -/
theorem rootsIn_bot_of_stable {Λ : Multiset ℂ} (hstab : ∀ φ : ℂ ≃+* ℂ, Λ.map φ = Λ) : RootsIn ⊥ Λ :=
  moments_iff.mpr fun σ _ => hstab σ

/-! ## 2. Every Weil multiset of every variety -/

/-- The body of `WeilConjecturesStatement` for one variety `X` of dimension `d` and one choice of multisets `A`. -/
def WeilBody (F : Type) [Finite F] [Field F] (X : Over (Spec (.of F))) (d : ℕ) (A : ℕ → Multiset ℂ) : Prop :=
  A 0 = {1} ∧
    (∀ i ≤ 2 * d, A (2 * d - i) = (A i).map (Nat.card F ^ d / · : ℂ → ℂ) ∧
      (∀ φ : ℂ ≃+* ℂ, (A i).map φ = A i) ∧
      ∀ α ∈ A i, IsIntegral ℤ α ∧ ‖α‖ = √(Nat.card F ^ i)) ∧
    ∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E],
      Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) =
      ∑ i ∈ Finset.Iic (2 * d), (-1) ^ i * ((A i).map (· ^ Module.finrank F E)).sum

/-- The statement is the existence of a `WeilBody` for every variety. -/
theorem exists_weilBody (hW : RHIntake.WeilDeligne.WeilConjecturesStatement)
    (F : Type) [Finite F] [Field F] (X : Over (Spec (.of F))) [GeometricallyIrreducible X.hom] [IsProper X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom] : ∃ A, WeilBody F X d A :=
  hW F X d

/-- **The three root conditions from the Weil conjectures.** For every smooth proper geometrically irreducible `X` of
dimension `d` over a field with `q` elements, the multisets `A i` of the Weil conjectures are pure of weight `i`, integral,
and have rational power sums, `i ≤ 2d`; with the trace formula. -/
theorem weil_roots (hW : RHIntake.WeilDeligne.WeilConjecturesStatement)
    (F : Type) [Finite F] [Field F] (X : Over (Spec (.of F))) [GeometricallyIrreducible X.hom] [IsProper X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom] :
    ∃ A : ℕ → Multiset ℂ, WeilBody F X d A ∧
      ∀ i ≤ 2 * d, RootsPure (Nat.card F) i (A i) ∧ RootsIntegral (A i) ∧ RootsIn ⊥ (A i) := by
  obtain ⟨A, hA⟩ := exists_weilBody hW F X d
  refine ⟨A, hA, fun i hi => ?_⟩
  obtain ⟨-, hstab, habs⟩ := hA.2.1 i hi
  have habs' : ∀ α ∈ A i, IsIntegral ℤ α ∧ ‖α‖ = √((Nat.card F : ℝ) ^ i) := by
    intro α hα
    simpa using habs α hα
  exact ⟨rootsPure_of_stable hstab habs' le_rfl, rootsIntegral_of_le habs' le_rfl, rootsIn_bot_of_stable hstab⟩

/-! ## 3. The input left, and purity -/

/-- **`B` occurs in the cohomology of a variety**, the input the Weil conjectures leave: there is a smooth proper
geometrically irreducible `X` of dimension `d ≥ w/2` over a field with `q` elements such that `B` sits inside the
weight-`w` multiset `A w` of every `A` the Weil conjectures admit for `X`. -/
def InCohomology (q w : ℕ) (B : Multiset ℂ) : Prop :=
  ∃ (F : Type) (_ : Finite F) (_ : Field F) (_ : Nat.card F = q) (X : Over (Spec (.of F)))
    (_ : GeometricallyIrreducible X.hom) (_ : IsProper X.hom) (d : ℕ) (_ : SmoothOfRelativeDimension d X.hom),
    w ≤ 2 * d ∧ ∀ A : ℕ → Multiset ℂ, WeilBody F X d A → B ≤ A w

/-- **`B` is the whole weight-`w` cohomology of a variety**: as `InCohomology`, with `B = A w`. -/
def EqCohomology (q w : ℕ) (B : Multiset ℂ) : Prop :=
  ∃ (F : Type) (_ : Finite F) (_ : Field F) (_ : Nat.card F = q) (X : Over (Spec (.of F)))
    (_ : GeometricallyIrreducible X.hom) (_ : IsProper X.hom) (d : ℕ) (_ : SmoothOfRelativeDimension d X.hom),
    w ≤ 2 * d ∧ ∀ A : ℕ → Multiset ℂ, WeilBody F X d A → B = A w

/-- Roots in cohomology are pure and integral. -/
theorem roots_of_inCohomology (hW : RHIntake.WeilDeligne.WeilConjecturesStatement) {q w : ℕ} {B : Multiset ℂ}
    (h : InCohomology q w B) : RootsPure q w B ∧ RootsIntegral B := by
  obtain ⟨F, _, _, rfl, X, _, _, d, _, hw, hB⟩ := h
  obtain ⟨A, hA⟩ := exists_weilBody hW F X d
  obtain ⟨-, hstab, habs⟩ := hA.2.1 w hw
  have habs' : ∀ α ∈ A w, IsIntegral ℤ α ∧ ‖α‖ = √((Nat.card F : ℝ) ^ w) := by
    intro α hα
    simpa using habs α hα
  exact ⟨rootsPure_of_stable hstab habs' (hB A hA), rootsIntegral_of_le habs' (hB A hA)⟩

/-- Roots that are the whole weight-`w` cohomology are pure, integral, with rational power sums. -/
theorem roots_of_eqCohomology (hW : RHIntake.WeilDeligne.WeilConjecturesStatement) {q w : ℕ} {B : Multiset ℂ}
    (h : EqCohomology q w B) : RootsPure q w B ∧ RootsIntegral B ∧ RootsIn ⊥ B := by
  obtain ⟨F, _, _, rfl, X, _, _, d, _, hw, hB⟩ := h
  obtain ⟨A, hA⟩ := exists_weilBody hW F X d
  obtain ⟨-, hstab, habs⟩ := hA.2.1 w hw
  have habs' : ∀ α ∈ A w, IsIntegral ℤ α ∧ ‖α‖ = √((Nat.card F : ℝ) ^ w) := by
    intro α hα
    simpa using habs α hα
  rw [hB A hA]
  exact ⟨rootsPure_of_stable hstab habs' le_rfl, rootsIntegral_of_le habs' le_rfl, rootsIn_bot_of_stable hstab⟩

/- The grh-compact port (imported through `Join.lean`) makes `Classical.decEq` an instance at priority 101; Alpöge's
`FrobEig` was elaborated with `instDecidableEqFin`, kept here as `AlpogeBridge.lean` keeps it. -/
attribute [local instance high] instDecidableEqFin

variable {K : Type} [Field K] [NumberField K] {ℓ : Nat.Primes} {n : ℕ} [Places K] [Algebra ℚ_[ℓ] ℂ]
variable (ι : Qbar ℓ ≃+* ℂ) (r : G K (AlgebraicClosure K) →* Matrix.GeneralLinearGroup (Fin n) (Qbar ℓ))

/-- **Purity from the Weil conjectures and cohomology.** A continuous `r` whose traces lie in a finite extension of `ℚ_ℓ`,
whose Frobenius roots at almost every place occur in the weight-`w` cohomology of a variety over the residue field with
power sums in one number field `E'`, has contragredient pure of weight `w` in OpenAI's sense, given the Weil conjectures. -/
theorem isPure_of_inCohomology (hW : RHIntake.WeilDeligne.WeilConjecturesStatement)
    (hι : ∀ x : ℚ_[ℓ], algebraMap ℚ_[ℓ] ℂ x = ι (algebraMap ℚ_[ℓ] (Qbar ℓ) x))
    (hr : Continuous r) (L : Submodule ℚ_[ℓ] (Qbar ℓ)) [FiniteDimensional ℚ_[ℓ] L]
    (hL : ∀ g, (r g : Matrix (Fin n) (Fin n) (Qbar ℓ)).trace ∈ L)
    (E' : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E'] (w : ℕ)
    (hgeom : ∀ᶠ p : HeightOneSpectrum (𝓞 K) in cofinite, ∃ B : Multiset ℂ,
      UpperTheory.V.Af.FrobEig ι r p B ∧ InCohomology (normV p) w B ∧ RootsIn E' B) :
    IsPure (standard K) ℓ E' w (realization ι r) := by
  refine isPure_of_frobEig ι r hι hr L hL E' w (hgeom.mono fun p ⟨B, hB, hc, hin⟩ => ?_)
  obtain ⟨hpure, hint⟩ := roots_of_inCohomology hW hc
  exact ⟨B, hB, hpure, hint, hin⟩

/-- **Purity over `ℚ` from the whole cohomology.** When the Frobenius roots at almost every place are the whole weight-`w`
multiset of a variety over the residue field, the power sums are rational and `IsPure` holds with `E' = ℚ`. -/
theorem isPure_of_eqCohomology (hW : RHIntake.WeilDeligne.WeilConjecturesStatement)
    (hι : ∀ x : ℚ_[ℓ], algebraMap ℚ_[ℓ] ℂ x = ι (algebraMap ℚ_[ℓ] (Qbar ℓ) x))
    (hr : Continuous r) (L : Submodule ℚ_[ℓ] (Qbar ℓ)) [FiniteDimensional ℚ_[ℓ] L]
    (hL : ∀ g, (r g : Matrix (Fin n) (Fin n) (Qbar ℓ)).trace ∈ L) (w : ℕ)
    (hgeom : ∀ᶠ p : HeightOneSpectrum (𝓞 K) in cofinite, ∃ B : Multiset ℂ,
      UpperTheory.V.Af.FrobEig ι r p B ∧ EqCohomology (normV p) w B) :
    IsPure (standard K) ℓ ⊥ w (realization ι r) := by
  refine isPure_of_frobEig ι r hι hr L hL ⊥ w (hgeom.mono fun p ⟨B, hB, hc⟩ => ?_)
  obtain ⟨hpure, hint, hin⟩ := roots_of_eqCohomology hW hc
  exact ⟨B, hB, hpure, hint, hin⟩

end RH.GLnPolarized.WeilRoots
