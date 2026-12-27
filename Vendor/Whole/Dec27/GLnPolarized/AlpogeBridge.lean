import Vendor.Whole.Dec27.GLnPolarized.AlpogeDictionary
import Vendor.Whole.Dec27.GLnPolarized.Join
import Development.AutomorphicArithmetic.Foundations.GaloisRepresentations.TypeConditions.WeightsConjBis
import Development.AutomorphicArithmetic.Foundations.LocalLanglands.IsRecTOfIsRec
import Development.AutomorphicArithmetic.AutomorphicVarieties.AutomorphicForms.BlochKatoSelmerVanishes
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TracePlusMixed

/-!
# Alpöge's `Row0b` restated, and its representation as one of OpenAI's pure realizations

Tom, 2026-12-27: "Restate Row0b", "Port Row0b's statement only; prove its output plus three named inputs gives IsPure".

**The statement.** `UpperTheory.GalStar.Row0b` is Levent Alpöge's theorem that every regular algebraic polarized cuspidal `π`
on `GL_a` over a CM field has an `l`-adic Galois representation `r` with `PropsB`: continuous, semisimple, local–global
compatible away from `l` (against a local Langlands correspondence `rc` with `IsRecT`), Hodge–Tate weights from the
infinitesimal character, polarization symmetry of the weights, crystalline at spherical places over `l`. His proof,
`UpperTheory.Gal.Int.galoisLocalGlobalStrong_recParameter : Row0b recT`, builds `r` as an `l`-adic limit of traces of
representations made from Hecke characters through theta lifts (66,168 modules, not ported). Here, from
`Ports/AlpogeRow0b` (3,437 files of his release, unchanged): the statement `row0bStatement`, with `recT` restated word for
word (his `recT` sits in a file that imports the proof).

**The bridge.** `isPure_of_frobEig`: a continuous `r : Gal(K̄/K) →* GL_n(ℚ̄_ℓ)` with, at almost every place `w`, Alpöge's
`FrobEig ι r w B` (the Frobenius polynomials are `∏ (X − b)`, `b ∈ B`, and inertia acts trivially) gives OpenAI's
`IsPure` for the contragredient `realization ι r` once three facts hold of the roots `B`:
* `RootsPure q w B` (purity: every conjugate of every root has size `q^{w/2}`),
* `RootsIntegral B` (the roots are algebraic integers),
* `RootsIn E' B` (their power sums lie in one number field `E'`),
and the traces of `r` lie in a finite extension of `ℚ_ℓ` (`hL`), which OpenAI's `Weak` asks for. `isPure_of_props` is the same
for the `r` of `PropsB`, which supplies the continuity; `row0b_isPure` applies it to the representations `Row0b` gives.

**What else is needed, and where it is.** `PropsB` gives the Frobenius polynomials only against a local Langlands
correspondence: `FrobEig` at the unramified places is Alpöge's `UpperTheory.Gal.SV.frob_of_props_alt` (from `PropsB recT`, his
bundle of published inputs `Hypotheses'` and the Satake parameters `HasSat`, with `B = algSat n q (Satake)`), not ported; so
it is the hypothesis `hfrob` here. Purity of those roots is Ramanujan for `π`, the field `PropsB` lacks and Alpöge's
literature form `GlobalTheory.Published.GaloisRepOfPolarizedCuspidal` carries (`IsGalRepOf.pure`). The traces lying in a finite
extension of `ℚ_ℓ` is the Baire argument for a continuous representation of a compact group.

With these, `isPure_of_props` feeds `RH.GLnPolarized.zeros_on_line_of_pure`, `rankinSelberg_zeros_on_line` and
`irred_of_order` (`Join.lean`) directly: OpenAI's pole theorem and the reflection then give the Riemann hypothesis and
irreducibility for the completed functions of Alpöge's representation.
-/

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain Filter Polynomial Neutral.B1 Formalism.L2.Host Formalism.BasicNotions
  Formalism.BasicNotions.Loc Formalism.MainNotions.N
open Formalism.ConjugateSelfDual (G Qbar IsPlaceOver IsFrob normV)
open ReciprocityTheory.Gal (Dec Ine)
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands
  GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open OAI.NumberTheory.BirchSwinnertonDyer OAI.NumberTheory.BirchSwinnertonDyer.BSD
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian (Galois)

namespace RH.GLnPolarized.Alpoge

/- The grh-compact port (imported through `Join.lean`, `RH.GeneralGLn`) makes `Classical.decEq` an instance at priority 101
(`Ports/GrhCompact/Lib/General/LinearAlgebra/Base.lean:69`). Alpöge's `FrobEig` and `PropsB` were elaborated with
`instDecidableEqFin`; this keeps it here, as `Vendor/Whole/Dec15/GlobalShtuka/GlobalShtuka.lean` does. -/
attribute [local instance high] instDecidableEqFin

/-! ## 1. `Row0b`, restated -/

/-- Alpöge's local Langlands normalization for `Row0b`, word for word his `UpperTheory.Gal.Int.recT`
(`Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/Development.lean:18`). -/
def recT : UpperTheory.GalStar.RecNotion := fun h rc => UpperTheory.Zero.LLC.IsRecT h rc

/-- **Alpöge's `Row0b`**, the statement his `galoisLocalGlobalStrong_recParameter` proves: every regular algebraic polarized
cuspidal `π` on `GL_a` over a CM field has an `l`-adic Galois representation with `PropsB`. -/
abbrev row0bStatement : Prop := UpperTheory.GalStar.Row0b recT

/-! ## 2. The three facts about the roots -/

/-- **Purity**: every conjugate of every root has size `q^{w/2}`. -/
def RootsPure (q w : ℕ) (B : Multiset ℂ) : Prop := ∀ x ∈ B, ∀ τ : ℂ →+* ℂ, ‖τ x‖ = (q : ℝ) ^ ((w : ℝ) / 2)

/-- **Integrality**: every root is an algebraic integer. -/
def RootsIntegral (B : Multiset ℂ) : Prop := ∀ x ∈ B, IsIntegral ℤ x

/-- **One number field**: every power sum of the roots lies in `E'`. -/
def RootsIn (E' : IntermediateField ℚ ℂ) (B : Multiset ℂ) : Prop := ∀ m : ℕ, (B.map (· ^ m)).sum ∈ E'

/-! ## 3. The realization -/

variable {K : Type} [Field K] [NumberField K] {ℓ : Nat.Primes} {n : ℕ}

/-- The contragredient of `ι ∘ r`, as OpenAI's `Rho`: at `g`, the dual of `ι(r g)`. Its arithmetic Frobenius has the roots of
`r` at geometric Frobenius, which is how Alpöge's `FrobEig` reads them. -/
def realization (ι : Qbar ℓ ≃+* ℂ) (r : G K (AlgebraicClosure K) →* Matrix.GeneralLinearGroup (Fin n) (Qbar ℓ)) :
    Rho (Galois K) :=
  (Rho.ofGL ((Matrix.GeneralLinearGroup.map ι.toRingHom).comp r)).dual

variable (ι : Qbar ℓ ≃+* ℂ) (r : G K (AlgebraicClosure K) →* Matrix.GeneralLinearGroup (Fin n) (Qbar ℓ))

omit [NumberField K] in
theorem map_val (g : G K (AlgebraicClosure K)) :
    ((Matrix.GeneralLinearGroup.map ι.toRingHom (r g) : Matrix.GeneralLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      (r g : Matrix (Fin n) (Fin n) (Qbar ℓ)).map ι := by
  ext i j
  simp

theorem roots_realization (g : Galois K) :
    (realization ι r).roots g =
      ((r g⁻¹ : Matrix (Fin n) (Fin n) (Qbar ℓ)).charpoly.map ι.toRingHom).roots := by
  rw [realization, Rho.roots_dual, ← Rho.roots_inv, Rho.roots_ofGL, MonoidHom.comp_apply, map_val]
  exact congrArg Polynomial.roots (Matrix.charpoly_map _ ι.toRingHom)

theorem char_realization (g : Galois K) :
    (realization ι r).char g = ι (r g⁻¹ : Matrix (Fin n) (Fin n) (Qbar ℓ)).trace := by
  rw [realization, Rho.char_dual, Rho.char_ofGL, MonoidHom.comp_apply, map_val]
  simp [Matrix.trace, map_sum]

/-! ## 4. The bridge -/

variable [Places K] [Algebra ℚ_[ℓ] ℂ]

/-- **OpenAI's `IsPure` from Alpöge's Frobenius polynomials.** A continuous `r` whose traces lie in a finite extension of
`ℚ_ℓ`, with `FrobEig ι r w B` at almost every place and `B` pure of weight `w`, integral and with power sums in `E'`, has
contragredient pure of weight `w` in OpenAI's sense. -/
theorem isPure_of_frobEig
    (hι : ∀ x : ℚ_[ℓ], algebraMap ℚ_[ℓ] ℂ x = ι (algebraMap ℚ_[ℓ] (Qbar ℓ) x))
    (hr : Continuous r) (L : Submodule ℚ_[ℓ] (Qbar ℓ)) [FiniteDimensional ℚ_[ℓ] L]
    (hL : ∀ g, (r g : Matrix (Fin n) (Fin n) (Qbar ℓ)).trace ∈ L)
    (E' : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E'] (w : ℕ)
    (hfrob : ∀ᶠ p : HeightOneSpectrum (𝓞 K) in cofinite, ∃ B : Multiset ℂ,
      UpperTheory.V.Af.FrobEig ι r p B ∧ RootsPure (normV p) w B ∧ RootsIntegral B ∧ RootsIn E' B) :
    IsPure (standard K) ℓ E' w (realization ι r) := by
  have hv : ∀ᶠ v : FPlace K in cofinite, ∃ B : Multiset ℂ,
      UpperTheory.V.Af.FrobEig ι r v.toPrime B ∧ RootsPure (normV v.toPrime) w B ∧ RootsIntegral B ∧ RootsIn E' B :=
    (FPlace.equivPrime.injective.tendsto_cofinite).eventually hfrob
  refine ⟨‹_›, ?_, ?_, ?_⟩
  · -- `Weak`: the character is `ι ∘ trace ∘ r ∘ inv`, and `ι` is `ℚ_ℓ`-linear and continuous on the finite-dimensional `L`.
    intro f
    let ιL : Qbar ℓ →ₗ[ℚ_[ℓ]] ℂ :=
      { toFun := ι
        map_add' := map_add ι
        map_smul' := fun c y => by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← hι]
          rfl }
    let φ : L →ₗ[ℚ_[ℓ]] ℚ_[ℓ] := f.comp (ιL.comp L.subtype)
    have hφ : Continuous φ := LinearMap.continuous_of_finiteDimensional φ
    have ht : Continuous fun g : Galois K => (r g⁻¹ : Matrix (Fin n) (Fin n) (Qbar ℓ)).trace :=
      ((Units.continuous_val.comp hr).comp continuous_inv).matrix_trace
    have hs : Continuous fun g : Galois K =>
        (⟨(r g⁻¹ : Matrix (Fin n) (Fin n) (Qbar ℓ)).trace, hL _⟩ : L) := ht.subtype_mk _
    convert hφ.comp hs using 1
    funext g
    simp [φ, ιL, char_realization]
  · -- inertia acts trivially: Alpöge's inertia at the canonical prolongation contains OpenAI's.
    filter_upwards [hv] with v hvB
    obtain ⟨B, hB, -⟩ := hvB
    intro s hs
    have h1 : r s = 1 := ((hB _ (Dict.standard_isPlaceOver v)).1) s (Dict.standard_mem_ine v hs)
    have h2 : r s⁻¹ = 1 := by rw [map_inv, h1, inv_one]
    have h3 : (Rho.ofGL ((Matrix.GeneralLinearGroup.map ι.toRingHom).comp r)).ρ s⁻¹ = 1 := by
      rw [Rho.ofGL_apply, MonoidHom.comp_apply, h2, map_one, Units.val_one, Matrix.toLin'_one]
      rfl
    rw [MonoidHom.mem_ker]
    show (Rho.ofGL ((Matrix.GeneralLinearGroup.map ι.toRingHom).comp r)).ρ.dual s = 1
    rw [Representation.dual_apply, h3]
    exact LinearMap.ext fun φ => LinearMap.ext fun x => rfl
  · -- the roots at OpenAI's Frobenius are Alpöge's `B`.
    filter_upwards [hv] with v hvB
    obtain ⟨B, hB, hP, hI, hE⟩ := hvB
    have hq : v.q = normV v.toPrime := by
      rw [FPlace.q_eq, Dict.normV_eq_q]
      rfl
    have hroots : (realization ι r).roots ((standard K).frob v) = B := by
      show (realization ι r).roots v.arithFrob = B
      rw [roots_realization, (hB _ (Dict.standard_isPlaceOver v)).2 _ (Dict.standard_isFrob v),
        Polynomial.roots_multiset_prod_X_sub_C]
    rw [hroots, hq]
    exact ⟨hE, hI, hP⟩

variable [IsCMField K]

/-- **The bridge for `Row0b`'s representations**: the `r` of `PropsB` (whose continuity it gives), with the inputs of
`isPure_of_frobEig`, has contragredient pure in OpenAI's sense. -/
theorem isPure_of_props {π : CuspSub K n} {wt : ℤ} {HT : (K →+* Qbar ℓ) → Multiset ℤ}
    (H : UpperTheory.GalStar.PropsB recT π ι r wt HT)
    (hι : ∀ x : ℚ_[ℓ], algebraMap ℚ_[ℓ] ℂ x = ι (algebraMap ℚ_[ℓ] (Qbar ℓ) x))
    (L : Submodule ℚ_[ℓ] (Qbar ℓ)) [FiniteDimensional ℚ_[ℓ] L]
    (hL : ∀ g, (r g : Matrix (Fin n) (Fin n) (Qbar ℓ)).trace ∈ L)
    (E' : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E'] (w : ℕ)
    (hfrob : ∀ᶠ p : HeightOneSpectrum (𝓞 K) in cofinite, ∃ B : Multiset ℂ,
      UpperTheory.V.Af.FrobEig ι r p B ∧ RootsPure (normV p) w B ∧ RootsIntegral B ∧ RootsIn E' B) :
    IsPure (standard K) ℓ E' w (realization ι r) :=
  isPure_of_frobEig ι r hι H.cont L hL E' w hfrob

/-- **`Row0b`, read in OpenAI's terms**: for every regular algebraic polarized cuspidal `π` over a CM field, `Row0b` gives a
representation `r` with `PropsB`, and any such `r` meeting the inputs has contragredient pure in OpenAI's sense. -/
theorem row0b_isPure (hRow : row0bStatement) (a : ℕ) (ha : 1 ≤ a) (π : CuspSub K a)
    (χ : HChar (maximalRealSubfield K)) (hreg : (CG.mk π).IsRegAlg)
    (hpol : GlobalTheory.ContraPair.PolarizedPair π χ) (ι : Qbar ℓ ≃+* ℂ)
    (hι : ∀ x : ℚ_[ℓ], algebraMap ℚ_[ℓ] ℂ x = ι (algebraMap ℚ_[ℓ] (Qbar ℓ) x)) :
    ∃ (r : G K (AlgebraicClosure K) →* Matrix.GeneralLinearGroup (Fin a) (Qbar ℓ)) (wt : ℤ)
      (HT : (K →+* Qbar ℓ) → Multiset ℤ), UpperTheory.GalStar.PropsB recT π ι r wt HT ∧
      ∀ (L : Submodule ℚ_[ℓ] (Qbar ℓ)), FiniteDimensional ℚ_[ℓ] L →
        (∀ g, (r g : Matrix (Fin a) (Fin a) (Qbar ℓ)).trace ∈ L) →
      ∀ (E' : IntermediateField ℚ ℂ), FiniteDimensional ℚ E' → ∀ w : ℕ,
        (∀ᶠ p : HeightOneSpectrum (𝓞 K) in cofinite, ∃ B : Multiset ℂ,
          UpperTheory.V.Af.FrobEig ι r p B ∧ RootsPure (normV p) w B ∧ RootsIntegral B ∧ RootsIn E' B) →
        IsPure (standard K) ℓ E' w (realization ι r) := by
  obtain ⟨r, wt, HT, H⟩ := hRow K (AlgebraicClosure K) ℓ ι a ha π χ hreg hpol
  exact ⟨r, wt, HT, H, fun L _ hL E' _ w hfrob => isPure_of_props ι r H hι L hL E' w hfrob⟩

end RH.GLnPolarized.Alpoge
