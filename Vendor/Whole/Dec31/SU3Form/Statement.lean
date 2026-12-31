import Vendor.Whole.Dec31.GLnLanglands.Plaquettes
import Vendor.Whole.Dec31.SU3Form.Character
import Vendor.Whole.Dec24.HeckeEulerStitch.InfinityType

/-!
# A form whose group is `SU(3)`: the statements

Tom, 2026-12-31: "Go for SU(3)".

§1 is copied by script from `github.com/constantterm/gln`, commit `2e2c0bfdd88e`, `Challenge.lean` (`Weil2`, 21376–21588; `Sato2`, 20713–20844; `Group`, 20936–21215), on top of `GLnLanglands/Statement.lean`. The idèle class group is written out, since this tree's Mathlib does not have it yet.

§2, `LanglandsTate`: one group `L` with the clauses of `Reciprocity` and, from the same accepted theorem `Results.cusp_forms_equiv_irreducible_representations` unless said:
* `CharacterClauses`. `weil`: `Weil2.Free.existence`, `Abelianises.onto` and `Weil2.Shape.quotient` (`IsQuotient.onto`, `characters`): `L` maps onto a Weil group, whose Artin map is onto the idèle classes. `characters`: `Weil2.Free.characters`. `satake`: `Weil2.OnGood.characters`, with `|x| = 1` written `v(x) = 1`. `frobenius`: `Group.Shape.frobenius`.
* `SpectralClauses`. `law`: `Group.Group.satoTate` (`IsSatoTate.compact`, `law`). `nonscalar`: `Params.Laws.nonscalar`.
  `named`: `Joint.Groups.named` (25458, in `Results.riemann_hypothesis_automorphic_and_sato_tate`). **This one is not word for word**: theirs is about the image in their other presentation `D` of the group, which `ParametersDualUnderIso` (23485) identifies with `L` up to a complex conjugation and a change of basis; the classification does not change under either. Theirs has the closure of the image, which is compact here.

§3, `LoefflerCusp`: Loeffler's weight-`(3,3)` eigenform on `U(3)` over `E = ℚ(√−7)` as a cusp form on `GL₃(𝔸_E)`. **Published, not proved here**: the form and its value at 2 are arXiv:0801.3176, §4.7; the base change to `GL₃` is Rogawski's. Its fields: level one, so unramified away from `√−7`; trivial central character (weight `(3,3,0)`, §2.2), so the roots have product one; three exponents at infinity that are not all equal; and at one prime over `2` the trace `(−7 + √−259)/16` (`t/2`, as in `RH.LoefflerSU3.LoefflerForm.trace_two`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

namespace RH.GLnGalois

/-! ## 1. Their definitions -/

section
open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.MainStatements₂.Weil2
variable {K N E : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] [Field E] [NumberField E]

/-- The idèle class group. In their Mathlib it is `IdeleClassGroup (𝓞 E) E`; the one of this tree does not have it yet, so it is written out: the idèles modulo `Eˣ`. -/
abbrev IdeleClass (E : Type) [Field E] [NumberField E] : Type := (AdeleRing (𝓞 E) E)ˣ ⧸ (Units.map (algebraMap E (AdeleRing (𝓞 E) E)).toMonoidHom).range

/-- The class of the idèle that is `x` at `v` and `1` elsewhere (their `IdeleClassGroup.ofAdicCompletion`). -/
def atPlace (v : Pl E) (x : (v.adicCompletion E)ˣ) : IdeleClass E := QuotientGroup.mk (OAI.NumberTheory.ExtendedRiemannHypothesis.ideleSingle v x)

def IsCharacter (χ : IdeleClass E →ₜ* Circle) (π : CuspidalRep E) : Prop :=
  π.n = 1 ∧ (fun g => (χ (QuotientGroup.mk (GeneralLinearGroup.det g)) : ℂ)) ∈ π.vectors

structure Candidate : Type 1 where
  W : Type
  [group : Group W]
  [topology : TopologicalSpace W]
  [isGroup : IsTopologicalGroup W]
  [separated : T2Space W]
  gal : W →ₜ* (Qbar ≃ₐ[ℚ] Qbar)
  artin {E : Type} [Field E] [NumberField E] : (E →+* Qbar) → W → IdeleClass E

attribute [instance] Candidate.group Candidate.topology Candidate.isGroup Candidate.separated

namespace Candidate
variable (F : Candidate)

def sub (i : E →+* Qbar) : Subgroup F.W := (⨅ x, MulAction.stabilizer (Qbar ≃ₐ[ℚ] Qbar) (i x)).comap F.gal.toMonoidHom

def Matches (L : Langlands) (z : L.Z) (w : F.W) : Prop := F.gal w = L.gal z ∧ ∀ (E : Type) [Field E] [NumberField E] (i : E →+* Qbar) (χ : IdeleClass E →ₜ* Circle) (π : CuspidalRep E),
  IsCharacter χ π → w ∈ F.sub i → (χ (F.artin i w) : ℂ) = L.χ i {π} z

end Candidate
end GeneralLinearForms.MainStatements₂.Weil2
end
end

section
open NumberField RamanujanSelberg
namespace GeneralLinearForms.MainStatements₂
variable {K : Type} [Field K] [NumberField K]

def CuspidalRep.HasDistinctExponents (π : CuspidalRep K) : Prop := ∃ τ, ∃ z ∈ π.exponents τ, ∃ w ∈ π.exponents τ, z ≠ w

end GeneralLinearForms.MainStatements₂
end

section
open NumberField Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.MainStatements₂.Sato2
variable {K : Type} [Field K] [NumberField K]

def Density (P : Pl K → Prop) (c : ℂ) : Prop := HasMean (fun v => if P v then 1 else 0) c

section
variable (a b : Pl K → Multiset ℂ)

def Lacunary : Prop := ¬Density (fun v => (a v).sum = 0) 0

end

section
variable {d : ℕ} (a : Pl K → Multiset ℂ) (H : Subgroup (ComplexUnitaryGroup₂ d))

def Ratios (b : Multiset ℂ) : Prop := ∀ i j k l : b, i ≠ j → (i : ℂ) * l = k * j → i = k ∧ j = l

def Full : Prop := ∀ s : ComplexUnitaryGroup₂ d, s.val.det = 1 → s ∈ H

def Monomial : Prop := ∃ V : ComplexUnitaryGroup₂ d, (∀ s ∈ H, ∃ σ : Equiv.Perm (Fin d), ∀ i j, i ≠ σ j → (V⁻¹ * s * V).val i j = 0) ∧
  ∀ s : ComplexUnitaryGroup₂ d, s.val.IsDiag → s.val.det = 1 → V * s * V⁻¹ ∈ H

def Holds (B : ComplexUnitaryGroup₂ d) (ε : ℂ) : Prop := ∀ s : ComplexUnitaryGroup₂ d, s.valᵀ * B.val * s.val = B.val → (ε = 1 → s.val.det = 1) → s ∈ H

def avg (e : ℕ) (h : ℝ → ℂ) : ℂ :=
  if e = 0 then ∫ t in (0 : ℝ)..1, h ‖1 + exp (2 * Real.pi * t * I)‖ else (∑ j ∈ Finset.range e, h ‖1 + exp (2 * Real.pi * j / e * I)‖) / e

def Triangle (p r : ℕ) : Prop := ∀ h : ℝ → ℂ, Continuous h → HasMean (fun v => h ‖(a v).sum‖) ((avg 2 h + avg p h + avg r h - h 2) / 2)

def Klein (Q : Type) [Group Q] (p r : ℕ) : Prop := (p = 2 ∧ 2 ≤ r ∧ Nonempty (Q ≃* DihedralGroup r)) ∨ p = 3 ∧
  ((r = 3 ∧ Nonempty (Q ≃* alternatingGroup (Fin 4))) ∨ (r = 4 ∧ Nonempty (Q ≃* Equiv.Perm (Fin 4))) ∨ r = 5 ∧ Nonempty (Q ≃* alternatingGroup (Fin 5)))

structure SatoTateGroupClassification : Prop where
  irreducible : Simple fun s : H => s.val.val
  finite : ¬Spread a ↔ Finite (H ⧸ Subgroup.center H)
  full : Full H ↔ ¬Lacunary a ∧ ∃ᶠ v in cofinite, Ratios (a v)
  one : ¬Lacunary a → (∃ s ∈ H, Ratios (unitaryMatrixEigenvalues s)) → Full H
  prime : d.Prime → Lacunary a → Spread a → Monomial H
  two : d = 2 → (¬Lacunary a → Full H) ∧ (Lacunary a → Spread a → Triangle a 2 0) ∧ (¬Spread a → ∃ p r, Klein (H ⧸ Subgroup.center H) p r ∧ Triangle a p r)
  three : d = 3 → ¬Lacunary a → Full H ∨ ∃ B : ComplexUnitaryGroup₂ d, B.valᵀ = B.val ∧ Holds H B 1 ∧ ∀ s ∈ H, ∃ c : ℂ, s.valᵀ * B.val * s.val = c • B.val

end
end GeneralLinearForms.MainStatements₂.Sato2
end
end

section
open NumberField Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.MainStatements₂.Group
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]

def move (L : Langlands) (z : L.Z) (ε : E →+* Qbar) : E →+* Qbar := (L.gal z : Qbar →+* Qbar).comp ε

def Normalised (π : CuspidalRep K) : Prop := ∀ φ ∈ π.vectors, ∀ (z : (Ad K)ˣ) (t : ℝ), 0 < t →
  InfiniteAdeleRing.ringEquiv_mixedSpace K z.val.1 = algebraMap ℝ _ t → z.val.2 = 1 → ∀ g, φ (blockScalarDiagonal π.n z * g) = φ g

def IsFrobenius (L : Langlands) (ε : K →+* Qbar) (v : Pl K) (z : L.sub ε) : Prop := ∃ (p : ℕ) (_ : Fact p.Prime) (x : L.Z) (g : WeilDeligne p),
  L.IsPlace (move L x ε) p v ∧ HasDegree v g 1 ∧ x * z.val * x⁻¹ = L.fin p g

end GeneralLinearForms.MainStatements₂.Group
end
end

/-! ## 2. Their theorems -/

section
open NumberField Filter RamanujanSelberg MeasureTheory Topology GeneralLinearForms.MainStatements₂ GeneralLinearForms.MainStatements₂.Params
open GeneralLinearForms.MainStatements₂.Weil2 (IdeleClass atPlace IsCharacter Candidate)
open GeneralLinearForms.MainStatements₂.Sato2 (Spread SatoTateGroupClassification)
open GeneralLinearForms.MainStatements₂.Group (Normalised IsFrobenius)

/-- The image of a representation. -/
noncomputable abbrev img {L : Langlands} {K : Type} [Field K] [NumberField K] {ε : K →+* Qbar} {d : ℕ} (ρ : UnitaryRep (L.sub ε) d) : Subgroup (ComplexUnitaryGroup₂ d) := ρ.toMonoidHom.range

/-- One-dimensional representations of `L` are characters of the idèle classes. -/
structure CharacterClauses (L : Langlands) : Prop where
  weil : ∃ F : Candidate, (∀ (E : Type) [Field E] [NumberField E] (i : E →+* Qbar) (c : IdeleClass E), ∃ w ∈ F.sub i, F.artin i w = c) ∧ ∃ θ : L.Z → F.W, Function.Surjective θ ∧ ∀ z, F.Matches L z (θ z)
  characters (E : Type) [Field E] [NumberField E] (π : CuspidalRep E) : π.n = 1 → ∃ χ : IdeleClass E →ₜ* Circle, IsCharacter χ π
  satake (K : Type) [Field K] [NumberField K] (χ : IdeleClass K →ₜ* Circle) (π : CuspidalRep K) (v : Pl K) (ϖ a) : IsCharacter χ π → Unif v ϖ →
    (Satake {π} v a ↔ (∀ x : (v.adicCompletion K)ˣ, Valued.v x.val = 1 → χ (atPlace v x) = 1) ∧ a = {(χ (atPlace v ϖ) : ℂ)})
  frobenius (K : Type) [Field K] [NumberField K] (ε : K →+* Qbar) (v : Pl K) : ∃ z, IsFrobenius L ε v z

/-- Sato–Tate for the image of the representation of a cusp form, and its classification. -/
structure SpectralClauses (L : Langlands) (K : Type) [Field K] [NumberField K] (ε : K →+* Qbar) : Prop where
  law (π : CuspidalRep K) (d : ℕ) (ρ : UnitaryRep (L.sub ε) d) : L.IsParameter ε {π} ρ → Normalised π → CompactSpace (img ρ) ∧
    ∀ [MeasurableSpace (img ρ)] [BorelSpace (img ρ)] (μ : Measure (img ρ)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (Φ : Multiset ℂ → ℂ),
      (Continuous fun α : Fin d → ℂ => Φ (Finset.univ.val.map α)) →
        Tendsto (fun x : ℝ => (∑ᶠ v ∈ {v : Pl K | q v ≤ x}, Φ (π.roots v)) / {v : Pl K | q v ≤ x}.ncard) atTop (𝓝 (∫ g, Φ (unitaryMatrixEigenvalues g.val) ∂μ))
  named (π : CuspidalRep K) (d : ℕ) (ρ : UnitaryRep (L.sub ε) d) : L.IsParameter ε {π} ρ → Normalised π → SatoTateGroupClassification π.roots (img ρ)
  nonscalar (π : CuspidalRep K) : IsSimple L ε π.n π.roots → (Spread π.roots ↔ π.HasDistinctExponents)

/-- **Reciprocity with the characters and the Sato–Tate groups**, on one group. -/
def LanglandsTate : Prop := ∃ L : Langlands, CharacterClauses L ∧ ∀ (K : Type) [Field K] [NumberField K] (ε : K →+* Qbar), ReciprocityClauses L K ε ∧ SpectralClauses L K ε

end

end RH.GLnGalois

/-! ## 3. Loeffler's form -/

namespace RH.SU3Form

open RH.GLnGalois RH.GLnGalois.RamanujanSelberg RH.GLnGalois.GeneralLinearForms.MainStatements₂

/-- **Loeffler's form as a cusp form on `GL₃` over `ℚ(√−7)`** (published: arXiv:0801.3176; base change, Rogawski). -/
structure LoefflerCusp where
  π : CuspidalRep E
  rank : π.n = 3
  level (v : Pl E) : v ≠ lam → π.conductor v = 0
  central : ∀ φ ∈ π.vectors, ∀ (z : (Ad E)ˣ) g, φ (blockScalarDiagonal π.n z * g) = φ g
  det (v : Pl E) : v ≠ lam → (π.roots v).prod = 1
  exponents : π.HasDistinctExponents
  two : ∃ v : Pl E, (2 : NumberField.RingOfIntegers E) ∈ v.asIdeal ∧ (π.roots v).sum = (-7 + (Real.sqrt 259 : ℂ) * Complex.I) / 16

end RH.SU3Form
