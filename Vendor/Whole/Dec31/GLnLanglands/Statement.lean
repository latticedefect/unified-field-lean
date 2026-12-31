import Vendor.Whole.Dec29.GLnGalois.WaveParameter
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Reciprocity and functoriality for `GL_n`, every rank, every number field, as constantterm/gln states them

Tom, 2026-12-31: "are we minngin the GLN for stuff to connect into our lean or cite and connect for full langlands but also to prove our physics", "Cite and connect them".

Source: `github.com/constantterm/gln`, commit `2e2c0bfdd88e`, `Challenge.lean`. §1 is copied by script, on top of the definitions already in `Vendor/Whole/Dec29/GLnGalois/Statement.lean` (cuspidal representations, isobaric sums, their Langlands group `L`, `ℓ`-adic representations).

§2 has two statements. Each is made of clauses of theorems accepted on 2026-12-30, with other clauses **dropped**, so each is weaker than theirs.
* `Reciprocity`: one group `L` for all number fields `K`, from `MainClauses.ArithmeticGeometry.Param.OneGroup` (line 23510, in `Results.cusp_forms_equiv_irreducible_representations`). Clause by clause:
  `group` is `GroupClauses` (`Params.Sources`, already in the tree); `bijection` is `Langlands.Laws.bijection` (20222): isobaric sums of cuspidal representations of `GL_n`, all `n`, are the unitary representations of `L`, cuspidal ones the irreducible ones;
  `satake` is `AtPrime.unramified` (20177); `lift`, `restriction`, `induction` are three fields of `Transfers` (20198); `onePrime` is `Sources.onePrime` (21628); `automorphic` is `Params.Group.automorphic` (21662); `law` is `Params.Laws.law` (21648).
* `Functoriality`: the field `lift` of `Lifts` (19880), and `conductor`, from `CuspidalRep.Invariants.unramified` (19807, a field of `Foundations`), same theorem.

Nothing of that repository is compiled here: both are hypotheses wherever they are used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

namespace RH.GLnGalois

/-! ## 1. Their definitions -/

section
open NumberField Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial qs)
open scoped Classical ComplexConjugate InnerProductSpace
noncomputable section
namespace GeneralLinearForms.MainStatements₂

def powerSum (j : ℕ) (a : Multiset ℂ) : ℂ := (a.map (· ^ j)).sum

def expImaginaryMul₂ (u y : ℝ) : ℂ := exp ((u * y : ℝ) * I)

section
variable {Γ k : Type} [Field k] {d : ℕ} (ρ : Γ → Matrix (Fin d) (Fin d) k)
def fixedDim : ℕ := Set.finrank k {x : Fin d → k | ∀ g, ρ g *ᵥ x = x}

end

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

namespace Isobaric
variable (P : Isobaric K)
def rank : ℕ := (P.map CuspidalRep.n).sum

def conductor (v : Pl K) : ℕ := (P.map (·.conductor v)).sum

end Isobaric

def Satake (P : Isobaric K) (v : Pl K) (a : Multiset ℂ) : Prop := P.conductor v = 0 ∧ P.roots v = a

def ofRoots (a : Pl K → Multiset ℂ) : Isobaric K := Classical.epsilon fun P : Isobaric K => P.roots =ᶠ[cofinite] a

abbrev Compact {s : ℕ} (π : Fin s → CuspidalRep K) : Type := ∀ i, ComplexUnitaryGroup₂ (π i).n

def IsLift {s m : ℕ} (π : Fin s → CuspidalRep K) (r : UnitaryRep (Compact π) m) (P : Isobaric K) : Prop :=
  ∀ v (U : Compact π), (∀ i, Satake {π i} v (unitaryMatrixEigenvalues (U i))) → Satake P v (unitaryMatrixEigenvalues (r U))

section
variable (K) (E : Type) [Field E] [NumberField E] [Algebra K E]

variable {K} in
def baseChange (P : Isobaric K) : Isobaric E := ofRoots fun w => (P.roots (w.under (𝓞 K))).map (· ^ w.asIdeal.inertiaDeg (𝓞 K))

variable {E} in
def inducedRoots (P : Isobaric E) (v : Pl K) : Multiset ℂ :=
  ∑ᶠ w ∈ {w : Pl E | w.under (𝓞 K) = v}, (P.roots w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 K)))

variable {E} in
def induce (P : Isobaric E) : Isobaric K := ofRoots (inducedRoots K P)

end

def PrimeSum (a : Pl K → ℂ) (M : ℝ → ℂ) : Prop :=
  (fun x : ℝ => (∑ᶠ v ∈ {v : Pl K | q v ≤ x}, a v * Real.log (q v)) - M x) =O[atTop] fun x => √x * Real.log x ^ 2

def Equidistributed {Γ : Type} [Group Γ] [TopologicalSpace Γ] (g : Pl K → Γ) : Prop :=
  (∀ [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (f : Γ → ℂ), Continuous f → (∀ x y, f (x * y * x⁻¹) = f y) →
    Tendsto (fun x : ℝ => (∑ᶠ v ∈ {v : Pl K | q v ≤ x}, f (g v)) / {v : Pl K | q v ≤ x}.ncard) atTop (𝓝 (∫ x, f x ∂μ))) ∧
  ∀ (d : ℕ) (r : Γ →ₜ* GL (Fin d) ℂ), PrimeSum (fun v => (r (g v)).val.trace) fun x => (fixedDim fun y => (r y).val : ℕ) * x

namespace Langlands
variable (L : Langlands) (ε : K →+* Qbar)

def IsParameter (P : Isobaric K) {d : ℕ} (ρ : UnitaryRep (L.sub ε) d) : Prop := ∀ z : L.sub ε, L.χ ε P z = (ρ z).val.trace

structure Bijection : Prop where
  parameter (P : Isobaric K) : ∃ ρ : UnitaryRep (L.sub ε) P.rank, L.IsParameter ε P ρ
  automorphic (d : ℕ) (ρ : UnitaryRep (L.sub ε) d) : ∃! P : Isobaric K, L.IsParameter ε P ρ
  cuspidal (P : Isobaric K) (d : ℕ) (ρ : UnitaryRep (L.sub ε) d) : L.IsParameter ε P ρ → (P.card = 1 ↔ Simple fun z => (ρ z).val)
  off (P : Isobaric K) : ∀ z ∉ L.sub ε, L.χ ε P z = 0
  move (P : Isobaric K) (x z : L.Z) : L.χ ((L.gal x : Qbar →+* Qbar).comp ε) P (x * z * x⁻¹) = L.χ ε P z

end Langlands
end GeneralLinearForms.MainStatements₂
end
end

section
open NumberField Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.MainStatements₂.Sato2
variable {K : Type} [Field K] [NumberField K] {J : Type} [Fintype J]

def HasMean (a : Pl K → ℂ) (m : ℂ) : Prop := Tendsto (fun x : ℝ => (∑ᶠ v ∈ {v : Pl K | q v ≤ x}, a v) / {v : Pl K | q v ≤ x}.ncard) atTop (𝓝 m)

abbrev UnitaryGroupProduct₃ (n : J → ℕ) : Type := ∀ i, ComplexUnitaryGroup₂ (n i)

abbrev SpecialUnitaryProduct₂ (n : J → ℕ) : Type := ∀ i, specialUnitaryGroup (Fin (n i)) ℂ

section
variable (a b : Pl K → Multiset ℂ)
def twist (t : ℝ) (v : Pl K) : Multiset ℂ := (a v).map (expImaginaryMul₂ (-t) (Real.log (q v)) * ·)

def FiniteDet : Prop := ∃ m : ℕ, 0 < m ∧ ∀ᶠ v in cofinite, (a v).prod ^ m = 1

def Moment (k : ℕ) (m : ℂ) : Prop := HasMean (fun v => (‖(a v).sum‖ : ℂ) ^ k) m

def Spread : Prop := (Set.range fun v => ‖(a v).sum‖).Infinite

def Apart : Prop := ∃ᶠ v in cofinite, ‖(a v).sum‖ ≠ ‖(b v).sum‖

end

section
variable (n : J → ℕ) (α : J → Pl K → Multiset ℂ)
def LawIn (Γ : Subgroup (UnitaryGroupProduct₃ n)) : Prop := CompactSpace Γ ∧ ∃ g : Pl K → Γ, (∀ᶠ v in cofinite, ∀ i, unitaryMatrixEigenvalues ((g v).val i) = α i v) ∧ Equidistributed g

def Haar : Prop := ∀ [MeasurableSpace (SpecialUnitaryProduct₂ n)] [BorelSpace (SpecialUnitaryProduct₂ n)] (ν : Measure (SpecialUnitaryProduct₂ n)) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] (Φ : (J → Multiset ℂ) → ℂ),
  (Continuous fun x : ∀ i, Fin (n i) → ℂ => Φ fun i => Finset.univ.val.map (x i)) → ∀ z : J → Pl K → ℂ, (∀ᶠ v in cofinite, ∀ i, z i v ^ n i = (α i v).prod) →
    HasMean (fun v => Φ (α · v) - ∫ s, Φ (fun i => (s i).val.charpoly.roots.map (z i v * ·)) ∂ν) 0

def Law : Prop := ∃ (t : J → ℝ) (Γ : Subgroup (UnitaryGroupProduct₃ n)), (∀ i, FiniteDet (α i) → t i = 0) ∧ LawIn n (fun i => twist (α i) (t i)) Γ ∧
  ((∀ i, Moment (α i) 4 2 ∧ Spread (α i)) → Pairwise (fun i j => Apart (α i) (α j)) →
    (∀ s : UnitaryGroupProduct₃ n, (∀ i, (s i).val.det = 1) → s ∈ Γ) ∧ Haar n fun i => twist (α i) (t i))

end
end GeneralLinearForms.MainStatements₂.Sato2
end
end

section
open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.MainStatements₂.Params
open Shape (Frob)
variable {K : Type} [Field K] [NumberField K] {L : Langlands} {ε : K →+* Qbar} {d : ℕ}

def UnramifiedAt (ρ : UnitaryRep (L.sub ε) d) (v : Pl K) : Prop := ∀ (p : ℕ) [Fact p.Prime] (x : L.Z) (g : WeilDeligne p) (z : L.sub ε),
  L.IsPlace ((L.gal x : Qbar →+* Qbar).comp ε) p v → HasDegree v g 0 → L.fin p g = x * z * x⁻¹ → ρ z = 1

end GeneralLinearForms.MainStatements₂.Params
end
end

section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
noncomputable section
namespace RamanujanSelberg
variable (F : Type) [Field F] [NumberField F]
structure Form where
  n : ℕ
  pos : 0 < n
  φ : G F n → ℂ
  cusp : IsCuspForm φ

structure RealIsobaricSum where
  r : ℕ
  f : Fin r → Form F
  x : Fin r → ℝ

variable {F}
def RealIsobaricSum.Unitary (S : RealIsobaricSum F) : Prop := ∀ i, S.x i = 0

def RealIsobaricSum.HasIsobaricSatakeParameters (S : RealIsobaricSum F) (v : Pl F) (a : Multiset ℂ) : Prop := ∃ b : Fin S.r → Multiset ℂ,
  (∀ i, RamanujanSelberg.Sat v (S.f i).φ (b i)) ∧ a = ∑ i, (b i).map fun z : ℂ => z * (q v ^ (-S.x i) : ℝ)

end RamanujanSelberg
end
end

section
open NumberField Filter RamanujanSelberg
noncomputable section
namespace GeneralLinearForms.MainStatements₂.Fields2
variable {K : Type} [Field K] [NumberField K]
def Automorphic (a : Pl K → Multiset ℂ) : Prop := ∃ Y : RealIsobaricSum K, Y.Unitary ∧ ∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (a v)

end GeneralLinearForms.MainStatements₂.Fields2
end
end

section
open NumberField Filter RamanujanSelberg Matrix
noncomputable section
namespace GeneralLinearForms.MainStatements₂.Recip
variable {K : Type} [Field K] [NumberField K]
variable (ℓ : ℕ) [Fact ℓ.Prime] in
def IsAdic (α : Pl K → Multiset ℂ) (d a : ℕ) : Prop := ∃ (E : Subfield ℂ) (f : Pl K → Polynomial E), NumberField E ∧ (∀ᶠ v in cofinite, (f v).map E.subtype = polynomial α a v) ∧
  ∀ μ : E →+* PadicAlgCl ℓ, ∃ r : Adic K ℓ d, ∀ᶠ v in cofinite, HasPolynomial r v ((f v).map μ)

end GeneralLinearForms.MainStatements₂.Recip
end
end

/-! ## 2. Their two theorems -/

section
open NumberField Filter RamanujanSelberg GeneralLinearForms.MainStatements₂ GeneralLinearForms.MainStatements₂.Params
open GeneralLinearForms.MainStatements₂.Recip (IsWeil IsAdic)
open scoped Classical

/-- The clauses of their correspondence for one number field `K` in `ℚ̄`. -/
structure ReciprocityClauses (L : Langlands) (K : Type) [Field K] [NumberField K] (ε : K →+* Qbar) : Prop where
  group : GroupClauses L ε
  bijection : L.Bijection ε
  satake (p : ℕ) [Fact p.Prime] (v : Pl K) (P : Isobaric K) : L.IsPlace ε p v →
    ∀ a, Satake P v a ↔ ∀ g j, L.fin p g ∈ L.sub ε → HasDegree v g j → L.χ ε P (L.fin p g) = powerSum j a
  lift (s m : ℕ) (π : Fin s → CuspidalRep K) (r : UnitaryRep (Compact π) m) (P) (ρ : ∀ i, UnitaryRep (L.sub ε) (π i).n) :
    IsLift π r P → (∀ i, L.IsParameter ε {π i} (ρ i)) → ∀ z : L.sub ε, L.χ ε P z = (r fun i => ρ i z).val.trace
  restriction (E : Type) [Field E] [NumberField E] [Algebra K E] (ε' : E →+* Qbar) (P : Isobaric K) :
    ∀ z ∈ L.sub ε', L.χ ε' (baseChange E P) z = L.χ (ε'.comp (algebraMap K E)) P z
  induction (E : Type) [Field E] [NumberField E] [Algebra K E] (P : Isobaric E) :
    L.χ ε (induce K P) = ∑ ε' : E →+* Qbar with ε'.comp (algebraMap K E) = ε, L.χ ε' P
  onePrime (a) (d k ℓ : ℕ) [Fact ℓ.Prime] : IsWeil a k → IsAdic ℓ a d k → ∃ ρ : UnitaryRep (L.sub ε) d, HasWeight ρ k ∧ HasSystem ρ a
  automorphic (a : Pl K → Multiset ℂ) : (∃ (d : ℕ) (ρ : UnitaryRep (L.sub ε) d), HasSystem ρ a) ↔ Fields2.Automorphic a
  law (J : Type) [Fintype J] (n : J → ℕ) (a : J → Pl K → Multiset ℂ) : (∀ i, IsSimple L ε (n i) (a i)) → Sato2.Law n a

/-- **Langlands reciprocity for `GL_n`**, every rank and every number field, on one group. -/
def Reciprocity : Prop := ∃ L : Langlands, ∀ (K : Type) [Field K] [NumberField K] (ε : K →+* Qbar), ReciprocityClauses L K ε

/-- **Functoriality**: `s` cuspidal representations `π_i` of `GL_{n_i}` and any unitary representation `r` of `∏ U(n_i)` have exactly one lift, an isobaric sum whose Satake parameters are those of `r`, at every place where all the `π_i` are unramified; and a cuspidal
representation is unramified at almost every place. -/
structure Functoriality : Prop where
  lift (K : Type) [Field K] [NumberField K] (s m : ℕ) (π : Fin s → CuspidalRep K) (r : UnitaryRep (Compact π) m) : ∃! P, IsLift π r P
  conductor (K : Type) [Field K] [NumberField K] (π : CuspidalRep K) : ∀ᶠ v in cofinite, π.conductor v = 0

theorem Reciprocity.langlandsGroup (h : Reciprocity) : LanglandsGroup := h.imp fun _ hL K _ _ ε => (hL K ε).group

end

end RH.GLnGalois
