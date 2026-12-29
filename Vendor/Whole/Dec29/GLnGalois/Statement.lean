import Vendor.Whole.Dec29.GLnWaves.Statement

/-!
# The Galois side of constantterm/gln, as named statements

Tom, 2026-12-29: "The τ representation. Match its Galois representations to DeligneDelta, the open rank 16 input; no port".

Source: `github.com/constantterm/gln`, commit `2e2c0bfdd88e` (anonymous, Apache 2.0). §1 is copied from its `Challenge.lean` by script,
with the namespaces, `open` and `variable` lines each definition stands under: the cuspidal representations of `GL_n` over a number field
and their local roots and exponents (`RamanujanSelberg`, lines 3900–4030; `GeneralLinearForms.MainStatements₂`, 19660–19830), the
`ℓ`-adic representations and their Frobenius polynomials (19970–19990, `Recip` 20415–20425), and their Langlands group with its Frobenius
elements, weights and exponents (`Langlands` 20133–20175, `Shape.Frob` 20888, `Params` 21598–21613). Three lemmas that `Challenge.lean`
leaves to its solution (`blk_mul`, `norm_gal`, `norm_pow_sub`) are proved here.

§2 has three statements, each a conjunct of theirs with other conjuncts **dropped**, so each is weaker than theirs and none is word for
word:
* `LanglandsGroup`: from `MainClauses.ArithmeticGeometry.Param.OneGroup` (line 23510, in
  `Results.cusp_forms_equiv_irreducible_representations`), the group `L` with the fields `cuspidal`, `exponents` and `compatible` of
  `Params.Sources` (21615), which `LanglandsGroupComplements.params` gives over every number field.
* `EigenformRepresentation`: from the field `oldforms` of `MaassFormsAdelic.Result` (25012, in
  `Results.eigenvalue_one_quarter_implies_artin`), the newform of an eigenform with the rank, exponents and local roots of its cuspidal
  representation (`Classical2.Attached`: `vector`, `exponents`, `finite`) and, at squarefree level with trivial character, the completed
  symmetric powers (`squarefree`, with the field `zeros` of `IsCompletion`).
* `RepresentationRamanujan`: the field `unramified` of `GeneralLinearForms.MainStatements₂.Ramanujan`.

Nothing of that repository is compiled here; both are hypotheses wherever they are used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

namespace RH.GLnGalois

/-! ## 1. Their definitions -/

section
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open NumberField.InfinitePlace.Completion
open scoped ContDiff Classical
noncomputable section
namespace RamanujanSelberg
section matrices
variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ}
def emb (ι : A →ₙ+* B) : GL (Fin n) A →* GL (Fin n) B := Units.map
  { toFun := fun g : Matrix (Fin n) (Fin n) A => (1 + (g - 1).map ι : Matrix (Fin n) (Fin n) B)
    map_one' := by simp
    map_mul' := fun g h => by
      have : g * h - 1 = (g - 1) + (h - 1) + (g - 1) * (h - 1) := by noncomm_ring
      rw [this, Matrix.map_add _ (map_add ι), Matrix.map_add _ (map_add ι), Matrix.map_mul]; noncomm_ring }

abbrev Blk (n i : ℕ) : Type := {p : Fin n × Fin n // p.1.val < i ∧ i ≤ p.2.val}

def blk {i : ℕ} (x : Blk n i → A) : Matrix (Fin n) (Fin n) A :=
  of fun a b => if h : a.val < i ∧ i ≤ b.val then x ⟨(a, b), h⟩ else 0

theorem blk_mul {i : ℕ} (x y : Blk n i → A) : blk x * blk y = 0 := by
  ext a b
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  simp only [blk, of_apply]
  split_ifs with h1 h2 <;> first | (exfalso; omega) | simp

def uni {i : ℕ} (x : Blk n i → A) : GL (Fin n) A :=
  ⟨1 + blk x, 1 - blk x, by simp [add_mul, mul_sub, blk_mul], by simp [mul_add, sub_mul, blk_mul]⟩

def blockScalarDiagonal (i : ℕ) (t : Aˣ) : GL (Fin n) A :=
  ⟨diagonal fun a => if a.val < i then t else 1, diagonal fun a => if a.val < i then ↑t⁻¹ else 1,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr; ext a; split_ifs <;> simp,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr; ext a; split_ifs <;> simp⟩

end matrices
variable (F : Type) [Field F] [NumberField F]
abbrev Ad := AdeleRing (𝓞 F) F

abbrev Pl := HeightOneSpectrum (𝓞 F)

abbrev G (n : ℕ) := GL (Fin n) (Ad F)

instance instMeasurableSpaceForallBlkAd (n i : ℕ) : MeasurableSpace (Blk n i → Ad F) := borel _

variable {F} {n : ℕ}
structure IsCuspForm (φ : G F n → ℂ) : Prop where
  cont : Continuous φ
  inv : ∀ (γ : GL (Fin n) F) g, φ (GeneralLinearGroup.map (algebraMap F (Ad F)) γ * g) = φ g
  cen : ∀ z : (Ad F)ˣ, ∃ c : ℂ, ∀ g, φ (blockScalarDiagonal n z * g) = c * φ g
  bdd : ∃ C, ∀ g, ‖φ g‖ ≤ C
  cusp : ∀ i, 0 < i → i < n → ∀ (μ : Measure (Blk n i → Ad F)) [μ.IsAddHaarMeasure] (D : Set (Blk n i → Ad F)),
    IsAddFundamentalDomain (AddSubgroup.pi Set.univ fun _ : Blk n i => AdeleRing.principalSubgroup (𝓞 F) F) D μ →
    ∀ g, ∫ x in D, φ (uni x * g) ∂μ = 0
  ne : φ ≠ 0

section finite
variable (v : Pl F)
def q : ℝ := Ideal.absNorm v.asIdeal

def Unif (ϖ : (v.adicCompletion F)ˣ) : Prop := Valued.v ϖ.val = WithZero.exp (-1 : ℤ)

def finitePlaceEmbedding : GL (Fin n) (v.adicCompletion F) →* G F n := emb
  { toFun := fun x => (0, RestrictedProduct.single (fun w : Pl F => w.adicCompletionIntegers F) v x)
    map_zero' := Prod.ext rfl (RestrictedProduct.single_zero ..)
    map_add' := fun x y => Prod.ext (add_zero _).symm (RestrictedProduct.single_add ..)
    map_mul' := fun x y => Prod.ext (mul_zero _).symm (by
      refine Eq.trans ?_ (RestrictedProduct.single_mul ..); rw [RestrictedProduct.single_eq_same]) }

def KO (n : ℕ) : Subgroup (GL (Fin n) (v.adicCompletion F)) :=
  (GeneralLinearGroup.map (v.adicCompletionIntegers F).subtype).range

def hecke (t : GL (Fin n) (v.adicCompletion F)) (φ : G F n → ℂ) (g : G F n) : ℂ :=
  ∑ᶠ h ∈ MulAction.orbit (KO v n) (t : _ ⧸ KO v n), φ (g * finitePlaceEmbedding v h.out)

def Sat (φ : G F n → ℂ) (a : Multiset ℂ) : Prop := a.card = n ∧ (∀ k ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v k) = φ g) ∧
  ∀ ϖ, Unif v ϖ → ∀ i ≤ n, ∀ g, hecke v (blockScalarDiagonal i ϖ) φ g = √(q v) ^ (i * (n - i)) * a.esymm i * φ g

end finite
section infinite
variable {𝕜 : Type} [RCLike 𝕜]
def infinitePlaceEmbedding (w : InfinitePlace F) (e : w.Completion ≃+* 𝕜) : GL (Fin n) 𝕜 →* G F n := emb
  { toFun := fun x => (Pi.single (M := fun w : InfinitePlace F => w.Completion) w (e.symm x), 0)
    map_zero' := Prod.ext (by simp; rfl) rfl
    map_add' := fun x y => Prod.ext (by rw [map_add]; exact Pi.single_add ..) (add_zero _).symm
    map_mul' := fun x y => Prod.ext (by rw [map_mul]; exact Pi.single_mul ..) (mul_zero _).symm }

variable {H : Type} [Group H] (j : GL (Fin n) 𝕜 →* H)
def SmoothAt (φ : H → ℂ) : Prop := ∀ g, ∃ Φ : (Fin n → Fin n → 𝕜) → ℂ,
  ContDiffOn ℝ ∞ Φ {x | (Matrix.of x).det ≠ 0} ∧ ∀ h, φ (g * j h) = Φ h.val

def lie (X : Matrix (Fin n) (Fin n) 𝕜) (φ : H → ℂ) (g : H) : ℂ :=
  deriv (fun t : ℝ => φ (g * j (Matrix.isUnit_exp ((t : 𝕜) • X)).unit)) 0

def elementaryLieDerivative (a b : Fin n) (φ : H → ℂ) (g : H) : ℂ :=
  (lie j (single a b 1) φ g - I * lie j (single a b RCLike.I) φ g) / Module.finrank ℝ 𝕜

def capelli (u : ℂ) (φ : H → ℂ) (g : H) : ℂ := ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) *
  (List.finRange n).foldr
    (fun b f x => elementaryLieDerivative j (σ b) b f x + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) φ g

def InfAt (φ : H → ℂ) (l : Multiset ℂ) : Prop := l.card = n ∧ SmoothAt j φ ∧
  ∀ u g, capelli j u φ g = (l.map (u + ·)).prod * φ g

end infinite
def HasInfinitesimalCharacter (τ : F →+* ℂ) (φ : G F n → ℂ) (l : Multiset ℂ) : Prop :=
  (∀ e : (InfinitePlace.mk τ).Completion ≃+* ℝ, InfAt (infinitePlaceEmbedding _ e) φ l) ∧
  ∀ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e → (∀ x : F, e (algebraMap F _ x) = τ x) →
    InfAt (infinitePlaceEmbedding _ e) φ l

variable (F n) in
def RationalTimesCentre : Subgroup (G F n) :=
  (GeneralLinearGroup.map (algebraMap F (Ad F))).range ⊔ (GeneralLinearGroup.scalar (Fin n)).range

instance instMeasurableSpaceQuotientGSubgroupRationalTimesCentre : MeasurableSpace (G F n ⧸ RationalTimesCentre F n) := borel _

end RamanujanSelberg
end
end
section
open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped ComplexConjugate
noncomputable section
namespace GeneralLinearForms.SatakeSystemBackground
section
variable {k : Type} [Field k] [NumberField k]
def eulerFactorPolynomial (a : Multiset ℂ) (X : ℂ) : ℂ := (a.map fun z => 1 - z * X).prod

def qs (v : Pl k) (s : ℂ) : ℂ := (q v : ℂ) ^ (-s)

end
end GeneralLinearForms.SatakeSystemBackground
end
end
end
section
open NumberField Filter Topology Complex RamanujanSelberg Matrix MeasureTheory
open NumberField.InfinitePlace.Completion (ringEquivRealOfIsReal ringEquivComplexOfIsComplex)
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial qs)
open scoped Classical ComplexConjugate InnerProductSpace
noncomputable section
namespace GeneralLinearForms.MainStatements₂
abbrev ComplexUnitaryGroup₂ (d : ℕ) : Type := unitaryGroup (Fin d) ℂ

abbrev UnitaryRep (Γ : Type) [Group Γ] [TopologicalSpace Γ] (d : ℕ) : Type := Γ →ₜ* ComplexUnitaryGroup₂ d

def unitaryMatrixEigenvalues {d : ℕ} (U : ComplexUnitaryGroup₂ d) : Multiset ℂ := U.val.charpoly.roots

def symmetric (k : ℕ) (a : Multiset ℂ) : Multiset ℂ := (Finset.univ : Finset (Sym a k)).val.map fun s => (s.1.map fun z : a => (z : ℂ)).prod

section
variable {Γ k : Type} [Field k] {d : ℕ} (ρ : Γ → Matrix (Fin d) (Fin d) k)
def Stable (V : Submodule k (Fin d → k)) : Prop := ∀ g, ∀ x ∈ V, ρ g *ᵥ x ∈ V

def Simple : Prop := 0 < d ∧ ∀ V, Stable ρ V → V = ⊥ ∨ V = ⊤

end
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def IsInvariant (μ : Measure (G K n ⧸ RationalTimesCentre K n)) : Prop := IsProbabilityMeasure μ ∧ SMulInvariantMeasure (G K n) _ μ

def translates {Γ : Type} (j : Γ → G K n) (φ : G K n → ℂ) : Submodule ℂ (G K n → ℂ) := Submodule.span ℂ (Set.range fun h g => φ (g * j h))

def generated (φ : G K n → ℂ) : Set (G K n → ℂ) := {ψ | IsCuspForm ψ ∧
  (∀ z (c : ℂ), (∀ g, φ (blockScalarDiagonal n z * g) = c * φ g) → ∀ g, ψ (blockScalarDiagonal n z * g) = c * ψ g) ∧
  ∀ μ : Measure (G K n ⧸ RationalTimesCentre K n), IsInvariant μ → ∀ δ > (0 : ℝ), ∃ w ∈ translates id φ, ∫ y, ‖w y.out⁻¹ - ψ y.out⁻¹‖ ^ 2 ∂μ < δ}

def IsEigen (φ : G K n → ℂ) : Prop := ∀ᶠ v in cofinite, ∃ a, Sat v φ a

def FiniteLevel (φ : G K n → ℂ) : Prop := ∀ᶠ y : G K n in 𝓝 1, (∀ a b, ((y.val - 1) a b).1 = 0) → ∀ g, φ (g * y) = φ g

variable (K) in
structure CuspidalRep where
  n : ℕ
  pos : 0 < n
  vectors : Set (G K n → ℂ)
  nonempty : vectors.Nonempty
  generates : ∀ φ ∈ vectors, generated φ = vectors

def CuspidalRep.forms (π : CuspidalRep K) : Set (G K π.n → ℂ) := {φ ∈ π.vectors | IsEigen φ ∧ FiniteLevel φ}

section
variable (v : Pl K)
local instance borelLocal : MeasurableSpace (v.adicCompletion K) := borel _

abbrev GeneralLinearAtPlace (n : ℕ) : Type := GL (Fin n) (v.adicCompletion K)

abbrev LocalMatrix (n : ℕ) : Type := Fin n → Fin n → v.adicCompletion K

def laurent : Submodule ℂ (ℂ → ℂ) := Submodule.span ℂ (Set.range fun (j : ℤ) (s : ℂ) => qs v s ^ j)

def HasLevel (l : ℕ) (φ : G K n → ℂ) : Prop :=
  ∀ k ∈ KO v n, (∀ a b : Fin n, a.val + 1 = n → ‖(k.val - 1) a b‖ ≤ (q v)⁻¹ ^ l) → ∀ g, φ (g * finitePlaceEmbedding v k) = φ g

variable {v}
def IsTest (Φ : LocalMatrix v n → ℂ) : Prop := IsLocallyConstant Φ ∧ HasCompactSupport Φ

def onMatrices (μ : Measure (v.adicCompletion K)) (n : ℕ) : Measure (LocalMatrix v n) := Measure.pi fun _ => Measure.pi fun _ => μ

def integrand (Φ : LocalMatrix v n → ℂ) (c : GeneralLinearAtPlace v n → ℂ) (s : ℂ) (x : LocalMatrix v n) : ℂ :=
  (if h : IsUnit (of x) then c h.unit else 0) * Φ x * exp ((s - (n + 1) / 2) * Real.log ‖(of x).det‖)

def IsQuotient (μ : Measure (v.adicCompletion K)) (β : Multiset ℂ) (Φ : LocalMatrix v n → ℂ) (c : GeneralLinearAtPlace v n → ℂ) (F : ℂ → ℂ) : Prop := F ∈ laurent v ∧
  ∀ s : ℂ, ((n : ℝ) + 1) / 2 ≤ s.re → Integrable (integrand Φ c s) (onMatrices μ n) ∧ F s = eulerFactorPolynomial β (qs v s) * ∫ x, integrand Φ c s x ∂onMatrices μ n

def IsLFactor (β : Multiset ℂ) (C : Set (GeneralLinearAtPlace v n → ℂ)) : Prop := (0 : ℂ) ∉ β ∧ ∀ (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure],
  (∀ Φ, IsTest Φ → ∀ c ∈ C, ∃ F, IsQuotient μ β Φ c F) ∧ Submodule.span ℂ {F | ∃ Φ, IsTest Φ ∧ ∃ c ∈ C, IsQuotient μ β Φ c F} = laurent v

end
namespace CuspidalRep
variable (π : CuspidalRep K) (v : Pl K)
structure Component : Type 1 where
  V : Type
  [group : AddCommGroup V]
  [isModule : Module ℂ V]
  σ : Representation ℂ (GeneralLinearAtPlace v π.n) V
  irreducible : σ.IsIrreducible
  i : V →ₗ[ℂ] G K π.n → ℂ
  comm : ∀ h x g, i (σ h x) g = i x (g * finitePlaceEmbedding v h)
  mem : ∀ x, x ≠ 0 → i x ∈ π.forms

attribute [instance] Component.group Component.isModule
variable {π v} in
def Component.coefficients (c : π.Component v) : Set (GeneralLinearAtPlace v π.n → ℂ) :=
  {f | ∃ (x : c.V) (l : Module.Dual ℂ c.V), IsOpen {h | c.σ.dual h l = l} ∧ f = fun h => l (c.σ h x)}

def roots : Multiset ℂ := Classical.epsilon fun β => ∀ c : π.Component v, IsLFactor β c.coefficients

def conductor : ℕ := sInf {l | ∃ φ ∈ π.forms, HasLevel v l φ}

def exponents (τ : K →+* ℂ) : Multiset ℂ := Classical.epsilon fun l => ∃ φ ∈ π.forms, RamanujanSelberg.HasInfinitesimalCharacter τ φ l

end CuspidalRep
variable (K) in
abbrev Isobaric : Type := Multiset (CuspidalRep K)

namespace Isobaric
variable (P : Isobaric K)
def roots (v : Pl K) : Multiset ℂ := P.bind (·.roots v)

end Isobaric
abbrev GaloisGroup (F : Type) [Field F] : Type := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F

abbrev GaloisRep (F k : Type) [Field F] [Field k] [TopologicalSpace k] (d : ℕ) : Type := GaloisGroup F →ₜ* GL (Fin d) k

section
variable {ℓ : ℕ} [Fact ℓ.Prime] {d : ℕ}
def HasPolynomial {k : Type} [Field k] (r : GaloisGroup K → GL (Fin d) k) (v : Pl K) (f : Polynomial k) : Prop :=
  ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsPrime → 𝔓.LiesOver v.asIdeal → ∀ σ : GaloisGroup K,
    ((∀ x, σ • x - x ∈ 𝔓) → r σ = 1) ∧ ((∀ x, σ • x - x ^ v.asIdeal.absNorm ∈ 𝔓) → (r σ).val.charpoly = f)

end
section
variable (p : ℕ) [Fact p.Prime]
abbrev PadicGaloisGroup := PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p

variable {p} in
@[local simp] theorem norm_gal (σ : PadicGaloisGroup p) (x) : ‖σ x‖ = ‖x‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv σ x).symm

theorem norm_pow_sub {F : Type*} [NormedField F] [IsUltrametricDist F] {x y : F} (a : ‖x‖ ≤ 1) (b : ‖y‖ ≤ 1) (n : ℕ) : ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x ^ (n + 1) - y ^ (n + 1) = x ^ n * (x - y) + (x ^ n - y ^ n) * y by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) a)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) b).trans ih

def Weil : Subgroup (PadicGaloisGroup p × Multiplicative ℤ) where
  carrier := {w | ∃ a b : ℕ, w.2.toAdd = a - b ∧ ∀ x, ‖x‖ ≤ 1 → ‖w.1 x ^ p ^ b - x ^ p ^ a‖ < 1}
  one_mem' := ⟨0, 0, rfl, by simp⟩
  mul_mem' := fun {v w} ⟨a, b, e, h⟩ ⟨c, d, f, j⟩ => ⟨c + a, b + d, by simp [e, f]; ring, fun x l => by
    rw [← sub_add_sub_cancel _ ((w.1 x ^ p ^ a) ^ p ^ d), pow_add, pow_add, pow_mul, pow_mul]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · refine (norm_pow_sub ?_ ?_ _).trans_lt (h (w.1 x) (by simpa)) <;> simpa using pow_le_one₀ (norm_nonneg _) l
    · rw [pow_right_comm]
      refine (norm_pow_sub ?_ ?_ _).trans_lt (j x l) <;> simpa using pow_le_one₀ (norm_nonneg _) l⟩
  inv_mem' := fun {w} ⟨a, b, e, h⟩ => ⟨b, a, by simp [e], fun x l => by simpa [norm_sub_rev] using h (w.1.symm x) (by simpa)⟩

abbrev WeilDeligne : Type := Weil p × Metric.sphere (0 : Quaternion ℝ) 1

variable {p}
def HasDegree (v : Pl K) (g : WeilDeligne p) (j : ℕ) : Prop := (p : ℝ) ^ g.1.val.2.toAdd = q v ^ j

end
def WeilReal : Subgroup (Quaternion ℝ)ˣ where
  carrier := {w | w.val.imJ = 0 ∧ w.val.imK = 0 ∨ w.val.re = 0 ∧ w.val.imI = 0}
  mul_mem' := by rintro a b (⟨h, h'⟩ | ⟨h, h'⟩) (⟨k, k'⟩ | ⟨k, k'⟩) <;> simp [h, h', k, k']
  one_mem' := Or.inl ⟨rfl, rfl⟩
  inv_mem' := by rintro a (⟨h, h'⟩ | ⟨h, h'⟩) <;> simp [Quaternion.inv_def, h, h']

def phase (w : WeilReal) : ℂ := (w.1.val.re + w.1.val.imI * I) / ‖w.1.val‖

abbrev Qbar : Type := AlgebraicClosure ℚ

structure Langlands : Type 1 where
  Z : Type
  [group : Group Z]
  [topology : TopologicalSpace Z]
  [isGroup : IsTopologicalGroup Z]
  separated : T2Space Z
  split : ∃ C : Subgroup Z, IsCompact (C : Set Z) ∧ Nonempty (Z ≃ₜ* Multiplicative ℝ × C)
  gal : Z →ₜ* (Qbar ≃ₐ[ℚ] Qbar)
  onto : Function.Surjective gal
  padic (p : ℕ) [Fact p.Prime] : Qbar →+* PadicAlgCl p
  fin (p : ℕ) [Fact p.Prime] : WeilDeligne p →ₜ* Z
  gal_fin (p : ℕ) [Fact p.Prime] (g a) : padic p (gal (fin p g) a) = g.1.val.1 (padic p a)
  complex : Qbar →+* ℂ
  inf : WeilReal →ₜ* Z
  gal_inf (w a) : complex (gal (inf w) a) = if phase w = 0 then conj (complex a) else complex a
  χ {F : Type} [Field F] [NumberField F] : (F →+* Qbar) → Isobaric F → Z → ℂ

attribute [instance] Langlands.group Langlands.topology Langlands.isGroup
namespace Langlands
variable (L : Langlands) (ε : K →+* Qbar)
def sub : Subgroup L.Z := (⨅ a, MulAction.stabilizer (Qbar ≃ₐ[ℚ] Qbar) (ε a)).comap L.gal.toMonoidHom

section
variable (p : ℕ) [Fact p.Prime] (v : Pl K)
def IsPlace : Prop := ∀ x : 𝓞 K, x ∈ v.asIdeal ↔ ‖L.padic p (ε x)‖ < 1

end
end Langlands
end GeneralLinearForms.MainStatements₂
end
end
section
open NumberField Filter RamanujanSelberg Matrix
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial qs)
open scoped Kronecker Classical
noncomputable section
namespace GeneralLinearForms.MainStatements₂.Recip
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {n : ℕ}
def polynomial (α : Pl K → Multiset ℂ) (a : ℕ) (v : Pl K) : Polynomial ℂ := ((α v).map fun z => Polynomial.X - Polynomial.C ((√(q v) : ℂ) ^ a * z)).prod

def IsWeil (α : Pl K → Multiset ℂ) (a : ℕ) : Prop := ∃ E : Subfield ℂ, NumberField E ∧ ∀ᶠ v in cofinite, (∀ i, (polynomial α a v).coeff i ∈ E) ∧
  ∀ z ∈ (polynomial α a v).roots, IsIntegral ℤ z ∧ ∀ z' ∈ (minpoly ℚ z).aroots ℂ, ‖z'‖ = √(q v) ^ a

variable (K ℓ) in
abbrev Adic (n : ℕ) : Type := GaloisRep K (PadicAlgCl ℓ) n

def IsCompatible (α : Pl K → Multiset ℂ) (d a : ℕ) : Prop := ∃ (E : Subfield ℂ) (f : Pl K → Polynomial E), NumberField E ∧ (∀ᶠ v in cofinite, (f v).map E.subtype = polynomial α a v) ∧
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (μ : E →+* PadicAlgCl ℓ), ∃ r : Adic K ℓ d, ∀ᶠ v in cofinite, HasPolynomial r v ((f v).map μ)

end GeneralLinearForms.MainStatements₂.Recip
end
end
section
open NumberField Filter Topology RamanujanSelberg Matrix
noncomputable section
namespace GeneralLinearForms.MainStatements₂.Shape
variable (L : Langlands)
def Frob {K : Type} [Field K] [NumberField K] (ε : K →+* Qbar) (v : Pl K) (u : L.Z) : Prop := u ∈ L.sub ε ∧ ∃ (p : ℕ) (_ : Fact p.Prime) (x : L.Z) (w : Weil p),
  L.IsPlace ((L.gal x : Qbar →+* Qbar).comp ε) p v ∧ HasDegree v (w, 1) 1 ∧ L.fin p (w, 1) = x * u * x⁻¹

end GeneralLinearForms.MainStatements₂.Shape
end
end
section
open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.MainStatements₂.Params
open Shape (Frob)
open Recip (IsWeil IsCompatible polynomial)
variable {K : Type} [Field K] [NumberField K] {L : Langlands} {ε : K →+* Qbar} {d : ℕ}
def HasSystem (ρ : UnitaryRep (L.sub ε) d) (a : Pl K → Multiset ℂ) : Prop := ∀ᶠ v in cofinite, ∀ u : L.sub ε, Frob L ε v u → unitaryMatrixEigenvalues (ρ u) = a v

def HasWeight (ρ : UnitaryRep (L.sub ε) d) (k : ℕ) : Prop := ∀ x : L.Z, ∃ h : Fin d → ℕ, (∀ i, h i ≤ k) ∧ ∀ (w : WeilReal) (u : ℂ), w.1.val = (u : Quaternion ℝ) →
  ∃ z : L.sub ε, z.val = x * L.inf w * x⁻¹ ∧ (‖u‖ : ℂ) ^ k * (ρ z).val.trace = ∑ i, u ^ h i * conj u ^ (k - h i)

def HasExponents (ρ : UnitaryRep (L.sub ε) d) (l : (K →+* ℂ) → Multiset ℂ) : Prop := ∀ (x : L.Z) (w : WeilReal) (ζ : ℂ) (z : L.sub ε), w.1.val = ((exp ζ : ℂ) : Quaternion ℝ) →
  L.inf w = x * z * x⁻¹ → unitaryMatrixEigenvalues (ρ z) = (l (L.complex.comp ((L.gal x : Qbar →+* Qbar).comp ε))).map fun y => exp (conj y * ζ - y * conj ζ)

variable (L ε)
def IsSimple (d : ℕ) (a : Pl K → Multiset ℂ) : Prop := ∃ ρ : UnitaryRep (L.sub ε) d, Simple (fun z => (ρ z).val) ∧ HasSystem ρ a

end GeneralLinearForms.MainStatements₂.Params
end
end

/-! ## 2. Their two theorems -/

section

open NumberField RamanujanSelberg GeneralLinearForms.MainStatements₂ GeneralLinearForms.MainStatements₂.Params
open GeneralLinearForms.MainStatements₂.Recip (IsWeil IsCompatible)
open RH.GLnWaves (Kind IsEigenform Normal)
open scoped Classical UpperHalfPlane

/-- The infinite parameter of a classical form: exponents `±w/2` in weight `w + 1`, `±it` for a Maass form (their `Kind.s`). -/
noncomputable def kindS : Kind → ℂ | .hol w => w / 2 | .maass t => t * Complex.I

/-- Three fields of their `Params.Sources`: a cuspidal representation of rank at most two has an irreducible parameter on the group; its
exponents are the parameter's at infinity; and a parameter of weight `k` exists exactly when the system is one of Weil numbers of weight `k`
with `ℓ`-adic representations for every `ℓ`. -/
structure GroupClauses (L : Langlands) {K : Type} [Field K] [NumberField K] (ε : K →+* Qbar) : Prop where
  cuspidal (π : CuspidalRep K) : π.n ≤ 2 → IsSimple L ε π.n π.roots
  exponents (π : CuspidalRep K) (d : ℕ) (ρ : UnitaryRep (L.sub ε) d) : HasSystem ρ π.roots → HasExponents ρ π.exponents
  compatible (a) (d k : ℕ) : (∃ ρ : UnitaryRep (L.sub ε) d, HasWeight ρ k ∧ HasSystem ρ a) ↔ IsWeil a k ∧ IsCompatible a d k

/-- **Their Langlands group**, with these three laws over every number field (`OneGroup`, conjuncts dropped). -/
def LanglandsGroup : Prop :=
  ∃ L : Langlands, ∀ (K : Type) [Field K] [NumberField K] (ε : K →+* Qbar), GroupClauses L ε

/-- What is kept of their `IsSource`: the normalised newform `g` of level `M ∣ N` behind `f`, and a cuspidal representation of `GL₂` over
`ℚ` with the exponents of `g` at infinity and, at every prime, the roots of its Hecke polynomial and the exponent of `M`; and, when `M` is
squarefree and the character trivial, for every `m ≥ 1` the completed `L`-function of the `m`-th symmetric power: entire, with its
functional equation and Euler product, and with every zero on `Re s = ½`. -/
structure SourceRepresentation (κ : Kind) {N : ℕ} (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ) {M : ℕ} (ψ : DirichletCharacter ℂ M)
    (g : ℍ → ℂ) (b : ℕ → ℂ) (e : ℕ) (η : ℂ) : Prop where
  normal : Normal κ ψ g b e η
  character : ∃ h : M ∣ N, DirichletCharacter.changeLevel h ψ = χ
  eigenvalues (p : ℕ) : p.Prime → ¬p ∣ N → a p = b p
  representation : ∃ σ : CuspidalRep ℚ, σ.n = 2 ∧ (∀ τ, σ.exponents τ = {kindS κ, -kindS κ}) ∧
    (∀ v : Pl ℚ, σ.roots v = RH.GLnWaves.roots ψ b (Ideal.absNorm v.asIdeal) ∧
      σ.conductor v = M.factorization (Ideal.absNorm v.asIdeal))
  symmetricPowers : Squarefree M → ψ = 1 → ∀ m ≥ 1, ∃ Λ : ℂ → ℂ, (∀ s, Λ s = 0 → s.re = 1 / 2) ∧
    RH.GLnWaves.Complete (fun p => symmetric m (RH.GLnWaves.roots ψ b p)) (κ.shifts e m) (M ^ m)
      (Complex.I ^ ⌊(κ.shifts e m).sum.re⌋ * η ^ m) Λ

/-- **Every classical eigenform has a cuspidal representation of `GL₂` over `ℚ`** (their field `MaassFormsAdelic.Result.oldforms`,
conjuncts dropped). -/
def EigenformRepresentation : Prop :=
  ∀ (κ : Kind) (N : ℕ) (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) (a : ℕ → ℂ), IsEigenform κ χ f a →
    ∃ M, ∃ ψ : DirichletCharacter ℂ M, ∃ g b e η, SourceRepresentation κ χ a ψ g b e η

/-- **Ramanujan's bound for the cuspidal representations of `GL_n` over `ℚ`**, at every unramified place (their `Ramanujan`, line 19851,
its field `unramified`, at `K = ℚ`). -/
def RepresentationRamanujan : Prop :=
  ∀ (π : CuspidalRep ℚ) (v : Pl ℚ), π.conductor v = 0 → ∀ z ∈ π.roots v, ‖z‖ = 1

end

end RH.GLnGalois
