import Mathlib

/-!
# Sato–Tate for Galois representations of every rank, as constantterm/gln states it

Tom, 2026-12-31: "GLN is right mine it", "its the same system just in a different light".

Source: `github.com/constantterm/gln`, commit `2e2c0bfdd88e`, `Challenge.lean` lines 6546–6623, namespace `FontaineMazurTheory.SatoTate`: copied word for word. The definitions use Mathlib alone.

**What is proved there.** `Law ι ρ` for every geometric `ρ : Gal(F̄/F) → GL_r(ℚ̄_ℓ)`, every number field `F`, every rank `r` and every prime `ℓ`: the first clause of `MainClauses.ArithmeticGeometry.Field.SatoTate` (line 24297), a conjunct of
`Results.riemann_hypothesis_automorphic_and_sato_tate`, one of the 29 theorems that Sutherland's comparator accepted on 2026-12-30. Nothing of it is compiled here: `Law ι ρ` is a hypothesis wherever it is used, on a given `ρ`. "Geometric" (unramified almost everywhere and de Rham
above `ℓ`) is not copied, because its definition needs their period rings.

What `Law` says. `algebraicGroup ι ρ` is the Zariski closure of the image, cut at cyclotomic character `1`. It has a maximal compact subgroup, unique up to conjugation, and in each such `K` the classes of the unitary parts of the Frobenius elements are equidistributed for Haar
measure, by natural density over the primes of `F`.
-/

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain Polynomial Matrix Filter Topology MeasureTheory

namespace RH.GLnSatoTate

section Matrices

variable {n : Type} [Fintype n] [DecidableEq n]

def coordinates (M : Matrix n n ℂ) (t : ℂ) : Option (n × n) → ℂ
  | some (i, j) => M i j
  | none => t

def IsMaximalCompact (G : Set (GL n ℂ)) (K : Subgroup (GL n ℂ)) : Prop :=
  Maximal (fun C : Subgroup (GL n ℂ) => (C : Set (GL n ℂ)) ⊆ G ∧ IsCompact (C : Set (GL n ℂ))) K

def IsUnitaryPart (M s : Matrix n n ℂ) : Prop :=
  ∀ (α : ℂ) (k : ℕ) (v : n → ℂ), (M - α • 1) ^ k *ᵥ v = 0 → s *ᵥ v = (α / ‖α‖) • v

end Matrices

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] {ℓ r : ℕ} [Fact ℓ.Prime]

variable (F) in
def primesUpTo (X : ℕ) : Set (HeightOneSpectrum (𝓞 F)) := {𝔭 | Ideal.absNorm 𝔭.asIdeal ≤ X}

def HasNaturalMean (a : HeightOneSpectrum (𝓞 F) → ℂ) (m : ℂ) : Prop :=
  Tendsto (fun X => (∑ᶠ 𝔭 ∈ primesUpTo F X, a 𝔭) / (primesUpTo F X).ncard) atTop (𝓝 m)

def IsEquidistributed {K : Type} [Group K] [TopologicalSpace K] (x : HeightOneSpectrum (𝓞 F) → K) : Prop :=
  letI := borel K
  ∃ μ : Measure K, μ.IsHaarMeasure ∧ IsProbabilityMeasure μ ∧ ∀ f : K → ℂ, Continuous f →
    (∀ g k, f (g * k * g⁻¹) = f k) → HasNaturalMean (fun 𝔭 => f (x 𝔭)) (∫ k, f k ∂μ)

def IsFrobenius (𝔭 : HeightOneSpectrum (𝓞 F)) (φ : Gal(Ω/F)) : Prop :=
  ∃ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭.asIdeal ∧
    ∀ x : 𝓞 Ω, φ⁻¹ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓

variable (ℓ) in
def cyclotomic (σ : Gal(Ω/F)) : PadicAlgCl ℓ :=
  algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter Ω ℓ σ.toRingEquiv)

variable (ι : PadicAlgCl ℓ →+* ℂ) (ρ : Gal(Ω/F) →* GL (Fin r) (PadicAlgCl ℓ))

def IsUnramified (𝔭 : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∀ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal → ∀ σ ∈ 𝔓.inertia Gal(Ω/F), ρ σ = 1

def algebraicGroup : Set (GL (Fin r) ℂ) :=
  {g | ∀ f : MvPolynomial (Option (Fin r × Fin r)) ℂ,
    (∀ σ, f.eval (coordinates ((ρ σ).val.map ι) (ι (cyclotomic ℓ σ))) = 0) → f.eval (coordinates g.val 1) = 0}

def Represents (φ : Gal(Ω/F)) (k : GL (Fin r) ℂ) : Prop :=
  ∃ g ∈ algebraicGroup ι ρ, IsUnitaryPart ((ρ φ).val.map ι) (g * k * g⁻¹).val

def AreFrobeniusClasses {K : Subgroup (GL (Fin r) ℂ)} (x : HeightOneSpectrum (𝓞 F) → K) : Prop :=
  ∀ 𝔭, (ℓ : 𝓞 F) ∉ 𝔭.asIdeal → IsUnramified ρ 𝔭 → ∀ φ, IsFrobenius 𝔭 φ →
    ∀ k : K, Represents ι ρ φ k ↔ IsConj (x 𝔭) k

structure Law : Prop where
  exists_group : ∃ K, IsMaximalCompact (algebraicGroup ι ρ) K
  conjugate : ∀ K K', IsMaximalCompact (algebraicGroup ι ρ) K → IsMaximalCompact (algebraicGroup ι ρ) K' →
    ∃ g ∈ algebraicGroup ι ρ, ∀ k, k ∈ K ↔ g * k * g⁻¹ ∈ K'
  equidistributed : ∀ K, IsMaximalCompact (algebraicGroup ι ρ) K →
    ∃ x : HeightOneSpectrum (𝓞 F) → K, AreFrobeniusClasses ι ρ x ∧ IsEquidistributed x

end RH.GLnSatoTate

end
