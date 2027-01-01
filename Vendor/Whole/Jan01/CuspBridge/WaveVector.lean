import Vendor.Whole.Dec29.GLnGalois.WaveParameter
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Cusp bridge: constantterm/gln's `Attached.vector`, the conjunct the tree dropped

Tom, 2027-01-01: "we have it, build it, connect it".

Source: `github.com/constantterm/gln`, commit `2e2c0bfdd88e`, `Challenge.lean`. The tree's `EigenformRepresentation`
(`Dec29/GLnGalois/Statement.lean`) is their field `MaassFormsAdelic.Result.oldforms` (line 25012) with conjuncts dropped: of
`IsSource.adelic` and the cuspidal representation `ρ` it names, it kept `Attached.exponents` and `Attached.finite` (and the
`squarefree` clause) and dropped `Attached.vector` (line 20569):

  `vector : σ.n = 2 ∧ ∃ φ, IsAdelisation₂ χ b κ.s κ.k f φ ∧ OfLevel N φ ∧ ∃ ψ ∈ σ.forms, HEq ψ φ`

for the newform `g` of level `M` and character `ψ` behind the eigenform. §1 copies by hand, word for word with their namespaces,
`open` and `variable` lines, what that conjunct needs and the tree lacks: `IsSpecialOrthogonalInvariant` (their line 4109),
`nm` (20480), `IsAdelisation₂` and `OfLevel` (20550–20566). Their `Kind.s` is the tree's `kindS` (same definition); their `two`,
`roots`, `Kind` are the tree's `RH.GLnWaves` ones. `IsMaass` (20561) is not needed by `vector` and is not copied.

§2: `SourceRepresentationVector`, `EigenformRepresentationVector` are the tree's `SourceRepresentation`, `EigenformRepresentation`
with `vector` restored in the field `representation`, exactly as in their `Attached`. A named statement copied from an accepted Lean
proof (constantterm/gln, accepted by Sutherland's comparator, 2026-12-30), like the tree's.

§3 (proved here):
* `eigenformRepresentation_of_vector`: `EigenformRepresentationVector → EigenformRepresentation` (nothing is lost).
* `roots_eq_two`: at a prime with `ψ p ≠ 0`, the tree's `roots ψ b p` **is** `two (b p) (ψ p)` (no root of
  `X² − b_p X + ψ(p)` is `0`).
* `eigenform_vector` (main): every classical eigenform has a cuspidal representation `σ` of `GL₂` over `ℚ` with
  `σ.roots v = roots ψ b (nm v)` at every `v` and **one form `φ' ∈ σ.forms` with `Sat v φ' (σ.roots v)` at every `v` prime to the
  newform's level**: the Satake parameters of a Hecke eigenvector of `σ` are gln's roots of `σ`.
* `wave_vector` (main, for the billiard's waves): `σ.n = 2`, `σ.roots = wavePhases lam`, conductor `0`, and a form
  `φ' ∈ σ.forms` with `Sat v φ' (wavePhases lam v)` at **every** place `v`.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GLnGalois

/-! ## 1. Their definitions -/

section

open NumberField IsDedekindDomain RamanujanSelberg Matrix
open scoped Classical

namespace GeneralLinearForms.SatakeSystemBackground

section

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def IsSpecialOrthogonalInvariant {H : Type} [Group H] (j : GL (Fin n) ℝ →* H) (φ : H → ℂ) : Prop :=
  ∀ o : GL (Fin n) ℝ, o.val * o.valᵀ = 1 → o.val.det = 1 → ∀ g, φ (g * j o) = φ g

end

end GeneralLinearForms.SatakeSystemBackground

end

section

open NumberField Filter Topology Complex RamanujanSelberg CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped MatrixGroups ComplexConjugate Real Classical ContDiff

namespace GeneralLinearForms.MainStatements₂.Classical2

open GeneralLinearForms.SatakeSystemBackground (IsSpecialOrthogonalInvariant)
open RH.GLnWaves (two)

abbrev nm {K : Type} [Field K] [NumberField K] (v : Pl K) : ℕ := Ideal.absNorm v.asIdeal

section

variable {N : ℕ} (χ : DirichletCharacter ℂ N) (b : ℕ → ℂ) (s : ℂ)

structure IsAdelisation₂ (k : ℤ) (f : ℍ → ℂ) (φ : G ℚ 2 → ℂ) : Prop where
  cusp : RamanujanSelberg.IsCuspForm φ
  real (w : InfinitePlace ℚ) (e : w.Completion ≃+* ℝ) (g : GL (Fin 2) ℝ) : 0 < g.val.det →
    φ (infinitePlaceEmbedding w e g) = f (g • UpperHalfPlane.I) * (((√g.val.det : ℝ) : ℂ) / ((g.val 1 0 : ℝ) * I + (g.val 1 1 : ℝ))) ^ k
  rot (w : InfinitePlace ℚ) (e : w.Completion ≃+* ℝ) : k = 0 → IsSpecialOrthogonalInvariant (infinitePlaceEmbedding w e) φ
  sat (v : Pl ℚ) (a) : ¬nm v ∣ N → (Sat v φ a ↔ a = two (b (nm v)) (χ (nm v)))
  inf (τ : ℚ →+* ℂ) (l) : RamanujanSelberg.HasInfinitesimalCharacter τ φ l ↔ l = {s, -s}

variable (N) in
def OfLevel (φ : G ℚ 2 → ℂ) : Prop := FiniteLevel φ ∧ ∀ v, HasLevel v (N.factorization (nm v)) φ

end

end GeneralLinearForms.MainStatements₂.Classical2

end

/-! ## 2. The statement with `vector` restored -/

section

open NumberField RamanujanSelberg GeneralLinearForms.MainStatements₂ GeneralLinearForms.MainStatements₂.Classical2
open RH.GLnWaves (Kind IsEigenform Normal)
open scoped Classical UpperHalfPlane

/-- The tree's `SourceRepresentation` with their `Attached.vector` restored in `representation`: `σ.n = 2` and an adelisation `φ`
of the newform `g` (character `ψ`, Hecke eigenvalues `b`, level `M`) lies in `σ.forms`. -/
structure SourceRepresentationVector (κ : Kind) {N : ℕ} (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ) {M : ℕ}
    (ψ : DirichletCharacter ℂ M) (g : ℍ → ℂ) (b : ℕ → ℂ) (e : ℕ) (η : ℂ) : Prop where
  normal : Normal κ ψ g b e η
  character : ∃ h : M ∣ N, DirichletCharacter.changeLevel h ψ = χ
  eigenvalues (p : ℕ) : p.Prime → ¬p ∣ N → a p = b p
  representation : ∃ σ : CuspidalRep ℚ,
    (σ.n = 2 ∧ ∃ φ, IsAdelisation₂ ψ b (kindS κ) κ.k g φ ∧ OfLevel M φ ∧ ∃ φ' ∈ σ.forms, HEq φ' φ) ∧
    (∀ τ, σ.exponents τ = {kindS κ, -kindS κ}) ∧
    (∀ v : Pl ℚ, σ.roots v = RH.GLnWaves.roots ψ b (Ideal.absNorm v.asIdeal) ∧
      σ.conductor v = M.factorization (Ideal.absNorm v.asIdeal))
  symmetricPowers : Squarefree M → ψ = 1 → ∀ m ≥ 1, ∃ Λ : ℂ → ℂ, (∀ s, Λ s = 0 → s.re = 1 / 2) ∧
    RH.GLnWaves.Complete (fun p => symmetric m (RH.GLnWaves.roots ψ b p)) (κ.shifts e m) (M ^ m)
      (Complex.I ^ ⌊(κ.shifts e m).sum.re⌋ * η ^ m) Λ

/-- **Every classical eigenform has a cuspidal representation of `GL₂` over `ℚ` containing an adelisation of its newform**
(their field `MaassFormsAdelic.Result.oldforms`, line 25012, with `Attached.vector` kept; other conjuncts dropped as in the
tree's `EigenformRepresentation`). A named statement from constantterm/gln's accepted Lean proof. -/
def EigenformRepresentationVector : Prop :=
  ∀ (κ : Kind) (N : ℕ) (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) (a : ℕ → ℂ), IsEigenform κ χ f a →
    ∃ M, ∃ ψ : DirichletCharacter ℂ M, ∃ g b e η, SourceRepresentationVector κ χ a ψ g b e η

/-! ## 3. Consequences -/

/-- **Nothing is lost**: the statement with `vector` gives the tree's. -/
theorem eigenformRepresentation_of_vector (h : EigenformRepresentationVector) : EigenformRepresentation := by
  intro κ N χ f a hf
  obtain ⟨M, ψ, g, b, e, η, hS⟩ := h κ N χ f a hf
  obtain ⟨σ, ⟨hn, -⟩, hexp, hfin⟩ := hS.representation
  exact ⟨M, ψ, g, b, e, η, hS.normal, hS.character, hS.eigenvalues, ⟨σ, hn, hexp, hfin⟩, hS.symmetricPowers⟩

/-- No root of `X² − tX + d` is `0` when `d ≠ 0`. -/
theorem zero_not_mem_two {t d : ℂ} (hd : d ≠ 0) : (0 : ℂ) ∉ RH.GLnWaves.two t d := by
  intro h0
  rw [RH.GLnWaves.two, Polynomial.mem_roots'] at h0
  obtain ⟨-, h⟩ := h0
  simp at h
  exact hd h

/-- **At a prime with `ψ(p) ≠ 0`, the tree's roots are `two (b p) (ψ p)`.** -/
theorem roots_eq_two {M : ℕ} (ψ : DirichletCharacter ℂ M) (b : ℕ → ℂ) {p : ℕ} (hp : ψ p ≠ 0) :
    RH.GLnWaves.roots ψ b p = RH.GLnWaves.two (b p) (ψ p) := by
  rw [RH.GLnWaves.roots, Multiset.filter_eq_self]
  intro z hz hz0
  exact zero_not_mem_two hp (hz0 ▸ hz)

/-- `Sat` moves along `HEq` across `σ.n = 2`. -/
theorem sat_of_heq {n : ℕ} (hn : n = 2) {v : Pl ℚ} {a : Multiset ℂ} (φ' : G ℚ n → ℂ) (φ : G ℚ 2 → ℂ) (h : HEq φ' φ)
    (hs : Sat v φ a) : Sat v φ' a := by
  subst hn
  cases h
  exact hs

/-- **The Hecke eigenvector of the eigenform's representation has gln's roots as Satake parameters.** For every classical eigenform
there are the newform's level `M`, character `ψ` and eigenvalues `b`, and `σ : CuspidalRep ℚ` with `σ.n = 2`,
`σ.roots v = roots ψ b (nm v)` at every place, and one `φ' ∈ σ.forms` with `Sat v φ' (two (b p) (ψ p))` at every `v ∤ M`. -/
theorem eigenform_vector (hR : EigenformRepresentationVector) {κ : Kind} {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℍ → ℂ}
    {a : ℕ → ℂ} (hf : IsEigenform κ χ f a) :
    ∃ M, ∃ ψ : DirichletCharacter ℂ M, ∃ g b e η, SourceRepresentationVector κ χ a ψ g b e η ∧
      ∃ σ : CuspidalRep ℚ, σ.n = 2 ∧ (∀ v : Pl ℚ, σ.roots v = RH.GLnWaves.roots ψ b (nm v)) ∧
        ∃ φ' ∈ σ.forms, ∀ v : Pl ℚ, ¬nm v ∣ M → Sat v φ' (RH.GLnWaves.two (b (nm v)) (ψ (nm v))) := by
  obtain ⟨M, ψ, g, b, e, η, hS⟩ := hR κ N χ f a hf
  obtain ⟨σ, ⟨hn, φ, hAd, -, φ', hφ', heq⟩, -, hfin⟩ := hS.representation
  exact ⟨M, ψ, g, b, e, η, hS, σ, hn, fun v => (hfin v).1, φ', hφ', fun v hv =>
    sat_of_heq hn φ' φ heq ((hAd.sat v _ hv).2 rfl)⟩

/-- At a good place the Satake parameters of that vector **are** `σ.roots v`. -/
theorem eigenform_vector_roots (hR : EigenformRepresentationVector) {κ : Kind} {N : ℕ} {χ : DirichletCharacter ℂ N}
    {f : ℍ → ℂ} {a : ℕ → ℂ} (hf : IsEigenform κ χ f a) :
    ∃ M, ∃ ψ : DirichletCharacter ℂ M, ∃ g b e η, SourceRepresentationVector κ χ a ψ g b e η ∧
      ∃ σ : CuspidalRep ℚ, σ.n = 2 ∧ ∃ φ' ∈ σ.forms, ∀ v : Pl ℚ, ¬nm v ∣ M → ψ (nm v) ≠ 0 → Sat v φ' (σ.roots v) := by
  obtain ⟨M, ψ, g, b, e, η, hS, σ, hn, hr, φ', hφ', hsat⟩ := eigenform_vector hR hf
  refine ⟨M, ψ, g, b, e, η, hS, σ, hn, φ', hφ', fun v hv hψ => ?_⟩
  rw [hr v, roots_eq_two ψ b hψ]
  exact hsat v hv

end

/-! ## 4. The billiard's waves -/

section

open RH.BilliardBound RH.PrimeLayer
open RamanujanSelberg GeneralLinearForms.MainStatements₂ GeneralLinearForms.MainStatements₂.Classical2

/-- **A wave's representation has a Hecke eigenvector whose Satake parameters are the wave's phases at every place.** -/
theorem wave_vector (hR : EigenformRepresentationVector) (hT : RepresentationRamanujan) {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}
    (h : HeckeWave ψ s lam) :
    ∃ σ : CuspidalRep ℚ, σ.n = 2 ∧ σ.roots = wavePhases lam ∧ (∀ v, σ.conductor v = 0) ∧
      ∃ φ' ∈ σ.forms, ∀ v : Pl ℚ, Sat v φ' (wavePhases lam v) := by
  have hR0 := eigenformRepresentation_of_vector hR
  have hcone := ramanujanPetersson_of_representation hR0 hT ψ s lam h
  obtain ⟨M, χ, g, b, e, η, hS⟩ := hR _ _ _ _ _ (RH.GLnWaves.isEigenform h)
  obtain ⟨hM, -⟩ := hS.character
  obtain rfl : M = 1 := Nat.dvd_one.1 hM
  obtain ⟨σ, ⟨hn, φ, hAd, -, φ', hφ', heq⟩, -, hv⟩ := hS.representation
  have hb : ∀ p : ℕ, p.Prime → b p = RH.GLnWaves.unit lam p :=
    fun p hp => (hS.eigenvalues p hp fun hd => hp.one_lt.ne' (Nat.dvd_one.1 hd)).symm
  have hroots : σ.roots = wavePhases lam := funext fun v => by
    rw [(hv v).1, wavePhases]
    exact wave_roots h hcone hb (placePrime v)
  refine ⟨σ, hn, hroots, fun v => by rw [(hv v).2, Nat.factorization_one]; rfl, φ', hφ', fun v => ?_⟩
  have hgood : ¬nm v ∣ 1 := fun hd => (placePrime v).2.one_lt.ne' (Nat.dvd_one.1 hd)
  have hχ : χ (nm v) ≠ 0 := by
    rw [Subsingleton.elim ((nm v : ℕ) : ZMod 1) 1, map_one]; exact one_ne_zero
  have e1 : wavePhases lam v = RH.GLnWaves.two (b (nm v)) (χ (nm v)) := by
    rw [← congrFun hroots v, (hv v).1]
    exact roots_eq_two χ b hχ
  rw [e1]
  exact sat_of_heq hn φ' φ heq ((hAd.sat v _ hgood).2 rfl)

end

end RH.GLnGalois

#print axioms RH.GLnGalois.eigenformRepresentation_of_vector
#print axioms RH.GLnGalois.roots_eq_two
#print axioms RH.GLnGalois.eigenform_vector
#print axioms RH.GLnGalois.eigenform_vector_roots
#print axioms RH.GLnGalois.wave_vector
