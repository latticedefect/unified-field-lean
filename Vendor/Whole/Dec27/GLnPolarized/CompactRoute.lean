import Vendor.Whole.Dec27.GLnPolarized.AlpogeBridge
import Lib.GaloisRep.Main.SphericalAllRanks
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# The grh-compact route: the Hecke polynomial kills Frobenius, hence OpenAI's purity

Tom, 2026-12-27: "Write grh-compact route".

grh-compact (Anthropic's compact edition of Alpöge's GRH proof, `Ports/GrhCompact`) states local–global compatibility at a
spherical place `w` with no local Langlands correspondence: the Hecke polynomial `Q_w` of the eigenform kills the geometric
Frobenius of the attached representation (`PolyKillsAt`), and inertia acts trivially (`IsGoodAt`); `sphericalCompat_std`
proves this for eigenforms on definite `U(n)` over CM fields. OpenAI's `IsPure` asks only for the roots of the Frobenius
polynomials: each is then a root of `Q_w`, so purity, integrality and a common field for the roots of `Q_w` pass to them.

grh-compact's representations live on `Gal(Ω/K)`, `Ω = AlgebraicClosure ℚ`; OpenAI's frame on `Gal(K̄/K)`, `K̄ =
AlgebraicClosure K`. The join is a `K`-isomorphism `e : K̄ ≃ K Ω` and conjugation by it, `φ = autCongr e`:
* `continuous_autCongr`: `φ` is continuous for the Krull topologies (from OpenAI's `gal_continuous_eval`: the topology is
  that of evaluation at points).
* `isPlaceOver_pull`, `isFrob_pull`, `mem_inertia_pull`, `val_ell_pull`: OpenAI's place `vsub (Prolong.canon v)`
  (`RH.GLnPolarized.Dict`), pulled back along `e.symm`, lies over `v`, has `φ(v.arithFrob)` as a Frobenius and `φ(inertia)`
  in its inertia in grh-compact's sense (grh-compact's `IsFrob.map`), and `ℓ` is a unit there when `v ∤ ℓ`.
* `glCast`: grh-compact's `GL` carries `Classical.decEq` (`Lib/General/LinearAlgebra/Base.lean:69`); this is the identity
  to the `GL` with `instDecidableEqFin`.
* `isPure_of_polyKills`: a continuous `r : Gal(Ω/K) →* GL_N(ℚ̄_ℓ)` that at almost every place is good and has its geometric
  Frobenius killed by a polynomial whose roots are pure, integral and in `E'`, with traces in a finite extension of `ℚ_ℓ`,
  gives `IsPure (standard K) ℓ E' w` for the contragredient of `ι ∘ r ∘ φ`.
-/

set_option autoImplicit false

noncomputable section

open NumberField IsDedekindDomain Filter Polynomial
open OAI.NumberTheory.BirchSwinnertonDyer OAI.NumberTheory.BirchSwinnertonDyer.BSD
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian (Galois Prolong)

namespace RH.GLnPolarized.Compact

attribute [local instance high] instDecidableEqFin

/-! ## 1. Changing the algebraic closure -/

section Closure

variable {F L₁ L₂ : Type*} [Field F] [Field L₁] [Field L₂] [Algebra F L₁] [Algebra F L₂]
  [Algebra.IsIntegral F L₁] [Algebra.IsIntegral F L₂]

/-- **Conjugation by an isomorphism of algebraic extensions is continuous** for the Krull topologies: the topology of
`Gal(L₂/F)` is that of evaluation at points (`L₂` discrete), and `(autCongr e σ) y = e (σ (e⁻¹ y))`. -/
theorem continuous_autCongr [IsGalois F L₂] (e : L₁ ≃ₐ[F] L₂) : Continuous (AlgEquiv.autCongr e) := by
  let : TopologicalSpace L₁ := ⊥
  have : DiscreteTopology L₁ := ⟨rfl⟩
  let : TopologicalSpace L₂ := ⊥
  have : DiscreteTopology L₂ := ⟨rfl⟩
  let f : Gal(L₂/F) → (L₂ → L₂) := fun σ x => σ x
  have hf : Continuous f := continuous_pi fun x => gal_continuous_eval x
  have hind : Topology.IsInducing f := (hf.isClosedEmbedding DFunLike.coe_injective).isInducing
  rw [hind.continuous_iff]
  refine continuous_pi fun y => ?_
  have h1 : Continuous fun σ : Gal(L₁/F) => σ (e.symm y) := gal_continuous_eval _
  exact (continuous_of_discreteTopology (f := fun z : L₁ => e z)).comp h1

end Closure

/-! ## 2. `GL` under the two `DecidableEq` instances -/

section Cast

variable {m R : Type*} [Fintype m] [CommRing R] [TopologicalSpace R]

/-- The identity from `GL` with one `DecidableEq` instance to `GL` with another. -/
def glCast (d₁ d₂ : DecidableEq m) :
    @Matrix.GeneralLinearGroup m R d₁ _ _ →* @Matrix.GeneralLinearGroup m R d₂ _ _ := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim _ _
  exact MonoidHom.id _

omit [TopologicalSpace R] in
theorem glCast_val (d₁ d₂ : DecidableEq m) (g : @Matrix.GeneralLinearGroup m R d₁ _ _) :
    ((glCast d₁ d₂ g : @Matrix.GeneralLinearGroup m R d₂ _ _) : Matrix m m R) = (g : Matrix m m R) := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim _ _
  rfl

theorem continuous_glCast (d₁ d₂ : DecidableEq m) : Continuous (glCast (R := R) d₁ d₂) := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim _ _
  exact continuous_id

omit [TopologicalSpace R] in
/-- The characteristic polynomial does not see the `DecidableEq` instance. -/
theorem charpoly_congr (d₁ d₂ : DecidableEq m) (M : Matrix m m R) :
    @Matrix.charpoly R _ m d₁ _ M = @Matrix.charpoly R _ m d₂ _ M := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim _ _
  rfl

end Cast

/-! ## 3. OpenAI's places, pulled back to grh-compact's `Ω` -/

section Places

variable (K : Type) [Field K] [NumberField K] [Algebra K Ω]

/-- A `K`-isomorphism from OpenAI's algebraic closure of `K` to grh-compact's `Ω`. -/
def closureEquiv : AlgebraicClosure K ≃ₐ[K] Ω := IsAlgClosure.equiv K (AlgebraicClosure K) Ω

/-- Conjugation by `closureEquiv`: OpenAI's `Galois K` to grh-compact's `Gal(Ω/K)`. -/
def galEquiv : Galois K ≃* Gal(Ω/K) := AlgEquiv.autCongr (closureEquiv K)

theorem continuous_galEquiv : Continuous (galEquiv K) := continuous_autCongr _

variable {K}

theorem galEquiv_smul (g : Galois K) (x : Ω) :
    ((closureEquiv K).symm : Ω →+* AlgebraicClosure K) (galEquiv K g • x) =
      g • ((closureEquiv K).symm : Ω →+* AlgebraicClosure K) x := by
  simp [galEquiv, AlgEquiv.smul_def, AlgEquiv.autCongr_apply]

omit [Algebra K Ω] in
/-- grh-compact's `FinPlace.q` is Alpöge's `normV`. -/
theorem q_eq_normV (w : FinPlace K) : w.q = Formalism.ConjugateSelfDual.normV w := by
  rw [FinPlace.q, Formalism.ConjugateSelfDual.normV, Ideal.absNorm_apply, Submodule.cardQuot_apply]

variable [Places K]

/-- OpenAI's place at `v` (the valuation ring of its canonical prolongation), pulled back to grh-compact's `Ω`. -/
def pull (v : FPlace K) : ValuationSubring Ω :=
  (Dict.vsub (Prolong.canon v)).comap ((closureEquiv K).symm : Ω →+* AlgebraicClosure K)

/-- **The pulled-back place lies over `v`** in grh-compact's sense. -/
theorem isPlaceOver_pull (v : FPlace K) : _root_.IsPlaceOver (K := K) (pull v) v.toPrime := by
  intro x
  rw [pull, val_comap_lt_one]
  have e : ((closureEquiv K).symm : Ω →+* AlgebraicClosure K) (algebraMap K Ω (x : K)) =
      algebraMap K (AlgebraicClosure K) (x : K) := (closureEquiv K).symm.commutes _
  rw [e]
  exact Dict.standard_isPlaceOver v x

/-- **OpenAI's Frobenius, conjugated, is a Frobenius at the pulled-back place** in grh-compact's sense. -/
theorem isFrob_pull (v : FPlace K) :
    _root_.IsFrob (pull v) (FinPlace.q v.toPrime) (galEquiv K v.arithFrob) := by
  have h := Dict.standard_isFrob v
  have h' : _root_.IsFrob (Dict.vsub (Prolong.canon v)) (Formalism.ConjugateSelfDual.normV v.toPrime)
      v.arithFrob := ⟨h.1, fun x hx => by simpa [AlgEquiv.smul_def] using h.2 x hx⟩
  rw [q_eq_normV]
  exact h'.map galEquiv_smul

/-- **OpenAI's inertia, conjugated, lies in grh-compact's inertia** at the pulled-back place. -/
theorem mem_inertia_pull (v : FPlace K) {σ : Galois K} (hσ : σ ∈ v.inertia) :
    galEquiv K σ ∈ inertiaGroup Gal(Ω/K) (pull v) := by
  have h := Dict.standard_mem_ine v hσ
  have h' : _root_.IsFrob (Dict.vsub (Prolong.canon v)) 1 σ :=
    ⟨h.1, fun x hx => by simpa [AlgEquiv.smul_def] using h.2 x hx⟩
  exact h'.map galEquiv_smul

/-- **`ℓ` is a unit at the pulled-back place** when `v ∤ ℓ`. -/
theorem val_ell_pull (v : FPlace K) (ℓ : ℕ) (hℓ : ((ℓ : ℕ) : 𝓞 K) ∉ v.toPrime.asIdeal) :
    (pull v).valuation (ℓ : Ω) = 1 := by
  have h1 : (pull v).valuation (ℓ : Ω) ≤ 1 := (pull v).valuation_le_one ⟨ℓ, natCast_mem _ ℓ⟩
  have h2 : ¬ (pull v).valuation (ℓ : Ω) < 1 := by
    have := isPlaceOver_pull v (ℓ : 𝓞 K)
    rw [show algebraMap K Ω ((ℓ : 𝓞 K) : K) = (ℓ : Ω) by simp] at this
    exact fun h => hℓ (this.1 h)
  exact le_antisymm h1 (not_lt.1 h2)

end Places

/-! ## 4. The roots of a matrix killed by `Q` are roots of `Q` -/

section Roots

variable {ℓ : ℕ} [ThePrime ℓ] [PadicIso ℓ] {n : Type} [Fintype n]

/-- **Every root of the characteristic polynomial of a matrix killed by `Q` is a root of `Q`**, read in `ℂ` through
`ιℓ`. (Over a general index type, so the `DecidableEq` instance is grh-compact's.) -/
theorem isRoot_of_mem_roots {M : Matrix n n (PadicAlgCl ℓ)} {Q : ℂ[X]}
    (hQ : aeval M (Q.map (PadicIso.ιℓ : ℂ ≃+* PadicAlgCl ℓ).toRingHom) = 0) {x : ℂ}
    (hx : x ∈ (M.charpoly.map (PadicIso.ιℓ : ℂ ≃+* PadicAlgCl ℓ).symm.toRingHom).roots) : Q.IsRoot x := by
  rw [(IsAlgClosed.splits M.charpoly).roots_map] at hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  have h1 : (Q.map (PadicIso.ιℓ : ℂ ≃+* PadicAlgCl ℓ).toRingHom).IsRoot y :=
    isRoot_of_isRoot_charpoly hQ (Polynomial.isRoot_of_mem_roots hy)
  rw [← (PadicIso.ιℓ : ℂ ≃+* PadicAlgCl ℓ).apply_symm_apply y] at h1
  exact (Polynomial.isRoot_map_iff (PadicIso.ιℓ : ℂ ≃+* PadicAlgCl ℓ).injective).1 h1

end Roots

/-! ## 5. The bridge: the Hecke polynomial kills Frobenius, hence `IsPure` -/

section Pure

open Formalism.ConjugateSelfDual (G Qbar)
open RH.GLnPolarized.Alpoge

/-- All but finitely many places of `K` are prime to `l`. -/
theorem eventually_not_mem {K : Type} [Field K] [NumberField K] (l : ℕ) (hl : l.Prime) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 K) in cofinite, ((l : ℕ) : 𝓞 K) ∉ w.asIdeal := by
  have h0 : ((l : ℕ) : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  refine Filter.eventually_cofinite.2 ((Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.2 h0)).subset fun v hv => ?_)
  exact Ideal.dvd_span_singleton.2 (not_not.1 hv)

/-- The roots of `Q` are pure of weight `w` at `q`, algebraic integers, and lie in `E'`. -/
def GoodRoots (E' : IntermediateField ℚ ℂ) (q w : ℕ) (Q : ℂ[X]) : Prop :=
  ∀ x, Q.IsRoot x → (∀ τ : ℂ →+* ℂ, ‖τ x‖ = (q : ℝ) ^ ((w : ℝ) / 2)) ∧ IsIntegral ℤ x ∧ x ∈ E'

variable {K : Type} [Field K] [NumberField K] [Algebra K Ω] [Places K]
  {ℓ : Nat.Primes} [ThePrime (ℓ : ℕ)] [PadicIso (ℓ : ℕ)] [Algebra ℚ_[ℓ] ℂ] {N : ℕ}

/-- grh-compact's representation of `Gal(Ω/K)`, read on OpenAI's `Galois K` through `galEquiv`, in the `GL` of the
bridge's `realization`. -/
def transport (r : GalRep (ℓ : ℕ) K (Fin N)) :
    G K (AlgebraicClosure K) →* Matrix.GeneralLinearGroup (Fin N) (Qbar ℓ) :=
  (glCast (Classical.decEq _) (instDecidableEqFin N)).comp (r.comp (galEquiv K).toMonoidHom)

omit [Places K] [PadicIso (ℓ : ℕ)] [Algebra ℚ_[ℓ] ℂ] in
theorem transport_val (r : GalRep (ℓ : ℕ) K (Fin N)) (g : Galois K) :
    (transport r g : Matrix (Fin N) (Fin N) (Qbar ℓ)) = (r (galEquiv K g) : Matrix (Fin N) (Fin N) (Qbar ℓ)) :=
  glCast_val _ _ _

/-- **The grh-compact route to OpenAI's purity.** Let `r : Gal(Ω/K) →* GL_N(ℚ̄_ℓ)` be continuous with traces in a
finite-dimensional `ℚ_ℓ`-subspace `L`, and at almost every place `p` let some `Q` with pure integral roots in `E'` kill the
geometric Frobenius of `r` at every place of `Ω` over `p`, with `r` good there (grh-compact's `IsGoodAt`, `PolyKillsAt`:
what its `SphericalCompat` gives). Then the contragredient of `ι ∘ r`, read on OpenAI's `Galois K`, is pure of weight `w`. -/
theorem isPure_of_polyKills (r : GalRep (ℓ : ℕ) K (Fin N)) (hr : Continuous r)
    (hι : ∀ x : ℚ_[ℓ], algebraMap ℚ_[ℓ] ℂ x = (PadicIso.ιℓ).symm (algebraMap ℚ_[ℓ] (Qbar ℓ) x))
    (L : Submodule ℚ_[ℓ] (Qbar ℓ)) [FiniteDimensional ℚ_[ℓ] L]
    (hL : ∀ g, (r g : Matrix (Fin N) (Fin N) (Qbar ℓ)).trace ∈ L)
    (E' : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E'] (w : ℕ)
    (hloc : ∀ᶠ p : FinPlace K in cofinite, ∃ Q : ℂ[X], GoodRoots E' (FinPlace.q p) w Q ∧
      ∀ A : ClosurePlace, _root_.IsPlaceOver (K := K) A p → IsGoodAt r A ∧
        ∀ s, _root_.IsFrob A (FinPlace.q p) s⁻¹ → PolyKillsAt r A s (Q.map (PadicIso.ιℓ).toRingHom)) :
    IsPure (standard K) ℓ E' w (realization (PadicIso.ιℓ).symm (transport r)) := by
  set ι : Qbar ℓ ≃+* ℂ := (PadicIso.ιℓ).symm with hιdef
  have hv : ∀ᶠ v : FPlace K in cofinite, (∃ Q : ℂ[X], GoodRoots E' (FinPlace.q v.toPrime) w Q ∧
      ∀ A : ClosurePlace, _root_.IsPlaceOver (K := K) A v.toPrime → IsGoodAt r A ∧
        ∀ s, _root_.IsFrob A (FinPlace.q v.toPrime) s⁻¹ → PolyKillsAt r A s (Q.map (PadicIso.ιℓ).toRingHom)) ∧
      ((ℓ : ℕ) : 𝓞 K) ∉ v.toPrime.asIdeal :=
    (FPlace.equivPrime.injective.tendsto_cofinite).eventually (hloc.and (eventually_not_mem (ℓ : ℕ) ℓ.2))
  have hr' : Continuous (transport r) :=
    (continuous_glCast _ _).comp (hr.comp (continuous_galEquiv K))
  have hL' : ∀ g, (transport r g : Matrix (Fin N) (Fin N) (Qbar ℓ)).trace ∈ L := fun g => by
    rw [transport_val]; exact hL _
  refine ⟨‹_›, ?_, ?_, ?_⟩
  · -- `Weak`: as in `isPure_of_frobEig`.
    intro f
    let ιL : Qbar ℓ →ₗ[ℚ_[ℓ]] ℂ :=
      { toFun := ι
        map_add' := map_add ι
        map_smul' := fun c y => by
          rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← hι]
          rfl }
    let φ : L →ₗ[ℚ_[ℓ]] ℚ_[ℓ] := f.comp (ιL.comp L.subtype)
    have hφ : Continuous φ := LinearMap.continuous_of_finiteDimensional φ
    have ht : Continuous fun g : Galois K => (transport r g⁻¹ : Matrix (Fin N) (Fin N) (Qbar ℓ)).trace :=
      ((Units.continuous_val.comp hr').comp continuous_inv).matrix_trace
    have hs : Continuous fun g : Galois K =>
        (⟨(transport r g⁻¹ : Matrix (Fin N) (Fin N) (Qbar ℓ)).trace, hL' _⟩ : L) := ht.subtype_mk _
    convert hφ.comp hs using 1
    funext g
    simp [φ, ιL, char_realization]
  · -- inertia acts trivially: OpenAI's inertia, conjugated, is grh-compact's at the pulled-back place.
    filter_upwards [hv] with v hvQ
    obtain ⟨⟨Q, -, hQ⟩, hℓ⟩ := hvQ
    intro s hs
    have hgood : r (galEquiv K s) = 1 :=
      (hQ (pull v) (isPlaceOver_pull v)).1.1 (val_ell_pull v ℓ hℓ) _ (mem_inertia_pull v hs)
    have h1 : transport r s = 1 := by
      simp only [transport, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hgood, map_one]
    have h2 : transport r s⁻¹ = 1 := by rw [map_inv, h1, inv_one]
    have h3 : (Rho.ofGL ((Matrix.GeneralLinearGroup.map ι.toRingHom).comp (transport r))).ρ s⁻¹ = 1 := by
      rw [Rho.ofGL_apply, MonoidHom.comp_apply, h2, map_one, Units.val_one, Matrix.toLin'_one]
      rfl
    rw [MonoidHom.mem_ker]
    show (Rho.ofGL ((Matrix.GeneralLinearGroup.map ι.toRingHom).comp (transport r))).ρ.dual s = 1
    rw [Representation.dual_apply, h3]
    exact LinearMap.ext fun φ => LinearMap.ext fun x => rfl
  · -- every root at OpenAI's Frobenius is a root of `Q`.
    filter_upwards [hv] with v hvQ
    obtain ⟨⟨Q, hgr, hQ⟩, hℓ⟩ := hvQ
    have hkill := ((hQ (pull v) (isPlaceOver_pull v)).2 (galEquiv K v.arithFrob⁻¹)
      (by rw [map_inv, inv_inv]; exact isFrob_pull v)).1 (val_ell_pull v ℓ hℓ)
    have hroots : ∀ x ∈ (realization ι (transport r)).roots ((standard K).frob v), Q.IsRoot x := by
      intro x hx
      change x ∈ (realization ι (transport r)).roots v.arithFrob at hx
      rw [roots_realization, transport_val, charpoly_congr (instDecidableEqFin N) (Classical.decEq _)] at hx
      exact isRoot_of_mem_roots hkill hx
    have hq : v.q = FinPlace.q v.toPrime := by
      rw [q_eq_normV, FPlace.q_eq, Dict.normV_eq_q]
      rfl
    show PureAt E' v.q w _
    rw [hq]
    exact ⟨fun k => multiset_sum_mem _ fun y hy => by
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
        exact pow_mem (hgr x (hroots x hx)).2.2 k,
      fun x hx => (hgr x (hroots x hx)).2.1, fun x hx => (hgr x (hroots x hx)).1⟩

end Pure

/-! ## 6. grh-compact's spherical compatibility, read in OpenAI's terms -/

section Spherical

open Formalism.ConjugateSelfDual (G Qbar)
open RH.GLnPolarized.Alpoge

variable {K : Type} [Field K] [CMType K] [Algebra K Ω] [Places K]
  {ℓ : Nat.Primes} [ThePrime (ℓ : ℕ)] [PadicIso (ℓ : ℕ)] [Algebra ℚ_[ℓ] ℂ] {N : ℕ}

/-- **Spherical compatibility gives purity.** For an eigenform `f` on the definite `U(N)` over the CM field `K` with an
attached `r` (grh-compact's `SphericalCompat` at every place), spherical at almost every place with a Hecke polynomial
whose roots are pure, integral and in `E'`, the contragredient of `ι ∘ r` on OpenAI's `Galois K` is pure of weight `w`. -/
theorem isPure_of_sphericalCompat (hS : ∀ p, SphericalCompat K (Fin N) (Fintype.card (Fin N)) p)
    {P κ f} (hf : f ∈ (stdSpace ..).forms κ) (he : IsEigenform f P) (r : GalRep (ℓ : ℕ) K (Fin N))
    (hr : Attached P r)
    (hι : ∀ x : ℚ_[ℓ], algebraMap ℚ_[ℓ] ℂ x = (PadicIso.ιℓ).symm (algebraMap ℚ_[ℓ] (Qbar ℓ) x))
    (L : Submodule ℚ_[ℓ] (Qbar ℓ)) [FiniteDimensional ℚ_[ℓ] L]
    (hL : ∀ g, (r g : Matrix (Fin N) (Fin N) (Qbar ℓ)).trace ∈ L)
    (E' : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E'] (w : ℕ)
    (hsph : ∀ᶠ p : FinPlace K in cofinite, f ∈ levelSpace (rightRegular ℂ ..) (maxCompactAt (Fin N) p) 1 ∧
      ∃ hp Q, HasHeckePolyAt f p hp Q ∧ GoodRoots E' (FinPlace.q p) w Q) :
    IsPure (standard K) ℓ E' w (realization (PadicIso.ιℓ).symm (transport r)) :=
  isPure_of_polyKills r hr.1 hι L hL E' w (hsph.mono fun p ⟨hlev, hp, Q, hQ, hgood⟩ =>
    ⟨Q, hgood, fun A hA => ⟨((hS p hf he).2 hr hlev A hA).1, ((hS p hf he).2 hr hlev A hA).2.2 hp Q hQ⟩⟩)

end Spherical

section Unitary

open Formalism.ConjugateSelfDual (G Qbar)
open RH.GLnPolarized.Alpoge

variable {K : Type} [Field K] [EmbeddedNumberField K] [CMType K] [WeilData K] [Places K]
  {ℓ : Nat.Primes} [ThePrime (ℓ : ℕ)] [PadicIso (ℓ : ℕ)] [Algebra ℚ_[ℓ] ℂ] {N : ℕ} [NeZero N]

/-- **Purity for the Galois representations of definite unitary eigenforms, by grh-compact's theorem.** Over a CM field
with grh-compact's Weil data, every eigenform `f` on the definite `U(N)` has an attached `r` (`sphericalCompat_std`), and if
`f` is spherical at almost every place with a Hecke polynomial whose roots are pure, integral and in `E'`, the
contragredient of `ι ∘ r` on OpenAI's `Galois K` is pure of weight `w`: no local Langlands correspondence is used. -/
theorem isPure_of_unitary {P κ f} (hf : f ∈ (stdSpace ..).forms κ) (he : IsEigenform f P)
    (r : GalRep (ℓ : ℕ) K (Fin N)) (hr : Attached P r)
    (hι : ∀ x : ℚ_[ℓ], algebraMap ℚ_[ℓ] ℂ x = (PadicIso.ιℓ).symm (algebraMap ℚ_[ℓ] (Qbar ℓ) x))
    (L : Submodule ℚ_[ℓ] (Qbar ℓ)) [FiniteDimensional ℚ_[ℓ] L]
    (hL : ∀ g, (r g : Matrix (Fin N) (Fin N) (Qbar ℓ)).trace ∈ L)
    (E' : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E'] (w : ℕ)
    (hsph : ∀ᶠ p : FinPlace K in cofinite, f ∈ levelSpace (rightRegular ℂ ..) (maxCompactAt (Fin N) p) 1 ∧
      ∃ hp Q, HasHeckePolyAt f p hp Q ∧ GoodRoots E' (FinPlace.q p) w Q) :
    IsPure (standard K) ℓ E' w (realization (PadicIso.ιℓ).symm (transport r)) :=
  isPure_of_sphericalCompat (fun p => sphericalCompat_std p) hf he r hr hι L hL E' w hsph

/-- **Every eigenform has its representation, and it is pure** once the Hecke roots are: the existence half of
`sphericalCompat_std` with `isPure_of_unitary`. -/
theorem exists_isPure_of_unitary {P κ f} (hf : f ∈ (stdSpace ..).forms κ) (he : IsEigenform f P)
    (hι : ∀ x : ℚ_[ℓ], algebraMap ℚ_[ℓ] ℂ x = (PadicIso.ιℓ).symm (algebraMap ℚ_[ℓ] (Qbar ℓ) x))
    (E' : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E'] (w : ℕ)
    (hsph : ∀ᶠ p : FinPlace K in cofinite, f ∈ levelSpace (rightRegular ℂ ..) (maxCompactAt (Fin N) p) 1 ∧
      ∃ hp Q, HasHeckePolyAt f p hp Q ∧ GoodRoots E' (FinPlace.q p) w Q) :
    ∃ r : GalRep (ℓ : ℕ) K (Fin N), Attached P r ∧ ∀ (L : Submodule ℚ_[ℓ] (Qbar ℓ)), FiniteDimensional ℚ_[ℓ] L →
      (∀ g, (r g : Matrix (Fin N) (Fin N) (Qbar ℓ)).trace ∈ L) →
      IsPure (standard K) ℓ E' w (realization (PadicIso.ιℓ).symm (transport r)) := by
  obtain ⟨r, hr⟩ := (sphericalCompat_std (n := Fin N) (Classical.arbitrary (FinPlace K)) hf he).1
  exact ⟨r, hr, fun L _ hL => isPure_of_unitary hf he r hr hι L hL E' w hsph⟩

end Unitary

end RH.GLnPolarized.Compact
