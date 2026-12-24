import Vendor.Whole.Dec12.OpenaiErh.CountJoin
import Vendor.Whole.Dec12.OpenaiErh.ERHDoors
import Vendor.Whole.Dec13.AlpogeStatements.ArtinHolomorphy
import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.Uniqueness
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.Cyclotomic.Basic

/-!
# OpenAI's Artin `L`-functions at `ℚ(ζ_N)/ℚ` are Dirichlet's, and Alpöge's Artin Euler factors are OpenAI's

- `galRep N χ`: a Dirichlet character `χ mod N` as the one-dimensional representation `g ↦ χ(galEquivZMod g)` of
  `Gal(ℚ(ζ_N)/ℚ) ≃ (ℤ/N)ˣ`.
- `artinEulerFactor_galRep`: OpenAI's Artin Euler denominator of `galRep N χ` at a prime `(p)`, `p ∤ N`, is
  `1 − χ(p) p^{−s}`. The inertia group at a place over `p ∤ N` acts trivially (`galEquivZMod_inertia`), and the Frobenius
  is `σ_p` (`RH.OpenAIERH.Join.galEquivZMod_eq_of_frob`).
- `dirichletCriticalLine_of_artinCriticalStrip`, `dirichletCriticalLine_artin`: OpenAI's `ArtinCriticalStrip` gives
  `DirichletCriticalLine`, with no Hecke character.
- `isEulerFactor_of_hasArtinEulerFactors`, `artinL_entire_zeros_on_line`: every OpenAI Artin Euler factor is an Alpöge
  `IsEulerFactor`; with Alpöge's Artin holomorphy statement the Artin `L`-function of a nontrivial irreducible `ρ` is
  entire with its strip zeros on `Re s = ½`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CyclotomicStitch.Artin

open NumberField IsDedekindDomain Filter Topology
open RH.OpenAIERH.Join (Kc galPow unitOf)

section Cyclotomic

variable (N : ℕ) [NeZero N]

/-- `ℚ(ζ_N)/ℚ` is Galois (Mathlib's `IsCyclotomicExtension.isGalois`, as an instance). -/
instance instGaloisKc : IsGalois ℚ (Kc N) := IsCyclotomicExtension.isGalois {N} ℚ (Kc N)

/-- A Dirichlet character `χ mod N` as the one-dimensional representation `g ↦ χ(galEquivZMod g)` of
`Gal(ℚ(ζ_N)/ℚ) ≃ (ℤ/N)ˣ` on `ℂ`. -/
def galRep (χ : DirichletCharacter ℂ N) : Representation ℂ Gal(Kc N/ℚ) ℂ where
  toFun g := (χ ((IsCyclotomicExtension.Rat.galEquivZMod N (Kc N) g : (ZMod N)ˣ) : ZMod N)) • LinearMap.id
  map_one' := by
    ext
    simp
  map_mul' g h := by
    ext
    simp only [map_mul, Units.val_mul, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul]
    ring

/-- `galRep N χ g` is multiplication by `χ(galEquivZMod g)`. -/
theorem galRep_apply (χ : DirichletCharacter ℂ N) (g : Gal(Kc N/ℚ)) (x : ℂ) :
    galRep N χ g x = χ ((IsCyclotomicExtension.Rat.galEquivZMod N (Kc N) g : (ZMod N)ˣ) : ZMod N) * x := rfl

omit [NeZero N] in
/-- At a place `w` of `ℚ(ζ_N)` over a prime `v` of `𝓞 ℚ`, with an arithmetic Frobenius `g` at `w` over `𝓞 ℚ`: the
residue prime of `w` is `N(v)`, and `g x ≡ x^{N(v)} mod w` for all `x`. -/
theorem frob_data (v : RH.OpenAIERH.FinitePrime ℚ) (w : RH.OpenAIERH.FinitePrime (Kc N))
    (hw : w.asIdeal.LiesOver v.asIdeal) (g : Gal(Kc N/ℚ)) (hg : IsArithFrobAt (𝓞 ℚ) g w.asIdeal) :
    (OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime w : ℕ) = Ideal.absNorm v.asIdeal ∧
      ∀ x : 𝓞 (Kc N), g • x - x ^ (OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime w : ℕ) ∈ w.asIdeal := by
  have hp := RH.OpenAIERH.absNorm_prime v
  have hover : v.asIdeal = w.asIdeal.under (𝓞 ℚ) := hw.over
  have hmem : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 (Kc N)) ∈ w.asIdeal := by
    have h0 : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := Ideal.absNorm_mem v.asIdeal
    have h0' : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 ℚ) ∈ w.asIdeal.under (𝓞 ℚ) :=
      (congrArg (fun I => ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 ℚ) ∈ I) hover).mp h0
    have h1 : algebraMap (𝓞 ℚ) (𝓞 (Kc N)) ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 ℚ) ∈ w.asIdeal := h0'
    rwa [map_natCast] at h1
  have hres : (OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime w : ℕ) = Ideal.absNorm v.asIdeal :=
    (OAI.NumberTheory.Transcendence.Arith.FinPlace.prime_mem_iff w _ hp).1 hmem
  refine ⟨hres, fun x => ?_⟩
  have hcard : Nat.card (𝓞 ℚ ⧸ w.asIdeal.under (𝓞 ℚ)) =
      (OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime w : ℕ) := by
    rw [← hover, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, hres]
  have h := hg x
  rw [hcard, MulSemiringAction.toAlgHom_apply] at h
  exact h

/-- At a place `w` of `ℚ(ζ_N)` over a prime `(p)`, `p ∤ N`, every element of the inertia group of `w` is the identity
of `(ℤ/N)ˣ` under `galEquivZMod`: if `τ` is in the inertia group and `g` is a Frobenius, then `τ g` is a Frobenius too,
and both are `σ_p`. -/
theorem galEquivZMod_inertia (v : RH.OpenAIERH.FinitePrime ℚ) (w : RH.OpenAIERH.FinitePrime (Kc N))
    (hw : w.asIdeal.LiesOver v.asIdeal) (hv : IsUnit ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N))
    (g : Gal(Kc N/ℚ)) (hg : IsArithFrobAt (𝓞 ℚ) g w.asIdeal) (τ : Gal(Kc N/ℚ))
    (hτ : τ ∈ w.asIdeal.inertia Gal(Kc N/ℚ)) :
    IsCyclotomicExtension.Rat.galEquivZMod N (Kc N) τ = 1 := by
  obtain ⟨hres, hfrob⟩ := frob_data N v w hw g hg
  have hcop : (OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime w : ℕ).Coprime N := by
    rw [hres]
    exact (ZMod.isUnit_iff_coprime _ _).1 hv
  have hτg : ∀ x : 𝓞 (Kc N),
      (τ * g) • x - x ^ (OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime w : ℕ) ∈ w.asIdeal := by
    intro x
    have h1 : τ • (g • x) - g • x ∈ w.asIdeal := (AddSubgroup.mem_inertia.1 hτ) (g • x)
    have h2 := hfrob x
    have h3 := add_mem h1 h2
    rw [mul_smul]
    convert h3 using 1
    ring
  have e1 := RH.OpenAIERH.Join.galEquivZMod_eq_of_frob N _ hcop w rfl g hfrob
  have e2 := RH.OpenAIERH.Join.galEquivZMod_eq_of_frob N _ hcop w rfl (τ * g) hτg
  rw [map_mul, e1] at e2
  exact mul_eq_right.1 e2

/-- At a place over `p ∤ N` the inertia invariants of `galRep N χ` are all of `ℂ`. -/
theorem inertiaInvariants_galRep_eq_top (χ : DirichletCharacter ℂ N) (v : RH.OpenAIERH.FinitePrime ℚ)
    (w : RH.OpenAIERH.FinitePrime (Kc N)) (hw : w.asIdeal.LiesOver v.asIdeal)
    (hv : IsUnit ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N)) (g : Gal(Kc N/ℚ))
    (hg : IsArithFrobAt (𝓞 ℚ) g w.asIdeal) :
    RH.OpenAIERH.inertiaInvariants (galRep N χ) w = ⊤ := by
  rw [eq_top_iff]
  intro x _
  show x ∈ Representation.invariants ((galRep N χ).comp (w.asIdeal.inertia Gal(Kc N/ℚ)).subtype)
  rw [Representation.mem_invariants]
  rintro ⟨τ, hτ⟩
  show galRep N χ τ x = x
  rw [galRep_apply, galEquivZMod_inertia N v w hw hv g hg τ hτ, Units.val_one, map_one, one_mul]

/-- The determinant of `1 − z · galRep(g)` on the inertia invariants, when these are all of `ℂ`, is `1 − z χ(g)`. -/
theorem det_galRep_restrict (χ : DirichletCharacter ℂ N) (w : RH.OpenAIERH.FinitePrime (Kc N))
    (htop : RH.OpenAIERH.inertiaInvariants (galRep N χ) w = ⊤) (g : Gal(Kc N/ℚ))
    (h : ∀ x ∈ RH.OpenAIERH.inertiaInvariants (galRep N χ) w,
      galRep N χ g x ∈ RH.OpenAIERH.inertiaInvariants (galRep N χ) w) (z : ℂ) :
    LinearMap.det (1 - z • (galRep N χ g).restrict h) =
      1 - z * χ ((IsCyclotomicExtension.Rat.galEquivZMod N (Kc N) g : (ZMod N)ˣ) : ZMod N) := by
  set c := χ ((IsCyclotomicExtension.Rat.galEquivZMod N (Kc N) g : (ZMod N)ˣ) : ZMod N) with hc
  have hA : 1 - z • (galRep N χ g).restrict h =
      (1 - z * c) • (1 : Module.End ℂ (RH.OpenAIERH.inertiaInvariants (galRep N χ) w)) := by
    ext x
    simp only [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply, Submodule.coe_sub,
      Submodule.coe_smul, LinearMap.coe_restrict_apply, galRep_apply, smul_eq_mul]
    ring
  have hfin : Module.finrank ℂ (RH.OpenAIERH.inertiaInvariants (galRep N χ) w) = 1 := by
    rw [htop, finrank_top, Module.finrank_self]
  rw [hA, LinearMap.det_smul, map_one, mul_one, hfin, pow_one]

/-- **OpenAI's Artin Euler factors of `galRep N χ` are Dirichlet's.** For every Artin Euler denominator `D` of
`galRep N χ` (OpenAI's `HasArtinEulerFactors`) and every prime `v = (p)` of `𝓞 ℚ` with `p` prime to `N`,
`D v s = 1 − χ(p) p^{−s}`. On the proof path: it carries OpenAI's Artin corollary at `ℚ(ζ_N)/ℚ` to Mathlib's
`L(χ, s)`. -/
theorem artinEulerFactor_galRep (χ : DirichletCharacter ℂ N) {D : RH.OpenAIERH.FinitePrime ℚ → ℂ → ℂ}
    (hD : RH.OpenAIERH.HasArtinEulerFactors (galRep N χ) D) (v : RH.OpenAIERH.FinitePrime ℚ) (s : ℂ)
    (hv : IsUnit ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N)) :
    D v s = 1 - χ ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) := by
  obtain ⟨w, hw⟩ := hD.exists_prime v
  obtain ⟨g, hg⟩ := hD.exists_frobenius w
  obtain ⟨h, hDf⟩ := hD.formula v w hw g hg
  obtain ⟨hres, hfrob⟩ := frob_data N v w hw g hg
  have hcop : (OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime w : ℕ).Coprime N := by
    rw [hres]
    exact (ZMod.isUnit_iff_coprime _ _).1 hv
  have hgal := RH.OpenAIERH.Join.galEquivZMod_eq_of_frob N _ hcop w rfl g hfrob
  have htop := inertiaInvariants_galRep_eq_top N χ v w hw hv g hg
  rw [hDf s, det_galRep_restrict N χ w htop g h, hgal, unitOf, ZMod.coe_unitOfCoprime, hres]
  ring

end Cyclotomic

/-! ## The Artin door to `DirichletCriticalLine` -/

open scoped Classical in
/-- If `D` has the Euler denominators `1 − χ(p) p^{−w}` at the primes `(p)`, `p ∤ N`, and for every finite set `S` of
omitted primes there is an `L` with OpenAI's `IsLFunction D S L` and no zero or pole off the line in the strip, then
every zero of `L(χ, s)` with `0 < Re s < 1` has `Re s = ½`. On the proof path: it is the step the Artin door
`dirichletCriticalLine_of_artinCriticalStrip` applies to the Euler denominators of `galRep N χ`. -/
theorem zero_re_of_eulerFactors {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (D : RH.OpenAIERH.FinitePrime ℚ → ℂ → ℂ)
    (hD : ∀ (v : RH.OpenAIERH.FinitePrime ℚ) (w : ℂ), IsUnit ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N) →
      D v w = 1 - χ ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-w))
    (hL : ∀ S, ∃ L, RH.OpenAIERH.IsLFunction D S L ∧ RH.OpenAIERH.RegularOffCriticalLine L)
    (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) (hz : DirichletCharacter.LFunction χ s = 0) : s.re = 1 / 2 := by
  by_contra hne
  have hfin : {v : RH.OpenAIERH.FinitePrime ℚ | Ideal.absNorm v.asIdeal ∣ N}.Finite := by
    have := (N.divisors.finite_toSet).preimage (f := fun v : RH.OpenAIERH.FinitePrime ℚ => Ideal.absNorm v.asIdeal)
      (fun v _ w _ hvw => RH.OpenAIERH.primeEquiv.injective (Subtype.ext hvw))
    refine this.subset fun v hv => ?_
    simpa [Nat.mem_divisors, NeZero.ne N] using hv
  obtain ⟨L, hLf, hreg⟩ := hL hfin.toFinset
  have hfac : ∀ w : ℂ, (fun v => if v ∈ hfin.toFinset then 1 else (D v w)⁻¹) =
      (fun p : Nat.Primes => (1 - χ p * (p : ℂ) ^ (-w))⁻¹) ∘ RH.OpenAIERH.primeEquiv := by
    intro w; funext v
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Function.comp_apply]
    show _ = (1 - χ ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N) * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-w))⁻¹
    by_cases hv : Ideal.absNorm v.asIdeal ∣ N
    · rw [if_pos hv, MulChar.map_nonunit χ ?_, zero_mul, sub_zero, inv_one]
      rw [ZMod.isUnit_iff_coprime, Nat.Prime.coprime_iff_not_dvd (RH.OpenAIERH.absNorm_prime v)]
      exact fun h => h hv
    · have hu : IsUnit ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N) := by
        rw [ZMod.isUnit_iff_coprime, Nat.Prime.coprime_iff_not_dvd (RH.OpenAIERH.absNorm_prime v)]; exact hv
      rw [if_neg hv, hD v w hu]
  have heq : ∀ w : ℂ, 1 < w.re → L w = DirichletCharacter.LFunction χ w := by
    intro w hw
    have h1 := hLf.euler w hw
    rw [hfac w, RH.OpenAIERH.primeEquiv.hasProd_iff] at h1
    rw [h1.unique (DirichletCharacter.LSeries_eulerProduct_hasProd χ hw),
      DirichletCharacter.LFunction_eq_LSeries χ hw]
  have hs1 : s ≠ 1 := fun e => by rw [e] at h1; norm_num at h1
  have hLχ : ∀ z : ℂ, z ≠ 1 → AnalyticAt ℂ (DirichletCharacter.LFunction χ) z := fun z hz =>
    DifferentiableOn.analyticAt (fun w hw => (DirichletCharacter.differentiableAt_LFunction χ w
      (Or.inl hw)).differentiableWithinAt) (isOpen_compl_singleton.mem_nhds hz)
  have hmer : MeromorphicOn (L - DirichletCharacter.LFunction χ) ({1}ᶜ : Set ℂ) := fun z hz =>
    (hLf.nf.meromorphicOn z (Set.mem_univ z)).sub (hLχ z hz).meromorphicAt
  have htop2 : meromorphicOrderAt (L - DirichletCharacter.LFunction χ) 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))] with w hw
    simp [heq w hw]
  have htops : meromorphicOrderAt (L - DirichletCharacter.LFunction χ) s = ⊤ := by
    by_contra hne'
    exact hmer.meromorphicOrderAt_ne_top_of_isPreconnected
      (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected hs1
      (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num) hne' htop2
  have hev : L =ᶠ[𝓝[≠] s] DirichletCharacter.LFunction χ := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 htops] with w hw
    exact sub_eq_zero.1 hw
  obtain ⟨hLa, hLne⟩ := hreg s h0 h1 hne
  have hLs : L s = DirichletCharacter.LFunction χ s :=
    tendsto_nhds_unique ((hLa.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
      ((hLχ s hs1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  exact hLne (hLs.trans hz)

/-- **The Artin door.** OpenAI's `ArtinCriticalStrip`, applied to `galRep N χ` over `ℚ(ζ_N)/ℚ`, gives
`DirichletCriticalLine`: the Artin Euler factors are Mathlib's (`artinEulerFactor_galRep`), so the Artin `L`-function
omitting the primes dividing `N` is `L(χ, ·)` on `ℂ ∖ {1}`. It uses no Hecke character and not `HeckeOfDirichlet`. -/
theorem dirichletCriticalLine_of_artinCriticalStrip (hA : RH.OpenAIERH.ArtinCriticalStrip) :
    RH.OpenAIERH.DirichletCriticalLine := by
  intro N _ χ s h0 h1 hz
  obtain ⟨D, hD, hL⟩ := hA ℚ (Kc N) ℂ (galRep N χ)
  exact zero_re_of_eulerFactors χ D (fun v w hu => artinEulerFactor_galRep N χ hD v w hu) hL s h0 h1 hz

/-- **`DirichletCriticalLine` through OpenAI's Artin `L`-functions**: `dedekindZeta_criticalLine` gives
`ArtinCriticalStrip` (`artinCriticalStrip_of_criticalLine`), and the Artin door gives the strip zeros of every Dirichlet
`L`-function on `Re s = ½`. -/
theorem dirichletCriticalLine_artin : RH.OpenAIERH.DirichletCriticalLine :=
  dirichletCriticalLine_of_artinCriticalStrip
    (RH.OpenAIERH.artinCriticalStrip_of_criticalLine RH.OpenAIERH.dedekindZeta_criticalLine)

/-- The GRH root's statement through the Artin door: `L(χ, s) ≠ 0` for `Re s > ½`, except the pole of the trivial
character at `s = 1`. -/
theorem generalizedRH_artin :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 :=
  RH.OpenAIERH.generalizedRH_of_dirichletCriticalLine dirichletCriticalLine_artin

/-! ## Alpöge's Artin Euler factors -/

section Alpoge

variable {K F : Type} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F] [IsGalois K F]
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-- **OpenAI's Artin Euler factors are Alpöge's.** For every OpenAI Artin Euler denominator `D` of `ρ` and every prime `v`
of `𝓞 K` there is a `P` that is an Alpöge `IsEulerFactor` of `ρ` at `v` with `D v s = P(Nv^{−s})`. On the proof path: it
lets Alpöge's Artin holomorphy statement act on OpenAI's Artin `L`-functions. -/
theorem isEulerFactor_of_hasArtinEulerFactors (ρ : Representation ℂ Gal(F/K) V)
    {D : RH.OpenAIERH.FinitePrime K → ℂ → ℂ} (hD : RH.OpenAIERH.HasArtinEulerFactors ρ D)
    (v : RH.OpenAIERH.FinitePrime K) :
    ∃ P : ℂ → ℂ, Alpoge.ArtinHolomorphy.ArtinLSeries.IsEulerFactor ρ v P ∧
      ∀ s : ℂ, D v s = P ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) := by
  obtain ⟨w, hw⟩ := hD.exists_prime v
  obtain ⟨g, hg⟩ := hD.exists_frobenius w
  obtain ⟨h, hDf⟩ := hD.formula v w hw g hg
  let A : Module.End ℂ (Alpoge.ArtinHolomorphy.ArtinLSeries.inertiaInvariants ρ w.asIdeal) := (ρ g).restrict h
  refine ⟨fun z => LinearMap.det (1 - z • A),
    ⟨w.asIdeal, w.isPrime, hw.over.symm, g, fun x => ?_, A, fun x => rfl, fun z => rfl⟩, fun s => ?_⟩
  · have hx := hg x
    rwa [← hw.over, MulSemiringAction.toAlgHom_apply] at hx
  · exact hDf s

end Alpoge

/-- **Alpöge's Artin holomorphy with OpenAI's Artin corollary.** Under Alpöge's `ArtinHolomorphy.Statement`, for every
finite Galois extension `F/K` of number fields and every nontrivial irreducible `ρ` with `ρ ≠ 1`, there are OpenAI Artin
Euler denominators `D` and an entire `f` with the Euler product `∏_v (D v s)⁻¹ = f s` on `Re s > 1` and every zero of `f`
in `0 < Re s < 1` on `Re s = ½`. On the proof path: the conditional door from Alpöge's Artin statement to entire Artin
`L`-functions with all strip zeros on the line, joined to OpenAI's `ArtinCriticalStrip`. -/
theorem artinL_entire_zeros_on_line (hAC : Alpoge.ArtinHolomorphy.Statement)
    (K F : Type) [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F] [IsGalois K F]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(F/K) V)
    (hV : Nontrivial V) (hirr : ∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hne : ∃ g, ρ g ≠ 1) :
    ∃ D, RH.OpenAIERH.HasArtinEulerFactors ρ D ∧ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v => (D v s)⁻¹) (f s)) ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 → f s = 0 → s.re = 1 / 2 := by
  obtain ⟨D, hD, hL⟩ :=
    RH.OpenAIERH.artinCriticalStrip_of_criticalLine RH.OpenAIERH.dedekindZeta_criticalLine K F V ρ
  obtain ⟨L, hLf, hreg⟩ := hL ∅
  choose P hP hDP using isEulerFactor_of_hasArtinEulerFactors ρ hD
  obtain ⟨-, hext⟩ := hAC K F V ρ hV hirr hne
  obtain ⟨f, hf, hfprod⟩ := hext P hP
  have hprod : ∀ s : ℂ, 1 < s.re → HasProd (fun v => (D v s)⁻¹) (f s) := by
    intro s hs
    have hfun : (fun v => (D v s)⁻¹) = fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ :=
      funext fun v => by rw [hDP v s]
    rw [hfun]
    exact hfprod s hs
  have hfL : RH.OpenAIERH.IsLFunction D ∅ f := by
    refine ⟨fun z _ => (hf.analyticAt z).meromorphicNFAt, fun s hs => ?_, fun s hs => ?_⟩
    · simpa using hprod s hs
    · have hLs : HasProd (fun v => (D v s)⁻¹) (L s) := by simpa using hLf.euler s hs
      rw [(hprod s hs).unique hLs]
      exact hLf.ne s hs
  have hfeq : f = L := OAI.NumberTheory.ExtendedRiemannHypothesis.IsLFunction.unique hfL hLf
  refine ⟨D, hD, f, hf, hprod, fun s h0 h1 hz => ?_⟩
  by_contra hne'
  rw [hfeq] at hz
  exact (hreg s h0 h1 hne').2 hz

end RH.CyclotomicStitch.Artin
