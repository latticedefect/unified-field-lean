import Vendor.Whole.Dec27.GLnPolarized.AlpogeBridge
import Development.AutomorphicSpectrum.Proofs.BlockDecomposition.HasSatakeOfIsSatVecGL
import Development.AbelianVarietyTheory.Proofs.InertiaEigenvalues.SatakeParameterSphericalProductSpehQuotients
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.IsPolarizedTwistAbsPow
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.ExistsFixedOfMemISup
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.ExistsIsLocCompAndIsLocLoc
import Development.AbelianVarietyTheory.Proofs.IwasawaDecomposition.WeilDeligneParamMonodromyEqZeroIff
import Development.AbelianVarietyTheory.PublishedTheorems.AutomorphicForms₂.LocalLanglandsGL
import Development.AbelianVarietyTheory.PublishedTheorems.GaloisCohomology₂.StrongMultiplicityOne
import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.DifferentiableAtChart
import Development.AbelianVarietyTheory.Definitions.AutomorphicMembership.IsSemisimpleOfISupEigenspace
import Development.AbelianVarietyTheory.Definitions.TwistedInnerProducts.IsUnitarisableOfCharIff
import Development.AbelianVarietyTheory.Definitions.NonGaloisDescent.IsCuspidalIffCompositions

/-!
# Frobenius at unramified places from the published local Langlands correspondence

Tom, 2026-12-27: "yes port frob_of_props_alt", "is there a cleaner local landands", "like we have the compact there is a
clened up version no?", "do it".

Alpöge's `UpperTheory.Gal.SV.frob_of_props_alt` gives his `FrobEig` (the Frobenius polynomials of `r` at `w` are those of the
Satake parameters) from `PropsB`, his literature bundle `Hypotheses'` and the Satake parameters. Its proof goes through his
own construction of a local Langlands correspondence (`UpperTheory.Zero.LLC.recTExists`: `artEx`, `cuspEx`, `junkEx`, class
field theory, Bernstein–Zelevinsky) and his principal-series theory (`unlFull`, `sphUnl`, `plainIff`, `gdOf`): 31,718 modules.
His tree also states the published correspondence, `GlobalTheory.Published.LocalLanglandsGL` (Harris–Taylor 2001,
Henniart 2000): at each place a unique `rc` with the laws `IsRec`, among them `sat` (a representation with Satake
parameters `α` goes to `⊕ unr(α_i⁻¹)`) and `sph`. With it the unramified step is one law, as in his own
`GlobalTheory.RealGal.satFrob_of_litN` (`IwahoriSphericalTransfer/RecAlgNormDiag.lean`) for totally real fields.

* §1 copies his definitions `LocIsotypic`, `LocCompC`, `SatLoc` (`AutomorphicForms/LocIsotypic.lean`) and his proofs of
  `LocCompC` (`TemperedLocalComponents/LocCompC.lean`, from `AutomorphicFormsFiniteGL` alone, the one field of his bundle it
  reads) and `SatLoc` (`TemperedLocalComponents/SatLoc.lean`, which uses no hypothesis), word for word.
* §2 copies `sat_equiv`, `hasSatake_of` (`RankTwoPatching/UnrAtOfIsoTwist.lean`) and `val_inv_eq` (`RecAlgNormDiag.lean`);
  `rec_diag` is his with the published law `sat` and `Laws.nu_eq` in place of his `extraV`; `frobEig_of_isRec` is his
  `frob_of` with an `IsRec` correspondence in place of `recTExists`.
* §3 is the join. `tor_diag`, `mono0_diag`: a diagonal Weil–Deligne representation has abelian image and no monodromy, which
  is what `PropsB.away`'s `AwayB.tor` asks before it identifies `r` with the correspondence; so `frobEig_of_props` needs no
  `gdOf`. `frobEig_of_published`: `PropsB` with `LocalLanglandsGL`, `DepthZeroTypeInertia` (through his
  `isRecT_of_isRec`) and `AutomorphicFormsFiniteGL` gives `FrobEig` at every place prime to `l` where `π` has Satake
  parameters. `isPure_of_published` feeds it to `RH.GLnPolarized.Alpoge.isPure_of_props`.

The three inputs are statements of published theorems in his files, compiled here (`Ports/AlpogeRow0b`, now 3,650 files, 213
of them for `hasSatake_of_isSatVecGL` and the Satake-vector lemmas: `intake/raw/plans_2026-12-27/row0b_port/NOTES.md`).
-/

set_option autoImplicit false
-- Alpöge's lakefile option (`lean_lib «AlpogeRow0b»`), which his copied proofs were elaborated with.
set_option maxSynthPendingDepth 3

noncomputable section

/-! ## 1. Local components and their Satake parameters (Alpöge, copied) -/

namespace RH.GLnPolarized.AlpogeLLC

/- grh-compact (imported through `AlpogeBridge`, `Join.lean`) makes `Classical.decEq` an instance at priority 101
(`Ports/GrhCompact/Lib/General/LinearAlgebra/Base.lean:69`); Alpöge's definitions were elaborated with `instDecidableEqFin`. -/
attribute [local instance high] instDecidableEqFin

section LocIsotypicDefs

open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal
  Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.LocGL
  GlobalTheory.GalOfCusp

attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

variable {F : Type} [Field F] [NumberField F]

/-- Alpöge's `UpperTheory.V.Af.LocIsotypic`, word for word. -/
def LocIsotypic {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin n) (Af F)) V)
    (w : HeightOneSpectrum (𝓞 F)) (σ : SmIrr (GL (Fin n) (w.adicCompletion F))) : Prop :=
  Nontrivial V ∧ ⨆ f : {f : σ.V →ₗ[ℂ] V // ∀ g v, f (σ.ρ g v) = ρ (locGL F n w g) (f v)}, LinearMap.range f.1 = ⊤

/-- Alpöge's `UpperTheory.V.Af.LocCompC`, word for word. -/
def LocCompC : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (n : ℕ) (π : CuspSub E n) (w : HeightOneSpectrum (𝓞 E)),
    (∃ σ, π.IsLocComp w σ) ∧ ∀ σ, π.IsLocComp w σ → LocIsotypic π.finPart w σ

/-- Alpöge's `UpperTheory.V.Af.SatLoc`, word for word. -/
def SatLoc : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (w : HeightOneSpectrum (𝓞 F)) (σ : SmIrr (GL (Fin n) (w.adicCompletion F))),
    (UpperTheory.V.Af.HasFixed σ.ρ (GlobalTheory.LFun.KGL w n) → ∃ B, GlobalTheory.LFun.HasSatGL w σ.ρ B) ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin n) (Af F)) V), LocIsotypic ρ w σ →
      ∀ B, GlobalTheory.LFun.HasSatGL w (ρ.comp (locGL F n w)) B ↔ GlobalTheory.LFun.HasSatGL w σ.ρ B

end LocIsotypicDefs

section LocCompProof

open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep Matrix

section

variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

private theorem iso_comm (σ : Representation ℂ G W) (ρ : Representation ℂ G V) (T : Module.End ℂ V)
    (hT : ∀ g x, T (ρ g x) = ρ g (T x)) {x : V}
    (hx : x ∈ ⨆ f : {f : W →ₗ[ℂ] V // ∀ g v, f (σ g v) = ρ g (f v)}, LinearMap.range f.1) :
    T x ∈ ⨆ f : {f : W →ₗ[ℂ] V // ∀ g v, f (σ g v) = ρ g (f v)}, LinearMap.range f.1 := by
  refine Submodule.mem_comap.1 ((iSup_le (fun f => ?_) : _ ≤ Submodule.comap T _) hx)
  rintro _ ⟨v, rfl⟩
  exact Submodule.mem_iSup_of_mem ⟨T ∘ₗ f.1, fun g v => by simp only [LinearMap.comp_apply, f.2, hT]⟩ ⟨v, rfl⟩

private theorem iso_act (σ : Representation ℂ G W) (ρ : Representation ℂ G V) (g : G) {x : V}
    (hx : x ∈ ⨆ f : {f : W →ₗ[ℂ] V // ∀ g v, f (σ g v) = ρ g (f v)}, LinearMap.range f.1) :
    ρ g x ∈ ⨆ f : {f : W →ₗ[ℂ] V // ∀ g v, f (σ g v) = ρ g (f v)}, LinearMap.range f.1 := by
  refine Submodule.mem_comap.1 ((iSup_le (fun f => ?_) : _ ≤ Submodule.comap (ρ g) _) hx)
  rintro _ ⟨v, rfl⟩
  exact Submodule.mem_iSup_of_mem f ⟨σ g v, f.2 g v⟩

end

/-- Alpöge's `UpperTheory.V.Af.locCompC`, word for word, with his bundle `Hypotheses₂` narrowed to the one field it reads,
`P.litN.aut.fin : AutomorphicFormsFiniteGL`. -/
theorem locCompC (hfin : GlobalTheory.Published.AutomorphicFormsFiniteGL) : LocCompC := by
  intro E _ _ _ a π w
  refine ⟨(LocEx.exists_isLocComp hfin E a π w).imp fun _ h => h.1, fun σ hσ => ?_⟩
  refine ⟨Submodule.nontrivial_iff_ne_bot.2 π.ne_bot, ?_⟩
  obtain ⟨f, h0, hf⟩ := hσ
  change ⨆ f : {f : σ.V →ₗ[ℂ] π.V // ∀ g v, f (σ.ρ g v) = π.locRep w g (f v)}, LinearMap.range f.1 = ⊤
  have hi := Submodule.map_injective_of_injective π.V.injective_subtype
  have hop : ∀ (o : Op E a) (x : π.V),
      x ∈ (⨆ f : {f : σ.V →ₗ[ℂ] π.V // ∀ g v, f (σ.ρ g v) = π.locRep w g (f v)}, LinearMap.range f.1) →
      π.op o x ∈ ⨆ f : {f : σ.V →ₗ[ℂ] π.V // ∀ g v, f (σ.ρ g v) = π.locRep w g (f v)}, LinearMap.range f.1 := by
    intro o x hx
    cases o with
    | fin k =>
      have h1 := iso_act σ.ρ (π.locRep w) (GeneralLinearGroup.map (pLoc E w) k) (iso_comm σ.ρ (π.locRep w)
        (π.finPart ((locGL E a w (GeneralLinearGroup.map (pLoc E w) k))⁻¹ * k)) (fun g' y => by
        simp only [CuspSub.locRep, MonoidHom.comp_apply]
        rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
          LocUniq.comm_locGL w (LocEx.map_pLoc_inv_mul w k)]) hx)
      have e : π.locRep w (GeneralLinearGroup.map (pLoc E w) k)
          (π.finPart ((locGL E a w (GeneralLinearGroup.map (pLoc E w) k))⁻¹ * k) x) = π.op (.fin k) x := by
        rw [CuspSub.locRep, MonoidHom.comp_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
        rfl
      rwa [e] at h1
    | cpt k =>
      refine iso_comm _ _ _ (fun g y => Subtype.ext ?_) hx
      change (rt E a (infGL E a (Unitary.toUnits k)) * rt E a (finGL E a (locGL E a w g))) y.1 =
        (rt E a (finGL E a (locGL E a w g)) * rt E a (infGL E a (Unitary.toUnits k))) y.1
      rw [← map_mul, ← map_mul, infGL_comm]
    | lie X =>
      refine iso_comm _ _ _ (fun g y => Subtype.ext ?_) hx
      exact LinearMap.congr_fun (lie_rt_fin X (locGL E a w g)) y.1
  rcases π.irred (Submodule.map π.V.subtype _) (Submodule.map_subtype_le _ _) (by
    rintro o _ ⟨x, hx, rfl⟩
    exact ⟨_, hop o x hx, rfl⟩) with h1 | h1
  · have h2 := hi (h1.trans (Submodule.map_bot _).symm)
    exact absurd (LinearMap.range_eq_bot.1 (le_bot_iff.1 (h2 ▸ le_iSup
      (fun f : {f : σ.V →ₗ[ℂ] π.V // ∀ g v, f (σ.ρ g v) = π.locRep w g (f v)} => LinearMap.range f.1) ⟨f, hf⟩))) h0
  · exact hi (h1.trans (Submodule.map_subtype_top _).symm)

end LocCompProof

section SatLocProof

open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.LFun GlobalTheory.PRep

/-- Alpöge's `UpperTheory.V.Af.satLoc`, word for word; his statement takes `Hypotheses₂` and his proof ignores it. -/
theorem satLoc : SatLoc := by
  intro F _ _ n w σ
  have hex : GlobalTheory.LGrp.IsSpherical σ.ρ (KGL w n) → ∃ B, HasSatGL w σ.ρ B :=
    GlobalTheory.SatInd.exists_hasSatGL_of_isIrreducible σ.smooth σ.irred
  refine ⟨fun ⟨v, h0, hv⟩ => hex ((Submodule.ne_bot_iff _).2 ⟨v, GlobalTheory.LGrp.mem_fixed.2 hv, h0⟩), ?_⟩
  intro V _ _ ρ ⟨hV, htop⟩ B
  have up : ∀ B, HasSatGL w σ.ρ B → HasSatGL w (ρ.comp (locGL F n w)) B := by
    intro B h
    constructor
    · obtain ⟨f, h0⟩ : ∃ f : {f : σ.V →ₗ[ℂ] V // ∀ g v, f (σ.ρ g v) = ρ (locGL F n w g) (f v)}, f.1 ≠ 0 := by
        by_contra hc
        push Not at hc
        refine top_ne_bot (htop.symm.trans (eq_bot_iff.2 (iSup_le fun f => ?_)))
        rw [hc f, LinearMap.range_zero]
      obtain ⟨x, hx⟩ := h.exists_vec
      have hi : LinearMap.ker f.1 = ⊥ := ((isIrreducible_iff σ.ρ).1 σ.irred).2 _ (fun g v hv => by
        rw [LinearMap.mem_ker] at hv ⊢
        rw [f.2, hv, map_zero]) |>.resolve_right fun e => h0 (LinearMap.ker_eq_top.1 e)
      have h1 := hx.map (ρ' := ρ.comp (locGL F n w)) f.1 f.2
        ((map_ne_zero_iff f.1 (LinearMap.ker_eq_bot.1 hi)).2 hx.1)
      exact (Submodule.ne_bot_iff _).2 ⟨_, h1.2.1, h1.1⟩
    · intro x hx h0
      exact GlobalTheory.HeightCounting.Blocks.isSatVecGL_of_mem_iSup (ρ := ρ.comp (locGL F n w)) σ.irred h
        (fun f : {f : σ.V →ₗ[ℂ] V // ∀ g v, f (σ.ρ g v) = ρ (locGL F n w g) (f v)} => f.1) (fun f => f.2)
        (htop ▸ Submodule.mem_top) hx h0
  refine ⟨fun h => ?_, up B⟩
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 h.1
  obtain ⟨y, hy0, hy⟩ := LocSph.exists_fixed_of_mem_iSup (ρ.comp (locGL F n w)) σ.ρ σ.irred
    (fun f : {f : σ.V →ₗ[ℂ] V // ∀ g v, f (σ.ρ g v) = ρ (locGL F n w g) (f v)} => f.1) (fun f => f.2)
    (KGL w n : Set _) x hx0 (fun k hk => GlobalTheory.LGrp.mem_fixed.1 hx k hk) (htop ▸ Submodule.mem_top)
  obtain ⟨B', hB'⟩ := hex ((Submodule.ne_bot_iff _).2 ⟨y, GlobalTheory.LGrp.mem_fixed.2 hy, hy0⟩)
  exact (up B' hB').unique h ▸ hB'

end SatLocProof

/-! ## 2. The Frobenius at an unramified place, from a correspondence with the published laws -/

section Frob

open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.GalOfCusp

attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

/- grh-compact has `IsPlaceOver` at the root; Alpöge's is `Formalism.ConjugateSelfDual.IsPlaceOver` (the same definition). -/
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : Formalism.ConjugateSelfDual.IsPlaceOver A w}

/-- Alpöge's `UpperTheory.Gal.SV.sat_equiv` (private there), word for word. -/
private theorem sat_equiv {n : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V} {σ : Representation ℂ (GL (Fin n) (w.adicCompletion E)) W}
    {α : Fin n → ℂˣ} (φ : π.Equiv σ) (h : HasSatake π α) : HasSatake σ α := by
  refine ⟨GlobalTheory.Parabolic.isIrreducible_of_equiv φ h.1, ?_,
    (IsSubquotient.of_surjective φ.toIntertwiningMap φ.toLinearEquiv.surjective).trans h.2.2⟩
  obtain ⟨v, hv, h0⟩ := (Submodule.ne_bot_iff _).1 h.2.1
  refine (Submodule.ne_bot_iff _).2 ⟨φ v, fun g => ?_, fun e => h0 (φ.toLinearEquiv.injective (by simpa using e))⟩
  have e : φ (π g v) = σ g (φ v) := φ.toIntertwiningMap.isIntertwining _ _ g v
  rw [← e, hv g, map_smul]

/-- Alpöge's `UpperTheory.Gal.SV.hasSatake_of`, word for word: a Satake vector gives Satake parameters. -/
theorem hasSatake_of {n : ℕ} (σ : SmIrr (GL (Fin n) (w.adicCompletion E))) {B : Multiset ℂˣ}
    (hB : GlobalTheory.LFun.HasSatGL w σ.ρ B) :
    ∃ α : Fin n → ℂˣ, B = Finset.univ.val.map α ∧ HasSatake σ.ρ α := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep B
  have hl : l.length = n := by simpa using hB.card
  subst hl
  have e : (Quot.mk _ l : Multiset ℂˣ) = Finset.univ.val.map l.get := by
    rw [Fin.univ_val_map, List.ofFn_get]; rfl
  obtain ⟨x, hx⟩ := hB.exists_vec
  exact ⟨l.get, e, GlobalTheory.CompanionTheory.SatComp.hasSatake_of_isSatVecGL ⟨σ.smooth, σ.irred⟩ _ (e ▸ hx)⟩

/-- Alpöge's `GlobalTheory.SatFrobLit.val_inv_eq`, word for word. -/
theorem val_inv_eq (n : ℕ) (a : ℂˣ) :
    (((a⁻¹ * qPow w ((1 - (n : ℝ)) / 2) : ℂˣ) : ℂ)) ^ (-1 : ℤ) =
      ((((normV w : ℕ) : ℝ) ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * (a : ℂ) := by
  rw [Complex.ofReal_cpow (Nat.cast_nonneg _), zpow_neg_one, Units.val_mul, mul_inv, Units.val_inv_eq_inv_val, inv_inv,
    coe_qPow, ← Complex.cpow_neg, mul_comm]
  congr 2
  push_cast
  ring

/-- Alpöge's `UpperTheory.Gal.SV.rec_diag`, with the published law `sat` and `Laws.nu_eq` of an `IsRec` correspondence in
place of his `extraV`: the parameter of the unitarily normalized `σ` is diagonal, its entries the inverse Satake parameters
times `q^{(1-n)/2}`. -/
theorem rec_diag {rc : IrrGL (w.adicCompletion E) → WD h} (H : IsRec h rc) {n : ℕ}
    (σ : SmIrr (GL (Fin n) (w.adicCompletion E))) (B : Multiset ℂˣ) (hB : GlobalTheory.LFun.HasSatGL w σ.ρ B) :
    ∃ α : Fin n → ℂˣ, B = Finset.univ.val.map α ∧
      rc (algNorm σ) = WD.mk (WDRep.diag h fun i => (α i)⁻¹ * qPow w ((1 - (n : ℝ)) / 2)) := by
  obtain ⟨α, e0, hα⟩ := hasSatake_of σ hB
  obtain ⟨a, ha, ε, -, L⟩ := H
  have q := IrrGL.equivOf σ.ρ σ.smooth σ.irred
  have e : rc (IrrGL.of σ.ρ σ.smooth σ.irred) = WD.mk (WDRep.diag h fun i => (α i)⁻¹) :=
    L.sat (IrrGL.of σ.ρ σ.smooth σ.irred) α (sat_equiv q hα)
  refine ⟨α, e0, ?_⟩
  rw [algNorm, L.nu_eq, e, WD.lpTw_mk]
  refine WD.sound ⟨.refl _ _, fun g v => funext fun i => ?_, fun v => rfl⟩
  simp [mul_zpow, mul_comm, mul_left_comm, mul_assoc]

/-- Alpöge's `UpperTheory.Gal.SV.frob_of`, word for word, with a correspondence with the published laws (`IsRec`) at each
place over `w` in place of his `recTExists`. -/
theorem frobEig_of_isRec {l : ℕ} [Fact l.Prime] {ι : Qbar l ≃+* ℂ} {n : ℕ} {r : G E Ω →* GL (Fin n) (Qbar l)}
    (hl : ((l : ℕ) : 𝓞 E) ∉ w.asIdeal) (σ : SmIrr (GL (Fin n) (w.adicCompletion E))) {B : Multiset ℂˣ}
    (hB : GlobalTheory.LFun.HasSatGL w σ.ρ B)
    (hrc : ∀ (A : ValuationSubring Ω) (h : Formalism.ConjugateSelfDual.IsPlaceOver A w),
      ∃ rc : IrrGL (w.adicCompletion E) → WD h, IsRec h rc)
    (H : ∀ (A : ValuationSubring Ω) (h : Formalism.ConjugateSelfDual.IsPlaceOver A w) (rc : IrrGL (w.adicCompletion E) → WD h), IsRec h rc →
      IsWDOf ι r (rc (algNorm σ))) : UpperTheory.V.Af.FrobEig ι r w (UpperTheory.V.Af.algSat n (normV w) B) := by
  intro A h
  obtain ⟨rc, hrec⟩ := hrc A h
  obtain ⟨α, rfl, e⟩ := rec_diag hrec σ B hB
  have hx := H A h rc hrec
  have hw := (hx.wdOf_eq hl).trans e
  obtain ⟨t, ht, φ, hφ, N, a, hN, -⟩ := hx
  refine ⟨(hN.unr_wdOf_iff hl ht ι).1 (by rw [hw, WD.unr_mk]; exact WDRep.unr_diag _), fun s hs => ?_⟩
  have hd : deg (⟨s, mem_Weil_of_isFrob h hs⟩ : Weil h) = 1 := deg_eq_one_iff.2 hs
  have := hN.charPol_wdOf hl ht ι (⟨s, mem_Weil_of_isFrob h hs⟩ : Weil h)⁻¹
  rw [hw, WD.charPol_mk, WDRep.diag_ρ, charpoly_diagEnd, deg_inv, hd] at this
  refine this.symm.trans ?_
  simp only [val_inv_eq, UpperTheory.V.Af.algSat, Multiset.map_map, Multiset.pure_def, Multiset.bind_def,
    Multiset.bind_singleton]
  rfl

/-- A diagonal Weil–Deligne representation has abelian image: every commutator has degree `0`, so acts trivially. -/
theorem tor_diag {n : ℕ} (c : Fin n → ℂˣ) : UpperTheory.GalStar.Tor (WD.mk (WDRep.diag h c)) := by
  intro s t
  unfold LocalGlobalAboveLAlt.Triv
  rw [WD.charPol_mk, WDRep.diag_ρ, charpoly_diagEnd, WD.lpDim_mk]
  simp only [commutatorElement_def, deg_mul, deg_inv]
  simp [Finset.prod_const]

/-- A diagonal Weil–Deligne representation has no monodromy. -/
theorem mono0_diag {n : ℕ} (c : Fin n → ℂˣ) : (WD.mk (WDRep.diag h c)).mono0 := by
  rw [WD.monodromyZero_ofWeilDeligneRepClass_iff]
  rfl

end Frob

/-! ## 3. The join: `PropsB` and the published correspondence give `FrobEig`, hence `IsPure` -/

section Join

open NumberField IsDedekindDomain Filter Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL
open RH.GLnPolarized.Alpoge

attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

variable {K Ω : Type} [Field K] [NumberField K] [IsCMField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {l : ℕ} [Fact l.Prime] {n : ℕ} {ι : Qbar l ≃+* ℂ} {R : G K Ω →* GL (Fin n) (Qbar l)} {π : CuspSub K n}
  {wt : ℤ} {HT : (K →+* Qbar l) → Multiset ℤ}

/-- **`FrobEig` from a local component.** For `r` with `PropsB`, a place `w` prime to `l` and a local component `σ` of `π`
at `w` with Satake parameters `B`, the published correspondence (`LocalLanglandsGL`, made `IsRecT` by his
`isRecT_of_isRec` from `DepthZeroTypeInertia`) gives his `FrobEig` with `algSat B`. `PropsB.away` identifies `r` at `w` with
the correspondence once the latter has abelian image and no monodromy, which `sat` makes diagonal. -/
theorem frobEig_of_props (hL : GlobalTheory.Published.LocalLanglandsGL)
    (hD : GlobalTheory.Published.DepthZeroTypeInertia) (H : UpperTheory.GalStar.PropsB recT π ι R wt HT)
    (w : HeightOneSpectrum (𝓞 K)) (hw : ((l : ℕ) : 𝓞 K) ∉ w.asIdeal) (σ : SmIrr (GL (Fin n) (w.adicCompletion K)))
    (hσ : π.IsLocComp w σ) (B : Multiset ℂˣ) (hB : GlobalTheory.LFun.HasSatGL w σ.ρ B) :
    UpperTheory.V.Af.FrobEig ι R w (UpperTheory.V.Af.algSat n (normV w) B) := by
  refine frobEig_of_isRec hw σ hB (fun A h => (hL.1 K Ω A w h).exists) fun A h rc hrc => ?_
  obtain ⟨α, -, e⟩ := rec_diag hrc σ B hB
  have hT : UpperTheory.Zero.LLC.IsRecT h rc := UpperTheory.Zero.LLC.isRecT_of_isRec hD hrc
  rw [← (H.away w hw A h rc hT σ hσ).tor (e ▸ tor_diag _) (e ▸ mono0_diag _)]
  exact isWDOf_wdOf (h := h) hw ι (Units.continuous_val.comp H.cont)

/-- **`FrobEig` from the global Satake parameters.** For `r` with `PropsB` and `π` with Satake parameters `B` at a place `w`
prime to `l`, the published correspondence gives `FrobEig ι r w (algSat B)`: Alpöge's `frob_of_props_alt`, with his
`Hypotheses'` replaced by the three published statements it needs. -/
theorem frobEig_of_published (hL : GlobalTheory.Published.LocalLanglandsGL)
    (hD : GlobalTheory.Published.DepthZeroTypeInertia) (hfin : GlobalTheory.Published.AutomorphicFormsFiniteGL)
    (H : UpperTheory.GalStar.PropsB recT π ι R wt HT) (w : HeightOneSpectrum (𝓞 K))
    (hw : ((l : ℕ) : 𝓞 K) ∉ w.asIdeal) (B : Multiset ℂˣ) (hB : (CG.mk π).HasSat w B) :
    UpperTheory.V.Af.FrobEig ι R w (UpperTheory.V.Af.algSat n (normV w) B) := by
  obtain ⟨⟨σ, hσ⟩, hi⟩ := locCompC hfin K n π w
  exact frobEig_of_props hL hD H w hw σ hσ B (((satLoc K n w σ).2 _ π.finPart (hi σ hσ) B).1 hB)

omit [IsCMField K] in
/-- All but finitely many places of `K` are prime to `l`. -/
theorem eventually_not_mem : ∀ᶠ w : HeightOneSpectrum (𝓞 K) in cofinite, ((l : ℕ) : 𝓞 K) ∉ w.asIdeal := by
  have hl : ((l : ℕ) : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  refine Filter.eventually_cofinite.2 ((Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.2 hl)).subset fun v hv => ?_)
  exact Ideal.dvd_span_singleton.2 (not_not.1 hv)

end Join

/-! ## 4. OpenAI's purity for Alpöge's representations, with `FrobEig` proved -/

section Pure

open NumberField IsDedekindDomain Filter Polynomial Neutral.B1 Formalism.L2.Host Formalism.BasicNotions
  Formalism.BasicNotions.Loc Formalism.MainNotions.N
open Formalism.ConjugateSelfDual (G Qbar normV)
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands
  GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open OAI.NumberTheory.BirchSwinnertonDyer OAI.NumberTheory.BirchSwinnertonDyer.BSD
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace
open RH.GLnPolarized.Alpoge

variable {K : Type} [Field K] [NumberField K] [IsCMField K] [Places K] {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {n : ℕ}

/-- **The bridge with `FrobEig` proved.** `RH.GLnPolarized.Alpoge.isPure_of_props` took Alpöge's `FrobEig` at almost every
place as a hypothesis; here it is proved from the published correspondence. An `r` with `PropsB` for `π` has contragredient
pure of weight `w` in OpenAI's sense once, at almost every place, `π` has Satake parameters `B` whose normalized roots
`algSat B` are pure, integral and with power sums in `E'`, and the traces of `r` lie in a finite extension of `ℚ_ℓ`. -/
theorem isPure_of_published (hL : GlobalTheory.Published.LocalLanglandsGL)
    (hD : GlobalTheory.Published.DepthZeroTypeInertia) (hfin : GlobalTheory.Published.AutomorphicFormsFiniteGL)
    {π : CuspSub K n} {wt : ℤ} {HT : (K →+* Qbar ℓ) → Multiset ℤ} (ι : Qbar ℓ ≃+* ℂ)
    (r : G K (AlgebraicClosure K) →* Matrix.GeneralLinearGroup (Fin n) (Qbar ℓ))
    (H : UpperTheory.GalStar.PropsB recT π ι r wt HT)
    (hι : ∀ x : ℚ_[ℓ], algebraMap ℚ_[ℓ] ℂ x = ι (algebraMap ℚ_[ℓ] (Qbar ℓ) x))
    (L : Submodule ℚ_[ℓ] (Qbar ℓ)) [FiniteDimensional ℚ_[ℓ] L]
    (hLtr : ∀ g, (r g : Matrix (Fin n) (Fin n) (Qbar ℓ)).trace ∈ L)
    (E' : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E'] (w : ℕ)
    (hsat : ∀ᶠ p : HeightOneSpectrum (𝓞 K) in cofinite, ∃ B : Multiset ℂˣ, (CG.mk π).HasSat p B ∧
      RootsPure (normV p) w (UpperTheory.V.Af.algSat n (normV p) B) ∧
      RootsIntegral (UpperTheory.V.Af.algSat n (normV p) B) ∧ RootsIn E' (UpperTheory.V.Af.algSat n (normV p) B)) :
    IsPure (standard K) ℓ E' w (realization ι r) :=
  isPure_of_props ι r H hι L hLtr E' w ((hsat.and eventually_not_mem).mono fun p ⟨⟨B, hB, h1, h2, h3⟩, hp⟩ =>
    ⟨_, frobEig_of_published hL hD hfin H p hp B hB, h1, h2, h3⟩)

/-- **`Row0b`, read in OpenAI's terms, with `FrobEig` proved.** For every regular algebraic polarized cuspidal `π` over a
CM field, `Row0b` gives `r` with `PropsB`, and with the published correspondence its contragredient is pure in OpenAI's
sense once the normalized Satake roots of `π` are pure, integral and in one number field at almost every place. -/
theorem row0b_isPure_published (hRow : row0bStatement) (hL : GlobalTheory.Published.LocalLanglandsGL)
    (hD : GlobalTheory.Published.DepthZeroTypeInertia) (hfin : GlobalTheory.Published.AutomorphicFormsFiniteGL)
    (a : ℕ) (ha : 1 ≤ a) (π : CuspSub K a) (χ : HChar (maximalRealSubfield K)) (hreg : (CG.mk π).IsRegAlg)
    (hpol : GlobalTheory.ContraPair.PolarizedPair π χ) (ι : Qbar ℓ ≃+* ℂ)
    (hι : ∀ x : ℚ_[ℓ], algebraMap ℚ_[ℓ] ℂ x = ι (algebraMap ℚ_[ℓ] (Qbar ℓ) x)) :
    ∃ (r : G K (AlgebraicClosure K) →* Matrix.GeneralLinearGroup (Fin a) (Qbar ℓ)) (wt : ℤ)
      (HT : (K →+* Qbar ℓ) → Multiset ℤ), UpperTheory.GalStar.PropsB recT π ι r wt HT ∧
      ∀ (L : Submodule ℚ_[ℓ] (Qbar ℓ)), FiniteDimensional ℚ_[ℓ] L →
        (∀ g, (r g : Matrix (Fin a) (Fin a) (Qbar ℓ)).trace ∈ L) →
      ∀ (E' : IntermediateField ℚ ℂ), FiniteDimensional ℚ E' → ∀ w : ℕ,
        (∀ᶠ p : HeightOneSpectrum (𝓞 K) in cofinite, ∃ B : Multiset ℂˣ, (CG.mk π).HasSat p B ∧
          RootsPure (normV p) w (UpperTheory.V.Af.algSat a (normV p) B) ∧
          RootsIntegral (UpperTheory.V.Af.algSat a (normV p) B) ∧
          RootsIn E' (UpperTheory.V.Af.algSat a (normV p) B)) →
        IsPure (standard K) ℓ E' w (realization ι r) := by
  obtain ⟨r, wt, HT, H⟩ := hRow K (AlgebraicClosure K) ℓ ι a ha π χ hreg hpol
  exact ⟨r, wt, HT, H, fun L _ hLtr E' _ w hsat => isPure_of_published hL hD hfin ι r H hι L hLtr E' w hsat⟩

end Pure

end RH.GLnPolarized.AlpogeLLC
