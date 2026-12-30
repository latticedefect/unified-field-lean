import Vendor.Whole.Dec29.RHPhysics.BrandtHecke
import Vendor.Whole.Dec29.RHPhysics.AdelicLift
import Vendor.Whole.Dec29.GLnGalois.LevelTwo
import Vendor.FLT.Theorems.Thm_CuspForm_heckeTLin_comm

/-!
# Weight-two Hecke eigenvalues are eigenforms in constantterm/gln's sense, at every level; the adelic lift from the Brandt step

Tom, 2026-12-29: "why is this not already proven?", "Yes, do it here". The dictionary from FLT's cusp forms to constantterm/gln's
`IsEigenform` was proved at level 1 (`RH.GLnGalois.isEigenform_delta`) and level 2 (`RH.GLnGalois.isEigenform_levelTwo`, with
`exists_restrict` for `Γ₀ → Γ₁`). Here it is at every level `N`, from an eigenvalue of one Hecke operator, and joined to the Brandt step.

* `exists_common_eigenvector`: a commuting family of endomorphisms of a finite-dimensional complex space has a common eigenvector in every
  nonzero invariant subspace.
* `hecke_eq_of_heckeT`: on a weight-two form with `T_q f = c f` (FLT's `heckeT`, `q ∤ N`), gln's `hecke` acts by `c/√q`.
* **`isEigenform_of_eigenvalue`**: every eigenvalue `λ` of `T_ℓ` on `S₂(Γ₀(N))` (`ℓ ∤ N`) belongs to a form `f` that is an eigenform of
  level `N` and trivial character in constantterm/gln's sense, with `b(ℓ) = λ/√ℓ`.
* **`brandt_adelic_every_level`** (on `EigenformSource`): for every prime `p`, every prime `ℓ ∤ p`, every cusp eigenvalue `μ` of the
  supersingular Hecke matrix `B(ℓ)` is a Galois conjugate of `λ = √ℓ · b(ℓ)`, where `b` is the eigenvalue system of a newform of level
  dividing `p` and trivial character whose completed `L`-function has the four items of thesis §13.1.3 and every zero on `Re s = ½`.

**What it does not say.** `EigenformSource` (constantterm/gln) is a hypothesis. "Galois conjugate" stays: the Galois stability of the
spectrum of `T_ℓ` on `S₂(Γ₀(p))` is not proved in the tree.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

namespace RH.Physics

open Complex CongruenceSubgroup Polynomial
open UpperHalfPlane hiding I
open RH.GLnWaves (Kind IsEigenform)
open scoped MatrixGroups

/-! ## 1. A common eigenvector -/

/-- **A commuting family has a common eigenvector** in every nonzero invariant subspace of a finite-dimensional complex space. -/
theorem exists_common_eigenvector {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {ι : Type*}
    (f : ι → Module.End ℂ V) (hc : ∀ i j, Commute (f i) (f j)) :
    ∀ (n : ℕ) (W : Submodule ℂ V), Module.finrank ℂ W = n → W ≠ ⊥ → (∀ i, ∀ w ∈ W, f i w ∈ W) →
      ∃ v ∈ W, v ≠ 0 ∧ ∀ i, ∃ c : ℂ, f i v = c • v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hn hW hinv
  by_cases hs : ∀ i, ∃ c : ℂ, ∀ w ∈ W, f i w = c • w
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    exact ⟨v, hv, hv0, fun i => by obtain ⟨c, hc'⟩ := hs i; exact ⟨c, hc' v hv⟩⟩
  push_neg at hs
  obtain ⟨j, hj⟩ := hs
  haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW
  obtain ⟨c, hcg⟩ := Module.End.exists_eigenvalue ((f j).restrict (hinv j))
  obtain ⟨x, hx⟩ := hcg.exists_hasEigenvector
  have hfx : f j (x : V) = c • (x : V) := by
    have h2 := congrArg Subtype.val hx.apply_eq_smul
    simpa [LinearMap.restrict_apply] using h2
  have hx0 : (x : V) ≠ 0 := fun h => hx.2 (Subtype.ext h)
  set W' : Submodule ℂ V := W ⊓ LinearMap.ker (f j - c • 1) with hW'def
  have hmem : ∀ w : V, w ∈ W' ↔ w ∈ W ∧ f j w = c • w := by
    intro w
    simp [hW'def, sub_eq_zero]
  have hxW' : (x : V) ∈ W' := (hmem _).2 ⟨x.2, hfx⟩
  have hW'ne : W' ≠ ⊥ := fun h => hx0 (by rw [h] at hxW'; exact (Submodule.mem_bot ℂ).1 hxW')
  have hinv' : ∀ i, ∀ w ∈ W', f i w ∈ W' := by
    intro i w hw
    rw [hmem] at hw ⊢
    refine ⟨hinv i w hw.1, ?_⟩
    have h3 : f j (f i w) = f i (f j w) := by
      rw [← Module.End.mul_apply, (hc j i).eq, Module.End.mul_apply]
    rw [h3, hw.2, map_smul]
  have hlt : W' < W := by
    refine lt_of_le_of_ne inf_le_left (fun heq => ?_)
    obtain ⟨w, hw, hne⟩ := hj c
    have h4 : w ∈ W' := heq ▸ hw
    exact hne ((hmem w).1 h4).2
  have hdim : Module.finrank ℂ W' < n := hn ▸ Submodule.finrank_lt_finrank_of_lt hlt
  obtain ⟨v, hv, hv0, hvc⟩ := ih _ hdim W' rfl hW'ne hinv'
  exact ⟨v, (hmem v).1 hv |>.1, hv0, hvc⟩

/-! ## 2. gln's Hecke operator is FLT's divided by `√q` -/

/-- An element of `Γ₀(N)` has lower right entry a unit mod `N`. -/
theorem isUnit_lowerRight_level {N : ℕ} {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) : IsUnit ((γ 1 1 : ℤ) : ZMod N) := by
  have h1 : ((γ 1 0 : ℤ) : ZMod N) = 0 := CongruenceSubgroup.Gamma0_mem.1 hγ
  have h2 : (γ 0 0 : ℤ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe
    rwa [Matrix.det_fin_two] at this
  have h3 := congrArg (Int.cast : ℤ → ZMod N) h2
  push_cast at h3
  rw [h1, mul_zero, sub_zero] at h3
  exact IsUnit.of_mul_eq_one_right _ h3

/-- **gln's `hecke` is FLT's `heckeT` over `√q`**: on a weight-two form `f` with `T_q f = c f` (`q ∤ N`), gln's Hecke operator at `q`
with trivial character acts by `c/√q`. -/
theorem hecke_eq_of_heckeT {N : ℕ} {f : CuspForm (CongruenceSubgroup.Gamma0 N) 2} {p : ℕ} (hp : p.Prime) (hpN : ¬ p ∣ N) {c : ℂ}
    (h : CuspForm.heckeTLin 2 hp hpN f = c • f) :
    RH.GLnWaves.hecke (.hol 1) (1 : DirichletCharacter ℂ N) ⇑f p = (c / (√(p : ℝ) : ℂ)) • ⇑f := by
  funext z
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hu : IsUnit ((p : ℕ) : ZMod N) := (ZMod.isUnit_iff_coprime p N).2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
  have e1 : (ofComplex ((p : ℂ) * z) : ℍ) = ModularForm.heckeDiagMatrix p • z := by
    ext
    rw [ofComplex_apply_of_im_pos (by simpa using mul_pos hp0 z.im_pos), ModularForm.coe_heckeDiagMatrix_smul hp.ne_zero]
  have e2 : ∀ j : ℕ, (ofComplex (((z : ℂ) + j) / p) : ℍ) = ModularForm.heckeMatrix p j • z := fun j => by
    ext
    rw [ofComplex_apply_of_im_pos (by simpa [Complex.div_natCast_im] using div_pos z.im_pos hp0),
      ModularForm.coe_heckeMatrix_smul hp.ne_zero]
  have h1 : ModularForm.heckeT 2 p ⇑f z = c * f z := by
    have := congrArg (fun g : CuspForm (CongruenceSubgroup.Gamma0 N) 2 => g z) h
    simpa using this
  rw [ModularForm.heckeT_apply _ hp.ne_zero] at h1
  rw [RH.GLnWaves.hecke, MulChar.one_apply hu, one_mul, e1]
  simp only [e2, Kind.k, Pi.smul_apply, smul_eq_mul]
  have hk : ((1 : ℕ) : ℤ) + 1 - 1 = 1 := by norm_num
  rw [hk, zpow_one, zpow_one, show ((2 : ℤ) - 1) = 1 by norm_num, zpow_one] at *
  rw [div_mul_eq_mul_div]
  congr 1
  rw [← h1, div_eq_inv_mul]
  ring

/-! ## 3. The eigenform of an eigenvalue, at every level -/

/-- **Every weight-two Hecke eigenvalue is carried by a gln eigenform, at every level.** For `N > 0`, a prime `ℓ ∤ N` and an eigenvalue `λ`
of `T_ℓ` on `S₂(Γ₀(N))`, there are a form `f` with `T_ℓ f = λ f` and `b : ℕ → ℂ` such that `f` is an eigenform of level `N` and trivial
character in constantterm/gln's sense with eigenvalues `b`, and `b(ℓ) = λ/√ℓ`. -/
theorem isEigenform_of_eigenvalue (N : ℕ) [NeZero N] (ℓ : Nat.Primes) (hℓN : ¬ (ℓ : ℕ) ∣ N) (lam : ℂ)
    (hlam : Module.End.HasEigenvalue (CuspForm.heckeTLin 2 ℓ.2 hℓN : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) lam) :
    ∃ (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) (b : ℕ → ℂ), CuspForm.heckeTLin 2 ℓ.2 hℓN f = lam • f ∧
      IsEigenform (.hol 1) (1 : DirichletCharacter ℂ N) ⇑f b ∧ b ℓ = lam / (√((ℓ : ℕ) : ℝ) : ℂ) := by
  haveI := CuspForm.finiteDimensional_Gamma0 N 2
  -- the family of `T_q`, `q ∤ N`
  let ι := {q : Nat.Primes // ¬ (q : ℕ) ∣ N}
  let F : ι → Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2) := fun q => CuspForm.heckeTLin 2 q.1.2 q.2
  have hF : ∀ i j, Commute (F i) (F j) := fun i j => CuspForm.heckeTLin_comm 2 i.1.2 i.2 j.1.2 j.2
  set T : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2) := CuspForm.heckeTLin 2 ℓ.2 hℓN with hTdef
  set W := Module.End.eigenspace T lam with hWdef
  have hW : W ≠ ⊥ := hlam
  have hinv : ∀ i, ∀ w ∈ W, F i w ∈ W := by
    intro i w hw
    rw [Module.End.mem_eigenspace_iff] at hw ⊢
    have hcomm : T (F i w) = F i (T w) := by
      rw [← Module.End.mul_apply, (hF ⟨ℓ, hℓN⟩ i).eq, Module.End.mul_apply]
    rw [hcomm, hw, map_smul]
  obtain ⟨v, hvW, hv0, hvc⟩ := exists_common_eigenvector F hF _ W rfl hW hinv
  choose c hc using hvc
  have hTv : T v = lam • v := Module.End.mem_eigenspace_iff.1 hvW
  let b : ℕ → ℂ := fun q => if h : q.Prime ∧ ¬ q ∣ N then c ⟨⟨q, h.1⟩, h.2⟩ / (√(q : ℝ) : ℂ) else 0
  have hcℓ : c ⟨ℓ, hℓN⟩ = lam := by
    have h1 := hc ⟨ℓ, hℓN⟩
    have h2 : F ⟨ℓ, hℓN⟩ v = T v := rfl
    rw [h2, hTv] at h1
    exact (smul_left_injective ℂ hv0 h1).symm
  refine ⟨v, b, hTv, ?_, ?_⟩
  · refine
      { pos := Nat.pos_of_ne_zero (NeZero.ne N)
        form := ?_
        ne := ?_
        eigen := ?_ }
    · refine ⟨RH.GLnGalois.exists_restrict (Subgroup.map_mono (CongruenceSubgroup.Gamma1_in_Gamma0 N)) (by norm_num) v, fun γ hγ z => ?_⟩
      rw [MulChar.one_apply (isUnit_lowerRight_level hγ), one_mul]
      have h1 := SlashInvariantForm.slash_action_eqn v (Matrix.SpecialLinearGroup.mapGL ℝ γ) ⟨γ, hγ, rfl⟩
      have h2 := (ModularForm.slash_action_eq'_iff (2 : ℤ) (⇑v) γ z).mp (congrFun h1 z)
      have he : ∀ w : ℂ, w ^ (2 : ℤ) = w ^ (1 + 1) := fun w => by
        rw [show (2 : ℤ) = ((1 + 1 : ℕ) : ℤ) by norm_num, zpow_natCast]
      exact h2.trans (by rw [he])
    · intro h0
      exact hv0 (DFunLike.coe_injective (by simpa using h0))
    · intro q hq hqN
      have hbq : b q = c ⟨⟨q, hq⟩, hqN⟩ / (√(q : ℝ) : ℂ) := by
        simp only [b]; rw [dif_pos ⟨hq, hqN⟩]
      rw [hbq]
      exact hecke_eq_of_heckeT hq hqN (hc ⟨⟨q, hq⟩, hqN⟩)
  · simp only [b]
    rw [dif_pos ⟨ℓ.2, hℓN⟩]
    exact congrArg (· / (√((ℓ : ℕ) : ℝ) : ℂ)) hcℓ

/-! ## 4. The adelic lift from the Brandt step -/

open ModularCurve in
open scoped Matrix in
/-- **The adelic lift from the Brandt step, at every prime level** (on constantterm/gln's `EigenformSource`). For a prime `p`, a valuation
ring `A` of `ℚ̄` over `p`, a prime `ℓ ∤ p` and an eigenvalue `μ` of the supersingular Hecke matrix `B(ℓ)` on a vector of sum zero: there
are an eigenvalue `λ` of `T_ℓ` on `S₂(Γ₀(p))` with the same minimal polynomial over `ℚ` as `μ`, and a normalised newform `g` of level
`M ∣ p` and trivial character with eigenvalues `b`, `b(ℓ) = λ/√ℓ`, whose completed `L`-function `Λ` has its Euler product over every
prime, Gamma factors, conductor and functional equation (`Complete`), and every zero on `Re s = ½`. -/
theorem brandt_adelic_every_level (hE : RH.GLnWaves.EigenformSource)
    (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : ¬ (ℓ : ℕ) ∣ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (v : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℂ) (μ : ℂ) (hv : v ≠ 0) (hsum : ∑ i, v i = 0)
    (hev : ((ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc).map (Int.cast : ℤ → ℂ)) *ᵥ v = μ • v) :
    ∃ lam : ℂ, minpoly ℚ lam = minpoly ℚ μ ∧
      ∃ (M : ℕ) (g : ℍ → ℂ) (b : ℕ → ℂ) (e : ℕ) (η : ℂ) (Λ : ℂ → ℂ),
        M ∣ p ∧ RH.GLnWaves.Normal (.hol 1) (1 : DirichletCharacter ℂ M) g b e η ∧ b ℓ = lam / (√((ℓ : ℕ) : ℝ) : ℂ) ∧
        RH.GLnWaves.Complete (RH.GLnWaves.roots (1 : DirichletCharacter ℂ M) b) (Kind.shifts e 1 (.hol 1)) M
          (RH.GLnWaves.sign (.hol 1) e η) Λ ∧
        (∀ s, Λ s = 0 → s.re = 1 / 2) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨lam, hlam, hmin⟩ := brandt_galois_every_level p hp A hA ℓ hℓp hαc hβc v μ hv hsum hev
  obtain ⟨f, a, -, hf, haℓ⟩ := isEigenform_of_eigenvalue p ℓ hℓp lam hlam
  obtain ⟨M, g, b, e, η, Λ, hM, hN, hba, hΛ, hz, -, -⟩ := adelic_lift hE hf
  exact ⟨lam, hmin, M, g, b, e, η, Λ, hM, hN, by rw [hba ℓ ℓ.2 hℓp, haℓ], hΛ, hz⟩

end RH.Physics
