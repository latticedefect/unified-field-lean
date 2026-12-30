import Vendor.Whole.Dec29.RHPhysics.EigenformDictionary
import Vendor.FLT.Theorems.Thm_ModularCurve_exists_basis_periodLattice_linearIndependent_real_span_eq_top
import Vendor.FLT.Theorems.Thm_ModularCurve_periodLatticeHeckeStable

/-!
# The Hecke operators on the period lattice: Galois stability, and Jacquet–Langlands without "conjugate"

Tom, 2026-12-29: "prove the Galois stability of the T_ℓ spectrum". The FLT tree proves that the period lattice `Λ ⊂ S₂(Γ₀(N))^∨` has a
`ℤ`-basis which is an `ℝ`-basis of `S₂(Γ₀(N))^∨` (`ModularCurve.exists_basis_periodLattice_linearIndependent_real_span_eq_top`) and that
the dual Hecke operators preserve it (`ModularCurve.periodLatticeHeckeStable`). So `T_ℓ` acts on a lattice of rank `2g`, and its
characteristic polynomial there, `χ_ℓ ∈ ℤ[X]`, kills `T_ℓ` on the forms.

* **`hecke_lattice_charpoly`**: `χ_ℓ` is monic in `ℤ[X]`, kills `T_ℓ` on `S₂(Γ₀(N))`, and every complex root of `χ_ℓ` is an eigenvalue of
  `T_ℓ` or the complex conjugate of one (from an eigenvector `w` of the integer matrix, `Σ wᵢ eᵢ` and `Σ w̄ᵢ eᵢ` cannot both vanish, the
  `eᵢ` being independent over `ℝ`).
* **`galois_stable_up_to_conj`**: every Galois conjugate of an eigenvalue of `T_ℓ` on `S₂(Γ₀(N))` is an eigenvalue or the complex conjugate
  of one. **`galois_stable_of_conj_closed`**: if the spectrum is closed under complex conjugation, it is Galois-stable.
* **`brandt_hecke_exact_every_level`** (no hypothesis): every cusp eigenvalue of the supersingular Hecke matrix `B(ℓ)` at prime level `p`
  **is** an eigenvalue of `T_ℓ` on `S₂(Γ₀(p))`. The Brandt eigenvalues are real (`α + ᾱ`, `frobenius_trace_every_level`), so the
  complex-conjugate alternative collapses, and "Galois conjugate" in joins 399 and 402 is not needed.
* **`brandt_adelic_exact`** (on `EigenformSource`): every such eigenvalue `μ` is `√ℓ · b(ℓ)` for a newform of level dividing `p` and
  trivial character whose completed `L`-function has every zero on `Re s = ½`.

**What it does not say.** Full Galois stability of the spectrum of `T_ℓ` on `S₂(Γ₀(N))` is reduced here to its closure under complex
conjugation; that closure (classically: `T_ℓ` is self-adjoint for the Petersson product, so its eigenvalues are real) is not proved in
the tree. It is not needed for the Brandt joins.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

namespace RH.Physics

open Polynomial
open scoped ComplexConjugate Matrix

/-! ## 1. Duals -/

/-- An endomorphism and its dual have the same eigenvalues. -/
theorem hasEigenvalue_dualMap_iff {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f : Module.End ℂ V) (μ : ℂ) : Module.End.HasEigenvalue f.dualMap μ ↔ Module.End.HasEigenvalue f μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Module.End.hasEigenvalue_iff_isRoot_charpoly]
  let b := Module.finBasis ℂ V
  rw [← LinearMap.charpoly_toMatrix f.dualMap b.dualBasis, ← LinearMap.charpoly_toMatrix f b]
  have h : LinearMap.toMatrix b.dualBasis b.dualBasis (Module.Dual.transpose (R := ℂ) f) = (LinearMap.toMatrix b b f)ᵀ :=
    LinearMap.toMatrix_transpose f
  rw [show f.dualMap = Module.Dual.transpose (R := ℂ) f from rfl, h, Matrix.charpoly_transpose]

/-- `aeval` commutes with taking duals. -/
theorem dualMap_aeval {V : Type*} [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V) (p : ℤ[X]) :
    (aeval f p).dualMap = aeval f.dualMap p := by
  have hpow : ∀ k : ℕ, (f ^ k).dualMap = f.dualMap ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero]; exact LinearMap.dualMap_id
    | succ k ih =>
      rw [pow_succ, pow_succ', Module.End.mul_eq_comp, ← LinearMap.dualMap_comp_dualMap, ih, Module.End.mul_eq_comp]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]; exact map_add (Module.Dual.transpose (R := ℂ)) _ _
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, smul_mul_assoc, one_mul, ← hpow]
    exact map_zsmul (Module.Dual.transpose (R := ℂ)) a (f ^ n)

/-! ## 2. The characteristic polynomial on the period lattice -/

/-- **`T_ℓ` on the period lattice.** There is a monic `χ ∈ ℤ[X]` (the characteristic polynomial of `T_ℓ` on the period lattice) that kills
`T_ℓ` on `S₂(Γ₀(N))` and whose every complex root is an eigenvalue of `T_ℓ` or the complex conjugate of one. -/
theorem hecke_lattice_charpoly (N : ℕ) [NeZero N] (ℓ : Nat.Primes) (hℓN : ¬ (ℓ : ℕ) ∣ N) :
    ∃ χ : ℤ[X], χ.Monic ∧
      aeval (CuspForm.heckeTLin 2 ℓ.2 hℓN : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) χ = 0 ∧
      ∀ μ : ℂ, aeval μ χ = 0 →
        Module.End.HasEigenvalue (CuspForm.heckeTLin 2 ℓ.2 hℓN : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) μ ∨
        Module.End.HasEigenvalue (CuspForm.heckeTLin 2 ℓ.2 hℓN :
          Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) (conj μ) := by
  haveI := CuspForm.finiteDimensional_Gamma0 N 2
  set f : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2) := CuspForm.heckeTLin 2 ℓ.2 hℓN with hfdef
  set T : Module.End ℂ (Module.Dual ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) :=
    ModularCurve.dualHeckeRep N (ModularCurve.heckeGen ℓ) with hTdef
  have hT : T = f.dualMap := by
    rw [hTdef, ModularCurve.dualHeckeRep_apply, ModularCurve.cuspHeckeRep_heckeGen,
      ModularCurve.cuspHeckeGen_of_not_dvd N ℓ hℓN]
  obtain ⟨n, b, hli, hsp⟩ := ModularCurve.exists_basis_periodLattice_linearIndependent_real_span_eq_top N
  have hstab : ∀ x ∈ ModularCurve.periodLattice N, (T.restrictScalars ℤ) x ∈ ModularCurve.periodLattice N :=
    fun x hx => ModularCurve.periodLatticeHeckeStable N ℓ x hx
  let TΛ : Module.End ℤ (ModularCurve.periodLattice N) := (T.restrictScalars ℤ).restrict hstab
  haveI : Module.Free ℤ (ModularCurve.periodLattice N) := Module.Free.of_basis b
  haveI : Module.Finite ℤ (ModularCurve.periodLattice N) := Module.Finite.of_basis b
  set χ := TΛ.charpoly with hχdef
  set e : Fin n → Module.Dual ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2) := fun i => (b i : _) with hedef
  -- `aeval` on the lattice is the restriction of `aeval` on the dual
  have hpowΛ : ∀ (k : ℕ) (y : ModularCurve.periodLattice N), (((TΛ ^ k) y : ModularCurve.periodLattice N) : _) = (T ^ k) (y : _) := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih => intro y; rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]; rfl
  have hres : ∀ (p : ℤ[X]) (y : ModularCurve.periodLattice N), (aeval T p) (y : _) = ((aeval TΛ p y : ModularCurve.periodLattice N) : _) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => intro y; rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hp, hq, Submodule.coe_add]
    | monomial k a =>
      intro y
      rw [aeval_monomial, aeval_monomial, Module.End.mul_apply, Module.End.mul_apply, ← hpowΛ, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply, Module.End.one_apply,
        Submodule.coe_smul_of_tower]
  -- `χ(T) = 0` on the dual, by the real span
  have hTV : aeval T χ = 0 := by
    apply LinearMap.ext
    intro x
    have hx : x ∈ Submodule.span ℝ (Set.range e) := by rw [hsp]; trivial
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [hres, LinearMap.aeval_self_charpoly]
      simp
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, hy, hz]; simp
    | smul r y _ hy => rw [LinearMap.map_smul_of_tower, hy]; simp
  refine ⟨χ, LinearMap.charpoly_monic TΛ, ?_, ?_⟩
  · -- `χ(f) = 0`, since its dual is `χ(T) = 0`
    have h1 : (aeval f χ).dualMap = 0 := by rw [dualMap_aeval, ← hT, hTV]
    apply LinearMap.ext
    intro g
    rw [LinearMap.zero_apply, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro φ
    have h2 := congrArg (fun F => F φ g) h1
    simpa [LinearMap.dualMap_apply] using h2
  · intro μ hμ
    -- an eigenvector of the integer matrix
    set A := LinearMap.toMatrix b b TΛ with hAdef
    set Ac : Matrix (Fin n) (Fin n) ℂ := A.map (Int.cast : ℤ → ℂ) with hAcdef
    have hchar : (Matrix.toLin' Ac).charpoly = χ.map (Int.castRingHom ℂ) := by
      rw [← LinearMap.charpoly_toMatrix _ (Pi.basisFun ℂ (Fin n)), LinearMap.toMatrix_eq_toMatrix',
        LinearMap.toMatrix'_toLin', hAcdef, show A.map (Int.cast : ℤ → ℂ) = A.map (Int.castRingHom ℂ) from rfl,
        Matrix.charpoly_map, hAdef, LinearMap.charpoly_toMatrix]
    have hev : Module.End.HasEigenvalue (Matrix.toLin' Ac) μ := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, hchar, IsRoot.def, eval_map, ← algebraMap_int_eq, ← aeval_def]
      exact hμ
    obtain ⟨w, hw⟩ := hev.exists_hasEigenvector
    have hAw : Ac *ᵥ w = μ • w := by rw [← Matrix.toLin'_apply]; exact hw.apply_eq_smul
    have hw0 : w ≠ 0 := hw.2
    -- `T` on the lattice basis
    have hTe : ∀ i, T (e i) = ∑ j, ((A j i : ℤ) : ℂ) • e j := by
      intro i
      have h1 : (TΛ (b i) : _) = T (e i) := rfl
      rw [← h1, ← b.sum_repr (TΛ (b i)), Submodule.coe_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Submodule.coe_smul_of_tower, hAdef, LinearMap.toMatrix_apply, Int.cast_smul_eq_zsmul]
    have hcomb : ∀ c : Fin n → ℂ, T (∑ i, c i • e i) = ∑ j, (∑ i, ((A j i : ℤ) : ℂ) * c i) • e j := by
      intro c
      rw [map_sum]
      simp_rw [map_smul, hTe, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm]
    have hAw' : ∀ j, ∑ i, ((A j i : ℤ) : ℂ) * w i = μ * w j := by
      intro j
      have := congrFun hAw j
      simpa [Matrix.mulVec, dotProduct, hAcdef] using this
    set x := ∑ i, w i • e i with hxdef
    set y := ∑ i, conj (w i) • e i with hydef
    have hTx : T x = μ • x := by
      rw [hxdef, hcomb]
      simp_rw [hAw', Finset.smul_sum, smul_smul]
    have hTy : T y = conj μ • y := by
      rw [hydef, hcomb]
      have hc : ∀ j, ∑ i, ((A j i : ℤ) : ℂ) * conj (w i) = conj μ * conj (w j) := by
        intro j
        have h3 := congrArg conj (hAw' j)
        simpa [map_sum, map_mul] using h3
      simp_rw [hc, Finset.smul_sum, smul_smul]
    -- they cannot both vanish
    have hboth : x ≠ 0 ∨ y ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      obtain ⟨hx0, hy0⟩ := hcon
      have hre : ∑ i, (2 * (w i).re) • e i = 0 := by
        have h4 : x + y = 0 := by rw [hx0, hy0, add_zero]
        rw [hxdef, hydef, ← Finset.sum_add_distrib] at h4
        simp_rw [← add_smul, Complex.add_conj] at h4
        calc ∑ i, (2 * (w i).re) • e i = ∑ i, ((2 : ℂ) * ((w i).re : ℂ)) • e i :=
              Finset.sum_congr rfl fun i _ => by rw [← Complex.coe_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
          _ = 0 := by simpa using h4
      have him : ∑ i, (2 * (w i).im) • e i = 0 := by
        have h4 : x - y = 0 := by rw [hx0, hy0, sub_zero]
        rw [hxdef, hydef, ← Finset.sum_sub_distrib] at h4
        simp_rw [← sub_smul, Complex.sub_conj, mul_comm _ Complex.I, ← smul_smul] at h4
        rw [← Finset.smul_sum] at h4
        have h5 := (smul_eq_zero.1 h4).resolve_left Complex.I_ne_zero
        calc ∑ i, (2 * (w i).im) • e i = ∑ i, ((2 : ℂ) * ((w i).im : ℂ)) • e i :=
              Finset.sum_congr rfl fun i _ => by rw [← Complex.coe_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
          _ = 0 := by simpa using h5
      have hr := Fintype.linearIndependent_iff.1 hli _ hre
      have hi := Fintype.linearIndependent_iff.1 hli _ him
      apply hw0
      funext i
      apply Complex.ext
      · have := hr i; simp only [Pi.zero_apply, Complex.zero_re]; linarith
      · have := hi i; simp only [Pi.zero_apply, Complex.zero_im]; linarith
    rcases hboth with hx | hy
    · left
      rw [← hasEigenvalue_dualMap_iff, ← hT]
      exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hTx, hx⟩
    · right
      rw [← hasEigenvalue_dualMap_iff, ← hT]
      exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hTy, hy⟩

/-! ## 3. Galois stability -/

/-- **Galois stability up to complex conjugation.** Every Galois conjugate `μ` (same minimal polynomial over `ℚ`) of an eigenvalue `λ`
of `T_ℓ` on `S₂(Γ₀(N))` is an eigenvalue or the complex conjugate of one. -/
theorem galois_stable_up_to_conj (N : ℕ) [NeZero N] (ℓ : Nat.Primes) (hℓN : ¬ (ℓ : ℕ) ∣ N) {lam μ : ℂ}
    (hlam : Module.End.HasEigenvalue (CuspForm.heckeTLin 2 ℓ.2 hℓN :
      Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) lam)
    (hμ : minpoly ℚ μ = minpoly ℚ lam) :
    Module.End.HasEigenvalue (CuspForm.heckeTLin 2 ℓ.2 hℓN : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) μ ∨
      Module.End.HasEigenvalue (CuspForm.heckeTLin 2 ℓ.2 hℓN :
        Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) (conj μ) := by
  obtain ⟨χ, hmon, hχ, hroot⟩ := hecke_lattice_charpoly N ℓ hℓN
  apply hroot
  -- `λ` is a root of `χ`
  obtain ⟨v, hv⟩ := hlam.exists_hasEigenvector
  have h1 := Module.End.aeval_apply_of_hasEigenvector (p := χ.map (Int.castRingHom ℂ)) hv
  rw [show aeval (CuspForm.heckeTLin 2 ℓ.2 hℓN : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2))
      (χ.map (Int.castRingHom ℂ)) = 0 by rw [← algebraMap_int_eq, aeval_map_algebraMap]; exact hχ,
    LinearMap.zero_apply] at h1
  have hlamχ : aeval lam χ = 0 := by
    have h2 := (smul_eq_zero.1 h1.symm).resolve_right hv.2
    rwa [eval_map, ← algebraMap_int_eq, ← aeval_def] at h2
  -- so is `μ`
  have hdvd : minpoly ℚ lam ∣ χ.map (Int.castRingHom ℚ) := by
    apply minpoly.dvd
    rw [← algebraMap_int_eq, aeval_map_algebraMap]; exact hlamχ
  obtain ⟨q, hq⟩ := hdvd
  have h3 : aeval μ (χ.map (Int.castRingHom ℚ)) = 0 := by
    rw [hq, map_mul, ← hμ, minpoly.aeval, zero_mul]
  rwa [← algebraMap_int_eq, aeval_map_algebraMap] at h3

/-- **Galois stability, given closure under complex conjugation.** If the spectrum of `T_ℓ` on `S₂(Γ₀(N))` is closed under complex
conjugation, every Galois conjugate of an eigenvalue is an eigenvalue. -/
theorem galois_stable_of_conj_closed (N : ℕ) [NeZero N] (ℓ : Nat.Primes) (hℓN : ¬ (ℓ : ℕ) ∣ N)
    (hconj : ∀ lam, Module.End.HasEigenvalue (CuspForm.heckeTLin 2 ℓ.2 hℓN :
      Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) lam →
      Module.End.HasEigenvalue (CuspForm.heckeTLin 2 ℓ.2 hℓN :
        Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) (conj lam))
    {lam μ : ℂ}
    (hlam : Module.End.HasEigenvalue (CuspForm.heckeTLin 2 ℓ.2 hℓN :
      Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) lam)
    (hμ : minpoly ℚ μ = minpoly ℚ lam) :
    Module.End.HasEigenvalue (CuspForm.heckeTLin 2 ℓ.2 hℓN : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) μ := by
  rcases galois_stable_up_to_conj N ℓ hℓN hlam hμ with h | h
  · exact h
  · simpa using hconj _ h

/-! ## 4. Jacquet–Langlands for the Brandt step, exactly -/

open ModularCurve CerednikDrinfeld in
open RHIntake.FLTInputs in
/-- **Every integer relation of `T_ℓ` on the forms holds for the Brandt step**, with the toric part of `J₀(p)` and its companions as
hypotheses: if `R ∈ ℤ[X]` kills `T_ℓ` on `S₂(Γ₀(p))`, then `R` kills the supersingular Hecke matrix `B(ℓ)` on every vector of sum zero. -/
theorem brandt_kill_flt
    (hToric : ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC)
    (hComm : ModularCurve_heckeOperatorsCommuteBar)
    (hAlgCl : ValuationSubring_isAlgClosed_residueField_of_isAlgClosed.{0})
    (hKr : ModularCurve_kroneckerCongruence)
    (hα : ModularCurve_heckeAlphaCIntegral_unconditional.{0})
    (hβ : ModularCurve_heckeBetaCIntegral_unconditional.{0})
    (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : ¬ (ℓ : ℕ) ∣ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (R : ℤ[X])
    (hR : aeval (CuspForm.heckeTLin 2 ℓ.2 hℓp : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 p) 2)) R = 0) :
    ∀ D : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℤ, ∑ i, D i = 0 →
      aeval (ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc) R *ᵥ D = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hℓ : (ℓ : ℕ).Prime := ℓ.2
  have hne : (ℓ : ℕ) ≠ p := fun h => hℓp (h ▸ dvd_refl _)
  have : CharP (IsLocalRing.ResidueField A) p := ValuationSubring.charP_residueField_of_liesOverPrime_def hp hA
  have : IsAlgClosed (IsLocalRing.ResidueField A) := hAlgCl A
  obtain ⟨r, hr1, hr⟩ := Nat.exists_infinite_primes (p + ℓ + 1)
  have : Fact r.Prime := ⟨hr⟩
  have hrp : r ≠ p := by omega
  have hlegs : ∀ (m : ℕ) [NeZero m], (heckeAlphaC (IsLocalRing.ResidueField A) 1 m).toRingHom.IsIntegral ∧
      (heckeBetaC (IsLocalRing.ResidueField A) 1 m).toRingHom.IsIntegral :=
    fun m _ => ⟨hα (IsLocalRing.ResidueField A) 1 m, hβ (IsLocalRing.ResidueField A) 1 m⟩
  obtain ⟨data⟩ := ModularCurve.nonempty_modularPolynomialData p
  have hKr' := hKr p data
  let := heckeModuleBar p
  obtain ⟨n, hcol, ε, hε, hn⟩ := hToric p 1 p (one_mul p).symm hp.not_dvd_one A hA data hKr' hlegs
  set B : Matrix ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) ℤ :=
    ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc with hBdef
  have hfam : ssHeckeFamilyC p (IsLocalRing.ResidueField A) 1 data hKr' hlegs ℓ = B := by
    simp only [ssHeckeFamilyC]
    rw [if_neg hne]
  let Bx := heckeCharacterAction (ssHeckeFamilyC p (IsLocalRing.ResidueField A) 1 data hKr' hlegs ℓ).transpose
    (hcol ℓ)
  have hBx : ∀ x, (Bx x : _ → ℤ) = B *ᵥ (x : _ → ℤ) := by
    intro x
    funext j
    rw [heckeCharacterAction_coe, heckeDivisorAction_apply, hfam]
    simp only [Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  let T : JZero p →+ JZero p := (heckeOperatorBar p ℓ).toAddMonoidHom
  let Tor := toricMonodromyPart (J := JZero p) p (A.inertiaSubgroupIn ℚ)
  let ι : Tor →+ JZero p := Tor.subtype.toAddMonoidHom
  have hι : Function.Injective ι := Subtype.val_injective
  let Tℓ : Tor →+ Tor := DistribSMul.toAddMonoidHom Tor (heckeGen ℓ)
  have hTℓ : ∀ y, ι (Tℓ y) = T (ι y) := fun y =>
    heckeModuleBar_heckeGen_smul (hComm p) ℓ (y : JZero p)
  have hε' : ∀ y x, ε (Tℓ y) x = ε y (Bx x) := fun y x => hε ℓ y x
  have hG : ∀ m : ℕ, ∃ ζ : (IsLocalRing.ResidueField A)ˣ, IsPrimitiveRoot ζ (r ^ m) := by
    intro m
    have : NeZero ((r : ℕ) : IsLocalRing.ResidueField A) :=
      ⟨(CharP.cast_eq_zero_iff (IsLocalRing.ResidueField A) p r).not.mpr
        fun h => hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (IsLocalRing.ResidueField A) (r ^ m)
    exact ⟨(hζ.isUnit (pow_pos hr.pos m).ne').unit, IsPrimitiveRoot.coe_units_iff.mp hζ⟩
  have hRJ : aeval (heckeOperatorBar p ℓ) R = 0 := heckeOperatorBar_aeval_eq_zero p ℓ hℓp R hR
  have hRt : ∀ (m : ℕ) (z : JZero p), (r ^ m) • z = 0 → aeval T.toIntLinearMap R z = 0 := by
    intro m z _
    show aeval (heckeOperatorBar p ℓ) R z = 0
    rw [hRJ]; rfl
  have hX := RHIntake.BrandtRamanujan.aeval_eq_zero_on_lattice_vendored R r hr.two_le T hRt ι hι Tℓ hTℓ hG ε Bx hε'
  intro D hD
  have h := RH.FLTRamanujan.Levels.coe_aeval_lattice_vendored B Bx hBx R ⟨D, mem_characterLattice.mpr hD⟩
  rw [hX] at h
  exact h.symm

open ModularCurve in
/-- **Every integer relation of `T_ℓ` on the forms holds for the Brandt step, at every prime level, with no hypothesis.** -/
theorem brandt_kill_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : ¬ (ℓ : ℕ) ∣ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (R : ℤ[X])
    (hR : aeval (CuspForm.heckeTLin 2 ℓ.2 hℓp : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 p) 2)) R = 0) :
    ∀ D : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℤ, ∑ i, D i = 0 →
      aeval (ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc) R *ᵥ D = 0 :=
  brandt_kill_flt
    RH.FltInputs.modularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC
    RH.FltInputs.modularCurve_heckeOperatorsCommuteBar
    RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed
    RH.KroneckerVanishing.modularCurve_kroneckerCongruence
    RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional
    RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional
    p hp A hA ℓ hℓp hαc hβc R hR

open ModularCurve in
/-- **Jacquet–Langlands for the Brandt step, exactly, at every prime level** (no hypothesis): for every prime `p` and prime `ℓ ∤ p`, every
eigenvalue `μ` of the supersingular Hecke matrix `B(ℓ)` on a vector of sum zero is an eigenvalue of `T_ℓ` on `S₂(Γ₀(p))`. -/
theorem brandt_hecke_exact_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : ¬ (ℓ : ℕ) ∣ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (v : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℂ) (μ : ℂ) (hv : v ≠ 0) (hsum : ∑ i, v i = 0)
    (hev : ((ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc).map (Int.cast : ℤ → ℂ)) *ᵥ v = μ • v) :
    Module.End.HasEigenvalue (CuspForm.heckeTLin 2 ℓ.2 hℓp :
      Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 p) 2)) μ := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨χ, -, hχ, hroot⟩ := hecke_lattice_charpoly p ℓ hℓp
  have hkill := brandt_kill_every_level p hp A hA ℓ hℓp hαc hβc χ hχ
  have hμ : aeval μ χ = 0 := eigen_root_of_kill _ χ hkill v hv hsum μ hev
  -- the Brandt eigenvalues are real: `μ = α + ᾱ`
  have hne : (ℓ : ℕ) ≠ p := fun h => hℓp (h ▸ dvd_refl _)
  obtain ⟨A', σ, r, P, h1, h2, h3, h4, h5, h6, htr⟩ := frobenius_trace_every_level p hp A hA ℓ hne hαc hβc
  obtain ⟨α, hα1, hα2, hαμ⟩ := htr v μ hv hsum hev
  have hreal : conj μ = μ := by rw [hαμ, map_add, Complex.conj_conj, add_comm]
  rcases hroot μ hμ with h | h
  · exact h
  · rwa [hreal] at h

open ModularCurve in
/-- **The adelic lift from the Brandt step, exactly** (on constantterm/gln's `EigenformSource`): for every prime `p`, every prime `ℓ ∤ p`
and every eigenvalue `μ` of the supersingular Hecke matrix `B(ℓ)` on a vector of sum zero, there is a normalised newform `g` of level
`M ∣ p` and trivial character with eigenvalues `b`, `b(ℓ) = μ/√ℓ`, whose completed `L`-function has its Euler product over every prime,
Gamma factors, conductor and functional equation, and every zero on `Re s = ½`. -/
theorem brandt_adelic_exact (hE : RH.GLnWaves.EigenformSource)
    (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : ¬ (ℓ : ℕ) ∣ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (v : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℂ) (μ : ℂ) (hv : v ≠ 0) (hsum : ∑ i, v i = 0)
    (hev : ((ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc).map (Int.cast : ℤ → ℂ)) *ᵥ v = μ • v) :
    ∃ (M : ℕ) (g : UpperHalfPlane → ℂ) (b : ℕ → ℂ) (e : ℕ) (η : ℂ) (Λ : ℂ → ℂ),
      M ∣ p ∧ RH.GLnWaves.Normal (.hol 1) (1 : DirichletCharacter ℂ M) g b e η ∧ b ℓ = μ / (√((ℓ : ℕ) : ℝ) : ℂ) ∧
      RH.GLnWaves.Complete (RH.GLnWaves.roots (1 : DirichletCharacter ℂ M) b) (RH.GLnWaves.Kind.shifts e 1 (.hol 1)) M
        (RH.GLnWaves.sign (.hol 1) e η) Λ ∧
      (∀ s, Λ s = 0 → s.re = 1 / 2) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hμ := brandt_hecke_exact_every_level p hp A hA ℓ hℓp hαc hβc v μ hv hsum hev
  obtain ⟨f, a, -, hf, haℓ⟩ := isEigenform_of_eigenvalue p ℓ hℓp μ hμ
  obtain ⟨M, g, b, e, η, Λ, hM, hN, hba, hΛ, hz, -, -⟩ := adelic_lift hE hf
  exact ⟨M, g, b, e, η, Λ, hM, hN, by rw [hba ℓ ℓ.2 hℓp, haℓ], hΛ, hz⟩

end RH.Physics
