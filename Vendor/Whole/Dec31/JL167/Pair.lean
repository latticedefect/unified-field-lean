import Vendor.Whole.Dec29.RHPhysics.HeckeLattice
import Vendor.FLT.Theorems.Thm_CuspForm_heckeTLin_comm
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Jacquet–Langlands for two primes at once, at every prime level

The tree's Jacquet–Langlands for the Brandt step (`RH.Physics.brandt_kill_every_level`, `brandt_hecke_exact_every_level`) is one prime
at a time: an integer relation of `T_ℓ` on `S₂(Γ₀(p))` holds for the supersingular Hecke matrix `B(ℓ)` on vectors of sum zero. Its proof
goes through the FLT tree's `freeAlgebra_lift_heckeOperatorBar_eq_zero_of_lift_cuspForm_eq_zero`, which moves **any** relation of
the Hecke algebra (a noncommutative polynomial in all the `T_ℓ` at once) from cusp forms to `J₀(p)` mod `p`, and through the toric
part of `J₀(p)` with one pairing `ε` for all `ℓ` (`modularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC`), and
`RHIntake.BrandtRamanujan.aeval_eq_zero_on_lattice_vendored`, which is stated for any endomorphism. This file runs the same proof for
`T_q + k T_ℓ`:

* **`lattice_charpoly_of_stable`**: the proof of `RH.Physics.hecke_lattice_charpoly` for any endomorphism whose dual keeps the
  period lattice; **`lattice_charpoly_pair`**: so `T_q + k T_ℓ` has a monic integer polynomial killing it whose roots are its
  eigenvalues or their complex conjugates.
* **`brandt_kill_pair`** (no hypothesis): every `R ∈ ℤ[X]` killing `T_q + k T_ℓ` on `S₂(Γ₀(p))` kills `B(q) + k B(ℓ)` on integer
  vectors of sum zero.
* **`brandt_pair_eigen`**: on a common eigenvector `v` of sum zero, `B(q) v = c v`, `B(ℓ) v = a v`, the number `c + k a` is an
  eigenvalue of `T_q + k T_ℓ`, or the complex conjugate of one.

This is what joins the eigenvalues of different primes: one prime at a time only says that each `c` is some eigenvalue of `T_q`.

**Used by name.** `brandt_kill_flt`'s proof (copied with `T_q + k T_ℓ` for `T_ℓ`); `RH.Physics.heckeOperatorBar_aeval_eq_zero`'s use of
`ModularCurve.freeAlgebra_lift_heckeOperatorBar_eq_zero_of_lift_cuspForm_eq_zero`; `eigen_root_of_kill`; `hasEigenvalue_dualMap_iff`,
`dualMap_aeval`; `ModularCurve.periodLatticeHeckeStable`; the `RH.FltInputs` theorems `brandt_kill_every_level` discharges.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

noncomputable section

namespace RH.JL167

open Polynomial RH.Physics
open scoped ComplexConjugate Matrix

/-! ## 1. The period lattice for a combination of Hecke operators -/

/-- **An endomorphism of `S₂(Γ₀(N))` whose dual keeps the period lattice has an integer characteristic polynomial there.** The proof of
`RH.Physics.hecke_lattice_charpoly`, for any such endomorphism `f` in place of one `T_ℓ`: there is a monic `χ ∈ ℤ[X]` that kills
`f` and whose every complex root is an eigenvalue of `f` or the complex conjugate of one. -/
theorem lattice_charpoly_of_stable (N : ℕ) [NeZero N] (f : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2))
    (hstab : ∀ x ∈ ModularCurve.periodLattice N, (f.dualMap.restrictScalars ℤ) x ∈ ModularCurve.periodLattice N) :
    ∃ χ : ℤ[X], χ.Monic ∧ aeval f χ = 0 ∧
      ∀ μ : ℂ, aeval μ χ = 0 → Module.End.HasEigenvalue f μ ∨ Module.End.HasEigenvalue f (conj μ) := by
  haveI := CuspForm.finiteDimensional_Gamma0 N 2
  set T : Module.End ℂ (Module.Dual ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) := f.dualMap with hTdef
  have hT : T = f.dualMap := rfl
  obtain ⟨n, b, hli, hsp⟩ := ModularCurve.exists_basis_periodLattice_linearIndependent_real_span_eq_top N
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

theorem dualMap_heckeT (N : ℕ) [NeZero N] (ℓ : Nat.Primes) (hℓN : ¬ (ℓ : ℕ) ∣ N) :
    ModularCurve.dualHeckeRep N (ModularCurve.heckeGen ℓ) =
      (CuspForm.heckeTLin 2 ℓ.2 hℓN : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)).dualMap := by
  rw [ModularCurve.dualHeckeRep_apply, ModularCurve.cuspHeckeRep_heckeGen, ModularCurve.cuspHeckeGen_of_not_dvd N ℓ hℓN]

/-- **`T_q + k T_ℓ` on the period lattice**: a monic `χ ∈ ℤ[X]` kills it, and every complex root of `χ` is an eigenvalue of it or the
complex conjugate of one. -/
theorem lattice_charpoly_pair (N : ℕ) [NeZero N] (q ℓ : Nat.Primes) (hq : ¬ (q : ℕ) ∣ N) (hℓ : ¬ (ℓ : ℕ) ∣ N) (k : ℤ) :
    ∃ χ : ℤ[X], χ.Monic ∧
      aeval ((CuspForm.heckeTLin 2 q.2 hq + k • CuspForm.heckeTLin 2 ℓ.2 hℓ :
        Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2))) χ = 0 ∧
      ∀ μ : ℂ, aeval μ χ = 0 →
        Module.End.HasEigenvalue (CuspForm.heckeTLin 2 q.2 hq + k • CuspForm.heckeTLin 2 ℓ.2 hℓ :
          Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) μ ∨
        Module.End.HasEigenvalue (CuspForm.heckeTLin 2 q.2 hq + k • CuspForm.heckeTLin 2 ℓ.2 hℓ :
          Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) (conj μ) := by
  refine lattice_charpoly_of_stable N _ fun x hx => ?_
  have hq' := ModularCurve.periodLatticeHeckeStable N q x hx
  have hℓ' := ModularCurve.periodLatticeHeckeStable N ℓ x hx
  rw [dualMap_heckeT N q hq] at hq'
  rw [dualMap_heckeT N ℓ hℓ] at hℓ'
  have e : ((CuspForm.heckeTLin 2 q.2 hq + k • CuspForm.heckeTLin 2 ℓ.2 hℓ :
      Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)).dualMap.restrictScalars ℤ) x =
      ((CuspForm.heckeTLin 2 q.2 hq : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)).dualMap.restrictScalars ℤ) x +
        k • ((CuspForm.heckeTLin 2 ℓ.2 hℓ :
          Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)).dualMap.restrictScalars ℤ) x := by
    ext g
    simp [LinearMap.dualMap_apply]
  rw [e]
  exact Submodule.add_mem _ hq' (Submodule.smul_of_tower_mem _ k hℓ')

/-! ## 2. The Brandt step for a combination of primes -/

/-- A pairing that intertwines two pairs of maps intertwines their combinations. -/
theorem intertwine_pair {Tor L M : Type*} [AddCommGroup Tor] [AddCommGroup L] [AddCommGroup M] (ε : Tor ≃+ (L →+ M))
    (Tq Tl : Tor →+ Tor) (Bq Bl : L →ₗ[ℤ] L) (k : ℤ) (h1 : ∀ y x, ε (Tq y) x = ε y (Bq x))
    (h2 : ∀ y x, ε (Tl y) x = ε y (Bl x)) : ∀ y x, ε ((Tq + k • Tl) y) x = ε y ((Bq + k • Bl) x) := by
  intro y x
  rw [AddMonoidHom.add_apply, AddMonoidHom.coe_smul, Pi.smul_apply, map_add, map_zsmul, AddMonoidHom.add_apply,
    AddMonoidHom.coe_smul, Pi.smul_apply, h1, h2, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_zsmul]

/-- **A relation of `T_q + k T_ℓ` on the forms holds on `J₀(N)` mod `N`**: the FLT tree's transfer of Hecke-algebra relations
(`freeAlgebra_lift_heckeOperatorBar_eq_zero_of_lift_cuspForm_eq_zero`), as `RH.Physics.heckeOperatorBar_aeval_eq_zero` uses it for
one prime. -/
theorem heckeOperatorBar_pair_aeval_eq_zero (N : ℕ) [NeZero N] (q ℓ : Nat.Primes) (hq : ¬ (q : ℕ) ∣ N)
    (hℓ : ¬ (ℓ : ℕ) ∣ N) (k : ℤ) (R : ℤ[X])
    (hR : aeval (CuspForm.heckeTLin 2 q.2 hq + k • CuspForm.heckeTLin 2 ℓ.2 hℓ :
      Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) R = 0) :
    aeval (ModularCurve.heckeOperatorBar N q + k • ModularCurve.heckeOperatorBar N ℓ) R = 0 := by
  have key := ModularCurve.freeAlgebra_lift_heckeOperatorBar_eq_zero_of_lift_cuspForm_eq_zero N
    (aeval (FreeAlgebra.ι ℤ q + k • FreeAlgebra.ι ℤ ℓ) R) (by
      rw [← Polynomial.aeval_algHom_apply, map_add, map_zsmul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
        dif_neg hq, dif_neg hℓ]
      exact hR)
  rwa [← Polynomial.aeval_algHom_apply, map_add, map_zsmul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply] at key

open ModularCurve CerednikDrinfeld in
/-- **Every integer relation of `T_q + k T_ℓ` on the forms holds for `B(q) + k B(ℓ)`**, at every prime level `p`, with no hypothesis. -/
theorem brandt_kill_pair (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (q ℓ : Nat.Primes) (hqp : ¬ (q : ℕ) ∣ p) (hℓp : ¬ (ℓ : ℕ) ∣ p) [NeZero (q : ℕ)] [NeZero (ℓ : ℕ)]
    (hαq : (heckeAlphaC (IsLocalRing.ResidueField A) 1 q).toRingHom.IsIntegral)
    (hβq : (heckeBetaC (IsLocalRing.ResidueField A) 1 q).toRingHom.IsIntegral)
    (hαℓ : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβℓ : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (k : ℤ) (R : ℤ[X])
    (hR : aeval (CuspForm.heckeTLin 2 q.2 hqp + k • CuspForm.heckeTLin 2 ℓ.2 hℓp :
      Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 p) 2)) R = 0) :
    ∀ D : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℤ, ∑ i, D i = 0 →
      aeval (ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 q hαq hβq +
        k • ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαℓ hβℓ) R *ᵥ D = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hneq : (q : ℕ) ≠ p := fun h => hqp (h ▸ dvd_refl _)
  have hneℓ : (ℓ : ℕ) ≠ p := fun h => hℓp (h ▸ dvd_refl _)
  have : CharP (IsLocalRing.ResidueField A) p := ValuationSubring.charP_residueField_of_liesOverPrime_def hp hA
  have : IsAlgClosed (IsLocalRing.ResidueField A) :=
    RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed A
  obtain ⟨r, hr1, hr⟩ := Nat.exists_infinite_primes (p + 1)
  have : Fact r.Prime := ⟨hr⟩
  have hrp : r ≠ p := by omega
  have hlegs : ∀ (m : ℕ) [NeZero m], (heckeAlphaC (IsLocalRing.ResidueField A) 1 m).toRingHom.IsIntegral ∧
      (heckeBetaC (IsLocalRing.ResidueField A) 1 m).toRingHom.IsIntegral :=
    fun m _ => ⟨RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional (IsLocalRing.ResidueField A) 1 m,
      RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional (IsLocalRing.ResidueField A) 1 m⟩
  obtain ⟨data⟩ := ModularCurve.nonempty_modularPolynomialData p
  have hKr' := RH.KroneckerVanishing.modularCurve_kroneckerCongruence p data
  let := heckeModuleBar p
  obtain ⟨n, hcol, ε, hε, hn⟩ := RH.FltInputs.modularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC p 1 p
    (one_mul p).symm hp.not_dvd_one A hA data hKr' hlegs
  set Bq := ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 q hαq hβq with hBqdef
  set Bl := ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαℓ hβℓ with hBldef
  have hfamq : ssHeckeFamilyC p (IsLocalRing.ResidueField A) 1 data hKr' hlegs q = Bq := by
    simp only [ssHeckeFamilyC]; rw [if_neg hneq]
  have hfaml : ssHeckeFamilyC p (IsLocalRing.ResidueField A) 1 data hKr' hlegs ℓ = Bl := by
    simp only [ssHeckeFamilyC]; rw [if_neg hneℓ]
  let Bxq := heckeCharacterAction (ssHeckeFamilyC p (IsLocalRing.ResidueField A) 1 data hKr' hlegs q).transpose (hcol q)
  let Bxl := heckeCharacterAction (ssHeckeFamilyC p (IsLocalRing.ResidueField A) 1 data hKr' hlegs ℓ).transpose (hcol ℓ)
  have hBxq : ∀ x, (Bxq x : _ → ℤ) = Bq *ᵥ (x : _ → ℤ) := by
    intro x; funext j
    rw [heckeCharacterAction_coe, heckeDivisorAction_apply, hfamq]
    simp only [Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  have hBxl : ∀ x, (Bxl x : _ → ℤ) = Bl *ᵥ (x : _ → ℤ) := by
    intro x; funext j
    rw [heckeCharacterAction_coe, heckeDivisorAction_apply, hfaml]
    simp only [Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  let Bx : Module.End ℤ _ := Bxq + k • Bxl
  have hBx : ∀ x, (Bx x : _ → ℤ) = (Bq + k • Bl) *ᵥ (x : _ → ℤ) := by
    intro x
    simp only [Bx, LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add, Submodule.coe_smul_of_tower, hBxq, hBxl,
      Matrix.add_mulVec, Matrix.smul_mulVec]
  let T : JZero p →+ JZero p := (heckeOperatorBar p q + k • heckeOperatorBar p ℓ).toAddMonoidHom
  let Tor := toricMonodromyPart (J := JZero p) p (A.inertiaSubgroupIn ℚ)
  let ι : Tor →+ JZero p := Tor.subtype.toAddMonoidHom
  have hι : Function.Injective ι := Subtype.val_injective
  let Tq : Tor →+ Tor := DistribSMul.toAddMonoidHom Tor (heckeGen q)
  let Tl : Tor →+ Tor := DistribSMul.toAddMonoidHom Tor (heckeGen ℓ)
  let Tc : Tor →+ Tor := Tq + k • Tl
  have hTc : ∀ y, ι (Tc y) = T (ι y) := by
    intro y
    have h1 : ι (Tq y) = heckeOperatorBar p q (ι y) := heckeModuleBar_heckeGen_smul
      (RH.FltInputs.modularCurve_heckeOperatorsCommuteBar p) q (y : JZero p)
    have h2 : ι (Tl y) = heckeOperatorBar p ℓ (ι y) := heckeModuleBar_heckeGen_smul
      (RH.FltInputs.modularCurve_heckeOperatorsCommuteBar p) ℓ (y : JZero p)
    simp only [Tc, T, AddMonoidHom.add_apply, AddMonoidHom.coe_smul, Pi.smul_apply, map_add, map_zsmul, h1, h2,
      LinearMap.toAddMonoidHom_coe, LinearMap.add_apply, LinearMap.smul_apply]
  have hε' : ∀ y x, ε (Tc y) x = ε y (Bx x) := intertwine_pair ε Tq Tl Bxq Bxl k (hε q) (hε ℓ)
  have hG : ∀ m : ℕ, ∃ ζ : (IsLocalRing.ResidueField A)ˣ, IsPrimitiveRoot ζ (r ^ m) := by
    intro m
    have : NeZero ((r : ℕ) : IsLocalRing.ResidueField A) :=
      ⟨(CharP.cast_eq_zero_iff (IsLocalRing.ResidueField A) p r).not.mpr
        fun h => hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (IsLocalRing.ResidueField A) (r ^ m)
    exact ⟨(hζ.isUnit (pow_pos hr.pos m).ne').unit, IsPrimitiveRoot.coe_units_iff.mp hζ⟩
  have hRJ : aeval (heckeOperatorBar p q + k • heckeOperatorBar p ℓ) R = 0 :=
    heckeOperatorBar_pair_aeval_eq_zero p q ℓ hqp hℓp k R hR
  have hRt : ∀ (m : ℕ) (z : JZero p), (r ^ m) • z = 0 → aeval T.toIntLinearMap R z = 0 := by
    intro m z _
    show aeval (heckeOperatorBar p q + k • heckeOperatorBar p ℓ) R z = 0
    rw [hRJ]; rfl
  have hX := RHIntake.BrandtRamanujan.aeval_eq_zero_on_lattice_vendored R r hr.two_le T hRt ι hι Tc hTc hG ε Bx hε'
  intro D hD
  have h := RH.FLTRamanujan.Levels.coe_aeval_lattice_vendored (Bq + k • Bl) Bx hBx R ⟨D, mem_characterLattice.mpr hD⟩
  rw [hX] at h
  exact h.symm

open ModularCurve in
/-- **On a common eigenvector of sum zero, `c + k a` is an eigenvalue of `T_q + k T_ℓ`** (or the conjugate of one), where
`B(q) v = c v`, `B(ℓ) v = a v`. -/
theorem brandt_pair_eigen (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (q ℓ : Nat.Primes) (hqp : ¬ (q : ℕ) ∣ p) (hℓp : ¬ (ℓ : ℕ) ∣ p) [NeZero (q : ℕ)] [NeZero (ℓ : ℕ)]
    (hαq : (heckeAlphaC (IsLocalRing.ResidueField A) 1 q).toRingHom.IsIntegral)
    (hβq : (heckeBetaC (IsLocalRing.ResidueField A) 1 q).toRingHom.IsIntegral)
    (hαℓ : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβℓ : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (k : ℤ) (v : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℂ) (c a : ℂ) (hv : v ≠ 0) (hsum : ∑ i, v i = 0)
    (hq : ((ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 q hαq hβq).map (Int.cast : ℤ → ℂ)) *ᵥ v = c • v)
    (hl : ((ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαℓ hβℓ).map (Int.cast : ℤ → ℂ)) *ᵥ v = a • v) :
    Module.End.HasEigenvalue (CuspForm.heckeTLin 2 q.2 hqp + k • CuspForm.heckeTLin 2 ℓ.2 hℓp :
        Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 p) 2)) (c + k * a) ∨
      Module.End.HasEigenvalue (CuspForm.heckeTLin 2 q.2 hqp + k • CuspForm.heckeTLin 2 ℓ.2 hℓp :
        Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 p) 2)) (conj (c + k * a)) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨χ, -, hχ, hroot⟩ := lattice_charpoly_pair p q ℓ hqp hℓp k
  have hkill := brandt_kill_pair p hp A hA q ℓ hqp hℓp hαq hβq hαℓ hβℓ k χ hχ
  apply hroot
  refine eigen_root_of_kill _ χ hkill v hv hsum (c + k * a) ?_
  rw [Matrix.map_add (Int.cast : ℤ → ℂ) (fun a b => Int.cast_add a b), Matrix.add_mulVec, hq]
  have : ((k • ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαℓ hβℓ).map (Int.cast : ℤ → ℂ)) =
      (k : ℂ) • (ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαℓ hβℓ).map (Int.cast : ℤ → ℂ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  rw [this, Matrix.smul_mulVec, hl, smul_smul, ← add_smul]

end RH.JL167
