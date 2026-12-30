import Vendor.Whole.Dec29.RHPhysics.BrandtFrobenius
import Vendor.FLT.Theorems.Thm_ModularCurve_freeAlgebra_lift_heckeOperatorBar_eq_zero_of_lift_cuspForm_eq_zero
import Vendor.FLT.Theorems.Thm_CuspForm_moduleFinite_heckeAlgebra_two
import Vendor.FLT.Theorems.Thm_CuspForm_finiteDimensional_Gamma0

/-!
# The Brandt step obeys the weight-two Hecke algebra, at every prime level

Tom, 2026-12-29: "Yes, start it" (the join from the Brandt step to the weight-two forms). Thesis chapter 13 (§13.1.3) identifies the
Brandt matrix `B_q(p)` with the Hecke operator `T_q` on `S₂(Γ₀(p))` through Jacquet–Langlands, checked in Sage at `p = 167`. The
tree reaches the forms at every prime level through three theorems of the FLT tree, each proved there:

* `ModularCurve.freeAlgebra_lift_heckeOperatorBar_eq_zero_of_lift_cuspForm_eq_zero`: every relation with integer coefficients among the
  Hecke operators on `S₂(Γ₀(N))` holds among the Hecke operators on `J₀(N)` over `ℚ̄`;
* `CuspForm.moduleFinite_heckeAlgebra_two`: the Hecke algebra of weight two is a finite `ℤ`-module, so `T_ℓ` on `S₂(Γ₀(N))` has a
  minimal polynomial over `ℤ`;
* the toric part of `J₀(p)` at `p` (`ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC`, supplied by `RH.FltInputs`):
  its character lattice is the degree-zero divisors on the supersingular points, with `T_ℓ` acting as the Brandt matrix.

* **`brandt_hecke_every_level`** (no hypothesis): for every prime `p` and every prime `ℓ ∤ p`, the minimal polynomial over `ℤ` of
  `T_ℓ` on `S₂(Γ₀(p))` kills the supersingular Hecke matrix `B(ℓ)` on every degree-zero vector, and so every eigenvalue of `B(ℓ)` on a
  vector of sum zero is a root of it. `brandt_hecke_flt` is the same with the toric statement and its companions as hypotheses.
* `heckeTLin_isIntegral`, `heckeOperatorBar_aeval_eq_zero`: the two FLT steps in one-variable form.
* `eigen_root_of_kill`: a polynomial that kills an integer matrix on vectors of sum zero vanishes at each of its eigenvalues there.

**What it teaches.** The cusp sector of the Brandt step is a module over the weight-two Hecke algebra of level `p`: every integer
relation `T_ℓ` satisfies on the forms, the Brandt matrix satisfies on the supersingular lattice. Its spectrum lies in the roots of the
minimal polynomial of `T_ℓ` on `S₂(Γ₀(p))`, i.e. among the Hecke eigenvalues of the weight-two forms of level `p` and their Galois
conjugates. That is the Jacquet–Langlands inclusion, Brandt side into forms side, at every prime level, without the trace formula.

**What it does not say.** A root of the minimal polynomial over `ℤ` is a Galois conjugate of an eigenvalue of `T_ℓ`; that the spectrum
of `T_ℓ` on `S₂(Γ₀(p))` is Galois-stable (the rationality of its characteristic polynomial) is not used or proved here. The converse
inclusion, and multiplicities, are not here.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

open ModularCurve CerednikDrinfeld Polynomial
open scoped Matrix

namespace RH.Physics

/-! ## 1. The two FLT steps -/

/-- **`T_ℓ` on `S₂(Γ₀(N))` is integral over `ℤ`** (the weight-two Hecke algebra is a finite `ℤ`-module). -/
theorem heckeTLin_isIntegral (N : ℕ) [NeZero N] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) :
    IsIntegral ℤ (CuspForm.heckeTLin 2 hℓ hℓN : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) := by
  haveI := CuspForm.moduleFinite_heckeAlgebra_two N (∅ : Set ℕ)
  have h := IsIntegral.of_finite ℤ
    (CuspForm.heckeAlgebra.T (N := N) (k := 2) (S := (∅ : Set ℕ)) hℓ hℓN (Set.notMem_empty _))
  exact h.map (CuspForm.heckeAlgebra N 2 (∅ : Set ℕ)).val

/-- **A relation of `T_ℓ` on the forms holds for `T_ℓ` on `J₀(N)`**: if `R ∈ ℤ[X]` kills `T_ℓ` on `S₂(Γ₀(N))`, it kills the Hecke
operator `T_ℓ` on `J₀(N)` over `ℚ̄`. -/
theorem heckeOperatorBar_aeval_eq_zero (N : ℕ) [NeZero N] (ℓ : Nat.Primes) (hℓN : ¬ (ℓ : ℕ) ∣ N) (R : ℤ[X])
    (hR : aeval (CuspForm.heckeTLin 2 ℓ.2 hℓN : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) R = 0) :
    aeval (ModularCurve.heckeOperatorBar N ℓ) R = 0 := by
  have key := ModularCurve.freeAlgebra_lift_heckeOperatorBar_eq_zero_of_lift_cuspForm_eq_zero N
    (aeval (FreeAlgebra.ι ℤ ℓ) R) (by
      rw [← Polynomial.aeval_algHom_apply, FreeAlgebra.lift_ι_apply, dif_neg hℓN]
      exact hR)
  rwa [← Polynomial.aeval_algHom_apply, FreeAlgebra.lift_ι_apply] at key

/-- A polynomial that kills an integer matrix on integer vectors of sum zero vanishes at each eigenvalue on a complex vector of sum
zero. -/
theorem eigen_root_of_kill {S : Type*} [Fintype S] [DecidableEq S] (B : Matrix S S ℤ) (R : ℤ[X])
    (hkill : ∀ D : S → ℤ, ∑ i, D i = 0 → aeval B R *ᵥ D = 0)
    (v : S → ℂ) (hv : v ≠ 0) (hsum : ∑ i, v i = 0) (μ : ℂ) (hev : (B.map (Int.cast : ℤ → ℂ)) *ᵥ v = μ • v) :
    aeval μ R = 0 := by
  have hmap : (aeval B R).map (Int.cast : ℤ → ℂ) = aeval (B.map (Int.cast : ℤ → ℂ)) R := by
    have := Polynomial.aeval_algHom_apply ((Int.castRingHom ℂ).mapMatrix (m := S)).toIntAlgHom B R
    exact this.symm
  have h1 : aeval (B.map (Int.cast : ℤ → ℂ)) R *ᵥ v = 0 := by
    rw [← hmap]; exact kill_complex _ hkill v hsum
  rw [aeval_mulVec_eigen _ v μ hev R] at h1
  exact (smul_eq_zero.1 h1).resolve_right hv

/-! ## 2. At every prime level -/

open RHIntake.FLTInputs in
/-- **The Brandt step obeys the weight-two Hecke algebra**, with the toric part of `J₀(p)` and its companions as hypotheses. For a
prime `p`, a valuation ring `A` of `ℚ̄` over `p` and a prime `ℓ ∤ p`: the minimal polynomial over `ℤ` of `T_ℓ` on `S₂(Γ₀(p))` kills
the supersingular Hecke matrix `B(ℓ)` on every integer vector of sum zero, and vanishes at every eigenvalue of `B(ℓ)` on a complex
vector of sum zero. -/
theorem brandt_hecke_flt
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
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (∀ D : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℤ, ∑ i, D i = 0 →
      aeval (ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc)
        (minpoly ℤ (CuspForm.heckeTLin 2 ℓ.2 hℓp : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 p) 2))) *ᵥ D = 0) ∧
    ∀ (v : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℂ) (μ : ℂ), v ≠ 0 → ∑ i, v i = 0 →
      ((ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc).map (Int.cast : ℤ → ℂ)) *ᵥ v = μ • v →
      aeval μ (minpoly ℤ (CuspForm.heckeTLin 2 ℓ.2 hℓp : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 p) 2))) = 0 := by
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
  -- the minimal polynomial of `T_ℓ` on the forms kills `T_ℓ` on `J₀(p)`
  set R := minpoly ℤ (CuspForm.heckeTLin 2 ℓ.2 hℓp : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 p) 2)) with hRdef
  have hRJ : aeval (heckeOperatorBar p ℓ) R = 0 :=
    heckeOperatorBar_aeval_eq_zero p ℓ hℓp R (minpoly.aeval ℤ _)
  have hR : ∀ (m : ℕ) (z : JZero p), (r ^ m) • z = 0 → aeval T.toIntLinearMap R z = 0 := by
    intro m z _
    show aeval (heckeOperatorBar p ℓ) R z = 0
    rw [hRJ]; rfl
  have hX := RHIntake.BrandtRamanujan.aeval_eq_zero_on_lattice_vendored R r hr.two_le T hR ι hι Tℓ hTℓ hG ε Bx hε'
  have hkillB : ∀ D : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℤ, ∑ i, D i = 0 → aeval B R *ᵥ D = 0 := by
    intro D hD
    have h := RH.FLTRamanujan.Levels.coe_aeval_lattice_vendored B Bx hBx R ⟨D, mem_characterLattice.mpr hD⟩
    rw [hX] at h
    exact h.symm
  exact ⟨hkillB, fun v μ hv hsum hev => eigen_root_of_kill B R hkillB v hv hsum μ hev⟩

/-- **The Brandt step obeys the weight-two Hecke algebra, at every prime level, with no hypothesis**: `brandt_hecke_flt` with its FLT
statements supplied by `RH.FltInputs`. -/
theorem brandt_hecke_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : ¬ (ℓ : ℕ) ∣ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (∀ D : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℤ, ∑ i, D i = 0 →
      aeval (ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc)
        (minpoly ℤ (CuspForm.heckeTLin 2 ℓ.2 hℓp : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 p) 2))) *ᵥ D = 0) ∧
    ∀ (v : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℂ) (μ : ℂ), v ≠ 0 → ∑ i, v i = 0 →
      ((ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc).map (Int.cast : ℤ → ℂ)) *ᵥ v = μ • v →
      aeval μ (minpoly ℤ (CuspForm.heckeTLin 2 ℓ.2 hℓp : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 p) 2))) = 0 :=
  brandt_hecke_flt
    RH.FltInputs.modularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC
    RH.FltInputs.modularCurve_heckeOperatorsCommuteBar
    RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed
    RH.KroneckerVanishing.modularCurve_kroneckerCongruence
    RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional
    RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional
    p hp A hA ℓ hℓp hαc hβc

/-! ## 3. A root of the integer minimal polynomial is a Galois conjugate of an eigenvalue -/

/-- **A root of the minimal polynomial over `ℤ` is a Galois conjugate of an eigenvalue.** For an endomorphism `T` of a finite-dimensional
complex vector space, integral over `ℤ`, every root `μ` of `minpoly ℤ T` has the minimal polynomial over `ℚ` of some eigenvalue `λ` of
`T`. (Each irreducible factor over `ℚ` of the minimal polynomial must share a root with the spectrum: otherwise it is invertible at `T`,
and the cofactor, integral by Gauss's lemma, would kill `T` with smaller degree.) -/
theorem galois_conjugate_of_minpoly_root {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (hT : IsIntegral ℤ T) (μ : ℂ) (hμ : aeval μ (minpoly ℤ T) = 0) :
    ∃ lam : ℂ, T.HasEigenvalue lam ∧ minpoly ℚ lam = minpoly ℚ μ := by
  set m := minpoly ℤ T with hmdef
  have hm : m.Monic := minpoly.monic hT
  set mQ := m.map (algebraMap ℤ ℚ) with hmQ
  have hmQm : mQ.Monic := hm.map _
  have hμQ : aeval μ mQ = 0 := by rw [hmQ, aeval_map_algebraMap]; exact hμ
  have hμint : IsIntegral ℚ μ := ⟨mQ, hmQm, by rwa [← aeval_def]⟩
  set g := minpoly ℚ μ with hgdef
  have hg : g.Monic := minpoly.monic hμint
  obtain ⟨h, hgh⟩ := minpoly.dvd ℚ μ hμQ
  have hh : h.Monic := hg.of_mul_monic_left (hgh ▸ hmQm)
  by_contra hne
  push_neg at hne
  -- no eigenvalue is a root of `g`
  have hno : ∀ lam : ℂ, T.HasEigenvalue lam → aeval lam g ≠ 0 := by
    intro lam hl hroot
    exact hne lam hl (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hμint) hroot hg).symm
  set gC := g.map (algebraMap ℚ ℂ)
  have hunit : IsUnit (aeval T gC) := by
    rcases subsingleton_or_nontrivial V with hV | hV
    · haveI : Subsingleton (Module.End ℂ V) := inferInstance
      exact isUnit_of_subsingleton _
    · have hnon : (spectrum ℂ T).Nonempty := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ T
      have hsp := spectrum.map_polynomial_aeval_of_nonempty T gC hnon
      have h0 : (0 : ℂ) ∉ spectrum ℂ (aeval T gC) := by
        rw [hsp]
        rintro ⟨lam, hl, hl0⟩
        apply hno lam (Module.End.hasEigenvalue_iff_mem_spectrum.2 hl)
        rw [← hl0]
        simp [gC, eval_map_algebraMap]
      rw [spectrum.mem_iff, not_not, map_zero, zero_sub, IsUnit.neg_iff] at h0
      exact h0
  -- the cofactor kills `T`
  have hmC : aeval T (m.map (algebraMap ℤ ℂ)) = 0 := by rw [aeval_map_algebraMap]; exact minpoly.aeval ℤ T
  have hsplit : m.map (algebraMap ℤ ℂ) = gC * h.map (algebraMap ℚ ℂ) := by
    rw [show (algebraMap ℤ ℂ) = (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) from RingHom.ext_int _ _, ← Polynomial.map_map,
      ← hmQ, hgh, Polynomial.map_mul]
  rw [hsplit, map_mul] at hmC
  have hhC : aeval T (h.map (algebraMap ℚ ℂ)) = 0 := (hunit.mul_right_eq_zero).1 hmC
  -- Gauss: the cofactor has integer coefficients
  obtain ⟨h', hh'⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (R := ℤ) (K := ℚ) hm
    (show h ∣ m.map (algebraMap ℤ ℚ) from ⟨g, by rw [← hmQ, hgh, mul_comm]⟩)
  rw [hh.leadingCoeff, map_one, mul_one] at hh'
  have hinj : Function.Injective (algebraMap ℤ ℚ) := (algebraMap ℤ ℚ).injective_int
  have hh'm : h'.Monic := by
    rw [Polynomial.Monic, ← hinj.eq_iff, ← Polynomial.leadingCoeff_map_of_injective hinj, hh', map_one]
    exact hh
  have hT' : aeval T h' = 0 := by
    rw [← aeval_map_algebraMap ℂ, show (algebraMap ℤ ℂ) = (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) from RingHom.ext_int _ _,
      ← Polynomial.map_map, hh']
    exact hhC
  have hdeg := minpoly.min ℤ T hh'm hT'
  have hdm : m.degree = mQ.degree := (Polynomial.degree_map_eq_of_injective hinj m).symm
  have hdh : h'.degree = h.degree := by rw [← hh', Polynomial.degree_map_eq_of_injective hinj]
  have hgpos : 0 < g.degree := minpoly.degree_pos hμint
  have hsum : mQ.degree = g.degree + h.degree := by rw [hgh, Polynomial.degree_mul]
  rw [← hmdef, hdm, hsum, hdh] at hdeg
  have hhne : h ≠ 0 := hh.ne_zero
  rw [Polynomial.degree_eq_natDegree hhne, Polynomial.degree_eq_natDegree hg.ne_zero] at hdeg
  rw [Polynomial.degree_eq_natDegree hg.ne_zero] at hgpos
  norm_cast at hdeg hgpos
  omega

/-- **Every cusp eigenvalue of the Brandt step is a Galois conjugate of a weight-two Hecke eigenvalue, at every prime level** (no
hypothesis): for every prime `p`, every prime `ℓ ∤ p`, every eigenvalue `μ` of the supersingular Hecke matrix `B(ℓ)` on a vector of sum
zero has the minimal polynomial over `ℚ` of an eigenvalue `λ` of `T_ℓ` on `S₂(Γ₀(p))`. -/
theorem brandt_galois_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : ¬ (ℓ : ℕ) ∣ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (v : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℂ) (μ : ℂ) (hv : v ≠ 0) (hsum : ∑ i, v i = 0)
    (hev : ((ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc).map (Int.cast : ℤ → ℂ)) *ᵥ v = μ • v) :
    ∃ lam : ℂ, Module.End.HasEigenvalue (CuspForm.heckeTLin 2 ℓ.2 hℓp :
        Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 p) 2)) lam ∧ minpoly ℚ lam = minpoly ℚ μ := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI := CuspForm.finiteDimensional_Gamma0 p 2
  exact galois_conjugate_of_minpoly_root _ (heckeTLin_isIntegral p ℓ.2 hℓp) μ
    ((brandt_hecke_every_level p hp A hA ℓ hℓp hαc hβc).2 v μ hv hsum hev)

end RH.Physics
