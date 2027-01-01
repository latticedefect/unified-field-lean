import Vendor.Whole.Dec31.JL167.Pair
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Jacquet–Langlands for the Brandt step at every level `Lp`

The tree's Jacquet–Langlands for the Brandt step (`RH.Physics.brandt_kill_every_level`, `brandt_hecke_exact_every_level`) is at
prime level `p`: the supersingular places of `X₀(1)` mod `p` against `S₂(Γ₀(p))`. Every input of its proof is stated at every level:
* the toric part of `J₀(Lp)` mod `p` and its pairing with the character lattice of the supersingular places of `X₀(L)` mod `p`, for
  every `L` prime to `p` and every prime `ℓ` (FLT's `modularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC`);
* the transfer of Hecke-algebra relations from `S₂(Γ₀(N))` to `J₀(N)` mod `N`, which sends `ℓ ∣ N` to `U_ℓ`
  (`freeAlgebra_lift_heckeOperatorBar_eq_zero_of_lift_cuspForm_eq_zero`);
* the period lattice of `S₂(Γ₀(N))` and its Hecke stability.

So the same proof gives, at every level:

* **`brandt_kill_level`**: for a prime `p`, `L` prime to `p` and a prime `ℓ ≠ p` (dividing `L` or not), every `R ∈ ℤ[X]` killing the
  Hecke operator `H_ℓ` (`T_ℓ` for `ℓ ∤ Lp`, `U_ℓ` for `ℓ ∣ L`) on `S₂(Γ₀(Lp))` kills the supersingular Hecke matrix
  `B_L(ℓ) = ssHeckeMatrixC p κ L ℓ` on integer vectors of sum zero;
* **`jl_every_level`**: every eigenvalue `μ` of `B_L(ℓ)` on a complex vector of sum zero is an eigenvalue of `H_ℓ` on
  `S₂(Γ₀(Lp))`, or its complex conjugate is; **`jl_every_level_real`**: exactly, when `μ` is real.

**What it says.** The supersingular locus of `X₀(L)` mod `p` (the class set of an Eichler order of level `L` in the quaternion
algebra ramified at `p` and `∞`) carries the Hecke eigenvalues of weight-two forms of level `Lp`, at every prime `ℓ ≠ p` including
the `U_ℓ` at `ℓ ∣ L`.

**What it does not say.** The realness of the Brandt eigenvalues at level `L` (at `L = 1` the tree has it from the Weil roots,
`frobenius_trace_every_level`), so for a non-real `μ` the statement keeps the conjugate; nor the converse direction, nor multiplicities.

**Used by name.** `RH.FltInputs.modularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC`,
`modularCurve_heckeOperatorsCommuteBar`, `valuationSubring_isAlgClosed_residueField_of_isAlgClosed`,
`modularCurve_heckeAlphaCIntegral_unconditional`, `…BetaC…`; `RH.KroneckerVanishing.modularCurve_kroneckerCongruence`;
`RHIntake.BrandtRamanujan.aeval_eq_zero_on_lattice_vendored`; `RH.FLTRamanujan.Levels.coe_aeval_lattice_vendored`;
`RH.Physics.eigen_root_of_kill`; `RH.JL167.lattice_charpoly_of_stable`; FLT's `cuspHeckeGen_of_dvd`, `cuspHeckeGen_of_not_dvd`,
`periodLatticeHeckeStable`. The proof is `RH.Physics.brandt_kill_flt`'s, at level `L`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

noncomputable section

namespace RH.JLEveryLevel

open Polynomial RH.Physics RH.JL167
open scoped ComplexConjugate Matrix

/-- The Hecke operator at `ℓ` on `S₂(Γ₀(N))`: `U_ℓ` for `ℓ ∣ N`, `T_ℓ` otherwise. -/
abbrev heckeOp (N : ℕ) [NeZero N] (ℓ : Nat.Primes) : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2) :=
  (ModularCurve.cuspHeckeGen N ℓ : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2))

theorem heckeOp_eq (N : ℕ) [NeZero N] (ℓ : Nat.Primes) :
    heckeOp N ℓ = (if h : (ℓ : ℕ) ∣ N then CuspForm.heckeULin 2 h else CuspForm.heckeTLin 2 ℓ.2 h :
      Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) := by
  by_cases h : (ℓ : ℕ) ∣ N
  · rw [dif_pos h]; exact ModularCurve.cuspHeckeGen_of_dvd N ℓ h
  · rw [dif_neg h]; exact ModularCurve.cuspHeckeGen_of_not_dvd N ℓ h

theorem heckeOp_of_not_dvd (N : ℕ) [NeZero N] (ℓ : Nat.Primes) (h : ¬ (ℓ : ℕ) ∣ N) :
    heckeOp N ℓ = CuspForm.heckeTLin 2 ℓ.2 h := ModularCurve.cuspHeckeGen_of_not_dvd N ℓ h

theorem heckeOp_of_dvd (N : ℕ) [NeZero N] (ℓ : Nat.Primes) (h : (ℓ : ℕ) ∣ N) :
    heckeOp N ℓ = CuspForm.heckeULin 2 h := ModularCurve.cuspHeckeGen_of_dvd N ℓ h

/-- **A relation of `H_ℓ` on the forms holds on `J₀(N)` mod `N`**, at every `ℓ`. -/
theorem heckeOperatorBar_aeval_level (N : ℕ) [NeZero N] (ℓ : Nat.Primes) (R : ℤ[X])
    (hR : aeval (heckeOp N ℓ) R = 0) : aeval (ModularCurve.heckeOperatorBar N ℓ) R = 0 := by
  have key := ModularCurve.freeAlgebra_lift_heckeOperatorBar_eq_zero_of_lift_cuspForm_eq_zero N
    (aeval (FreeAlgebra.ι ℤ ℓ) R) (by
      rw [← Polynomial.aeval_algHom_apply, FreeAlgebra.lift_ι_apply, ← heckeOp_eq]
      exact hR)
  rwa [← Polynomial.aeval_algHom_apply, FreeAlgebra.lift_ι_apply] at key

/-- **`H_ℓ` on the period lattice**: a monic `χ ∈ ℤ[X]` kills it and its roots are eigenvalues of `H_ℓ` or their conjugates. -/
theorem lattice_charpoly_level (N : ℕ) [NeZero N] (ℓ : Nat.Primes) :
    ∃ χ : ℤ[X], χ.Monic ∧ aeval (heckeOp N ℓ) χ = 0 ∧
      ∀ μ : ℂ, aeval μ χ = 0 → Module.End.HasEigenvalue (heckeOp N ℓ) μ ∨
        Module.End.HasEigenvalue (heckeOp N ℓ) (conj μ) := by
  refine lattice_charpoly_of_stable N _ fun x hx => ?_
  have h := ModularCurve.periodLatticeHeckeStable N ℓ x hx
  rwa [ModularCurve.dualHeckeRep_apply, ModularCurve.cuspHeckeRep_heckeGen] at h

open ModularCurve CerednikDrinfeld in
/-- **Every integer relation of `H_ℓ` on `S₂(Γ₀(Lp))` holds for the supersingular Hecke matrix of `X₀(L)` mod `p`** on vectors of
sum zero, for every prime `p`, every `L` prime to `p` and every prime `ℓ ≠ p`, with no hypothesis. -/
theorem brandt_kill_level (p : ℕ) (hp : p.Prime) (L : ℕ) [NeZero L] (hpL : ¬ p ∣ L)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p L (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p L (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hα : (heckeAlphaC (IsLocalRing.ResidueField A) L ℓ).toRingHom.IsIntegral)
    (hβ : (heckeBetaC (IsLocalRing.ResidueField A) L ℓ).toRingHom.IsIntegral)
    (R : ℤ[X]) [NeZero (L * p)] (hR : aeval (heckeOp (L * p) ℓ) R = 0) :
    ∀ D : ↥(ssPlaces p L (IsLocalRing.ResidueField A)) → ℤ, ∑ i, D i = 0 →
      aeval (ssHeckeMatrixC p (IsLocalRing.ResidueField A) L ℓ hα hβ) R *ᵥ D = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (IsLocalRing.ResidueField A) p := ValuationSubring.charP_residueField_of_liesOverPrime_def hp hA
  have : IsAlgClosed (IsLocalRing.ResidueField A) :=
    RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed A
  obtain ⟨r, hr1, hr⟩ := Nat.exists_infinite_primes (p + 1)
  have : Fact r.Prime := ⟨hr⟩
  have hrp : r ≠ p := by omega
  have hlegs : ∀ (m : ℕ) [NeZero m], (heckeAlphaC (IsLocalRing.ResidueField A) L m).toRingHom.IsIntegral ∧
      (heckeBetaC (IsLocalRing.ResidueField A) L m).toRingHom.IsIntegral :=
    fun m _ => ⟨RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional (IsLocalRing.ResidueField A) L m,
      RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional (IsLocalRing.ResidueField A) L m⟩
  obtain ⟨data⟩ := ModularCurve.nonempty_modularPolynomialData p
  have hKr' := RH.KroneckerVanishing.modularCurve_kroneckerCongruence p data
  have hRJ : aeval (heckeOperatorBar (L * p) ℓ) R = 0 := heckeOperatorBar_aeval_level (L * p) ℓ R hR
  let := heckeModuleBar (L * p)
  obtain ⟨n, hcol, ε, hε, hn⟩ := RH.FltInputs.modularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC p L
    (L * p) rfl hpL A hA data hKr' hlegs
  set B := ssHeckeMatrixC p (IsLocalRing.ResidueField A) L ℓ hα hβ with hBdef
  have hfam : ssHeckeFamilyC p (IsLocalRing.ResidueField A) L data hKr' hlegs ℓ = B := by
    simp only [ssHeckeFamilyC]; rw [if_neg hℓp]
  let Bx := heckeCharacterAction (ssHeckeFamilyC p (IsLocalRing.ResidueField A) L data hKr' hlegs ℓ).transpose (hcol ℓ)
  have hBx : ∀ x, (Bx x : _ → ℤ) = B *ᵥ (x : _ → ℤ) := by
    intro x; funext j
    rw [heckeCharacterAction_coe, heckeDivisorAction_apply, hfam]
    simp only [Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  let T : JZero (L * p) →+ JZero (L * p) := (heckeOperatorBar (L * p) ℓ).toAddMonoidHom
  let Tor := toricMonodromyPart (J := JZero (L * p)) p (A.inertiaSubgroupIn ℚ)
  let ι : Tor →+ JZero (L * p) := Tor.subtype.toAddMonoidHom
  have hι : Function.Injective ι := Subtype.val_injective
  let Tℓ : Tor →+ Tor := DistribSMul.toAddMonoidHom Tor (heckeGen ℓ)
  have hTℓ : ∀ y, ι (Tℓ y) = T (ι y) := fun y =>
    heckeModuleBar_heckeGen_smul (RH.FltInputs.modularCurve_heckeOperatorsCommuteBar (L * p)) ℓ (y : JZero (L * p))
  have hε' : ∀ y x, ε (Tℓ y) x = ε y (Bx x) := fun y x => hε ℓ y x
  have hG : ∀ m : ℕ, ∃ ζ : (IsLocalRing.ResidueField A)ˣ, IsPrimitiveRoot ζ (r ^ m) := by
    intro m
    have : NeZero ((r : ℕ) : IsLocalRing.ResidueField A) :=
      ⟨(CharP.cast_eq_zero_iff (IsLocalRing.ResidueField A) p r).not.mpr
        fun h => hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (IsLocalRing.ResidueField A) (r ^ m)
    exact ⟨(hζ.isUnit (pow_pos hr.pos m).ne').unit, IsPrimitiveRoot.coe_units_iff.mp hζ⟩
  have hRt : ∀ (m : ℕ) (z : JZero (L * p)), (r ^ m) • z = 0 → aeval T.toIntLinearMap R z = 0 := by
    intro m z _
    show aeval (heckeOperatorBar (L * p) ℓ) R z = 0
    rw [hRJ]; rfl
  have hX := RHIntake.BrandtRamanujan.aeval_eq_zero_on_lattice_vendored R r hr.two_le T hRt ι hι Tℓ hTℓ hG ε Bx hε'
  intro D hD
  have h := RH.FLTRamanujan.Levels.coe_aeval_lattice_vendored B Bx hBx R ⟨D, mem_characterLattice.mpr hD⟩
  rw [hX] at h
  exact h.symm

open ModularCurve in
/-- **Jacquet–Langlands for the Brandt step at every level `Lp`**: every eigenvalue `μ` of the supersingular Hecke matrix of
`X₀(L)` mod `p` at a prime `ℓ ≠ p`, on a vector of sum zero, is an eigenvalue of `H_ℓ` (`T_ℓ`, or `U_ℓ` when `ℓ ∣ L`) on
`S₂(Γ₀(Lp))`, or its complex conjugate is. -/
theorem jl_every_level (p : ℕ) (hp : p.Prime) (L : ℕ) [NeZero L] (hpL : ¬ p ∣ L)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p L (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p L (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hα : (heckeAlphaC (IsLocalRing.ResidueField A) L ℓ).toRingHom.IsIntegral)
    (hβ : (heckeBetaC (IsLocalRing.ResidueField A) L ℓ).toRingHom.IsIntegral) [NeZero (L * p)]
    (v : ↥(ssPlaces p L (IsLocalRing.ResidueField A)) → ℂ) (μ : ℂ) (hv : v ≠ 0) (hsum : ∑ i, v i = 0)
    (hev : ((ssHeckeMatrixC p (IsLocalRing.ResidueField A) L ℓ hα hβ).map (Int.cast : ℤ → ℂ)) *ᵥ v = μ • v) :
    Module.End.HasEigenvalue (heckeOp (L * p) ℓ) μ ∨ Module.End.HasEigenvalue (heckeOp (L * p) ℓ) (conj μ) := by
  obtain ⟨χ, -, hχ, hroot⟩ := lattice_charpoly_level (L * p) ℓ
  exact hroot μ (eigen_root_of_kill _ χ (brandt_kill_level p hp L hpL A hA ℓ hℓp hα hβ χ hχ) v hv hsum μ hev)

open ModularCurve in
/-- **Exactly, for a real eigenvalue.** -/
theorem jl_every_level_real (p : ℕ) (hp : p.Prime) (L : ℕ) [NeZero L] (hpL : ¬ p ∣ L)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p L (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p L (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hα : (heckeAlphaC (IsLocalRing.ResidueField A) L ℓ).toRingHom.IsIntegral)
    (hβ : (heckeBetaC (IsLocalRing.ResidueField A) L ℓ).toRingHom.IsIntegral) [NeZero (L * p)]
    (v : ↥(ssPlaces p L (IsLocalRing.ResidueField A)) → ℂ) (μ : ℝ) (hv : v ≠ 0) (hsum : ∑ i, v i = 0)
    (hev : ((ssHeckeMatrixC p (IsLocalRing.ResidueField A) L ℓ hα hβ).map (Int.cast : ℤ → ℂ)) *ᵥ v = (μ : ℂ) • v) :
    Module.End.HasEigenvalue (heckeOp (L * p) ℓ) (μ : ℂ) := by
  rcases jl_every_level p hp L hpL A hA ℓ hℓp hα hβ v μ hv hsum hev with h | h
  · exact h
  · rwa [Complex.conj_ofReal] at h

end RH.JLEveryLevel
