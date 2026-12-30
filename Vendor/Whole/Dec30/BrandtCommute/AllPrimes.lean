import Vendor.Whole.Dec30.BrandtCommute.FiniteCosets
set_option synthInstance.maxHeartbeats 400000
attribute [-instance] IsDedekindDomain.HeightOneSpectrum.instAlgebraRatAdicCompletion IsDedekindDomain.HeightOneSpectrum.instModuleRatAdicCompletion
attribute [-simp] Submodule.finiteAdeleEvalAt_tmul

/-!
# The Brandt matrices at any two primes commute

Tom, 2026-12-30: "now do it for all prime and intergers", then "Port commutativity".

`Commute.lean` is the thesis's theorem (`intake/raw/thesis_rh/lean_rh_final/FLTPort/`, Lean v4.28), ported unchanged to this
pin with its imports mapped to the tree's own copies of the FLT definitions (`Solution.lean`, 572 lines, no `sorry`): for an
order `Λ` of a quaternion algebra over `ℚ`, the class-set Hecke matrices of two sets `T ⊆ primeHeckeSet Λ ℓ`,
`T' ⊆ primeHeckeSet Λ ℓ'` with `ℓ, ℓ'` coprime commute, when each set is closed under the stabilizer on both sides and has
finitely many cosets.

* **`brandt_comm_primes`**: so the Brandt matrices `B_ℓ = classSetHeckeMatrix (stab Λ) (primeHeckeSet Λ ℓ)` commute at every
  pair of primes `ℓ, ℓ'`, for every order `Λ`, with no condition. The two-sided closure is the solution's own
  `mul_mem_primeHeckeSet_of_mem_stabilizer` and its primed form; the finiteness of cosets is `finiteCosets`
  (`FiniteCosets.lean`, Tom 2026-12-30: "Prove finite cosets").

**What it gives.** This is the `comm` field of `RH.OneRule.HeckeFamily` for the Brandt matrices on the class set. What is still
not in the tree is the bijection of the class set at 167 with `Fin 15` under which `B₂` is `RH.Connect.BrandtGolden.brandt167`;
with it, `RH.OneRule.HeckeFamily.golden_every_n` would give every `a_n` of 167.2.a.a in `ℤ[φ]` from the Brandt matrices
themselves.
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField

namespace RH.BrandtCommute

variable {a b : ℚ}

/-- **The Brandt matrices at any two primes commute.** -/
theorem brandt_comm_primes {Λ : Submodule ℤ ℍ[ℚ, a, b]} (hΛ : QuaternionAlgebra.IsOrder Λ)
    [Fintype (QuaternionAlgebra.ClassSet (Submodule.finiteIdeleStabilizer Λ))]
    [DecidableEq (QuaternionAlgebra.ClassSet (Submodule.finiteIdeleStabilizer Λ))]
    {ℓ ℓ' : ℕ} (hℓ : ℓ.Prime) (hℓ' : ℓ'.Prime) :
    Commute (CerednikDrinfeld.classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (QuaternionAlgebra.primeHeckeSet Λ ℓ))
      (CerednikDrinfeld.classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (QuaternionAlgebra.primeHeckeSet Λ ℓ')) := by
  by_cases h : ℓ = ℓ'
  · subst h; exact Commute.refl _
  have hc : ℓ.Coprime ℓ' := (Nat.coprime_primes hℓ hℓ').2 h
  exact QuaternionAlgebra.IsOrder.commute_classSetHeckeMatrix_of_subset_primeHeckeSet_of_coprime hΛ ℓ ℓ' hc _ _
    subset_rfl subset_rfl
    (fun u hu s hs => P2MW.S_QuaternionAlgebra_IsOrder_commute_classSetHeckeMatrix_of_subset_primeHeckeSet_of_coprime.HeckeLocal.mul_mem_primeHeckeSet_of_mem_stabilizer hΛ ℓ hu hs)
    (fun u hu s hs => P2MW.S_QuaternionAlgebra_IsOrder_commute_classSetHeckeMatrix_of_subset_primeHeckeSet_of_coprime.HeckeLocal.mul_mem_primeHeckeSet_of_mem_stabilizer' hΛ ℓ hu hs)
    (fun u hu s hs => P2MW.S_QuaternionAlgebra_IsOrder_commute_classSetHeckeMatrix_of_subset_primeHeckeSet_of_coprime.HeckeLocal.mul_mem_primeHeckeSet_of_mem_stabilizer hΛ ℓ' hu hs)
    (fun u hu s hs => P2MW.S_QuaternionAlgebra_IsOrder_commute_classSetHeckeMatrix_of_subset_primeHeckeSet_of_coprime.HeckeLocal.mul_mem_primeHeckeSet_of_mem_stabilizer' hΛ ℓ' hu hs)
    (finiteCosets hΛ hℓ.pos) (finiteCosets hΛ hℓ'.pos)

end RH.BrandtCommute
