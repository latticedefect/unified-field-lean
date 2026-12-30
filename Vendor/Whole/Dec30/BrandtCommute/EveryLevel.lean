import Vendor.Whole.Dec30.BrandtCommute.AllPrimes
import Vendor.FLT.Theorems.Thm_CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder
import Vendor.Whole.Dec23.DeuringBridge.PizerRamified
import Vendor.Whole.Dec23.DeuringBridge.DeuringEnd
import Vendor.Whole.Dec15.CdData.ClassFinite
set_option synthInstance.maxHeartbeats 400000

/-!
# The supersingular Hecke matrices commute, at every prime level and every pair of primes

Tom, 2026-12-30: "can we do this for everything genralizae have you see what we have", "no no you're not reading what we have
and being ambitious".

The every-level theorems of the tree are stated for the supersingular Hecke matrix `B(ℓ) = ssHeckeMatrixC p κ 1 ℓ` of the
modular curve of level one in characteristic `p`: `RH.ThesisCh14.graph_rh_every_level` (Ramanujan), `RH.Physics.
frobenius_trace_every_level` (Weil roots of `X₀(p)` mod `ℓ`), `RH.Physics.brandt_hecke_exact_every_level` (every cusp
eigenvalue of `B(ℓ)` is one of `T_ℓ` on `S₂(Γ₀(p))`), `RH.Physics.brandt_adelic_every_level`. What they did not have is that the
`B(ℓ)` commute, which is what makes a common eigenvector, one eigenform, out of the separate eigenvalues.

**The join, all of it from the tree.** At every prime `p`:
* a definite quaternion algebra ramified exactly at `p` (`RH.OggShtuka.exists_isDefiniteRamifiedExactlyAt`, with Pizer's
  algebras at `p ≡ 1 mod 4`), a maximal order `Λ` in it (`RH.OggShtuka.exists_isMaximalOrder`), and its class set finite
  (`RH.CdData.fintypeClassSet`);
* a supersingular curve whose endomorphism ring is `Λ` (`WeierstrassCurve.exists_supersingular_rationalEndSubring_range_eq_of_
  isMaximalOrder`, the Fermat tree);
* one bijection of the class set with the supersingular places under which `B(ℓ)` is the Brandt matrix
  `classSetHeckeMatrix (stab Λ) (primeHeckeSet Λ ℓ)` for every prime `ℓ ≠ p` at once
  (`CerednikDrinfeld.exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring`, the Fermat tree);
* and the Brandt matrices commute at every pair of primes (`RH.BrandtCommute.brandt_comm_primes`).

**`ss_hecke_comm_every_level`**: so `B(ℓ) B(ℓ') = B(ℓ') B(ℓ)` for every prime level `p` and all primes `ℓ, ℓ' ≠ p`, with only the
integrality data under which `ssHeckeMatrixC` is defined.

**What it opens.** The `B(ℓ)` at a fixed level are a commuting family of whole matrices, each with the Ramanujan bound and each
eigenvalue a `T_ℓ` eigenvalue on `S₂(Γ₀(p))`: they have common eigenvectors, and on each the eigenvalues at all `ℓ` are one
eigenform's. The STATE rows of `BrandtHecke` and `EigenformDictionary` list "common eigenform" as open.
-/

set_option autoImplicit false

open scoped Quaternion TensorProduct NumberField Pointwise
open QuaternionAlgebra CerednikDrinfeld ModularCurve

namespace RH.BrandtCommute

/-- **The supersingular Hecke matrices commute at every prime level and every pair of primes.** -/
theorem ss_hecke_comm_every_level {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    (p : ℕ) [Fact p.Prime] [CharP κ p] [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ] [Fintype ↥(ssPlaces p 1 κ)]
    {ℓ ℓ' : ℕ} [NeZero ℓ] [NeZero ℓ'] (hℓ : ℓ.Prime) (hℓ' : ℓ'.Prime) (hℓp : ℓ ≠ p) (hℓ'p : ℓ' ≠ p)
    (hα : (heckeAlphaC κ 1 ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC κ 1 ℓ).toRingHom.IsIntegral)
    (hα' : (heckeAlphaC κ 1 ℓ').toRingHom.IsIntegral) (hβ' : (heckeBetaC κ 1 ℓ').toRingHom.IsIntegral) :
    Commute (ssHeckeMatrixC p κ 1 ℓ hα hβ) (ssHeckeMatrixC p κ 1 ℓ' hα' hβ') := by
  classical
  obtain ⟨a, b, hdef⟩ := RH.OggShtuka.exists_isDefiniteRamifiedExactlyAt p
  obtain ⟨Λ, hΛ⟩ := RH.OggShtuka.exists_isMaximalOrder a b hdef.1.ne hdef.2.1.ne
  obtain ⟨X₀, hX, hss, θ, hθ, hθΛ⟩ :=
    WeierstrassCurve.exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder (κ := κ) p a b hdef Λ hΛ
  letI : Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ)) :=
    RH.CdData.fintypeClassSet hdef.1 hdef.2.1 Λ hΛ.isOrder
  obtain ⟨Φ, -, hmat⟩ :=
    CerednikDrinfeld.exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring p X₀ hss a b hdef Λ hΛ θ hθ hθΛ
  have e : ∀ (m : ℕ) [NeZero m], m.Prime → m ≠ p → ∀ (hαm : (heckeAlphaC κ 1 m).toRingHom.IsIntegral)
      (hβm : (heckeBetaC κ 1 m).toRingHom.IsIntegral),
      ssHeckeMatrixC p κ 1 m hαm hβm =
        Matrix.reindexRingEquiv ℤ Φ (classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ m)) := by
    intro m _ hm hmp hαm hβm
    ext y x
    change ssHeckeMatrixC p κ 1 m hαm hβm y x =
      classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ m) (Φ.symm y) (Φ.symm x)
    rw [← hmat m hm hmp hαm hβm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [e ℓ hℓ hℓp hα hβ, e ℓ' hℓ' hℓ'p hα' hβ']
  exact (brandt_comm_primes hΛ.isOrder hℓ hℓ').map (Matrix.reindexRingEquiv ℤ Φ)

end RH.BrandtCommute
