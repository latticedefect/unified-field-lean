import Mathlib
import P2M.Util
import Vendor.FLT.P2M.Sol.S_WittVector_exists_valuationSubring_residueField_equiv_of_isAlgebraic
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

theorem WittVector.exists_valuationSubring_residueField_equiv_of_isAlgebraic (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [IsAlgClosed k] [CharP k p] (Ω : Type*) [Field Ω] [Algebra (WittVector p k) Ω] [FaithfulSMul (WittVector p k) Ω] [Algebra.IsAlgebraic (WittVector p k) Ω] : ∃ (V : ValuationSubring Ω) (hV : ∀ a : WittVector p k, algebraMap (WittVector p k) Ω a ∈ V) (φ : k ≃+* IsLocalRing.ResidueField V), (∀ a ∈ IsLocalRing.maximalIdeal (WittVector p k), algebraMap (WittVector p k) Ω a ∈ V.nonunits) ∧ ∀ a : WittVector p k, φ (a.coeff 0) = IsLocalRing.residue V ⟨algebraMap (WittVector p k) Ω a, hV a⟩ := by p2m_exact_reverting @_root_.P2MW.S_WittVector_exists_valuationSubring_residueField_equiv_of_isAlgebraic.solution
