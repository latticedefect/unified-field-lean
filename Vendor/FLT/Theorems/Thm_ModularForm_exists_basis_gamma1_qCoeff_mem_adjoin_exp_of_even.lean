import Mathlib
import Vendor.FLT.Definitions.Def_FLTPrelim_Modularity
import P2M.Util
import Vendor.FLT.P2M.Sol.S_ModularForm_exists_basis_gamma1_qCoeff_mem_adjoin_exp_of_even
-- PORT: the options the Fermat repository's lakefile sets for every file (this repository's Vendor library sets none of them)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

theorem ModularForm.exists_basis_gamma1_qCoeff_mem_adjoin_exp_of_even (N : ℕ) [NeZero N] (k : ℤ)
    (hk : Even k) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ (ModularForm (CongruenceSubgroup.Gamma1 N) k)),
      ∀ (i : Fin n) (m : ℕ), ModularFormClass.qCoeff (b i) m ∈
        IntermediateField.adjoin ℚ {Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ))} := by p2m_exact_reverting @_root_.P2MW.S_ModularForm_exists_basis_gamma1_qCoeff_mem_adjoin_exp_of_even.solution
