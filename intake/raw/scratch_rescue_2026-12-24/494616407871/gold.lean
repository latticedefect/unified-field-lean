import Theorems.Thm_RH_generalized_riemann_hypothesis
import Theorems.Thm_RH_riemann_hypothesis
import Theorems.Thm_RH_Golden_goldenRH_iff
import Theorems.Thm_RH_Golden_chi5_ne_one
theorem goldTest : RH.Golden.GoldenRH :=
  RH.Golden.goldenRH_iff.mpr ⟨fun s hs => RH.zeta_ne_zero_of_half_lt_re s hs,
    fun s hs => RH.generalized_riemann_hypothesis 5 _ s hs (Or.inl RH.Golden.chi5_ne_one)⟩
#print axioms goldTest
