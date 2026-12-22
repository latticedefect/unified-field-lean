-- DAG composition, not generated from a source: the golden target closed from the two roots (Tom 2026-12-22: "Do both").
-- RH.Golden.goldenRH_iff splits GoldenRH into the leaf RH.zeta_ne_zero_of_half_lt_re and L(χ₅, s) ≠ 0 right of the line;
-- the second is RH.generalized_riemann_hypothesis at modulus 5, χ₅ being nontrivial (RH.Golden.chi5_ne_one).
import Theorems.Thm_RH_Golden_goldenRH_iff
import Theorems.Thm_RH_Golden_chi5_ne_one
import Theorems.Thm_RH_zeta_ne_zero_of_half_lt_re
import Theorems.Thm_RH_generalized_riemann_hypothesis

namespace P2MW.S_RH_Golden_goldenRH

theorem solution : RH.Golden.GoldenRH :=
  RH.Golden.goldenRH_iff.mpr ⟨fun s hs => RH.zeta_ne_zero_of_half_lt_re s hs,
    fun s hs => RH.generalized_riemann_hypothesis 5 _ s hs (Or.inl RH.Golden.chi5_ne_one)⟩

end P2MW.S_RH_Golden_goldenRH
