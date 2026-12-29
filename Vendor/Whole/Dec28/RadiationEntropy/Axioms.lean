import Vendor.Whole.Dec28.RadiationEntropy.SphereModes
import Vendor.Whole.Dec28.RadiationEntropy.ExactEnergy
import Vendor.Whole.Dec28.RadiationEntropy.RadiationEntropy
import Vendor.Whole.Dec28.RadiationEntropy.ModeCounts

/-! The axioms of the radiation's entropy (`RH.RadiationEntropy`). -/

#print axioms RH.RadiationEntropy.integral_sq_heat
#print axioms RH.RadiationEntropy.integral_sq_logZ
#print axioms RH.RadiationEntropy.integral_sq_ent
#print axioms RH.RadiationEntropy.ent_fermi
#print axioms RH.RadiationEntropy.integral_sq_fermi
#print axioms RH.RadiationEntropy.tendsto_mesh_bound
#print axioms RH.RadiationEntropy.tendsto_mesh_half
#print axioms RH.RadiationEntropy.modes_count
#print axioms RH.RadiationEntropy.modes_frequency
#print axioms RH.RadiationEntropy.wave_solves_iff
#print axioms RH.RadiationEntropy.gasEnergy_planck
#print axioms RH.RadiationEntropy.gasEntropy_boltzmann
#print axioms RH.RadiationEntropy.gasEntropy_eq
#print axioms RH.RadiationEntropy.gas_trace
#print axioms RH.RadiationEntropy.gas_limits
#print axioms RH.RadiationEntropy.gas_first_law
#print axioms RH.RadiationEntropy.cub_eq_E4
#print axioms RH.RadiationEntropy.cub_flip
#print axioms RH.RadiationEntropy.scalar_exact
#print axioms RH.RadiationEntropy.scalar_zero
#print axioms RH.RadiationEntropy.light_exact
#print axioms RH.RadiationEntropy.light_zero
#print axioms RH.RadiationEntropy.flat_length
#print axioms RH.RadiationEntropy.ellK_eq
#print axioms RH.RadiationEntropy.temp_mul_entropy
#print axioms RH.RadiationEntropy.lightEntropy_fourth
#print axioms RH.RadiationEntropy.light_first_law
#print axioms RH.RadiationEntropy.stefan_boltzmann
#print axioms RH.RadiationEntropy.stefan_boltzmann_hot
#print axioms RH.RadiationEntropy.stefan_boltzmann_flat
#print axioms RH.RadiationEntropy.adiabatic
#print axioms RH.RadiationEntropy.radEntropy_curv
#print axioms RH.RadiationEntropy.radEntropy_lt_iff
#print axioms RH.RadiationEntropy.entropy_lt_iff
#print axioms RH.RadiationEntropy.total_lt_iff
#print axioms RH.RadiationEntropy.never_turns_iff_radiation
#print axioms RH.RadiationEntropy.entropy_flat_radiation
#print axioms RH.RadiationEntropy.turok_D
#print axioms RH.RadiationEntropy.entropy_per_radiation
#print axioms RH.RadiationEntropy.entropy_ratio_flat
#print axioms RH.RadiationEntropy.har_dense
#print axioms RH.RadiationEntropy.conformal_four
#print axioms RH.RadiationEntropy.cylinder_metric
#print axioms RH.RadiationEntropy.mem_lightModes_iff
#print axioms RH.RadiationEntropy.light_scaling
#print axioms RH.RadiationEntropy.light_count
#print axioms RH.RadiationEntropy.curl_eps
#print axioms RH.RadiationEntropy.curl_rsq
#print axioms RH.RadiationEntropy.curl_curl
#print axioms RH.RadiationEntropy.light_wave_iff
#print axioms RH.RadiationEntropy.light_count_hand
#print axioms RH.RadiationEntropy.light_complete
#print axioms RH.RadiationEntropy.hopf_light
#print axioms RH.RadiationEntropy.hopf_hand
#print axioms RH.RadiationEntropy.hopf_circle
#print axioms RH.RadiationEntropy.quat_clifford
#print axioms RH.RadiationEntropy.bar_weyl
#print axioms RH.RadiationEntropy.lapC_surj
#print axioms RH.RadiationEntropy.dirac_rsq
#print axioms RH.RadiationEntropy.weyl_iff_dirac
#print axioms RH.RadiationEntropy.dirac_pos
#print axioms RH.RadiationEntropy.dirac_neg
#print axioms RH.RadiationEntropy.weyl_wave_iff
#print axioms RH.RadiationEntropy.weyl_count
#print axioms RH.RadiationEntropy.fermion_count
#print axioms RH.RadiationEntropy.weyl_complete
#print axioms RH.RadiationEntropy.gasEntropy_modes
#print axioms RH.RadiationEntropy.gasEnergy_modes
#print axioms RH.RadiationEntropy.stefan_boltzmann_modes
