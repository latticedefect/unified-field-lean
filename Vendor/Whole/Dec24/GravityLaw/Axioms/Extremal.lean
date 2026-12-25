import Vendor.Whole.Dec24.GravityLaw.Greybody.Extremal

/-!
# Axioms of the extremal-hole module

`#print axioms` for the main theorems of `Greybody/Phase`, `PhaseLine`, `PhaseJost`, `ExtremalTortoise`, `ExtremalPotential`,
`ModeGeneral`, `HoleArea` and `Extremal` (not every lemma of those files). Each line should print
`[propext, Classical.choice, Quot.sound]`.

On the proof path: the record for `notes/Extremal.md`.
-/

open RH.GravityLaw.Greybody

#print axioms asympP_linear
#print axioms AsympP.of_phase_tendsto
#print axioms wronP_tendsto
#print axioms reciprocityP
#print axioms flux_identityP

#print axioms IsScatteringP.flux
#print axioms IsScatteringP.norm_R
#print axioms IsScatteringP.T_ne_zero
#print axioms IsScatteringP.exists_up
#print axioms IsScatteringP.unique
#print axioms IsScatteringP.of_phase_tendsto
#print axioms exists_scatteringP_of_noMode
#print axioms exists_scatteringP
#print axioms noModeP_of_pos
#print axioms Coefficient.toP
#print axioms isScatteringP_linear
#print axioms noModeP_linear
#print axioms isUpScatteringP_linear
#print axioms exists_ingoingP
#print axioms eq_zero_of_asympP_atBot
#print axioms IsScatteringP.trans_up
#print axioms IsScatteringP.up_fraction
#print axioms IsScatteringP.norm_up_refl
#print axioms flux_coeffP

#print axioms exists_jostP_atBot_of_ne_zero
#print axioms exists_jostP_atBot
#print axioms exists_jostP_atTop
#print axioms exists_jost_atBot_of_phase

#print axioms tortE_hasDerivAt
#print axioms rOfE_hasDerivAt
#print axioms rOfE_mul_tendsto
#print axioms thetaE_hasDerivAt
#print axioms thetaE_eq
#print axioms QxE_sub_kE_sq
#print axioms QxE_phase_integrableOn
#print axioms QxE_integrableOn_Ici
#print axioms QxE_coulomb
#print axioms QxE_not_integrableOn_Iic
#print axioms throat_euler

#print axioms radial_of_tortoise
#print axioms kerr_mode_of_tortoise
#print axioms wave_of_tortoise
#print axioms kerr_mode_eq_of_tortoise

#print axioms hole_area_change
#print axioms hole_area_grows
#print axioms hole_area_increases
#print axioms hole_area_fixed
#print axioms superradiance_is_penrose_step

#print axioms extremal_coefficient
#print axioms extremal_flux
#print axioms extremal_norm_sq
#print axioms extremal_T_ne_zero
#print axioms extremal_norm_R
#print axioms extremal_superradiant_iff
#print axioms extremal_mirror
#print axioms extremal_ingoing
#print axioms extremal_gain
#print axioms extremal_noMode
#print axioms exists_extremal_scattering
#print axioms exists_extremal_scattering_of_noMode
#print axioms extremal_unique
#print axioms extremal_up
#print axioms extremal_wave
#print axioms gapMJ_hole
#print axioms extremal_gap_change
#print axioms extremal_gap_nonneg
#print axioms extremal_gap_pos
#print axioms extremal_gap_zero_iff
#print axioms gapMJ_add
#print axioms extremal_step_nonneg
#print axioms extremal_wave_exterior
