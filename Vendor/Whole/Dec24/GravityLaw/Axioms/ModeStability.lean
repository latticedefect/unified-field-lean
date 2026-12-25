import Vendor.Whole.Dec24.GravityLaw.Greybody.ModeStability

/-!
# Axioms of the mode-stability module

`#print axioms` for the main theorems of `Greybody/ModeStability.lean` and of the files of `Greybody/Whiting/` it rests on
(`Kernel`, `HolomorphicODE`, `Contour`, `HorizonEnd`, `InfinityEnd`, `Transform`, `Ends`); not every lemma of those files. Each
line should print `[propext, Classical.choice, Quot.sound]`.

On the proof path: the record for `notes/ModeStability.md`.
-/

open RH.GravityLaw.Greybody RH.GravityLaw.Greybody.Whiting

-- Kernel
#print axioms rOf_hasDerivAt
#print axioms radial_system
#print axioms radial_system_converse
#print axioms kern_hasDerivAt
#print axioms kern_radial
#print axioms kern_hasDerivAt_x
#print axioms kernel_identity
#print axioms kern_transformed
#print axioms liouville
#print axioms solves_of_transformed
#print axioms KtSq_horizon
#print axioms PhiW_horizon
#print axioms PhiW_tendsto_atTop
#print axioms horizon_freq_mul_pos

-- HolomorphicODE
#print axioms exists_holomorphic_solution
#print axioms holomorphic_solution_unique
#print axioms norm_sub_le_of_segment
#print axioms exists_pair_solution
#print axioms pair_solution_unique

-- Contour
#print axioms Hdom_convex
#print axioms DelC_ne_zero_of_Hdom
#print axioms Continued.contour_ode

-- HorizonEnd, InfinityEnd
#print axioms exists_continued
#print axioms horizon_limits
#print axioms contour_decay

-- Transform
#print axioms norm_kern_cpt
#print axioms norm_Eh
#print axioms exists_Gint_bound
#print axioms Gint_integrableOn
#print axioms Gw_tendsto_horizon
#print axioms Gw_hasDerivAt
#print axioms Gw_equation
#print axioms transform_solves

-- Ends
#print axioms Ends.watson
#print axioms transform_asymp_horizon
#print axioms transform_asymp_infinity
#print axioms contourMode_eq_zero

-- ModeStability
#print axioms exists_contourMode
#print axioms hole_noMode_pos
#print axioms Qx_neg
#print axioms asymp_neg
#print axioms hole_noMode_all
#print axioms hole_mode_eq_zero
#print axioms hole_outgoing
#print axioms hole_wronskian_ne_zero
#print axioms exists_hole_scattering_all
#print axioms hole_coeff_all
#print axioms hole_coeff_unique_all
#print axioms holeT_ne_zero
#print axioms greybody_eq_all
#print axioms holeR_gt_one
#print axioms holeR_lt_one
#print axioms greybody_neg_on_band
#print axioms hole_area_increases_all
