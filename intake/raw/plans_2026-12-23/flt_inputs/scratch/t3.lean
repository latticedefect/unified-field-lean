import Definitions.Def_U64_AlgebraicCurve_Divisor_correspondence_single

open AlgebraicCurve

theorem corr_single :
    RHIntake.FLTInputs.AlgebraicCurve_Divisor_correspondence_single := by
  intro K F F' _ _ _ _ _ _ φ ψ hφ hψ v n
  rw [Divisor.correspondence_apply, Divisor.pullbackAlong_single, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Divisor.pushforwardAlong_single]


#print axioms corr_single
