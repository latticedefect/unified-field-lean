import Definitions.Def_U64_AlgebraicCurve_Divisor_correspondence_single

universe u v w

open AlgebraicCurve

namespace RH.FltInputs

/-- The correspondence `ψ_* φ^*` of the point divisor `n · v` is the sum, over the places `w` above `v` along `φ`, of
`n · e_w(φ) · f_w(ψ)` at the place below `w` along `ψ`: the pullback of a point and the pushforward of a point, as
`Vendor/FLT`'s correspondence defines them. On the proof path: it is the input
`AlgebraicCurve_Divisor_correspondence_single`, which reads the supersingular Hecke matrix as the correspondence. -/
theorem algebraicCurve_divisor_correspondence_single :
    RHIntake.FLTInputs.AlgebraicCurve_Divisor_correspondence_single.{u, v, w} := by
  intro K F F' _ _ _ _ _ _ φ ψ hφ hψ v n
  rw [Divisor.correspondence_apply, Divisor.pullbackAlong_single, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Divisor.pushforwardAlong_single]

end RH.FltInputs
