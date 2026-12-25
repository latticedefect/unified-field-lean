import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.SplittingPair
import Vendor.Whole.Dec24.PlaneJoins.WallPlane
import Vendor.Whole.Dec24.PlaneJoins.LeechTheta

set_option autoImplicit false

namespace RH.PlaneJoins

open Matrix

def tA : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, 0; 0, 1, 0; 0, 0, 1]
def tB : Matrix (Fin 3) (Fin 3) ℤ := !![1, -1, 0; 0, 1, 0; 0, 0, 1]

section
attribute [-instance] Classical.decEq Classical.propDecidable
theorem t2 : tA * tB = 1 := by decide +kernel
end

example : (inferInstance : DecidableEq (Fin 3)) = Classical.decEq _ := rfl
theorem t3 : tA * tB = 1 := by convert t2
#check @leech_theta_contrast
#check @LeechTheta.leech_theta_contrast
#check @exists_equalRankThetaRatio_value
#check @cast_phi
end RH.PlaneJoins
