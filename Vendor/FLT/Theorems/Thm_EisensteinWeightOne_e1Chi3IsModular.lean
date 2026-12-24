import Mathlib
import Vendor.FLT.Definitions.Def_ModularForm_EisensteinChiNegThree
import P2M.Util
import Vendor.FLT.P2M.Sol.S_EisensteinWeightOne_e1Chi3IsModular

open EisensteinWeightOne
theorem EisensteinWeightOne.e1Chi3IsModular : EisensteinWeightOne.E1Chi3IsModular := by p2m_exact_reverting @_root_.P2MW.S_EisensteinWeightOne_e1Chi3IsModular.solution
