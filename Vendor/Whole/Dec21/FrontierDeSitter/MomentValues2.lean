import Vendor.Whole.Dec21.FrontierDeSitter.ReferenceMoments

/-!
# The moments of the reference minimum, values (second half)

Each integer is the kernel's evaluation of `RH.ReferenceWell.moment` over the windings inside the cut-off.

Why it is here: the entries of the quadratic form in `RH.ReferenceWell` that decides the certified minimum.
-/

set_option autoImplicit false

namespace RH.ReferenceWell

theorem moment_22 : moment 2 2 =
    9543513670843006016801402881422385974271183642581347543542993468 := by
  decide +kernel

theorem moment_23 : moment 2 3 =
    1932970201940057674902412219836762291229283058777757593886045168 := by
  decide +kernel

theorem moment_24 : moment 2 4 =
    8568448944414557503675645570236151298659426878361262577924931388 := by
  decide +kernel

theorem moment_25 : moment 2 5 =
    4293761813570365545602527042702323431038941034723383613445898808 := by
  decide +kernel

theorem moment_33 : moment 3 3 =
    394156789152697447259863048568619631539811030933584165571558336 := by
  decide +kernel

theorem moment_34 : moment 3 4 =
    1735364266306170607718101608272052720214566722651695582980470000 := by
  decide +kernel

theorem moment_35 : moment 3 5 =
    868729899980285301391516613104371067924226035907684196076582624 := by
  decide +kernel

theorem moment_44 : moment 4 4 =
    7811344246063425231197957623043810412195929689498276280051662012 := by
  decide +kernel

theorem moment_45 : moment 4 5 =
    3855543611704922594884113800408865969763062279172900380604765688 := by
  decide +kernel

theorem moment_55 : moment 5 5 =
    1932970201940057674902412219836762291229283058777757593886045168 := by
  decide +kernel

end RH.ReferenceWell
