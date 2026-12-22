import Vendor.Whole.Dec21.FrontierDeSitter.ReferenceMoments

/-!
# The moments of the reference minimum, values (first half)

Each integer is the kernel's evaluation of `RH.ReferenceWell.moment` over the windings inside the cut-off.

Why it is here: the entries of the quadratic form in `RH.ReferenceWell` that decides the certified minimum.
-/

set_option autoImplicit false

namespace RH.ReferenceWell

theorem moment_00 : moment 0 0 =
    6250817445865677543381547869778480059313466251625671375191690176 := by
  decide +kernel

theorem moment_01 : moment 0 1 =
    2886405061938663323204466354541104196733995599124379163786783024 := by
  decide +kernel

theorem moment_02 : moment 0 2 =
    7629893009076308256325070608147611504649779192542075944338866416 := by
  decide +kernel

theorem moment_03 : moment 0 3 =
    1545313800698495660407877739737883447756476393636944885311632320 := by
  decide +kernel

theorem moment_04 : moment 0 4 =
    6871692173564938742301611223278976559254629860264163748221853680 := by
  decide +kernel

theorem moment_05 : moment 0 5 =
    3433202068074314091660156376417195520461552068292939703803997152 := by
  decide +kernel

theorem moment_11 : moment 1 1 =
    2106783832206989289777280903705008097902554721642471353236998108 := by
  decide +kernel

theorem moment_12 : moment 1 2 =
    3591600519847699589910952788167796921629872319427333247713343308 := by
  decide +kernel

theorem moment_13 : moment 1 3 =
    727591670777027238680605442438801131958722657648983432281104176 := by
  decide +kernel

theorem moment_14 : moment 1 4 =
    3238272234444129543018983189030074539329067048265594893983378892 := by
  decide +kernel

theorem moment_15 : moment 1 5 =
    1616006746663408996867880156757755216892403365870859308349023384 := by
  decide +kernel

end RH.ReferenceWell
