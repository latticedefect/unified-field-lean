import Vendor.P2M.Definitions.Def_AlgebraicCurve_RatFuncPlaceInfty
open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Vendor.P2M.Definitions.Def_AlgebraicCurve_RatFuncPlaceInfty | IO.println "no module"
  for n in (env.header.moduleData[idx.toNat]!).constNames do
    if (toString n).contains "inst" || (toString n).contains "Nontrivial" then IO.println n
