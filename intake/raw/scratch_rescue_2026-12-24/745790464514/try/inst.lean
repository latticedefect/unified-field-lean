import AlpogeZeros.P.M02194
open Lean in
#eval show CoreM Unit from do
  for (n, _) in (← getEnv).constants.toList do
    if (`w357961.w075803).isPrefixOf n && (n.toString.splitOn "instFactPrime").length > 1 then IO.println n
