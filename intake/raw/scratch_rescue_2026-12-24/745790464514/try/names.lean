import Mathlib
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mut out : Array String := #[]
  for (n, _) in env.constants.toList do
    unless n.isInternal do out := out.push n.toString
  IO.FS.writeFile "/private/tmp/claude-501/s/745790464514/scratchpad/try/names.txt" (String.intercalate "\n" out.toList)
