import Lib.General.LinearAlgebra.Base

/-!
# Mathlib's decidable equality, restored

Tom, 2026-12-31: "launch a agent to fix the stray classical its a pain".

grh-compact's port (`Ports/GrhCompact/Lib/General/LinearAlgebra/Base.lean`, lines 68–73) makes `Classical.decEq` (priority 101) and `Classical.propDecidable` (100) global instances and lowers `instDecidableEqFin` and the other computable ones to 20. Every file whose imports reach it (2,752 modules) then finds the classical
instance first: `∀ i, unitaryGroup (Fin (n i)) ℂ` is not seen as a group, copied definitions carry the wrong equality, `decide` fails.

Import this file to have Mathlib's own priorities back, with the classical instances last. The change is passed on to whatever imports the importing file: use it in new files and at the end of chains, not in a file that others already build on.
-/

attribute [instance] instDecidableEqSum instDecidableEqProd instDecidableEqPUnit instDecidableEqFin
  instDecidableEqSigma Sigma.instDecidableEqSigma Subtype.instDecidableEq instDecidableEqEmpty
  Fintype.decidablePiFintype ZMod.decidableEq Matrix.decidableEq
attribute [instance 900] LinearOrder.toDecidableEq
attribute [instance 100] FinEnum.decEq
attribute [instance 1] Classical.decEq Classical.propDecidable
