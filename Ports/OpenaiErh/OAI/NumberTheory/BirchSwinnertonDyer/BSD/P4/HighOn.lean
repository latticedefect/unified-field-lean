module
public import Mathlib.Logic.Basic  -- PORT: their `Mathlib.Basic.Logic.Basic`, absent at our pin

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

/-- Marker for including high-weight generators in the primary alphabet.

Its proof is trivial (`HighOn.enabled`, in Activation); the marker
helps indicate where particular high-weight primaries are needed. -/
class HighOn : Prop where
  gate : True

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
