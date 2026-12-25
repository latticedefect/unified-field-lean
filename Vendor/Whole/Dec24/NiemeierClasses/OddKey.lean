import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.OddSteps

/-! A number for each candidate root, `Σ (yᵢ + 2) 5ⁱ`: distinct numbers give distinct vectors, so `List.Nodup.of_map`
turns the kernel's check on a list of numbers into the absence of repeats in the root list. -/

namespace RH.NiemeierClasses

/-- `Σ_i (yᵢ + 2) 5ⁱ`. -/
def rootKey (y : Fin 24 → ℤ) : ℕ := ((List.finRange 24).map fun i => (y i + 2).toNat * 5 ^ (i : ℕ)).sum

end RH.NiemeierClasses
