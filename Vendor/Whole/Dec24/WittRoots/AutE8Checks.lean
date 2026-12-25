import Mathlib
import Vendor.Nov02.E8Hodge
import Vendor.Whole.Dec24.WittRoots.AutE8Data

/-!
# AutE8Checks: the kernel checks of the certificates of `AutE8Data.lean`

* `rootList_eq`: the pruned search `RH.E8Hodge.rootList` (`Vendor/Nov02/E8Hodge.lean` §5) is the list `R240`.
* `len k`: `|F8 k| = 240, 56, 27, 16, 5, 4, 3, 2` for `k = 0, …, 7`.
* `ends k`, `chain k`: the paths of level `k` end at the vectors of `F8 k`, in order, and are paths of steps of product
  `1` inside `F8 k`.
* `conn`: each simple root of the chain after the first is joined to an earlier one; `S8_all`: the chain runs through
  all eight.

Every check is `decide +kernel` (kernel reduction only), one level at a time.
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RH.WittRoots

namespace AutE8


/-- The search output of `Vendor/Nov02/E8Hodge.lean` is `R240`. -/
theorem rootList_eq : RH.E8Hodge.rootList = R240 := by decide +kernel

theorem len0 : (F8 0).length = 240 := by decide +kernel
theorem ends0 : (paths8 0).map (endpt (sig8 0)) = F8 0 := by decide +kernel
theorem chain0 : (paths8 0).all (chainB (S8 0) (sig8 0) (sig8 0)) = true := by decide +kernel

theorem len1 : (F8 1).length = 56 := by decide +kernel
theorem ends1 : (paths8 1).map (endpt (sig8 1)) = F8 1 := by decide +kernel
theorem chain1 : (paths8 1).all (chainB (S8 1) (sig8 1) (sig8 1)) = true := by decide +kernel

theorem len2 : (F8 2).length = 27 := by decide +kernel
theorem ends2 : (paths8 2).map (endpt (sig8 2)) = F8 2 := by decide +kernel
theorem chain2 : (paths8 2).all (chainB (S8 2) (sig8 2) (sig8 2)) = true := by decide +kernel

theorem len3 : (F8 3).length = 16 := by decide +kernel
theorem ends3 : (paths8 3).map (endpt (sig8 3)) = F8 3 := by decide +kernel
theorem chain3 : (paths8 3).all (chainB (S8 3) (sig8 3) (sig8 3)) = true := by decide +kernel

theorem len4 : (F8 4).length = 5 := by decide +kernel
theorem ends4 : (paths8 4).map (endpt (sig8 4)) = F8 4 := by decide +kernel
theorem chain4 : (paths8 4).all (chainB (S8 4) (sig8 4) (sig8 4)) = true := by decide +kernel

theorem len5 : (F8 5).length = 4 := by decide +kernel
theorem ends5 : (paths8 5).map (endpt (sig8 5)) = F8 5 := by decide +kernel
theorem chain5 : (paths8 5).all (chainB (S8 5) (sig8 5) (sig8 5)) = true := by decide +kernel

theorem len6 : (F8 6).length = 3 := by decide +kernel
theorem ends6 : (paths8 6).map (endpt (sig8 6)) = F8 6 := by decide +kernel
theorem chain6 : (paths8 6).all (chainB (S8 6) (sig8 6) (sig8 6)) = true := by decide +kernel

theorem len7 : (F8 7).length = 2 := by decide +kernel
theorem ends7 : (paths8 7).map (endpt (sig8 7)) = F8 7 := by decide +kernel
theorem chain7 : (paths8 7).all (chainB (S8 7) (sig8 7) (sig8 7)) = true := by decide +kernel

/-- Each new simple root of the chain is joined to an earlier one. -/
theorem conn : ∀ k ∈ [1, 2, 3, 4, 5, 6, 7], ∃ s ∈ S8 k, bEf (sig8 k) s ≠ 0 := by decide +kernel

/-- The chain runs through every simple root. -/
theorem S8_all : ∀ j : Fin 8, e8v j ∈ S8 8 := by decide +kernel

end AutE8

end RH.WittRoots

#print axioms RH.WittRoots.AutE8.rootList_eq
#print axioms RH.WittRoots.AutE8.len0
#print axioms RH.WittRoots.AutE8.ends0
#print axioms RH.WittRoots.AutE8.chain0
#print axioms RH.WittRoots.AutE8.len1
#print axioms RH.WittRoots.AutE8.ends1
#print axioms RH.WittRoots.AutE8.chain1
#print axioms RH.WittRoots.AutE8.len2
#print axioms RH.WittRoots.AutE8.ends2
#print axioms RH.WittRoots.AutE8.chain2
#print axioms RH.WittRoots.AutE8.len3
#print axioms RH.WittRoots.AutE8.ends3
#print axioms RH.WittRoots.AutE8.chain3
#print axioms RH.WittRoots.AutE8.len4
#print axioms RH.WittRoots.AutE8.ends4
#print axioms RH.WittRoots.AutE8.chain4
#print axioms RH.WittRoots.AutE8.len5
#print axioms RH.WittRoots.AutE8.ends5
#print axioms RH.WittRoots.AutE8.chain5
#print axioms RH.WittRoots.AutE8.len6
#print axioms RH.WittRoots.AutE8.ends6
#print axioms RH.WittRoots.AutE8.chain6
#print axioms RH.WittRoots.AutE8.len7
#print axioms RH.WittRoots.AutE8.ends7
#print axioms RH.WittRoots.AutE8.chain7
#print axioms RH.WittRoots.AutE8.conn
#print axioms RH.WittRoots.AutE8.S8_all
