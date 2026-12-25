import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.LatCert
import Vendor.Whole.Dec24.NiemeierClasses.LatCert

/-!
# The root system of the lattice of class 6: `[D 10, E7, E7]`

Tom, 2026-12-24 (the Niemeier job, item 4, step 2). Simple roots of `latA (codeG 4)`, computed outside Lean from its roots and
stored as `z = 2α = 2y + k v`, with the kernel's checks: each `y mod 2` is a codeword (`redC`), the step condition (for a
neighbour), the Gram matrix `zᵢ · zⱼ = 8 Cᵢⱼ` of `diagOf [D 10, E7, E7]` (`gramC`), and `C M = 2 · 1` (`invC`). So by
`FrameCert.rootClass` its roots are those of `[D 10, E7, E7]` and it has `rootClass` 6.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses.C6

open Matrix RH.WittRoots RH.Rank24Ladder RH.Rank24Ladder.RootComp RH.D16Rung RH.CodeLadder RH.PlaneJoins RH.NiemeierClasses
open RH.PlaneJoins (rL)

def csC : List RootComp := [D 10, E7, E7]

def yC : List (List ℤ) := [[1, 1, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, -1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -1, -1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, -1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, -1, -1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, -1, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, -1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 1, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 1, 0, -1]]

def kC' : List Bool := [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false]

def cC : List ℕ := [19, 0, 24, 40, 35, 11, 12, 36, 36, 36, 0, 64, 0, 256, 0, 192, 448, 0, 1536, 3584, 3584, 3584, 3072, 512]

def mC : List (List ℤ) := [[2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 4, 4, 4, 4, 4, 4, 4, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 4, 6, 6, 6, 6, 6, 6, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 4, 6, 8, 8, 8, 8, 8, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 4, 6, 8, 10, 10, 10, 10, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 4, 6, 8, 10, 12, 12, 12, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 4, 6, 8, 10, 12, 14, 14, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 4, 6, 8, 10, 12, 14, 16, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 2, 3, 4, 5, 6, 7, 8, 5, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 2, 3, 4, 5, 6, 7, 8, 4, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 6, 8, 6, 4, 2, 4, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 12, 16, 12, 8, 4, 8, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 16, 24, 18, 12, 6, 12, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 12, 18, 15, 10, 5, 9, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 8, 12, 10, 8, 4, 6, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 6, 5, 4, 3, 3, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 8, 12, 9, 6, 3, 7, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 6, 8, 6, 4, 2, 4],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 12, 16, 12, 8, 4, 8],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 16, 24, 18, 12, 6, 12],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 12, 18, 15, 10, 5, 9],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 8, 12, 10, 8, 4, 6],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 6, 5, 4, 3, 3],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 8, 12, 9, 6, 3, 7]]

def datC : LatData (rkL csC) where
  g := codeM 4
  v := 0
  y a := rowOf yC a.val
  k a := kC'.getD a.val false
  c a := cC.getD a.val 0

theorem redC : ∀ a, datC.RedOk a := by decide +kernel

theorem kC : ∀ a, datC.k a = false := by decide +kernel

theorem gramC : ∀ a b, ldot (datC.z a) (datC.z b) = 8 * (diagOf csC).cartan a b := by decide +kernel

theorem invC : (diagOf csC).cartan * matOf mC = (2 : ℤ) • (1 : Matrix (Fin (rkL csC)) (Fin (rkL csC)) ℤ) := by
  decide +kernel

/-- The certificate. -/
noncomputable def certC : FrameCert (latA (codeG 4)) csC where
  α := datC.α
  mem _ := datC.mem_latA (redC _) (kC _)
  gram := datC.gram _ gramC
  M := matOf mC
  d := 2
  hd := by norm_num
  inv := invC

theorem comps_eq : (niemeier.get (6 : Fin 24)).comps = csC := by decide

/-- **The lattice of class 6 has the root system `[D 10, E7, E7]`**: `rootClass` 6. -/
theorem rootClassC : rootClass (latA (codeG 4)) 6 :=
  certC.rootClass (goodLatN_latA (typeII_codeG 4)) (by decide) (by rw [comps_eq]) ((theta24_codeG 4 (m := 1) (by norm_num)).symm.trans (theta24_first _).2)

end RH.NiemeierClasses.C6

#print axioms RH.NiemeierClasses.C6.redC
#print axioms RH.NiemeierClasses.C6.gramC
#print axioms RH.NiemeierClasses.C6.invC
#print axioms RH.NiemeierClasses.C6.rootClassC
