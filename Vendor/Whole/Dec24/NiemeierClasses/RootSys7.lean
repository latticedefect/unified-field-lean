import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.LatCert
import Vendor.Whole.Dec24.NiemeierClasses.ClassA15D9

/-!
# The root system of the lattice of class 7: `[A 15, D 9]`

Tom, 2026-12-24 (the Niemeier job, item 4, step 2). Simple roots of `latA15D9`, computed outside Lean from its roots and
stored as `z = 2α = 2y + k v`, with the kernel's checks: each `y mod 2` is a codeword (`redC`), the step condition (for a
neighbour), the Gram matrix `zᵢ · zⱼ = 8 Cᵢⱼ` of `diagOf [A 15, D 9]` (`gramC`), and `C M = 16 · 1` (`invC`). So by
`FrameCert.rootClass` its roots are those of `[A 15, D 9]` and it has `rootClass` 7.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses.C7

open Matrix RH.WittRoots RH.Rank24Ladder RH.Rank24Ladder.RootComp RH.D16Rung RH.CodeLadder RH.PlaneJoins RH.NiemeierClasses
open RH.PlaneJoins (rL)

def csC : List RootComp := [A 15, D 9]

def yC : List (List ℤ) := [[0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, -1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [-1, 1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, -1, -1, -1, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0],
  [-1, 0, 0, -1, 0, -1, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0],
  [0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, -1, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 1, 1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0],
  [-1, 0, 0, -1, 0, -1, -1, 0, -1, 0, 1, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, -1, 0, -1, -1, 0, -1, 0, 0, -1, -1, -1, 0, 0, -1, -1, 0, 0, -1, -1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, -1, -1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, -1, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 1, -1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, -1, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, -1, 1, 0, 0, 0, 0]]

def kC' : List Bool := [false, false, false, true, false, true, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false]

def cC : List ℕ := [0, 19, 11, 2200, 2560, 2161, 68, 36, 36, 36, 40, 2584, 241, 80, 2738, 1152, 384, 256, 0, 256, 2304, 2560, 1536, 1536]

def mC : List (List ℤ) := [[15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [14, 28, 26, 24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [13, 26, 39, 36, 33, 30, 27, 24, 21, 18, 15, 12, 9, 6, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [12, 24, 36, 48, 44, 40, 36, 32, 28, 24, 20, 16, 12, 8, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [11, 22, 33, 44, 55, 50, 45, 40, 35, 30, 25, 20, 15, 10, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [10, 20, 30, 40, 50, 60, 54, 48, 42, 36, 30, 24, 18, 12, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [9, 18, 27, 36, 45, 54, 63, 56, 49, 42, 35, 28, 21, 14, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [8, 16, 24, 32, 40, 48, 56, 64, 56, 48, 40, 32, 24, 16, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [7, 14, 21, 28, 35, 42, 49, 56, 63, 54, 45, 36, 27, 18, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [6, 12, 18, 24, 30, 36, 42, 48, 54, 60, 50, 40, 30, 20, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [5, 10, 15, 20, 25, 30, 35, 40, 45, 50, 55, 44, 33, 22, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 36, 24, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [3, 6, 9, 12, 15, 18, 21, 24, 27, 30, 33, 36, 39, 26, 13, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 16, 16, 16, 16, 16, 16, 8, 8],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 32, 32, 32, 32, 32, 32, 16, 16],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 32, 48, 48, 48, 48, 48, 24, 24],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 32, 48, 64, 64, 64, 64, 32, 32],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 32, 48, 64, 80, 80, 80, 40, 40],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 32, 48, 64, 80, 96, 96, 48, 48],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 32, 48, 64, 80, 96, 112, 56, 56],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 16, 24, 32, 40, 48, 56, 36, 28],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 16, 24, 32, 40, 48, 56, 28, 36]]

def datC : LatData (rkL csC) where
  g := codeM 3
  v := vA15D9
  y a := rowOf yC a.val
  k a := kC'.getD a.val false
  c a := cC.getD a.val 0

theorem redC : ∀ a, datC.RedOk a := by decide +kernel

theorem divC : ∀ a, (4 : ℤ) ∣ ldot (datC.y a) datC.v := by decide +kernel

theorem gramC : ∀ a b, ldot (datC.z a) (datC.z b) = 8 * (diagOf csC).cartan a b := by decide +kernel

theorem invC : (diagOf csC).cartan * matOf mC = (16 : ℤ) • (1 : Matrix (Fin (rkL csC)) (Fin (rkL csC)) ℤ) := by
  decide +kernel

/-- The certificate. -/
noncomputable def certC : FrameCert (latA15D9) csC where
  α := datC.α
  mem _ := datC.mem_nbVN (redC _) (divC _)
  gram := datC.gram _ gramC
  M := matOf mC
  d := 16
  hd := by norm_num
  inv := invC

theorem comps_eq : (niemeier.get (7 : Fin 24)).comps = csC := by decide

/-- **The lattice of class 7 has the root system `[A 15, D 9]`**: `rootClass` 7. -/
theorem rootClassC : rootClass (latA15D9) 7 :=
  certC.rootClass (latA15D9_good) (by decide) (by rw [comps_eq]) (by rw [latA15D9_roots]; decide)

end RH.NiemeierClasses.C7

#print axioms RH.NiemeierClasses.C7.redC
#print axioms RH.NiemeierClasses.C7.gramC
#print axioms RH.NiemeierClasses.C7.invC
#print axioms RH.NiemeierClasses.C7.rootClassC
