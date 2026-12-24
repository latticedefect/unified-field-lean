-- MOVED from intake/raw/plans_2026-11-17/ym_gap_newer/scratch/Tables.lean (whole file; the imports are the built modules, the
-- namespace `RH.YMGapNewer.Scratch` is `RH.YMGapNewer.Tables`, and the `#print axioms` lines are dropped).
import Vendor.Nov17.LatticeClasses
import Vendor.Whole.Nov17.YmGapNewer.Level23
import Definitions.Def_RH_Thesis_Ramanujan167
import Vendor.Nov01.RicciBrandt.BrandtMatrix167
import Vendor.Whole.Nov07.MonsterFlip

/-! ym_gap's tables are rh-lean's frozen matrices, in the same order of the classes (written 2026-11-17 as a quick test). -/

namespace RH.YMGapNewer.Tables

/-- ym_gap's `B₂(167)` is rh-lean's frozen `RH.Thesis.Ramanujan167.brandt167`, entry by entry. -/
theorem brandt167_eq_frozen :
    Matrix.of (fun i j : Fin 15 => ((YangMills.brandt167 i j : ℕ) : ℤ)) = RH.Thesis.Ramanujan167.brandt167 := by decide +kernel

/-- ym_gap's masses at 167 are rh-lean's frozen `RH.Thesis.Ramanujan167.mass167`. -/
theorem mass167_eq_frozen : ∀ i, (YangMills.mass167 i : ℤ) = RH.Thesis.Ramanujan167.mass167 i := by
  decide +kernel

/-- ym_gap's `B₂(167)` against the thesis framework's frozen `RH.Thesis.Framework.Brandt.B167`. -/
theorem brandt167_eq_framework :
    Matrix.of (fun i j : Fin 15 => ((YangMills.brandt167 i j : ℕ) : ℤ)) = RH.Thesis.Framework.Brandt.B167 := by decide +kernel

/-- ym_gap's `B₃(167)` against the sealed `RH.Thesis.Framework.Brandt.B3_167`. -/
theorem brandt167_three_eq_sealed :
    Matrix.of (fun i j : Fin 15 => ((YangMills.brandt167_three i j : ℕ) : ℤ)) = RH.Thesis.Framework.Brandt.B3_167 := by decide +kernel

/-- ym_gap's `B₂(23)` against the sealed `MonsterFlip` table. -/
theorem brandt23_eq_sealed :
    Matrix.of (fun i j : Fin 3 => ((YangMills.Level23.brandt23 i j : ℕ) : ℤ)) = RH.MonsterFlip.brandt23 := by decide +kernel

end RH.YMGapNewer.Tables
