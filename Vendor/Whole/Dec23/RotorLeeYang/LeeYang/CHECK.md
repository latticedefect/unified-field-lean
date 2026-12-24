# Check of the LeeYang move (originals: commit 5e595429b)

1. Source: `intake/raw/scratch_rescue_2026-12-24/735210075411/` no longer exists on disk.
2. Build, with `Vendor/Whole/Dec24/GravityLaw/check.sh`: `...LeeYang.LeeYang` (imports the other 59) "Build completed successfully (8765 jobs)."; `...LeeYang.Joins` "Build completed successfully (9020 jobs).". `Solution.answer` and all 21 theorems of `Joins.lean` print `[propext, Classical.choice, Quot.sound]`.
3. All 60 originals of `leansrc/` were compared with the moved files by a full text diff, after rewriting the import lines.
   - 53 are identical.
   - 7 differ (`FirstZero`, `FlowCalc`, `HeatLimit`, `HeatOps`, `Moments`, `NoFirstZero`, `Phi4`): every change is inside a proof, except the added instance `LeeYang.spins_sfinite` in `Moments`. No statement differs and no declaration is gone.
   - No `sorry`, `admit`, `axiom` or `native_decide` in the folder. Nothing was deleted as a copy or a probe.
4. `leansrc/` held no notes or other files, so none was moved to a holding folder.

Open: `Vendor.lean` has no import line for these 61 modules (`sh scripts/mk_roots.sh` adds them).
The seven repaired files, `Joins.lean` and `PORT.md` were not committed when this was checked.
