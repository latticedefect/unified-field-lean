import Vendor.Whole.Dec30.WaveSystem.TrackL1.TestSpace

/-!
# Wave system, track L1 (L6a): axiom check

`#print axioms` on every theorem of `WaveSystem/TrackL1/TestSpace.lean`. Proved means each line shows only `propext`,
`Classical.choice`, `Quot.sound`: no `sorryAx`, no new axiom.

Headline statements: **`even_test_space`** (the test space of the even sector at `Λ = T²`, for every grid with a square in
`inBoxes`), **`even_test_space_below_one`** (the grid `M = 10`, `J = 20`, below height `1`).
-/

-- 1. squares whose closed square lies in the open table
#print axioms RH.WaveSystem.TrackL1.mem_inBoxes
#print axioms RH.WaveSystem.TrackL1.inBoxes_lo
#print axioms RH.WaveSystem.TrackL1.cell_sub_cellcl
#print axioms RH.WaveSystem.TrackL1.isCompact_cellcl
#print axioms RH.WaveSystem.TrackL1.isClosed_cellcl
#print axioms RH.WaveSystem.TrackL1.cellcl_sub_table
#print axioms RH.WaveSystem.TrackL1.cellcl_height
-- 2. the modes and their number
#print axioms RH.WaveSystem.TrackL1.mem_modeSet
#print axioms RH.WaveSystem.TrackL1.modeSet_lo
#print axioms RH.WaveSystem.TrackL1.modeSet_spec
#print axioms RH.WaveSystem.TrackL1.card_modeSet
#print axioms RH.WaveSystem.TrackL1.quad1_card_ge
#print axioms RH.WaveSystem.TrackL1.boxSum_pos
#print axioms RH.WaveSystem.TrackL1.card_modeSet_ge
#print axioms RH.WaveSystem.TrackL1.cT_pos
#print axioms RH.WaveSystem.TrackL1.one_le_T0
#print axioms RH.WaveSystem.TrackL1.count_ge
-- 3. continuity, support, derivatives
#print axioms RH.WaveSystem.TrackL1.sn_left
#print axioms RH.WaveSystem.TrackL1.sn_right
#print axioms RH.WaveSystem.TrackL1.md_frontier
#print axioms RH.WaveSystem.TrackL1.continuous_ind_md
#print axioms RH.WaveSystem.TrackL1.continuous_cut_md
#print axioms RH.WaveSystem.TrackL1.cut_eq_zero
#print axioms RH.WaveSystem.TrackL1.support_cut
#print axioms RH.WaveSystem.TrackL1.tsupport_cut
#print axioms RH.WaveSystem.TrackL1.hasCompactSupport_cut
#print axioms RH.WaveSystem.TrackL1.tsupport_cut_table
#print axioms RH.WaveSystem.TrackL1.tsupport_cut_height
#print axioms RH.WaveSystem.TrackL1.hasDerivAt_sn
#print axioms RH.WaveSystem.TrackL1.hasDerivAt_md_x
#print axioms RH.WaveSystem.TrackL1.hasDerivAt_md_y
-- 4. the class in H
#print axioms RH.WaveSystem.TrackL1.stronglyMeasurable_cut
#print axioms RH.WaveSystem.TrackL1.norm_cut_md_le
#print axioms RH.WaveSystem.TrackL1.memLp_cut_tile
#print axioms RH.WaveSystem.TrackL1.tvec
#print axioms RH.WaveSystem.TrackL1.coeFn_tvec
#print axioms RH.WaveSystem.TrackL1.norm_tvec_sq
#print axioms RH.WaveSystem.TrackL1.tvec_add
#print axioms RH.WaveSystem.TrackL1.tvec_smul
#print axioms RH.WaveSystem.TrackL1.tmap
-- 5. mass and energy
#print axioms RH.WaveSystem.TrackL1.mass_ge
#print axioms RH.WaveSystem.TrackL1.tenergy_eq
#print axioms RH.WaveSystem.TrackL1.tenergy_le
#print axioms RH.WaveSystem.TrackL1.tvec_eq_zero
-- 6. the test space and an orthonormal basis
#print axioms RH.WaveSystem.TrackL1.cut_extA
#print axioms RH.WaveSystem.TrackL1.tvec_extA
#print axioms RH.WaveSystem.TrackL1.mem_testSpace
#print axioms RH.WaveSystem.TrackL1.tvec_mem_testSpace
#print axioms RH.WaveSystem.TrackL1.testSpace_eq
#print axioms RH.WaveSystem.TrackL1.injective_tmap_extA
#print axioms RH.WaveSystem.TrackL1.finiteDimensional_testSpace
#print axioms RH.WaveSystem.TrackL1.finrank_testSpace
#print axioms RH.WaveSystem.TrackL1.exists_orthonormal
-- 7. Green's identity
#print axioms RH.WaveSystem.TrackL1.green_test
-- 8, 9. the test space at Λ = T², and below height one
#print axioms RH.WaveSystem.TrackL1.even_test_space
#print axioms RH.WaveSystem.TrackL1.mem_inBoxes_ten
#print axioms RH.WaveSystem.TrackL1.height_ten
#print axioms RH.WaveSystem.TrackL1.even_test_space_below_one
