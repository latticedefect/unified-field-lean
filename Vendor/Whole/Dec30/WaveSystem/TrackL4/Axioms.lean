import Vendor.Whole.Dec30.WaveSystem.TrackL4.Count

/-!
# Track L4 (L6d): the axioms of every theorem

`#print axioms` on every theorem of `Vendor/Whole/Dec30/WaveSystem/TrackL4/`. Proved means only `propext`,
`Classical.choice`, `Quot.sound`.

The results of L6d: Selberg's even count `even_cusp_count` (with the test vectors kept, `even_cusp_count_test`), infinitely many
even cusp forms `cusp_infinite`, and `cusp_ne_bot`, `exists_cusp_ne_zero`.
-/

-- Count.lean, the joins
#print axioms RH.WaveSystem.TrackL4.orthogonal_cusp
#print axioms RH.WaveSystem.TrackL4.mem_Hc_of_proj
#print axioms RH.WaveSystem.TrackL4.belowHeight_tvec
#print axioms RH.WaveSystem.TrackL4.pairE_tvec
#print axioms RH.WaveSystem.TrackL4.norm_pairE_tvec

-- Count.lean, the continuous share
#print axioms RH.WaveSystem.TrackL4.window_ge
#print axioms RH.WaveSystem.TrackL4.cont_share

-- Count.lean, Selberg's even count
#print axioms RH.WaveSystem.TrackL4.even_cusp_count_test
#print axioms RH.WaveSystem.TrackL4.even_cusp_count
#print axioms RH.WaveSystem.TrackL4.cusp_infinite
#print axioms RH.WaveSystem.TrackL4.cusp_ne_bot
#print axioms RH.WaveSystem.TrackL4.exists_cusp_ne_zero
