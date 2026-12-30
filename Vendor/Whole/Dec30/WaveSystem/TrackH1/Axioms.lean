import Vendor.Whole.Dec30.WaveSystem.TrackH1.Check

/-!
# Wave system, layer L5, Track H1: axiom check

`#print axioms` on every theorem and definition of `WaveSystem/TrackH1/` (modules `Truncate`, `FunEq`, `Eigen`, `Check`).
Proved means each line shows only `propext`, `Classical.choice`, `Quot.sound`: no `sorryAx`, no new axiom.

The headline statements: **`outRep_Z`** (the compressed wave group is truncated translation in the outgoing representation),
**`exists_const_of_shift`** (the functional equation `f(u − τ) = e^{μτ} f(u)` on `u < 0` forces `f = C e^{−μu}`),
**`re_neg_of_memLp`**, **`eigen_exp`** (every eigenvector of `Z` has outgoing representation `C · resL (½ − μ̄)`, `C ≠ 0`,
`Re μ < 0`), **`Z_of_outRep_eq`** (the converse), **`isEigen_iff`**, **`expVec_mem_K_iff`**, **`isEigen_iff_orth`** (the `⇒` half
reduced to `resL (½ − μ̄) ⊥ scat (L²(−∞, 0] ∩ expLᗮ)`), **`expVec_eq_resVec`**, **`Z_resVec_of_general`**,
**`exists_isEigen_hardy`** (the checks).

What is not here: nothing beyond the module docstrings' "What is not here".
-/

-- Truncate.lean
#print axioms RH.WaveSystem.TrackH1.K_le_Dm_orth
#print axioms RH.WaveSystem.TrackH1.outRep_mem_DmL2
#print axioms RH.WaveSystem.TrackH1.wave_sub_Z_mem_Dp
#print axioms RH.WaveSystem.TrackH1.outRep_Z

-- FunEq.lean
#print axioms RH.WaveSystem.TrackH1.exists_const_of_shift
#print axioms RH.WaveSystem.TrackH1.re_neg_of_memLp

-- Eigen.lean
#print axioms RH.WaveSystem.TrackH1.half_lt_re_of
#print axioms RH.WaveSystem.TrackH1.conj_half
#print axioms RH.WaveSystem.TrackH1.resA_half_sub_conj
#print axioms RH.WaveSystem.TrackH1.eigen_exp
#print axioms RH.WaveSystem.TrackH1.Z_of_outRep_eq
#print axioms RH.WaveSystem.TrackH1.expVec
#print axioms RH.WaveSystem.TrackH1.outRep_expVec
#print axioms RH.WaveSystem.TrackH1.expVec_ne_zero
#print axioms RH.WaveSystem.TrackH1.expVec_mem_K_of_isEigen
#print axioms RH.WaveSystem.TrackH1.isEigen_of_expVec_mem_K
#print axioms RH.WaveSystem.TrackH1.isEigen_iff
#print axioms RH.WaveSystem.TrackH1.expVec_mem_K_iff
#print axioms RH.WaveSystem.TrackH1.isEigen_iff_orth

-- Check.lean
#print axioms RH.WaveSystem.TrackH1.re_rate_neg
#print axioms RH.WaveSystem.TrackH1.half_sub_conj_rate
#print axioms RH.WaveSystem.TrackH1.resL_congr
#print axioms RH.WaveSystem.TrackH1.expVec_eq_resVec
#print axioms RH.WaveSystem.TrackH1.Z_resVec_of_general
#print axioms RH.WaveSystem.TrackH1.exists_isEigen_hardy
