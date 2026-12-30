import Vendor.Whole.Dec30.WaveSystem.TrackJ1.Decay
import Vendor.Whole.Dec30.WaveSystem.TrackJ1.Spectral

/-!
# Wave system, Track J1: axiom check

`#print axioms` on every theorem and definition of `WaveSystem/TrackJ1/` (modules `Decay`, `ConstantTerm`, `CuspInvariant`,
`Tail`, `Compact`, `Spectral`). Proved means each line shows only `propext`, `Classical.choice`, `Quot.sound`: no `sorryAx`, no
new axiom.

The headline statements: **`norm_Z_sq`**, **`tendsto_Z`** (every wave in `K` dies out), **`isEigen_re_neg`**; **`ct_op`**,
**`integral_op_eq_zero`** (the constant term passes through the smoothing operator), **`psiE_ct_zero`**, **`KopE_mem_cusp`**,
**`KopE_starProjection`**; **`tail_cusp`**; **`QE_near`**, **`QE_compact`**, **`PopC_compact`** (`KopE²` is compact on the even
cusp forms); **`cusp_eigenspaces_dense`**, **`finiteDimensional_eigenspace_KopC`**, **`exists_cusp_eigen`**, **`smooth_of_eigen`**.

What is not here: nothing beyond the module docstrings' "What is not here".
-/


-- Decay.lean
#print axioms RH.WaveSystem.TrackJ1.integrable_sq
#print axioms RH.WaveSystem.TrackJ1.norm_Z_sq
#print axioms RH.WaveSystem.TrackJ1.tendsto_tail
#print axioms RH.WaveSystem.TrackJ1.tendsto_Z
#print axioms RH.WaveSystem.TrackJ1.norm_Z_antitone
#print axioms RH.WaveSystem.TrackJ1.isEigen_re_neg
#print axioms RH.WaveSystem.TrackJ1.eq_zero_of_norm_Z

-- ConstantTerm.lean
#print axioms RH.WaveSystem.TrackJ1.tr
#print axioms RH.WaveSystem.TrackJ1.tr_det
#print axioms RH.WaveSystem.TrackJ1.coe_tr
#print axioms RH.WaveSystem.TrackJ1.tr_eq_cpt
#print axioms RH.WaveSystem.TrackJ1.continuous_tr
#print axioms RH.WaveSystem.TrackJ1.op_tr
#print axioms RH.WaveSystem.TrackJ1.measurable_kernel
#print axioms RH.WaveSystem.TrackJ1.integrable_prod
#print axioms RH.WaveSystem.TrackJ1.integral_op
#print axioms RH.WaveSystem.TrackJ1.integral_tr_eq
#print axioms RH.WaveSystem.TrackJ1.ct_op
#print axioms RH.WaveSystem.TrackJ1.integral_ct_eq_zero
#print axioms RH.WaveSystem.TrackJ1.integral_op_eq_zero

-- CuspInvariant.lean
#print axioms RH.WaveSystem.TrackJ1.cpt_add_one
#print axioms RH.WaveSystem.TrackJ1.cpt_neg
#print axioms RH.WaveSystem.TrackJ1.even_T
#print axioms RH.WaveSystem.TrackJ1.even_S
#print axioms RH.WaveSystem.TrackJ1.even_J
#print axioms RH.WaveSystem.TrackJ1.even_per
#print axioms RH.WaveSystem.TrackJ1.even_refl
#print axioms RH.WaveSystem.TrackJ1.integral_Ioo_eq
#print axioms RH.WaveSystem.TrackJ1.ct_full_eq
#print axioms RH.WaveSystem.TrackJ1.sym_of_even
#print axioms RH.WaveSystem.TrackJ1.psiE_ct_zero
#print axioms RH.WaveSystem.TrackJ1.KopE_mem_cusp
#print axioms RH.WaveSystem.TrackJ1.instCompleteCusp
#print axioms RH.WaveSystem.TrackJ1.instHasOrthogonalProjectionCusp
#print axioms RH.WaveSystem.TrackJ1.KopC
#print axioms RH.WaveSystem.TrackJ1.KopC_apply
#print axioms RH.WaveSystem.TrackJ1.KopC_symm
#print axioms RH.WaveSystem.TrackJ1.KopE_starProjection

-- Tail.lean
#print axioms RH.WaveSystem.TrackJ1.slice_even
#print axioms RH.WaveSystem.TrackJ1.mass_bound_even
#print axioms RH.WaveSystem.TrackJ1.mass_above_one
#print axioms RH.WaveSystem.TrackJ1.tail_cusp

-- Compact.lean
#print axioms RH.WaveSystem.TrackJ1.op_near_of_local
#print axioms RH.WaveSystem.TrackJ1.op_bound_of_local
#print axioms RH.WaveSystem.TrackJ1.local_EE
#print axioms RH.WaveSystem.TrackJ1.ellE
#print axioms RH.WaveSystem.TrackJ1.ellE_apply
#print axioms RH.WaveSystem.TrackJ1.ellE_continuous
#print axioms RH.WaveSystem.TrackJ1.uvecE
#print axioms RH.WaveSystem.TrackJ1.uvecE_inner
#print axioms RH.WaveSystem.TrackJ1.uvecE_continuous
#print axioms RH.WaveSystem.TrackJ1.QE
#print axioms RH.WaveSystem.TrackJ1.QE_apply
#print axioms RH.WaveSystem.TrackJ1.QE_inner
#print axioms RH.WaveSystem.TrackJ1.QE_symm
#print axioms RH.WaveSystem.TrackJ1.integrableOn_pairE
#print axioms RH.WaveSystem.TrackJ1.QE_near
#print axioms RH.WaveSystem.TrackJ1.QE_compact
#print axioms RH.WaveSystem.TrackJ1.QE_eq
#print axioms RH.WaveSystem.TrackJ1.PopC_compact

-- Spectral.lean
#print axioms RH.WaveSystem.TrackJ1.PopC
#print axioms RH.WaveSystem.TrackJ1.PopC_apply
#print axioms RH.WaveSystem.TrackJ1.PopC_symm
#print axioms RH.WaveSystem.TrackJ1.cusp_eigenspaces_dense
#print axioms RH.WaveSystem.TrackJ1.finiteDimensional_eigenspace_PopC
#print axioms RH.WaveSystem.TrackJ1.eigenspace_KopC_le
#print axioms RH.WaveSystem.TrackJ1.finiteDimensional_eigenspace_KopC
#print axioms RH.WaveSystem.TrackJ1.exists_cusp_eigen
#print axioms RH.WaveSystem.TrackJ1.smooth_of_eigen
