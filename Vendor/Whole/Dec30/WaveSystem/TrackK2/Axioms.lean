import Vendor.Whole.Dec30.WaveSystem.TrackK2.Exists
import Vendor.Whole.Dec30.WaveSystem.TrackK2.HeckeCuspAll

/-!
# Wave system, Track K2: axiom check

`#print axioms` on every theorem and definition of `WaveSystem/TrackK2/` (modules `KernelCT`, `Laplace`, `HeckeE`, `HeckeCusp`,
`Joint`, `Exists`, `HeckeCuspAll`). Proved means each line shows only `propext`, `Classical.choice`, `Quot.sound`: no `sorryAx`,
no new axiom.

The headline statements:
* **`ct_opk`**, **`integral_opk_eq_zero`**, **`mem_cusp_of_rep`** (the constant term through any point-pair kernel; cusp forms
  from any even representative);
* **`LopE`**, **`KopE_LopE`**, **`LopE_mem_cusp`** (the even Laplacian);
* **`HopE`**, **`KopE_HopE`**, **`LopE_HopE`**, **`HopE_comm`** (the even Hecke operators);
* **`ct_heckeOp`**, **`HopE_KopE_mem_cusp`**, **`HopE_mem_cusp`** (`T_p` keeps the cusp forms);
* **`evenWave_of_joint`**, **`noEscape_of_joint`** (a joint eigenvector in `cusp` is an `EvenWave` with `EvenCoeffL2` and no
  escape of mass);
* **`exists_joint_in_eigenspace`**, **`evenWave_of_eigenvalue`** (every nonzero eigenvalue of `KopE²` on `cusp` carries one),
  **`exists_evenWave`** (conditional only on `∃ f ∈ cusp, KopE f ≠ 0`).

What is not here: `cusp ≠ ⊥` (the named input) and the even wave basis (see `Exists.lean`, "What is not here").
-/

-- KernelCT.lean
#print axioms RH.WaveSystem.TrackK2.measurable_kernel
#print axioms RH.WaveSystem.TrackK2.opk_tr
#print axioms RH.WaveSystem.TrackK2.integrable_prod
#print axioms RH.WaveSystem.TrackK2.integral_opk
#print axioms RH.WaveSystem.TrackK2.ct_opk
#print axioms RH.WaveSystem.TrackK2.integral_ct_eq_zero
#print axioms RH.WaveSystem.TrackK2.integral_opk_eq_zero
#print axioms RH.WaveSystem.TrackK2.tr_cpt
#print axioms RH.WaveSystem.TrackK2.ct_EE_zero
#print axioms RH.WaveSystem.TrackK2.opk_ct_zero
#print axioms RH.WaveSystem.TrackK2.opk_even
#print axioms RH.WaveSystem.TrackK2.mem_cusp_of_rep

-- Laplace.lean
#print axioms RH.WaveSystem.TrackK2.op2_eq_opk
#print axioms RH.WaveSystem.TrackK2.op2_even
#print axioms RH.WaveSystem.TrackK2.op2E_sq
#print axioms RH.WaveSystem.TrackK2.op2E_eq
#print axioms RH.WaveSystem.TrackK2.psiE_smooth2
#print axioms RH.WaveSystem.TrackK2.op2E_continuous
#print axioms RH.WaveSystem.TrackK2.memLp_op2E
#print axioms RH.WaveSystem.TrackK2.op2E_integrable
#print axioms RH.WaveSystem.TrackK2.op2E_add
#print axioms RH.WaveSystem.TrackK2.op2E_smul
#print axioms RH.WaveSystem.TrackK2.LopE
#print axioms RH.WaveSystem.TrackK2.LopE_ae
#print axioms RH.WaveSystem.TrackK2.EE_LopE
#print axioms RH.WaveSystem.TrackK2.KopE_LopE
#print axioms RH.WaveSystem.TrackK2.op2_ct_zero
#print axioms RH.WaveSystem.TrackK2.LopE_mem_cusp
#print axioms RH.WaveSystem.TrackK2.LopC
#print axioms RH.WaveSystem.TrackK2.LopC_apply
#print axioms RH.WaveSystem.TrackK2.KopC_LopC

-- HeckeE.lean
#print axioms RH.WaveSystem.TrackK2.per_of_even
#print axioms RH.WaveSystem.TrackK2.sq_gen_leE
#print axioms RH.WaveSystem.TrackK2.eLpNorm_gen_leE
#print axioms RH.WaveSystem.TrackK2.memLp_genE
#print axioms RH.WaveSystem.TrackK2.heckeOp_EE
#print axioms RH.WaveSystem.TrackK2.memLp_heckeE
#print axioms RH.WaveSystem.TrackK2.eLpNorm_hecke_leE
#print axioms RH.WaveSystem.TrackK2.HopE
#print axioms RH.WaveSystem.TrackK2.HopE_ae
#print axioms RH.WaveSystem.TrackK2.EE_HopE
#print axioms RH.WaveSystem.TrackK2.KopE_HopE
#print axioms RH.WaveSystem.TrackK2.LopE_HopE
#print axioms RH.WaveSystem.TrackK2.HopE_comm

-- HeckeCusp.lean
#print axioms RH.WaveSystem.TrackK2.periodic_slice
#print axioms RH.WaveSystem.TrackK2.pos_p
#print axioms RH.WaveSystem.TrackK2.up_cpt
#print axioms RH.WaveSystem.TrackK2.down_cpt
#print axioms RH.WaveSystem.TrackK2.integral_comp_mul_nat
#print axioms RH.WaveSystem.TrackK2.integral_sum_down
#print axioms RH.WaveSystem.TrackK2.ct_heckeOp
#print axioms RH.WaveSystem.TrackK2.slice_psiE
#print axioms RH.WaveSystem.TrackK2.ct_psiE_zero
#print axioms RH.WaveSystem.TrackK2.intervalIntegrable_psiE
#print axioms RH.WaveSystem.TrackK2.HopE_KopE_mem_cusp
#print axioms RH.WaveSystem.TrackK2.HopE_mem_cusp_of_eigen

-- Joint.lean
#print axioms RH.WaveSystem.TrackK2.KopE_inv_eigen
#print axioms RH.WaveSystem.TrackK2.rep_of_eigen
#print axioms RH.WaveSystem.TrackK2.even_const_mul
#print axioms RH.WaveSystem.TrackK2.lap_of_eigen
#print axioms RH.WaveSystem.TrackK2.hecke_of_eigen
#print axioms RH.WaveSystem.TrackK2.evenWave_of_joint
#print axioms RH.WaveSystem.TrackK2.noEscape_of_joint

-- Exists.lean
#print axioms RH.WaveSystem.TrackK2.HopEP
#print axioms RH.WaveSystem.TrackK2.exists_joint_in_eigenspace
#print axioms RH.WaveSystem.TrackK2.evenWave_of_eigenvalue
#print axioms RH.WaveSystem.TrackK2.exists_evenWave

-- HeckeCuspAll.lean
#print axioms RH.WaveSystem.TrackK2.slice_integrable_window
#print axioms RH.WaveSystem.TrackK2.slice_intervalIntegrable_ae
#print axioms RH.WaveSystem.TrackK2.ae_scale
#print axioms RH.WaveSystem.TrackK2.measurable_heckeOp_EE
#print axioms RH.WaveSystem.TrackK2.HopE_mem_cusp
#print axioms RH.WaveSystem.TrackK2.HopC
#print axioms RH.WaveSystem.TrackK2.HopC_apply
#print axioms RH.WaveSystem.TrackK2.KopC_HopC
#print axioms RH.WaveSystem.TrackK2.LopC_HopC
#print axioms RH.WaveSystem.TrackK2.HopC_comm
