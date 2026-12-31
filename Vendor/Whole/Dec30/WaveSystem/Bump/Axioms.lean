import Vendor.Whole.Dec30.WaveSystem.Bump.Exists

/-!
# Bumps: axiom check

`#print axioms` on the headline statements of the bump chain (`Bump/EvenExt`, `Cusp`, `Compact`, `EvenCoeff`, `Laplace`,
`Exists`). Proved means each line shows only `propext`, `Classical.choice`, `Quot.sound`: no `sorryAx`, no new axiom.

* **`KopB_ae`**, **`KopB_symm`**, **`KopB_hb`** (the smoothing operator of any bump; on `hb` it is C2's `KopE`);
* **`KopB_mem_cusp`**, **`PopCB_compact`**, **`exists_cusp_eigenB`** (it keeps the cusp forms; its square is compact there);
* **`evenCoeffL2_eigenB`**, **`KopB_LopB`**, **`LopB_mem_cusp`**, **`KopB_HopE`**, **`LopB_HopE`**, **`HopE_KopB_mem_cusp`**;
* **`noEscape_of_jointB`**, **`exists_joint_in_eigenspaceB`**, **`exists_evenWaveB`** (an even Hecke–Maaß wave from any bump
  that does not kill a cusp form).

| tree | names | what it is |
|---|---|---|
| `Bump/` | the modules above | the chain for any bump |
-/

-- EvenExt.lean
#print axioms RH.WaveSystem.Bump.KopB
#print axioms RH.WaveSystem.Bump.KopB_ae
#print axioms RH.WaveSystem.Bump.KopB_symm
#print axioms RH.WaveSystem.Bump.gradB_sq
#print axioms RH.WaveSystem.Bump.KopB_hb

-- Cusp.lean
#print axioms RH.WaveSystem.Bump.psiB_ct_line
#print axioms RH.WaveSystem.Bump.KopB_mem_cusp
#print axioms RH.WaveSystem.Bump.KopB_starProjection
#print axioms RH.WaveSystem.Bump.tail_cuspB

-- Compact.lean
#print axioms RH.WaveSystem.Bump.QB_compact
#print axioms RH.WaveSystem.Bump.PopCB_compact
#print axioms RH.WaveSystem.Bump.finiteDimensional_eigenspace_PopCB
#print axioms RH.WaveSystem.Bump.exists_cusp_eigenB

-- EvenCoeff.lean
#print axioms RH.WaveSystem.Bump.evenCoeffL2_psiB
#print axioms RH.WaveSystem.Bump.evenCoeffL2_eigenB

-- Laplace.lean
#print axioms RH.WaveSystem.Bump.LopB
#print axioms RH.WaveSystem.Bump.KopB_LopB
#print axioms RH.WaveSystem.Bump.LopB_mem_cusp
#print axioms RH.WaveSystem.Bump.KopB_HopE
#print axioms RH.WaveSystem.Bump.LopB_HopE
#print axioms RH.WaveSystem.Bump.HopE_KopB_mem_cusp

-- Exists.lean
#print axioms RH.WaveSystem.Bump.lap_of_eigenB
#print axioms RH.WaveSystem.Bump.hecke_of_eigenB
#print axioms RH.WaveSystem.Bump.evenWave_of_jointB
#print axioms RH.WaveSystem.Bump.noEscape_of_jointB
#print axioms RH.WaveSystem.Bump.exists_joint_in_eigenspaceB
#print axioms RH.WaveSystem.Bump.exists_evenWaveB
