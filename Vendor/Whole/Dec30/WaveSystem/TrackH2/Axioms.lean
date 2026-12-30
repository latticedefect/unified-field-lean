import Vendor.Whole.Dec30.WaveSystem.TrackH2.Pole

/-!
# Wave system, the `⇒` half, Track H2: axiom check

`#print axioms` on every theorem and definition of `WaveSystem/TrackH2/` (modules `LineGen`, `ScatRes`, `Gram`, `AtOne`,
`Pole`). Proved means each line shows only `propext`, `Classical.choice`, `Quot.sound`: no `sorryAx`, no new axiom.

The headline statements, all for every `s₀` with `Re s₀ > ½` (and `s₀ ≠ 1` where stated):
* **`inner_resL_scat_eq`**: `⟪resL s₀, scat g⟫ = φ(s₀) ⟪resL s₀, g⟫` for `g ∈ L²(−∞, 0]`, `⟪expL, g⟫ = 0`, `s₀ ≠ 1`.
* **`inner_resL_resL`** (`⟪resL a, resL b⟫ = (a + b̄ − 1)⁻¹`), **`resL_one`** (`resL 1 = expL`), **`exists_g_ne`**,
  **`phiT_eq_zero_of_orth`**, **`orth_iff_phiT_eq_zero`**.
* **`inner_expL_scat_gT`** (`⟪expL, scat gT⟫ = 3/(4π)`), **`exists_g_expL`**, **`not_orth_one`**, `scat_not_keep`.
* **`pole_of_phi_zero`**, **`pole_of_orth`**, **`modular_of_orth`** (`ModularSpectrum`'s right side from the orthogonality).

**Non-triviality** (the two `example`s at the end): `gT ≠ 0`, and `⟪resL 2, scat gT⟫ = φ(2)/12 ≠ 0`, so the identity of
`inner_resL_scat_eq` relates nonzero numbers and the hypotheses of `exists_g_ne`, `exists_g_expL` are met by a nonzero vector.

What is not here: nothing beyond the module docstrings' "What is not here".
-/

-- LineGen.lean
#print axioms RH.WaveSystem.TrackH2.resPhi_eq_gen
#print axioms RH.WaveSystem.TrackH2.norm_resPhi_far
#print axioms RH.WaveSystem.TrackH2.norm_resPhi_half
#print axioms RH.WaveSystem.TrackH2.norm_resPhi_horiz
#print axioms RH.WaveSystem.TrackH2.resF_pole
#print axioms RH.WaveSystem.TrackH2.norm_resF_far_gen
#print axioms RH.WaveSystem.TrackH2.res_line_eq_line_gen
#print axioms RH.WaveSystem.TrackH2.res_line_eq_zero_gen

-- ScatRes.lean
#print axioms RH.WaveSystem.TrackH2.inner_sub_fourier
#print axioms RH.WaveSystem.TrackH2.inner_resL_sub_profL
#print axioms RH.WaveSystem.TrackH2.inner_resL_scat_eq
#print axioms RH.WaveSystem.TrackH2.inner_resL_scat_eq_zero_of_phiT

-- Gram.lean
#print axioms RH.WaveSystem.TrackH2.inner_resL_resL
#print axioms RH.WaveSystem.TrackH2.one_re_gt
#print axioms RH.WaveSystem.TrackH2.two_re_gt
#print axioms RH.WaveSystem.TrackH2.resL_one
#print axioms RH.WaveSystem.TrackH2.gT
#print axioms RH.WaveSystem.TrackH2.gT_mem
#print axioms RH.WaveSystem.TrackH2.inner_expL_gT
#print axioms RH.WaveSystem.TrackH2.inner_resL_gT
#print axioms RH.WaveSystem.TrackH2.inner_resL_gT_ne
#print axioms RH.WaveSystem.TrackH2.exists_g_ne
#print axioms RH.WaveSystem.TrackH2.phiT_eq_zero_of_orth
#print axioms RH.WaveSystem.TrackH2.ne_half_of_re
#print axioms RH.WaveSystem.TrackH2.phi_eq_zero_of_orth
#print axioms RH.WaveSystem.TrackH2.orth_iff_phiT_eq_zero

-- AtOne.lean
#print axioms RH.WaveSystem.TrackH2.ofReal_re_gt
#print axioms RH.WaveSystem.TrackH2.inner_resL_scat_gT
#print axioms RH.WaveSystem.TrackH2.norm_resL_sub_expL_sq
#print axioms RH.WaveSystem.TrackH2.gram_le
#print axioms RH.WaveSystem.TrackH2.norm_resL_sub_expL_le
#print axioms RH.WaveSystem.TrackH2.norm_sub_inner_le
#print axioms RH.WaveSystem.TrackH2.inner_expL_scat_gT
#print axioms RH.WaveSystem.TrackH2.inner_expL_scat_gT_ne
#print axioms RH.WaveSystem.TrackH2.exists_g_expL
#print axioms RH.WaveSystem.TrackH2.not_orth_one
#print axioms RH.WaveSystem.TrackH2.scat_not_keep

-- Pole.lean
#print axioms RH.WaveSystem.TrackH2.completed_two_mul_ne
#print axioms RH.WaveSystem.TrackH2.completed_eq_zero_of_phi
#print axioms RH.WaveSystem.TrackH2.re_lt_one_of_phi_zero
#print axioms RH.WaveSystem.TrackH2.pole_of_phi_zero
#print axioms RH.WaveSystem.TrackH2.ne_one_of_orth
#print axioms RH.WaveSystem.TrackH2.pole_of_orth
#print axioms RH.WaveSystem.TrackH2.modular_of_orth

namespace RH.WaveSystem.TrackH2

open scoped InnerProductSpace

/-- Non-triviality: `gT ≠ 0`. -/
example : gT ≠ 0 := by
  intro h
  apply inner_expL_scat_gT_ne
  rw [h, map_zero, inner_zero_right]

/-- Non-triviality: `⟪resL 2, scat gT⟫ = φ(2) ⟪resL 2, gT⟫ = φ(2)/12 ≠ 0`. -/
example : ⟪TrackG1.resL 2 two_re_gt, TrackF2.scat gT⟫_ℂ ≠ 0 := by
  rw [inner_resL_scat_eq two_re_gt (by norm_num) gT_mem inner_expL_gT]
  refine mul_ne_zero ?_ (inner_resL_gT_ne two_re_gt (by norm_num))
  rw [TrackD2.phiT_of_ne (ne_half_of_re two_re_gt)]
  unfold RH.Paths.Scattering.phi
  exact div_ne_zero (RH.Paths.Scattering.Λ_ne_zero_of_one_le_re (by norm_num)) (completed_two_mul_ne two_re_gt)

end RH.WaveSystem.TrackH2
