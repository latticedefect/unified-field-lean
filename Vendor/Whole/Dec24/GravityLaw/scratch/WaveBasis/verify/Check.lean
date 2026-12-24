import Vendor.Whole.Dec24.GravityLaw.WaveBasis
open RH.GravityLaw.WaveBasis RH.BilliardBound MeasureTheory UpperHalfPlane
#print axioms diagOp_isSelfAdjoint
#print axioms lap_eq
#print axioms Hop_wave
#check @waves_span
#check @exists_waveBasis
#check @wave_spectral_theorem
#check @closure_lapOpOdd
#check @waves_le_finiteDimensional
-- the hypotheses of wave_spectral_theorem hold for some basis, so it is not empty
example : ∃ (b : HilbertBasis ℕ ℂ H) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ), IsWaveBasis b ψ s lam ∧
    IsSelfAdjoint (diagOp b fun j => 1 / 4 + (s j).im ^ 2) ∧
    lapOpOdd.closure = diagOp b (fun j => 1 / 4 + (s j).im ^ 2) := by
  obtain ⟨b, ψ, s, lam, hb, -⟩ := exists_waveBasis
  exact ⟨b, ψ, s, lam, hb, diagOp_isSelfAdjoint _ _, (closure_lapOpOdd hb).2⟩
-- the smooth domain is dense and the operator is not zero
example : ∃ x ∈ lapGraphOdd, x.1 ≠ 0 ∧ x.2 ≠ 0 := by
  obtain ⟨b, ψ, s, lam, hb, -⟩ := exists_waveBasis
  have h0 : b 0 ≠ 0 := b.orthonormal.ne_zero 0
  refine ⟨_, wave_mem_graph (hb 0), h0, smul_ne_zero ?_ h0⟩
  exact_mod_cast (by positivity : (1 / 4 + (s 0).im ^ 2 : ℝ) ≠ 0)
