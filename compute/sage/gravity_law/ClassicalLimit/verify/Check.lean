import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit
open RH.GravityLaw.ClassicalLimit RH.BilliardBound RH.GravityLaw.WaveBasis
/-- a wave's parameter lies in the region of continuation (not at the junk point 1/2) -/
theorem wave_mem_extU {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) : s ∈ extU := by
  have h1 := wave_on_half_line (by exact_mod_cast h.smooth 2) h.walls h.finite_energy h.ne
    (fun q hq => h.lap ⟨q.1 + q.2 * Complex.I, mem_upper hq.2.2.1⟩)
  refine ⟨?_, fun h2 => h1.2.1 ?_⟩
  · show 0 < s.re
    rw [h1.1]; norm_num
  · rw [show s = 1 / 2 from h2]; norm_num
/-- the claim is not empty -/
theorem exists_zero : ∃ s ∈ extU, detPlus s = 0 := by
  obtain ⟨ψ, s, lam, h, -⟩ := exists_heckeWave
  exact ⟨s, wave_mem_extU h, detPlus_wave h⟩
/-- the hypothesis of the two open Props is satisfiable -/
example : ∃ (b : HilbertBasis ℕ ℂ H) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ), IsWaveBasis b ψ s lam := by
  obtain ⟨b, ψ, s, lam, h, -⟩ := exists_waveBasis
  exact ⟨b, ψ, s, lam, h⟩
#check @OddTraceFormula
#print RH.Horn.TraceData.Trace
#print axioms wave_mem_extU
#print axioms exists_zero
#print axioms len_orbOf
