import Vendor.Whole.Dec24.GravityLaw.Evolution

/-! The six targets written out in raw form (quick test, not part of the tree's proof path). -/
open RH.GravityLaw.Evolution RH.BilliardBound MeasureTheory Complex
open UpperHalfPlane hiding I
open scoped InnerProductSpace ComplexConjugate

-- 1, one direction, raw
example (Ψ : ℝ → ℂ → ℂ) (h : IsWheelerDeWitt Ψ) (τ : ℝ) (z : ℂ) (hz : 0 < z.im) :
    deriv (fun t : ℝ => deriv (fun u : ℝ => (Real.exp (u / 2) : ℂ) * Ψ (Real.exp u) z) t) τ +
      (RH.Paths.Scattering.hypLap (fun w => (Real.exp (τ / 2) : ℂ) * Ψ (Real.exp τ) w) z -
        1 / 4 * ((Real.exp (τ / 2) : ℂ) * Ψ (Real.exp τ) z)) = 0 :=
  ((isWheelerDeWitt_iff Ψ).1 h).eq τ z hz

-- 2, on the modes themselves
example (F : WaveFamily) (j : ℕ) (s : ℝ) (hs : 0 < s) (h0 : F.mode (.inl j) ≠ 0) :
    0 < (I * (s : ℂ) ^ 2 * ∫ z : ℍ in tile,
      (conj ((s : ℂ) ^ (-(1 / 2 + (F.γ j : ℂ) * I)) * F.ψ j z) *
          deriv (fun t : ℝ => (t : ℂ) ^ (-(1 / 2 + (F.γ j : ℂ) * I)) * F.ψ j z) s -
        deriv (fun t : ℝ => conj ((t : ℂ) ^ (-(1 / 2 + (F.γ j : ℂ) * I)) * F.ψ j z)) s *
          ((s : ℂ) ^ (-(1 / 2 + (F.γ j : ℂ) * I)) * F.ψ j z))).re :=
  (F.kg_pos (Submodule.subset_span ⟨j, rfl⟩) h0 hs).2

-- 3 to 5 on an existing family, with an arbitrary sequence of waves
example {ψ : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {lam : ℕ → ℕ → ℂ} (h : ∀ j, HeckeWave (ψ j) (s j) (lam j))
    (ho : ∀ i j, i ≠ j → ∫ z in tile, conj (ψ i z) * ψ j z = 0) (j : ℕ) :
    (WaveFamily.ofSeq h ho).γ j = |(s j).im| ∧ (WaveFamily.ofSeq h ho).ψ j = ψ j := ⟨rfl, rfl⟩

example (F : WaveFamily) (f : F.space) (hf : ‖f‖ = 1) (τ : ℝ) :
    ∫⁻ z in tile, ‖(F.U τ f : H) z‖ₑ ^ 2 = 1 := by
  have := (F.born_probability hf τ).measure_univ
  rwa [born, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this

-- 6: the spectrum is not empty
example (F : WaveFamily) : (F.γ 0 : ℂ) ∈ pmapSpectrum F.energy := by
  rw [F.energy_spectrum.1]; exact subset_closure ⟨0, rfl⟩
