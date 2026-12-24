import Vendor.Whole.Dec24.GravityLaw.BianchiNine
/-! Probe: how much `IsBilliard` says when the path is not inside the cone, or stands still. -/
namespace RH.GravityLaw.BianchiNine.Probe
open RH.GravityLaw RH.GravityLaw.BianchiNine RH.GravityLaw.DeWittWave Set

/-- On the corner ray `(0, 0, f)` every Lipschitz `f ≥ 0` is an `IsBilliard`. -/
theorem corner_any {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (h0 : ∀ τ, 0 ≤ f τ) (hf : ∀ s t, |f t - f s| ≤ K * |t - s|) :
    IsBilliard ![fun _ => 0, fun _ => 0, f] where
  nonneg τ _ i := by fin_cases i <;> simp [h0]
  lipschitz := ⟨K, fun s _ t _ i => by
    have : 0 ≤ K * |t - s| := by positivity
    fin_cases i <;> simp [hf, this]⟩
  free τ₀ _ h := absurd (h 0) (by simp)
  bounce τ₀ _ i _ h := by
    exfalso
    fin_cases i
    · exact absurd (h 1 (by decide)) (by simp)
    · exact absurd (h 0 (by decide)) (by simp)
    · exact absurd (h 0 (by decide)) (by simp)

/-- A path that stands still inside the walls is an `IsBilliard`. -/
theorem still {A : Fin 3 → ℝ} (hA : ∀ i, 0 < A i) : IsBilliard fun i _ => A i where
  nonneg _ _ i := (hA i).le
  lipschitz := ⟨0, fun s _ t _ i => by simp⟩
  free _ _ _ := ⟨1, one_pos, 0, by simp [dewitt], fun τ _ i => by simp⟩
  bounce _ _ i h _ := absurd h (hA i).ne'

#print axioms corner_any
#print axioms still
end RH.GravityLaw.BianchiNine.Probe
