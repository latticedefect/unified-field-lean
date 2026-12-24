import Vendor.Whole.Dec24.GravityLaw.Linearised
/-! Restatements of the targets, each closed from the module only. -/
open RH.GravityLaw RH.GravityLaw.Linearised
noncomputable section
-- 2: C4 vector field, Minkowski, derivative of the folder's ricci
example {ξ : Coord 4 → Coord 4} (hξ : ∀ a, ContDiff ℝ 4 fun q => ξ q a) (p : Coord 4) (k j : Fin 4) :
    HasDerivAt (fun ε : ℝ => ricci (fun q => Calculus.minkowski 4 q + ε • symGrad ξ q) k j p) 0 0 :=
  hasDerivAt_ricci_symGrad (E := eta 4) eta_det_ne eta_isSymm
    (fun a => (hξ a).contDiffAt.of_le (by norm_num)) k j
-- 5a: the tt equation alone is Poisson's equation
example {U : Coord 3 → ℝ} {p : Coord 4} (hU : ContDiffAt ℝ 2 U (space p)) (ρ : Coord 3 → ℝ) (κ : ℝ) :
    HasDerivAt (fun ε => einsteinTensor (newtonMetric U ε) 0 0 p - κ * dust U ρ ε p 0 0) 0 0 ↔
      laplacian U (space p) = κ / 2 * ρ (space p) := by
  have h := (hasDerivAt_einstein_newton hU 0 0).fun_sub ((hasDerivAt_dust U ρ p 0 0).const_mul κ)
  simp only [and_self, if_true] at h
  constructor
  · intro h0; have := h.unique h0; linarith
  · intro hP; exact h.congr_deriv (by rw [hP]; ring)
-- 3: planar waves off the cone are gauge; the hypothesis is met by k null
example : Module.finrank ℂ (Graviton (toC ![-1, 0, 0, 1])) = 2 := finrank_graviton isNull_example
-- 5b: the hypotheses of newton_acceleration are met, with its conclusion
example {U : Coord 3 → ℝ} {x : Coord 4} (hU : ContDiffAt ℝ 2 U (space x)) :
    ∃ γ : ℝ → ℝ → Coord 4, ∀ i : Fin 3,
      Filter.Tendsto (fun ε => deriv (fun u => deriv (fun s => γ ε s i.succ) u) 0 / ε)
        (nhdsWithin 0 {0}ᶜ) (nhds (-coordPartial i U (space x))) := by
  obtain ⟨γ, h1, h2, h3⟩ := exists_newton_family U x
  exact ⟨γ, fun i => newton_acceleration hU (Filter.Eventually.of_forall h1)
    (by simp only [h2]; exact tendsto_const_nhds) (fun i => by simp only [h3]; exact tendsto_const_nhds) i⟩
end
