import Vendor.Whole.Dec24.GravityLaw.MyersPerryVacuum
open RH.GravityLaw RH.GravityLaw.MyersPerryVacuum
-- one constant (genuinely Killing) field per radius R, null on r = R iff R is a zero of the horizon function
example {n : ℕ} (μ : ℝ) (a : Fin n → ℝ) (c : SphereChart n) (R : ℝ) (hR : R ≠ 0) :
    IsKilling (mpMetric μ a c) (fun _ => orbit 1 (mpOm a R)) Set.univ ∧
    ∀ p, lat p ∈ c.W → p (iR n) = R → (quad (mpMetric μ a c) p (orbit 1 (mpOm a R)) = 0 ↔ (∏ i, (R ^ 2 + a i ^ 2)) - μ * R = 0) :=
  ⟨isKilling_orbit μ a c 1 _, fun p hp h => by
    have := generator_null_iff μ a c hp (by rw [h]; exact hR); rw [h] at this; exact this⟩
-- the domain is inhabited for three spins, and the vacuum theorem has no hypothesis beyond it
example (μ : ℝ) (a : Fin 3 → ℝ) : ∃ p ∈ mpDomain μ a (hemi 3 1 (one_pow 2)), ∀ k j, ricci (mpMetric μ a (hemi 3 1 (one_pow 2))) k j p = 0 := by
  obtain ⟨p, hp, _⟩ := exterior_nonempty (by norm_num) μ a 0
  exact ⟨p, hp, mpMetric_isVacuum μ a _ p hp⟩
#print axioms mpMetric_isVacuum
