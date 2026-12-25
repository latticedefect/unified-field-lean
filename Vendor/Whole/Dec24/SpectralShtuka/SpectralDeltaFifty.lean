import Vendor.Whole.Dec24.SpectralShtuka.SpectralTau47
import Vendor.Whole.Dec24.SpectralShtuka.SpectralLevels

/-!
# SpectralDeltaFifty: Deligne and Lehmer at every prime below 50

With `τ(23)`, …, `τ(47)` checked on the tree's `tau` (`SpectralTau47`) and the tree's values below 20, Deligne's bound and
`τ(p) ≠ 0` hold at every prime below 50 (Tom: "fix the thing use sage or something"). So there Δ's local factor has its
zeros on `Re s = ½` (`delta_local_rh_lt_fifty`), Δ's Satake ratios are admissible for Beal's bound
(`delta_admissible_lt_fifty`), and Δ's angles at any distinct primes below 50 are linearly independent with `π`
(`delta_phases_lt_fifty`), extending the tree's `deltaAngles_lt_twenty_linearIndependent` from 8 primes to 15.
-/

set_option autoImplicit false

namespace RH.SpectralShtuka

open RH.Rank16Holonomy

/-- The primes below `50`. -/
def primesBelowFifty : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47}

theorem mem_primesBelowFifty {p : ℕ} (h : p ∈ primesBelowFifty) :
    p ∈ primesBelowTwenty ∨ p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 := by
  simp only [primesBelowFifty, primesBelowTwenty, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  omega

theorem prime_of_mem_primesBelowFifty {p : ℕ} (h : p ∈ primesBelowFifty) : p.Prime := by
  rcases mem_primesBelowFifty h with h | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_of_mem_primesBelowTwenty h
  all_goals norm_num

/-- **Deligne's bound at every prime below `50`**, from the checked values of `τ`. -/
theorem tau_sq_le_lt_fifty {p : ℕ} (h : p ∈ primesBelowFifty) : (tau p : ℝ) ^ 2 ≤ 4 * (p : ℝ) ^ 11 := by
  rcases mem_primesBelowFifty h with h | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tau_sq_le_lt_twenty h
  · rw [tau_twentythree]; norm_num
  · rw [tau_twentynine]; norm_num
  · rw [tau_thirtyone]; norm_num
  · rw [tau_thirtyseven]; norm_num
  · rw [tau_fortyone]; norm_num
  · rw [tau_fortythree]; norm_num
  · rw [tau_fortyseven]; norm_num

/-- **Lehmer at every prime below `50`**: `τ(p) ≠ 0`. -/
theorem tau_ne_zero_lt_fifty {p : ℕ} (h : p ∈ primesBelowFifty) : tau p ≠ 0 := by
  rcases mem_primesBelowFifty h with h | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tau_ne_zero_lt_twenty h
  · rw [tau_twentythree]; norm_num
  · rw [tau_twentynine]; norm_num
  · rw [tau_thirtyone]; norm_num
  · rw [tau_thirtyseven]; norm_num
  · rw [tau_fortyone]; norm_num
  · rw [tau_fortythree]; norm_num
  · rw [tau_fortyseven]; norm_num

/-- **Below `50`, Δ's local factor has its zeros on `Re s = ½`.** -/
theorem delta_local_rh_lt_fifty {p : ℕ} (h : p ∈ primesBelowFifty) :
    ∀ s : ℂ, RH.PhotonRenorm.heckePoly ((tau p : ℝ) / (p : ℝ) ^ 5) p s = 0 → s.re = 1 / 2 :=
  (deligne_at_iff_local_rh (prime_of_mem_primesBelowFifty h)).1 ((deligne_at_iff_sq p).2 (tau_sq_le_lt_fifty h))

/-- **Below `50`, Δ's Satake ratios are admissible for Beal's bound.** -/
theorem delta_admissible_lt_fifty {p : ℕ} (h : p ∈ primesBelowFifty) :
    ∀ α β : OAI.NumberTheory.Beal.Cyclic.Qbar, α + β = ((tau p : ℤ) : OAI.NumberTheory.Beal.Cyclic.Qbar) →
      α * β = (((p : ℤ) ^ 11 : ℤ) : OAI.NumberTheory.Beal.Cyclic.Qbar) →
        ∀ t ∈ ({α / β, β / α} : Finset OAI.NumberTheory.Beal.Cyclic.Qbar), t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 :=
  (lehmer_at_iff_admissible (prime_of_mem_primesBelowFifty h)).1 (tau_ne_zero_lt_fifty h)

/-- **Δ's angles at distinct primes below `50` are linearly independent with `π`.** -/
theorem delta_phases_lt_fifty {ι : Type*} [Fintype ι] (p : ι → ℕ) (hp : ∀ j, p j ∈ primesBelowFifty)
    (hinj : Function.Injective p) :
    LinearIndependent ℚ (fun o : Option ι => Option.elim o Real.pi
      (fun j => RH.PhaseIndependence.deltaAngle (p j))) := by
  refine RH.PhaseIndependence.deltaAngles_linearIndependent_of p (fun j => prime_of_mem_primesBelowFifty (hp j))
    hinj (fun j => ?_) (fun j => ?_)
  · have := tau_sq_le_lt_fifty (hp j)
    push_cast
    exact this
  · exact RH.PhaseIndependence.not_dvd_tau_sq (prime_of_mem_primesBelowFifty (hp j))
      ((deligne_at_iff_sq (p j)).2 (tau_sq_le_lt_fifty (hp j))) (tau_ne_zero_lt_fifty (hp j))

end RH.SpectralShtuka
