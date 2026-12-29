import Vendor.Whole.Dec29.TowerShape.Levels
import Vendor.Whole.Dec29.DeuringCount.DeuringClosed
import Vendor.Whole.Dec29.EichlerSelberg.TowerOne

/-!
# `τ`'s tower over every `𝔽_{pⁿ}`: `TowerLefschetz p` and `TowerShape p`

Tom, 2026-12-29: "Prove TowerShape". Route: `dag/plans/2026-12-29_towershape_route.md`.

* **`towerLefschetz_of_inputs`**: from the two curve inputs over `𝔽_q`, Deuring's upper bound at the traces prime to `p`
  (`hU`) and the supersingular facts (`hss`: the traces `p ∣ t` that occur have `t² ∈ {0, q, 4q}`; `hMe`, `hMo`: the
  supersingular models are `(q − 1)·d_p` for `n` even and `(q − 1)·M_p` for `n` odd), every class-number input being proved
  (`Levels.lean`), `TowerLefschetz p` holds: `towerSum p n = (pⁿ − 1)(−1 − (γ₁ⁿ + γ₂ⁿ))`, `γ₁ + γ₂ = τ(p)`, `γ₁γ₂ = p¹¹`.
  The `𝔽_p` input of `hMo` is Deuring's count at `t = 0` (`RH.DeuringCount.deuringCount_proved`).
-/

set_option autoImplicit false

noncomputable section

open Finset RH.WeilES RH.LefschetzTau RH.TowerCancellation

namespace RH.TowerShape

variable (p : ℕ) [hp : Fact p.Prime]

/-- **`τ`'s tower from the curve inputs over `𝔽_q`.** -/
theorem towerLefschetz_of_inputs (h5 : 5 ≤ p)
    (hU : ∀ n, 1 ≤ n → ∀ t : ℤ, ¬ (p : ℤ) ∣ t → t ^ 2 < 4 * (p : ℤ) ^ n →
      ((models p n t).card : ℚ) ≤ ((p : ℚ) ^ n - 1) / 2 * hurwitzH (4 * ((p ^ n : ℕ) : ℤ) - t ^ 2).toNat)
    (hss : ∀ n, 1 ≤ n → ∀ t : ℤ, (p : ℤ) ∣ t → (models p n t).Nonempty →
      t ^ 2 = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨ t ^ 2 = 4 * (p : ℤ) ^ n)
    (hMe : ∀ n, 1 ≤ n → Even n →
      ∑ t ∈ (hrc (p ^ n)).filter (fun t => (p : ℤ) ∣ t), ((models p n t).card : ℚ) ≤ ((p : ℚ) ^ n - 1) * dp p)
    (hMo : ∀ n, Odd n →
      (∑ t ∈ (hrc (p ^ n)).filter (fun t => (p : ℤ) ∣ t), ((models p n t).card : ℚ)) * ((p : ℚ) - 1) =
        ((p : ℚ) ^ n - 1) * ((modelsWithTrace p 0).card : ℚ)) :
    TowerLefschetz p := by
  intro n hn
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  -- Deuring over `𝔽_q`, exact
  have hexact : ∀ t : ℤ, ¬ (p : ℤ) ∣ t → t ^ 2 < 4 * (p : ℤ) ^ n →
      ((models p n t).card : ℚ) = ((p : ℚ) ^ n - 1) / 2 * hurwitzH (4 * ((p ^ n : ℕ) : ℤ) - t ^ 2).toNat := by
    rcases Nat.even_or_odd n with he | ho
    · have hn2 : 2 ≤ n := by obtain ⟨j, rfl⟩ := he; omega
      exact exact_of_mass p n h5 hn (dp p) (hU n hn) (hMe n hn he)
        (ord_zero_even p h5 (hKH_level p) hn2 he)
    · have hD := RH.DeuringCount.deuringCount_proved (p := p) h5
      have h0 : ((modelsWithTrace p 0).card : ℚ) = ((p : ℚ) - 1) / 2 * hurwitzH (4 * p) := by
        have := hD 0 ((mem_hasseRange p 0).2 (by positivity))
        rw [this]
        congr 2
      have hM : ∑ t ∈ (hrc (p ^ n)).filter (fun t => (p : ℤ) ∣ t), ((models p n t).card : ℚ) ≤
          ((p : ℚ) ^ n - 1) * (hurwitzH (4 * p) / 2) := by
        have h := hMo n ho
        rw [h0] at h
        have hp0 : (p : ℚ) - 1 ≠ 0 := by linarith
        have : ∑ t ∈ (hrc (p ^ n)).filter (fun t => (p : ℤ) ∣ t), ((models p n t).card : ℚ) =
            ((p : ℚ) ^ n - 1) * (hurwitzH (4 * p) / 2) := by
          field_simp at h ⊢
          linear_combination h
        exact this.le
      exact exact_of_mass p n h5 hn (hurwitzH (4 * p) / 2) (hU n hn) hM
        (by rw [ord_zero_odd p h5 (hKH_level p) ho]; ring)
  -- the tower at level `pⁿ`
  have htower := tower_of p n h5 hn (T p) (hES2_level p) (hES4_level p) (hτ_level p) hexact (hss n hn)
  have hps := powSum_eq_tau p n hn
  have key : (towerSum p n : ℚ) = ((((p : ℤ) ^ n - 1) * (-1 - powSum (RH.Rank16Holonomy.tau p) ((p : ℤ) ^ 11) n) : ℤ) : ℚ) := by
    rw [htower, hps]
    simp only [T]
    split_ifs <;> push_cast <;> ring
  exact_mod_cast key

end RH.TowerShape
