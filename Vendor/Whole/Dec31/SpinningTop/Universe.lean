import Vendor.Whole.Dec31.SpinningTop.Root
import Vendor.Whole.Dec24.GravityLaw.BianchiNine

/-!
# Einstein's closed universe near the bang is one root, and every bounce reverses a sign

Tom, 2026-12-31: "Chase the bounces: Try the closed universe's whole row of bounces, not just one".

**`einstein_row`**: take a vacuum Bianchi IX universe, a solution of Einstein's equations on `t < t₀` whose volume grows, with no two of its three sides equal for all time. Then its scale factors, in units of length that grow toward the singularity, have a
limit `X` inside the cone (`RH.GravityLaw.BianchiNine.approach_inside_iff`), and that limit from the volume time `1` on is one root `s₀ + s₁ + s₂ = 0`:
* its direction at every later time is that of a matrix of whole numbers, `1` modulo `2`, applied to `s`;
* wherever it meets one wall, the root before and the root after differ by the sign of one of the two numbers of that wall.

**Triviality check.** It joins `approach` and `approach_inside_iff`, which are the tree's theorems on Einstein's equations, to `whole_row` and `cone_bounce_root`. It is about limits at the singularity, not about the solution at a finite time.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

open Filter Topology Real Set
open RH.GravityLaw RH.GravityLaw.BianchiNine
open RH.GravityLaw.DeWittWave (dewitt)

/-- **The whole row of Einstein's closed universe.** -/
theorem einstein_row {b : Fin 3 → ℝ → ℝ} {t₀ t₁ : ℝ} (hb : ∀ i, ContDiffOn ℝ 2 (b i) (Iio t₀)) (hV : IsVacuum (mixmasterMetric b) (eulerSlab (Iio t₀))) (ht₁ : t₁ < t₀)
    (h1 : 0 < ∑ i, deriv (b i) t₁) (hne : ∀ i j, i ≠ j → ∃ t < t₀, b i t ≠ b j t) :
    ∃ (ℓ : ℕ → ℝ) (X : Fin 3 → ℝ → ℝ), Tendsto ℓ atTop atTop ∧ BlowLimit b t₁ ℓ X ∧ ConeBilliard X ∧
      (∃ s : Fin 3 → ℝ, ∑ j, s j = 0 ∧ 0 < ∑ i, vel s i ∧ ∀ l, 1 ≤ l → ∃ (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (g : Equiv.Perm UpperHalfPlane) (r : ℝ) (M N : Matrix (Fin 3) (Fin 3) ℤ),
        WallWord F g ∧ 0 ≤ r ∧ (fun i => X i l) = F (fun i => X i 1 + vel s i * r) ∧ M = 1 + (2 : ℤ) • N ∧ ∑ j, act M s j = 0 ∧ F (vel s) = vel (act M s)) ∧
      ∀ l₀, 0 < l₀ → ∀ i, X i l₀ = 0 → (∀ j, j ≠ i → 0 < X j l₀) → ∃ ε > 0, ∃ s : Fin 3 → ℝ, ∑ j, s j = 0 ∧ vel s i ≤ 0 ∧
        (∀ l ∈ Icc (l₀ - ε) l₀, ∀ j, X j l = X j l₀ + vel s j * (l - l₀)) ∧
          ∀ l ∈ Icc l₀ (l₀ + ε), ∀ j, X j l = X j l₀ + vel (flipAt i s) j / (∑ k, vel (flipAt i s) k) * (l - l₀) := by
  obtain ⟨ℓ, X, hℓ, hX, hin⟩ := (approach_inside_iff hb hV ht₁ h1).2 hne
  have hC := ((approach hb hV ht₁ h1).2.2.2 ℓ X hℓ hX).1
  exact ⟨ℓ, X, hℓ, hX, hC, whole_row hC one_pos hin, fun l₀ hl i h0 hj => cone_bounce_root hC hl h0 hj⟩

end RH.SpinningTop
