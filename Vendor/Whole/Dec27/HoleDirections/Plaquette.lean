import Vendor.Whole.Dec27.HoleDirections.Count

/-!
# Equal spins hold while the plaquette, gone round twice, has positive trace

Tom, 2026-12-27: "Write the join. One small Lean file: equal spins hold while ½tr(U²) > 0; nothing else touched".

A plane of a Myers–Perry hole that turns with the spin `b` at the horizon `r` is the SU(2) plaquette `U = (r + i b)/√(r² + b²)` (`RH.SharedLink.plane`). `Count.lean` finds that equal spins, pulled apart, are stable up to `b² = r²`. That sign is a trace.

* **`half_trace_twice`**: `½tr(U²) = (r² - b²)/(r² + b²)`.
* **`apart_is_plaquette`**: planes with the same plaquette `U`, pulled apart at fixed mass and fixed sum, have the value `½tr(U²)/(μ (r² + b²)) ∑ xᵢ²`, whatever the other planes are.
* **`equal_spins_hold`**: for `n ≥ 2` equal spins, every way to pull them apart is stable exactly when `½tr(U²) > 0`. `count_is_plaquette`: the size is the only unstable direction exactly when `½tr(U²) ≥ 0`.
* **`traces_are_heat`**, any spins: `∑ ½tr(Uᵢ²) = 2 κ r - (n - 1)`. **`hold_while_hot`**: so equal spins hold exactly while `κ r > (n - 1)/2`.

**Triviality check.** `½tr(U²) = 2 (½tr U)² - 1`, and `(½tr U)² = r²/(r² + b²)`. The content is `apart_value` and `temperature_is_plaquettes`; here they are read in one variable.

**What is not here.** That a lattice plaquette is such a plane: this is the reading of `GluedHole.lean`, no dynamics.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HoleDirections

open StatementsV3
open RH.GravityLaw.MyersPerryVacuum (horizonFn)
open RH.HoleComplexTime (kap)
open RH.SharedLink (plane c0 c0_mul c0_plane_sq sum_sq halfReTr_eq temperature_is_plaquettes)
open YMCentre.Compactified (halfReTr)
open Finset

variable {n : ℕ} {μ b r : ℝ}

/-- Twice round a plaquette: `½tr(U²) = 2 (½tr U)² - 1`. -/
theorem twice (U : SUN 2) : halfReTr (U * U) = 2 * c0 U ^ 2 - 1 := by
  rw [halfReTr_eq, c0_mul]; linarith [sum_sq U]

/-- **The plaquette of a plane, gone round twice.** -/
theorem half_trace_twice (hr : 0 < r) (b : ℝ) : halfReTr (plane r hr.ne' b * plane r hr.ne' b) = (r ^ 2 - b ^ 2) / (r ^ 2 + b ^ 2) := by
  have hD : r ^ 2 + b ^ 2 ≠ 0 := by positivity
  rw [twice, c0_plane_sq]; field_simp; ring

/-- It is positive exactly below `b² = r²`. -/
theorem trace_pos_iff (hr : 0 < r) (b : ℝ) : 0 < halfReTr (plane r hr.ne' b * plane r hr.ne' b) ↔ b ^ 2 < r ^ 2 := by
  have hD : 0 < r ^ 2 + b ^ 2 := by positivity
  rw [half_trace_twice hr, div_pos_iff_of_pos_right hD, sub_pos]

/-- **Planes with the same plaquette, pulled apart**: the value is `½tr(U²)`, up to a positive factor, whatever the other planes are. -/
theorem apart_is_plaquette {a : Fin n → ℝ} (hr : 0 < r) (hh : horizonFn μ a r = 0) (hκ : 0 < kap μ a r) {x : Fin n → ℝ} (hb : ∀ i, x i ≠ 0 → a i = b) (hx : ∑ i, x i = 0) :
    bend μ a r (0, x) = halfReTr (plane r hr.ne' b * plane r hr.ne' b) / (μ * (r ^ 2 + b ^ 2)) * ∑ i, x i ^ 2 := by
  have hμ := mu_pos hr hh
  have hD : r ^ 2 + b ^ 2 ≠ 0 := by positivity
  rw [apart_value hr hh hκ hb hx, half_trace_twice hr b]; field_simp

/-- **Equal spins hold together exactly while `½tr(U²) > 0`**: then, and only then, every way to pull them apart costs free energy. -/
theorem equal_spins_hold (hn : 2 ≤ n) (hr : 0 < r) (hh : horizonFn μ (fun _ : Fin n => b) r = 0) (hκ : 0 < kap μ (fun _ : Fin n => b) r) :
    (∀ x ∈ apart (univ : Finset (Fin n)), x ≠ 0 → 0 < bend μ (fun _ : Fin n => b) r (0, x)) ↔ 0 < halfReTr (plane r hr.ne' b * plane r hr.ne' b) := by
  have hμ := mu_pos hr hh
  have hc : 0 < μ * (r ^ 2 + b ^ 2) := by positivity
  have key : ∀ x ∈ apart (univ : Finset (Fin n)), x ≠ 0 → (0 < bend μ (fun _ : Fin n => b) r (0, x) ↔ 0 < halfReTr (plane r hr.ne' b * plane r hr.ne' b)) := fun x hx h0 => by
    rw [apart_is_plaquette hr hh hκ (fun _ _ => rfl) hx.2, mul_pos_iff_of_pos_right (sum_sq_pos h0), div_pos_iff_of_pos_right hc]
  refine ⟨fun h => ?_, fun h x hx h0 => (key x hx h0).2 h⟩
  -- there is a way to pull them apart
  have : NeZero n := ⟨by omega⟩
  have h1 := finrank_apart (B := (univ : Finset (Fin n))) ⟨0, mem_univ _⟩
  rw [card_univ, Fintype.card_fin] at h1
  obtain ⟨x, hx, h0⟩ := (apart (univ : Finset (Fin n))).exists_mem_ne_zero_of_ne_bot fun h2 => by rw [h2, finrank_bot] at h1; omega
  exact (key x hx h0).1 (h x hx h0)

/-- **The size is the only unstable direction exactly while `½tr(U²) ≥ 0`**, for two planes or more. -/
theorem count_is_plaquette (hn : 2 ≤ n) (hr : 0 < r) (hh : horizonFn μ (fun _ : Fin n => b) r = 0) (hκ : 0 < kap μ (fun _ : Fin n => b) r) :
    unstable μ (fun _ : Fin n => b) r = 1 ↔ 0 ≤ halfReTr (plane r hr.ne' b * plane r hr.ne' b) := by
  have hD : 0 < r ^ 2 + b ^ 2 := by positivity
  rw [half_trace_twice hr, le_div_iff₀ hD, zero_mul, sub_nonneg]
  refine ⟨fun h => ?_, count_slow (by omega) hr hh hκ⟩
  by_contra hb
  rw [count_fast (by omega) hr hh hκ (not_le.1 hb)] at h
  omega

/-- **The traces are the heat**, for any spins: `∑ ½tr(Uᵢ²) = 2 κ r - (n - 1)`. -/
theorem traces_are_heat {a : Fin n → ℝ} (hr : 0 < r) (hh : horizonFn μ a r = 0) : ∑ i, halfReTr (plane r hr.ne' (a i) * plane r hr.ne' (a i)) = 2 * (kap μ a r * r) - (n - 1) := by
  have h := temperature_is_plaquettes μ a hr.ne' hh
  simp only [twice]
  rw [sum_sub_distrib, ← mul_sum, ← h]
  simp; ring

/-- **Equal spins hold while the hole is hot**: `½tr(U²) > 0` exactly when `κ r > (n - 1)/2`. -/
theorem hold_while_hot (hn : 0 < n) (hr : 0 < r) (hh : horizonFn μ (fun _ : Fin n => b) r = 0) :
    0 < halfReTr (plane r hr.ne' b * plane r hr.ne' b) ↔ ((n : ℝ) - 1) / 2 < kap μ (fun _ : Fin n => b) r * r := by
  have h := traces_are_heat hr hh
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← mul_pos_iff_of_pos_left hn', h]
  constructor <;> intro h1 <;> linarith

end RH.HoleDirections

end

#print axioms RH.HoleDirections.twice
#print axioms RH.HoleDirections.half_trace_twice
#print axioms RH.HoleDirections.trace_pos_iff
#print axioms RH.HoleDirections.apart_is_plaquette
#print axioms RH.HoleDirections.equal_spins_hold
#print axioms RH.HoleDirections.count_is_plaquette
#print axioms RH.HoleDirections.traces_are_heat
#print axioms RH.HoleDirections.hold_while_hot
