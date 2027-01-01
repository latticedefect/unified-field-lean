import Vendor.Whole.Dec31.OneLoop.Transfer
import Vendor.Whole.Dec29.TwistedTorus.Waves
import Vendor.Whole.Dec30.SwapGrowth.SwapGrowth

/-!
# The one-loop mass of the twisted box between `log(1 + 2/l)` and `π/l`, and the tunnelling as the swap count

Tom, 2026-12-31: "Prove both".

* **`rapidity_sq_le`**: a boost with `y + 1/y = 2 + α` has rapidity `θ = log y` with `θ² ≤ α` (`2 cosh θ − 2 = 4 sinh²(θ/2) ≥ θ²`).
* **`one_loop_mass`**: on the twisted torus of side `l`, every mode is a boost of rapidity at least `log(1 + 2/l)` (`mode_rapidity`), and the half-turn wave
  round the small torus (`RH.TwistedTorus.Am_wave`, `slow_wave`: eigenvalue at most `(π/l)²`) has rapidity at most `π/l`. So the one-loop mass of the box
  lies between `log(1 + 2/l)` and `π/l`: it closes like `1/l`.
* **`splitting_is_swaps`**: the flux splitting of `Purity.lean` is the tree's swap count (`RH.SwapGrowth.swaps`, the number `n` of crossed units of
  't Hooft flux, the clog): `Zs(1) − Zs(−1) = Z1` and `n = artanh(Z1/Z0)` (`swaps_eq_artanh`).
* **`swaps_two_sided`**: so the tunnelling is pinned from both sides: `n ≥ ½ t e^{−2βl²}` (`swaps_floor`) and `Z1 ≤ e^{−βδ}` (`Z1_small`).

**What it teaches.** The twisted box has two scales. Its one-loop mass, the smallest boost of its transfer matrix, is of the order `1/l` and closes as the box
grows. Its tunnelling, the swaps between the flux sectors, is exponentially small in `β`, with a density that the tree's `SwapGrowth` follows when the sides
double (`long_gain`). The gap on `ℝ⁴` must come from the second as the box grows: `RH.SwapGrowth.thickness_decides`, `κ(2l) > κ(l)/4`, is where it is open.

**Not here.** Link 5 did not move. `κ(2l) > κ(l)/4`. The rate `δ` of `Z1_small` in terms of `l`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneLoop

open Real RH.TwistedTorus

/-- **A boost's rapidity squared is at most `α`**: for `y > 1` with `y + 1/y = 2 + α`, `(log y)² ≤ α`. -/
theorem rapidity_sq_le {y α : ℝ} (hy : 1 < y) (h : y + y⁻¹ = 2 + α) : log y ^ 2 ≤ α := by
  set θ := log y
  have hθ : 0 ≤ θ := log_nonneg hy.le
  have hc : y + y⁻¹ = 2 * cosh θ := by
    rw [cosh_eq, exp_log (by linarith), exp_neg, exp_log (by linarith)]; ring
  have hsq : cosh θ = 1 + 2 * sinh (θ / 2) ^ 2 := by
    rw [show θ = 2 * (θ / 2) by ring, cosh_two_mul, cosh_sq]; ring_nf
  have hs : θ / 2 ≤ sinh (θ / 2) := self_le_sinh_iff.2 (by linarith)
  have hs2 : (θ / 2) ^ 2 ≤ sinh (θ / 2) ^ 2 := pow_le_pow_left₀ (by linarith) hs 2
  nlinarith

/-- **The one-loop mass of the twisted box is between `log(1 + 2/l)` and `π/l`.** -/
theorem one_loop_mass {a l : ℕ} [NeZero a] [NeZero l] :
    (∀ c i, log (1 + 2 / (l : ℝ)) ≤ log (yOf ((Am_pos (a := a) (l := l) c).isHermitian.eigenvalues i))) ∧
      ∃ i, log (yOf ((Am_pos (a := a) (l := l) 0).isHermitian.eigenvalues i)) ≤ π / l := by
  refine ⟨fun c i => mode_rapidity c i, ?_⟩
  obtain ⟨i, hi⟩ := slow_wave (a := a) (l := l)
  refine ⟨i, ?_⟩
  set α := (Am_pos (a := a) (l := l) 0).isHermitian.eigenvalues i
  have hα : 0 < α := (Am_pos (a := a) (l := l) 0).eigenvalues_pos i
  obtain ⟨h1, h2⟩ := yOf_spec hα
  have hyy : yOf α + (yOf α)⁻¹ = 2 + α := by
    have : yOf α ≠ 0 := by linarith
    field_simp; linarith
  have hr := rapidity_sq_le h1 hyy
  have hl : (0 : ℝ) < l := by exact_mod_cast NeZero.pos l
  have hx : 0 ≤ π / l := by positivity
  have hθ : 0 ≤ log (yOf α) := log_nonneg h1.le
  nlinarith [sq_nonneg (log (yOf α) - π / l), sq_nonneg (log (yOf α) + π / l)]

/-- **The flux splitting is the swap count.** -/
theorem splitting_is_swaps {l : ℕ} {β : ℝ} {t a : ℕ} (ht : 1 ≤ t) (hp : 0 < Zs l β 1 t a) (hm : 0 < Zs l β (-1) t a) :
    Zs l β 1 t a - Zs l β (-1) t a = Z1 l β t a ∧ RH.SwapGrowth.swaps l β t a = artanh (Z1 l β t a / Z0 l β t a) := by
  refine ⟨?_, RH.SwapGrowth.swaps_eq_artanh ht hp hm⟩
  rw [Zs_eq β (by norm_num) ht, Zs_eq β (by norm_num) ht]; ring

/-- **The tunnelling from both sides**: at least `½ t e^{−2βl²}` swaps, and a splitting of at most `e^{−βδ}`. -/
theorem swaps_two_sided {t a l : ℕ} [NeZero t] [NeZero a] [NeZero l] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β, 0 ≤ β → 0 < Zs l β 1 t a → 0 < Zs l β (-1) t a →
      t * exp (-(2 * (β * (l * l)))) / 2 ≤ RH.SwapGrowth.swaps l β t a ∧ Z1 l β t a ≤ exp (-(β * δ)) := by
  obtain ⟨δ, hδ, h⟩ := Z1_small (t := t) (a := a) (l := l)
  exact ⟨δ, hδ, fun β hβ hp hm => ⟨RH.SwapGrowth.swaps_floor hβ NeZero.one_le hp hm, (h β hβ).2⟩⟩

end RH.OneLoop
