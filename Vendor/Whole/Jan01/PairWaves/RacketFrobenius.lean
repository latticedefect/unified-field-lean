import Vendor.Whole.Jan01.PairWaves.FallingTop
import Vendor.Whole.Dec25.PenroseSky.Sky

/-!
# Frobenius turns a falling body over

Tom, 2027-01-02, on the racket: "unless frobius the converts it". It does, at every prime where its trace is 0.

* **`trace_zero_turns`**: for an elliptic curve over `𝔽_p` with the trace 0, Frobenius as a motion of space and time, the spin matrix `diag(α, α⁻¹)` of its eigenvalue (`LightVortex/FourSpace.lean`, `curve_moves`), is light's stretch by `log p` and a half-turn.
* **`frobenius_turns_over`**: a body with three different moments that falls in any field makes that same half-turn each time it turns over. So there is one time `T` such that at every prime and for every curve with the trace 0 Frobenius takes the spin of the body to its spin one turn-over later, stretched as light is by `log p`.

**What it teaches.** The turning over is the part of Frobenius that is left when the trace is nothing. It is the same at all primes and for all such bodies; the prime is seen only in the stretch.

**What it is not.** The curve over `𝔽_p` here is any curve with the trace 0. It is not said to be the body's own curve; that one is read in `falling_read`. That Frobenius is a motion of space and time is the tree's `curve_moves`, a matrix with its two eigenvalues, and no body is moved by it.
**Triviality check.** Both are a half-turn about one axis, by `half_period` on the one side and by the angle `π/2` of `α` on the other.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open RH.PenroseSky (boost event move)

/-- **Frobenius with the trace 0 is light's stretch and a half-turn**: for an elliptic curve over `𝔽_p` without trace its spin matrix moves every event as the boost by `log p` moves the event turned half round the axis. -/
theorem trace_zero_turns {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p] (hk : Nat.card k = p) (W : WeierstrassCurve k) [W.IsElliptic] (h0 : W.traceOfFrobenius = 0) :
    ∃ α : ℂ, α + (starRingEnd ℂ) α = 0 ∧ α * (starRingEnd ℂ) α = p ∧ ∀ t x y z : ℝ, move !![α, 0; 0, α⁻¹] (event t x y z) = move (boost (Real.log p : ℝ)) (event t (-x) (-y) z) := by
  obtain ⟨α, -, hs, hm, -⟩ := RH.FreyStitch.spin_circle (p := p) W
  have hs' : α + (starRingEnd ℂ) α = 0 := by rw [hs, h0]; simp
  rw [hk] at hm
  refine ⟨α, hs', hm, fun t x y z => ?_⟩
  have pp : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have b := RH.PenroseSky.boost_event (Real.log p) 0 t (-x) (-y) z
  rw [Complex.ofReal_zero, mul_zero, add_zero, Real.cos_zero, Real.sin_zero] at b
  have up : Real.cosh (Real.log p) + Real.sinh (Real.log p) = p := by rw [Real.cosh_add_sinh, Real.exp_log pp]
  have dn : Real.cosh (Real.log p) - Real.sinh (Real.log p) = (p : ℝ)⁻¹ := by rw [Real.cosh_sub_sinh, Real.exp_neg, Real.exp_log pp]
  have up' : ((Real.cosh (Real.log p) : ℝ) : ℂ) + (Real.sinh (Real.log p) : ℝ) = p := by rw [← Complex.ofReal_add, up]; simp
  have dn' : ((Real.cosh (Real.log p) : ℝ) : ℂ) - (Real.sinh (Real.log p) : ℝ) = (p : ℂ)⁻¹ := by rw [← Complex.ofReal_sub, dn]; simp
  have hc : (starRingEnd ℂ) α = -α := by linear_combination hs'
  rw [hc] at hm
  have pn : (p : ℂ) ≠ 0 := by exact_mod_cast pp.ne'
  have a0 : α ≠ 0 := fun h => pn (by rw [← hm, h, zero_mul])
  rw [b]
  generalize Real.cosh (Real.log p) = c at *
  generalize Real.sinh (Real.log p) = d at *
  have ct : (Matrix.conjTranspose !![α, 0; 0, α⁻¹] : Matrix (Fin 2) (Fin 2) ℂ) = !![-α, 0; 0, (-α)⁻¹] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, hc]
  rw [move, ct, event, event]
  have inv : α⁻¹ * (-α)⁻¹ = (p : ℂ)⁻¹ := by rw [← mul_inv, hm]
  have one : α * (-α)⁻¹ = -1 := by rw [inv_neg, mul_neg, mul_inv_cancel₀ a0]
  have one' : α⁻¹ * -α = -1 := by rw [mul_neg, inv_mul_cancel₀ a0]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.isValue, mul_zero, zero_mul, add_zero, zero_add] <;> push_cast
  · linear_combination ((t : ℂ) + z) * hm - ((t : ℂ) + z) * up'
  · linear_combination ((x : ℂ) + Complex.I * y) * one
  · linear_combination ((x : ℂ) - Complex.I * y) * one'
  · linear_combination ((t : ℂ) - z) * inv - ((t : ℂ) - z) * dn'

/-- **Frobenius turns a falling body over.** Let a body with three different moments fall in any field, off the level of its middle axis. There is one time `T`, that of one turn-over, such that for every prime `p` and every elliptic curve over `𝔽_p` with the trace 0 Frobenius takes the body's spin at any time to its spin one turn-over later, and stretches it as light by `log p`. The axis of Frobenius is the one
about which the body makes its half-turn: the last one below the level, the first one above it. -/
theorem frobenius_turns_over {m : Fin 3 → ℝ} {ω : Fin 3 → ℝ → ℝ} (h0 : 0 < m 0) (h1 : m 0 < m 1) (h2 : m 1 < m 2) (f : FallingTop m ω) (hD : SpinningTop.off (m 0) (m 1) (m 2) (ω 0 0) (ω 1 0) (ω 2 0) (m 1) ≠ 0) :
    ∃ T > 0, ∀ {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p] (_ : Nat.card k = p) (W : WeierstrassCurve k) [W.IsElliptic], W.traceOfFrobenius = 0 →
      ∃ α : ℂ, α + (starRingEnd ℂ) α = 0 ∧ α * (starRingEnd ℂ) α = p ∧
        (SpinningTop.off (m 0) (m 1) (m 2) (ω 0 0) (ω 1 0) (ω 2 0) (m 1) < 0 → ∀ s t : ℝ, move !![α, 0; 0, α⁻¹] (event s (ω 0 t) (ω 1 t) (ω 2 t)) = move (boost (Real.log p : ℝ)) (event s (ω 0 (t + T)) (ω 1 (t + T)) (ω 2 (t + T)))) ∧
        (0 < SpinningTop.off (m 0) (m 1) (m 2) (ω 0 0) (ω 1 0) (ω 2 0) (m 1) → ∀ s t : ℝ, move !![α, 0; 0, α⁻¹] (event s (ω 1 t) (ω 2 t) (ω 0 t)) = move (boost (Real.log p : ℝ)) (event s (ω 1 (t + T)) (ω 2 (t + T)) (ω 0 (t + T)))) := by
  have M := falling_top (moments h0 h1 h2) f
  rcases lt_or_gt_of_ne hD with hD | hD
  · obtain ⟨T, hT, k⟩ := (SpinningTop.half_period h0 h1 h2 M).2 hD
    refine ⟨T, hT, fun hk W _ tr => ?_⟩
    obtain ⟨α, a1, a2, a3⟩ := trace_zero_turns hk W tr
    refine ⟨α, a1, a2, fun _ s t => ?_, fun h => absurd h (not_lt.2 hD.le)⟩
    rw [a3, (k t).1, (k t).2.1, (k t).2.2]
  · obtain ⟨T, hT, k⟩ := (SpinningTop.half_period h0 h1 h2 M).1 hD
    refine ⟨T, hT, fun hk W _ tr => ?_⟩
    obtain ⟨α, a1, a2, a3⟩ := trace_zero_turns hk W tr
    refine ⟨α, a1, a2, fun h => absurd h (not_lt.2 (le_of_lt hD)), fun _ s t => ?_⟩
    rw [a3, (k t).1, (k t).2.1, (k t).2.2]

end RH.PairWaves

end

#print axioms RH.PairWaves.trace_zero_turns
#print axioms RH.PairWaves.frobenius_turns_over
