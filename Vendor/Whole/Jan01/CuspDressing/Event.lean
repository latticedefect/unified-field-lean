import Vendor.Whole.Dec26.LightCoupling.OneUnit
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Why the hop multiplies the determinant: `δ` is the weight of one event

Tom, 2027-01-01: "go after why 1/240 multiplies the determinant". His derivation chain (`docs/DERIVATION_CHAIN_CLEAN.md`): "The shell corrections in the α formula ARE the
tunneling amplitudes".

The α equation is the least place of `free (137 + δ) β = β − (122 + δ) log β − Σ log(β − λ)` (`RH.OneUnit.coupling_is_minimum`). So `δ` stands with `log β`, a length.

* **`gas_of_events`**: the weight `e^{−free (137 + w)}` is the weight without `w` times `Σ_n (w log β)ⁿ/n!`: any number of events, each of weight `w`, each anywhere on
  the length `log β`, and none that minds another. So `δ` is the weight of one event for a unit of the length.
* **`independent_is_exponential`**: and it is only so. If what is added to separate stretches multiplies, `F (a + b) = F a · F b`, and a short stretch adds `w` for its length, then
  `F ν = e^{w ν}`. So every correction of independent events is a number added to `137`, and that number is the weight of one event.
* **`one_hop_and_the_loops`**: the weight of one event. The matrix has a hop of weight `z` from one place to another and, beside it, a part `K`. Its cofactor from the one place to
  the other, the sum over one open way with everything closed that goes on beside it, is `z · det K`. So the hop multiplies the determinant.

With `K` the electron's forward hand (`Why.lean`) this is `δ = z · det'(1 − zB + 2z²)²`. It has the form of a tunnelling rate, the weight of the jump times a
determinant; but light, which is left out, is not the zero mode of the jump: with only the strict zero mode `1 − z` taken out the value is
`137.0359306`, a miss.

**Put in, and not derived.** That `δ` is made of such events at all. That the event is one hop of `E₈`, and that the electron's loops beside it have the hop's weight `1/240` for
their step. That the cofactor is the weight, and is not divided by the determinant: that is so if without the event there is no such loop.

**Triviality check.** `gas_of_events` is the series of `exp`; `independent_is_exponential` is Cauchy's equation with a derivative at 0; `one_hop_and_the_loops` is a block
determinant. What they do is to fix what kind of thing `δ` can be.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CuspDressing

open Matrix RH.OneUnit

/-- **A number added to `137` is a gas of independent events on the length `log β`.** -/
theorem gas_of_events (bare w : ℝ) {b : ℝ} :
    HasSum (fun n : ℕ => Real.exp (-free bare b) * ((w * Real.log b) ^ n / n.factorial)) (Real.exp (-free (bare + w) b)) := by
  have h : Real.exp (-free (bare + w) b) = Real.exp (-free bare b) * Real.exp (w * Real.log b) := by
    rw [← Real.exp_add]; congr 1; unfold free; ring
  rw [h]
  refine HasSum.mul_left _ ?_
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp (w * Real.log b)

/-- **Independent stretches give nothing else**: if separate stretches multiply and a short one adds `w` for its length, the whole is `e^{w ν}`. -/
theorem independent_is_exponential {F : ℝ → ℝ} {w : ℝ} (hF : ∀ a b, F (a + b) = F a * F b) (h0 : F 0 = 1) (hw : HasDerivAt F w 0) (ν : ℝ) :
    F ν = Real.exp (w * ν) := by
  have hd : ∀ x, HasDerivAt F (w * F x) x := fun x => by
    have h1 : HasDerivAt (fun y => F x * F (y - x)) (F x * w) x := by
      refine HasDerivAt.const_mul (F x) ?_
      have h2 : HasDerivAt F w (x - x) := by rw [sub_self]; exact hw
      simpa using h2.comp_sub_const x x
    have e : (fun y => F x * F (y - x)) = F := by funext y; rw [← hF]; congr 1; ring
    rw [e, mul_comm] at h1; exact h1
  have hc : ∀ x, HasDerivAt (fun y => F y * Real.exp (-(w * y))) 0 x := fun x => by
    have h3 : HasDerivAt (fun y : ℝ => Real.exp (-(w * y))) (Real.exp (-(w * x)) * -(w * 1)) x := (((hasDerivAt_id x).const_mul w).neg).exp
    have h4 := (hd x).mul h3
    exact h4.congr_deriv (by ring)
  have hk := is_const_of_deriv_eq_zero (fun x => (hc x).differentiableAt) (fun x => (hc x).deriv) ν 0
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one, h0] at hk
  rw [Real.exp_neg, mul_inv_eq_one₀ (Real.exp_ne_zero _)] at hk
  exact hk

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Two places with a hop of weight `z` from the first to the second. -/
def hopBlock (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, -z; 0, 1]

/-- **One open hop, and all that is closed beside it: `z · det K`.** -/
theorem one_hop_and_the_loops (z : ℂ) (K : Matrix κ κ ℂ) :
    (Matrix.fromBlocks (hopBlock z) 0 0 K).adjugate (Sum.inl 0) (Sum.inl 1) = z * K.det := by
  have e : (Matrix.fromBlocks (hopBlock z) 0 0 K).updateRow (Sum.inl 1) (Pi.single (Sum.inl 0) 1) =
      Matrix.fromBlocks ((hopBlock z).updateRow 1 (Pi.single 0 1)) 0 0 K := by
    ext (i | i) (j | j)
    · by_cases h : i = 1
      · subst h; simp [Matrix.updateRow_self, Pi.single_apply]
      · rw [Matrix.updateRow_ne (by simpa using h), Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₁, Matrix.updateRow_ne h]
    · by_cases h : i = 1
      · subst h; simp [Matrix.updateRow_self]
      · rw [Matrix.updateRow_ne (by simpa using h), Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₁₂]
    · rw [Matrix.updateRow_ne (by simp), Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₁]
    · rw [Matrix.updateRow_ne (by simp), Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₂]
  rw [Matrix.adjugate_apply, e, Matrix.det_fromBlocks_zero₂₁]
  congr 1
  simp [Matrix.det_fin_two, hopBlock, Matrix.updateRow_apply]

end RH.CuspDressing

end

#print axioms RH.CuspDressing.gas_of_events
#print axioms RH.CuspDressing.independent_is_exponential
#print axioms RH.CuspDressing.one_hop_and_the_loops
