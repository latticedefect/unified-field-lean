import Vendor.Whole.Dec25.HurwitzGauge.ClassStep
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.CharComplete

/-!
# `dens k` is the density of the law of `k` class steps, for every continuous function of the trace

`ClassStep.lean` defines `dens s u k` by its character expansion and proves `avg_iterate_eq_conv` on characters only. Here:

* **`law_of_trace`**: for every continuous `φ : ℝ → ℝ` the mean of `φ(½ tr U)` after `k ≥ 4` steps from `1` is
  `∫ dens_k(Z) φ(½ tr Z) dZ`. A class function on `SU(2)` is a function of the trace, so this is the whole law of the class.

The proof: both sides are linear in `φ` and bounded in the sup norm; they agree on characters, so on polynomials in the trace by
the recursion of the Chebyshev polynomials, so on continuous functions by Weierstrass.

Used by name: `avg_smul`, `avg_iterate_eq_conv`, `continuous_dens` (`ClassStep.lean`), `two_halfReTr_mul_chiK`,
`two_halfReTr_mul_chiK_zero`, `abs_halfReTr_le`, `integrable_sunHaar` (Seth Schultz's `YMCentre.Toy2D`), Mathlib's
`exists_polynomial_near_of_continuousOn`. New: the statement in the tree. It was first compiled by an independent checker of this
folder. It holds for any finite set of non-central points; nothing in it is about quaternions.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HurwitzGauge

open MeasureTheory StatementsV3 Filter Topology YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)

variable {ι : Type*} {s : Finset ι} {u : ι → SUN 2}

theorem integral_add_haar {f g : SUN 2 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ Z, (f Z + g Z) ∂(sunHaar 2) = ∫ Z, f Z ∂(sunHaar 2) + ∫ Z, g Z ∂(sunHaar 2) :=
  integral_add (integrable_sunHaar hf) (integrable_sunHaar hg)

theorem continuous_avg {f : SUN 2 → ℝ} (hf : Continuous f) : Continuous (avg s u f) := by
  unfold avg
  refine (continuous_finsetSum _ fun x _ => ?_).div_const _
  have h := continuous_parametric_integral_of_continuous (μ := sunHaar 2) (s := Set.univ)
    (f := fun (Q g : SUN 2) => f (g * u x * g⁻¹ * Q)) (hf.comp (by fun_prop)) isCompact_univ
  simpa using h

theorem avg_add {f g : SUN 2 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg s u (fun Q => f Q + g Q) = fun Q => avg s u f Q + avg s u g Q := by
  funext Q
  have hx : ∀ x, Continuous fun a : SUN 2 => a * u x * a⁻¹ * Q := fun x =>
    ((continuous_id.mul continuous_const).mul continuous_inv).mul continuous_const
  have : ∀ x, ∫ a, (f (a * u x * a⁻¹ * Q) + g (a * u x * a⁻¹ * Q)) ∂(sunHaar 2) =
      ∫ a, f (a * u x * a⁻¹ * Q) ∂(sunHaar 2) + ∫ a, g (a * u x * a⁻¹ * Q) ∂(sunHaar 2) := fun x =>
    integral_add_haar (f := fun a => f (a * u x * a⁻¹ * Q)) (g := fun a => g (a * u x * a⁻¹ * Q))
      (hf.comp (hx x)) (hg.comp (hx x))
  simp only [avg, this, Finset.sum_add_distrib, add_div]

theorem abs_avg_le (hs : s.Nonempty) {f : SUN 2 → ℝ} {C : ℝ} (h : ∀ U, |f U| ≤ C) (Q : SUN 2) : |avg s u f Q| ≤ C := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [avg, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => C) fun x _ => ?_).trans ?_)
  · have := norm_integral_le_of_norm_le_const (μ := sunHaar 2) (f := fun g => f (g * u x * g⁻¹ * Q)) (C := C)
      (ae_of_all _ fun g => h (g * u x * g⁻¹ * Q))
    simpa using this
  · rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem continuous_avg_iterate {f : SUN 2 → ℝ} (hf : Continuous f) (k : ℕ) : Continuous ((avg s u)^[k] f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact continuous_avg ih

theorem avg_iterate_add {f g : SUN 2 → ℝ} (hf : Continuous f) (hg : Continuous g) (k : ℕ) :
    (avg s u)^[k] (fun Q => f Q + g Q) = fun Q => (avg s u)^[k] f Q + (avg s u)^[k] g Q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, avg_add (continuous_avg_iterate hf k) (continuous_avg_iterate hg k)]
    simp only [Function.iterate_succ_apply']

theorem avg_iterate_smul (c : ℝ) (f : SUN 2 → ℝ) (k : ℕ) :
    (avg s u)^[k] (fun Q => c * f Q) = fun Q => c * (avg s u)^[k] f Q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, avg_smul]; simp only [Function.iterate_succ_apply']

theorem abs_avg_iterate_le (hs : s.Nonempty) {f : SUN 2 → ℝ} {C : ℝ} (h : ∀ U, |f U| ≤ C) (k : ℕ) (Q : SUN 2) :
    |(avg s u)^[k] f Q| ≤ C := by
  induction k generalizing Q with
  | zero => exact h Q
  | succ k ih => rw [Function.iterate_succ_apply']; exact abs_avg_le hs ih Q

/-- **The law of the trace of `k ≥ 4` conjugation-averaged steps has the density `dens k`**: for every continuous `φ`, the mean of
`φ(½ tr)` after `k` steps from `1` is `∫ dens_k φ(½ tr)` against Haar measure. -/
theorem law_of_trace (hs : s.Nonempty) {σ : ℝ} (hσ : 0 < σ) (h : ∀ x ∈ s, halfReTr (u x) ^ 2 ≤ 1 - σ ^ 2)
    {k : ℕ} (hk : 4 ≤ k) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    (avg s u)^[k] (fun U => φ (halfReTr U)) 1 = ∫ Z, dens s u k Z * φ (halfReTr Z) ∂(sunHaar 2) := by
  have hd := continuous_dens hs hσ h hk
  have hx : Continuous fun U : SUN 2 => halfReTr U := continuous_halfReTr
  let P : (SUN 2 → ℝ) → Prop := fun f => Continuous f ∧
    (avg s u)^[k] f 1 = ∫ Z, dens s u k Z * f Z ∂(sunHaar 2)
  have Padd : ∀ {f g}, P f → P g → P (fun U => f U + g U) := fun {f g} hf hg => by
    refine ⟨hf.1.add hg.1, ?_⟩
    rw [avg_iterate_add hf.1 hg.1]
    simp only [mul_add]
    rw [integral_add_haar (f := fun Z => dens s u k Z * f Z) (g := fun Z => dens s u k Z * g Z) (hd.mul hf.1) (hd.mul hg.1),
      hf.2, hg.2]
  have Psm : ∀ (c : ℝ) {f}, P f → P (fun U => c * f U) := fun c {f} hf => by
    refine ⟨continuous_const.mul hf.1, ?_⟩
    rw [avg_iterate_smul]
    have e : ∀ Z, dens s u k Z * (c * f Z) = c * (dens s u k Z * f Z) := fun Z => by ring
    simp only [e]
    rw [integral_const_mul, hf.2]
  have P0 : ∀ l, P (chiK l) := fun l => ⟨continuous_chiK l, by
    simpa using avg_iterate_eq_conv hs hσ h hk l 1⟩
  have key : ∀ n l : ℕ, P fun U => halfReTr U ^ n * chiK l U := by
    intro n
    induction n with
    | zero => intro l; simpa using P0 l
    | succ n ih =>
      intro l
      rcases l with _ | l
      · have := Psm (1 / 2) (ih 1)
        convert this using 2 with U
        rw [← two_halfReTr_mul_chiK_zero U]; ring
      · have := Psm (1 / 2) (Padd (ih (l + 2)) (ih l))
        convert this using 2 with U
        linear_combination (1 / 2 * halfReTr U ^ n) * two_halfReTr_mul_chiK l U
  have hp : ∀ p : Polynomial ℝ, P fun U => p.eval (halfReTr U) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa using Padd hp hq
    | monomial n a => simpa [chiK_zero] using Psm a (key n 0)
  have hφc : Continuous fun U : SUN 2 => φ (halfReTr U) := hφ.comp hx
  set C := ∫ Z, |dens s u k Z| ∂(sunHaar 2) with hC
  have hC0 : 0 ≤ C := integral_nonneg fun Z => abs_nonneg _
  refine sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _)))
  obtain ⟨p, hpp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 φ hφ.continuousOn (ε / (1 + C))
    (div_pos hε (by linarith))
  have hb : ∀ U : SUN 2, |φ (halfReTr U) + (-1) * p.eval (halfReTr U)| ≤ ε / (1 + C) := fun U => by
    have := (hpp _ (Set.mem_Icc.mpr (abs_le.mp (abs_halfReTr_le U)))).le
    rw [abs_sub_comm] at this
    simpa [sub_eq_add_neg] using this
  have hq := Psm (-1) (hp p)
  have a1 := abs_avg_iterate_le (u := u) hs hb k 1
  rw [avg_iterate_add hφc hq.1] at a1
  have a2 : |∫ Z, dens s u k Z * (φ (halfReTr Z) + (-1) * p.eval (halfReTr Z)) ∂(sunHaar 2)| ≤ C * (ε / (1 + C)) := by
    rw [hC, ← integral_mul_const]
    refine (norm_integral_le_integral_norm (μ := sunHaar 2)
      (fun Z => dens s u k Z * (φ (halfReTr Z) + (-1) * p.eval (halfReTr Z)))).trans
      (integral_mono (g := fun Z => |dens s u k Z| * (ε / (1 + C))) ?_ ?_ fun Z => ?_)
    · exact (integrable_sunHaar (hd.mul (hφc.add hq.1))).norm
    · exact (integrable_sunHaar hd.abs).mul_const _
    · simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hb Z) (abs_nonneg _)
  simp only [mul_add] at a2
  have ia : ∫ Z, (dens s u k Z * φ (halfReTr Z) + dens s u k Z * ((-1) * p.eval (halfReTr Z))) ∂(sunHaar 2) =
      ∫ Z, dens s u k Z * φ (halfReTr Z) ∂(sunHaar 2) + ∫ Z, dens s u k Z * ((-1) * p.eval (halfReTr Z)) ∂(sunHaar 2) :=
    integral_add_haar (f := fun Z => dens s u k Z * φ (halfReTr Z)) (g := fun Z => dens s u k Z * ((-1) * p.eval (halfReTr Z)))
      (hd.mul hφc) (hd.mul hq.1)
  rw [ia, ← hq.2] at a2
  have e : ε / (1 + C) + C * (ε / (1 + C)) = ε := by field_simp
  rw [zero_add, ← e]
  rw [abs_le] at a1 a2 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

end RH.HurwitzGauge

#print axioms RH.HurwitzGauge.law_of_trace
