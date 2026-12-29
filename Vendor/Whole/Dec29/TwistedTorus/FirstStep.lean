import Vendor.Whole.Dec29.TwistedTorus.FluxFree
import Vendor.Whole.Dec29.TwistedTorus.RunChain
import Vendor.Whole.Dec29.PatchBox.BoxTwoFifths

/-!
# The step at a falling coupling where it is proved: up to `β = 2/5`, and at every coupling for a small enough fall

Tom, 2026-12-29: "First real case. Try to prove the step just above β = 1/8, where its premise is known to hold".

The step is `Good β' a → Good β (2a)` with `β' ≤ β`.
* With `β' = β` it is `good_double`, at every coupling: the whole content of the step is the fall `β − β'`.
* **`step_explicit`**: it holds at every coupling and every length for `β − β' ≤ 1/(8·10⁶ a⁴)`. The doubling leaves room (`defect_of_good`), and a change of the coupling moves `log Z` by at most twice the number of faces.
* **`good_two_fifths`**: from one length `A` on, every box is good for every `β ≤ 2/5` (`RH.PatchBox.uniform_two_fifths`). So at `β ≤ 2/5` the step holds at any fall for `a ≥ A` (`step_long`), with a premise that is true.
* **`step_two_fifths`**: there is one `b > 0` such that the step at the rate `b` holds for every `β ≤ 2/5` and every `a ≥ 2`.

**What the numbers say.** The fall that is proved shrinks like `a⁻⁴`, the number of faces. Along a chain of doublings these falls add up to a bounded amount, `16/15` of the first, so `step_explicit` alone never leaves a bounded range of `β`. The step at a
fixed `b` asks for a fall that does not see the volume.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistedTorus

open MeasureTheory StatementsV3 Filter Topology Real RH.TransferOperator RH.OneBox RH.ToricCode

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

variable {a : ℕ}

/-! ## The partition function when the coupling changes -/

section change

variable {N : ℕ} {X : Type} [Fintype X] (sh : Fin 4 → X → X)

theorem act4_nonneg (U : X → Fin 4 → SUN N) : 0 ≤ act4 sh U := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => plaq_nonneg N _

/-- There are six faces at a site, each at most `2`. -/
theorem act4_le (U : X → Fin 4 → SUN N) : act4 sh U ≤ 12 * Fintype.card X := by
  have h1 : ∀ x : X, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), plaq N (plaq4 sh U x μ ν) ≤ 12 := fun x => by
    refine (Finset.sum_le_sum fun μ _ => Finset.sum_le_card_nsmul _ _ 2 fun ν _ => RH.TransferOperator.plaq_le_two N _).trans (le_of_eq ?_)
    have hc : ∀ μ : Fin 4, (Finset.univ.filter fun ν : Fin 4 => μ < ν).card = 3 - μ := by decide
    simp only [hc, nsmul_eq_mul, Fin.sum_univ_four]
    norm_num
  refine (Finset.sum_le_card_nsmul Finset.univ _ 12 fun x _ => h1 x).trans (le_of_eq ?_)
  rw [Finset.card_univ, nsmul_eq_mul]; ring

theorem int_siteZ (β : ℝ) : Integrable (fun U : X → Fin 4 → SUN N => exp (-(β * act4 sh U))) (Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N) := by
  have hc := continuous_act4 (N := N) sh
  exact compact_integrable (by fun_prop)

theorem siteZ_anti {β β' : ℝ} (h : β' ≤ β) : siteZ N sh β ≤ siteZ N sh β' :=
  integral_mono (int_siteZ sh β) (int_siteZ sh β') fun U => exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h (act4_nonneg sh U)))

theorem siteZ_low {β β' : ℝ} (h : β' ≤ β) : exp (-((β - β') * (12 * Fintype.card X))) * siteZ N sh β' ≤ siteZ N sh β := by
  unfold siteZ
  rw [← integral_const_mul]
  refine integral_mono ((int_siteZ sh β').const_mul _) (int_siteZ sh β) fun U => ?_
  show exp _ * exp _ ≤ exp _
  rw [← exp_add, exp_le_exp]
  have := mul_le_mul_of_nonneg_left (act4_le sh U) (sub_nonneg.2 h)
  linarith

end change

/-! ## A small fall, at every coupling -/

/-- **The step at every coupling and every length, for a fall of at most `1/(8·10⁶ a⁴)`.** -/
theorem step_explicit {β β' : ℝ} (h0 : 0 ≤ β') (h1 : β' ≤ β) (ha : 2 ≤ a) (hb : β - β' ≤ 1 / (8000000 * (a : ℝ) ^ 4)) (h : Good β' a) : Good β (2 * a) := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  refine good_of_box (h0.trans h1) (by omega) ?_
  have hd := defect_of_good h0 ha h
  have hV := siteZ_low (N := 2) (boxSh (2 * (2 * a)) (2 * (2 * a)) (2 * (2 * a)) (2 * (2 * a))) h1
  have hU := siteZ_anti (N := 2) (boxSh (2 * a) (2 * (2 * a)) (2 * (2 * a)) (2 * (2 * a))) h1
  have hU0 : 0 < boxZ 2 β (2 * a) (2 * (2 * a)) (2 * (2 * a)) (2 * (2 * a)) := siteZ_pos _ β
  have hU0' : 0 < boxZ 2 β' (2 * a) (2 * (2 * a)) (2 * (2 * a)) (2 * (2 * a)) := siteZ_pos _ β'
  have hV0' : 0 < boxZ 2 β' (2 * (2 * a)) (2 * (2 * a)) (2 * (2 * a)) (2 * (2 * a)) := siteZ_pos _ β'
  unfold boxDefect at hd ⊢
  change exp _ * boxZ 2 β' (2 * (2 * a)) (2 * (2 * a)) (2 * (2 * a)) (2 * (2 * a)) ≤ boxZ 2 β (2 * (2 * a)) (2 * (2 * a)) (2 * (2 * a)) (2 * (2 * a)) at hV
  change boxZ 2 β (2 * a) (2 * (2 * a)) (2 * (2 * a)) (2 * (2 * a)) ≤ boxZ 2 β' (2 * a) (2 * (2 * a)) (2 * (2 * a)) (2 * (2 * a)) at hU
  set U := boxZ 2 β (2 * a) (2 * (2 * a)) (2 * (2 * a)) (2 * (2 * a))
  set U' := boxZ 2 β' (2 * a) (2 * (2 * a)) (2 * (2 * a)) (2 * (2 * a))
  set V := boxZ 2 β (2 * (2 * a)) (2 * (2 * a)) (2 * (2 * a)) (2 * (2 * a))
  set V' := boxZ 2 β' (2 * (2 * a)) (2 * (2 * a)) (2 * (2 * a)) (2 * (2 * a))
  -- the change of the big box
  have hx : (β - β') * (12 * (Fintype.card (Fin (2 * (2 * a)) × Fin (2 * (2 * a)) × Fin (2 * (2 * a)) × Fin (2 * (2 * a))) : ℝ)) ≤ 1 / 2500 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    have e : (β - β') * (12 * (2 * (2 * (a : ℝ)) * (2 * (2 * a) * (2 * (2 * a) * (2 * (2 * a)))))) = 3072 * ((β - β') * a ^ 4) := by ring
    rw [e]
    have h2 : (β - β') * (a : ℝ) ^ 4 ≤ 1 / 8000000 := by
      rw [le_div_iff₀ (by positivity)] at hb
      linarith
    linarith
  have hE : 1 - 1 / 2500 ≤ exp (-((β - β') * (12 * (Fintype.card (Fin (2 * (2 * a)) × Fin (2 * (2 * a)) × Fin (2 * (2 * a)) × Fin (2 * (2 * a))) : ℝ)))) := by
    have := add_one_le_exp (-((β - β') * (12 * (Fintype.card (Fin (2 * (2 * a)) × Fin (2 * (2 * a)) × Fin (2 * (2 * a)) × Fin (2 * (2 * a))) : ℝ))))
    linarith
  have h3 : (1 - 1 / 2500) * V' ≤ V := (mul_le_mul_of_nonneg_right hE hV0'.le).trans hV
  have h4 : (1 - 3 / 5000) * U' ^ 2 ≤ V' := by
    have : 1 - 3 / 5000 ≤ V' / U' ^ 2 := by linarith
    exact (le_div_iff₀ (pow_pos hU0' 2)).1 this
  have h5 : U ^ 2 ≤ U' ^ 2 := pow_le_pow_left₀ hU0.le hU 2
  have h6 : 1 - 1 / 900 ≤ V / U ^ 2 := by
    rw [le_div_iff₀ (pow_pos hU0 2)]
    linarith [sq_nonneg U]
  linarith

/-! ## Up to `2/5` -/

/-- **From one length on every box is good, for every `β ≤ 2/5`.** -/
theorem good_two_fifths : ∃ A : ℕ, 2 ≤ A ∧ ∀ β, 0 ≤ β → β ≤ 2 / 5 → ∀ a, A ≤ a → Good β a := by
  obtain ⟨A, hA, h⟩ := RH.PatchBox.uniform_two_fifths (η := 1 / 900) (by norm_num)
  exact ⟨A, hA, fun β h0 h1 a ha => good_of_box h0 (hA.trans ha) (h β h0 h1 a ha)⟩

/-- **At `β ≤ 2/5` the step holds at any rate for long boxes**, and its premise is true. -/
theorem step_long : ∃ A : ℕ, 2 ≤ A ∧ ∀ (b β : ℝ), 0 ≤ b → 0 < β → β ≤ 2 / 5 → ∀ a, A ≤ a → Good (fall b β) a ∧ Good β (2 * a) := by
  obtain ⟨A, hA, h⟩ := good_two_fifths
  refine ⟨A, hA, fun b β hb h0 h1 a ha => ⟨h _ (fall_pos h0).le ?_ a ha, h β h0.le h1 _ (by omega)⟩⟩
  exact (max_le (by linarith) (by linarith) : fall b β ≤ β).trans h1

/-- **The first case of the step**: one rate `b > 0` for every `β ≤ 2/5` and every length. -/
theorem step_two_fifths : ∃ b : ℝ, 0 < b ∧ ∀ β, 0 < β → β ≤ 2 / 5 → ∀ a, 2 ≤ a → Good (fall b β) a → Good β (2 * a) := by
  obtain ⟨A, hA, h⟩ := good_two_fifths
  have hA0 : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
  refine ⟨1 / (8000000 * (A : ℝ) ^ 4), by positivity, fun β h0 h1 a ha hg => ?_⟩
  by_cases hl : A ≤ 2 * a
  · exact h β h0.le h1 _ hl
  · have ha0 : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have haA : (a : ℝ) ≤ A := by exact_mod_cast (by omega : a ≤ A)
    refine step_explicit (fall_pos h0).le (max_le ?_ (by linarith)) ha ?_ hg
    · have : 0 < 1 / (8000000 * (A : ℝ) ^ 4) := by positivity
      linarith
    · have h2 : β - 1 / (8000000 * (A : ℝ) ^ 4) ≤ fall (1 / (8000000 * (A : ℝ) ^ 4)) β := le_max_left _ _
      have h3 : 1 / (8000000 * (A : ℝ) ^ 4) ≤ 1 / (8000000 * (a : ℝ) ^ 4) := one_div_le_one_div_of_le (by positivity) (by gcongr)
      linarith

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.step_explicit
#print axioms RH.TwistedTorus.good_two_fifths
#print axioms RH.TwistedTorus.step_two_fifths
