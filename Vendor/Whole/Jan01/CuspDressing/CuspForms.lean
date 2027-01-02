import Vendor.Whole.Jan01.CuspDressing.CuspDressing
import Vendor.Whole.Dec31.JL167.AllPrimes
import Vendor.Whole.Dec31.ThesisCh6.Sectors

/-!
# The equation for `α` on the cusp forms of level 167: `δ = (1/240) · det(1 − zT₂ + 2z² | S₂(Γ₀(167)))²`

Tom, 2027-01-01: "are there missing joins on alpha", "Write it".

**What the tree had**, used by name, and not joined. The rule for the last term of the equation for `α`, `δ = z · det'(1 − zB + 2z²)²` at `z = 1/240`, `B = B₂(167)` the network, `det'` the determinant without light (`RH.CuspDressing.deltaRule`, `cuspDet`, `cusp_coupling`). Jacquet–Langlands at 167: `T₂` on the cusp forms of weight two has the network's fourteen eigenvalues other than `3`, each once, with a basis of eigenforms (`RH.JL167.bf`, `bf_ev`, `jl167_charpoly`). No file on `α` named a cusp form.

* `formsDet z`: the determinant of `1 − zT₂ + 2z²` on `S₂(Γ₀(167))`. **`formsDet_euler`**: it is the product over the fourteen eigenforms `f` of `1 − a₂(f) z + 2z²`, which is one over the Euler factor at `2` of `L(f, s)`, read at `2^{−s} = z`.
* **`ihara_is_forms`**: the determinant of the whole network is `(1 − z)(1 − 2z) · formsDet z`.
* **`cuspDet_is_forms`**: so `det'` is `formsDet`: what is left when light is taken out is the cusp forms.
* **`delta_is_forms`**: `δ = (1/240) · formsDet(1/240)²`.
* **`steps_on_forms`**: the steps on the network are `3/(β − 3)` and the sum of `a₂(f)/(β − a₂(f))` over the eigenforms.
* **`alpha_on_forms`**: so the whole equation for `α` is one of the Hecke operator `T₂` at level 167. For `β > 3`, `β = 137 + 3/(β − 3) + Σ_f a₂(f)/(β − a₂(f)) + (1/240) det(1 − zT₂ + 2z²)²` exactly if `β` is the one number `137.0359991494009…`.

**What it teaches.** In the rule for `δ`, matter's waves are the cusp forms of weight two and level 167, and light is the one wave that is not a cusp form: its `3 = 1 + 2` is the eigenvalue of `T₂` on the Eisenstein series.

**What it is not.** It proves none of the premises of `RH.OneLagrangian.alpha_chain`: why a site has this network inside, and why matter goes by the roots of `E₈`, are as open as before, and `1/240` is not explained by the cusp forms. By Eichler and Shimura `formsDet z` is the numerator, and `(1 − z)(1 − 2z)` the denominator, of the zeta function of the curve `X₀(167)` over the field with two elements; that is not stated here in Lean.

**Triviality check.** Jacquet–Langlands at 167 does the work, and it was there. New is its use on the equation for `α`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CuspDressing

open Polynomial RH.JL167 RH.DressedLight
open RH.GapSurvival (spec167)
open RH.Thesis.Framework.Brandt (B167)

/-- **The determinant of `1 − zT₂ + 2z²` on the cusp forms of weight two and level 167.** -/
def formsDet (z : ℂ) : ℂ := LinearMap.det ((1 + 2 * z ^ 2) • (1 : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 167) 2)) - z • T2)

/-- **It is the product of the Euler factors at `2` of the fourteen eigenforms**, each upside down: `r` is the eigenvalue `a₂` of the eigenform `bf r`. -/
theorem formsDet_euler (z : ℂ) : formsDet z = ∏ r : ↥Sr, (1 - ((r : ℝ) : ℂ) * z + 2 * z ^ 2) := by
  have h : LinearMap.toMatrix bf bf ((1 + 2 * z ^ 2) • (1 : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 167) 2)) - z • T2) =
      Matrix.diagonal fun r : ↥Sr => 1 - ((r : ℝ) : ℂ) * z + 2 * z ^ 2 := by
    ext i j
    rw [LinearMap.toMatrix_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply, bf_ev, smul_smul, ← sub_smul, map_smul, bf.repr_self,
      Finsupp.smul_apply, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases e : j = i
    · subst e; simp; ring
    · simp [e, Ne.symm e]
  rw [formsDet, ← LinearMap.det_toMatrix bf, h, Matrix.det_diagonal]

/-- The fourteen tones, as a list without repetition. -/
theorem Sr_val : Sr.val = cuspR.roots := by rw [Sr, Multiset.toFinset_val, Multiset.dedup_eq_self.2 cuspR_nodup]

theorem cuspR_eval (w : ℝ) : cuspR.eval w = ∏ r : ↥Sr, (w - r) := by
  have s : (cuspR.roots.map fun a => X - C a).prod = cuspR := prod_multiset_X_sub_C_of_monic_of_roots_card_eq cuspR_monic cuspR_card
  rw [Finset.prod_coe_sort Sr fun r : ℝ => w - r, Finset.prod, Sr_val]
  conv_lhs => rw [← s]
  rw [eval_multiset_prod, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun a _ => by simp

/-- **The network's determinant is light's factor times that of the cusp forms.** -/
theorem ihara_is_forms {z : ℚ} (hz : z ≠ 0) : ((ihara z : ℚ) : ℂ) = (1 - (z : ℂ)) * (1 - 2 * z) * formsDet z := by
  have z0 : (z : ℝ) ≠ 0 := by exact_mod_cast hz
  have ch : BQ.charpoly = B167.charpoly.map (Int.castRingHom ℚ) := by unfold BQ; rw [Matrix.charpoly_map]
  have e : ((ihara z : ℚ) : ℝ) = (z : ℝ) ^ 15 * ((((1 + 2 * (z : ℝ) ^ 2) / z) - 3) * cuspR.eval ((1 + 2 * (z : ℝ) ^ 2) / z)) := by
    rw [det_eq hz, ← charpoly_BQ, ch, B167_charpoly]
    have c : ∀ (p : ℤ[X]) (w : ℚ), (((p.map (Int.castRingHom ℚ)).eval w : ℚ) : ℝ) = (p.map (Int.castRingHom ℝ)).eval (w : ℝ) := fun p w => by
      have := eval₂_at_apply (p := p.map (Int.castRingHom ℚ)) (Rat.castHom ℝ) w
      rw [eval₂_map, show (Rat.castHom ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ from RingHom.ext_int _ _, ← eval_map] at this
      exact this.symm
    push_cast
    rw [c]
    push_cast
    rw [cuspR]
    simp [Polynomial.map_mul]
  have p : (z : ℝ) ^ 14 * cuspR.eval ((1 + 2 * (z : ℝ) ^ 2) / z) = ∏ r : ↥Sr, (1 - (r : ℝ) * z + 2 * (z : ℝ) ^ 2) := by
    have n : (z : ℝ) ^ 14 = ∏ _r : ↥Sr, (z : ℝ) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, Sr_card]
    rw [cuspR_eval, n, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ => by field_simp; ring
  have q : ((ihara z : ℚ) : ℝ) = (1 - (z : ℝ)) * (1 - 2 * z) * ∏ r : ↥Sr, (1 - (r : ℝ) * z + 2 * (z : ℝ) ^ 2) := by
    rw [e, ← p]; field_simp; ring
  rw [formsDet_euler]
  have := congrArg (fun x : ℝ => (x : ℂ)) q
  push_cast at this
  exact this

/-- **The network without light is the cusp forms.** -/
theorem cuspDet_is_forms {z : ℚ} (hz : z ≠ 0) (h1 : z ≠ 1) (h2 : z ≠ 1 / 2) : ((cuspDet z : ℚ) : ℂ) = formsDet z := by
  have a : (1 - (z : ℂ)) ≠ 0 := by
    intro h; exact h1 (by have : (z : ℂ) = 1 := by linear_combination -h
                          exact_mod_cast this)
  have b : (1 - 2 * (z : ℂ)) ≠ 0 := by
    intro h; exact h2 (by have : (z : ℂ) = ((1 / 2 : ℚ) : ℂ) := by push_cast; linear_combination (-1 / 2) * h
                          exact_mod_cast this)
  have f : (1 : ℂ) - 3 * z + 2 * z ^ 2 = (1 - z) * (1 - 2 * z) := by ring
  rw [cuspDet]; push_cast
  rw [ihara_is_forms hz, f, mul_div_assoc, mul_comm, div_mul_cancel₀ _ (mul_ne_zero a b)]

/-- **The last term of the equation for `α` is made of the cusp forms of weight two and level 167.** -/
theorem delta_is_forms : ((deltaRule : ℚ) : ℂ) = 1 / 240 * formsDet (1 / 240) ^ 2 := by
  have h := cuspDet_is_forms (z := 1 / 240) (by norm_num) (by norm_num) (by norm_num)
  have e : (((1 / 240 : ℚ)) : ℂ) = 1 / 240 := by push_cast; rfl
  rw [e] at h
  rw [deltaRule]; push_cast
  rw [← h]

/-- The fifteen waves of the network are light's `3` and the fourteen tones. -/
theorem waves_are_forms : Finset.univ.val.map spec167 = 3 ::ₘ Sr.val := by
  rw [← RH.ThesisCh6.Sectors.roots_eq_spec, RH.ThesisCh4.charpoly_roots, Sr_val, cuspR_roots, ← Multiset.cons_add]; rfl

/-- **The steps on the network, by light and the eigenforms.** -/
theorem steps_on_forms (β : ℝ) : steps β = 3 / (β - 3) + ∑ r : ↥Sr, (r : ℝ) / (β - r) := by
  have h := congrArg (fun m : Multiset ℝ => (m.map fun x => x / (β - x)).sum) waves_are_forms
  simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_map] at h
  rw [Finset.sum_coe_sort Sr fun r : ℝ => r / (β - r)]
  exact h

/-- **The equation for `α` on the cusp forms of level 167.** Its terms are the 137, light's `3/(β − 3)`, the eigenvalues of `T₂` on the fourteen eigenforms, and the determinant of `1 − zT₂ + 2z²` at `z = 1/240`, squared. It has one
solution above `3`. -/
theorem alpha_on_forms : ∃ b : ℝ, (137035999149400900 / 10 ^ 15 : ℝ) < b ∧ b < 137035999149400901 / 10 ^ 15 ∧ ∀ β : ℝ, 3 < β →
    ((β : ℂ) = 137 + 3 / ((β : ℂ) - 3) + ∑ r : ↥Sr, ((r : ℝ) : ℂ) / ((β : ℂ) - (r : ℝ)) + 1 / 240 * formsDet (1 / 240) ^ 2 ↔ β = b) := by
  obtain ⟨b, ⟨hb, lo, hi⟩, -⟩ := cusp_coupling
  refine ⟨b, lo, hi, fun β h3 => ?_⟩
  have e : (137 + 3 / ((β : ℂ) - 3) + ∑ r : ↥Sr, ((r : ℝ) : ℂ) / ((β : ℂ) - (r : ℝ)) + 1 / 240 * formsDet (1 / 240) ^ 2 : ℂ) = ((bareRule + steps β : ℝ) : ℂ) := by
    rw [← delta_is_forms, steps_on_forms, bareRule]; push_cast; ring
  rw [e, Complex.ofReal_inj]
  exact ⟨fun h => dressed_unique ⟨h3, h⟩ hb, fun h => h ▸ hb.2⟩

end RH.CuspDressing

end

#print axioms RH.CuspDressing.formsDet_euler
#print axioms RH.CuspDressing.ihara_is_forms
#print axioms RH.CuspDressing.cuspDet_is_forms
#print axioms RH.CuspDressing.delta_is_forms
#print axioms RH.CuspDressing.steps_on_forms
#print axioms RH.CuspDressing.alpha_on_forms
