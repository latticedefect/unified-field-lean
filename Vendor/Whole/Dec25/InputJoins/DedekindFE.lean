import Vendor.Whole.Dec24.CyclotomicStitch.CyclotomicFE
import Vendor.Whole.Dec13.AlpogeStatements.Compare
import AlpogeZeros.P.M14008

/-!
# Hecke's functional equation of the completed Dedekind zeta function, for every number field

The tree's `RH.CyclotomicStitch.FE.completedDedekind K g s = |d_K|^{s/2} Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂} g(s)/(s − 1)`
(`Vendor/Whole/Dec24/CyclotomicStitch/CyclotomicFE.lean`) had its functional equation for `ℚ(i)` and `ℚ(ζ_p)` (under
Gauss's sign). Alpöge's port proves, for every number field, an entire `ξ` with `ξ(1 − s) = ξ(s)` and
`ξ(s) = s(s − 1) |d_K|^{s/2} Γ_ℝ^{r₁} Γ_ℂ^{r₂} ζ_K(s)` on `Re s > 1`. The two are joined here.

Used by name:
* `v648205.w797686 : w230043` (`Ports/AlpogeZeros/AlpogeZeros/P/M14008.lean:9`), Alpöge's functional equation;
* `RH.CyclotomicStitch.FE.completedDedekind`, the tree's object, and `gammaR_ne_zero`;
* `RH.AlpogeStatements.eq_of_eq_on_re_gt_one` (`Vendor/Whole/Dec13/AlpogeStatements/Compare.lean`), the identity theorem.

New: `xiK_mul_inv` (`|d|^{−s/2} ξ_K(s) Γ_ℝ(s)^{−r₁} Γ_ℂ(s)^{−r₂} = s g(s)` on all of `ℂ`: both sides are entire because
`1/Γ_ℝ`, `1/Γ_ℂ` are), `xiK_eq_completedDedekind` (`ξ_K = s(s − 1) Λ_K` where the Γ-factors do not vanish) and
`completedDedekind_one_sub` (the equation for every `K` and every continuation `g`).

The condition `∀ n : ℤ, s ≠ n` is the one of the tree's cyclotomic theorems. It is needed for the formula as written in
Lean: `Γ_ℝ`, `Γ_ℂ` take the value `0` at their poles, so at `s = −2` the product is `0` while at `s = 3` it is not.
-/

set_option autoImplicit false

noncomputable section

namespace RH.InputJoins.DedekindFE

open NumberField NumberField.InfinitePlace Complex
open RH.CyclotomicStitch.FE (completedDedekind)

/-- `g` continues `(s − 1) ζ_K(s)`: entire, and equal to it on `Re s > 1`. The two hypotheses on `g` of the tree's
cyclotomic theorems, in one name. -/
structure IsContinuation (K : Type) [Field K] [NumberField K] (g : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ g
  eq : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta K s

section

variable (K : Type) [Field K] [NumberField K]

/-- Alpöge's entire `ξ_K` (`v648205.w797686`). -/
def xiK : ℂ → ℂ := (v648205.w797686 K).choose

theorem xiK_differentiable : Differentiable ℂ (xiK K) := (v648205.w797686 K).choose_spec.1

theorem xiK_one_sub (s : ℂ) : xiK K (1 - s) = xiK K s := (v648205.w797686 K).choose_spec.2.1 s

theorem xiK_eq_of_one_lt (s : ℂ) (hs : 1 < s.re) :
    xiK K s = s * (s - 1) * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
      Gammaℝ s ^ nrRealPlaces K * Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s :=
  (v648205.w797686 K).choose_spec.2.2 s hs

theorem absDiscr_pos : 0 < |(discr K : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero K)

theorem absDiscr_ne_zero : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (absDiscr_pos K).ne'

variable {K}

/-- Two continuations of `(s − 1) ζ_K` are equal. -/
theorem IsContinuation.unique {g h : ℂ → ℂ} (hg : IsContinuation K g) (hh : IsContinuation K h) : g = h :=
  RH.AlpogeStatements.eq_of_eq_on_re_gt_one hg.differentiable hh.differentiable
    fun s hs => by rw [hg.eq s hs, hh.eq s hs]

/-- On all of `ℂ`: `|d|^{−s/2} ξ_K(s) Γ_ℝ(s)^{−r₁} Γ_ℂ(s)^{−r₂} = s g(s)`. -/
theorem xiK_mul_inv {g : ℂ → ℂ} (hg : IsContinuation K g) (s : ℂ) :
    ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)) * xiK K s *
      (((Gammaℝ s)⁻¹) ^ nrRealPlaces K * ((Gammaℂ s)⁻¹) ^ nrComplexPlaces K) = s * g s := by
  have hD := absDiscr_ne_zero K
  have h1 : Differentiable ℂ fun s : ℂ => ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)) :=
    ((differentiable_id.div_const 2).neg).const_cpow (Or.inl hD)
  have key := RH.AlpogeStatements.eq_of_eq_on_re_gt_one
    (Z := fun s => ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)) * xiK K s *
      (((Gammaℝ s)⁻¹) ^ nrRealPlaces K * ((Gammaℂ s)⁻¹) ^ nrComplexPlaces K))
    (Z' := fun s => s * g s)
    ((h1.mul (xiK_differentiable K)).mul
      ((differentiable_Gammaℝ_inv.pow _).mul (differentiable_Gammaℂ_inv.pow _)))
    (differentiable_id.mul hg.differentiable) (fun s hs => by
      have hs0 : 0 < s.re := by linarith
      have hR : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs0
      have hR1 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
      have hC : Gammaℂ s ≠ 0 := by rw [← Gammaℝ_mul_Gammaℝ_add_one]; exact mul_ne_zero hR hR1
      have hRp := pow_ne_zero (nrRealPlaces K) hR
      have hCp := pow_ne_zero (nrComplexPlaces K) hC
      have hDs : ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) ≠ 0 := by
        rw [Ne, cpow_eq_zero_iff]; exact fun h => hD h.1
      rw [xiK_eq_of_one_lt K s hs, hg.eq s hs, cpow_neg, inv_pow, inv_pow]
      field_simp)
  exact congrFun key s

/-- `ξ_K(s) = s |d|^{s/2} Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂} g(s)` wherever the Γ-factors do not vanish. -/
theorem xiK_eq {g : ℂ → ℂ} (hg : IsContinuation K g) {s : ℂ} (hR : Gammaℝ s ≠ 0) (hC : Gammaℂ s ≠ 0) :
    xiK K s = s * (((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) *
      (Gammaℝ s ^ nrRealPlaces K * (Gammaℂ s ^ nrComplexPlaces K * g s))) := by
  have h := xiK_mul_inv hg s
  have hRp := pow_ne_zero (nrRealPlaces K) hR
  have hCp := pow_ne_zero (nrComplexPlaces K) hC
  have hDs : ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => absDiscr_ne_zero K h.1
  rw [cpow_neg, inv_pow, inv_pow] at h
  field_simp at h
  rw [h]
  ring

/-- **`ξ_K(s) = s(s − 1) Λ_K(s)`**: Alpöge's `ξ` is `s(s − 1)` times the tree's completed Dedekind zeta function, for every
continuation `g`, wherever the Γ-factors do not vanish and `s ≠ 1`. -/
theorem xiK_eq_completedDedekind {g : ℂ → ℂ} (hg : IsContinuation K g) {s : ℂ} (hR : Gammaℝ s ≠ 0)
    (hC : Gammaℂ s ≠ 0) (hs1 : s ≠ 1) : xiK K s = s * (s - 1) * completedDedekind K g s := by
  have h1 : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  rw [xiK_eq hg hR hC]
  unfold completedDedekind
  field_simp

/-- Off the integers `Γ_ℂ(s) ≠ 0`. -/
theorem gammaC_ne_zero {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) : Gammaℂ s ≠ 0 := by
  rw [← Gammaℝ_mul_Gammaℝ_add_one]
  refine mul_ne_zero (RH.CyclotomicStitch.FE.gammaR_ne_zero hs)
    (RH.CyclotomicStitch.FE.gammaR_ne_zero fun n hn => hs (n - 1) ?_)
  push_cast
  linear_combination hn

/-- **Hecke's functional equation for every number field `K` and every continuation `g` of `(s − 1) ζ_K`**: the completed
`Λ_K(s) = |d|^{s/2} Γ_ℝ(s)^{r₁} Γ_ℂ(s)^{r₂} g(s)/(s − 1)` has `Λ_K(1 − s) = Λ_K(s)` off the integers. This is
`RH.CyclotomicStitch.FE.completedDedekind_one_sub` and `completedDedekind_one_sub_four` with the field general and no
hypothesis on root numbers. -/
theorem completedDedekind_one_sub (g : ℂ → ℂ) (hgd : Differentiable ℂ g)
    (hg : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta K s) (s : ℂ) (hs : ∀ n : ℤ, s ≠ n) :
    completedDedekind K g (1 - s) = completedDedekind K g s := by
  have hc : IsContinuation K g := ⟨hgd, hg⟩
  have hs' : ∀ n : ℤ, 1 - s ≠ n := fun n h => hs (1 - n) (by push_cast; linear_combination -h)
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hs1 : s ≠ 1 := by simpa using hs 1
  have h1 : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have e := xiK_one_sub K s
  rw [xiK_eq_completedDedekind hc (RH.CyclotomicStitch.FE.gammaR_ne_zero hs') (gammaC_ne_zero hs')
      (by simpa using hs' 1),
    xiK_eq_completedDedekind hc (RH.CyclotomicStitch.FE.gammaR_ne_zero hs) (gammaC_ne_zero hs) hs1] at e
  refine mul_left_cancel₀ (mul_ne_zero hs0 h1) ?_
  rw [← e]
  ring

end

end RH.InputJoins.DedekindFE

#print axioms v648205.w797686
#print axioms RH.InputJoins.DedekindFE.xiK_eq_completedDedekind
#print axioms RH.InputJoins.DedekindFE.completedDedekind_one_sub
