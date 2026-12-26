import Vendor.Nov07.MagicMap
import Vendor.Whole.Dec24.TieOutFill.FromTieOut
import Vendor.Whole.Dec25.TwinObjects.Renamings
import Theorems.Thm_RH_ZQSwitch_MagicMap_weilForm_rung_mass
import Theorems.Thm_RH_ZQSwitch_MagicMap_rungMass_two_neg
import Theorems.Thm_RH_Stitch_TransferStep_weilForm_succ_eq
import Mathlib.NumberTheory.Chebyshev

/-!
# The price at every rung of the Riemann hypothesis is positive

At rung `n` the Weil form of a window `g` of level `n + 1` is `2·(poleMoment g)² + nearEnergy + combEnergy + rungMass n · ∫ g²`
(`RH.ZQSwitch.MagicMap.weilForm_rung_mass`): two jump energies, a pole term, and a constant times the mass. The price is
`−rungMass n = 2 ∑_{m ≤ n} Λ(m)/√m − k(0) − farMass (log(n+1))`. The tree had its sign at `n = 2` only; here it is at every `n ≥ 2`.

**Where the content is.** The inequality `−rungMass n · ∫ g² ≤ nearEnergy + combEnergy` for `poleMoment g = 0` is
`RH.TieOutFill.ZQSwitch.MagicMap.widen_core_iff_poincare` (`Vendor/Whole/Dec24/TieOutFill/FromTieOut.lean`), a theorem with no
hypothesis, used here as it stands. Its content is the Riemann hypothesis, which is proved: the converse,
`RH.ZQSwitch.MagicMap.riemannHypothesis_of_poincare`, gives RH back from the whole family. `price_at_every_rung` puts the sign
beside it and is one line; `price_with_pole` is `RH.TieOutFill.stability` rewritten by the rung identity, also RH.

**What is new.**
* `rungMass_succ_le`, `rungMass_antitone`, `rungMass_neg`: elementary. `Λ ≥ 0` and `e^{−(2k+½)L}` decreases in `L`, so the constant
  does not rise from one rung to the next, and `rungMass_two_neg` starts it below zero. No zero of zeta enters.
* `rungMass_zero_lt_one`: the step needs `n ≥ 1`. At `n = 0` the far mass is a divergent series, which Lean reads as `0`.
* `sqrt_le_price`, `price_le`: `2 log 2 · √n ≤ −rungMass n ≤ 4√n·log n − k(0)`. The lower side is Chebyshev's bound on `ψ`
  (Mathlib, `Chebyshev.psi_ge`) with `1/√m ≥ 1/√n`; the upper side is `RH.TwinObjects.combMass_le` with `farMass ≥ 0`.
* `sqrt_price_at_every_rung`: the energy is at least `2 log 2 · √n · ∫ g²` when `poleMoment g = 0`: RH's inequality with the
  constant replaced by a smaller closed form.

**Why the sign matters.** Both energies are `≥ 0`. With `rungMass n ≥ 0` the inequality would hold for free
(`weilForm_ge_of_rungMass_nonneg`), so the sign says that no rung `n ≥ 2` closes by its diagonal alone.

**What it does not say.** The price is per unit of mass `∫ g²` and changes with the rung; it is not one gap shared by all rungs (by `rungMass_antitone` the constants have the common lower bound `−rungMass 2`, about `3.99`, but the energy form changes with the rung too, so this is still not the gap of one operator). The sign does not depend on the primes: with any nonnegative weights in place of `Λ` the constant is negative for `n ≥ 2` (compiled by the independent checker as `sign_any_weights`); the primes matter for its size.
Numerically it is close to `4√n` (ratio `0.92` at `n = 12`, `0.998` at `n = 1000`); that asymptotic is not proved here, only the
bracket above. `poleMoment g = 0` ("photon-free") is one linear condition, `∫ g(w) e^{−w/2} dw = 0`; it is not orthogonality to an
eigenvector or ground state of the energy. Nothing here gives a new proof of RH or a bound on a zero, and that nonzero windows
with `poleMoment g = 0` exist is not stated here (it is true and short: the independent checker compiled `exists_window` for every level above `1`).

Used by name: `Definitions/Def_MagicMap.lean` (`farTerm`, `farMass`, `nearEnergy`, `rungMass`),
`Definitions/Def_RH_Thesis_{WeilForm, LevyEnergy}.lean`, `Vendor/Nov07/MagicMap.lean` (`summable_farTerm_vendored`,
`archKernel_zero_lt_vendored`, `farMass_log_three_lt_vendored`), `Theorems/` (`rungMass_two_neg`, `weilForm_rung_mass`,
`RH.Stitch.TransferStep.weilForm_succ_eq`), `Vendor/Whole/Dec24/TieOutFill/{Fill, FromTieOut}.lean`,
`Vendor/Whole/Dec25/TwinObjects/Renamings.lean`. `RH.OpenAIERH.Tensor.rungMass` is a different object with the same last name.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RungPrice

open MeasureTheory RH.Thesis RH.Thesis.LevyEnergy RH.ZQSwitch.MagicMap
open scoped ArithmeticFunction

/-! ## The two moves of one rung -/

/-- Each far term falls as the window grows: `2e^{−(2k+½)L}/(2k+½)` is decreasing in `L`. -/
theorem farTerm_anti (k : ℕ) : Antitone fun L : ℝ => farTerm L k := by
  intro L L' h
  have hb : (0 : ℝ) < 2 * (k : ℝ) + 1 / 2 := by positivity
  have he : Real.exp (-(2 * (k : ℝ) + 1 / 2) * L') ≤ Real.exp (-(2 * (k : ℝ) + 1 / 2) * L) :=
    Real.exp_le_exp.mpr (by nlinarith)
  simp only [farTerm]
  exact div_le_div_of_nonneg_right (by linarith) hb.le

/-- The far mass falls as the window grows, for `L > 0` (at `L = 0` the series diverges). -/
theorem farMass_anti {L L' : ℝ} (hL : 0 < L) (h : L ≤ L') : farMass L' ≤ farMass L :=
  (summable_farTerm_vendored (hL.trans_le h)).tsum_le_tsum (fun k => farTerm_anti k h) (summable_farTerm_vendored hL)

/-- Each far term is positive. -/
theorem farTerm_pos (L : ℝ) (k : ℕ) : 0 < farTerm L k := by
  unfold farTerm; positivity

theorem farMass_nonneg (L : ℝ) : 0 ≤ farMass L := tsum_nonneg fun k => (farTerm_pos L k).le

/-- The comb mass gains `Λ(n+1)/√(n+1)` at the rung. -/
theorem combMass_succ (n : ℕ) :
    combMass ((n + 1 : ℕ) : ℝ) = combMass (n : ℝ) + Λ (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ) := by
  unfold combMass
  rw [Nat.floor_natCast, Nat.floor_natCast, Finset.sum_Icc_succ_top (by omega)]

/-! ## The sign of the constant -/

/-- **One rung up, the rung mass does not rise** (`n ≥ 1`): the new prime weight is `≥ 0` and the far mass falls. -/
theorem rungMass_succ_le {n : ℕ} (hn : 1 ≤ n) : rungMass (n + 1) ≤ rungMass n := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (0 : ℝ) ≤ Λ (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ) :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have hf : farMass (Real.log (((n + 1 : ℕ) : ℝ) + 1)) ≤ farMass (Real.log ((n : ℝ) + 1)) :=
    farMass_anti (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) (by push_cast; linarith))
  unfold rungMass
  rw [combMass_succ]
  linarith

/-- The step fails at `n = 0`: there `farMass (log 1)` is a divergent series, which Lean reads as `0`, so
`rungMass 0 = k(0) < k(0) + farMass (log 2) = rungMass 1`. The hypothesis `1 ≤ n` is needed. -/
theorem rungMass_zero_lt_one : rungMass 0 < rungMass 1 := by
  have hdiv : ¬ Summable (farTerm 0) := by
    intro hs
    refine Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp ?_)
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hs
    unfold farTerm
    rw [mul_zero, Real.exp_zero, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    linarith
  have h0 : farMass (Real.log (((0 : ℕ) : ℝ) + 1)) = 0 := by
    rw [Nat.cast_zero, zero_add, Real.log_one]
    exact tsum_eq_zero_of_not_summable hdiv
  have h1 : 0 < farMass (Real.log (((1 : ℕ) : ℝ) + 1)) :=
    (summable_farTerm_vendored (Real.log_pos (by norm_num))).tsum_pos (fun k => (farTerm_pos _ k).le) 0 (farTerm_pos _ 0)
  have hc : combMass ((1 : ℕ) : ℝ) = combMass ((0 : ℕ) : ℝ) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, combMass_succ 0]
    simp [ArithmeticFunction.vonMangoldt_apply_one]
  unfold rungMass
  rw [h0, hc]
  linarith

/-- **The rung mass is nonincreasing** from rung 1 on. -/
theorem rungMass_antitone {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) : rungMass n ≤ rungMass m := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih => exact (rungMass_succ_le (hm.trans hmn)).trans ih

/-- **The rung mass is negative at every rung `n ≥ 2`**: it is at most `rungMass 2 < 0`. -/
theorem rungMass_neg {n : ℕ} (hn : 2 ≤ n) : rungMass n < 0 :=
  (rungMass_antitone (by norm_num) hn).trans_lt rungMass_two_neg

/-! ## How large the price is -/

/-- The comb mass is at least `ψ(n)/√n`, because `1/√m ≥ 1/√n` for `m ≤ n`. -/
theorem psi_div_sqrt_le_combMass (n : ℕ) : Chebyshev.psi (n : ℝ) / Real.sqrt n ≤ combMass (n : ℝ) := by
  unfold combMass Chebyshev.psi
  rw [Nat.floor_natCast, Finset.sum_div]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm' := Finset.mem_Icc.mp hm
  have h0 : (0 : ℝ) < m := by exact_mod_cast hm'.1
  exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_pos.mpr h0)
    (Real.sqrt_le_sqrt (by exact_mod_cast hm'.2))

/-- `log(n+1) ≤ (1098/1000)·√n` for `n ≥ 2`, from `log y ≤ y/e` at `y = √(n+1)`. -/
theorem log_succ_le_sqrt {n : ℕ} (hn : 2 ≤ n) : Real.log ((n : ℝ) + 1) ≤ 1098 / 1000 * Real.sqrt n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set s := Real.sqrt n with hs
  set y := Real.sqrt ((n : ℝ) + 1) with hy
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hy0 : 0 < y := Real.sqrt_pos.mpr (by linarith)
  have hs2 : s ^ 2 = n := Real.sq_sqrt (by linarith)
  have hy2 : y ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by linarith)
  have hys : y ≤ 1225 / 1000 * s := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    nlinarith
  have he := Real.exp_one_gt_d9
  have hlog : Real.log y ≤ y / Real.exp 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hy0 (Real.exp_pos 1))
    rw [Real.log_div hy0.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
    linarith
  have hye : y / Real.exp 1 ≤ y / (27 / 10) := div_le_div_of_nonneg_left hy0.le (by norm_num) (by linarith)
  have hl : Real.log ((n : ℝ) + 1) = 2 * Real.log y := by
    rw [← hy2, Real.log_pow]; push_cast; ring
  rw [hl]
  linarith

/-- **The price grows at least like `√n`**: `2 log 2 · √n ≤ −rungMass n` for `n ≥ 2`. The input is Chebyshev's lower bound
`n log 2 − log(n+1) ≤ ψ(n)` (Mathlib). -/
theorem sqrt_le_price {n : ℕ} (hn : 2 ≤ n) : 2 * Real.log 2 * Real.sqrt n ≤ -rungMass n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hss : Real.sqrt (n : ℝ) * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
  have hpsi := Chebyshev.psi_ge n
  have hl := log_succ_le_sqrt hn
  have hc : Real.log 2 * Real.sqrt n - 1098 / 1000 ≤ combMass (n : ℝ) := by
    refine le_trans ?_ (psi_div_sqrt_le_combMass n)
    rw [le_div_iff₀ hs0]
    have : (Real.log 2 * Real.sqrt n - 1098 / 1000) * Real.sqrt n
        = n * Real.log 2 - 1098 / 1000 * Real.sqrt n := by
      rw [sub_mul, mul_assoc, hss]; ring
    rw [this]; linarith
  have hf : farMass (Real.log ((n : ℝ) + 1)) ≤ farMass (Real.log 3) :=
    farMass_anti (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) (by linarith))
  have h3 := farMass_log_three_lt_vendored
  have hk := archKernel_zero_lt_vendored
  unfold rungMass
  linarith

/-- **The upper side**: `−rungMass n ≤ 4√n·log n − k(0)`, from `RH.TwinObjects.combMass_le` and `farMass ≥ 0`. -/
theorem price_le {n : ℕ} (hn : 1 ≤ n) :
    -rungMass n ≤ 4 * Real.sqrt n * Real.log n - archKernel 0 := by
  have h1 := RH.TwinObjects.combMass_le (x := (n : ℝ)) (by exact_mod_cast hn)
  have h2 := farMass_nonneg (Real.log ((n : ℝ) + 1))
  unfold rungMass
  linarith

/-! ## The price inequality with its sign -/

/-- **The price at every rung.** For every `n ≥ 2` the constant `−rungMass n` is positive, and every window of level `n + 1`
with `poleMoment g = 0` has near and prime jump energy at least `−rungMass n · ∫ g²`. The inequality is
`RH.TieOutFill.ZQSwitch.MagicMap.widen_core_iff_poincare`, used as it stands. -/
theorem price_at_every_rung {n : ℕ} (hn : 2 ≤ n) :
    0 < -rungMass n ∧ ∀ g, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 →
      -rungMass n * (∫ w, g w ^ 2) ≤ nearEnergy (Real.log ((n : ℝ) + 1)) g + combEnergy (n : ℝ) g :=
  ⟨neg_pos.mpr (rungMass_neg hn), RH.TieOutFill.ZQSwitch.MagicMap.widen_core_iff_poincare hn⟩

/-- **The price with the pole kept**: with no condition on the pole moment, the pole term `2M₀²` is added to the energy. -/
theorem price_with_pole {n : ℕ} (hn : 2 ≤ n) {g : ℝ → ℝ} (hg : IsWindow ((n : ℝ) + 1) g) :
    -rungMass n * (∫ w, g w ^ 2)
      ≤ nearEnergy (Real.log ((n : ℝ) + 1)) g + combEnergy (n : ℝ) g + 2 * poleMoment g ^ 2 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h := RH.TieOutFill.stability ((n : ℝ) + 1) (by linarith) g hg
  rw [RH.Stitch.TransferStep.weilForm_succ_eq hn hg, weilForm_rung_mass hn hg] at h
  linarith

/-- **The price in closed form**: on every window of level `n + 1` with `poleMoment g = 0`, the energy is at least
`2 log 2 · √n · ∫ g²`. -/
theorem sqrt_price_at_every_rung {n : ℕ} (hn : 2 ≤ n) {g : ℝ → ℝ} (hg : IsWindow ((n : ℝ) + 1) g)
    (hM : poleMoment g = 0) :
    2 * Real.log 2 * Real.sqrt n * (∫ w, g w ^ 2)
      ≤ nearEnergy (Real.log ((n : ℝ) + 1)) g + combEnergy (n : ℝ) g :=
  (mul_le_mul_of_nonneg_right (sqrt_le_price hn) (integral_nonneg fun w => sq_nonneg (g w))).trans
    ((price_at_every_rung hn).2 g hg hM)

end RH.RungPrice

#print axioms RH.RungPrice.rungMass_succ_le
#print axioms RH.RungPrice.rungMass_zero_lt_one
#print axioms RH.RungPrice.rungMass_antitone
#print axioms RH.RungPrice.rungMass_neg
#print axioms RH.RungPrice.sqrt_le_price
#print axioms RH.RungPrice.price_le
#print axioms RH.RungPrice.price_at_every_rung
#print axioms RH.RungPrice.price_with_pole
#print axioms RH.RungPrice.sqrt_price_at_every_rung
