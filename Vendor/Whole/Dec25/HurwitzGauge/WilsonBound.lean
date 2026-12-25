import Vendor.Whole.Dec25.HurwitzGauge.HurwitzPlaquette
import Vendor.Whole.Dec22.YangMillsTheta.HeckeLimit

/-!
# The Hurwitz walk against Wilson's weight at the bridge coupling, and ym_gap's 2D torus with Hecke weights

`decayRatio 1 (couplingStar p)` is the fundamental coefficient of Wilson's one-plaquette weight at the coupling the tree attaches
to `p` (`Vendor/Whole/Dec13/ClassGaugeBridge/ClassGaugeBridge.lean`); it is `2√p/(p+1)` by the definition of that coupling.

* **`ramanujan_iff_wilson`**: `RamanujanAtTwo n p` holds exactly when the walk on the unit-invariant forms of spin `n/2` is bounded
  by that coefficient; `ramanujan_iff_matched`: the same with `weight 1 (matchedCoupling p)`.
* `norm_walk_pow_le`: under it `t` steps shrink every form of spin `n/2` by `e^{-σ t}`, `σ = tension 1 (couplingStar p)`.
* `hurwitz_loop_le_wilson`: and every Hurwitz loop of spin `n/2` is at most Wilson's fundamental loop of the same area at that
  coupling. `wilson_three`: at `p = 3`, spins 3, 4, 7, with no hypothesis.
* `hurwitzLaw p`: the Hurwitz class law as a `RH.WilsonLoops.ClassLaw`; `hurwitzLaw_ratio`, `hurwitz_area_law`.
* **`doubleWeights`**: two steps, coefficients `κ_n² ≥ 0`, are `YangMills.TorusTwoD.Weights` at every odd prime with no
  hypothesis, so ym_gap's 2D torus theorems hold for them; `doubleWeights_Z`: its partition function is `hurwitzTorus`;
  **`hurwitz_torus_P_le`**: the time defect falls with the area. One step is not such a `Weights`: `κ_8(3) < 0`
  (`hurwitzKappa_eight_three_neg`).

**Triviality.** `ramanujan_iff_wilson` is `ramanujanAtTwo_iff_walk` with the number `2√p/(p+1)` written as Wilson's coefficient, and
the coupling was defined by that number (`couplingStar_spec`); the join says which coupling, not a new bound. The loop bound and the
torus are statements about two different measures on `SU(2)`.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical

namespace RH.HurwitzGauge

open RH.EichlerHurwitz RH.EichlerLink RH.DLadder.Four RH.SpinCharacters RH.HurwitzWalk
open RH.ClassGaugeBridge RH.WilsonLoops RH.YangMillsTheta RH.WilsonBessel
open YangMills.TorusTwoD (Weights)

theorem one_lt_cast {p : ℕ} (hp : p.Prime) : (1 : ℝ) < p := by exact_mod_cast hp.one_lt

/-- Wilson's fundamental coefficient at the bridge coupling of `p`. -/
theorem wilson_factor {p : ℕ} (hp : p.Prime) : decayRatio 1 (couplingStar p) = 2 * Real.sqrt p / ((p : ℝ) + 1) :=
  (r1_couplingStar (one_lt_cast hp)).2

/-- **Ramanujan for the Hurwitz walk is the bound by Wilson's fundamental coefficient at the bridge coupling.** -/
theorem ramanujan_iff_wilson (n : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    RamanujanAtTwo n p ↔ ∀ v : V n, heckeOp n 1 v = v → ‖walk n p v‖ ≤ decayRatio 1 (couplingStar p) * ‖v‖ := by
  rw [wilson_factor hp]; exact ramanujanAtTwo_iff_walk n hp hp2

theorem ramanujan_iff_matched (n : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    RamanujanAtTwo n p ↔ ∀ v : V n, heckeOp n 1 v = v → ‖walk n p v‖ ≤ weight 1 (matchedCoupling p) * ‖v‖ := by
  rw [matched_weight (one_lt_cast hp)]; exact ramanujanAtTwo_iff_walk n hp hp2

/-- Under Ramanujan the bound holds on every form, not only the invariant ones. -/
theorem norm_walk_le {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : RamanujanAtTwo n p) (v : V n) :
    ‖walk n p v‖ ≤ 2 * Real.sqrt p / ((p : ℝ) + 1) * ‖v‖ := by
  have hs : 0 < Real.sqrt (p : ℝ) ^ n := pow_pos (Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)) n
  rw [norm_walk_apply hp hp2, div_le_iff₀ (by positivity)]
  refine (norm_heckeOp_le_of_ramanujan h v).trans (le_of_eq ?_)
  rw [rpow_eq_sqrt_pow, pow_succ]; field_simp

/-- **`t` steps of the walk decay at the string tension of the bridge coupling.** -/
theorem norm_walk_pow_le {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : RamanujanAtTwo n p) (t : ℕ) (v : V n) :
    ‖(walk n p ^ t) v‖ ≤ Real.exp (-(tension 1 (couplingStar p) * t)) * ‖v‖ := by
  have hr : 0 < 2 * Real.sqrt p / ((p : ℝ) + 1) := by
    have : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
    positivity
  have e : Real.exp (-(tension 1 (couplingStar p) * t)) = (2 * Real.sqrt p / ((p : ℝ) + 1)) ^ t := by
    rw [tension, wilson_factor hp, neg_mul, neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hr]
  rw [e]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Module.End.mul_apply]
    have e' : Real.exp (-(tension 1 (couplingStar p) * t)) = (2 * Real.sqrt p / ((p : ℝ) + 1)) ^ t := by
      rw [tension, wilson_factor hp, neg_mul, neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hr]
    calc _ ≤ 2 * Real.sqrt p / ((p : ℝ) + 1) * ‖(walk n p ^ t) v‖ := norm_walk_le hp hp2 h _
      _ ≤ 2 * Real.sqrt p / ((p : ℝ) + 1) * ((2 * Real.sqrt p / ((p : ℝ) + 1)) ^ t * ‖v‖) :=
          mul_le_mul_of_nonneg_left (ih e') hr.le
      _ = _ := by ring

/-- **Every Hurwitz loop of spin `n/2` is at most Wilson's fundamental loop of the same area at the bridge coupling.** -/
theorem hurwitz_loop_le_wilson {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : RamanujanAtTwo n p) (A : ℕ) :
    |hurwitzLoop p n (A + 1)| ≤ ((wilsonLaw (couplingStar p)).pow A).ratio 1 ∧
      |hurwitzLoop p n (A + 1)| ≤ Real.exp (-(tension 1 (couplingStar p) * ((A : ℝ) + 1))) := by
  have h1 := (hurwitz_loop_ramanujan (A + 1) hp hp2 h).2
  have h2 : ((wilsonLaw (couplingStar p)).pow A).ratio 1 = (2 * Real.sqrt p / ((p : ℝ) + 1)) ^ (A + 1) := by
    rw [wilson_area_law, wilson_factor hp]
  refine ⟨h2 ▸ h1, ?_⟩
  rw [← wilson_area_law_exp (RH.WilsonTorus.couplingStar_pos (one_lt_cast hp)), h2]
  exact h1

/-- **At `p = 3` with no hypothesis**: the walk on the invariant forms of spin 3, 4, 7 is bounded by Wilson's fundamental
coefficient at the bridge coupling of `3`, `√3/2`. -/
theorem wilson_three : ∀ n ∈ ({6, 8, 14} : Finset ℕ), ∀ v : V n, heckeOp n 1 v = v →
    ‖walk n 3 v‖ ≤ decayRatio 1 (couplingStar (3 : ℕ)) * ‖v‖ := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · exact (ramanujan_iff_wilson 6 Nat.prime_three (by norm_num)).1 ramanujanAtTwo_six_three
  · exact (ramanujan_iff_wilson 8 Nat.prime_three (by norm_num)).1 ramanujanAtTwo_eight_three
  · exact (ramanujan_iff_wilson 14 Nat.prime_three (by norm_num)).1 ramanujanAtTwo_fourteen_three

/-! ## The class law -/

/-- **The Hurwitz class law** of norm `p`, in the form of `RH.WilsonLoops`. -/
def hurwitzLaw (p : ℕ) : ClassLaw where
  E := hurwitzMean p
  E_smul c g := hurwitzMean_smul p c g

theorem hurwitzLaw_ratio (p n : ℕ) : (hurwitzLaw p).ratio n = hurwitzKappa p n := by
  unfold ClassLaw.ratio hurwitzLaw hurwitzKappa
  simp only [← su2Char_eq_cu]

theorem hurwitz_area_law (p n A : ℕ) : ((hurwitzLaw p).pow A).ratio n = hurwitzKappa p n ^ (A + 1) := by
  rw [ClassLaw.ratio_pow, hurwitzLaw_ratio]

/-! ## ym_gap's torus -/

/-- **One step is not a positive weight**: `κ_8(3) = -13/243`. -/
theorem hurwitzKappa_eight_three_neg : hurwitzKappa 3 8 = -13 / 243 := by
  have h := (hurwitz_loop_three 1).2.1
  rwa [hurwitzLoop_eq (by norm_num), pow_one, pow_one] at h

/-- **Two Hurwitz steps as the weights of ym_gap's 2D torus**, at every odd prime, with no hypothesis. -/
def doubleWeights {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : Weights where
  a n := hurwitzKappa p n ^ 2
  a_zero := by rw [hurwitzKappa_zero hp hp2, one_pow]
  nonneg n := sq_nonneg _
  q := gapR (sig p) ^ 2
  q_lt_one := pow_lt_one₀ (gapR_pos _).le (gapR_lt_one (sig_pos hp.pos)) two_ne_zero
  le_q n := by
    rw [← sq_abs (hurwitzKappa p (n + 1))]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_hurwitzKappa_le_gap (Nat.succ_le_succ (Nat.zero_le n)) hp hp2).1 2
  summable := by
    refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) (summable_inv_sq.mul_left (1 / sig p ^ 2))
    rw [← sq_abs (hurwitzKappa p n)]
    refine (pow_le_pow_left₀ (abs_nonneg _) (abs_hurwitzKappa_le_inv n hp hp2) 2).trans (le_of_eq ?_)
    rw [div_pow, mul_pow, one_pow, div_mul_div_comm, one_mul]

/-- **Its partition function is the torus of the Hurwitz theory**: `Z(A) = hurwitzTorus p (2A)`, `A ≥ 2`. -/
theorem doubleWeights_Z {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {A : ℕ} (hA : 2 ≤ A) :
    (doubleWeights hp hp2).Z A = hurwitzTorus p (2 * A) := by
  rw [hurwitzTorus_eq hp hp2 (by omega)]
  exact tsum_congr fun n => by rw [pow_mul]; rfl

/-- **The time defect of the Hurwitz torus falls with the area**, at every odd prime, with no hypothesis. -/
theorem hurwitz_torus_P_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {L : ℕ} (hL : 1 ≤ L) :
    (doubleWeights hp hp2).P L ≤ 2 * ((gapR (sig p) ^ 2) ^ (L * L - 1) * (doubleWeights hp hp2).s 1) ∧
      gapR (sig p) ^ 2 < 1 :=
  ⟨(doubleWeights hp hp2).P_le hL, (doubleWeights hp hp2).q_lt_one⟩

end RH.HurwitzGauge

#print axioms RH.HurwitzGauge.ramanujan_iff_wilson
#print axioms RH.HurwitzGauge.ramanujan_iff_matched
#print axioms RH.HurwitzGauge.norm_walk_pow_le
#print axioms RH.HurwitzGauge.hurwitz_loop_le_wilson
#print axioms RH.HurwitzGauge.wilson_three
#print axioms RH.HurwitzGauge.hurwitz_area_law
#print axioms RH.HurwitzGauge.doubleWeights_Z
#print axioms RH.HurwitzGauge.hurwitz_torus_P_le
