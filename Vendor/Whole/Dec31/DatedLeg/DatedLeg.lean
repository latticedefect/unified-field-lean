import Vendor.FLT.Theorems.Thm_WeierstrassCurve_hasseInvariant_variableChange
import Vendor.Whole.Dec31.RootTriangle.ChainTwins
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A leg with a date, and the mass of the network

Mined from OpenAI's release of 31 December 2026, *Lattice modifications and spaces of sections* (tensor curve VII.A), §1.1 and Proposition 9.1. A chain of steps `M(s)` runs in the time `s`, and a turn of length `log p` is Frobenius: `M(s + log p) = Φ⁻¹M(s)`, which divides the class of a lattice by `p`. Its degree is `H = ∫ e^s [M(s)] ds` over one turn.

Here `[M(s)]` is a number, the degree of the class along a curve. That the class exists is theirs (from Bhatt and Scholze); what is proved here is what the dates do with it, and the join to the network. No hypothesis.

* `cut_free`: `H` does not depend on where the turn is cut.
* **`degree_is_dates`**: `H` is the sum over the steps of `e^(date)` times the class of the step.
* **`away_and_back`**: a step made at `s` and undone at `t` has degree `e^t − e^s`; `full_turn`: kept for a whole turn, `p − 1`.
* `frobenius_step`: `[ΦM] = p[M]` makes the class of Frobenius itself `(p − 1)[M]`. The same `p − 1`.

**The network's mass is one turn.** The network's points are the zeros of the Hasse invariant `A`, and `A` is a step by Frobenius:

* **`hasse_is_a_turn`**: rescaling a curve by `u` multiplies `A` by `u^(−n)` with `n` the degree of a full turn.
* `WeierstrassCurve.hasseInvariant_pow_mul_delta_pow_eq_of_j_eq` (in the tree): `A¹²` and `Δ^(p − 1)` have the same ratio on curves with the same `j`. This is where the `12` comes from: twelve times the zeros of `A` are `p − 1` times the zeros of `Δ`, and `Δ` has one.
* **`mass_is_a_turn`**: Eichler's mass at level `p` is `(1/12) ∫₀^(log p) e^s ds`; `mass_is_zeta_turn`: `−ζ(−1)` for each unit of it.

So the tree's leg, one turn of length `log p` (`RH.MeetIntegers.leg_is_one_turn`), weighs `p − 1`, and the supersingular network is what one such leg cuts out at level one, a twelfth of a point for each unit. The mining list had "the two `p − 1` are one" as a guess; this is why it is so.

Not here: the degree as an intersection number on their space of chains, and the count of zeros of `A` as a degree (the tree has the count by its own proof, `RH.RootTriangle`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.DatedLeg

open Real MeasureTheory intervalIntegral Finset Filter

/-- The degree of a chain of steps with classes `m`, over the turn that starts at `u`. -/
def degree (p : ℝ) (m : ℝ → ℝ) (u : ℝ) : ℝ := ∫ s in u..(u + log p), exp s * m s

/-- **The cut does not matter** when a turn divides the class by `p`. -/
theorem cut_free {p : ℝ} (hp : 0 < p) {m : ℝ → ℝ} (hm : ∀ s, m (s + log p) = m s / p) (u v : ℝ) : degree p m u = degree p m v := by
  have h : Function.Periodic (fun s => exp s * m s) (log p) := fun s => by
    show exp (s + log p) * m (s + log p) = exp s * m s
    rw [hm, exp_add, exp_log hp]; field_simp
  exact h.intervalIntegral_add_eq u v

/-- The class during a turn cut at `0`, for steps of class `δ i` at the dates `t i`: it starts at `c` and loses `δ i` at `t i`. -/
def chain {ι : Type*} [Fintype ι] (c : ℝ) (t δ : ι → ℝ) (s : ℝ) : ℝ := c - ∑ i, if t i < s then δ i else 0

theorem step_integral {p t : ℝ} (hp : 1 < p) (h0 : 0 ≤ t) (h1 : t ≤ log p) : IntervalIntegrable (fun s => exp s * if t < s then (1 : ℝ) else 0) volume 0 (log p) ∧ ∫ s in (0 : ℝ)..log p, exp s * (if t < s then (1 : ℝ) else 0) = p - exp t := by
  have e1 : ∀ s ∈ Set.uIoc 0 t, (0 : ℝ) = exp s * if t < s then (1 : ℝ) else 0 := fun s hs => by
    rw [Set.uIoc_of_le h0] at hs; rw [if_neg (not_lt.2 hs.2), mul_zero]
  have e2 : ∀ s ∈ Set.uIoc t (log p), exp s = exp s * if t < s then (1 : ℝ) else 0 := fun s hs => by
    rw [Set.uIoc_of_le h1] at hs; rw [if_pos hs.1, mul_one]
  have i1 : IntervalIntegrable (fun s => exp s * if t < s then (1 : ℝ) else 0) volume 0 t := (intervalIntegrable_const (c := (0 : ℝ))).congr e1
  have i2 : IntervalIntegrable (fun s => exp s * if t < s then (1 : ℝ) else 0) volume t (log p) := (continuous_exp.intervalIntegrable _ _).congr e2
  refine ⟨i1.trans i2, ?_⟩
  rw [← integral_add_adjacent_intervals i1 i2, ← intervalIntegral.integral_congr_ae (Eventually.of_forall e1), ← intervalIntegral.integral_congr_ae (Eventually.of_forall e2), intervalIntegral.integral_zero, integral_exp, exp_log (by linarith)]
  ring

/-- **The degree is the sum of the dates**: each step counts `e^(date)` times its class. The one condition is that a turn divides the class by `p`. -/
theorem degree_is_dates {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 < p) (c : ℝ) {t δ : ι → ℝ} (ht : ∀ i, 0 ≤ t i ∧ t i ≤ log p) (hturn : c - ∑ i, δ i = c / p) : degree p (chain c t δ) 0 = ∑ i, exp (t i) * δ i := by
  have h := fun i => step_integral hp (ht i).1 (ht i).2
  have e : ∀ s, exp s * chain c t δ s = exp s * c - ∑ i, δ i * (exp s * if t i < s then (1 : ℝ) else 0) := fun s => by
    rw [chain, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [degree, zero_add]
  simp only [e]
  have j1 : IntervalIntegrable (fun s => exp s * c) volume 0 (log p) := (continuous_exp.mul continuous_const).intervalIntegrable _ _
  have j2 : IntervalIntegrable (fun s => ∑ i, δ i * (exp s * if t i < s then (1 : ℝ) else 0)) volume 0 (log p) := by
    convert IntervalIntegrable.sum Finset.univ (f := fun i s => δ i * (exp s * if t i < s then (1 : ℝ) else 0)) (fun i _ => (h i).1.const_mul (δ i)) using 1
    funext s; simp only [Finset.sum_apply]
  rw [intervalIntegral.integral_sub j1 j2,
    intervalIntegral.integral_finset_sum fun i _ => (h i).1.const_mul (δ i)]
  simp only [intervalIntegral.integral_const_mul, (h _).2, intervalIntegral.integral_mul_const, integral_exp, exp_log (show 0 < p by linarith), exp_zero]
  have h2 : p * ∑ i, δ i = c * (p - 1) := by
    have hp0 : p ≠ 0 := by linarith
    field_simp at hturn
    linarith
  have h3 : ∑ i, δ i * (p - exp (t i)) = p * ∑ i, δ i - ∑ i, exp (t i) * δ i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h3, h2]; ring

/-- **A step made at `s` and undone at `t`** has degree `e^t − e^s`. -/
theorem away_and_back {p s t : ℝ} (hp : 1 < p) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ log p) : degree p (chain 0 ![s, t] ![-1, 1]) 0 = exp t - exp s := by
  rw [degree_is_dates hp 0 (fun i => by fin_cases i; exacts [⟨hs, hst.trans ht⟩, ⟨hs.trans hst, ht⟩]) (by simp)]
  simp [Fin.sum_univ_two]; ring

/-- **Kept for a whole turn: `p − 1`.** -/
theorem full_turn {p : ℝ} (hp : 1 < p) : degree p (chain 0 ![0, log p] ![-1, 1]) 0 = p - 1 := by
  rw [away_and_back hp le_rfl (log_pos hp).le le_rfl, exp_log (by linarith), exp_zero]

/-- The weight of one turn. -/
def turn (p : ℝ) : ℝ := ∫ s in (0 : ℝ)..log p, exp s

theorem turn_eq {p : ℝ} (hp : 0 < p) : turn p = p - 1 := by rw [turn, integral_exp, exp_log hp, exp_zero]

/-- **The class of Frobenius**: if it multiplies every class by `p`, it moves `M` by `p − 1` times the class of `M`. -/
theorem frobenius_step {A : Type*} [AddCommGroup A] {p : ℤ} {Φ M : A} (h : Φ = p • M) : Φ - M = (p - 1) • M := by rw [h, sub_smul, one_smul]

/-! ## The network -/

/-- **The Hasse invariant is a step by Frobenius**: its weight is the degree of a full turn. -/
theorem hasse_is_a_turn {R : Type*} [CommRing R] {q : ℕ} [Fact q.Prime] [CharP R q] (W : WeierstrassCurve R) (v : WeierstrassCurve.VariableChange R) :
    ∃ n : ℕ, (n : ℝ) = turn q ∧ (v • W).hasseInvariant q = ((v.u⁻¹ : Rˣ) : R) ^ n * W.hasseInvariant q := by
  have h1 : 1 ≤ q := (Fact.out : q.Prime).one_lt.le
  refine ⟨q - 1, ?_, ?_⟩
  · rw [turn_eq (by exact_mod_cast h1), Nat.cast_sub h1, Nat.cast_one]
  · exact WeierstrassCurve.hasseInvariant_variableChange W v

/-- **Eichler's mass is a twelfth of a turn.** -/
theorem mass_is_a_turn {p : ℕ} (hp : p.Prime) : ((ModularCurve.eichlerMass 1 p : ℚ) : ℝ) = 1 / 12 * turn p := by
  rw [ModularCurve.eichlerMass, ModularCurve.dedekindPsi_one, turn_eq (by exact_mod_cast hp.pos)]
  push_cast; ring

/-- And `−ζ(−1)` for each unit of the turn. -/
theorem mass_is_zeta_turn {p : ℕ} (hp : p.Prime) : ((ModularCurve.eichlerMass 1 p : ℚ) : ℂ) = -riemannZeta (-1) * (turn p : ℝ) := by
  have h1 := RH.RootTriangle.mass_is_zeta p
  rw [turn_eq (by exact_mod_cast hp.pos), ModularCurve.eichlerMass, ModularCurve.dedekindPsi_one]
  push_cast
  linear_combination h1

end RH.DatedLeg

#print axioms RH.DatedLeg.cut_free
#print axioms RH.DatedLeg.degree_is_dates
#print axioms RH.DatedLeg.full_turn
#print axioms RH.DatedLeg.hasse_is_a_turn
#print axioms RH.DatedLeg.mass_is_a_turn
#print axioms RH.DatedLeg.mass_is_zeta_turn
