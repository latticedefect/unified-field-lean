import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# A weak drag of this kind leaves a circle a circle, and shrinks it

For `Spiral.lean`. Two bodies move by Newton's force and by the tide of their own field (`Reaction.lean`). Here are the four numbers of such a motion, in units in which the first circle has the size 1 and the mass is 1: `k = 1/r`, `p = r'`, the angular momentum `L`, and `j = 1/L`. `ε` is the strength of the tide.

* `Slow ε T k p L j`: the equations of the four numbers, for the time `T`, from a circle.
* **`slow_near`**: for every `δ > 0` there are `C` and `ε₀`, such that for `ε ≤ ε₀` and up to the part `1 − δ` of the time `5/(256 ε)` the orbit is a circle up to `C ε`, and `L⁸ = 1 − (256/5) ε t` up to `C ε`.

**How.** `e = ½ p² + ½ (L/r − 1/L)²` is what the orbit has above the circle of its angular momentum. The drag feeds it at the first order in `ε`, and that would be too much over a time `1/ε`. But what it feeds is a change along the motion, `G p'`, and can be taken off: `e − ε G p` grows only at the third order (`grow`). So `e` stays at `C ε²`.

**Triviality check.** That a weak drag shrinks a circle slowly is the adiabatic argument of every textbook. Here it is a theorem with a bound that is uniform over the whole time of the fall, and it is not known to Mathlib (averaging is not there).
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Set Filter Topology

/-! ## 1. The numbers of the motion -/

/-- What the drag takes from the angular momentum. -/
def dragB (k L p : ℝ) : ℝ := 2 / 5 * k ^ 3 * (8 * k - 24 * L ^ 2 * k ^ 2 + 36 * p ^ 2)

/-- What it does along the radius. -/
def dragA (k L p : ℝ) : ℝ := 2 / 5 * k * (8 / 3 * k ^ 3 + 72 * L ^ 2 * k ^ 4 - 28 * p ^ 2 * k ^ 2) + dragB k L p

/-- **The motion, in its four numbers**, from a circle of the size 1. -/
structure Slow (ε T : ℝ) (k p L j : ℝ → ℝ) : Prop where
  dk : ∀ t ∈ Ico 0 T, HasDerivWithinAt k (-(k t ^ 2 * p t)) (Ici 0) t
  dp : ∀ t ∈ Ico 0 T, HasDerivWithinAt p (k t ^ 2 * L t * (L t * k t - j t) + ε * (dragA (k t) (L t) (p t) * p t)) (Ici 0) t
  dL : ∀ t ∈ Ico 0 T, HasDerivWithinAt L (ε * (dragB (k t) (L t) (p t) * L t)) (Ici 0) t
  dj : ∀ t ∈ Ico 0 T, HasDerivWithinAt j (-(ε * (dragB (k t) (L t) (p t) * j t))) (Ici 0) t
  inv : ∀ t ∈ Ico 0 T, 0 < L t ∧ L t * j t = 1
  k0 : k 0 = 1
  p0 : p 0 = 0
  L0 : L 0 = 1
  j0 : j 0 = 1

/-- What the orbit has above a circle. -/
def above (k p L j : ℝ) : ℝ := p ^ 2 / 2 + (L * k - j) ^ 2 / 2

/-- What the drag feeds and takes back. -/
def swingG (k L j p : ℝ) : ℝ := 4 / 5 * j ^ 2 * k * (8 * k - 24 * L ^ 2 * k ^ 2 + 36 * p ^ 2)

/-- The two parts of its change. -/
def part1 (ε k L j p : ℝ) : ℝ := 4 / 5 * (-(j ^ 2 * k ^ 2 * (8 * k - 24 * L ^ 2 * k ^ 2 + 36 * p ^ 2)) + j ^ 2 * k * (-(8 * k ^ 2) + 48 * L ^ 2 * k ^ 3 + 72 * (k ^ 2 * L * (L * k - j) + ε * (dragA k L p * p))))
def part2 (k L j p : ℝ) : ℝ := 4 / 5 * (-(2 * dragB k L p * j ^ 2 * k * (8 * k - 24 * L ^ 2 * k ^ 2 + 36 * p ^ 2)) - 48 * dragB k L p * j ^ 2 * L ^ 2 * k ^ 3)

section slow
variable {ε T : ℝ} {k p L j : ℝ → ℝ}

/-- **The corrected energy grows only at the third order.** -/
theorem grow (h : Slow ε T k p L j) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun t => above (k t) (p t) (L t) (j t) - ε * (swingG (k t) (L t) (j t) (p t) * p t))
      (ε * ((dragA (k t) (L t) (p t) - part1 ε (k t) (L t) (j t) (p t)) * p t ^ 2 + dragB (k t) (L t) (p t) * (L t * k t - j t) ^ 2) - ε ^ 2 * (p t * (part2 (k t) (L t) (j t) (p t) + swingG (k t) (L t) (j t) (p t) * dragA (k t) (L t) (p t)))) (Ici 0) t := by
  have hk := h.dk t ht; have hp := h.dp t ht; have hL := h.dL t ht; have hj := h.dj t ht
  have i := (h.inv t ht).2
  have d1 := ((hp.fun_pow 2).div_const 2).fun_add ((((hL.fun_mul hk).fun_sub hj).fun_pow 2).div_const 2)
  have br := ((hk.const_mul 8).fun_sub (((hL.fun_pow 2).const_mul 24).fun_mul (hk.fun_pow 2))).fun_add ((hp.fun_pow 2).const_mul 36)
  have d2 := (((((hj.fun_pow 2).const_mul (4 / 5)).fun_mul hk).fun_mul br).fun_mul hp).const_mul ε
  refine (d1.fun_sub d2).congr_deriv ?_
  simp only [part1, part2, swingG]
  generalize dragA (k t) (L t) (p t) = a
  have b : dragB (k t) (L t) (p t) = 2 / 5 * k t ^ 3 * (8 * k t - 24 * L t ^ 2 * k t ^ 2 + 36 * p t ^ 2) := rfl
  push_cast
  linear_combination (-2 * ε * (2 / 5 * k t ^ 3 * (8 * k t - 24 * L t ^ 2 * k t ^ 2 + 36 * p t ^ 2)) * j t * (L t * k t - j t)) * i + (2 * ε * j t * (L t * k t - j t)) * b

/-- The eighth power of the angular momentum falls evenly, up to the swing. -/
def rest1 (k L : ℝ) : ℝ := 16 / 5 * L * (8 * ((L ^ 2 * k) ^ 3 + (L ^ 2 * k) ^ 2 + L ^ 2 * k + 1) - 24 * ((L ^ 2 * k) ^ 4 + (L ^ 2 * k) ^ 3 + (L ^ 2 * k) ^ 2 + L ^ 2 * k + 1))
def rest2 (k L p : ℝ) : ℝ := 16 / 5 * 36 * L ^ 2 * (L ^ 2 * k) ^ 3 * p

theorem eighth (h : Slow ε T k p L j) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun t => L t ^ 8 + 256 / 5 * ε * t) (ε * ((L t * k t - j t) * rest1 (k t) (L t) + p t * rest2 (k t) (L t) (p t))) (Ici 0) t := by
  have i := (h.inv t ht).2
  refine (((h.dL t ht).fun_pow 8).fun_add ((hasDerivWithinAt_id t _).const_mul (256 / 5 * ε))).congr_deriv ?_
  simp only [rest1, rest2, dragB]
  push_cast
  linear_combination (ε * (16 / 5 * (8 * ((L t ^ 2 * k t) ^ 3 + (L t ^ 2 * k t) ^ 2 + L t ^ 2 * k t + 1) - 24 * ((L t ^ 2 * k t) ^ 4 + (L t ^ 2 * k t) ^ 3 + (L t ^ 2 * k t) ^ 2 + L t ^ 2 * k t + 1)))) * i
end slow

/-! ## 2. Bounds -/

/-- A continuous number of five numbers is bounded where they are. -/
theorem box_bound {f : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ} (hf : Continuous f) (D : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ e k L j p : ℝ, |e| ≤ D → |k| ≤ D → |L| ≤ D → |j| ≤ D → |p| ≤ D → |f (e, k, L, j, p)| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ × ℝ × ℝ × ℝ × ℝ) D).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun e k L j p he hk hL hj hp => (hC _ ?_).trans (le_max_left _ _)⟩
  rw [mem_closedBall_zero_iff]
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  exact ⟨he, hk, hL, hj, hp⟩

/-- **A number that is under 1 as long as it was at most 1 stays under 1.** -/
theorem stays {F : ℝ → ℝ} {τ : ℝ} (hc : ContinuousOn F (Icc 0 τ)) (h0 : F 0 < 1) (h : ∀ t ∈ Icc 0 τ, (∀ u ∈ Icc 0 t, F u ≤ 1) → F t < 1) : ∀ t ∈ Icc 0 τ, F t < 1 := by
  by_contra hn
  push Not at hn
  obtain ⟨s, hs, h1⟩ := hn
  have cB : IsCompact (Icc 0 τ ∩ F ⁻¹' Ici 1) := by
    refine isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨t, ⟨ht, hF⟩, hl⟩ := cB.exists_isLeast ⟨s, hs, h1⟩
  have before : ∀ u ∈ Ico 0 t, F u < 1 := fun u hu => by
    by_contra c; push Not at c
    exact absurd (hl ⟨⟨hu.1, hu.2.le.trans ht.2⟩, c⟩) (not_le.2 hu.2)
  have t0 : 0 < t := lt_of_le_of_ne ht.1 fun e => absurd hF (by rw [← e]; exact not_le.2 h0)
  have at_t : F t ≤ 1 := by
    have cw : ContinuousWithinAt F (Ico 0 t) t := (hc t ht).mono fun u hu => ⟨hu.1, hu.2.le.trans ht.2⟩
    have cl : t ∈ closure (Ico 0 t) := by rw [closure_Ico t0.ne]; exact right_mem_Icc.2 t0.le
    have := mem_closure_iff_nhdsWithin_neBot.1 cl
    exact le_of_tendsto cw (eventually_nhdsWithin_of_forall fun u hu => (before u hu).le)
  exact absurd (h t ht fun u hu => (eq_or_lt_of_le hu.2).elim (fun e => e ▸ at_t) fun l => (before u ⟨hu.1, l⟩).le) (not_lt.2 hF)

/-- Growth at the rate `K y + c` from nothing. -/
theorem from_zero {y y' : ℝ → ℝ} {τ K c : ℝ} (hK : 0 < K) (hd : ∀ t ∈ Icc 0 τ, HasDerivWithinAt y (y' t) (Ici 0) t) (h0 : y 0 ≤ 0) (hb : ∀ t ∈ Icc 0 τ, y' t ≤ K * y t + c) :
    ∀ t ∈ Icc 0 τ, y t ≤ c / K * (Real.exp (K * t) - 1) := by
  intro t ht
  have hd2 : ∀ s ∈ Icc 0 τ, HasDerivWithinAt (fun s => (y s + c / K) * Real.exp (-(K * s))) ((y' s - K * y s - c) * Real.exp (-(K * s))) (Ici 0) s := fun s hs => by
    have e : HasDerivWithinAt (fun s : ℝ => Real.exp (-(K * s))) (Real.exp (-(K * s)) * -K) (Ici 0) s := by
      have l : HasDerivAt (fun s : ℝ => -(K * s)) (-K) s := by simpa using ((hasDerivAt_id s).const_mul K).fun_neg
      exact l.exp.hasDerivWithinAt
    refine (((hd s hs).add_const (c / K)).fun_mul e).congr_deriv ?_
    field_simp; ring
  have m := image_le_of_deriv_right_le_deriv_boundary (f := fun s => (y s + c / K) * Real.exp (-(K * s))) (B := fun _ => c / K) (B' := fun _ => 0) (a := 0) (b := τ)
    (fun s hs => ((hd2 s hs).continuousWithinAt).mono fun u hu => hu.1) (fun s hs => (hd2 s (Ico_subset_Icc_self hs)).mono (Ici_subset_Ici.2 hs.1)) (by simp; exact h0) continuousOn_const (fun s _ => hasDerivWithinAt_const _ _ _)
    (fun s hs => mul_nonpos_of_nonpos_of_nonneg (by linarith [hb s (Ico_subset_Icc_self hs)]) (Real.exp_pos _).le) ht
  have e1 : Real.exp (-(K * t)) * Real.exp (K * t) = 1 := by rw [← Real.exp_add]; simp
  have m2 := mul_le_mul_of_nonneg_right m (Real.exp_pos (K * t)).le
  rw [mul_assoc, e1, mul_one] at m2
  linarith

/-! ## 3. The box -/

/-- How large the four numbers can get. -/
def reachD (δ : ℝ) : ℝ := 2 + (1 + 2 / δ) * (2 / δ)

theorem reachD_ge {δ : ℝ} (hδ : 0 < δ) : 2 ≤ reachD δ ∧ 2 / δ ≤ reachD δ := by
  have : 0 < 2 / δ := by positivity
  unfold reachD; constructor <;> nlinarith

theorem L_le_two {l : ℝ} (h8 : l ^ 8 ≤ 2) : l ≤ 2 := by
  by_contra c; push Not at c
  have := pow_lt_pow_left₀ c (by norm_num) (by norm_num : (8 : ℕ) ≠ 0)
  norm_num at this; linarith

theorem j_le {δ l i : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (h8 : δ / 2 ≤ l ^ 8) (hi : l * i = 1) : i ≤ 2 / δ := by
  have J1 : 1 < 2 / δ := by rw [lt_div_iff₀ hδ]; linarith
  by_contra c; push Not at c
  have h : l ^ 8 * i ^ 8 = 1 := by rw [← mul_pow, hi, one_pow]
  have i8 : 2 / δ < i ^ 8 := c.trans_le (le_self_pow₀ (by linarith) (by norm_num))
  have e : δ / 2 * (2 / δ) = 1 := by field_simp
  have p1 := mul_lt_mul_of_pos_left i8 (by positivity : 0 < δ / 2)
  have p2 := mul_le_mul_of_nonneg_right h8 (by positivity : 0 ≤ i ^ 8)
  linarith

theorem in_box {δ k p l i : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (h1 : above k p l i ≤ 1 / 2) (h8 : δ / 2 ≤ l ^ 8) (h2 : l ^ 8 ≤ 2) (l0 : 0 < l) (hi : l * i = 1) :
    |k| ≤ reachD δ ∧ |l| ≤ reachD δ ∧ |i| ≤ reachD δ ∧ |p| ≤ reachD δ := by
  obtain ⟨d2, dJ⟩ := reachD_ge hδ
  have l2 := L_le_two h2
  have iJ := j_le hδ hδ1 h8 hi
  have i0 : 0 < i := by
    by_contra c; push Not at c
    linarith [mul_nonpos_of_nonneg_of_nonpos l0.le c]
  unfold above at h1
  have q1 := sq_nonneg (l * k - i); have q2 := sq_nonneg p
  have pb : |p| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have wb : |l * k - i| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have ke : k = (l * k - i + i) * i := by linear_combination -k * hi
  refine ⟨?_, by rw [abs_of_pos l0]; linarith, by rw [abs_of_pos i0]; linarith, pb.trans (by linarith)⟩
  have s : |l * k - i + i| ≤ 1 + 2 / δ := (abs_add_le _ _).trans (by rw [abs_of_pos i0]; linarith)
  have m := mul_le_mul s iJ i0.le (by positivity)
  rw [ke, abs_mul, abs_of_pos i0]
  exact m.trans (by unfold reachD; linarith)

/-- **One bound for all that the drag does in the box.** -/
theorem box_all (D : ℝ) : ∃ A : ℝ, 1 ≤ A ∧ ∀ e k l i p : ℝ, |e| ≤ D → |k| ≤ D → |l| ≤ D → |i| ≤ D → |p| ≤ D →
    |dragB k l p| ≤ A ∧ |swingG k l i p| ≤ A ∧ |dragA k l p - part1 e k l i p| ≤ A ∧ |part2 k l i p + swingG k l i p * dragA k l p| ≤ A ∧ |rest1 k l| ≤ A ∧ |rest2 k l p| ≤ A := by
  obtain ⟨a1, h1, b1⟩ := box_bound (f := fun x => dragB x.2.1 x.2.2.1 x.2.2.2.2) (by unfold dragB; fun_prop) D
  obtain ⟨a2, h2, b2⟩ := box_bound (f := fun x => swingG x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (by unfold swingG; fun_prop) D
  obtain ⟨a3, h3, b3⟩ := box_bound (f := fun x => dragA x.2.1 x.2.2.1 x.2.2.2.2 - part1 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (by unfold part1 dragA dragB; fun_prop) D
  obtain ⟨a4, h4, b4⟩ := box_bound (f := fun x => part2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 + swingG x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 * dragA x.2.1 x.2.2.1 x.2.2.2.2) (by unfold part2 swingG dragA dragB; fun_prop) D
  obtain ⟨a5, h5, b5⟩ := box_bound (f := fun x => rest1 x.2.1 x.2.2.1) (by unfold rest1; fun_prop) D
  obtain ⟨a6, h6, b6⟩ := box_bound (f := fun x => rest2 x.2.1 x.2.2.1 x.2.2.2.2) (by unfold rest2; fun_prop) D
  refine ⟨a1 + a2 + a3 + a4 + a5 + a6 + 1, by linarith, fun e k l i p he hk hl hi hp => ?_⟩
  exact ⟨(b1 e k l i p he hk hl hi hp).trans (by linarith), (b2 e k l i p he hk hl hi hp).trans (by linarith), (b3 e k l i p he hk hl hi hp).trans (by linarith),
    (b4 e k l i p he hk hl hi hp).trans (by linarith), (b5 e k l i p he hk hl hi hp).trans (by linarith), (b6 e k l i p he hk hl hi hp).trans (by linarith)⟩

/-! ## 4. The inequalities, for numbers -/

section numbers
variable {A ε p w e g a b c Y : ℝ}

/-- What is taken off is small against what is left. -/
theorem off_small (e0 : 0 < ε) (he : p ^ 2 / 2 + w ^ 2 / 2 = e) (hg : |g| ≤ A) : e ≤ 2 * (e - ε * (g * p)) + 2 * A ^ 2 * ε ^ 2 := by
  have g2 : g * p ≤ A * |p| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hg (abs_nonneg _))
  have g3 := mul_le_mul_of_nonneg_left g2 e0.le
  have q := sq_nonneg (A * ε - |p| / 2)
  have s := sq_abs p
  have w2 := sq_nonneg w
  nlinarith

/-- The third order. -/
theorem third (A0 : 0 ≤ A) (e0 : 0 < ε) (he : p ^ 2 / 2 + w ^ 2 / 2 = e) (ha : |a| ≤ A) (hb : |b| ≤ A) (hc : |c| ≤ A) (hY : e ≤ 2 * Y + 2 * A ^ 2 * ε ^ 2) :
    ε * (a * p ^ 2 + b * w ^ 2) - ε ^ 2 * (p * c) ≤ 6 * A * ε * Y + (6 * A ^ 3 + A) * ε ^ 3 := by
  have t1 : a * p ^ 2 ≤ A * p ^ 2 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans ha) (sq_nonneg _)
  have t2 : b * w ^ 2 ≤ A * w ^ 2 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hb) (sq_nonneg _)
  have t3 : -(p * c) ≤ |p| * A := (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hc (abs_nonneg _))
  have t4 : ε * |p| ≤ ε ^ 2 + e := by
    have q := sq_nonneg (ε - |p|); have s := sq_abs p; have w2 := sq_nonneg w; have e2 := sq_nonneg ε
    nlinarith
  have s1 : ε * (a * p ^ 2 + b * w ^ 2) ≤ ε * (2 * A * e) := by
    refine mul_le_mul_of_nonneg_left ?_ e0.le
    have : 2 * A * e = A * p ^ 2 + A * w ^ 2 := by rw [← he]; ring
    linarith
  have s2 := mul_le_mul_of_nonneg_left t3 (sq_nonneg ε)
  have s3 : ε ^ 2 * (|p| * A) ≤ A * ε * (ε ^ 2 + e) := by
    have := mul_le_mul_of_nonneg_left t4 (mul_nonneg A0 e0.le)
    calc _ = A * ε * (ε * |p|) := by ring
      _ ≤ _ := this
  have s4 : A * ε * (3 * e) ≤ A * ε * (3 * (2 * Y + 2 * A ^ 2 * ε ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg A0 e0.le)
  calc _ = ε * (a * p ^ 2 + b * w ^ 2) + ε ^ 2 * -(p * c) := by ring
    _ ≤ ε * (2 * A * e) + A * ε * (ε ^ 2 + e) := add_le_add s1 (s2.trans s3)
    _ = A * ε * (3 * e) + A * ε ^ 3 := by ring
    _ ≤ A * ε * (3 * (2 * Y + 2 * A ^ 2 * ε ^ 2)) + A * ε ^ 3 := by linarith
    _ = _ := by ring
end numbers

/-- What the orbit has above a circle, at most, over `ε²`. -/
def capE (A : ℝ) : ℝ := 2 * ((6 * A ^ 3 + A) / (6 * A) * (Real.exp (6 * A) - 1)) + 2 * A ^ 2

theorem capE_ge {A : ℝ} (hA : 1 ≤ A) : 2 ≤ capE A ∧ 0 ≤ (6 * A ^ 3 + A) / (6 * A) * (Real.exp (6 * A) - 1) := by
  have h0 : 0 ≤ Real.exp (6 * A) - 1 := by linarith [Real.one_le_exp (by positivity : 0 ≤ 6 * A)]
  have h1 : 0 ≤ (6 * A ^ 3 + A) / (6 * A) * (Real.exp (6 * A) - 1) := mul_nonneg (by positivity) h0
  exact ⟨by unfold capE; nlinarith, h1⟩

/-! ## 5. The circle stays a circle -/

section inside
variable {δ A ε T τ : ℝ} {k p L j : ℝ → ℝ}

/-- What the orbit keeps to as long as it is in the box. -/
def Kept3 (δ : ℝ) (k p L j : ℝ → ℝ) (u : ℝ) : Prop := above (k u) (p u) (L u) (j u) ≤ 1 / 2 ∧ δ / 2 ≤ L u ^ 8 ∧ L u ^ 8 ≤ 2

theorem inside_energy (hδ : 0 < δ) (hδ1 : δ < 1) (hA : 1 ≤ A)
    (hb : ∀ e k l i p : ℝ, |e| ≤ reachD δ → |k| ≤ reachD δ → |l| ≤ reachD δ → |i| ≤ reachD δ → |p| ≤ reachD δ →
      |dragB k l p| ≤ A ∧ |swingG k l i p| ≤ A ∧ |dragA k l p - part1 e k l i p| ≤ A ∧ |part2 k l i p + swingG k l i p * dragA k l p| ≤ A ∧ |rest1 k l| ≤ A ∧ |rest2 k l p| ≤ A)
    (e0 : 0 < ε) (e1 : ε ≤ 1) (hT : ε * T ≤ 1) (h : Slow ε T k p L j) (hτ : τ < T) (hQ : ∀ u ∈ Icc 0 τ, Kept3 δ k p L j u) :
    ∀ t ∈ Icc 0 τ, above (k t) (p t) (L t) (j t) ≤ capE A * ε ^ 2 := by
  have A0 : 0 ≤ A := by linarith
  have mem : ∀ {t}, t ∈ Icc 0 τ → t ∈ Ico 0 T := fun ht => ⟨ht.1, ht.2.trans_lt hτ⟩
  have eD : |ε| ≤ reachD δ := by rw [abs_of_pos e0]; linarith [(reachD_ge hδ).1]
  have b : ∀ t ∈ Icc 0 τ, _ := fun t ht => by
    obtain ⟨q1, q2, q3⟩ := hQ t ht
    obtain ⟨l0, lj⟩ := h.inv t (mem ht)
    obtain ⟨s2, s3, s4, s5⟩ := in_box hδ hδ1 q1 q2 q3 l0 lj
    exact hb ε (k t) (L t) (j t) (p t) eD s2 s3 s4 s5
  have eY : ∀ t ∈ Icc 0 τ, above (k t) (p t) (L t) (j t) ≤ 2 * (above (k t) (p t) (L t) (j t) - ε * (swingG (k t) (L t) (j t) (p t) * p t)) + 2 * A ^ 2 * ε ^ 2 := fun t ht => off_small e0 (w := L t * k t - j t) rfl (b t ht).2.1
  have up := from_zero (K := 6 * A * ε) (c := (6 * A ^ 3 + A) * ε ^ 3) (by positivity) (fun t ht => grow h (mem ht)) (by simp only [h.k0, h.p0, h.L0, h.j0, above]; norm_num) fun t ht =>
    third A0 e0 (w := L t * k t - j t) rfl (b t ht).2.2.1 (b t ht).1 (b t ht).2.2.2.1 (eY t ht)
  intro t ht
  have u := up t ht
  have tε : ε * t ≤ 1 := (mul_le_mul_of_nonneg_left (ht.2.trans hτ.le) e0.le).trans hT
  have x : Real.exp (6 * A * ε * t) - 1 ≤ Real.exp (6 * A) - 1 := by
    refine sub_le_sub_right (Real.exp_le_exp.2 ?_) _
    have := mul_le_mul_of_nonneg_left tε (by positivity : 0 ≤ 6 * A)
    calc _ = 6 * A * (ε * t) := by ring
      _ ≤ _ := by linarith
  have y : (6 * A ^ 3 + A) * ε ^ 3 / (6 * A * ε) = (6 * A ^ 3 + A) / (6 * A) * ε ^ 2 := by field_simp
  rw [y] at u
  have z := u.trans (mul_le_mul_of_nonneg_left x (by positivity))
  have f := eY t ht
  calc _ ≤ _ := f
    _ ≤ 2 * ((6 * A ^ 3 + A) / (6 * A) * ε ^ 2 * (Real.exp (6 * A) - 1)) + 2 * A ^ 2 * ε ^ 2 := by linarith
    _ = _ := by unfold capE; ring

theorem inside_eighth (hδ : 0 < δ) (hδ1 : δ < 1) (hA : 1 ≤ A)
    (hb : ∀ e k l i p : ℝ, |e| ≤ reachD δ → |k| ≤ reachD δ → |l| ≤ reachD δ → |i| ≤ reachD δ → |p| ≤ reachD δ →
      |dragB k l p| ≤ A ∧ |swingG k l i p| ≤ A ∧ |dragA k l p - part1 e k l i p| ≤ A ∧ |part2 k l i p + swingG k l i p * dragA k l p| ≤ A ∧ |rest1 k l| ≤ A ∧ |rest2 k l p| ≤ A)
    (e0 : 0 < ε) (e1 : ε ≤ 1) (hT : ε * T ≤ 1) (h : Slow ε T k p L j) (hτ : τ < T) (hQ : ∀ u ∈ Icc 0 τ, Kept3 δ k p L j u) :
    ∀ t ∈ Icc 0 τ, |L t ^ 8 - (1 - 256 / 5 * ε * t)| ≤ 2 * A * capE A * ε := by
  have E2 := (capE_ge hA).1
  have eE := inside_energy hδ hδ1 hA hb e0 e1 hT h hτ hQ
  have mem : ∀ {t}, t ∈ Icc 0 τ → t ∈ Ico 0 T := fun ht => ⟨ht.1, ht.2.trans_lt hτ⟩
  have eD : |ε| ≤ reachD δ := by rw [abs_of_pos e0]; linarith [(reachD_ge hδ).1]
  have bd : ∀ s ∈ Icc 0 τ, ‖ε * ((L s * k s - j s) * rest1 (k s) (L s) + p s * rest2 (k s) (L s) (p s))‖ ≤ 2 * A * capE A * ε ^ 2 := fun s hs => by
    obtain ⟨q1, q2, q3⟩ := hQ s hs
    obtain ⟨l0, lj⟩ := h.inv s (mem hs)
    obtain ⟨s2, s3, s4, s5⟩ := in_box hδ hδ1 q1 q2 q3 l0 lj
    obtain ⟨-, -, -, -, b5, b6⟩ := hb ε (k s) (L s) (j s) (p s) eD s2 s3 s4 s5
    have q := eE s hs
    unfold above at q
    have p2 := sq_nonneg (p s); have w2 := sq_nonneg (L s * k s - j s)
    have E1 : 2 * capE A * ε ^ 2 ≤ (capE A * ε) ^ 2 := by
      rw [mul_pow, sq (capE A)]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right E2 (by linarith)) (sq_nonneg _)
    have Ee : 0 ≤ capE A * ε := mul_nonneg (by linarith) e0.le
    have pb : |p s| ≤ capE A * ε := abs_le_of_sq_le_sq (by linarith) Ee
    have wb : |L s * k s - j s| ≤ capE A * ε := abs_le_of_sq_le_sq (by linarith) Ee
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos e0]
    have r1 : |(L s * k s - j s) * rest1 (k s) (L s) + p s * rest2 (k s) (L s) (p s)| ≤ capE A * ε * A + capE A * ε * A := (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]; exact add_le_add (mul_le_mul wb b5 (abs_nonneg _) Ee) (mul_le_mul pb b6 (abs_nonneg _) Ee))
    exact (mul_le_mul_of_nonneg_left r1 e0.le).trans (le_of_eq (by ring))
  intro t ht
  have c := norm_image_sub_le_of_norm_deriv_right_le_segment (f := fun s => L s ^ 8 + 256 / 5 * ε * s) (a := 0) (b := τ) (fun s hs => ((eighth h (mem hs)).continuousWithinAt).mono fun u hu => hu.1)
    (fun s hs => (eighth h (mem (Ico_subset_Icc_self hs))).mono (Ici_subset_Ici.2 hs.1)) (fun s hs => bd s (Ico_subset_Icc_self hs)) t ht
  simp only [h.L0, Real.norm_eq_abs] at c
  have e : L t ^ 8 + 256 / 5 * ε * t - (1 ^ 8 + 256 / 5 * ε * 0) = L t ^ 8 - (1 - 256 / 5 * ε * t) := by ring
  rw [e, sub_zero] at c
  have tε : ε * t ≤ 1 := (mul_le_mul_of_nonneg_left (ht.2.trans hτ.le) e0.le).trans hT
  have m := mul_le_mul_of_nonneg_left tε (by have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * A) (by linarith : 0 ≤ capE A)) e0.le; exact this : 0 ≤ 2 * A * capE A * ε)
  calc _ ≤ _ := c
    _ = 2 * A * capE A * ε * (ε * t) := by ring
    _ ≤ _ := by linarith
end inside

/-- **A weak drag of this kind leaves a circle a circle, and shrinks it at the rate that the energy asks for**, over the whole time of the fall but its last part. -/
theorem slow_near {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) : ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε T : ℝ, 0 < ε → ε ≤ ε₀ → ε * T ≤ (1 - δ) * (5 / 256) → ∀ k p L j : ℝ → ℝ, Slow ε T k p L j →
    ∀ t ∈ Ico 0 T, above (k t) (p t) (L t) (j t) ≤ C * ε ^ 2 ∧ |L t ^ 8 - (1 - 256 / 5 * ε * t)| ≤ C * ε ∧ δ / 2 ≤ L t ^ 8 ∧ L t ≤ 2 := by
  obtain ⟨A, hA, hb⟩ := box_all (reachD δ)
  have E2 := (capE_ge hA).1
  have AE : capE A ≤ 2 * A * capE A := by nlinarith
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * A * capE A := ⟨_, rfl⟩
  have C2 : 2 ≤ C := by rw [hC]; linarith
  refine ⟨C, δ / (4 * C), by linarith, by positivity, fun ε T e0 he hT k p L j h => ?_⟩
  have he2 : C * ε ≤ δ / 4 := by rw [le_div_iff₀ (by positivity)] at he; linarith
  have e1 : ε ≤ 1 := by nlinarith
  have hT1 : ε * T ≤ 1 := by nlinarith
  have d2 : 0 < 1 - δ / 2 := by linarith
  intro t ht
  have iff : ∀ u, max (2 * above (k u) (p u) (L u) (j u)) (max ((1 - L u ^ 8) / (1 - δ / 2)) (L u ^ 8 / 2)) ≤ 1 → Kept3 δ k p L j u := fun u hu => by
    simp only [max_le_iff, div_le_one d2] at hu; exact ⟨by linarith [hu.1], by linarith [hu.2.1], by linarith [hu.2.2]⟩
  have cF : ContinuousOn (fun u => max (2 * above (k u) (p u) (L u) (j u)) (max ((1 - L u ^ 8) / (1 - δ / 2)) (L u ^ 8 / 2))) (Icc 0 t) := by
    have c : ∀ {g g' : ℝ → ℝ}, (∀ s ∈ Ico 0 T, HasDerivWithinAt g (g' s) (Ici 0) s) → ContinuousOn g (Icc 0 t) := fun hg s hs => ((hg s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousWithinAt).mono fun u hu => hu.1
    have ck := c h.dk; have cp := c h.dp; have cL := c h.dL; have cj := c h.dj
    simp only [above]
    exact ContinuousOn.sup (by fun_prop) (ContinuousOn.sup (by fun_prop) (by fun_prop))
  have good := stays cF (by simp only [h.k0, h.p0, h.L0, h.j0, above]; norm_num) fun s hs hu => by
    have hsT := hs.2.trans_lt ht.2
    have hq : ∀ u ∈ Icc 0 s, Kept3 δ k p L j u := fun u hu' => iff u (hu u hu')
    have r1 := inside_energy hδ hδ1 hA hb e0 e1 hT1 h hsT hq s (right_mem_Icc.2 hs.1)
    have r2 := abs_le.1 ((inside_eighth hδ hδ1 hA hb e0 e1 hT1 h hsT hq s (right_mem_Icc.2 hs.1)).trans (le_of_eq (by rw [hC])) |>.trans he2)
    have sT : ε * s ≤ (1 - δ) * (5 / 256) := (mul_le_mul_of_nonneg_left hsT.le e0.le).trans hT
    have s0 : 0 ≤ ε * s := mul_nonneg e0.le hs.1
    have r3 : capE A * ε ^ 2 ≤ C * ε * ε := by rw [hC]; nlinarith [mul_le_mul_of_nonneg_right AE (sq_nonneg ε)]
    have r4 : C * ε * ε ≤ δ / 4 * 1 := mul_le_mul he2 e1 e0.le (by positivity)
    simp only [max_lt_iff, div_lt_one d2]
    exact ⟨by linarith, by linarith [r2.1], by linarith [r2.2]⟩
  have q : ∀ u ∈ Icc 0 t, Kept3 δ k p L j u := fun u hu => iff u (good u hu).le
  have r1 := inside_energy hδ hδ1 hA hb e0 e1 hT1 h ht.2 q t (right_mem_Icc.2 ht.1)
  have r2 := inside_eighth hδ hδ1 hA hb e0 e1 hT1 h ht.2 q t (right_mem_Icc.2 ht.1)
  have qt := q t (right_mem_Icc.2 ht.1)
  exact ⟨r1.trans (by rw [hC]; exact mul_le_mul_of_nonneg_right AE (sq_nonneg _)), r2.trans (le_of_eq (by rw [hC])), qt.2.1, L_le_two qt.2.2⟩

end RH.PairWaves

end

#print axioms RH.PairWaves.grow
#print axioms RH.PairWaves.eighth
#print axioms RH.PairWaves.slow_near
