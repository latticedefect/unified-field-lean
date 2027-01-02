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
theorem from_zero {y y' : ℝ → ℝ} {τ K c : ℝ} (hK : 0 < K) (hc : 0 ≤ c) (hd : ∀ t ∈ Icc 0 τ, HasDerivWithinAt y (y' t) (Ici 0) t) (h0 : y 0 ≤ 0) (hb : ∀ t ∈ Icc 0 τ, y' t ≤ K * y t + c) :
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

/-! ## 3. The circle stays a circle -/

/-- **A weak drag of this kind leaves a circle a circle, and shrinks it at the rate that the energy asks for**, over the whole time of the fall but its last part. -/
theorem slow_near {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) : ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε T : ℝ, 0 < ε → ε ≤ ε₀ → T * ε ≤ (1 - δ) * (5 / 256) → ∀ k p L j : ℝ → ℝ, Slow ε T k p L j →
    ∀ t ∈ Ico 0 T, above (k t) (p t) (L t) (j t) ≤ C * ε ^ 2 ∧ |L t ^ 8 - (1 - 256 / 5 * ε * t)| ≤ C * ε ∧ δ / 2 ≤ L t ^ 8 ∧ L t ≤ 2 := by
  -- the box
  set J : ℝ := 2 / δ with hJ
  have J1 : 1 < J := by rw [hJ, lt_div_iff₀ hδ]; linarith
  set D : ℝ := 2 + (1 + J) * J with hD
  have D2 : 2 ≤ D := by rw [hD]; nlinarith
  have DJ : J ≤ D := by rw [hD]; nlinarith
  have cB : Continuous fun x : ℝ × ℝ × ℝ × ℝ × ℝ => dragB x.2.1 x.2.2.1 x.2.2.2.2 := by unfold dragB; fun_prop
  have cA : Continuous fun x : ℝ × ℝ × ℝ × ℝ × ℝ => dragA x.2.1 x.2.2.1 x.2.2.2.2 := by unfold dragA dragB; fun_prop
  have cG : Continuous fun x : ℝ × ℝ × ℝ × ℝ × ℝ => swingG x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by unfold swingG; fun_prop
  have c1 : Continuous fun x : ℝ × ℝ × ℝ × ℝ × ℝ => dragA x.2.1 x.2.2.1 x.2.2.2.2 - part1 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by unfold part1 dragA dragB; fun_prop
  have c2 : Continuous fun x : ℝ × ℝ × ℝ × ℝ × ℝ => part2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 + swingG x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 * dragA x.2.1 x.2.2.1 x.2.2.2.2 := by unfold part2 swingG dragA dragB; fun_prop
  have c3 : Continuous fun x : ℝ × ℝ × ℝ × ℝ × ℝ => rest1 x.2.1 x.2.2.1 := by unfold rest1; fun_prop
  have c4 : Continuous fun x : ℝ × ℝ × ℝ × ℝ × ℝ => rest2 x.2.1 x.2.2.1 x.2.2.2.2 := by unfold rest2; fun_prop
  obtain ⟨CB, CB0, hCB⟩ := box_bound cB D
  obtain ⟨CG, CG0, hCG⟩ := box_bound cG D
  obtain ⟨C1, C10, hC1⟩ := box_bound c1 D
  obtain ⟨C2, C20, hC2⟩ := box_bound c2 D
  obtain ⟨C3, C30, hC3⟩ := box_bound c3 D
  obtain ⟨C4, C40, hC4⟩ := box_bound c4 D
  -- one constant for all
  set A : ℝ := CB + CG + C1 + C2 + C3 + C4 + 1 with hA
  have A1 : 1 ≤ A := by rw [hA]; linarith
  set E : ℝ := 2 * ((6 * A ^ 3 + A) / (6 * A) * (Real.exp (6 * A) - 1)) + 2 * A ^ 2 with hE
  have X0 : 0 ≤ Real.exp (6 * A) - 1 := by linarith [Real.one_le_exp (by positivity : 0 ≤ 6 * A)]
  have E0 : 2 ≤ E := by rw [hE]; nlinarith [mul_nonneg (by positivity : 0 ≤ (6 * A ^ 3 + A) / (6 * A)) X0]
  set C : ℝ := E + 2 * A * E with hC
  have C0 : 0 < C := by rw [hC]; positivity
  refine ⟨C, min (1 / 4) (min (δ / (4 * C)) (1 / (4 * C))), C0, by positivity, fun ε T e0 he hT k p L j h => ?_⟩
  have he1 : ε ≤ 1 / 4 := he.trans (min_le_left _ _)
  have he2 : C * ε ≤ δ / 4 := by
    have := he.trans ((min_le_right _ _).trans (min_le_left _ _)); rw [le_div_iff₀ (by positivity)] at this; linarith
  have he3 : C * ε ≤ 1 / 4 := by
    have := he.trans ((min_le_right _ _).trans (min_le_right _ _)); rw [le_div_iff₀ (by positivity)] at this; linarith
  -- what holds as long as the orbit is in the box
  have inside : ∀ τ, τ < T → (∀ u ∈ Icc 0 τ, above (k u) (p u) (L u) (j u) ≤ 1 / 2 ∧ δ / 2 ≤ L u ^ 8 ∧ L u ^ 8 ≤ 2) →
      ∀ t ∈ Icc 0 τ, above (k t) (p t) (L t) (j t) ≤ E * ε ^ 2 ∧ |L t ^ 8 - (1 - 256 / 5 * ε * t)| ≤ 2 * A * E * ε := by
    intro τ hτ hQ
    have mem : ∀ {t}, t ∈ Icc 0 τ → t ∈ Ico 0 T := fun ht => ⟨ht.1, ht.2.trans_lt hτ⟩
    have size : ∀ t ∈ Icc 0 τ, |ε| ≤ D ∧ |k t| ≤ D ∧ |L t| ≤ D ∧ |j t| ≤ D ∧ |p t| ≤ D := fun t ht => by
      obtain ⟨q1, q2, q3⟩ := hQ t ht
      obtain ⟨L0, Lj⟩ := h.inv t (mem ht)
      have L2 : L t ≤ 2 := by
        by_contra c; push Not at c
        have := pow_lt_pow_left₀ c (by norm_num) (by norm_num : (8 : ℕ) ≠ 0)
        norm_num at this; linarith
      have j0 : 0 < j t := by
        by_contra c; push Not at c
        nlinarith [mul_nonpos_of_nonneg_of_nonpos L0.le c]
      have jJ : j t ≤ J := by
        by_contra c; push Not at c
        have h8 : (L t * j t) ^ 8 = 1 := by rw [Lj, one_pow]
        rw [mul_pow] at h8
        have j8 : J < j t ^ 8 := c.trans_le (le_self_pow₀ (by linarith) (by norm_num))
        have : δ / 2 * J = 1 := by rw [hJ]; field_simp
        nlinarith
      unfold above at q1
      have pb : |p t| ≤ 1 := abs_le.2 (by constructor <;> nlinarith [sq_nonneg (L t * k t - j t)])
      have wb : |L t * k t - j t| ≤ 1 := abs_le.2 (by constructor <;> nlinarith [sq_nonneg (p t)])
      have ke : k t = (L t * k t - j t + j t) * j t := by linear_combination -(k t) * Lj
      refine ⟨by rw [abs_of_pos e0]; linarith, ?_, by rw [abs_of_pos L0]; linarith, by rw [abs_of_pos j0]; linarith, pb.trans (by linarith)⟩
      rw [ke, abs_mul, abs_of_pos j0]
      have s : |L t * k t - j t + j t| ≤ 1 + J := (abs_add_le _ _).trans (by rw [abs_of_pos j0]; linarith)
      calc _ ≤ (1 + J) * J := mul_le_mul s jJ j0.le (by linarith)
        _ ≤ D := by rw [hD]; linarith
    have b : ∀ t ∈ Icc 0 τ, |dragB (k t) (L t) (p t)| ≤ A ∧ |swingG (k t) (L t) (j t) (p t)| ≤ A ∧ |dragA (k t) (L t) (p t) - part1 ε (k t) (L t) (j t) (p t)| ≤ A ∧
        |part2 (k t) (L t) (j t) (p t) + swingG (k t) (L t) (j t) (p t) * dragA (k t) (L t) (p t)| ≤ A ∧ |rest1 (k t) (L t)| ≤ A ∧ |rest2 (k t) (L t) (p t)| ≤ A := fun t ht => by
      obtain ⟨s1, s2, s3, s4, s5⟩ := size t ht
      exact ⟨(hCB ε _ _ _ _ s1 s2 s3 s4 s5).trans (by rw [hA]; linarith), (hCG ε _ _ _ _ s1 s2 s3 s4 s5).trans (by rw [hA]; linarith), (hC1 ε _ _ _ _ s1 s2 s3 s4 s5).trans (by rw [hA]; linarith),
        (hC2 ε _ _ _ _ s1 s2 s3 s4 s5).trans (by rw [hA]; linarith), (hC3 ε _ _ _ _ s1 s2 s3 s4 s5).trans (by rw [hA]; linarith), (hC4 ε _ _ _ _ s1 s2 s3 s4 s5).trans (by rw [hA]; linarith)⟩
    -- the corrected energy
    set Y : ℝ → ℝ := fun t => above (k t) (p t) (L t) (j t) - ε * (swingG (k t) (L t) (j t) (p t) * p t) with hY
    have eY : ∀ t ∈ Icc 0 τ, above (k t) (p t) (L t) (j t) ≤ 2 * Y t + 2 * A ^ 2 * ε ^ 2 := fun t ht => by
      obtain ⟨-, b2, -⟩ := b t ht
      have pe : p t ^ 2 ≤ 2 * above (k t) (p t) (L t) (j t) := by unfold above; nlinarith [sq_nonneg (L t * k t - j t)]
      have g1 : ε * (swingG (k t) (L t) (j t) (p t) * p t) ≤ A ^ 2 * ε ^ 2 + p t ^ 2 / 4 := by
        have g2 : swingG (k t) (L t) (j t) (p t) * p t ≤ A * |p t| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right b2 (abs_nonneg _))
        have g3 := mul_le_mul_of_nonneg_left g2 e0.le
        nlinarith [sq_nonneg (A * ε - |p t| / 2), sq_abs (p t)]
      simp only [hY]; linarith
    have up : ∀ t ∈ Icc 0 τ, Y t ≤ (6 * A ^ 3 + A) * ε ^ 3 / (6 * A * ε) * (Real.exp (6 * A * ε * t) - 1) := by
      refine from_zero (by positivity) (by positivity) (fun t ht => grow h (mem ht)) (by simp only [hY, h.k0, h.p0, h.L0, h.j0, above]; norm_num) fun t ht => ?_
      obtain ⟨b1, -, b3, b4, -⟩ := b t ht
      have eb := eY t ht
      set e := above (k t) (p t) (L t) (j t) with hedef
      have he' : p t ^ 2 + (L t * k t - j t) ^ 2 = 2 * e := by rw [hedef]; unfold above; ring
      have t1 : (dragA (k t) (L t) (p t) - part1 ε (k t) (L t) (j t) (p t)) * p t ^ 2 ≤ A * p t ^ 2 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans b3) (sq_nonneg _)
      have t2 : dragB (k t) (L t) (p t) * (L t * k t - j t) ^ 2 ≤ A * (L t * k t - j t) ^ 2 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans b1) (sq_nonneg _)
      have t3 : -(p t * (part2 (k t) (L t) (j t) (p t) + swingG (k t) (L t) (j t) (p t) * dragA (k t) (L t) (p t))) ≤ |p t| * A := (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left b4 (abs_nonneg _))
      have t4 : ε * |p t| ≤ ε ^ 2 + e := by nlinarith [sq_nonneg (ε - |p t|), sq_abs (p t), sq_nonneg (L t * k t - j t), sq_nonneg ε]
      have s1 : ε * ((dragA (k t) (L t) (p t) - part1 ε (k t) (L t) (j t) (p t)) * p t ^ 2 + dragB (k t) (L t) (p t) * (L t * k t - j t) ^ 2) ≤ ε * (2 * A * e) := mul_le_mul_of_nonneg_left (by nlinarith) e0.le
      have s2 := mul_le_mul_of_nonneg_left t3 (by positivity : 0 ≤ ε ^ 2)
      have s3 : ε ^ 2 * (|p t| * A) ≤ A * ε * (ε ^ 2 + e) := by
        have := mul_le_mul_of_nonneg_left t4 (by positivity : 0 ≤ A * ε); nlinarith
      have s4 : A * ε * (3 * e) ≤ A * ε * (3 * (2 * Y t + 2 * A ^ 2 * ε ^ 2)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    have tε : ∀ t ∈ Icc 0 τ, ε * t ≤ 1 := fun t ht => by
      have : t * ε ≤ T * ε := mul_le_mul_of_nonneg_right (ht.2.trans hτ.le) e0.le
      nlinarith
    have eE : ∀ t ∈ Icc 0 τ, above (k t) (p t) (L t) (j t) ≤ E * ε ^ 2 := fun t ht => by
      have u := up t ht
      have x : Real.exp (6 * A * ε * t) - 1 ≤ Real.exp (6 * A) - 1 := by
        refine sub_le_sub_right (Real.exp_le_exp.2 ?_) _
        have := mul_le_mul_of_nonneg_left (tε t ht) (by positivity : 0 ≤ 6 * A); linarith
      have y : (6 * A ^ 3 + A) * ε ^ 3 / (6 * A * ε) = (6 * A ^ 3 + A) / (6 * A) * ε ^ 2 := by field_simp
      rw [y] at u
      have z := u.trans (mul_le_mul_of_nonneg_left x (by positivity))
      have := eY t ht
      rw [hE]; nlinarith
    refine fun t ht => ⟨eE t ht, ?_⟩
    -- the eighth power
    have bd : ∀ s ∈ Icc 0 τ, ‖ε * ((L s * k s - j s) * rest1 (k s) (L s) + p s * rest2 (k s) (L s) (p s))‖ ≤ 2 * A * E * ε ^ 2 := fun s hs => by
      obtain ⟨-, -, -, -, b5, b6⟩ := b s hs
      have q := eE s hs
      unfold above at q
      have E1 : E ≤ E ^ 2 := by nlinarith
      have pb : |p s| ≤ E * ε := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (L s * k s - j s), sq_nonneg ε]) (by positivity)
      have wb : |L s * k s - j s| ≤ E * ε := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p s), sq_nonneg ε]) (by positivity)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos e0]
      have r1 : |(L s * k s - j s) * rest1 (k s) (L s) + p s * rest2 (k s) (L s) (p s)| ≤ E * ε * A + E * ε * A := (abs_add_le _ _).trans (by
        rw [abs_mul, abs_mul]; exact add_le_add (mul_le_mul wb b5 (abs_nonneg _) (by positivity)) (mul_le_mul pb b6 (abs_nonneg _) (by positivity)))
      nlinarith [mul_le_mul_of_nonneg_left r1 e0.le]
    have c := norm_image_sub_le_of_norm_deriv_right_le_segment (f := fun s => L s ^ 8 + 256 / 5 * ε * s) (a := 0) (b := τ) (fun s hs => ((eighth h (mem hs)).continuousWithinAt).mono fun u hu => hu.1)
      (fun s hs => (eighth h (mem (Ico_subset_Icc_self hs))).mono (Ici_subset_Ici.2 hs.1)) (fun s hs => bd s (Ico_subset_Icc_self hs)) t ht
    simp only [h.L0, Real.norm_eq_abs] at c
    have e : L t ^ 8 + 256 / 5 * ε * t - (1 ^ 8 + 256 / 5 * ε * 0) = L t ^ 8 - (1 - 256 / 5 * ε * t) := by ring
    rw [e, sub_zero] at c
    refine c.trans ?_
    have := mul_le_mul_of_nonneg_left (tε t ht) (by positivity : 0 ≤ 2 * A * E * ε); nlinarith
  -- the orbit never leaves the box
  intro t ht
  set F : ℝ → ℝ := fun t => max (2 * above (k t) (p t) (L t) (j t)) (max ((1 - L t ^ 8) / (1 - δ / 2)) (L t ^ 8 / 2)) with hF
  have d2 : 0 < 1 - δ / 2 := by linarith
  have iff : ∀ u, F u ≤ 1 → above (k u) (p u) (L u) (j u) ≤ 1 / 2 ∧ δ / 2 ≤ L u ^ 8 ∧ L u ^ 8 ≤ 2 := fun u hu => by
    simp only [hF, max_le_iff, div_le_one d2] at hu; exact ⟨by linarith [hu.1], by linarith [hu.2.1], by linarith [hu.2.2]⟩
  have cF : ContinuousOn F (Icc 0 t) := by
    have c : ∀ {g g' : ℝ → ℝ}, (∀ s ∈ Ico 0 T, HasDerivWithinAt g (g' s) (Ici 0) s) → ContinuousOn g (Icc 0 t) := fun hg s hs => ((hg s ⟨hs.1, hs.2.trans_lt ht.2⟩).continuousWithinAt).mono fun u hu => hu.1
    have ck := c h.dk; have cp := c h.dp; have cL := c h.dL; have cj := c h.dj
    simp only [hF, above]
    exact ContinuousOn.sup (by fun_prop) (ContinuousOn.sup (by fun_prop) (by fun_prop))
  have good := stays cF (by simp only [hF, h.k0, h.p0, h.L0, h.j0, above]; norm_num) fun s hs hu => by
    have r := inside s (hs.2.trans_lt ht.2) (fun u hu' => iff u (hu u hu')) s (right_mem_Icc.2 hs.1)
    obtain ⟨r1, r2⟩ := r
    have sT : ε * s ≤ (1 - δ) * (5 / 256) := by nlinarith [mul_le_mul_of_nonneg_right (hs.2.trans ht.2.le) e0.le]
    have EC : E * ε ≤ C * ε := mul_le_mul_of_nonneg_right (by rw [hC]; nlinarith) e0.le
    have AC : 2 * A * E * ε ≤ C * ε := mul_le_mul_of_nonneg_right (by rw [hC]; linarith) e0.le
    have r3 := abs_le.1 (r2.trans AC)
    have s0 : 0 ≤ ε * s := mul_nonneg e0.le hs.1
    simp only [hF, max_lt_iff, div_lt_one d2]
    exact ⟨by nlinarith, by linarith [r3.1], by linarith [r3.2]⟩
  have q : ∀ u ∈ Icc 0 t, above (k u) (p u) (L u) (j u) ≤ 1 / 2 ∧ δ / 2 ≤ L u ^ 8 ∧ L u ^ 8 ≤ 2 := fun u hu => iff u (good u hu).le
  obtain ⟨r1, r2⟩ := inside t ht.2 q t (right_mem_Icc.2 ht.1)
  have qt := q t (right_mem_Icc.2 ht.1)
  refine ⟨r1.trans (mul_le_mul_of_nonneg_right (by rw [hC]; nlinarith) (sq_nonneg _)), r2.trans (mul_le_mul_of_nonneg_right (by rw [hC]; linarith) e0.le), qt.2.1, ?_⟩
  by_contra c; push Not at c
  have := pow_lt_pow_left₀ c (by norm_num) (by norm_num : (8 : ℕ) ≠ 0)
  norm_num at this; linarith [qt.2.2]

end RH.PairWaves

end

#print axioms RH.PairWaves.grow
#print axioms RH.PairWaves.eighth
#print axioms RH.PairWaves.slow_near
