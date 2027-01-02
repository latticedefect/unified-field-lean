import Vendor.Whole.Jan01.PairWaves.AnyLap

/-!
# The energy above the circle, with any correction in the law

For `AnyFall.lean`. Two bodies move by an energy `½p² + ½L²k² − k + η U(η, k, p, L)`, `k = 1/r`, with any smooth `U`, and in the tide of the strength `ε`.

* `SlowU`: the equations of the four numbers. `aboveU`: what the orbit has above the circle of its angular momentum, `above` of `Fall.lean`, with `η (U − U on the circle)` put on and the swing `ε G p` taken off.
* **`growU`**: its change is `ε` times a sum in which each term has two small factors, out of `p`, `L k − 1/L`, `η`, `ε`. The terms with one small factor are gone: the correction does no work, and what the tide takes at the first order of `η` is what it takes from the circle.
* `bounded_all`, `nine`, `off_smallU`: one bound for all of it, and the inequalities for numbers.

**How the one dangerous term goes.** The corrected circle is not where Newton's is, so the tide feeds `aboveU` at the order `ε η`. The swing that `Fall.lean` takes off moves with the circle and feeds it back with the other sign: `2 dragB/L² (U_k on the circle − U_k)`, which is small once more.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Set Filter Topology

/-! ## 1. The motion -/

/-- The strength of the correction, the strength of the tide, and the four numbers `k = 1/r`, `p`, `L`, `j = 1/L`. -/
abbrev Six := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

/-- The place of the correction, and the circle of the same angular momentum. -/
def here (z : Six) : Four := (z.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1)
def ring' (z : Six) : Four := (z.1, z.2.2.2.2.2 ^ 2, 0, z.2.2.2.2.1)

/-- **The motion of the energy `½p² + ½L²k² − k + η U` in the tide of the strength `ε`**, with any further part `ε η (a, b)` of the tide. -/
structure SlowU (U a b : Four → ℝ) (η ε T : ℝ) (k p L j : ℝ → ℝ) : Prop where
  dk : ∀ t ∈ Ico 0 T, HasDerivWithinAt k (-(k t ^ 2 * (p t + η * slopeP U (η, k t, p t, L t)))) (Ici 0) t
  dp : ∀ t ∈ Ico 0 T, HasDerivWithinAt p (k t ^ 2 * L t * (L t * k t - j t) + η * k t ^ 2 * slopeK U (η, k t, p t, L t) + ε * (dragA (k t) (L t) (p t) * p t + η * a (η, k t, p t, L t))) (Ici 0) t
  dL : ∀ t ∈ Ico 0 T, HasDerivWithinAt L (ε * (dragB (k t) (L t) (p t) * L t + η * b (η, k t, p t, L t))) (Ici 0) t
  dj : ∀ t ∈ Ico 0 T, HasDerivWithinAt j (-(ε * (dragB (k t) (L t) (p t) * L t + η * b (η, k t, p t, L t)) * j t ^ 2)) (Ici 0) t
  inv : ∀ t ∈ Ico 0 T, 0 < L t ∧ L t * j t = 1

/-- A start near the circle of the size 1. -/
def NearCircle (c η : ℝ) (k p L : ℝ → ℝ) : Prop := |k 0 - 1| ≤ c * η ∧ |p 0| ≤ c * η ∧ |L 0 - 1| ≤ c * η

/-- The six numbers at a time. -/
def sixOf (η ε : ℝ) (k p L j : ℝ → ℝ) (t : ℝ) : Six := (η, ε, k t, p t, L t, j t)

/-! ## 2. The energy above the circle -/

section rates
variable (U a b : Four → ℝ)

/-- The change of the angular momentum, over `ε`. -/
def takeL (z : Six) : ℝ := dragB z.2.2.1 z.2.2.2.2.1 z.2.2.2.1 * z.2.2.2.2.1 + z.1 * b (here z)

/-- What is above a circle, with the correction in it, and with the swing taken off. -/
def aboveU (z : Six) : ℝ := above z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 + z.1 * (U (here z) - U (ring' z)) - z.2.1 * (swingG z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 z.2.2.2.1 * z.2.2.2.1)

/-- The factors of its change. -/
def m4 (z : Six) : ℝ := b (here z) * (z.2.2.1 + z.2.2.2.2.2 ^ 2)
def m5 (z : Six) : ℝ := 2 * z.2.2.2.2.2 ^ 2 * dragB z.2.2.1 z.2.2.2.2.1 z.2.2.2.1
def m6 (z : Six) : ℝ := 2 * z.2.2.2.2.2 ^ 3 * slopeK U (ring' z) * b (here z) + slopeP U (here z) * a (here z)
def m8 (z : Six) : ℝ := a (here z) + slopeP U (here z) * dragA z.2.2.1 z.2.2.2.2.1 z.2.2.2.1 + 4 / 5 * z.2.2.2.2.2 ^ 2 * (16 * z.2.2.1 - 72 * z.2.2.2.2.1 ^ 2 * z.2.2.1 ^ 2 + 36 * z.2.2.2.1 ^ 2) * z.2.2.1 ^ 2 * slopeP U (here z)
def m10 (z : Six) : ℝ := -(swingG z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 z.2.2.2.1 * dragA z.2.2.1 z.2.2.2.2.1 z.2.2.2.1)
  - (-(4 / 5 * 48 * z.2.2.2.2.2 ^ 2 * z.2.2.2.2.1 * z.2.2.1 ^ 3) - 8 / 5 * z.2.2.2.2.2 ^ 3 * (8 * z.2.2.1 ^ 2 - 24 * z.2.2.2.2.1 ^ 2 * z.2.2.1 ^ 3 + 36 * z.2.2.2.1 ^ 2 * z.2.2.1)) * takeL b z
def m11 (z : Six) : ℝ := -(swingG z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 z.2.2.2.1 * a (here z))
def m12 (z : Six) : ℝ := dragA z.2.2.1 z.2.2.2.2.1 z.2.2.2.1 + 4 / 5 * z.2.2.2.2.2 ^ 2 * (16 * z.2.2.1 - 72 * z.2.2.2.2.1 ^ 2 * z.2.2.1 ^ 2 + 36 * z.2.2.2.1 ^ 2) * z.2.2.1 ^ 2
  - 4 / 5 * 72 * z.2.2.2.2.2 ^ 2 * z.2.2.1 * (z.2.2.1 ^ 2 * z.2.2.2.2.1 * (z.2.2.2.2.1 * z.2.2.1 - z.2.2.2.2.2) + z.1 * z.2.2.1 ^ 2 * slopeK U (here z) + z.2.1 * (dragA z.2.2.1 z.2.2.2.2.1 z.2.2.2.1 * z.2.2.2.1 + z.1 * a (here z)))
end rates

/-- A correction along a path. -/
theorem along {U : Four → ℝ} (hU : Differentiable ℝ U) {η k' p' L' : ℝ} {k p L : ℝ → ℝ} {s : Set ℝ} {t : ℝ} (hk : HasDerivWithinAt k k' s t) (hp : HasDerivWithinAt p p' s t) (hL : HasDerivWithinAt L L' s t) :
    HasDerivWithinAt (fun t => U (η, k t, p t, L t)) (slopeK U (η, k t, p t, L t) * k' + slopeP U (η, k t, p t, L t) * p' + slopeL U (η, k t, p t, L t) * L') s t := by
  have h := (hU (η, k t, p t, L t)).hasFDerivAt.comp_hasDerivWithinAt t ((hasDerivWithinAt_const t s η).prodMk (hk.prodMk (hp.prodMk hL)))
  refine h.congr_deriv ?_
  have e : ((0, k', p', L') : Four) = k' • (0, 1, 0, 0) + p' • (0, 0, 1, 0) + L' • (0, 0, 0, 1) := by simp
  rw [e, map_add, map_add, map_smul, map_smul, map_smul, slopeK, slopeP, slopeL]
  simp only [smul_eq_mul]; ring

section slow
variable {U a b : Four → ℝ} {η ε T : ℝ} {k p L j : ℝ → ℝ}

/-- **With the correction in it, the energy above the circle changes only at the second order, times the tide**: each term has two small factors. -/
theorem growU (hU : Differentiable ℝ U) (h : SlowU U a b η ε T k p L j) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun t => aboveU U (sixOf η ε k p L j t))
      (ε * (p t * p t * m12 U a (sixOf η ε k p L j t) + (L t * k t - j t) * (L t * k t - j t) * dragB (k t) (L t) (p t) + η * (L t * k t - j t) * m4 b (sixOf η ε k p L j t)
        + η * (slopeK U (η, j t ^ 2, 0, L t) - slopeK U (η, k t, p t, L t)) * m5 (sixOf η ε k p L j t) + η * (slopeL U (η, k t, p t, L t) - slopeL U (η, j t ^ 2, 0, L t)) * takeL b (sixOf η ε k p L j t)
        + η * η * m6 U a b (sixOf η ε k p L j t) + η * p t * m8 U a (sixOf η ε k p L j t) + ε * p t * m10 b (sixOf η ε k p L j t) + ε * η * m11 a (sixOf η ε k p L j t))) (Ici 0) t := by
  have hk := h.dk t ht; have hp := h.dp t ht; have hL := h.dL t ht; have hj := h.dj t ht
  have i := (h.inv t ht).2
  have d1 := ((hp.fun_pow 2).div_const 2).fun_add ((((hL.fun_mul hk).fun_sub hj).fun_pow 2).div_const 2)
  have br := ((hk.const_mul 8).fun_sub (((hL.fun_pow 2).const_mul 24).fun_mul (hk.fun_pow 2))).fun_add ((hp.fun_pow 2).const_mul 36)
  have d2 := (((((hj.fun_pow 2).const_mul (4 / 5)).fun_mul hk).fun_mul br).fun_mul hp).const_mul ε
  have d3 := ((along (η := η) hU hk hp hL).fun_sub (along (η := η) hU (hj.fun_pow 2) (hasDerivWithinAt_const t _ 0) hL)).const_mul η
  refine ((d1.fun_add d3).fun_sub d2).congr_deriv ?_
  simp only [m4, m5, m6, m8, m10, m11, m12, takeL, here, ring', sixOf, swingG]
  generalize a (η, k t, p t, L t) = a1
  generalize b (η, k t, p t, L t) = b1
  generalize slopeK U (η, k t, p t, L t) = uk
  generalize slopeP U (η, k t, p t, L t) = up
  generalize slopeL U (η, k t, p t, L t) = ul
  generalize slopeK U (η, j t ^ 2, 0, L t) = vk
  generalize slopeP U (η, j t ^ 2, 0, L t) = vp
  generalize slopeL U (η, j t ^ 2, 0, L t) = vl
  generalize dragA (k t) (L t) (p t) = A
  simp only [dragB]
  generalize k t = k at *
  generalize p t = p at *
  generalize L t = L at *
  generalize j t = j at *
  push_cast
  linear_combination ((144 / 5) * j ^ 2 * k ^ 3 * p ^ 2 * vk * ε * η + (-96 / 5) * L ^ 2 * j ^ 2 * k ^ 5 * vk * ε * η + (32 / 5) * j ^ 2 * k ^ 4 * vk * ε * η + (72 / 5) * j ^ 2 * k ^ 3 * p ^ 2 * ε + (-48 / 5) * L ^ 2 * j ^ 2 * k ^ 5 * ε + (16 / 5) * j ^ 2 * k ^ 4 * ε + (-72 / 5) * L * j * k ^ 4 * p ^ 2 * ε + (48 / 5) * L ^ 3 * j * k ^ 6 * ε + (-16 / 5) * L * j * k ^ 5 * ε) * i

/-- The eighth power of the angular momentum falls evenly, up to the swing and the correction. -/
theorem eighthU (h : SlowU U a b η ε T k p L j) {t : ℝ} (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun t => L t ^ 8 + 256 / 5 * ε * t) (ε * ((L t * k t - j t) * rest1 (k t) (L t) + p t * rest2 (k t) (L t) (p t) + η * (8 * L t ^ 7 * b (η, k t, p t, L t)))) (Ici 0) t := by
  have i := (h.inv t ht).2
  refine (((h.dL t ht).fun_pow 8).fun_add ((hasDerivWithinAt_id t _).const_mul (256 / 5 * ε))).congr_deriv ?_
  simp only [rest1, rest2, dragB]
  push_cast
  linear_combination (ε * (16 / 5 * (8 * ((L t ^ 2 * k t) ^ 3 + (L t ^ 2 * k t) ^ 2 + L t ^ 2 * k t + 1) - 24 * ((L t ^ 2 * k t) ^ 4 + (L t ^ 2 * k t) ^ 3 + (L t ^ 2 * k t) ^ 2 + L t ^ 2 * k t + 1)))) * i
/-! ## 3. Bounds -/

theorem here_ring {D : ℝ} (hD : 1 ≤ D) {η ε k p L j : ℝ} (hz : ‖((η, ε, k, p, L, j) : Six)‖ ≤ D) (i : L * j = 1) :
    ‖here (η, ε, k, p, L, j)‖ ≤ D ^ 2 ∧ ‖ring' (η, ε, k, p, L, j)‖ ≤ D ^ 2 ∧ ‖here (η, ε, k, p, L, j) - ring' (η, ε, k, p, L, j)‖ ≤ D * (|L * k - j| + |p|) := by
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] at hz
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hz
  have DD : D ≤ D ^ 2 := by nlinarith
  have w := abs_nonneg (L * k - j); have p0 := abs_nonneg p
  refine ⟨?_, ?_, ?_⟩
  · simp only [here, Prod.norm_def, Real.norm_eq_abs, max_le_iff]; exact ⟨h1.trans DD, h3.trans DD, h4.trans DD, h5.trans DD⟩
  · simp only [ring', Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_zero, abs_pow]; exact ⟨h1.trans DD, pow_le_pow_left₀ (abs_nonneg _) h6 2, by positivity, h5.trans DD⟩
  · simp only [here, ring', Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs, max_le_iff, sub_self, abs_zero, sub_zero]
    refine ⟨by positivity, ?_, by nlinarith, by positivity⟩
    rw [show k - j ^ 2 = (L * k - j) * j by linear_combination -k * i, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left h6 w, mul_nonneg (by linarith : 0 ≤ D) p0]

/-- **One bound for all of it.** -/
structure AllUnder (U a b : Four → ℝ) (D A : ℝ) : Prop where
  one : 1 ≤ A
  m : ∀ z : Six, ‖z‖ ≤ D → |m12 U a z| ≤ A ∧ |dragB z.2.2.1 z.2.2.2.2.1 z.2.2.2.1| ≤ A ∧ |m4 b z| ≤ A ∧ |m5 z| ≤ A ∧ |takeL b z| ≤ A ∧ |m6 U a b z| ≤ A ∧ |m8 U a z| ≤ A ∧ |m10 b z| ≤ A ∧ |m11 a z| ≤ A
  g : ∀ z : Six, ‖z‖ ≤ D → |swingG z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 z.2.2.2.1| ≤ A ∧ |rest1 z.2.2.1 z.2.2.2.2.1| ≤ A ∧ |rest2 z.2.2.1 z.2.2.2.2.1 z.2.2.2.1| ≤ A ∧ |8 * z.2.2.2.2.1 ^ 7 * b (here z)| ≤ A
  u : ∀ η ε k p L j : ℝ, ‖((η, ε, k, p, L, j) : Six)‖ ≤ D → L * j = 1 → |U (η, k, p, L) - U (η, j ^ 2, 0, L)| ≤ A * (|L * k - j| + |p|) ∧
    |slopeK U (η, j ^ 2, 0, L) - slopeK U (η, k, p, L)| ≤ A * (|L * k - j| + |p|) ∧ |slopeL U (η, k, p, L) - slopeL U (η, j ^ 2, 0, L)| ≤ A * (|L * k - j| + |p|)

theorem bounded_all (hU : ContDiff ℝ 2 U) (ha : Continuous a) (hb : Continuous b) {D : ℝ} (hD : 1 ≤ D) : ∃ A, AllUnder U a b D A := by
  obtain ⟨sK, sP, sL⟩ := slopes_smooth hU
  have cK := sK.continuous; have cP := sP.continuous
  have ch : Continuous here := by unfold here; fun_prop
  have cr : Continuous ring' := by unfold ring'; fun_prop
  have a1 := ha.comp ch; have b1 := hb.comp ch; have k1 := cK.comp ch; have k2 := cK.comp cr; have p1 := cP.comp ch
  simp only [Function.comp_def] at a1 b1 k1 k2 p1
  have bd : ∀ {f : Six → ℝ}, Continuous f → ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Six, ‖z‖ ≤ D → |f z| ≤ C := fun {f} hf => by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Six) D).exists_bound_of_continuousOn hf.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun z hz => (hC z (mem_closedBall_zero_iff.2 hz)).trans (le_max_left _ _)⟩
  have cA : Continuous fun z : Six => dragA z.2.2.1 z.2.2.2.2.1 z.2.2.2.1 := by unfold dragA dragB; fun_prop
  have cB : Continuous fun z : Six => dragB z.2.2.1 z.2.2.2.2.1 z.2.2.2.1 := by unfold dragB; fun_prop
  have cG : Continuous fun z : Six => swingG z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 z.2.2.2.1 := by unfold swingG; fun_prop
  have cT : Continuous (takeL b) := by unfold takeL; fun_prop
  obtain ⟨c1, n1, h1⟩ := bd (f := m12 U a) (by unfold m12; fun_prop)
  obtain ⟨c2, n2, h2⟩ := bd cB
  obtain ⟨c3, n3, h3⟩ := bd (f := m4 b) (by unfold m4; fun_prop)
  obtain ⟨c4, n4, h4⟩ := bd (f := m5) (by unfold m5; fun_prop)
  obtain ⟨c5, n5, h5⟩ := bd cT
  obtain ⟨c6, n6, h6⟩ := bd (f := m6 U a b) (by unfold m6; fun_prop)
  obtain ⟨c7, n7, h7⟩ := bd (f := m8 U a) (by unfold m8; fun_prop)
  obtain ⟨c8, n8, h8⟩ := bd (f := m10 b) (by unfold m10; fun_prop)
  obtain ⟨c9, n9, h9⟩ := bd (f := m11 a) (by unfold m11; fun_prop)
  obtain ⟨d1, o1, g1⟩ := bd cG
  obtain ⟨d2, o2, g2⟩ := bd (f := fun z : Six => rest1 z.2.2.1 z.2.2.2.2.1) (by unfold rest1; fun_prop)
  obtain ⟨d3, o3, g3⟩ := bd (f := fun z : Six => rest2 z.2.2.1 z.2.2.2.2.1 z.2.2.2.1) (by unfold rest2; fun_prop)
  obtain ⟨d4, o4, g4⟩ := bd (f := fun z : Six => 8 * z.2.2.2.2.1 ^ 7 * b (here z)) (by fun_prop)
  obtain ⟨e1, q1, f1⟩ := flat (hU.of_le (by norm_num)) (D ^ 2)
  obtain ⟨e2, q2, f2⟩ := flat sK (D ^ 2)
  obtain ⟨e3, q3, f3⟩ := flat sL (D ^ 2)
  have D0 : 0 ≤ D := by linarith
  have r1 := mul_nonneg q1 D0; have r2 := mul_nonneg q2 D0; have r3 := mul_nonneg q3 D0
  refine ⟨c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + d1 + d2 + d3 + d4 + e1 * D + e2 * D + e3 * D + 1, by linarith, fun z hz => ?_, fun z hz => ?_, fun η ε k p L j hz i => ?_⟩
  · exact ⟨(h1 z hz).trans (by linarith), (h2 z hz).trans (by linarith), (h3 z hz).trans (by linarith), (h4 z hz).trans (by linarith), (h5 z hz).trans (by linarith), (h6 z hz).trans (by linarith), (h7 z hz).trans (by linarith),
      (h8 z hz).trans (by linarith), (h9 z hz).trans (by linarith)⟩
  · exact ⟨(g1 z hz).trans (by linarith), (g2 z hz).trans (by linarith), (g3 z hz).trans (by linarith), (g4 z hz).trans (by linarith)⟩
  · obtain ⟨x, y, xy⟩ := here_ring hD hz i
    have s0 : 0 ≤ |L * k - j| + |p| := by positivity
    have t : ∀ {c}, 0 ≤ c → c * ‖here (η, ε, k, p, L, j) - ring' (η, ε, k, p, L, j)‖ ≤ c * D * (|L * k - j| + |p|) := fun hc => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left xy hc
    refine ⟨((f1 _ _ x y).2.trans (t q1)).trans (mul_le_mul_of_nonneg_right (by linarith) s0), ?_, ((f3 _ _ x y).2.trans (t q3)).trans (mul_le_mul_of_nonneg_right (by linarith) s0)⟩
    rw [abs_sub_comm]; exact ((f2 _ _ x y).2.trans (t q2)).trans (mul_le_mul_of_nonneg_right (by linarith) s0)

/-! ## 4. The inequalities, for numbers -/

theorem small2 {x y m A q : ℝ} (A0 : 0 ≤ A) (hm : |m| ≤ A) (hx : x ^ 2 ≤ q) (hy : y ^ 2 ≤ q) : |x * y * m| ≤ A * q := by
  have : |x * y| ≤ q := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]
  rw [abs_mul, mul_comm A]; exact mul_le_mul this hm (abs_nonneg _) ((abs_nonneg _).trans this)

theorem small3 {η w p d m A q : ℝ} (_ : 0 ≤ A) (hd : |d| ≤ A * (|w| + |p|)) (hm : |m| ≤ A) (hη : η ^ 2 ≤ q) (hw : w ^ 2 ≤ q) (hp : p ^ 2 ≤ q) : |η * d * m| ≤ 2 * A ^ 2 * q := by
  have e1 : |η| * (|w| + |p|) ≤ 2 * q := by
    have a := sq_abs η; have b := sq_abs w; have c := sq_abs p
    nlinarith [sq_nonneg (|η| - |w|), sq_nonneg (|η| - |p|)]
  have q0 : 0 ≤ q := (sq_nonneg _).trans hη
  rw [abs_mul, abs_mul]
  calc |η| * |d| * |m| ≤ |η| * (A * (|w| + |p|)) * A := mul_le_mul (mul_le_mul_of_nonneg_left hd (abs_nonneg _)) hm (abs_nonneg _) (by positivity)
    _ = A ^ 2 * (|η| * (|w| + |p|)) := by ring
    _ ≤ A ^ 2 * (2 * q) := mul_le_mul_of_nonneg_left e1 (sq_nonneg _)
    _ = _ := by ring

/-- **All the small factors together.** -/
theorem nine {A p w η ε dk dl n1 n2 n3 n4 n5 n6 n7 n8 n9 : ℝ} (A1 : 1 ≤ A) (h1 : |n1| ≤ A) (h2 : |n2| ≤ A) (h3 : |n3| ≤ A) (h4 : |n4| ≤ A) (h5 : |n5| ≤ A) (h6 : |n6| ≤ A) (h7 : |n7| ≤ A) (h8 : |n8| ≤ A) (h9 : |n9| ≤ A)
    (hk : |dk| ≤ A * (|w| + |p|)) (hl : |dl| ≤ A * (|w| + |p|)) :
    |p * p * n1 + w * w * n2 + η * w * n3 + η * dk * n4 + η * dl * n5 + η * η * n6 + η * p * n7 + ε * p * n8 + ε * η * n9| ≤ 11 * A ^ 2 * (p ^ 2 + w ^ 2 + (η ^ 2 + ε ^ 2)) := by
  have a := sq_nonneg p; have b := sq_nonneg w; have c := sq_nonneg η; have d := sq_nonneg ε
  have A0 : 0 ≤ A := by linarith
  have P : p ^ 2 ≤ p ^ 2 + w ^ 2 + (η ^ 2 + ε ^ 2) := by linarith
  have W : w ^ 2 ≤ p ^ 2 + w ^ 2 + (η ^ 2 + ε ^ 2) := by linarith
  have H : η ^ 2 ≤ p ^ 2 + w ^ 2 + (η ^ 2 + ε ^ 2) := by linarith
  have E : ε ^ 2 ≤ p ^ 2 + w ^ 2 + (η ^ 2 + ε ^ 2) := by linarith
  have q0 : 0 ≤ p ^ 2 + w ^ 2 + (η ^ 2 + ε ^ 2) := by linarith
  have t1 := abs_le.1 (small2 A0 h1 P P); have t2 := abs_le.1 (small2 A0 h2 W W); have t3 := abs_le.1 (small2 A0 h3 H W)
  have t4 := abs_le.1 (small3 A0 hk h4 H W P); have t5 := abs_le.1 (small3 A0 hl h5 H W P)
  have t6 := abs_le.1 (small2 A0 h6 H H); have t7 := abs_le.1 (small2 A0 h7 H P); have t8 := abs_le.1 (small2 A0 h8 E P); have t9 := abs_le.1 (small2 A0 h9 E H)
  have AA : A * (p ^ 2 + w ^ 2 + (η ^ 2 + ε ^ 2)) ≤ A ^ 2 * (p ^ 2 + w ^ 2 + (η ^ 2 + ε ^ 2)) := mul_le_mul_of_nonneg_right (by nlinarith) q0
  rw [abs_le]; constructor <;> linarith

/-- What is taken off and put on is small against what is there. -/
theorem off_smallU {A p w η ε d g e Z : ℝ} (A0 : 0 ≤ A) (e0 : 0 ≤ ε) (η0 : 0 ≤ η) (he : p ^ 2 / 2 + w ^ 2 / 2 = e) (hd : |d| ≤ A * (|w| + |p|)) (hg : |g| ≤ A) (hZ : Z = e + η * d - ε * (g * p)) :
    e ≤ 2 * Z + 8 * A ^ 2 * (η ^ 2 + ε ^ 2) ∧ Z ≤ 3 / 2 * e + 4 * A ^ 2 * (η ^ 2 + ε ^ 2) := by
  have a1 : |η * d| ≤ η * A * |w| + η * A * |p| := by
    rw [abs_mul, abs_of_nonneg η0]; exact (mul_le_mul_of_nonneg_left hd η0).trans (le_of_eq (by ring))
  have a2 : |ε * (g * p)| ≤ ε * A * |p| := by
    rw [abs_mul, abs_of_nonneg e0, abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg (abs_nonneg _)) e0
  have sA : ∀ x y : ℝ, y * A * |x| ≤ x ^ 2 / 8 + 2 * (A ^ 2 * y ^ 2) := fun x y => by
    have q := sq_nonneg (|x| - 4 * (y * A)); have b := sq_abs x
    have : (|x| - 4 * (y * A)) ^ 2 = x ^ 2 - 8 * (y * A * |x|) + 16 * (A ^ 2 * y ^ 2) := by rw [← b]; ring
    linarith
  have q1 := sA w η; have q2 := sA p η; have q3 := sA p ε
  have r1 := abs_le.1 a1; have r2 := abs_le.1 a2
  have s1 := mul_nonneg (sq_nonneg A) (sq_nonneg ε)
  have w0 := sq_nonneg w
  have ex : A ^ 2 * (η ^ 2 + ε ^ 2) = A ^ 2 * η ^ 2 + A ^ 2 * ε ^ 2 := by ring
  have e8 : 8 * A ^ 2 * (η ^ 2 + ε ^ 2) = 8 * (A ^ 2 * η ^ 2) + 8 * (A ^ 2 * ε ^ 2) := by ring
  have e4 : 4 * A ^ 2 * (η ^ 2 + ε ^ 2) = 4 * (A ^ 2 * η ^ 2) + 4 * (A ^ 2 * ε ^ 2) := by ring
  rw [e8, e4, hZ, ← he]
  exact ⟨by linarith [r1.1, r2.2], by linarith [r1.2, r2.1]⟩
end slow

end RH.PairWaves

end

#print axioms RH.PairWaves.along
#print axioms RH.PairWaves.growU
#print axioms RH.PairWaves.eighthU
#print axioms RH.PairWaves.bounded_all
#print axioms RH.PairWaves.nine
#print axioms RH.PairWaves.off_smallU
