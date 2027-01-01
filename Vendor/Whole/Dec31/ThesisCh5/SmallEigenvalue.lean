import Mathlib
import Vendor.Whole.Dec31.ThesisCh4.OrbitThreshold
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 5 §5.5.2: the smallest eigenvalue `λ₇ ≈ −0.068`, within `1.6°` of `π/2`

Thesis chapter 5 (September text); work list item 215.

**What the chapter says.** The orbit-b eigenvalue `λ₇ ≈ −0.068` is the smallest `|λ|` of `B₂(167)`, and its Satake angle
`θ = arccos(λ/(2√2))` is within `1.6°` of `π/2`.

**What is proved here.** `Q_b` has a root `λ₇ ∈ (−0.069, −0.067)` and its other eleven roots have `|x| > 2/5`
(`small_root`: twelve sign changes in disjoint intervals, and `card roots ≤ 12`, the method of the tree's
`OrbitThreshold.orbitB_roots`); with the tree's `OrbitThreshold.eigenvalue_places` (every real eigenvalue of `B₂(167)` is
`3`, a root of `T² + T − 1`, or a root of `Q_b`), **`λ₇` is the real eigenvalue of smallest modulus, every other one has
`|t| > 2/5`** (`smallest_eigenvalue`); and `|arccos(λ₇/(2√2)) − π/2| < 1.6°` (`near_right_angle`).
-/

namespace RH.ThesisCh5.SmallEigenvalue

open Polynomial Matrix RH.ThesisCh4

/-- **The twelve roots of `Q_b` with the small one isolated**: one root in `(−0.069, −0.067)`, every other root `|x| > 2/5`. -/
theorem small_root : ∃ r : ℝ, -69 / 1000 < r ∧ r < -67 / 1000 ∧ qb.IsRoot r ∧
    ∀ y : ℝ, qb.IsRoot y → y ≠ r → 2 / 5 < |y| := by
  obtain ⟨x0, ⟨a0, b0⟩, r0⟩ := sc (-3) (-5/2) (by norm_num) (by rw [qb_eval, qb_eval]; norm_num)
  obtain ⟨x1, ⟨a1, b1⟩, r1⟩ := sc (-5/2) (-2) (by norm_num) (by rw [qb_eval, qb_eval]; norm_num)
  obtain ⟨x2, ⟨a2, b2⟩, r2⟩ := sc (-2) (-5/4) (by norm_num) (by rw [qb_eval, qb_eval]; norm_num)
  obtain ⟨x3, ⟨a3, b3⟩, r3⟩ := sc (-5/4) (-1) (by norm_num) (by rw [qb_eval, qb_eval]; norm_num)
  obtain ⟨x4, ⟨a4, b4⟩, r4⟩ := sc (-1) (-1/2) (by norm_num) (by rw [qb_eval, qb_eval]; norm_num)
  obtain ⟨x5, ⟨a5, b5⟩, r5⟩ := sc (-69/1000) (-67/1000) (by norm_num) (by rw [qb_eval, qb_eval]; norm_num)
  obtain ⟨x6, ⟨a6, b6⟩, r6⟩ := sc (2/5) 1 (by norm_num) (by rw [qb_eval, qb_eval]; norm_num)
  obtain ⟨x7, ⟨a7, b7⟩, r7⟩ := sc 1 (79/50) (by norm_num) (by rw [qb_eval, qb_eval]; norm_num)
  obtain ⟨x8, ⟨a8, b8⟩, r8⟩ := sc (79/50) (17/10) (by norm_num) (by rw [qb_eval, qb_eval]; norm_num)
  obtain ⟨x9, ⟨a9, b9⟩, r9⟩ := sc (17/10) 2 (by norm_num) (by rw [qb_eval, qb_eval]; norm_num)
  obtain ⟨x10, ⟨a10, b10⟩, r10⟩ := sc 2 (5/2) (by norm_num) (by rw [qb_eval, qb_eval]; norm_num)
  obtain ⟨x11, ⟨a11, b11⟩, r11⟩ := sc (5/2) 3 (by norm_num) (by rw [qb_eval, qb_eval]; norm_num)
  set x : Fin 12 → ℝ := ![x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11] with hxdef
  have hmono : StrictMono x := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i <;> simp [x] <;> linarith
  have hroot : ∀ i, qb.IsRoot (x i) := by
    intro i
    fin_cases i <;> simp [x] <;> assumption
  have hall : ∀ y : ℝ, qb.IsRoot y → ∃ i, x i = y := by
    intro y hy
    set s : Multiset ℝ := (List.ofFn x : Multiset ℝ) with hs
    have hnd : s.Nodup := Multiset.coe_nodup.2 (List.nodup_ofFn.2 hmono.injective)
    have hle : s ≤ qb.roots := by
      refine (Multiset.le_iff_subset hnd).2 fun z hz => ?_
      rw [hs, Multiset.mem_coe, List.mem_ofFn] at hz
      obtain ⟨i, rfl⟩ := hz
      exact (mem_roots qb_ne_zero).2 (hroot i)
    have hcard : qb.roots.card ≤ s.card := by
      have h1 := card_roots' qb
      rw [qb_natDegree] at h1
      simpa [hs] using h1
    have heq : s = qb.roots := Multiset.eq_of_le_of_card_le hle hcard
    have hy' : y ∈ s := by rw [heq]; exact (mem_roots qb_ne_zero).2 hy
    rw [hs, Multiset.mem_coe, List.mem_ofFn] at hy'
    exact hy'
  refine ⟨x5, a5, b5, r5, fun y hy hne => ?_⟩
  obtain ⟨i, rfl⟩ := hall y hy
  fin_cases i <;> simp [x] at hne ⊢
  all_goals first
    | exact absurd rfl hne
    | exact lt_abs.2 (Or.inr (by linarith))
    | exact lt_abs.2 (Or.inl (by linarith))

/-- **`λ₇` is the real eigenvalue of `B₂(167)` of smallest modulus**: every other real eigenvalue has `|t| > 2/5`. -/
theorem smallest_eigenvalue : ∃ r : ℝ, -69 / 1000 < r ∧ r < -67 / 1000 ∧ qb.IsRoot r ∧
    ∀ (v : Fin 15 → ℝ) (t : ℝ), v ≠ 0 → BR *ᵥ v = t • v → t ≠ r → 2 / 5 < |t| := by
  obtain ⟨r, hr1, hr2, hr, hother⟩ := small_root
  refine ⟨r, hr1, hr2, hr, fun v t hv hvt hne => ?_⟩
  obtain ⟨x, -, hx, -, -, -, -, hplace⟩ := eigenvalue_places
  rcases hplace v t hv hvt with h3 | hg | ⟨i, hi⟩
  · rw [h3]; norm_num [abs_of_pos]
  · -- `t² + t − 1 = 0`: `|t| ≥ 0.6`
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]; nlinarith
    · rw [abs_of_neg ht]; nlinarith
  · exact hother t (hi ▸ hx i) hne

/-- **Within `1.6°` of the right angle**: `|arccos(λ/(2√2)) − π/2| < 1.6·π/180` for `|λ| < 0.069`. -/
theorem near_right_angle (r : ℝ) (h1 : -69 / 1000 < r) (h2 : r < 69 / 1000) :
    |Real.arccos (r / (2 * Real.sqrt 2)) - Real.pi / 2| < 16 / 10 * Real.pi / 180 := by
  have hs2 : (1414 : ℝ) / 1000 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hpi : (314 : ℝ) / 100 < Real.pi := by have h := Real.pi_gt_d2; norm_num at h ⊢; linarith
  have hpi' : Real.pi < (315 : ℝ) / 100 := by have h := Real.pi_lt_d2; norm_num at h ⊢; linarith
  set y := r / (2 * Real.sqrt 2) with hy
  have hsq : 0 < 2 * Real.sqrt 2 := by positivity
  have hyb : |y| < 244 / 10000 := by
    rw [hy, abs_div, abs_of_pos hsq, div_lt_iff₀ hsq]
    have : |r| < 69 / 1000 := abs_lt.2 ⟨by linarith, h2⟩
    nlinarith
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, show Real.pi / 2 - Real.arcsin y - Real.pi / 2 = -Real.arcsin y by ring,
    abs_neg]
  set t := 16 / 10 * Real.pi / 180 with ht
  have ht0 : 0 < t := by positivity
  have htpi : t ≤ Real.pi / 2 := by have := Real.pi_pos; rw [ht]; nlinarith
  have hsin : 244 / 10000 < Real.sin t := by
    have hs := Real.sin_gt_sub_cube ht0
    have htl : 2791 / 100000 < t := by rw [ht]; nlinarith
    have htu : t < 3 / 100 := by rw [ht]; nlinarith
    have hcube : t ^ 3 < (3 / 100) ^ 3 := pow_lt_pow_left₀ htu ht0.le (by norm_num)
    linarith
  have hs1 : Real.sin t ≤ 1 := Real.sin_le_one t
  have hy1 : y < Real.sin t := lt_of_le_of_lt (le_abs_self y) (lt_trans hyb hsin)
  have hy2 : -Real.sin t < y := by have := neg_abs_le y; linarith
  have hup : Real.arcsin y < t := by
    have := Real.arcsin_lt_arcsin (by linarith) hy1 hs1
    rwa [Real.arcsin_sin (by linarith) htpi] at this
  have hlo : -t < Real.arcsin y := by
    have := Real.arcsin_lt_arcsin (by linarith) hy2 (by linarith)
    rwa [Real.arcsin_neg, Real.arcsin_sin (by linarith) htpi] at this
  exact abs_lt.2 ⟨hlo, hup⟩

end RH.ThesisCh5.SmallEigenvalue

#print axioms RH.ThesisCh5.SmallEigenvalue.small_root
#print axioms RH.ThesisCh5.SmallEigenvalue.smallest_eigenvalue
#print axioms RH.ThesisCh5.SmallEigenvalue.near_right_angle
