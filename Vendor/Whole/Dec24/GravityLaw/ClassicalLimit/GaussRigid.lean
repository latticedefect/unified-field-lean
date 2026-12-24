import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Order.Compact

/-!
# Two rigidity statements for the transfer operator of the Gauss map on `[0, 1]`

* `gauss_rigid_one`: if `g = L₁ g + C` on `[0, 1]`, `L₁ g(x) = ∑ (x + n)^{−2} g(1/(x + n))`, `g` continuous and `g(0) = 0`, then
  `g = 0`. The maximum of `g(x)(1 + x)` is passed on to the points `1/(x + n)`, which tend to `0`.
* `gauss_rigid_half`: if `a = L_½ a + C` on `[0, 1]`, `L_½ a(x) = ∑ (x + n)^{−1} a(1/(x + n))`, `a` is `C¹` and `a(0) = 0`, then
  `a = 0`. The maximum of `|a'(x)|(1 + x)²` is passed on with the opposite sign.

On the proof path: these are the null vectors of the regularised `1 + L_s` at `s = 0` and of `1 − L_s` at `s = ½`; there are none.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit.Rigid

open scoped BigOperators Topology
open Filter Set

/-- `∑_{n ≥ 1} 1/((x + n)(x + n + 1)) = 1/(x + 1)`. -/
theorem hasSum_tele {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun n : ℕ => ((x + (n + 1)) * (x + (n + 1) + 1))⁻¹) (1 + x)⁻¹ := by
  have hp : ∀ n : ℕ, (0 : ℝ) < x + (n + 1) := fun n => by positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n => by have := hp n; positivity]
  have e : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((x + (n + 1)) * (x + (n + 1) + 1))⁻¹ = (1 + x)⁻¹ - (x + (N + 1))⁻¹ := fun N => by
    induction N with
    | zero => simp [add_comm]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 := hp N
      push_cast
      field_simp
      ring
  simp_rw [e]
  have h2 : Tendsto (fun N : ℕ => (x + ((N : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  simpa using (tendsto_const_nhds (x := (1 + x)⁻¹)).sub h2

theorem arg_mem {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : (x + (n + 1))⁻¹ ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, inv_le_one_of_one_le₀ (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)⟩

/-! ## The exponent `1` -/

section one

variable {g : ℝ → ℝ} {C : ℝ}

theorem one_summable (hg : ContinuousOn g (Icc 0 1)) {x : ℝ} (hx : 0 ≤ x) :
    Summable fun n : ℕ => ((x + (n + 1)) ^ 2)⁻¹ * g (x + (n + 1))⁻¹ := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine Summable.of_norm_bounded ((hasSum_tele hx).summable.mul_right (2 * B)) fun n => ?_
  have h1 := hB _ (arg_mem hx n)
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hB0 : 0 ≤ B := (norm_nonneg _).trans h1
  have hy : 1 ≤ x + (n + 1) := by linarith
  set y := x + ((n : ℝ) + 1)
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  have h2 : (y ^ 2)⁻¹ ≤ (y * (y + 1))⁻¹ * 2 := by
    rw [inv_mul_eq_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc _ ≤ (y * (y + 1))⁻¹ * 2 * B := mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The bound `g ≤ M/(1 + x)` and the sum of the differences. -/
theorem one_hasSum (hg : ContinuousOn g (Icc 0 1)) (h : ∀ x ∈ Icc (0 : ℝ) 1, g x = ∑' n : ℕ, ((x + (n + 1)) ^ 2)⁻¹ * g (x + (n + 1))⁻¹ + C)
    (M : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => ((x + (n + 1)) ^ 2)⁻¹ * (M * (1 + (x + (n + 1))⁻¹)⁻¹ - g (x + (n + 1))⁻¹)) (M * (1 + x)⁻¹ - (g x - C)) := by
  have h1 := ((hasSum_tele hx.1).mul_left M).sub (one_summable hg hx.1).hasSum
  rw [show g x - C = ∑' n : ℕ, ((x + (n + 1)) ^ 2)⁻¹ * g (x + (n + 1))⁻¹ by rw [h x hx]; ring]
  refine h1.congr_fun fun n => ?_
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hy : 0 < x + (n + 1) := by linarith [hx.1]
  have hy2 : 0 < x + (n + 1) + 1 := by linarith
  have e : ((x + (n + 1)) ^ 2)⁻¹ * (1 + (x + (n + 1))⁻¹)⁻¹ = ((x + (n + 1)) * (x + (n + 1) + 1))⁻¹ := by
    field_simp
  rw [mul_sub, ← e]; ring

theorem one_aux (hg : ContinuousOn g (Icc 0 1)) (h : ∀ x ∈ Icc (0 : ℝ) 1, g x = ∑' n : ℕ, ((x + (n + 1)) ^ 2)⁻¹ * g (x + (n + 1))⁻¹ + C) :
    0 ≤ C ∧ (C = 0 → g 0 = 0 → ∀ x ∈ Icc (0 : ℝ) 1, g x ≤ 0) := by
  have hq : ContinuousOn (fun x => g x * (1 + x)) (Icc 0 1) := hg.mul (by fun_prop)
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hq
  set M := g x₀ * (1 + x₀) with hM
  have hle : ∀ u ∈ Icc (0 : ℝ) 1, g u ≤ M * (1 + u)⁻¹ := fun u hu => by
    have h1 : g u * (1 + u) ≤ M := hmax hu
    rw [← div_eq_mul_inv, le_div_iff₀ (by linarith [hu.1])]; exact h1
  have hs := one_hasSum hg h M hx₀
  have h0 : (0 : ℝ) < 1 + x₀ := by linarith [hx₀.1]
  have e : M * (1 + x₀)⁻¹ - (g x₀ - C) = C := by rw [hM]; field_simp; ring
  rw [e] at hs
  have hnn : ∀ n : ℕ, 0 ≤ ((x₀ + (n + 1)) ^ 2)⁻¹ * (M * (1 + (x₀ + (n + 1))⁻¹)⁻¹ - g (x₀ + (n + 1))⁻¹) := fun n =>
    mul_nonneg (by positivity) (sub_nonneg.2 (hle _ (arg_mem hx₀.1 n)))
  refine ⟨hs.nonneg hnn, fun hC hg0 => ?_⟩
  rw [hC] at hs
  have hz := (hasSum_zero_iff_of_nonneg hnn).1 hs
  have hz' : ∀ n : ℕ, g (x₀ + (n + 1))⁻¹ * (1 + (x₀ + (n + 1))⁻¹) = M := fun n => by
    have h1 := congrFun hz n
    have h2 := hx₀.1
    have hy : 0 < x₀ + ((n : ℝ) + 1) := by positivity
    have h3 : 0 < 1 + (x₀ + ((n : ℝ) + 1))⁻¹ := by positivity
    have h4 := (mul_eq_zero.1 h1).resolve_left (by positivity)
    have h5 : g (x₀ + (n + 1))⁻¹ = M * (1 + (x₀ + ((n : ℝ) + 1))⁻¹)⁻¹ := by linarith
    rw [h5, mul_assoc, inv_mul_cancel₀ h3.ne', mul_one]
  have ht : Tendsto (fun n : ℕ => (x₀ + ((n : ℝ) + 1))⁻¹) atTop (𝓝[Icc 0 1] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)), Eventually.of_forall fun n => arg_mem hx₀.1 n⟩
  have hlim := (hq 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp ht
  have hM0 : g 0 * (1 + 0) = M := tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (hz' n).symm)
  intro x hx
  have h1 := hle x hx
  rw [← hM0, hg0] at h1
  simpa using h1

/-- **`g = L₁ g + C` and `g(0) = 0` force `g = 0` on `[0, 1]`.** -/
theorem gauss_rigid_one (hg : ContinuousOn g (Icc 0 1)) (h0 : g 0 = 0)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, g x = ∑' n : ℕ, ((x + (n + 1)) ^ 2)⁻¹ * g (x + (n + 1))⁻¹ + C) :
    ∀ x ∈ Icc (0 : ℝ) 1, g x = 0 := by
  have h' : ∀ x ∈ Icc (0 : ℝ) 1, (-g) x = ∑' n : ℕ, ((x + (n + 1)) ^ 2)⁻¹ * (-g) (x + (n + 1))⁻¹ + -C := fun x hx => by
    simp only [Pi.neg_apply, mul_neg, tsum_neg]
    rw [h x hx]; ring
  obtain ⟨a1, a2⟩ := one_aux hg h
  obtain ⟨b1, b2⟩ := one_aux hg.neg h'
  have hC : C = 0 := by linarith
  intro x hx
  have h1 := a2 hC h0 x hx
  have h2 := b2 (by rw [hC, neg_zero]) (by simp [h0]) x hx
  simp only [Pi.neg_apply] at h2
  linarith

end one

/-! ## The exponent `½` -/

section half

variable {a g : ℝ → ℝ} {C M : ℝ}

theorem half_mono (ha : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt a (g x) x) (hM : ∀ x ∈ Icc (0 : ℝ) 1, |g x| * (1 + x) ^ 2 ≤ M) :
    (∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun u => M * (1 - (1 + u)⁻¹) + a u) (M * ((1 + x) ^ 2)⁻¹ + g x) x) ∧
      MonotoneOn (fun u => M * (1 - (1 + u)⁻¹) + a u) (Icc 0 1) := by
  have h1 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun u => M * (1 - (1 + u)⁻¹) + a u) (M * ((1 + x) ^ 2)⁻¹ + g x) x := fun x hx => by
    have h2 : (1 + x) ≠ 0 := by linarith [hx.1]
    have h3 := ((((hasDerivAt_id x).const_add 1).inv h2).const_sub 1).const_mul M
    have h4 := h3.add (ha x hx)
    convert! h4 using 1
    simp; ring
  refine ⟨h1, monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) (fun x hx => (h1 x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h1 x (interior_subset hx)).hasDerivWithinAt) fun x hx => ?_⟩
  have hx' := interior_subset hx
  have h2 : 0 < (1 + x) ^ 2 := by have := hx'.1; positivity
  have h3 := hM x hx'
  have h4 : |g x| ≤ M * ((1 + x) ^ 2)⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ h2]; exact h3
  linarith [(abs_le.1 h4).1]

theorem half_aux (h0 : a 0 = 0) (ha : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt a (g x) x)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, a x = ∑' n : ℕ, (x + (n + 1))⁻¹ * a (x + (n + 1))⁻¹ + C)
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, |g x| * (1 + x) ^ 2 ≤ M) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hx₀M : g x₀ * (1 + x₀) ^ 2 = M) :
    ∀ u ∈ Icc (0 : ℝ) (1 + x₀)⁻¹, a u = -(M * (1 - (1 + u)⁻¹)) := by
  obtain ⟨hPd, hPm⟩ := half_mono ha hM
  have hM' : ∀ x ∈ Icc (0 : ℝ) 1, |(-g) x| * (1 + x) ^ 2 ≤ M := fun x hx => by simpa using hM x hx
  obtain ⟨-, hQm⟩ := half_mono (a := -a) (g := -g) (fun x hx => (ha x hx).neg) hM'
  set P : ℝ → ℝ := fun u => M * (1 - (1 + u)⁻¹) + a u with hP
  have z01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hP0 : P 0 = 0 := by simp [hP, h0]
  have hPnn : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ P u := fun u hu => by rw [← hP0]; exact hPm z01 hu hu.1
  have hQnn : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ M * (1 - (1 + u)⁻¹) - a u := fun u hu => by
    have := hQm z01 hu hu.1
    simp [h0] at this
    linarith
  -- the terms
  set q : ℕ → ℝ → ℝ := fun n x => (x + (n + 1))⁻¹ * P (x + (n + 1))⁻¹ with hq
  have hW : ∀ y : ℝ, 0 < y → y⁻¹ * (1 - (1 + y⁻¹)⁻¹) = (y * (y + 1))⁻¹ := fun y hy => by field_simp; ring
  have hS : ∀ x ∈ Icc (0 : ℝ) 1, HasSum (fun n => q n x) (M * (1 + x)⁻¹ + (a x - C)) := fun x hx => by
    have hpos : ∀ n : ℕ, 0 < x + ((n : ℝ) + 1) := fun n => by have := hx.1; positivity
    have h1 := (hasSum_tele hx.1).mul_left M
    have h2 : Summable fun n : ℕ => (x + (n + 1))⁻¹ * a (x + (n + 1))⁻¹ := by
      refine Summable.of_norm_bounded h1.summable fun n => ?_
      rw [← hW _ (hpos n), norm_mul, Real.norm_of_nonneg (inv_nonneg.2 (hpos n).le), ← mul_assoc, mul_comm M, mul_assoc]
      refine mul_le_mul_of_nonneg_left (abs_le.2 ?_) (inv_nonneg.2 (hpos n).le)
      have h3 := hPnn _ (arg_mem hx.1 n)
      have h4 := hQnn _ (arg_mem hx.1 n)
      simp only [hP] at h3
      constructor <;> linarith
    rw [show a x - C = ∑' n : ℕ, (x + (n + 1))⁻¹ * a (x + (n + 1))⁻¹ by rw [h x hx]; ring]
    refine (h1.add h2.hasSum).congr_fun fun n => ?_
    rw [← hW _ (hpos n)]; simp only [hq, hP]; ring
  have hqa : ∀ n, AntitoneOn (q n) (Icc 0 1) := fun n x hx y hy hxy => by
    have h1 : 0 < x + ((n : ℝ) + 1) := by have := hx.1; positivity
    have h2 : (y + ((n : ℝ) + 1))⁻¹ ≤ (x + (n + 1))⁻¹ := inv_anti₀ h1 (by linarith)
    exact mul_le_mul h2 (hPm (arg_mem hy.1 n) (arg_mem hx.1 n) h2) (hPnn _ (arg_mem hy.1 n)) (inv_nonneg.2 h1.le)
  -- the sum without its first term
  have hD : AntitoneOn (fun x => M * (1 + x)⁻¹ + (a x - C) - q 0 x) (Icc 0 1) := fun x hx y hy hxy => by
    have h1 := ((hasSum_nat_add_iff' 1).2 (hS x hx))
    have h2 := ((hasSum_nat_add_iff' 1).2 (hS y hy))
    have h3 := hasSum_le (fun n => hqa (n + 1) hx hy hxy) h2 h1
    simpa using h3
  have hu : (x₀ + ((0 : ℕ) + 1))⁻¹ ∈ Icc (0 : ℝ) 1 := arg_mem hx₀.1 0
  have hy0 : 0 < x₀ + (((0 : ℕ) : ℝ) + 1) := by have := hx₀.1; positivity
  set y := x₀ + (((0 : ℕ) : ℝ) + 1) with hy
  have hinv : HasDerivAt (fun x : ℝ => (x + (((0 : ℕ) : ℝ) + 1))⁻¹) (-1 / y ^ 2) x₀ :=
    ((hasDerivAt_id x₀).add_const _).inv hy0.ne'
  have hqd : HasDerivAt (q 0) (-1 / y ^ 2 * P y⁻¹ + y⁻¹ * ((M * ((1 + y⁻¹) ^ 2)⁻¹ + g y⁻¹) * (-1 / y ^ 2))) x₀ := by
    have h1 := (hPd y⁻¹ hu).comp x₀ hinv
    exact hinv.mul h1
  have h1x : (1 + x₀) ≠ 0 := by linarith [hx₀.1]
  have hSd : HasDerivAt (fun x => M * (1 + x)⁻¹ + (a x - C)) 0 x₀ := by
    have h2 := ((((hasDerivAt_id x₀).const_add 1).inv h1x).const_mul M).add ((ha x₀ hx₀).sub_const C)
    convert! h2 using 1
    simp only [id]
    rw [← hx₀M]; field_simp; ring
  have h3 := (hSd.sub hqd).hasDerivWithinAt (s := Icc 0 1)
  have h4 := hD.derivWithin_nonpos (x := x₀)
  have h5 := h3.derivWithin (uniqueDiffOn_Icc zero_lt_one x₀ hx₀)
  have h6 : (0 : ℝ) - (-1 / y ^ 2 * P y⁻¹ + y⁻¹ * ((M * ((1 + y⁻¹) ^ 2)⁻¹ + g y⁻¹) * (-1 / y ^ 2))) ≤ 0 := by
    rw [← h5]; exact h4
  have h7 : 0 ≤ M * ((1 + y⁻¹) ^ 2)⁻¹ + g y⁻¹ := by
    have h8 : 0 < (1 + y⁻¹) ^ 2 := by positivity
    have h9 := hM _ hu
    have h10 : |g y⁻¹| ≤ M * ((1 + y⁻¹) ^ 2)⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ h8]; exact h9
    linarith [(abs_le.1 h10).1]
  have hPu : P y⁻¹ ≤ 0 := by
    have e1 : (0 : ℝ) - (-1 / y ^ 2 * P y⁻¹ + y⁻¹ * ((M * ((1 + y⁻¹) ^ 2)⁻¹ + g y⁻¹) * (-1 / y ^ 2))) =
        (P y⁻¹ + y⁻¹ * (M * ((1 + y⁻¹) ^ 2)⁻¹ + g y⁻¹)) / y ^ 2 := by ring
    rw [e1] at h6
    have h11 : P y⁻¹ + y⁻¹ * (M * ((1 + y⁻¹) ^ 2)⁻¹ + g y⁻¹) ≤ 0 := by
      by_contra hcon
      push Not at hcon
      exact absurd h6 (not_le.2 (by positivity))
    have h12 : 0 ≤ y⁻¹ * (M * ((1 + y⁻¹) ^ 2)⁻¹ + g y⁻¹) := mul_nonneg (inv_nonneg.2 hy0.le) h7
    linarith
  have hyy : y⁻¹ = (1 + x₀)⁻¹ := by rw [hy]; push_cast; ring_nf
  intro u hu'
  have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨hu'.1, hu'.2.trans (hyy ▸ hu.2)⟩
  have h13 := hPm hu1 hu (by rw [hyy]; exact hu'.2)
  have h14 := hPnn u hu1
  have h15 : P u = 0 := le_antisymm (h13.trans hPu) h14
  simp only [hP] at h15
  linarith

theorem half_aux2 (h0 : a 0 = 0) (ha : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt a (g x) x)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, a x = ∑' n : ℕ, (x + (n + 1))⁻¹ * a (x + (n + 1))⁻¹ + C)
    (hM : ∀ x ∈ Icc (0 : ℝ) 1, |g x| * (1 + x) ^ 2 ≤ M) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) (hx₀M : g x₀ * (1 + x₀) ^ 2 = M) :
    ∀ x ∈ Icc (0 : ℝ) 1, a x = 0 := by
  have h1 := half_aux h0 ha h hM hx₀ hx₀M
  have z01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hhalf : (1 / 2 : ℝ) ≤ (1 + x₀)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by linarith [hx₀.1]) (by linarith [hx₀.2])
  -- the derivative at `0`
  have hg0 : g 0 = -M := by
    have h2 : HasDerivWithinAt a (g 0) (Icc 0 (1 / 2)) 0 := (ha 0 z01).hasDerivWithinAt
    have h3 : HasDerivAt (fun u : ℝ => -(M * (1 - (1 + u)⁻¹))) (-M) 0 := by
      have h4 := ((((((hasDerivAt_id (0 : ℝ)).const_add 1).inv (by simp)).const_sub 1).const_mul M)).neg
      convert! h4 using 1
      simp
    have h5 : HasDerivWithinAt a (-M) (Icc 0 (1 / 2)) 0 :=
      h3.hasDerivWithinAt.congr (fun u hu => h1 u ⟨hu.1, hu.2.trans hhalf⟩) (h1 0 ⟨le_rfl, by linarith⟩)
    exact (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1 / 2) 0 ⟨le_rfl, by norm_num⟩).eq_deriv _ h2 h5
  have h' : ∀ x ∈ Icc (0 : ℝ) 1, (-a) x = ∑' n : ℕ, (x + (n + 1))⁻¹ * (-a) (x + (n + 1))⁻¹ + -C := fun x hx => by
    simp only [Pi.neg_apply, mul_neg, tsum_neg]
    rw [h x hx]; ring
  have h2 := half_aux (a := -a) (g := -g) (M := M) (by simp [h0]) (fun x hx => (ha x hx).neg) h'
    (fun x hx => by simpa using hM x hx) z01 (by simp [hg0])
  have hM0 : M = 0 := by
    have h3 := h1 (1 / 2) ⟨by norm_num, hhalf⟩
    have h4 := h2 (1 / 2) ⟨by norm_num, by norm_num⟩
    simp only [Pi.neg_apply] at h4
    norm_num at h3 h4
    linarith
  intro x hx
  have h3 := h2 x (by simpa using hx)
  rw [hM0] at h3
  simpa using h3

/-- **`a = L_½ a + C` and `a(0) = 0` force `a = 0` on `[0, 1]`.** -/
theorem gauss_rigid_half (h0 : a 0 = 0) (ha : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt a (g x) x) (hg : ContinuousOn g (Icc 0 1))
    (h : ∀ x ∈ Icc (0 : ℝ) 1, a x = ∑' n : ℕ, (x + (n + 1))⁻¹ * a (x + (n + 1))⁻¹ + C) :
    ∀ x ∈ Icc (0 : ℝ) 1, a x = 0 := by
  have hc : ContinuousOn (fun x => |g x| * (1 + x) ^ 2) (Icc 0 1) := hg.abs.mul (by fun_prop)
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hc
  have hM : ∀ x ∈ Icc (0 : ℝ) 1, |g x| * (1 + x) ^ 2 ≤ |g x₀| * (1 + x₀) ^ 2 := fun x hx => hmax hx
  rcases abs_choice (g x₀) with h1 | h1
  · exact half_aux2 h0 ha h hM hx₀ (by rw [h1])
  · have h' : ∀ x ∈ Icc (0 : ℝ) 1, (-a) x = ∑' n : ℕ, (x + (n + 1))⁻¹ * (-a) (x + (n + 1))⁻¹ + -C := fun x hx => by
      simp only [Pi.neg_apply, mul_neg, tsum_neg]
      rw [h x hx]; ring
    have h2 := half_aux2 (a := -a) (g := -g) (by simp [h0]) (fun x hx => (ha x hx).neg) h'
      (fun x hx => by simpa using hM x hx) hx₀ (by rw [h1]; rfl)
    intro x hx
    simpa using h2 x hx

end half

end RH.GravityLaw.ClassicalLimit.Rigid
