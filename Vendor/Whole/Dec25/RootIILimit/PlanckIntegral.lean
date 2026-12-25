import Vendor.Whole.Dec25.RootIILimit.PlanckMode
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.ZetaValues

/-!
# The integrals of Planck's heat and entropy, and sums over equally spaced frequencies

* **`integral_heatF`**: `∫₀^∞ x/(e^x − 1) dx = π²/6`. **`integral_logZ`**: `∫₀^∞ −log (1 − e^{−x}) dx = π²/6`. **`integral_entF`**: the entropy, `∫₀^∞ entr (1/(e^x − 1)) dx = π²/3`: the entropy is
  twice the heat because heat and `log Z` have the same integral. All three from `∑ 1/n² = π²/6`; a search of the tree and of Mathlib found none of them.
* `Nice f`: `f ≥ 0`, falling, continuous and integrable on `(0, ∞)`. `nice_heatF`, `nice_entF`.
* **`mesh_le`**, `le_mesh`: for `h > 0`, `∫_h^∞ f ≤ h ∑_{k ≥ 1} f(h k) ≤ ∫₀^∞ f`. **`tendsto_mesh`**: the sum tends to `∫₀^∞ f` as `h → 0`. **`mesh_lt`**: the upper bound is strict when `f` falls strictly.

Used by name: `PlanckMode.lean`; Mathlib's `hasSum_zeta_two`, `Real.integral_rpow_mul_exp_neg_mul_Ioi`, `hasSum_integral_of_summable_integral_norm`, `Real.hasSum_pow_div_log_of_abs_lt_one`,
`AntitoneOn.integral_le_tsum_comp_add`, `AntitoneOn.tsum_comp_add_le_integral`. New: the statements above.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.RootIILimit.Planck

open Set Filter Topology MeasureTheory RH.GravityLaw.RootIILimit.Heat

/-- The heat of a mode over the temperature, as a function of `x = ω/T`. -/
def heatF (x : ℝ) : ℝ := x * bose x

/-- The entropy of a mode, as a function of `x = ω/T`. -/
def entF (x : ℝ) : ℝ := entr (bose x)

theorem entF_eq {x : ℝ} (hx : 0 < x) : entF x = heatF x + logZ x := entr_bose' hx

/-! ## 1. The integrals -/

theorem hasSum_sq : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simpa using h

/-- If nonnegative functions have the integrals `1/(n+1)²` and sum to `f`, then `∫ f = π²/6`. -/
theorem integral_of_series {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (h0 : ∀ n, ∀ x ∈ Ioi (0 : ℝ), 0 ≤ F n x) (hi : ∀ n, IntegrableOn (F n) (Ioi 0))
    (hv : ∀ n, ∫ x in Ioi (0 : ℝ), F n x = 1 / ((n : ℝ) + 1) ^ 2) (hs : ∀ x ∈ Ioi (0 : ℝ), HasSum (fun n => F n x) (f x)) :
    IntegrableOn f (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), f x = Real.pi ^ 2 / 6 := by
  have e : ∀ n, ∫ x in Ioi (0 : ℝ), ‖F n x‖ = 1 / ((n : ℝ) + 1) ^ 2 := fun n => by
    rw [← hv n]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx => Real.norm_of_nonneg (h0 n x hx)
  have h := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ))) (F := F) hi (by simp_rw [e]; exact hasSum_sq.summable)
  simp_rw [hv] at h
  have k : ∫ x in Ioi (0 : ℝ), f x = Real.pi ^ 2 / 6 := by
    rw [← h.unique hasSum_sq]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx => (hs x hx).tsum_eq.symm
  refine ⟨?_, k⟩
  by_contra hn
  have := integral_undef hn
  rw [k] at this
  have : 0 < Real.pi ^ 2 / 6 := by positivity
  linarith

theorem heat_series {x : ℝ} (hx : 0 < x) : HasSum (fun n : ℕ => x * Real.exp (-(((n : ℝ) + 1) * x))) (heatF x) := by
  have h1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx)
  have h := (hasSum_geometric_of_lt_one (Real.exp_pos (-x)).le h1).mul_left (x * Real.exp (-x))
  have e : x * Real.exp (-x) * (1 - Real.exp (-x))⁻¹ = heatF x := by
    rw [← one_add_bose hx, heatF, ← bose_ratio hx]
    have : 1 + bose x ≠ 0 := by have := bose_pos hx; positivity
    field_simp
  rw [e] at h
  refine h.congr_fun fun n => ?_
  rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; ring

theorem logZ_series {x : ℝ} (hx : 0 < x) : HasSum (fun n : ℕ => Real.exp (-(((n : ℝ) + 1) * x)) / ((n : ℝ) + 1)) (logZ x) := by
  have h1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hx)
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := Real.exp (-x)) (by rwa [abs_of_pos (Real.exp_pos _)])
  refine h.congr_fun fun n => ?_
  rw [← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- **`∫₀^∞ x/(e^x − 1) dx = π²/6`.** -/
theorem integral_heatF : IntegrableOn heatF (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), heatF x = Real.pi ^ 2 / 6 := by
  have hv : ∀ n : ℕ, ∫ x in Ioi (0 : ℝ), x * Real.exp (-(((n : ℝ) + 1) * x)) = 1 / ((n : ℝ) + 1) ^ 2 := fun n => by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := (n : ℝ) + 1) two_pos (by positivity)
    have g : Real.Gamma 2 = 1 := by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
    rw [g] at h
    norm_num at h
    simpa using h
  refine integral_of_series (F := fun n x => x * Real.exp (-(((n : ℝ) + 1) * x))) (fun n x hx => mul_nonneg (le_of_lt hx) (Real.exp_pos _).le) (fun n => ?_) hv fun x hx => heat_series hx
  by_contra hn
  have h2 := hv n
  rw [integral_undef hn] at h2
  have : (0 : ℝ) < 1 / ((n : ℝ) + 1) ^ 2 := by positivity
  linarith

/-- **`∫₀^∞ −log (1 − e^{−x}) dx = π²/6`.** -/
theorem integral_logZ : IntegrableOn logZ (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), logZ x = Real.pi ^ 2 / 6 := by
  have hc : ∀ n : ℕ, -((n : ℝ) + 1) < 0 := fun n => by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  have e : ∀ n : ℕ, (fun x : ℝ => Real.exp (-(((n : ℝ) + 1) * x)) / ((n : ℝ) + 1)) = fun x => Real.exp (-((n : ℝ) + 1) * x) / ((n : ℝ) + 1) := fun n => by
    funext x; congr 2; ring
  refine integral_of_series (F := fun n x => Real.exp (-(((n : ℝ) + 1) * x)) / ((n : ℝ) + 1)) (fun n x _ => by positivity) (fun n => ?_) (fun n => ?_) fun x hx => logZ_series hx
  · rw [e]; exact (integrableOn_exp_mul_Ioi (hc n) 0).div_const _
  · rw [e, integral_div, integral_exp_mul_Ioi (hc n) 0]
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [mul_zero, Real.exp_zero]
    field_simp

/-- **The entropy integral is `π²/3`.** -/
theorem integral_entF : IntegrableOn entF (Ioi 0) ∧ ∫ x in Ioi (0 : ℝ), entF x = Real.pi ^ 2 / 3 := by
  have e : EqOn entF (fun x => heatF x + logZ x) (Ioi 0) := fun x hx => entF_eq hx
  refine ⟨(integral_heatF.1.add integral_logZ.1).congr_fun e.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_add integral_heatF.1 integral_logZ.1, integral_heatF.2, integral_logZ.2]
  ring

/-! ## 2. The two functions fall -/

theorem heatF_pos {x : ℝ} (hx : 0 < x) : 0 < heatF x := mul_pos hx (bose_pos hx)

theorem logZ_pos {x : ℝ} (hx : 0 < x) : 0 < logZ x :=
  neg_pos.2 (Real.log_neg (one_sub_pos hx) (by linarith [Real.exp_pos (-x)]))

theorem heatF_strictAnti : StrictAntiOn heatF (Ioi 0) := by
  intro x hx y hy hxy
  have hx : 0 < x := hx
  have hy : 0 < y := hy
  have k := strictConvexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ y) hy.ne (show 0 < 1 - x / y from sub_pos.2 ((div_lt_one hy).2 hxy)) (div_pos hx hy) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at k
  rw [div_mul_cancel₀ _ hy.ne'] at k
  have k2 : y * (Real.exp x - 1) < x * (Real.exp y - 1) := by
    have := mul_lt_mul_of_pos_left k hy
    have e : y * (1 - x / y + x / y * Real.exp y) = y - x + x * Real.exp y := by field_simp
    rw [e] at this
    linarith
  rw [heatF, heatF, bose, bose, mul_one_div, mul_one_div, div_lt_div_iff₀ (exp_sub_pos hy) (exp_sub_pos hx)]
  exact k2

theorem logZ_anti : AntitoneOn logZ (Ioi 0) := by
  intro x hx y hy hxy
  refine neg_le_neg (Real.log_le_log (one_sub_pos hx) ?_)
  linarith [Real.exp_le_exp.2 (neg_le_neg hxy)]

theorem entF_strictAnti : StrictAntiOn entF (Ioi 0) := by
  intro x hx y hy hxy
  rw [entF_eq hx, entF_eq hy]
  linarith [heatF_strictAnti hx hy hxy, logZ_anti hx hy hxy.le]

theorem heatF_cont : ContinuousOn heatF (Ioi 0) := fun _ hx =>
  (continuousAt_id.mul (hasDerivAt_bose hx).continuousAt).continuousWithinAt

theorem entF_cont : ContinuousOn entF (Ioi 0) := fun _ hx =>
  (ContinuousAt.comp (hasDerivAt_entr (bose_pos hx)).continuousAt (hasDerivAt_bose hx).continuousAt).continuousWithinAt

/-- What is used of the heat and of the entropy. -/
structure Nice (f : ℝ → ℝ) : Prop where
  nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x
  anti : StrictAntiOn f (Ioi 0)
  cont : ContinuousOn f (Ioi 0)
  int : IntegrableOn f (Ioi 0)

theorem nice_heatF : Nice heatF := ⟨fun x (hx : 0 < x) => (heatF_pos hx).le, heatF_strictAnti, heatF_cont, integral_heatF.1⟩

theorem nice_entF : Nice entF := ⟨fun x (hx : 0 < x) => entr_nonneg (bose_pos hx).le, entF_strictAnti, entF_cont, integral_entF.1⟩

/-! ## 3. Sums over equally spaced frequencies -/

section mesh

variable {f : ℝ → ℝ} (hf : Nice f) {h : ℝ} (hh : 0 < h)
include hf hh

theorem scaled_int : IntegrableOn (fun x => f (h * x)) (Ioi 0) := by
  have := (integrableOn_Ioi_comp_mul_left_iff f 0 hh).2 (by rw [mul_zero]; exact hf.int)
  exact this

theorem scaled_anti : AntitoneOn (fun x => f (h * x)) (Ioi 0) := fun _ hx _ hy hxy =>
  hf.anti.antitoneOn (mul_pos hh hx) (mul_pos hh hy) (mul_le_mul_of_nonneg_left hxy hh.le)

theorem mesh_summable : Summable fun k : ℕ => f (h * ((k : ℝ) + 1)) := by
  have a : AntitoneOn (fun x => f (h * x)) (Ici ((1 : ℕ) : ℝ)) := (scaled_anti hf hh).mono fun x hx => by
    rw [Nat.cast_one] at hx; exact lt_of_lt_of_le one_pos (mem_Ici.1 hx)
  have i : IntegrableOn (fun x => f (h * x)) (Ioi ((1 : ℕ) : ℝ)) := (scaled_int hf hh).mono_set fun x hx => by
    rw [Nat.cast_one] at hx; exact lt_trans one_pos (mem_Ioi.1 hx)
  have s := a.summable_of_integrableOn_Ioi i fun x hx => hf.nonneg _ (mul_pos hh (by rw [Nat.cast_one] at hx; exact lt_trans one_pos (mem_Ioi.1 hx)))
  have := (summable_nat_add_iff 1).2 s
  simpa using this

theorem mesh_pre : ∫ x in Ioi (1 : ℝ), f (h * x) ≤ ∑' k : ℕ, f (h * ((k : ℝ) + 1)) ∧
    ∑' k : ℕ, f (h * ((k : ℝ) + 1)) ≤ f h + ∫ x in Ioi (1 : ℝ), f (h * x) := by
  have a : AntitoneOn (fun x => f (h * x)) (Ici ((1 : ℕ) : ℝ)) := (scaled_anti hf hh).mono fun x hx => by
    rw [Nat.cast_one] at hx; exact lt_of_lt_of_le one_pos (mem_Ici.1 hx)
  have i : IntegrableOn (fun x => f (h * x)) (Ioi ((1 : ℕ) : ℝ)) := (scaled_int hf hh).mono_set fun x hx => by
    rw [Nat.cast_one] at hx; exact lt_trans one_pos (mem_Ioi.1 hx)
  have p : ∀ x ∈ Ioi ((1 : ℕ) : ℝ), 0 ≤ f (h * x) := fun x hx => hf.nonneg _ (mul_pos hh (by rw [Nat.cast_one] at hx; exact lt_trans one_pos (mem_Ioi.1 hx)))
  have s := a.summable_of_integrableOn_Ioi i p
  have h1 := a.integral_le_tsum_comp_add 1 s p
  have h2 := a.tsum_comp_add_le_integral 1 i p
  push_cast at h1 h2
  refine ⟨h1, ?_⟩
  rw [(mesh_summable hf hh).tsum_eq_zero_add]
  push_cast
  rw [zero_add, mul_one]
  gcongr

/-- **`h ∑_{k ≥ 1} f(h k) ≥ ∫_h^∞ f`.** -/
theorem le_mesh : ∫ x in Ioi h, f x ≤ h * ∑' k : ℕ, f (h * ((k : ℝ) + 1)) := by
  have k := (mesh_pre hf hh).1
  rw [integral_comp_mul_left_Ioi f 1 hh, mul_one, smul_eq_mul, inv_mul_le_iff₀ hh] at k
  exact k

theorem split_int : ∫ x in Ioi (0 : ℝ), f x = (∫ x in Ioc 0 h, f x) + ∫ x in Ioi h, f x := by
  rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (hf.int.mono_set Ioc_subset_Ioi_self) (hf.int.mono_set (Ioi_subset_Ioi hh.le)),
    Ioc_union_Ioi_eq_Ioi hh.le]

theorem first_le : h * f h ≤ ∫ x in Ioc 0 h, f x := by
  have i := hf.int.mono_set (Ioc_subset_Ioi_self : Ioc 0 h ⊆ Ioi 0)
  have c : IntegrableOn (fun _ : ℝ => f h) (Ioc 0 h) := integrableOn_const (by simp)
  have k := setIntegral_mono_on c i measurableSet_Ioc fun x hx => hf.anti.antitoneOn hx.1 hh hx.2
  simpa [hh.le] using k

/-- **`h ∑_{k ≥ 1} f(h k) ≤ ∫₀^∞ f`.** -/
theorem mesh_le : h * ∑' k : ℕ, f (h * ((k : ℝ) + 1)) ≤ ∫ x in Ioi (0 : ℝ), f x := by
  have k := (mesh_pre hf hh).2
  rw [integral_comp_mul_left_Ioi f 1 hh, mul_one, smul_eq_mul] at k
  have k2 := mul_le_mul_of_nonneg_left k hh.le
  rw [mul_add, mul_inv_cancel_left₀ hh.ne'] at k2
  rw [split_int hf hh]
  linarith [first_le hf hh]

/-- The upper bound is never attained: halving the spacing makes the sum larger. -/
theorem mesh_lt : h * ∑' k : ℕ, f (h * ((k : ℝ) + 1)) < ∫ x in Ioi (0 : ℝ), f x := by
  have h2 : 0 < h / 2 := by positivity
  refine lt_of_lt_of_le ?_ (mesh_le hf h2)
  have s := mesh_summable hf h2
  have s1 := mesh_summable hf hh
  have e := tsum_even_add_odd (f := fun k : ℕ => f (h / 2 * ((k : ℝ) + 1)))
    (s.comp_injective (i := fun k : ℕ => 2 * k) fun a b hab => by simpa using hab) (s.comp_injective (i := fun k : ℕ => 2 * k + 1) fun a b hab => by simpa using hab)
  have e1 : ∀ k : ℕ, f (h / 2 * (((2 * k + 1 : ℕ) : ℝ) + 1)) = f (h * ((k : ℝ) + 1)) := fun k => by congr 1; push_cast; ring
  simp_rw [e1] at e
  have l : ∑' k : ℕ, f (h * ((k : ℝ) + 1)) < ∑' k : ℕ, f (h / 2 * (((2 * k : ℕ) : ℝ) + 1)) := by
    have hlt : ∀ k : ℕ, f (h * ((k : ℝ) + 1)) < f (h / 2 * (((2 * k : ℕ) : ℝ) + 1)) := fun k =>
      hf.anti (show 0 < h / 2 * (((2 * k : ℕ) : ℝ) + 1) by positivity) (show 0 < h * ((k : ℝ) + 1) by positivity) (by push_cast; nlinarith)
    exact Summable.tsum_lt_tsum (i := 0) (fun k => (hlt k).le) (hlt 0) s1 (s.comp_injective (i := fun k : ℕ => 2 * k) fun a b hab => by simpa using hab)
  rw [← e]
  nlinarith

omit hh in
/-- **As the spacing goes to `0` the sum tends to the integral.** -/
theorem tendsto_mesh : Tendsto (fun h => h * ∑' k : ℕ, f (h * ((k : ℝ) + 1))) (𝓝[>] 0) (𝓝 (∫ x in Ioi (0 : ℝ), f x)) := by
  have lower : Tendsto (fun h => ∫ x in Ioi h, f x) (𝓝[>] 0) (𝓝 (∫ x in Ioi (0 : ℝ), f x)) := by
    have c := (aecover_Ioi_of_Ioi (μ := volume) (A := (0 : ℝ)) (a := fun h : ℝ => h) (l := 𝓝[>] 0) nhdsWithin_le_nhds).integral_tendsto_of_countably_generated hf.int
    refine c.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi (le_of_lt hh))]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh using le_mesh hf hh
  · filter_upwards [self_mem_nhdsWithin] with h hh using mesh_le hf hh

end mesh

end RH.GravityLaw.RootIILimit.Planck

#print axioms RH.GravityLaw.RootIILimit.Planck.integral_heatF
#print axioms RH.GravityLaw.RootIILimit.Planck.integral_logZ
#print axioms RH.GravityLaw.RootIILimit.Planck.integral_entF
#print axioms RH.GravityLaw.RootIILimit.Planck.mesh_lt
#print axioms RH.GravityLaw.RootIILimit.Planck.tendsto_mesh
