import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.HSide
import Definitions.Def_RH_Triangle_Horn
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The trace formula of the odd spectrum

The tree's `TraceData` is built from the waves: the discrete term is `∑_j h(Im s_j)`, the kernel is `oddKernel`, the orbit term is
`orbTerm`, over the closed orbits of the Gauss map and their repetitions with the lengths `2 log μ`; no continuous and no
parabolic term.

* `Adm`: even, holomorphic on `|Im z| < ½ + δ`, `O((1 + |z|)^{−2−δ})` there.
* `TF_lim`: the formula passes to limits that are bounded by `(1 + |r|)^{−p}`, `p > 2`, with lengths functions `O(e^{−η u})`, `η > ½`.
* `odd_trace_formula`: **`TraceData.Trace` holds for `oddTraceData` on `Adm`, for every Hilbert basis of Hecke waves of the table.**

On the proof path: this is the theorem that joins the spectrum of the quantum waves to the closed orbits of the classical billiard.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped Topology Real FourierTransform
open MeasureTheory Set Filter RH.BilliardBound RH.GravityLaw.WaveBasis

/-- The tree's cosine transform. -/
abbrev gF := RH.TriangleFamily.gFun

theorem gF_eq (h : ℝ → ℝ) (u : ℝ) : gF h u = 1 / (2 * π) * hh h u := by
  show 1 / (2 * π) * ∫ r, h r * Real.cos (r * u) = _
  unfold hh; congr 1; exact integral_congr_ae (ae_of_all _ fun r => by simp only; rw [mul_comm r u])

/-- The formula for one test function. -/
def TF (s : ℕ → ℂ) (h : ℝ → ℝ) : Prop :=
  ∑' j, h (s j).im = (∫ r, h r * oddKernel r) + ∑' p : OrbT × ℕ, sgnT p.1 (p.2 + 1) * orbW p * gF h (ellO p)

/-! ## The growth of the kernel -/

theorem digamma_bounds : (∀ r, RH.TriangleFamily.reDigammaHalf r = (∑' j : ℕ, r ^ 2 / (((j : ℝ) + 1 / 2) * (((j : ℝ) + 1 / 2) ^ 2 + r ^ 2))) -
    2 * Real.log 2 - Real.eulerMascheroniConstant) := fun r => by
  have := (RH.Plans.TriangleGeometric.digamma_re_series r).tsum_eq
  rw [this]
  show _ = (Complex.digamma ((1 / 2 : ℂ) + r * Complex.I)).re + 2 * Real.log 2 + Real.eulerMascheroniConstant - 2 * Real.log 2 - Real.eulerMascheroniConstant
  have e : RH.TriangleFamily.reDigammaHalf r = (Complex.digamma ((1 / 2 : ℂ) + r * Complex.I)).re := rfl
  rw [e]; ring

theorem measurable_oddKernel : Measurable oddKernel := by
  have h1 : Measurable RH.TriangleFamily.reDigammaHalf := by
    rw [funext digamma_bounds]
    exact ((Measurable.tsum fun j => by fun_prop).sub_const _).sub_const _
  have h2 : Measurable fun r : ℝ => Real.tanh (π * r) := by
    have : (fun r : ℝ => Real.tanh (π * r)) = fun r => Real.sinh (π * r) / Real.cosh (π * r) := funext fun r => Real.tanh_eq_sinh_div_cosh _
    rw [this]; fun_prop
  unfold oddKernel
  exact (((((measurable_id.mul h2).div_const _).add (by fun_prop)).add (by fun_prop)).sub ((h1.add_const _).div_const _))

theorem oddKernel_le : ∃ D : ℝ, 0 ≤ D ∧ ∀ r, |oddKernel r| ≤ D * (1 + |r|) := by
  set S0 := ∑' j : ℕ, 1 / ((j : ℝ) + 1 / 2) ^ 2 with hS0
  have hS00 : 0 ≤ S0 := tsum_nonneg fun j => by positivity
  have hS : ∀ r, |∑' j : ℕ, r ^ 2 / (((j : ℝ) + 1 / 2) * (((j : ℝ) + 1 / 2) ^ 2 + r ^ 2))| ≤ |r| * S0 := fun r => by
    rw [hS0, ← tsum_mul_left]
    have hsum : HasSum (fun j : ℕ => |r| * (1 / ((j : ℝ) + 1 / 2) ^ 2)) (∑' j : ℕ, |r| * (1 / ((j : ℝ) + 1 / 2) ^ 2)) :=
      (half_sq_summable.mul_left |r|).hasSum
    rw [← Real.norm_eq_abs]
    refine tsum_of_norm_bounded hsum fun j => ?_
    have ha : 0 < (j : ℝ) + 1 / 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), ← sq_abs r]
    have h0 := abs_nonneg r
    generalize |r| = x at *
    generalize (j : ℝ) + 1 / 2 = a at *
    have h1 : 0 ≤ x * a * ((a - x) ^ 2 + a * x) := by positivity
    nlinarith
  have hl := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  set G := |Real.eulerMascheroniConstant| with hG
  refine ⟨1 + 1 + 1 + (S0 + 4 * Real.log 2 + G), by positivity, fun r => ?_⟩
  have h0 := abs_nonneg r
  have hp : 3 < π := Real.pi_gt_three
  have t1 : |r * Real.tanh (π * r) / 24| ≤ 1 + |r| := by
    have : |Real.tanh (π * r)| ≤ 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos _), div_le_one (Real.cosh_pos _), Real.abs_sinh, ← Real.cosh_abs]
      exact (Real.sinh_lt_cosh _).le
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
    have := mul_le_mul_of_nonneg_left this h0
    linarith
  have t2 : |1 / (16 * Real.cosh (π * r))| ≤ 1 + |r| := by
    have := Real.one_le_cosh (π * r)
    rw [abs_of_pos (by positivity)]
    have : 1 / (16 * Real.cosh (π * r)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have t3 : |Real.cosh (π * r / 3) / (6 * √3 * Real.cosh (π * r))| ≤ 1 + |r| := by
    have h1 : Real.cosh (π * r / 3) ≤ Real.cosh (π * r) := by
      rw [Real.cosh_le_cosh, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith [abs_nonneg (π * r)]
    have h2 := Real.cosh_pos (π * r)
    have h3 : 1 ≤ √(3 : ℝ) := Real.one_le_sqrt.2 (by norm_num)
    rw [abs_of_pos (by have := Real.cosh_pos (π * r / 3); positivity)]
    have : Real.cosh (π * r / 3) / (6 * √3 * Real.cosh (π * r)) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith
  have t4 : |(RH.TriangleFamily.reDigammaHalf r + 3 / 2 * Real.log 2) / (4 * π)| ≤ (S0 + 4 * Real.log 2 + G) * (1 + |r|) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 4 * π), div_le_iff₀ (by positivity), digamma_bounds]
    set X := ∑' j : ℕ, r ^ 2 / (((j : ℝ) + 1 / 2) * (((j : ℝ) + 1 / 2) ^ 2 + r ^ 2))
    have h1 := hS r
    have h2 : |X - 2 * Real.log 2 - Real.eulerMascheroniConstant + 3 / 2 * Real.log 2| ≤ |r| * S0 + 4 * Real.log 2 + G := by
      have a1 := abs_le.1 h1
      have a2 := neg_abs_le Real.eulerMascheroniConstant
      have a3 := le_abs_self Real.eulerMascheroniConstant
      rw [abs_le]; constructor <;> linarith [a1.1, a1.2]
    have hG0 : 0 ≤ G := abs_nonneg _
    have h3 : |r| * S0 + 4 * Real.log 2 + G ≤ (S0 + 4 * Real.log 2 + G) * (1 + |r|) := by nlinarith [mul_nonneg h0 hl, mul_nonneg h0 hG0]
    have h4 : 0 ≤ (S0 + 4 * Real.log 2 + G) * (1 + |r|) := by positivity
    nlinarith
  unfold oddKernel
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_)
  linarith

theorem weight_int {p : ℝ} (hp : 1 < p) : Integrable fun r : ℝ => (1 + |r|) ^ (-p) := by
  have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := p) (by simpa using hp)
  simpa [Real.norm_eq_abs] using this

/-- **The formula passes to dominated limits.** -/
theorem TF_lim {b : HilbertBasis ℕ ℂ H} {ψ : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {lam : ℕ → ℕ → ℂ} (hb : IsWaveBasis b ψ s lam) {hn : ℕ → ℝ → ℝ} {h : ℝ → ℝ}
    {C C' p η : ℝ} (hp : 2 < p) (hη : 1 / 2 < η) (hm : ∀ n, Continuous (hn n)) (hbd : ∀ n r, |hn n r| ≤ C * (1 + |r|) ^ (-p))
    (hl : ∀ r, Tendsto (fun n => hn n r) atTop (𝓝 (h r))) (hg : ∀ n, ∀ u, 0 < u → |gF (hn n) u| ≤ C' * Real.exp (-(η * u)))
    (hTF : ∀ n, TF s (hn n)) : TF s h := by
  obtain ⟨D, hD0, hD⟩ := oddKernel_le
  have hw := summable_waves hb hp
  have l1 : Tendsto (fun n => ∑' j, hn n (s j).im) atTop (𝓝 (∑' j, h (s j).im)) :=
    tendsto_tsum_of_dominated_convergence (hw.mul_left C) (fun j => hl _) (Eventually.of_forall fun n j => hbd n _)
  have l2 : Tendsto (fun n => ∫ r, hn n r * oddKernel r) atTop (𝓝 (∫ r, h r * oddKernel r)) := by
    refine tendsto_integral_of_dominated_convergence (fun r => C * D * (1 + |r|) ^ (-(p - 1))) (fun n => ?_)
      ((weight_int (by linarith)).const_mul _) (fun n => ae_of_all _ fun r => ?_) (ae_of_all _ fun r => (hl r).mul_const _)
    · exact ((hm n).measurable.mul measurable_oddKernel).aestronglyMeasurable
    · have h1 : 0 < 1 + |r| := by positivity
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |hn n r| * |oddKernel r| ≤ (C * (1 + |r|) ^ (-p)) * (D * (1 + |r|)) :=
            mul_le_mul (hbd n r) (hD r) (abs_nonneg _) ((abs_nonneg _).trans (hbd n r))
        _ = C * D * (1 + |r|) ^ (-(p - 1)) := by
            rw [show -(p - 1) = -p + 1 by ring, Real.rpow_add h1, Real.rpow_one]; ring
  have lg : ∀ u, Tendsto (fun n => gF (hn n) u) atTop (𝓝 (gF h u)) := fun u => by
    simp_rw [gF_eq]
    refine Tendsto.const_mul _ ?_
    refine tendsto_integral_of_dominated_convergence (fun r => C * (1 + |r|) ^ (-p)) (fun n => ((hm n).mul (by fun_prop)).aestronglyMeasurable)
      ((weight_int (by linarith)).const_mul _) (fun n => ae_of_all _ fun r => ?_) (ae_of_all _ fun r => (hl r).mul_const _)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)).trans (hbd n r)
  have l3 : Tendsto (fun n => ∑' p : OrbT × ℕ, sgnT p.1 (p.2 + 1) * orbW p * gF (hn n) (ellO p)) atTop
      (𝓝 (∑' p : OrbT × ℕ, sgnT p.1 (p.2 + 1) * orbW p * gF h (ellO p))) := by
    have hs := (summable_orbW (by linarith : 0 < η - 1 / 2)).mul_left C'
    refine tendsto_tsum_of_dominated_convergence hs (fun p => (lg _).const_mul _) (Eventually.of_forall fun n p => ?_)
    have hsg : |sgnT p.1 (p.2 + 1)| = 1 := by
      have := (sgnT_le p.1 (p.2 + 1)).2
      rw [← sq_abs] at this
      nlinarith [abs_nonneg (sgnT p.1 (p.2 + 1))]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, hsg, one_mul, abs_of_pos (orbW_pos p)]
    calc orbW p * |gF (hn n) (ellO p)| ≤ orbW p * (C' * Real.exp (-(η * ellO p))) := mul_le_mul_of_nonneg_left (hg n _ (ellO_pos p)) (orbW_pos p).le
      _ = _ := by rw [show 1 / 2 + (η - 1 / 2) = η by ring]; ring
  exact tendsto_nhds_unique l1 ((l2.add l3).congr fun n => (hTF n).symm)

/-! ## Cutting off -/

/-- The cut-off. -/
def cutB : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- `χ(u/n)`. -/
def chiN (n : ℕ) (u : ℝ) : ℝ := cutB (u / ((n : ℝ) + 1))

theorem cutB_GT : GT (fun u => cutB u) 2 where
  pos := two_pos
  even t := cutB.neg t
  smooth := cutB.contDiff
  zero t ht := cutB.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact ht)

theorem chiN_GT {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) (hev : ∀ t, f (-t) = f t) (n : ℕ) : GT (fun u => f u * chiN n u) (2 * ((n : ℝ) + 1)) where
  pos := by positivity
  even t := by simp only [chiN]; rw [hev, neg_div, cutB.neg]
  smooth := hf.mul (cutB.contDiff.comp (contDiff_id.div_const _))
  zero t ht := by
    have h : chiN n t = 0 := cutB_GT.zero _ (by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), le_div_iff₀ (by positivity)]; exact ht)
    simp only [h, mul_zero]

theorem chiN_le (n : ℕ) (u : ℝ) : 0 ≤ chiN n u ∧ chiN n u ≤ 1 := ⟨cutB.nonneg, cutB.le_one⟩

theorem chiN_lim (u : ℝ) : Tendsto (fun n => chiN n u) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_ge |u|
  filter_upwards [eventually_ge_atTop N] with n hn
  have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn
  refine (cutB.one_of_mem_closedBall ?_).symm
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  show |u| / ((n : ℝ) + 1) ≤ 1
  rw [div_le_one (by positivity)]; linarith

/-- Peetre's inequality. -/
theorem peetre {p : ℝ} (hp : 0 ≤ p) (r s : ℝ) : (1 + |r + s|) ^ (-p) ≤ (1 + |r|) ^ (-p) * (1 + |s|) ^ p := by
  have h1 : 1 + |r| ≤ (1 + |r + s|) * (1 + |s|) := by
    have := abs_sub (r + s) s
    rw [add_sub_cancel_right] at this
    nlinarith [abs_nonneg (r + s), abs_nonneg s]
  have h2 : (1 + |r|) ^ p ≤ (1 + |r + s|) ^ p * (1 + |s|) ^ p := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]; exact Real.rpow_le_rpow (by positivity) h1 hp
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), inv_mul_eq_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem four_le (r : ℝ) : (1 + |r|) ^ (4 : ℝ) ≤ 8 * (1 + r ^ 4) := by
  have h : r ^ 4 = |r| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  have e : (1 + |r|) ^ (4 : ℝ) = (1 + |r|) ^ (4 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
  rw [h, e]
  have := abs_nonneg r
  generalize |r| = x at *
  nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (x - 1), sq_nonneg (x ^ 2 - x), mul_nonneg this (sq_nonneg (x - 1)), sq_nonneg (x ^ 2 - 2 * x + 1)]

theorem cut_weight {p : ℝ} (hp : p ≤ 5 / 2) : Integrable fun s => |hh (fun u => cutB u) s| * (1 + |s|) ^ p := by
  obtain ⟨C, hC0, hC⟩ := cutB_GT.decay
  refine Integrable.mono' ((weight_int (by linarith : 1 < 4 - p)).const_mul (8 * C)) ?_ (ae_of_all _ fun s => ?_)
  · exact ((continuous_hh cutB_GT.integrable).abs.mul (Continuous.rpow_const (by fun_prop) fun s => Or.inl (by positivity))).aestronglyMeasurable
  · have h1 : 0 < 1 + |s| := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), show -(4 - p) = p - 4 by ring, Real.rpow_sub h1]
    have h2 : |hh (fun u => cutB u) s| * (1 + |s|) ^ (4 : ℝ) ≤ 8 * C := by
      calc _ ≤ |hh (fun u => cutB u) s| * (8 * (1 + s ^ 4)) := mul_le_mul_of_nonneg_left (four_le s) (abs_nonneg _)
        _ ≤ 8 * C := by linarith [hC s]
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [Real.rpow_nonneg h1.le p]

/-- **Cutting off the lengths keeps the decay of the transform.** -/
theorem cut_bound {g : ℝ → ℝ} (hgc : Continuous g) (hgi : Integrable g) {C p : ℝ} (hC : 0 ≤ C) (hp0 : 0 ≤ p) (hp : p ≤ 5 / 2)
    (hh1 : ∀ r, |hh g r| ≤ C * (1 + |r|) ^ (-p)) (n : ℕ) (r : ℝ) :
    |hh (fun u => g u * chiN n u) r| ≤ C * (1 / (2 * π) * ∫ s, |hh (fun u => cutB u) s| * (1 + |s|) ^ p) * (1 + |r|) ^ (-p) := by
  set X := hh (fun u => cutB u) with hX
  have hXi := cutB_GT.hh_integrable.1
  have hXc : Continuous X := continuous_hh cutB_GT.integrable
  have hinv := inversion cutB_GT.smooth.continuous cutB_GT.even cutB_GT.integrable hXi
  set N : ℝ := (n : ℝ) + 1 with hN
  have hN1 : 1 ≤ N := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  set Ψ : ℝ × ℝ → ℝ := fun q => g q.1 * Real.cos (r * q.1) * (X q.2 * Real.cos (q.2 * (q.1 / N))) with hΨ
  have hΨi : Integrable Ψ (volume.prod volume) := by
    refine Integrable.mono' (hgi.norm.mul_prod hXi.norm) ?_ (ae_of_all _ fun q => ?_)
    · exact (((hgc.comp continuous_fst).mul (by fun_prop)).mul ((hXc.comp continuous_snd).mul (by fun_prop))).aestronglyMeasurable
    · simp only [hΨ]
      rw [norm_mul, norm_mul, norm_mul]
      exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)) (mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _))
        (by positivity) (norm_nonneg _)
  have h1 : hh (fun u => g u * chiN n u) r = 1 / (2 * π) * ∫ s, ∫ t, Ψ (t, s) := by
    rw [← integral_integral_swap (f := fun t s => Ψ (t, s)) hΨi, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [hΨ]
    rw [integral_const_mul]
    have : chiN n t = 1 / (2 * π) * ∫ s, X s * Real.cos (s * (t / N)) := hinv (t / N)
    rw [this]; ring
  have hgb : ∀ a : ℝ, Integrable fun t => g t * Real.cos (a * t) := fun a =>
    hgi.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have h2 : ∀ s, ∫ t, Ψ (t, s) = X s * (1 / 2 * (hh g (r + s / N) + hh g (r - s / N))) := fun s => by
    have e : ∀ t, Ψ (t, s) = X s * (1 / 2) * (g t * Real.cos ((r + s / N) * t) + g t * Real.cos ((r - s / N) * t)) := fun t => by
      simp only [hΨ]
      rw [show (r + s / N) * t = r * t + s * (t / N) by ring, show (r - s / N) * t = r * t - s * (t / N) by ring, Real.cos_add, Real.cos_sub]
      ring
    simp_rw [e]
    rw [integral_const_mul, integral_add (hgb _) (hgb _)]; simp only [hh]; ring
  have h3 : ∀ s, |∫ t, Ψ (t, s)| ≤ C * (1 + |r|) ^ (-p) * (|X s| * (1 + |s|) ^ p) := fun s => by
    have hsN : |s / N| ≤ |s| := by rw [abs_div, abs_of_pos (by linarith : 0 < N)]; exact div_le_self (abs_nonneg _) hN1
    have k : ∀ a : ℝ, |a| ≤ |s| → |hh g (r + a)| ≤ C * ((1 + |r|) ^ (-p) * (1 + |s|) ^ p) := fun a ha => by
      refine (hh1 _).trans (mul_le_mul_of_nonneg_left ((peetre hp0 r a).trans ?_) hC)
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hp0) (by positivity)
    have k1 := k (s / N) hsN
    have k2 := k (-(s / N)) (by rw [abs_neg]; exact hsN)
    rw [← sub_eq_add_neg] at k2
    rw [h2, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have k3 := abs_add_le (hh g (r + s / N)) (hh g (r - s / N))
    calc |X s| * (1 / 2 * |hh g (r + s / N) + hh g (r - s / N)|) ≤ |X s| * (C * ((1 + |r|) ^ (-p) * (1 + |s|) ^ p)) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = _ := by ring
  have hw := cut_weight hp
  rw [h1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π))]
  have h4 : |∫ s, ∫ t, Ψ (t, s)| ≤ ∫ s, C * (1 + |r|) ^ (-p) * (|X s| * (1 + |s|) ^ p) := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (hw.const_mul _) (ae_of_all _ fun s => by rw [Real.norm_eq_abs]; exact h3 s)
  rw [integral_const_mul] at h4
  calc 1 / (2 * π) * |∫ s, ∫ t, Ψ (t, s)| ≤ 1 / (2 * π) * (C * (1 + |r|) ^ (-p) * ∫ s, |X s| * (1 + |s|) ^ p) := by gcongr
    _ = _ := by ring

/-! ## Moving the line of integration -/

theorem line_shift {G : ℂ → ℂ} {a η B p : ℝ} (hη : 0 ≤ η) (ha : η < a) (hp : 1 < p) (hG : DifferentiableOn ℂ G {z | |z.im| < a})
    (hB : ∀ x y : ℝ, 0 ≤ y → y ≤ η → ‖G (x + y * Complex.I)‖ ≤ B * (1 + |x|) ^ (-p)) :
    ∫ x : ℝ, G x = ∫ x : ℝ, G (x + η * Complex.I) := by
  have hw := (weight_int hp).const_mul B
  have hc : ∀ y : ℝ, 0 ≤ y → y ≤ η → Continuous fun x : ℝ => G (x + y * Complex.I) := fun y h0 h1 =>
    hG.continuousOn.comp_continuous (by fun_prop) fun x => by
      show |((x : ℂ) + y * Complex.I).im| < a
      rw [pim, abs_of_nonneg h0]; linarith
  have hi : ∀ y : ℝ, 0 ≤ y → y ≤ η → Integrable fun x : ℝ => G (x + y * Complex.I) := fun y h0 h1 =>
    Integrable.mono' hw (hc y h0 h1).aestronglyMeasurable (ae_of_all _ fun x => hB x y h0 h1)
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hnn : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp hn
  have l1 := intervalIntegral_tendsto_integral (hi 0 le_rfl hη) hnn hn
  have l2 := intervalIntegral_tendsto_integral (hi η hη le_rfl) hnn hn
  -- the short sides
  have side : ∀ σ : ℝ, |σ| = 1 → Tendsto (fun n : ℕ => Complex.I • ∫ y in (0 : ℝ)..η, G (((σ * n : ℝ) : ℂ) + y * Complex.I)) atTop (𝓝 0) := fun σ hσ => by
    suffices hT : Tendsto (fun n : ℕ => ∫ y in (0 : ℝ)..η, G (((σ * n : ℝ) : ℂ) + y * Complex.I)) atTop (𝓝 0) by
      have h := hT.const_smul Complex.I
      rwa [smul_zero] at h
    have h0 : Tendsto (fun n : ℕ => B * (1 + (n : ℝ)) ^ (-p) * η) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-p)) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by linarith)
      have h2 : Tendsto (fun n : ℕ => 1 + (n : ℝ)) atTop atTop := tendsto_atTop_add_const_left _ _ hn
      have := ((h1.comp h2).const_mul B).mul_const η
      simpa using this
    refine squeeze_zero_norm (fun n => ?_) h0
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := η) (f := fun y : ℝ => G (((σ * n : ℝ) : ℂ) + y * Complex.I))
      (C := B * (1 + (n : ℝ)) ^ (-p)) fun y hy => by
        rw [uIoc_of_le hη] at hy
        have h1 := hB (σ * n) y hy.1.le hy.2
        rwa [abs_mul, hσ, one_mul, abs_of_nonneg (n.cast_nonneg : (0 : ℝ) ≤ n)] at h1
    rwa [sub_zero, abs_of_nonneg hη] at this
  have key : ∀ n : ℕ, (∫ x in (-(n : ℝ))..n, G (x + ((0 : ℝ) : ℂ) * Complex.I)) - (∫ x in (-(n : ℝ))..n, G (x + η * Complex.I)) +
      Complex.I • (∫ y in (0 : ℝ)..η, G (((1 * n : ℝ) : ℂ) + y * Complex.I)) - Complex.I • (∫ y in (0 : ℝ)..η, G (((-1 * n : ℝ) : ℂ) + y * Complex.I)) = 0 := fun n => by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G ((-(n : ℝ) : ℝ) : ℂ) (((n : ℝ) : ℂ) + (η : ℂ) * Complex.I) (hG.mono (by
      intro z hz
      have h1 := hz.2
      rw [Complex.ofReal_im, pim, mem_preimage, uIcc_of_le hη] at h1
      show |z.im| < a
      rw [abs_of_nonneg h1.1]; linarith [h1.2]))
    rw [pre, pim, Complex.ofReal_re, Complex.ofReal_im] at h
    simpa using h
  have hlim := (((l1.sub l2).add (side 1 (by simp))).sub (side (-1) (by simp)))
  have h0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (key n).symm)
  simp only [add_zero, sub_zero] at h0
  have h1 := sub_eq_zero.1 h0
  simpa using h1

/-- The test functions: even, holomorphic on `|Im z| < ½ + δ`, and `O((1 + |z|)^{−2−δ})` there, for some `δ > 0`. -/
def Adm (h : ℝ → ℝ) : Prop :=
  ∃ (δ C : ℝ) (F : ℂ → ℂ), 0 < δ ∧ DifferentiableOn ℂ F {z | |z.im| < 1 / 2 + δ} ∧ (∀ z, F (-z) = F z) ∧
    (∀ r : ℝ, F r = h r) ∧ ∀ z : ℂ, |z.im| < 1 / 2 + δ → ‖F z‖ ≤ C * (1 + ‖z‖) ^ (-2 - δ)

/-- What is used of an admissible function: bounds with one exponent `p` and one height `η`. -/
theorem Adm.data {h : ℝ → ℝ} (hA : Adm h) : ∃ (p η C C' : ℝ), 2 < p ∧ p ≤ 5 / 2 ∧ 1 / 2 < η ∧ 0 ≤ C ∧ Continuous h ∧ (∀ r, h (-r) = h r) ∧
    (∀ r, |h r| ≤ C * (1 + |r|) ^ (-p)) ∧
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → ∀ u, |gF (fun r => h r * Real.exp (-(ε * r ^ 2))) u| ≤ C' * Real.exp (-(η * |u|)) := by
  obtain ⟨δ, C₀, F, hδ, hF, hev, hr, hb⟩ := hA
  set C := |C₀| with hC
  have hC0 : 0 ≤ C := abs_nonneg _
  set p := 2 + min δ (1 / 2) with hp
  have hm0 : 0 < min δ (1 / 2) := lt_min hδ (by norm_num)
  have hm1 := min_le_left δ (1 / 2)
  have hm2 := min_le_right δ (1 / 2)
  set η := 1 / 2 + δ / 2 with hη
  have hη0 : 0 ≤ η := by positivity
  have hbd : ∀ x y : ℝ, |y| < 1 / 2 + δ → ‖F (x + y * Complex.I)‖ ≤ C * (1 + |x|) ^ (-p) := fun x y hy => by
    have h1 := hb (x + y * Complex.I) (by rw [pim]; exact hy)
    have h2 : |x| ≤ ‖(x : ℂ) + y * Complex.I‖ := by have := Complex.abs_re_le_norm ((x : ℂ) + y * Complex.I); rwa [pre] at this
    refine h1.trans ?_
    have h3 : (1 + ‖(x : ℂ) + y * Complex.I‖) ^ (-2 - δ) ≤ (1 + |x|) ^ (-p) := by
      calc _ ≤ (1 + |x|) ^ (-2 - δ) := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        _ ≤ (1 + |x|) ^ (-p) := Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg x]) (by linarith)
    exact mul_le_mul (le_abs_self _) h3 (by positivity) hC0
  have hhc : Continuous h := by
    have h1 : Continuous fun r : ℝ => F r := hF.continuousOn.comp_continuous Complex.continuous_ofReal fun r => by
      show |((r : ℝ) : ℂ).im| < _
      rw [Complex.ofReal_im, abs_zero]; positivity
    have h2 : h = fun r : ℝ => (F r).re := funext fun r => by rw [hr, Complex.ofReal_re]
    rw [h2]; exact Complex.continuous_re.comp h1
  have hbr : ∀ r, |h r| ≤ C * (1 + |r|) ^ (-p) := fun r => by
    have := hbd r 0 (by rw [abs_zero]; positivity)
    rwa [Complex.ofReal_zero, zero_mul, add_zero, hr, Complex.norm_real, Real.norm_eq_abs] at this
  have hhe : ∀ r, h (-r) = h r := fun r => by
    have := hev r
    rw [← Complex.ofReal_neg, hr, hr] at this
    exact_mod_cast this
  set Wt := ∫ r : ℝ, (1 + |r|) ^ (-p) with hWt
  refine ⟨p, η, C, 1 / (2 * π) * (C * Real.exp (η ^ 2) * Wt), by linarith, by linarith, by linarith, hC0, hhc, hhe, hbr, fun ε hε0 hε1 u => ?_⟩
  -- by evenness `u ≥ 0`
  have hgev : gF (fun r => h r * Real.exp (-(ε * r ^ 2))) u = gF (fun r => h r * Real.exp (-(ε * r ^ 2))) |u| := by
    rcases abs_choice u with h' | h' <;> rw [h']
    rw [gF_eq, gF_eq, hh_even]
  rw [hgev]
  have hu : 0 ≤ |u| := abs_nonneg u
  generalize |u| = v at *
  set G : ℂ → ℂ := fun z => F z * Complex.exp (-(ε * z ^ 2)) * Complex.exp (Complex.I * v * z) with hGd
  have hGn : ∀ x y : ℝ, 0 ≤ y → y ≤ η → ‖G (x + y * Complex.I)‖ ≤ C * Real.exp (η ^ 2) * (1 + |x|) ^ (-p) * Real.exp (-(v * y)) := fun x y h0 h1 => by
    have e1 : ‖Complex.exp (-(ε * ((x : ℂ) + y * Complex.I) ^ 2))‖ ≤ Real.exp (η ^ 2) := by
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.2 ?_
      have : (-((ε : ℂ) * ((x : ℂ) + y * Complex.I) ^ 2)).re = -(ε * (x ^ 2 - y ^ 2)) := by
        have h2 : -((ε : ℂ) * ((x : ℂ) + y * Complex.I) ^ 2) = ((-(ε * (x ^ 2 - y ^ 2)) : ℝ) : ℂ) + ((-(2 * ε * x * y) : ℝ) : ℂ) * Complex.I := by
          push_cast; linear_combination -(ε : ℂ) * y ^ 2 * Complex.I_sq
        rw [h2, pre]
      rw [this]
      have h2 : y ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ h0 h1 2
      nlinarith [mul_nonneg hε0 (sq_nonneg x), sq_nonneg y]
    have e2 : ‖Complex.exp (Complex.I * v * ((x : ℂ) + y * Complex.I))‖ = Real.exp (-(v * y)) := by
      rw [Complex.norm_exp]
      congr 1
      have h2 : Complex.I * v * ((x : ℂ) + y * Complex.I) = ((-(v * y) : ℝ) : ℂ) + ((v * x : ℝ) : ℂ) * Complex.I := by
        push_cast; linear_combination (v : ℂ) * y * Complex.I_sq
      rw [h2, pre]
    have e3 := hbd x y (by rw [abs_of_nonneg h0]; linarith)
    simp only [hGd]
    rw [norm_mul, norm_mul, e2]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc ‖F (x + y * Complex.I)‖ * ‖Complex.exp (-(ε * ((x : ℂ) + y * Complex.I) ^ 2))‖ ≤ (C * (1 + |x|) ^ (-p)) * Real.exp (η ^ 2) :=
          mul_le_mul e3 e1 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hshift := line_shift (G := G) (B := C * Real.exp (η ^ 2)) hη0 (by linarith : η < 1 / 2 + δ) (by linarith : 1 < p)
    ((hF.mul (by fun_prop)).mul (by fun_prop)) fun x y h0 h1 => (hGn x y h0 h1).trans
      (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by have := mul_nonneg hu h0; linarith)))
  have hGi : Integrable fun x : ℝ => G x := by
    refine Integrable.mono' ((weight_int (by linarith : 1 < p)).const_mul (C * Real.exp (η ^ 2))) ?_ (ae_of_all _ fun x => ?_)
    · have hc : DifferentiableOn ℂ G {z | |z.im| < 1 / 2 + δ} := (hF.mul (by fun_prop)).mul (by fun_prop)
      exact (hc.continuousOn.comp_continuous Complex.continuous_ofReal fun r => by
        show |((r : ℝ) : ℂ).im| < _
        rw [Complex.ofReal_im, abs_zero]; positivity).aestronglyMeasurable
    · have := hGn x 0 le_rfl hη0
      rwa [Complex.ofReal_zero, zero_mul, add_zero, mul_zero, neg_zero, Real.exp_zero, mul_one] at this
  have hre : hh (fun r => h r * Real.exp (-(ε * r ^ 2))) v = (∫ x : ℝ, G x).re := by
    have h1 := Complex.reCLM.integral_comp_comm hGi
    simp only [Complex.reCLM_apply] at h1
    rw [← h1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hGd]
    have h2 : F x * Complex.exp (-(ε * (x : ℂ) ^ 2)) * Complex.exp (Complex.I * v * x) =
        ((h x * Real.exp (-(ε * x ^ 2)) * Real.cos (v * x) : ℝ) : ℂ) + ((h x * Real.exp (-(ε * x ^ 2)) * Real.sin (v * x) : ℝ) : ℂ) * Complex.I := by
      rw [hr, show Complex.I * v * x = ((v * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
      push_cast; ring
    rw [h2, pre]
  rw [gF_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π)), hre, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) (by positivity)
  rw [hshift]
  have h5 : ∫ x : ℝ, C * Real.exp (η ^ 2) * Real.exp (-(v * η)) * (1 + |x|) ^ (-p) = C * Real.exp (η ^ 2) * Wt * Real.exp (-(η * v)) := by
    rw [integral_const_mul, mul_comm v η]; ring
  rw [← h5]
  exact norm_integral_le_of_norm_le ((weight_int (by linarith)).const_mul _) (ae_of_all _ fun x => (hGn x η hη0 le_rfl).trans (le_of_eq (by ring)))

/-! ## The two limits -/

theorem poly_gauss {ε : ℝ} (hε : 0 < ε) (n : ℕ) : Integrable fun r : ℝ => |r| ^ n * Real.exp (-(ε * r ^ 2)) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq hε (s := n) (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)).norm
  refine h.congr (ae_of_all _ fun r => ?_)
  simp only
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.rpow_natCast, abs_pow, neg_mul]

/-- The transform of an even function as a Fourier transform. -/
theorem hh_fourier {f : ℝ → ℝ} (hev : ∀ t, f (-t) = f t) (hi : Integrable f) (v : ℝ) :
    𝓕 (fun t => (f t : ℂ)) v = ((hh f (2 * π * v) : ℝ) : ℂ) := by
  have hodd : ∀ r : ℝ, ∫ t, f t * Real.sin (r * t) = 0 := fun r => by
    have h1 := integral_neg_eq_self (fun t => f t * Real.sin (r * t)) volume
    have h2 : ∀ t, f (-t) * Real.sin (r * -t) = -(f t * Real.sin (r * t)) := fun t => by rw [hev, mul_neg, Real.sin_neg]; ring
    simp_rw [h2, integral_neg] at h1
    linarith
  have hbs : ∀ r : ℝ, Integrable fun t => f t * Real.sin (r * t) := fun r =>
    hi.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have hbc : ∀ r : ℝ, Integrable fun t => f t * Real.cos (r * t) := fun r =>
    hi.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  rw [Real.fourier_real_eq_integral_exp_smul]
  have e : ∀ t : ℝ, Complex.exp (↑(-2 * π * t * v) * Complex.I) • (f t : ℂ) =
      ((f t * Real.cos (2 * π * v * t) : ℝ) : ℂ) - ((f t * Real.sin (2 * π * v * t) : ℝ) : ℂ) * Complex.I := fun t => by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, show -2 * π * t * v = -(2 * π * v * t) by ring, Real.cos_neg,
      Real.sin_neg, smul_eq_mul]
    push_cast; ring
  simp_rw [e]
  rw [integral_sub (hbc _).ofReal ((hbs _).ofReal.mul_const _), integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, hodd]
  simp [hh]

variable {b : HilbertBasis ℕ ℂ H} {ψ : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {lam : ℕ → ℕ → ℂ}

/-- The formula for `hh g`, `g` smooth of compact support, in the form `TF`. -/
theorem TF_GT (hb : IsWaveBasis b ψ s lam) {g : ℝ → ℝ} {T : ℝ} (h : GT g T) : TF s (hh g) ∧ ∀ u, gF (hh g) u = g u := by
  have hinv := inversion h.smooth.continuous h.even h.integrable h.hh_integrable.1
  have hg : ∀ u, gF (hh g) u = g u := fun u => (hinv u).symm
  refine ⟨?_, hg⟩
  unfold TF
  simp_rw [hg]
  exact trace_GT hb h

/-- **The formula for a function with Gaussian decay**: cutting off the lengths. -/
theorem TF_gauss (hb : IsWaveBasis b ψ s lam) {f : ℝ → ℝ} {C C' p η ε : ℝ} (hε : 0 < ε) (hp : 2 < p) (hp5 : p ≤ 5 / 2) (hη : 1 / 2 < η)
    (hC : 0 ≤ C) (hf : Continuous f) (hev : ∀ r, f (-r) = f r) (hbd : ∀ r, |f r| ≤ C * (1 + |r|) ^ (-p))
    (hga : ∀ r, |f r| ≤ C * Real.exp (-(ε * r ^ 2))) (hg : ∀ u, |gF f u| ≤ C' * Real.exp (-(η * |u|))) : TF s f := by
  have hfi : Integrable f := Integrable.mono' ((weight_int (by linarith : 1 < p)).const_mul C) hf.aestronglyMeasurable (ae_of_all _ hbd)
  set g := gF f with hgdef
  have hgh : ∀ u, g u = 1 / (2 * π) * hh f u := gF_eq f
  have hgev : ∀ u, g (-u) = g u := fun u => by rw [hgh, hgh, hh_even]
  -- smoothness
  have hsm : ContDiff ℝ 4 g := by
    have h1 : ContDiff ℝ ((4 : ℕ∞) : WithTop ℕ∞) (𝓕 fun t => (f t : ℂ)) := by
      refine Real.contDiff_fourier fun n _ => ?_
      refine Integrable.mono' ((poly_gauss hε n).const_mul C) ?_ (ae_of_all _ fun r => ?_)
      · exact ((continuous_norm.pow n).mul (Complex.continuous_ofReal.comp hf).norm).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
        calc |r| ^ n * |f r| ≤ |r| ^ n * (C * Real.exp (-(ε * r ^ 2))) := mul_le_mul_of_nonneg_left (hga r) (by positivity)
          _ = _ := by ring
    have h2 : g = fun u => 1 / (2 * π) * (𝓕 (fun t => (f t : ℂ)) (u / (2 * π))).re := funext fun u => by
      rw [hgh, hh_fourier hev hfi, Complex.ofReal_re]; congr 2; field_simp
    rw [h2]
    have h3 := Complex.reCLM.contDiff.comp (h1.comp (contDiff_id.div_const (2 * π)))
    exact contDiff_const.mul (by exact_mod_cast h3)
  have hgc := hsm.continuous
  have hexp : Integrable fun u : ℝ => C' * Real.exp (-(η * |u|)) := by
    refine Integrable.const_mul ?_ _
    refine integrable_of_even (fun x => by rw [abs_neg]) ?_
    obtain ⟨h1, -⟩ := lap_cos (by linarith : 0 < η) 0
    refine IntegrableOn.congr_fun h1 (fun u hu => ?_) measurableSet_Ioi
    rw [zero_mul, Real.cos_zero, mul_one, abs_of_pos (show (0 : ℝ) < u from hu)]
  have hgi : Integrable g := Integrable.mono' hexp hgc.aestronglyMeasurable (ae_of_all _ hg)
  -- the transform of `g` is `f`
  have hhi : Integrable (hh f) := by
    refine (hgi.const_mul (2 * π)).congr (ae_of_all _ fun u => ?_)
    simp only; rw [hgh]; field_simp
  have hhg : ∀ r, hh g r = f r := fun r => by
    rw [inversion hf hev hfi hhi r, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only; rw [hgh, mul_comm r u]; ring
  have hTF : ∀ n, TF s (hh fun u => g u * chiN n u) ∧ ∀ u, gF (hh fun u => g u * chiN n u) u = g u * chiN n u := fun n => TF_GT hb (chiN_GT hsm hgev n)
  refine TF_lim hb (hn := fun n => hh fun u => g u * chiN n u) hp hη (fun n => continuous_hh (chiN_GT hsm hgev n).integrable)
    (fun n r => cut_bound hgc hgi hC (by linarith) hp5 (fun r => by rw [hhg]; exact hbd r) n r) (fun r => ?_) (C' := C') (fun n u hu => ?_) fun n => (hTF n).1
  · rw [← hhg r]
    refine tendsto_integral_of_dominated_convergence (fun u => |g u|) (fun n => ?_) hgi.abs (fun n => ae_of_all _ fun u => ?_) (ae_of_all _ fun u => ?_)
    · exact ((chiN_GT hsm hgev n).smooth.continuous.mul (by fun_prop)).aestronglyMeasurable
    · obtain ⟨h1, h2⟩ := chiN_le n u
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans (mul_le_of_le_one_right (abs_nonneg _) h2)
    · have := ((chiN_lim u).const_mul (g u)).mul_const (Real.cos (r * u))
      simpa using this
  · obtain ⟨h1, h2⟩ := chiN_le n u
    rw [(hTF n).2, abs_mul, abs_of_nonneg h1]
    refine (mul_le_of_le_one_right (abs_nonneg _) h2).trans ?_
    have := hg u
    rwa [abs_of_pos hu] at this

/-- **The formula on the whole class.** -/
theorem TF_adm (hb : IsWaveBasis b ψ s lam) {h : ℝ → ℝ} (hA : Adm h) : TF s h := by
  obtain ⟨p, η, C, C', hp, hp5, hη, hC, hc, hev, hbd, hg⟩ := hA.data
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hε
  have hε0 : ∀ n, 0 < ε n := fun n => by positivity
  have hε1 : ∀ n, ε n ≤ 1 := fun n => by
    rw [hε]; simp only; rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hle : ∀ n r, |h r * Real.exp (-(ε n * r ^ 2))| ≤ |h r| := fun n r => by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 (by have := mul_nonneg (hε0 n).le (sq_nonneg r); linarith))
  have hw1 : ∀ r : ℝ, (1 + |r|) ^ (-p) ≤ 1 := fun r => Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg r]) (by linarith)
  refine TF_lim hb (hn := fun n r => h r * Real.exp (-(ε n * r ^ 2))) hp hη (fun n => hc.mul (by fun_prop)) (fun n r => (hle n r).trans (hbd r))
    (fun r => ?_) (C' := C') (fun n u hu => ?_) fun n => ?_
  · have h1 : Tendsto (fun n => Real.exp (-(ε n * r ^ 2))) atTop (𝓝 1) := by
      have h2 : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have h3 := (Real.continuous_exp.tendsto _).comp ((h2.mul_const (r ^ 2)).neg)
      simpa [Function.comp_def] using h3
    simpa using h1.const_mul (h r)
  · have := hg (ε n) (hε0 n).le (hε1 n) u
    rwa [abs_of_pos hu] at this
  · refine TF_gauss hb (hε0 n) hp hp5 hη hC (hc.mul (by fun_prop)) (fun r => by rw [hev, neg_sq]) (fun r => (hle n r).trans (hbd r)) (fun r => ?_)
      (hg (ε n) (hε0 n).le (hε1 n))
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right ((hbd r).trans (mul_le_of_le_one_right hC (hw1 r))) (Real.exp_pos _).le

/-! ## The tree's trace data -/

/-- The orbit term: over the closed orbits and their repetitions `r ≥ 1`,
`(−1)^{rn} ℓ e^{−rℓ/2}/(1 − (−1)^{rn} e^{−rℓ}) g(rℓ)`, `g` the cosine transform of `h`. -/
def orbTerm (h : ℝ → ℝ) : ℝ :=
  ∑' O : OrbT, ∑' r : ℕ, sgnT O (r + 1) * lenT O * Real.exp (-((r + 1) * lenT O / 2)) /
    (1 - sgnT O (r + 1) * Real.exp (-((r + 1) * lenT O))) * RH.TriangleFamily.gFun h ((r + 1) * lenT O)

/-- **The tree's `TraceData` built from the waves**: the discrete term is `∑_j h(Im s_j)`; no continuous and no parabolic term. -/
def oddTraceData (s : ℕ → ℂ) : RH.Horn.TraceData where
  K := oddKernel
  disc := fun h => ∑' j, h (s j).im
  cont := fun _ => 0
  hyp := orbTerm
  par := fun _ => 0

/-- The orbit term converges absolutely and is one sum. -/
theorem orbTerm_eq {h : ℝ → ℝ} (hA : Adm h) : (Summable fun p : OrbT × ℕ => sgnT p.1 (p.2 + 1) * orbW p * gF h (ellO p)) ∧
    orbTerm h = ∑' p : OrbT × ℕ, sgnT p.1 (p.2 + 1) * orbW p * gF h (ellO p) := by
  obtain ⟨p, η, C, C', -, -, hη, -, -, -, -, hg⟩ := hA.data
  have hg0 : ∀ u, |gF h u| ≤ C' * Real.exp (-(η * |u|)) := fun u => by
    have := hg 0 le_rfl zero_le_one u
    simpa using this
  have hs : Summable fun p : OrbT × ℕ => sgnT p.1 (p.2 + 1) * orbW p * gF h (ellO p) := by
    refine Summable.of_norm_bounded ((summable_orbW (by linarith : 0 < η - 1 / 2)).mul_left C') fun p => ?_
    have hsg : |sgnT p.1 (p.2 + 1)| = 1 := by
      have := (sgnT_le p.1 (p.2 + 1)).2
      rw [← sq_abs] at this
      nlinarith [abs_nonneg (sgnT p.1 (p.2 + 1))]
    have h1 := hg0 (ellO p)
    rw [abs_of_pos (ellO_pos p)] at h1
    rw [Real.norm_eq_abs, abs_mul, abs_mul, hsg, one_mul, abs_of_pos (orbW_pos p)]
    calc orbW p * |gF h (ellO p)| ≤ orbW p * (C' * Real.exp (-(η * ellO p))) := mul_le_mul_of_nonneg_left h1 (orbW_pos p).le
      _ = _ := by rw [show 1 / 2 + (η - 1 / 2) = η by ring]; ring
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod, orbTerm]
  refine tsum_congr fun O => tsum_congr fun r => ?_
  have hw : orbW (O, r) = lenT O * Real.exp (-((r + 1) * lenT O / 2)) / (1 - sgnT O (r + 1) * Real.exp (-((r + 1) * lenT O))) := by
    have h1 := wtT_pos (sgnT_le O (r + 1)).1 (ellO_pos (O, r))
    show lenT O / wtT (sgnT O (r + 1)) (ellO (O, r)) = _
    set ℓ := ellO (O, r) with hℓ
    have e : ((r : ℝ) + 1) * lenT O = ℓ := rfl
    rw [e]
    have h2 : 1 - sgnT O (r + 1) * Real.exp (-ℓ) = wtT (sgnT O (r + 1)) ℓ * Real.exp (-(ℓ / 2)) := by
      rw [wtT, sub_mul, ← Real.exp_add, mul_assoc, ← Real.exp_add, show ℓ / 2 + -(ℓ / 2) = 0 by ring, Real.exp_zero,
        show -(ℓ / 2) + -(ℓ / 2) = -ℓ by ring]
    rw [h2, mul_div_mul_right _ _ (Real.exp_pos _).ne']
  rw [hw]
  show _ = sgnT O (r + 1) * _ * RH.TriangleFamily.gFun h ((r + 1) * lenT O)
  ring

/-- **The trace formula of the odd spectrum.** For every Hilbert basis of Hecke waves of the table and every admissible `h`,
`∑_j h(Im s_j) = ∫ h(r) oddKernel(r) dr + orbTerm h`: the tree's `TraceData.Trace`, with the waves on one side and the area, the
corners, the walls and the closed orbits of the billiard on the other. -/
theorem odd_trace_formula (hb : IsWaveBasis b ψ s lam) : (oddTraceData s).Trace Adm := fun h hA => by
  have h1 := TF_adm hb hA
  show (∑' j, h (s j).im) + 0 = (∫ r, h r * oddKernel r) + orbTerm h + 0
  rw [add_zero, add_zero, (orbTerm_eq hA).2]
  exact h1

/-- Both sides converge absolutely on the class. -/
theorem odd_trace_converges (hb : IsWaveBasis b ψ s lam) {h : ℝ → ℝ} (hA : Adm h) : (Summable fun j => |h (s j).im|) ∧
    (Integrable fun r => h r * oddKernel r) ∧ Summable fun p : OrbT × ℕ => sgnT p.1 (p.2 + 1) * orbW p * gF h (ellO p) := by
  obtain ⟨p, η, C, C', hp, -, -, hC, hc, -, hbd, -⟩ := hA.data
  obtain ⟨D, hD0, hD⟩ := oddKernel_le
  refine ⟨Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => hbd _) ((summable_waves hb hp).mul_left C), ?_, (orbTerm_eq hA).1⟩
  refine Integrable.mono' ((weight_int (by linarith : 1 < p - 1)).const_mul (C * D)) (hc.measurable.mul measurable_oddKernel).aestronglyMeasurable
    (ae_of_all _ fun r => ?_)
  have h1 : 0 < 1 + |r| := by positivity
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |h r| * |oddKernel r| ≤ (C * (1 + |r|) ^ (-p)) * (D * (1 + |r|)) := mul_le_mul (hbd r) (hD r) (abs_nonneg _) (by positivity)
    _ = C * D * (1 + |r|) ^ (-(p - 1)) := by
        rw [show -(p - 1) = -p + 1 by ring, Real.rpow_add h1, Real.rpow_one]; ring

end RH.GravityLaw.ClassicalLimit
