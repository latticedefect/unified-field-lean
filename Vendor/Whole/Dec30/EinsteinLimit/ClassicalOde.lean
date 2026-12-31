import Mathlib.Analysis.Normed.Module.FiniteDimension
import Vendor.Whole.Dec24.GravityLaw.Root.SkewOde

/-!
# A solution on the whole time interval from a bound that improves itself

* **`exists_in_ball`**: let `f (t, ·)` be Lipschitz on the ball of radius `R` of `ι → ℂ`, uniformly for `t ∈ [σ, τ]`, and continuous in `t`. If every solution of
  `u' = f (t, u)`, `u σ = 0`, on a shorter interval `[σ, T]` that satisfies `‖u‖ ≤ R` has `‖u T‖ < R`, then there is a solution on `[σ, τ]`, and it has `‖u‖ < R` there. The
  field is cut off by the retraction `ret R` in each coordinate.
* `Good S R f`: `f (t, x)` is bounded and Lipschitz in `x` on the ball, uniformly for `t ∈ S`, and continuous in `t`. The class is closed under sums, products, conjugation and
  inverses of imaginary parts that stay away from `0`. It gives the hypotheses of `exists_in_ball` for an explicit field.

Used by name: `RH.GravityLaw.Root.ret` with `norm_ret_le`, `ret_lipschitz`, `ret_of_le` (`Root/SkewOde.lean`); `IsPicardLindelof` (Mathlib).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter RH.GravityLaw.Root

open scoped Topology ComplexConjugate

variable {ι : Type*} [Fintype ι]

/-! ## 1. The retraction in each coordinate -/

/-- The retraction onto the ball of radius `R` for the maximum norm. -/
def retC (R : ℝ) (x : ι → ℂ) : ι → ℂ := fun i => ret R (x i)

theorem retC_of_le {R : ℝ} (hR : 0 < R) {x : ι → ℂ} (hx : ‖x‖ ≤ R) : retC R x = x := funext fun i => ret_of_le hR ((norm_le_pi_norm x i).trans hx)

theorem norm_retC_le {R : ℝ} (hR : 0 < R) (x : ι → ℂ) : ‖retC R x‖ ≤ R := (pi_norm_le_iff_of_nonneg hR.le).2 fun i => norm_ret_le hR (x i)

theorem retC_lipschitz {R : ℝ} (hR : 0 < R) (x y : ι → ℂ) : ‖retC R x - retC R y‖ ≤ 2 * ‖x - y‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (ret_lipschitz hR (x i) (y i)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) i) zero_le_two)

/-! ## 2. Existence -/

/-- The solution for the field that is cut off. -/
theorem exists_cut {f : ℝ → (ι → ℂ) → ι → ℂ} {σ τ R K : ℝ} (hτ : σ ≤ τ) (hR : 0 < R) (hK : 0 ≤ K)
    (hlip : ∀ t ∈ Icc σ τ, ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖f t x - f t y‖ ≤ K * ‖x - y‖) (hc : ∀ x, ‖x‖ ≤ R → ContinuousOn (fun t => f t x) (Icc σ τ)) :
    ∃ u : ℝ → ι → ℂ, u σ = 0 ∧ ∀ t ∈ Icc σ τ, HasDerivWithinAt u (f t (retC R (u t))) (Icc σ τ) t := by
  have h0 : ‖(0 : ι → ℂ)‖ ≤ R := by rw [norm_zero]; exact hR.le
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := σ) (b := τ)).exists_bound_of_continuousOn (hc 0 h0)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM σ (left_mem_Icc.2 hτ))
  have hb : ∀ t ∈ Icc σ τ, ∀ x, ‖f t (retC R x)‖ ≤ M + K * R := fun t ht x => by
    have h1 := hlip t ht _ 0 (norm_retC_le hR x) h0
    rw [sub_zero] at h1
    have h2 := norm_le_norm_add_norm_sub' (f t (retC R x)) (f t 0)
    have h3 := mul_le_mul_of_nonneg_left (norm_retC_le hR x) hK
    linarith [hM t ht]
  have hPL : IsPicardLindelof (fun t y => f t (retC R y)) (⟨σ, left_mem_Icc.2 hτ⟩ : Icc σ τ) 0 ⟨(M + K * R) * (τ - σ), by have := sub_nonneg.2 hτ; positivity⟩ 0
      ⟨M + K * R, by positivity⟩ ⟨K * 2, by positivity⟩ := by
    refine ⟨fun t ht => ?_, fun y _ => hc _ (norm_retC_le hR y), fun t ht y _ => hb t ht y, ?_⟩
    · refine (LipschitzWith.of_dist_le_mul fun y z => ?_).lipschitzOnWith
      rw [dist_eq_norm, dist_eq_norm]
      show _ ≤ K * 2 * ‖y - z‖
      refine (hlip t ht _ _ (norm_retC_le hR y) (norm_retC_le hR z)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (retC_lipschitz hR y z) hK
    · show (M + K * R) * max (τ - σ) (σ - σ) ≤ (M + K * R) * (τ - σ) - 0
      rw [sub_self, max_eq_left (sub_nonneg.2 hτ), sub_zero]
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- **A solution on `[σ, τ]` from an a priori bound that improves itself.** -/
theorem exists_in_ball {f : ℝ → (ι → ℂ) → ι → ℂ} {σ τ R K : ℝ} (hτ : σ ≤ τ) (hR : 0 < R) (hK : 0 ≤ K)
    (hlip : ∀ t ∈ Icc σ τ, ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖f t x - f t y‖ ≤ K * ‖x - y‖) (hc : ∀ x, ‖x‖ ≤ R → ContinuousOn (fun t => f t x) (Icc σ τ))
    (hap : ∀ T ∈ Icc σ τ, ∀ u : ℝ → ι → ℂ, u σ = 0 → (∀ t ∈ Icc σ T, HasDerivWithinAt u (f t (u t)) (Icc σ T) t) → (∀ t ∈ Icc σ T, ‖u t‖ ≤ R) → ‖u T‖ < R) :
    ∃ u : ℝ → ι → ℂ, u σ = 0 ∧ ∀ t ∈ Icc σ τ, ‖u t‖ < R ∧ HasDerivWithinAt u (f t (u t)) (Icc σ τ) t := by
  obtain ⟨u, hu0, hu⟩ := exists_cut hτ hR hK hlip hc
  have hcu : ContinuousOn (fun t => ‖u t‖) (Icc σ τ) := (show ContinuousOn u (Icc σ τ) from fun t ht => (hu t ht).continuousWithinAt).norm
  have hlt : ∀ t ∈ Icc σ τ, ‖u t‖ < R := by
    by_contra hne
    push Not at hne
    obtain ⟨t₁, ht₁, hge⟩ := hne
    set A := Icc σ τ ∩ (fun t => ‖u t‖) ⁻¹' Ici R with hA
    have hAc : IsClosed A := hcu.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hbdd : BddBelow A := ⟨σ, fun s hs => hs.1.1⟩
    have hsA : sInf A ∈ A := hAc.csInf_mem ⟨t₁, ht₁, hge⟩ hbdd
    set s := sInf A with hs
    have hs2 : R ≤ ‖u s‖ := hsA.2
    have hσs : σ ≠ s := fun e => by
      rw [← e, hu0, norm_zero] at hs2; linarith
    have hsub : Icc σ s ⊆ Icc σ τ := Icc_subset_Icc_right hsA.1.2
    have hle : Icc σ s ⊆ Icc σ s ∩ (fun t => ‖u t‖) ⁻¹' Iic R := by
      have h1 : IsClosed (Icc σ s ∩ (fun t => ‖u t‖) ⁻¹' Iic R) := (hcu.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have h2 : Ico σ s ⊆ Icc σ s ∩ (fun t => ‖u t‖) ⁻¹' Iic R := fun r hr => ⟨Ico_subset_Icc_self hr, by
        by_contra h3
        exact absurd (csInf_le hbdd ⟨hsub (Ico_subset_Icc_self hr), show R ≤ ‖u r‖ from (not_le.1 h3).le⟩) (not_le.2 hr.2)⟩
      have h3 := closure_minimal h2 h1
      rwa [closure_Ico hσs] at h3
    have h1 := hap s hsA.1 u hu0 (fun t ht => by
      have h2 := (hu t (hsub ht)).mono hsub
      rwa [retC_of_le hR (hle ht).2] at h2) fun t ht => (hle ht).2
    linarith
  refine ⟨u, hu0, fun t ht => ⟨hlt t ht, ?_⟩⟩
  have := hu t ht
  rwa [retC_of_le hR (hlt t ht).le] at this

/-! ## 3. Bounded Lipschitz fields -/

/-- `f (t, x)` is bounded and Lipschitz in `x` on the ball of radius `R`, uniformly for `t ∈ S`, and continuous in `t`. -/
structure Good (S : Set ℝ) (R : ℝ) (f : ℝ → (ι → ℂ) → ℂ) : Prop where
  bd : ∃ C, 0 ≤ C ∧ ∀ t ∈ S, ∀ x, ‖x‖ ≤ R → ‖f t x‖ ≤ C ∧ ∀ y, ‖y‖ ≤ R → ‖f t x - f t y‖ ≤ C * ‖x - y‖
  cont : ∀ x, ‖x‖ ≤ R → ContinuousOn (fun t => f t x) S

section calculus

variable {S : Set ℝ} {R : ℝ} {f g : ℝ → (ι → ℂ) → ℂ}

theorem Good.time (hS : IsCompact S) {p : ℝ → ℂ} (hp : ContinuousOn p S) : Good S R fun t (_ : ι → ℂ) => p t := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hp
  refine ⟨⟨max C 0, le_max_right _ _, fun t ht x _ => ⟨(hC t ht).trans (le_max_left _ _), fun y _ => ?_⟩⟩, fun _ _ => hp⟩
  rw [sub_self, norm_zero]
  exact mul_nonneg (le_max_right _ _) (norm_nonneg _)

theorem Good.const (c : ℂ) : Good S R fun _ (_ : ι → ℂ) => c :=
  ⟨⟨‖c‖, norm_nonneg _, fun _ _ x _ => ⟨le_rfl, fun y _ => by rw [sub_self, norm_zero]; positivity⟩⟩, fun _ _ => continuousOn_const⟩

theorem Good.coord (i : ι) : Good S R fun _ (x : ι → ℂ) => x i :=
  ⟨⟨max R 1, le_trans zero_le_one (le_max_right _ _), fun _ _ x hx => ⟨((norm_le_pi_norm x i).trans hx).trans (le_max_left _ _), fun y _ =>
    (norm_le_pi_norm (x - y) i).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))⟩⟩, fun _ _ => continuousOn_const⟩

theorem Good.add (hf : Good S R f) (hg : Good S R g) : Good S R fun t x => f t x + g t x := by
  obtain ⟨C, hC, h1⟩ := hf.bd
  obtain ⟨D, hD, h2⟩ := hg.bd
  refine ⟨⟨C + D, by positivity, fun t ht x hx => ⟨(norm_add_le _ _).trans (add_le_add (h1 t ht x hx).1 (h2 t ht x hx).1), fun y hy => ?_⟩⟩, fun x hx =>
      (hf.cont x hx).add (hg.cont x hx)⟩
  rw [add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((h1 t ht x hx).2 y hy) ((h2 t ht x hx).2 y hy))

theorem Good.mul (hf : Good S R f) (hg : Good S R g) : Good S R fun t x => f t x * g t x := by
  obtain ⟨C, hC, h1⟩ := hf.bd
  obtain ⟨D, hD, h2⟩ := hg.bd
  refine ⟨⟨C * D + 2 * (C * D), by positivity, fun t ht x hx => ⟨?_, fun y hy => ?_⟩⟩, fun x hx => (hf.cont x hx).mul (hg.cont x hx)⟩
  · rw [norm_mul]
    have := mul_le_mul (h1 t ht x hx).1 (h2 t ht x hx).1 (norm_nonneg _) hC
    linarith [mul_nonneg hC hD]
  · have e : f t x * g t x - f t y * g t y = f t x * (g t x - g t y) + (f t x - f t y) * g t y := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have h3 := mul_le_mul (h1 t ht x hx).1 ((h2 t ht x hx).2 y hy) (norm_nonneg _) hC
    have h4 := mul_le_mul ((h1 t ht x hx).2 y hy) (h2 t ht y hy).1 (norm_nonneg _) (by positivity)
    have h5 : 0 ≤ C * D * ‖x - y‖ := by positivity
    linarith

theorem Good.neg (hf : Good S R f) : Good S R fun t x => -f t x := by simpa using (Good.const (-1)).mul hf

theorem Good.sub (hf : Good S R f) (hg : Good S R g) : Good S R fun t x => f t x - g t x := by simpa [sub_eq_add_neg] using hf.add hg.neg

theorem Good.sq (hf : Good S R f) : Good S R fun t x => f t x ^ 2 := by simpa [pow_two] using hf.mul hf

theorem Good.conj (hf : Good S R f) : Good S R fun t x => conj (f t x) := by
  obtain ⟨C, hC, h1⟩ := hf.bd
  refine ⟨⟨C, hC, fun t ht x hx => ⟨by rw [Complex.norm_conj]; exact (h1 t ht x hx).1, fun y hy => ?_⟩⟩, fun x hx => Complex.continuous_conj.comp_continuousOn (hf.cont x hx)⟩
  rw [← map_sub, Complex.norm_conj]
  exact (h1 t ht x hx).2 y hy

theorem Good.invIm (hf : Good S R f) {μ : ℝ} (hμ : 0 < μ) (h : ∀ t ∈ S, ∀ x, ‖x‖ ≤ R → μ ≤ (f t x).im) : Good S R fun t x => (((f t x).im : ℝ) : ℂ)⁻¹ := by
  obtain ⟨C, hC, h1⟩ := hf.bd
  refine ⟨⟨μ⁻¹ + μ⁻¹ * μ⁻¹ * C, by positivity, fun t ht x hx => ⟨?_, fun y hy => ?_⟩⟩, fun x hx => ?_⟩
  · have h2 := h t ht x hx
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hμ.le.trans h2)]
    have := inv_anti₀ hμ h2
    have : 0 ≤ μ⁻¹ * μ⁻¹ * C := by positivity
    linarith
  · have h2 := h t ht x hx
    have h3 := h t ht y hy
    have p2 := hμ.trans_le h2
    have p3 := hμ.trans_le h3
    have e : (((f t x).im : ℝ) : ℂ)⁻¹ - (((f t y).im : ℝ) : ℂ)⁻¹ = (((f t x).im⁻¹ * (f t y).im⁻¹ * -(f t x - f t y).im : ℝ) : ℂ) := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.sub_im]
      congr 1
      field_simp
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity)]
    have h4 := (Complex.abs_im_le_norm (f t x - f t y)).trans ((h1 t ht x hx).2 y hy)
    have h5 : (f t x).im⁻¹ * (f t y).im⁻¹ ≤ μ⁻¹ * μ⁻¹ := mul_le_mul (inv_anti₀ hμ h2) (inv_anti₀ hμ h3) (by positivity) (by positivity)
    have h6 := mul_le_mul h5 h4 (abs_nonneg _) (by positivity)
    have h7 : 0 ≤ μ⁻¹ * ‖x - y‖ := by positivity
    linarith
  · refine ContinuousOn.inv₀ (Complex.continuous_ofReal.comp_continuousOn (Complex.continuous_im.comp_continuousOn (hf.cont x hx))) fun t ht => ?_
    exact Complex.ofReal_ne_zero.2 (hμ.trans_le (h t ht x hx)).ne'

/-- A real function that is Lipschitz with the constant `1` on `[1, ∞)`, after a real part that is at least `1`. -/
theorem Good.compRe (hf : Good S R f) {r : ℝ → ℝ} (hr : ∀ c c', 1 ≤ c → 1 ≤ c' → |r c - r c'| ≤ |c - c'|) (h : ∀ t ∈ S, ∀ x, ‖x‖ ≤ R → 1 ≤ (f t x).re) :
    Good S R fun t x => ((r (f t x).re : ℝ) : ℂ) := by
  obtain ⟨C, hC, h1⟩ := hf.bd
  refine ⟨⟨C + 1 + |r 1|, by positivity, fun t ht x hx => ⟨?_, fun y hy => ?_⟩⟩, fun x hx => ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs]
    have h2 := hr _ 1 (h t ht x hx) le_rfl
    have h3 := (Complex.abs_re_le_norm (f t x)).trans (h1 t ht x hx).1
    have h4 : |(f t x).re - 1| ≤ |(f t x).re| + 1 := (abs_sub _ _).trans (by simp)
    have h5 := abs_sub_abs_le_abs_sub (r (f t x).re) (r 1)
    linarith
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h2 := hr _ _ (h t ht x hx) (h t ht y hy)
    rw [← Complex.sub_re] at h2
    have h3 := (Complex.abs_re_le_norm (f t x - f t y)).trans ((h1 t ht x hx).2 y hy)
    have h4 : 0 ≤ (1 + |r 1|) * ‖x - y‖ := by positivity
    linarith
  · have hrc : ContinuousOn r (Ici 1) := (LipschitzOnWith.of_dist_le_mul (K := 1) fun c hc c' hc' => by
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]; exact hr c c' hc hc').continuousOn
    exact Complex.continuous_ofReal.comp_continuousOn (hrc.comp (Complex.continuous_re.comp_continuousOn (hf.cont x hx)) fun t ht => h t ht x hx)

theorem Good.congr (hf : Good S R f) (h : ∀ t ∈ S, ∀ x, ‖x‖ ≤ R → g t x = f t x) : Good S R g := by
  obtain ⟨C, hC, h1⟩ := hf.bd
  refine ⟨⟨C, hC, fun t ht x hx => ⟨by rw [h t ht x hx]; exact (h1 t ht x hx).1, fun y hy => by rw [h t ht x hx, h t ht y hy]; exact (h1 t ht x hx).2 y hy⟩⟩, fun x hx => ?_⟩
  exact (hf.cont x hx).congr fun t ht => h t ht x hx

/-- A field with good components satisfies the hypotheses of `exists_in_ball`. -/
theorem Good.field {F : ℝ → (ι → ℂ) → ι → ℂ} (h : ∀ i, Good S R fun t x => F t x i) :
    ∃ K, 0 ≤ K ∧ (∀ t ∈ S, ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖F t x - F t y‖ ≤ K * ‖x - y‖) ∧ ∀ x, ‖x‖ ≤ R → ContinuousOn (fun t => F t x) S := by
  choose C hC h1 using fun i => (h i).bd
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC i, fun t ht x y hx hy => ?_, fun x hx => continuousOn_pi.2 fun i => (h i).cont x hx⟩
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ => hC i) (norm_nonneg _))).2 fun i => ?_
  exact ((h1 i t ht x hx).2 y hy).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ i)) (norm_nonneg _))

end calculus

end RH.GravityLaw.EinsteinLimit
