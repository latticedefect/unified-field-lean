import Vendor.Whole.Dec23.TransferOperator.KernelChain

/-!
# A strictly positive symmetric kernel has a gap, with no positivity of the operator

`RH.TransferOperator.exists_hasRatio` (`Vendor/Whole/Dec23/TransferOperator/KernelGap.lean`) gives the spectral ratio of a
symmetric kernel `K ≥ c > 0` when its operator is positive, and `hasRatio_of_eigen` (`KernelChain.lean`) turns a bound of the
positive eigenvalues into a ratio, again for a positive operator. For Wilson's weight the operator is positive. For a general
plaquette weight it need not be. Here both are proved without that hypothesis:

* `exists_hasRatio_symm`: a symmetric continuous kernel `K ≥ c > 0` has `HasRatio (kerOp μ K) r` for some `r < 1`. It is
  `exists_hasRatio` applied to the kernel of two steps, whose operator `T²` is positive; the vacuum of `T²` keeps its sign, so
  it is the vacuum of `T`.
* `hasRatio_of_eigen_symm`: the ratio from a bound of `|κ|` over the nonzero eigenvalues `κ` off the vacuum.

Used by name: `comp`, `kerOp_comp`, `kerOp_symm`, `inner_kerOp`, `int_abs_sq_le`, `exists_hasRatio`, `norm_le_of_ratio`,
`exists_eigenbasis`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.HurwitzGauge

open MeasureTheory Filter Topology RH.TransferOperator

universe u

section kernel

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- If `(∫ |u|)² ≤ (∫ u)²`, the form of a positive kernel at `u` is nonnegative. -/
theorem form_nonneg_of_sign {K : C(X × X, ℝ)} (hK0 : ∀ p, 0 ≤ K p) {u : L2 μ}
    (hu : (∫ x, |u x| ∂μ) ^ 2 ≤ (∫ x, u x ∂μ) ^ 2) : 0 ≤ inner ℝ u (kerOp μ K u) := by
  have hiu := integrable_L2 μ u
  have hia : Integrable (fun x => |u x|) μ := hiu.abs
  have hib : ∀ {v w : X → ℝ}, Integrable v μ → Integrable w μ →
      Integrable (fun p : X × X => K p * (v p.1 * w p.2)) (μ.prod μ) := fun hv hw =>
    (hv.mul_prod hw).bdd_mul (c := ‖K‖) K.continuous.aestronglyMeasurable
      (Eventually.of_forall fun p => K.norm_coe_le_norm p)
  rw [inner_kerOp]
  have h1 : ∫ p, (K p * (|u p.1| * |u p.2|) - K p * (u p.1 * u p.2)) ∂(μ.prod μ) ≤
      ∫ p, ‖K‖ * (|u p.1| * |u p.2| - u p.1 * u p.2) ∂(μ.prod μ) := by
    refine integral_mono ((hib hia hia).sub (hib hiu hiu))
      (((hia.mul_prod hia).sub (hiu.mul_prod hiu)).const_mul ‖K‖) fun p => ?_
    simp only
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans (K.norm_coe_le_norm p)) ?_
    rw [← abs_mul]
    exact sub_nonneg.2 (le_abs_self _)
  rw [integral_sub (hib hia hia) (hib hiu hiu), integral_const_mul,
    integral_sub (hia.mul_prod hia) (hiu.mul_prod hiu),
    integral_prod_mul (fun x => |u x|) (fun x => |u x|), integral_prod_mul (fun x => u x) (fun x => u x)] at h1
  have h2 : 0 ≤ ∫ p, K p * (|u p.1| * |u p.2|) ∂(μ.prod μ) :=
    integral_nonneg fun p => mul_nonneg (hK0 p) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have h3 : ‖K‖ * ((∫ x, |u x| ∂μ) * (∫ x, |u x| ∂μ) - (∫ x, u x ∂μ) * ∫ x, u x ∂μ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (by nlinarith)
  linarith

/-- **A symmetric kernel bounded below by a positive constant has a gap**, whatever the sign of its operator. -/
theorem exists_hasRatio_symm [NeZero μ] {K : C(X × X, ℝ)} (hK : ∀ x y, K (x, y) = K (y, x)) {c : ℝ} (hc : 0 < c)
    (hKc : ∀ p, c ≤ K p) : ∃ r, 0 ≤ r ∧ r < 1 ∧ HasRatio (kerOp μ K) r := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  set T := kerOp μ K with hTdef
  have hs : ∀ f g : L2 μ, inner ℝ (T f) g = inner ℝ f (T g) := kerOp_symm μ hK
  have hm : 0 < μ.real Set.univ := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    exact ⟨Measure.measure_univ_pos.2 (NeZero.ne μ), measure_lt_top _ _⟩
  have hK2 : ∀ x y, comp μ K K (x, y) = comp μ K K (y, x) := fun x y => by
    rw [comp_apply, comp_apply]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [hK x z, hK z y, mul_comm]
  have hK2c : ∀ p, c * c * μ.real Set.univ ≤ comp μ K K p := fun p => by
    have h4 : ∫ _z, c * c ∂μ ≤ ∫ z, K (p.1, z) * K (z, p.2) ∂μ := by
      refine integral_mono (integrable_const _) ?_ fun z => mul_le_mul (hKc _) (hKc _) hc.le (hc.le.trans (hKc _))
      exact ((K.continuous.comp (by fun_prop)).mul (K.continuous.comp (by fun_prop))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_const, smul_eq_mul, mul_comm] at h4
    exact h4
  have hTT : ∀ f, kerOp μ (comp μ K K) f = T (T f) := fun f => by rw [kerOp_comp]; rfl
  have hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ (comp μ K K) f) := fun f => by
    rw [hTT, ← hs, real_inner_self_eq_norm_sq]; positivity
  obtain ⟨r, hr0, hr1, lam, Ω, hl, hΩ, hT2, hf⟩ :=
    exists_hasRatio μ hK2 (by positivity : 0 < c * c * μ.real Set.univ) hK2c hpos
  have hΛ : ∀ g : L2 μ, inner ℝ g (kerOp μ (comp μ K K) g) ≤ lam * ‖g‖ ^ 2 := fun g => by
    have h1 := norm_le_of_ratio (kerOp_symm μ hK2) hl hr1.le hΩ hT2 hf g
    calc inner ℝ g (kerOp μ (comp μ K K) g) ≤ ‖g‖ * ‖kerOp μ (comp μ K K) g‖ := real_inner_le_norm _ _
      _ ≤ ‖g‖ * (lam * ‖g‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg g)
      _ = lam * ‖g‖ ^ 2 := by ring
  have hsign := int_abs_sq_le μ (by positivity : 0 < c * c * μ.real Set.univ) hK2c hΛ (u := Ω)
    (by rw [hT2, inner_smul_right, real_inner_self_eq_norm_sq])
  set a := inner ℝ Ω (T Ω) with ha
  have ha0 : 0 ≤ a := form_nonneg_of_sign μ (fun p => hc.le.trans (hKc p)) hsign
  -- the vacuum of two steps is the vacuum of one
  have hTΩ : T Ω = a • Ω := by
    set g := T Ω - a • Ω with hg
    have hgo : inner ℝ Ω g = 0 := by
      rw [hg, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hΩ, ← ha]; ring
    have h1 : kerOp μ (comp μ K K) g = lam • g := by
      have h2 : T (T Ω) = lam • Ω := by rw [← hTT, hT2]
      rw [hTT, hg, map_sub, map_sub, map_smul, map_smul, h2, map_smul]
      module
    have h3 := hf g hgo
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hl] at h3
    have h4 : ‖g‖ = 0 := by
      by_contra hne
      have h5 : 0 < lam * ‖g‖ := mul_pos hl (lt_of_le_of_ne (norm_nonneg g) (Ne.symm hne))
      nlinarith
    exact sub_eq_zero.1 (norm_eq_zero.1 h4)
  have hal : a * a = lam := by
    have h2 : T (T Ω) = lam • Ω := by rw [← hTT, hT2]
    rw [hTΩ, map_smul, hTΩ, smul_smul] at h2
    have h3 := congrArg (fun v => inner ℝ Ω v) h2
    simpa only [inner_smul_right, real_inner_self_eq_norm_sq, hΩ, one_pow, mul_one] using h3
  have hap : 0 < a := lt_of_le_of_ne ha0 fun h => by rw [← h, mul_zero] at hal; exact hl.ne hal
  refine ⟨Real.sqrt r, Real.sqrt_nonneg r, by rw [Real.sqrt_lt' one_pos]; simpa using hr1, a, Ω, hap, hΩ, hTΩ, fun f hfo => ?_⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  have h1 : ‖T f‖ ^ 2 = inner ℝ f (T (T f)) := by rw [← hs, real_inner_self_eq_norm_sq]
  have h2 := hf f hfo
  rw [hTT] at h2
  rw [h1, mul_pow, mul_pow, Real.sq_sqrt hr0]
  calc inner ℝ f (T (T f)) ≤ ‖f‖ * ‖T (T f)‖ := real_inner_le_norm _ _
    _ ≤ ‖f‖ * (r * lam * ‖f‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg f)
    _ = r * a ^ 2 * ‖f‖ ^ 2 := by rw [← hal]; ring

end kernel

section ratio

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

/-- **The ratio from the eigenvalues off the top one, of either sign.** -/
theorem hasRatio_of_eigen_symm {T : H →L[ℝ] H} (hc : IsCompactOperator T) (hs : (T : H →ₗ[ℝ] H).IsSymmetric)
    {lam r₀ r : ℝ} {Ω : H} (hl : 0 < lam) (hr₀ : r₀ < 1) (hr : 0 ≤ r) (hΩ : ‖Ω‖ = 1)
    (hT : T Ω = lam • Ω) (hf : ∀ f, inner ℝ Ω f = 0 → ‖T f‖ ≤ r₀ * lam * ‖f‖)
    (h : ∀ (κ : ℝ) (η : H), κ ≠ 0 → ‖η‖ = 1 → T η = κ • η → inner ℝ Ω η = 0 → |κ| ≤ r * lam) : HasRatio T r := by
  obtain ⟨ι, hι, e, ev, he⟩ := exists_eigenbasis hc hs
  refine ⟨lam, Ω, hl, hΩ, hT, fun f hfo => ?_⟩
  have hei : ∀ i (g : H), inner ℝ (e i) (T g) = ev i * inner ℝ (e i) g := fun i g => by
    have h1 : inner ℝ (T (e i)) g = inner ℝ (e i) (T g) := hs (e i) g
    rw [← h1, he, real_inner_smul_left]
  have hnorm : ∀ g : H, HasSum (fun i => inner ℝ (e i) g ^ 2) (‖g‖ ^ 2) := fun g => by
    have h := e.hasSum_inner_mul_inner g g
    rw [real_inner_self_eq_norm_sq] at h
    refine h.congr_fun fun i => ?_
    rw [real_inner_comm (e i) g]; ring
  have hTn : HasSum (fun i => ev i ^ 2 * inner ℝ (e i) f ^ 2) (‖T f‖ ^ 2) := by
    refine (hnorm (T f)).congr_fun fun i => ?_
    rw [hei]; ring
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg hr hl.le) (norm_nonneg f))
  rw [mul_pow]
  refine hasSum_le (fun i => ?_) hTn ((hnorm f).mul_left _)
  by_cases hi : ev i = lam
  · -- an eigenvector of the top eigenvalue is a multiple of `Ω`
    set a := inner ℝ Ω (e i) with ha
    set g := e i - a • Ω with hg
    have hgo : inner ℝ Ω g = 0 := by
      rw [hg, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hΩ, ← ha]; ring
    have hTg : T g = lam • g := by rw [hg, map_sub, map_smul, he, hT, hi]; module
    have h1 := hf g hgo
    rw [hTg, norm_smul, Real.norm_eq_abs, abs_of_pos hl] at h1
    have h2 : ‖g‖ = 0 := by
      by_contra hne
      have h3 : 0 < lam * ‖g‖ := mul_pos hl (lt_of_le_of_ne (norm_nonneg g) (Ne.symm hne))
      nlinarith
    have h4 : e i = a • Ω := by
      have := norm_eq_zero.1 h2
      rw [hg] at this
      exact sub_eq_zero.1 this
    rw [h4, real_inner_smul_left, hfo]
    simp
  · have ho : inner ℝ Ω (e i) = 0 := by
      have h1 : inner ℝ (T Ω) (e i) = inner ℝ Ω (T (e i)) := hs Ω (e i)
      rw [hT, he, real_inner_smul_left, inner_smul_right] at h1
      have h2 : (lam - ev i) * inner ℝ Ω (e i) = 0 := by linarith
      exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (Ne.symm hi))
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs (ev i)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    by_cases h0 : ev i = 0
    · rw [h0, abs_zero]; exact mul_nonneg hr hl.le
    · exact h (ev i) (e i) h0 (e.orthonormal.1 i) (he i) ho

end ratio

end RH.HurwitzGauge

#print axioms RH.HurwitzGauge.exists_hasRatio_symm
#print axioms RH.HurwitzGauge.hasRatio_of_eigen_symm
