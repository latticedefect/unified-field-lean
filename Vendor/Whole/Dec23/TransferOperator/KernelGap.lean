import Vendor.Whole.Dec23.TransferOperator.KernelTrace
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# A positive kernel has a gap

`K` is a symmetric continuous kernel on a compact space with a finite nonzero measure, `K ≥ c > 0`, and its operator is
positive (`0 ≤ ⟪f, T f⟫`).

* `HasRatio T r`: there are `λ > 0` and a unit vector `Ω` with `T Ω = λ Ω` and `‖T f‖ ≤ r λ ‖f‖` for every `f ⊥ Ω`.
* `exists_hasRatio`: such a kernel has `HasRatio (kerOp μ K) r` for some `0 ≤ r < 1`. The top eigenvalue is simple:
  a top eigenvector keeps its sign (`int_abs_sq_le`), and two orthogonal ones would have a combination of integral zero.
* `exp_form_nonneg`: `∫∫ exp(∑_j φ_j(x) φ_j(y)) f(x) f(y) ≥ 0`.

Why it is here: at every fixed side of the lattice the transfer operator has a gap by this theorem, so the content of
the lattice mass gap is one ratio `r < 1` for every side.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.TransferOperator

open MeasureTheory Filter Topology

/-- **The spectral ratio**: a positive eigenvalue `λ` with a unit eigenvector `Ω`, and `‖T f‖ ≤ r λ ‖f‖` off `Ω`. -/
def HasRatio {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : H →L[ℝ] H) (r : ℝ) : Prop :=
  ∃ (lam : ℝ) (Ω : H), 0 < lam ∧ ‖Ω‖ = 1 ∧ T Ω = lam • Ω ∧ ∀ f, inner ℝ Ω f = 0 → ‖T f‖ ≤ r * lam * ‖f‖

theorem HasRatio.mono {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H →L[ℝ] H} {r r' : ℝ}
    (h : HasRatio T r) (hr : r ≤ r') : HasRatio T r' := by
  obtain ⟨lam, Ω, hl, hΩ, hT, hf⟩ := h
  exact ⟨lam, Ω, hl, hΩ, hT, fun f h0 => (hf f h0).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hl.le) (norm_nonneg f))⟩

section gap

universe u

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- A vector on which the form of `T` reaches its bound `Λ` keeps its sign: `(∫ |u|)² ≤ (∫ u)²`. -/
theorem int_abs_sq_le {K : C(X × X, ℝ)} {c Λ : ℝ} (hc : 0 < c) (hKc : ∀ p, c ≤ K p)
    (hΛ : ∀ g : L2 μ, inner ℝ g (kerOp μ K g) ≤ Λ * ‖g‖ ^ 2) {u : L2 μ}
    (hu : inner ℝ u (kerOp μ K u) = Λ * ‖u‖ ^ 2) : (∫ x, |u x| ∂μ) ^ 2 ≤ (∫ x, u x ∂μ) ^ 2 := by
  have hab : (|u| : L2 μ) =ᵐ[μ] fun x => |u x| := Lp.coeFn_abs u
  have hiu := integrable_L2 μ u
  have hia : Integrable (fun x => |u x|) μ := hiu.abs
  have h1 : inner ℝ (|u| : L2 μ) (kerOp μ K |u|) = ∫ p, K p * (|u p.1| * |u p.2|) ∂(μ.prod μ) := by
    rw [inner_kerOp]
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hab,
      Measure.quasiMeasurePreserving_snd.ae_eq_comp hab] with p h1 h2
    simp only [Function.comp_apply] at h1 h2
    rw [h1, h2]
  have h2 : inner ℝ (|u| : L2 μ) (kerOp μ K |u|) ≤ inner ℝ u (kerOp μ K u) := by
    rw [hu]
    have h := hΛ |u|
    rwa [norm_abs_eq_norm] at h
  rw [h1, inner_kerOp] at h2
  have hib : ∀ {v w : X → ℝ}, Integrable v μ → Integrable w μ →
      Integrable (fun p : X × X => K p * (v p.1 * w p.2)) (μ.prod μ) := fun hv hw =>
    (hv.mul_prod hw).bdd_mul (c := ‖K‖) K.continuous.aestronglyMeasurable
      (Eventually.of_forall fun p => K.norm_coe_le_norm p)
  have h3 : ∫ p, c * (|u p.1| * |u p.2| - u p.1 * u p.2) ∂(μ.prod μ) ≤
      ∫ p, (K p * (|u p.1| * |u p.2|) - K p * (u p.1 * u p.2)) ∂(μ.prod μ) := by
    refine integral_mono (((hia.mul_prod hia).sub (hiu.mul_prod hiu)).const_mul c)
      ((hib hia hia).sub (hib hiu hiu)) fun p => ?_
    simp only
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_right (hKc p) ?_
    rw [← abs_mul]
    exact sub_nonneg.2 (le_abs_self _)
  rw [integral_sub (hib hia hia) (hib hiu hiu), integral_const_mul,
    integral_sub (hia.mul_prod hia) (hiu.mul_prod hiu),
    integral_prod_mul (fun x => |u x|) (fun x => |u x|), integral_prod_mul (fun x => u x) (fun x => u x)] at h3
  have h4 : c * ((∫ x, |u x| ∂μ) * (∫ x, |u x| ∂μ) - (∫ x, u x ∂μ) * ∫ x, u x ∂μ) ≤ 0 := by linarith
  nlinarith [pos_of_mul_neg_left (a := c) (b := (∫ x, |u x| ∂μ) * (∫ x, |u x| ∂μ) - (∫ x, u x ∂μ) * ∫ x, u x ∂μ),
    nonpos_of_mul_nonpos_right h4 hc]

/-- **A symmetric kernel bounded below by a positive constant, with a positive operator, has a gap.** -/
theorem exists_hasRatio [NeZero μ] {K : C(X × X, ℝ)} (hK : ∀ x y, K (x, y) = K (y, x)) {c : ℝ} (hc : 0 < c)
    (hKc : ∀ p, c ≤ K p) (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f)) :
    ∃ r, 0 ≤ r ∧ r < 1 ∧ HasRatio (kerOp μ K) r := by
  obtain ⟨ι, hι, e, lam, he, hs⟩ := hasSum_eigenvalues μ hK
  set T := kerOp μ K with hT
  have hsymm : ∀ f g : L2 μ, inner ℝ (T f) g = inner ℝ f (T g) := kerOp_symm μ hK
  have hei : ∀ i (g : L2 μ), inner ℝ (e i) (T g) = lam i * inner ℝ (e i) g := fun i g => by
    rw [← hsymm, he, real_inner_smul_left]
  have hnn : ∀ i, 0 ≤ lam i := fun i => by
    have h := hpos (e i)
    rw [hei, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
    simpa using h
  have hform : ∀ g : L2 μ, HasSum (fun i => lam i * inner ℝ (e i) g ^ 2) (inner ℝ g (T g)) := fun g => by
    refine (e.hasSum_inner_mul_inner g (T g)).congr_fun fun i => ?_
    rw [hei, real_inner_comm (e i) g]; ring
  have hnorm : ∀ g : L2 μ, HasSum (fun i => inner ℝ (e i) g ^ 2) (‖g‖ ^ 2) := fun g => by
    have h := e.hasSum_inner_mul_inner g g
    rw [real_inner_self_eq_norm_sq] at h
    refine h.congr_fun fun i => ?_
    rw [real_inner_comm (e i) g]; ring
  have hTnorm : ∀ g : L2 μ, HasSum (fun i => lam i ^ 2 * inner ℝ (e i) g ^ 2) (‖T g‖ ^ 2) := fun g => by
    refine (hnorm (T g)).congr_fun fun i => ?_
    rw [hei]; ring
  have hfin : ∀ a : ℝ, 0 < a → {i | a ≤ lam i}.Finite := fun a ha => by
    have h := (hs 0).summable.tendsto_cofinite_zero.eventually (gt_mem_nhds (show (0 : ℝ) < a ^ 2 by positivity))
    refine (Filter.eventually_cofinite.1 h).subset fun i hi => ?_
    simp only [Set.mem_ofPred_eq, not_lt] at hi ⊢
    exact pow_le_pow_left₀ ha.le hi 2
  -- some eigenvalue is positive
  obtain ⟨j, hj⟩ : ∃ j, 0 < lam j := by
    by_contra hcon
    push Not at hcon
    have h0 : ∀ i, lam i = 0 := fun i => le_antisymm (hcon i) (hnn i)
    have h1 := hs 0
    simp only [h0] at h1
    have h2 : cyclic μ K (0 + 2) = 0 := h1.unique (by simp)
    rw [show cyclic μ K (0 + 2) = _ from cyclic_eq_iter μ K 1] at h2
    have h3 : ∀ x, c * c * μ.real Set.univ ≤ iter μ K 1 (x, x) := fun x => by
      show _ ≤ ∫ z, K (x, z) * K (z, x) ∂μ
      have h4 : ∫ _z, c * c ∂μ ≤ ∫ z, K (x, z) * K (z, x) ∂μ := by
        refine integral_mono (integrable_const _) ?_ fun z => mul_le_mul (hKc _) (hKc _) hc.le (hc.le.trans (hKc _))
        exact ((K.continuous.comp (by fun_prop)).mul (K.continuous.comp (by fun_prop))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_const, smul_eq_mul, mul_comm] at h4
      exact h4
    have hm : 0 < μ.real Set.univ := by
      rw [measureReal_def, ENNReal.toReal_pos_iff]
      exact ⟨Measure.measure_univ_pos.2 (NeZero.ne μ), measure_lt_top _ _⟩
    have h5 : ∫ _x, c * c * μ.real Set.univ ∂μ ≤ ∫ x, iter μ K 1 (x, x) ∂μ :=
      integral_mono (integrable_const _) (((iter μ K 1).continuous.comp (by fun_prop)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) h3
    rw [h2, integral_const, smul_eq_mul] at h5
    have : 0 < μ.real Set.univ * (c * c * μ.real Set.univ) := by positivity
    linarith
  -- the top eigenvalue is reached
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, ∀ i, lam i ≤ lam i₀ := by
    obtain ⟨i₀, hm, hmax⟩ := Finset.exists_max_image (hfin (lam j) hj).toFinset lam ⟨j, by simp⟩
    refine ⟨i₀, fun i => ?_⟩
    by_cases h : lam j ≤ lam i
    · exact hmax i (by simpa using h)
    · have : lam j ≤ lam i₀ := by simpa using hm
      linarith
  have h0 : 0 < lam i₀ := hj.trans_le (hi₀ j)
  have hΛ : ∀ g : L2 μ, inner ℝ g (T g) ≤ lam i₀ * ‖g‖ ^ 2 := fun g =>
    hasSum_le (fun i => mul_le_mul_of_nonneg_right (hi₀ i) (sq_nonneg _)) (hform g) ((hnorm g).mul_left _)
  -- a top eigenvector of integral zero vanishes
  have hvan : ∀ w : L2 μ, T w = lam i₀ • w → ∫ x, w x ∂μ = 0 → w = 0 := fun w hw hz => by
    have h1 := int_abs_sq_le μ hc hKc hΛ (u := w) (by rw [← hT, hw, inner_smul_right, real_inner_self_eq_norm_sq])
    rw [hz] at h1
    have h2 : ∫ x, |w x| ∂μ = 0 := by nlinarith [sq_nonneg (∫ x, |w x| ∂μ)]
    have h3 := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg (w x)) (integrable_L2 μ w).abs).1 h2
    apply Lp.ext
    filter_upwards [h3, Lp.coeFn_zero ℝ 2 μ] with x hx hx0
    rw [hx0]
    simpa using hx
  -- the top eigenvalue is simple
  have hsimple : ∀ i, i ≠ i₀ → lam i < lam i₀ := fun i hi => by
    refine lt_of_le_of_ne (hi₀ i) fun heq => ?_
    have hne : ∀ k, e k ≠ 0 := fun k h => by
      have := e.orthonormal.1 k
      rw [h, norm_zero] at this
      exact zero_ne_one this
    have hint : ∀ a b : ℝ, ∫ x, (a • e i - b • e i₀ : L2 μ) x ∂μ = a * ∫ x, e i x ∂μ - b * ∫ x, e i₀ x ∂μ := fun a b => by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_sub ((integrable_L2 μ (e i)).const_mul a) ((integrable_L2 μ (e i₀)).const_mul b)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (a • e i) (b • e i₀), Lp.coeFn_smul a (e i), Lp.coeFn_smul b (e i₀)] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
      simp
    have hw := hvan ((∫ x, e i₀ x ∂μ) • e i - (∫ x, e i x ∂μ) • e i₀)
      (by rw [map_sub, map_smul, map_smul, he, he, heq]; module)
      (by rw [hint]; ring)
    have hz : ∫ x, e i₀ x ∂μ = 0 := by
      have h1 := congrArg (fun v => inner ℝ (e i) v) hw
      simp only [inner_sub_right, inner_smul_right, inner_zero_right] at h1
      rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, e.orthonormal.2 hi] at h1
      simpa using h1
    exact hne i₀ (hvan _ (he i₀) hz)
  -- the rest of the spectrum is below one number `m < λ`
  obtain ⟨m, hm0, hm1, hm⟩ : ∃ m, 0 ≤ m ∧ m < lam i₀ ∧ ∀ i, i ≠ i₀ → lam i ≤ m := by
    classical
    set F := (hfin (lam i₀ / 2) (by positivity)).toFinset.erase i₀ with hF
    set G := insert (lam i₀ / 2) (F.image lam) with hG
    have hGn : G.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
    have hhalf : lam i₀ / 2 ≤ G.max' hGn := G.le_max' _ (Finset.mem_insert_self _ _)
    refine ⟨G.max' hGn, le_trans (by positivity) hhalf, ?_, fun i hi => ?_⟩
    · rw [Finset.max'_lt_iff]
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · linarith
      · obtain ⟨i, hiF, rfl⟩ := Finset.mem_image.1 hy
        exact hsimple i (Finset.ne_of_mem_erase hiF)
    · by_cases h : lam i₀ / 2 ≤ lam i
      · refine G.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem lam ?_))
        rw [hF, Finset.mem_erase]
        exact ⟨hi, by simpa using h⟩
      · exact (not_le.1 h).le.trans hhalf
  refine ⟨m / lam i₀, div_nonneg hm0 h0.le, (div_lt_one h0).2 hm1, lam i₀, e i₀, h0, e.orthonormal.1 i₀, he i₀,
    fun f hf => ?_⟩
  rw [div_mul_cancel₀ _ h0.ne']
  refine le_of_sq_le_sq ?_ (mul_nonneg hm0 (norm_nonneg f))
  rw [mul_pow]
  refine hasSum_le (fun i => ?_) (hTnorm f) ((hnorm f).mul_left _)
  by_cases hi : i = i₀
  · rw [hi, hf]; simp
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hnn i) (hm i hi) 2) (sq_nonneg _)

end gap

/-! ## An exponential of a Gram kernel is positive -/

/-- **The exponential of a Gram kernel is a positive form**: `0 ≤ ∫∫ exp(∑_j φ_j(x) φ_j(y)) f(x) f(y)`. -/
theorem exp_form_nonneg {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν] {J : Type*} [Fintype J]
    (φ : J → Y → ℝ) (hφ : ∀ j, Measurable (φ j)) {C : ℝ} (hC : ∀ j y, |φ j y| ≤ C) {f : Y → ℝ} (hf : Integrable f ν) :
    0 ≤ ∫ p, Real.exp (∑ j, φ j p.1 * φ j p.2) * (f p.1 * f p.2) ∂(ν.prod ν) := by
  classical
  set s : Y × Y → ℝ := fun p => ∑ j, φ j p.1 * φ j p.2 with hs
  set D : ℝ := Fintype.card J * (C * C) with hD
  have hsm : Measurable s := Finset.measurable_fun_sum _ fun j _ =>
    ((hφ j).comp measurable_fst).mul ((hφ j).comp measurable_snd)
  have hsD : ∀ p, |s p| ≤ D := fun p => by
    calc |s p| ≤ ∑ j, |φ j p.1 * φ j p.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : J, C * C := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (hC j _) (hC j _) (abs_nonneg _) ((abs_nonneg _).trans (hC j p.1))
      _ = D := by simp [hD]
  have hff : Integrable (fun p : Y × Y => f p.1 * f p.2) (ν.prod ν) := hf.mul_prod hf
  have hterm : ∀ n : ℕ, 0 ≤ ∫ p, s p ^ n / (n.factorial : ℝ) * (f p.1 * f p.2) ∂(ν.prod ν) := fun n => by
    have hexp : ∀ p : Y × Y, s p ^ n / (n.factorial : ℝ) * (f p.1 * f p.2) =
        (n.factorial : ℝ)⁻¹ * ∑ a : Fin n → J, ((∏ i, φ (a i) p.1) * f p.1) * ((∏ i, φ (a i) p.2) * f p.2) := fun p => by
      rw [hs]
      simp only
      rw [Finset.sum_pow', Fintype.piFinset_univ, div_eq_inv_mul, mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.prod_mul_distrib]; ring
    have hint : ∀ a : Fin n → J, Integrable (fun y => (∏ i, φ (a i) y) * f y) ν := fun a => by
      refine hf.bdd_mul (c := C ^ n) (Finset.measurable_fun_prod _ fun i _ => hφ (a i)).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact (Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => hC (a i) y).trans (by simp)
    simp only [hexp]
    rw [integral_const_mul, integral_finsetSum _ fun a _ => (hint a).mul_prod (hint a)]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => ?_)
    rw [integral_prod_mul (fun y => (∏ i, φ (a i) y) * f y) (fun y => (∏ i, φ (a i) y) * f y)]
    exact mul_self_nonneg _
  have hsum : HasSum (fun n : ℕ => ∫ p, s p ^ n / (n.factorial : ℝ) * (f p.1 * f p.2) ∂(ν.prod ν))
      (∫ p, Real.exp (s p) * (f p.1 * f p.2) ∂(ν.prod ν)) := by
    have hE : ∀ x : ℝ, HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := fun x => by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
    refine hasSum_integral_of_dominated_convergence (fun n p => D ^ n / (n.factorial : ℝ) * ‖f p.1 * f p.2‖) ?_ ?_ ?_ ?_ ?_
    · exact fun n => ((hsm.pow_const n).div_const _).aestronglyMeasurable.mul hff.aestronglyMeasurable
    · refine fun n => Eventually.of_forall fun p => ?_
      rw [norm_mul, norm_div, norm_pow, Real.norm_eq_abs, Real.norm_natCast]
      gcongr
      exact hsD p
    · exact Eventually.of_forall fun p => ((hE D).mul_right _).summable
    · simp only [fun p : Y × Y => ((hE D).mul_right ‖f p.1 * f p.2‖).tsum_eq]
      exact hff.norm.const_mul _
    · exact Eventually.of_forall fun p => (hE (s p)).mul_right _
  exact hsum.nonneg hterm

end RH.TransferOperator
