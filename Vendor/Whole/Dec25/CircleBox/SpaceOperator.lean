import Vendor.Whole.Dec25.CircleBox.SpaceLoopSpace

/-!
# The transfer operator along the circle of tables

* `finite_space`: **at a finite step, both readings, no hypothesis**: `Zst T ε t n N`, the trace of the `2^n`-th power of one operator on
  the `N` tables (`finite_trace`), is also `∑ a_i^N` for one list of real numbers and every `N ≥ 2`: the eigenvalues of the operator on the
  loops of one table with the kernel `e^{-(t/2^n) ε ∑ d(ω_i, ω'_i)²}`, `stepW`.
* `stepW_cauchy`: on the space of closed paths these kernels are a Cauchy sequence in `L²` of pairs of paths. The integral of the square of
  the difference is a combination of `Zst` (two tables) and the mixed integral `Mst`.
* `spaceSpectral`: **`SpaceSpectral T ε` for every `ε ≥ 0`, with nothing assumed, from `N = 2` on**: at each inverse temperature `t` there
  is one list of real numbers `a_i` with `∑ a_i^N = Tr e^{-t H_N}` for every circle of `N ≥ 2` tables. The `a_i` are the eigenvalues of the
  symmetric Hilbert–Schmidt operator on closed paths whose kernel is the limit of the `stepW` along a subsequence. (On paper that limit is
  `e^{-ε ∫_0^t d(ω, ω')²}`; the integral along a path is not defined here and this identification is not proved or used.)

The consequences are in `SpaceGap.lean`. The definition of `SpaceSpectral` is that of `CircleTrace.lean`, unchanged.

Used by name: `Zst_tendsto`, `Mst_lower` (`SpaceStep.lean`), `exists_path`, `array_int` (`SpaceLoopSpace.lean`), `exists_eigen_ncyc`
(`SpaceLoops.lean`). New: the limit and the theorem.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.CircleBox

open RH.GravityLaw.ManyPoints MeasureTheory Filter Set Function UpperHalfPlane RH.BilliardBound

open scoped Topology ENNReal ComplexConjugate InnerProductSpace Real

/-! ## 1. The kernel of one step -/

/-- The weight between the loops of two neighbouring tables, the coupling read at every second time. -/
def stepW (ε t : ℝ) (n : ℕ) (x y : Lev (n + 1) → ℍ) : ℝ≥0∞ :=
  ∏ i : Lev n, ENNReal.ofReal (Real.exp (-(t / 2 ^ n * ε * dist (x (i, true)) (y (i, true)) ^ 2)))

theorem stepW_symm (ε t : ℝ) (n : ℕ) (x y : Lev (n + 1) → ℍ) : stepW ε t n x y = stepW ε t n y x :=
  Finset.prod_congr rfl fun i _ => by rw [dist_comm]

theorem stepW_le_one {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) (n : ℕ) (x y : Lev (n + 1) → ℍ) : stepW ε t n x y ≤ 1 :=
  Finset.prod_le_one' fun i _ => ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))

theorem measurable_stepW (ε t : ℝ) (n : ℕ) : Measurable (uncurry (stepW ε t n)) := by
  refine Finset.measurable_fun_prod _ fun i _ => ENNReal.measurable_ofReal.comp ?_
  have h1 : Measurable fun p : (Lev (n + 1) → ℍ) × (Lev (n + 1) → ℍ) => dist (p.1 (i, true)) (p.2 (i, true)) :=
    ((measurable_pi_apply (X := fun _ : Lev (n + 1) => ℍ) (i, true)).comp measurable_fst).dist
      ((measurable_pi_apply (X := fun _ : Lev (n + 1) => ℍ) (i, true)).comp measurable_snd)
  exact Real.measurable_exp.comp ((h1.pow_const 2).const_mul _).neg

/-- Around the circle the weights multiply to the coupling of the `N` tables. -/
theorem prod_stepW (ε t : ℝ) (n N : ℕ) (x : Fin N → Lev (n + 1) → ℍ) :
    ∏ j, stepW ε t n (x j) (x (finRotate N j)) = ∏ i : Lev n, ENNReal.ofReal (wt (t / 2 ^ n * ε) fun j => x j (i, true)) := by
  unfold stepW
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum]
  congr 2
  unfold coupling gap
  rw [Finset.mul_sum, Finset.sum_neg_distrib]

variable {κ : Type*} (T : WaveSystem κ) {ε t : ℝ}

/-- **The cycles of the step kernel are the partition functions with the time cut into steps.** -/
theorem ncyc_path (ht : 0 < t) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {n : ℕ} {p : Ω → Lev (n + 1) → ℍ}
    (hp : MeasurePreserving p μ (loopM T t (n + 1))) (N : ℕ) [NeZero N] :
    ncyc μ N (fun ω ω' => stepW ε t n (p ω) (p ω')) = Zst T ε t n N := by
  have hs : 0 < t / 2 ^ (n + 1) := by positivity
  have hΦ : Measurable fun x : Fin N → Lev (n + 1) → ℍ => ∏ j, stepW ε t n (x j) (x (finRotate N j)) :=
    Finset.measurable_fun_prod _ fun j _ => meas_pair (measurable_stepW ε t n) _ _
  have hK := (tkN_hasK T N hs).meas
  have hKw : Measurable (uncurry (wk (t / 2 ^ n * ε) (tkN T N (t / 2 ^ (n + 1))))) := ((measurable_ofReal_wt _).comp measurable_fst).mul hK
  refine (array_int T ht hp N hΦ).trans ?_
  have h1 := fold (muN N) (lsucc n) (F := fun _ => 1) measurable_const hK hKw
  refine Eq.trans ?_ (h1.trans (lintegral_congr fun ω => one_mul _))
  refine lintegral_congr fun z => ?_
  rw [prod_stepW, one_mul]
  have h2 := prod_lev_succ n fun i => tkN T N (t / 2 ^ (n + 1)) (z i) (z (lsucc (n + 1) i))
  refine (congrArg _ h2).trans ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => mul_left_comm _ _ _

theorem separable_L2 {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω] (μ : Measure Ω) [IsFiniteMeasure μ] :
    TopologicalSpace.SeparableSpace (Lp ℂ 2 μ) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  infer_instance

theorem hsq_le_one {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {K : Ω → Ω → ℝ≥0∞} (h : ∀ x y, K x y ≤ 1) :
    hsq μ K ≠ ∞ := by
  refine ne_top_of_le_ne_top (b := μ univ * μ univ) (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) ?_
  calc hsq μ K ≤ ∫⁻ _, ∫⁻ _, 1 ∂μ ∂μ := lintegral_mono fun x => lintegral_mono fun y => pow_le_one' (h x y) 2
    _ = _ := by simp

/-- **At a finite step the partition function is, in the number of tables, a sum of powers of real numbers.** -/
theorem finite_space (hε : 0 ≤ ε) (ht : 0 < t) (n : ℕ) : ∃ (ι : Type) (a : ι → ℝ), ∀ N, 2 ≤ N →
    HasSum (fun i => a i ^ N) (Zst T ε t n N).toReal := by
  have hfin := loopM_finite T ht n
  have := separable_L2 (loopM T t (n + 1))
  obtain ⟨ι, a, ha⟩ := exists_eigen_ncyc (ν := loopM T t (n + 1)) (measurable_stepW ε t n) (stepW_symm ε t n)
    (hsq_le_one _ (stepW_le_one hε ht n))
  refine ⟨ι, a, fun N hN => ?_⟩
  have : NeZero N := ⟨by omega⟩
  have h1 := ncyc_path T (ε := ε) ht (MeasurePreserving.id (loopM T t (n + 1))) N
  rw [← h1]
  exact ha N hN

/-! ## 2. The kernels on the space of closed paths -/

theorem coupling_two (z : Fin 2 → ℍ) : coupling z = 2 * dist (z 0) (z 1) ^ 2 := by
  unfold coupling gap
  rw [Fin.sum_univ_two]
  have h0 : finRotate 2 0 = 1 := by decide
  have h1 : finRotate 2 1 = 0 := by decide
  rw [h0, h1, dist_comm (z 1)]
  ring

section path

variable {μ : Measure (∀ n : ℕ, Lev (n + 1) → ℍ)} [IsFiniteMeasure μ]
  (hp : ∀ n, MeasurePreserving (fun x : ∀ n : ℕ, Lev (n + 1) → ℍ => x n) μ (loopM T t (n + 1)))
  (hr : ∀ᵐ x ∂μ, ∀ n (i : Lev (n + 1)), x (n + 1) (i, false) = x n i)

/-- The coarse points of a path among its fine points. -/
theorem path_emb {x : ∀ n : ℕ, Lev (n + 1) → ℍ} (hx : ∀ n (i : Lev (n + 1)), x (n + 1) (i, false) = x n i) (n r : ℕ)
    (i : Lev (n + 1)) : x (n + 1 + r) (emb (n + 1) (r + 1) i) = x n i := by
  induction r with
  | zero => exact hx n i
  | succ r ih => exact (hx (n + 1 + r) (emb (n + 1) (r + 1) i)).trans ih

include hp hr in
/-- The pairing of the step kernels of two levels is the mixed integral. -/
theorem pair_eq (ht : 0 < t) (n r : ℕ) : ∫⁻ ω : Fin 2 → ∀ n : ℕ, Lev (n + 1) → ℍ,
    stepW ε t (n + 1 + r) (ω 0 (n + 1 + r)) (ω 1 (n + 1 + r)) * stepW ε t n (ω 0 n) (ω 1 n) ∂Measure.pi (fun _ => μ) = Mst T ε t n r := by
  let res : (Lev (n + 1 + r + 1) → ℍ) → Lev (n + 1) → ℍ := fun x i => x (emb (n + 1) (r + 1) i)
  have hres : Measurable res := measurable_pi_lambda _ fun i => measurable_pi_apply (X := fun _ : Lev (n + 1 + r + 1) => ℍ) _
  let Φ : (Fin 2 → Lev (n + 1 + r + 1) → ℍ) → ℝ≥0∞ := fun x => stepW ε t (n + 1 + r) (x 0) (x 1) * stepW ε t n (res (x 0)) (res (x 1))
  have hΦ : Measurable Φ := (meas_pair (measurable_stepW ε t (n + 1 + r)) 0 1).mul
    ((measurable_stepW ε t n).comp (g := uncurry (stepW ε t n)) (f := fun x : Fin 2 → Lev (n + 1 + r + 1) → ℍ => (res (x 0), res (x 1)))
      ((hres.comp (measurable_pi_apply 0)).prodMk (hres.comp (measurable_pi_apply 1))))
  have h1 := array_int T ht (hp (n + 1 + r)) 2 hΦ
  have hae : ∀ j : Fin 2, ∀ᵐ ω ∂Measure.pi (fun _ : Fin 2 => μ), ω j n = res (ω j (n + 1 + r)) := fun j => by
    refine (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin 2 => μ) j).ae (p := fun x => x n = res (x (n + 1 + r))) ?_
    filter_upwards [hr] with x hx
    exact funext fun i => (path_emb hx n r i).symm
  have h2 : ∫⁻ ω : Fin 2 → ∀ n : ℕ, Lev (n + 1) → ℍ, stepW ε t (n + 1 + r) (ω 0 (n + 1 + r)) (ω 1 (n + 1 + r)) *
      stepW ε t n (ω 0 n) (ω 1 n) ∂Measure.pi (fun _ => μ) = ∫⁻ ω, Φ (fun j => ω j (n + 1 + r)) ∂Measure.pi (fun _ : Fin 2 => μ) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae 0, hae 1] with ω a b
    rw [a, b]
  refine h2.trans (h1.trans (lintegral_congr fun z => ?_))
  have hw : ∀ (m : ℕ) (x y : Lev (m + 1) → ℍ), stepW ε t m x y =
      ∏ i : Lev m, ENNReal.ofReal (wt (t / 2 ^ m * (ε / 2)) (![x (i, true), y (i, true)])) := fun m x y => by
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold wt
    rw [coupling_two]
    congr 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hz : ∀ v : Fin 2 → ℍ, ![v 0, v 1] = v := fun v => by
    funext j; fin_cases j <;> rfl
  show stepW ε t (n + 1 + r) (fun i => z i 0) (fun i => z i 1) * stepW ε t n (res fun i => z i 0) (res fun i => z i 1) * _ = _
  rw [hw, hw, mul_comm (∏ i : Lev (n + 1 + r), _)]
  simp only [res, hz]

variable (ε t) in
/-- The step kernel on pairs of paths, as a real function. -/
def gW (n : ℕ) (ω : Fin 2 → ∀ n : ℕ, Lev (n + 1) → ℍ) : ℝ := (stepW ε t n (ω 0 n) (ω 1 n)).toReal

theorem measurable_stepP (n : ℕ) : Measurable (uncurry fun x y : ∀ n : ℕ, Lev (n + 1) → ℍ => stepW ε t n (x n) (y n)) :=
  (measurable_stepW ε t n).comp (g := uncurry (stepW ε t n)) (f := fun p : (∀ n : ℕ, Lev (n + 1) → ℍ) × (∀ n : ℕ, Lev (n + 1) → ℍ) =>
    (p.1 n, p.2 n)) (((measurable_pi_apply n).comp measurable_fst).prodMk ((measurable_pi_apply n).comp measurable_snd))

theorem measurable_gW (n : ℕ) : Measurable (gW ε t n) := (meas_pair (measurable_stepP n) 0 1).ennreal_toReal

theorem gW_mem (hε : 0 ≤ ε) (ht : 0 < t) (n : ℕ) (ω : Fin 2 → ∀ n : ℕ, Lev (n + 1) → ℍ) : 0 ≤ gW ε t n ω ∧ gW ε t n ω ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using stepW_le_one hε ht n _ _)⟩

theorem memLp_gW (hε : 0 ≤ ε) (ht : 0 < t) (n : ℕ) : MemLp (gW ε t n) 2 (Measure.pi fun _ : Fin 2 => μ) :=
  MemLp.of_bound (measurable_gW n).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (gW_mem hε ht n ω).1]; exact (gW_mem hε ht n ω).2)

theorem integral_gW_mul (hε : 0 ≤ ε) (ht : 0 < t) (m n : ℕ) : ∫ ω, gW ε t m ω * gW ε t n ω ∂Measure.pi (fun _ : Fin 2 => μ) =
    (∫⁻ ω : Fin 2 → ∀ n : ℕ, Lev (n + 1) → ℍ, stepW ε t m (ω 0 m) (ω 1 m) * stepW ε t n (ω 0 n) (ω 1 n) ∂Measure.pi fun _ => μ).toReal := by
  have hm : Measurable fun ω : Fin 2 → ∀ n : ℕ, Lev (n + 1) → ℍ => stepW ε t m (ω 0 m) (ω 1 m) * stepW ε t n (ω 0 n) (ω 1 n) :=
    (meas_pair (measurable_stepP m) 0 1).mul (meas_pair (measurable_stepP n) 0 1)
  rw [← integral_toReal hm.aemeasurable (ae_of_all _ fun ω =>
    (mul_le_one' (stepW_le_one hε ht m _ _) (stepW_le_one hε ht n _ _)).trans_lt ENNReal.one_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun ω => (ENNReal.toReal_mul).symm)

include hp in
theorem integral_gW_sq (hε : 0 ≤ ε) (ht : 0 < t) (n : ℕ) :
    ∫ ω, gW ε t n ω * gW ε t n ω ∂Measure.pi (fun _ : Fin 2 => μ) = (Zst T ε t n 2).toReal := by
  rw [integral_gW_mul hε ht, ← ncyc_path T (ε := ε) ht (hp n) 2]
  congr 1
  refine lintegral_congr fun ω => ?_
  rw [Fin.prod_univ_two]
  have h0 : finRotate 2 0 = 1 := by decide
  have h1 : finRotate 2 1 = 0 := by decide
  rw [h0, h1]
  exact congrArg (stepW ε t n (ω 0 n) (ω 1 n) * ·) (stepW_symm ε t n _ _)

include hp hr in
/-- **The step kernels are a Cauchy sequence** in `L²` of the pairs of closed paths. -/
theorem stepW_cauchy (hε : 0 ≤ ε) (ht : 0 < t) :
    CauchySeq fun n => ((memLp_gW (μ := μ) hε ht n).toLp (gW ε t n) : Lp ℝ 2 (Measure.pi fun _ : Fin 2 => μ)) := by
  refine Metric.cauchySeq_iff'.2 fun δ hδ => ?_
  have hη : 0 < δ ^ 2 / 8 := by positivity
  obtain ⟨n₁, h1⟩ := Zst_upper T 2 hε ht hη
  obtain ⟨n₂, h2⟩ := Mst_lower T hε ht hη
  refine ⟨max n₁ n₂, fun m hm => ?_⟩
  set n := max n₁ n₂ with hn
  rcases hm.eq_or_lt with h | h
  · rw [h, dist_self]; exact hδ
  obtain ⟨r, rfl⟩ : ∃ r, m = n + 1 + r := ⟨m - (n + 1), by omega⟩
  have a1 := (h1 (n + 1 + r) (by omega)).2
  have a2 := (h1 n (le_max_left _ _)).2
  have a3 := (h2 n (le_max_right _ _) r).2
  have i1 : ∀ a b, Integrable (fun ω => gW ε t a ω * gW ε t b ω) (Measure.pi fun _ : Fin 2 => μ) := fun a b =>
    (memLp_gW (μ := μ) hε ht a).integrable_mul (memLp_gW hε ht b)
  have key : ‖((memLp_gW (μ := μ) hε ht (n + 1 + r)).toLp _ : Lp ℝ 2 (Measure.pi fun _ : Fin 2 => μ)) - (memLp_gW hε ht n).toLp _‖ ^ 2 =
      (Zst T ε t (n + 1 + r) 2).toReal - 2 * (Mst T ε t n r).toReal + (Zst T ε t n 2).toReal := by
    rw [← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_gW_sq T hp hε ht, ← integral_gW_sq T hp hε ht,
      ← pair_eq T hp hr (ε := ε) ht n r, ← integral_gW_mul hε ht, ← integral_const_mul]
    refine Eq.trans ?_ ((integral_add ((i1 (n + 1 + r) (n + 1 + r)).sub ((i1 (n + 1 + r) n).const_mul 2)) (i1 n n)).trans
      (congrArg (· + _) (integral_sub (i1 (n + 1 + r) (n + 1 + r)) ((i1 (n + 1 + r) n).const_mul 2))))
    refine integral_congr_ae ?_
    filter_upwards [((memLp_gW (μ := μ) hε ht (n + 1 + r)).sub (memLp_gW hε ht n)).coeFn_toLp] with ω hω
    rw [hω]
    simp only [Pi.sub_apply, RCLike.inner_apply, conj_trivial]
    ring
  rw [dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 hδ.le ?_
  rw [key]
  have : 0 < δ ^ 2 := by positivity
  linarith

end path

/-! ## 3. The theorem -/

/-- **The transfer operator along the circle**: at every coupling `ε ≥ 0` and inverse temperature `t`, one list of real numbers gives the
partition function of every circle of `N ≥ 2` tables as `∑ a_i^N`. No hypothesis. -/
theorem spaceSpectral (hε : 0 ≤ ε) : SpaceSpectral T ε := by
  intro t ht
  obtain ⟨μ, hμ, hp, hr⟩ := exists_path T ht
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (stepW_cauchy T hp hr hε ht)
  obtain ⟨φ, hφ, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  -- the limit kernel
  let W : (∀ n : ℕ, Lev (n + 1) → ℍ) → (∀ n : ℕ, Lev (n + 1) → ℍ) → ℝ≥0∞ := fun x y =>
    limsup (fun k => stepW ε t (φ k) (x (φ k)) (y (φ k))) atTop
  have hWm : Measurable (uncurry W) := Measurable.limsup fun k => measurable_stepP (φ k)
  have hWs : ∀ x y, W x y = W y x := fun x y => by
    show limsup _ _ = limsup _ _
    congr 1
    exact funext fun k => stepW_symm ε t _ _ _
  have hW1 : ∀ x y, W x y ≤ 1 := fun x y => limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun k => stepW_le_one hε ht _ _ _)
  -- almost everywhere convergence on pairs
  have h2 : ∀ᵐ ω ∂Measure.pi (fun _ : Fin 2 => μ), Tendsto (fun k => stepW ε t (φ k) (ω 0 (φ k)) (ω 1 (φ k))) atTop (𝓝 (W (ω 0) (ω 1))) := by
    have h3 : ∀ᵐ ω ∂Measure.pi (fun _ : Fin 2 => μ), ∀ k, ((memLp_gW (μ := μ) hε ht (φ k)).toLp (gW ε t (φ k)) :
        Lp ℝ 2 (Measure.pi fun _ : Fin 2 => μ)) ω = gW ε t (φ k) ω := ae_all_iff.2 fun k => (memLp_gW hε ht (φ k)).coeFn_toLp
    filter_upwards [hae, h3] with ω a b
    simp only [b] at a
    have h4 := ENNReal.tendsto_ofReal a
    have h5 : ∀ k, ENNReal.ofReal (gW ε t (φ k) ω) = stepW ε t (φ k) (ω 0 (φ k)) (ω 1 (φ k)) := fun k =>
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (stepW_le_one hε ht _ _ _))
    simp only [h5] at h4
    have h6 : W (ω 0) (ω 1) = _ := h4.limsup_eq
    rw [h6]; exact h4
  have hpair : ∀ᵐ q ∂μ.prod μ, Tendsto (fun k => stepW ε t (φ k) (q.1 (φ k)) (q.2 (φ k))) atTop (𝓝 (W q.1 q.2)) :=
    (measurePreserving_finTwoArrow μ).symm.quasiMeasurePreserving.ae h2
  have hsep := separable_L2 μ
  obtain ⟨ι, a, ha⟩ := exists_eigen_ncyc (ν := μ) hWm hWs (hsq_le_one μ hW1)
  refine ⟨ι, a, fun N hN => ?_⟩
  have : NeZero N := ⟨by omega⟩
  -- the cycles of `N` points converge
  have hne : ∀ j : Fin N, j ≠ finRotate N j := fun j => (rot_ne hN j).symm
  have hlim : Tendsto (fun k => ncyc μ N fun x y => stepW ε t (φ k) (x (φ k)) (y (φ k))) atTop (𝓝 (ncyc μ N W)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun k => Finset.measurable_fun_prod _ fun j _ =>
      meas_pair (measurable_stepP (φ k)) _ _) (fun k => ae_of_all _ fun ω => Finset.prod_le_one' fun j _ => stepW_le_one hε ht _ _ _)
      (by simp only [lintegral_const, one_mul]; exact measure_ne_top _ _) ?_
    filter_upwards [ae_all_iff.2 fun j => ae_pair μ (hne j) (P := fun x y =>
      Tendsto (fun k => stepW ε t (φ k) (x (φ k)) (y (φ k))) atTop (𝓝 (W x y))) hpair] with ω hω
    exact ENNReal.tendsto_finsetProd_of_ne_top _ (fun j _ => hω j) fun j _ => ne_top_of_le_ne_top ENNReal.one_ne_top (hW1 _ _)
  have hfin : ncyc μ N W ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := (Measure.pi fun _ : Fin N => μ) univ) (measure_ne_top _ _) ?_
    calc ncyc μ N W ≤ ∫⁻ _, 1 ∂Measure.pi (fun _ : Fin N => μ) := lintegral_mono fun ω => Finset.prod_le_one' fun j _ => hW1 _ _
      _ = _ := by simp
  have h3 := (ENNReal.tendsto_toReal hfin).comp hlim
  have h4 : Tendsto (fun k => (Zst T ε t (φ k) N).toReal) atTop (𝓝 (circleZ T ε t N)) := (Zst_tendsto T N hε ht).comp hφ.tendsto_atTop
  have h5 : (ncyc μ N W).toReal = circleZ T ε t N := tendsto_nhds_unique (h3.congr fun k => by
    show (ncyc μ N _).toReal = _
    rw [ncyc_path T ht (hp (φ k)) N]) h4
  rw [← h5]
  exact ha N hN

end RH.GravityLaw.CircleBox

#print axioms RH.GravityLaw.CircleBox.finite_space
#print axioms RH.GravityLaw.CircleBox.stepW_cauchy
#print axioms RH.GravityLaw.CircleBox.spaceSpectral
