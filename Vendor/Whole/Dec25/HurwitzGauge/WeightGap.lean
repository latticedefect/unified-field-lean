import Vendor.Whole.Dec25.HurwitzGauge.SymmetricGap
import Vendor.Whole.Dec25.HurwitzGauge.WeightKernel
import Vendor.Whole.Dec23.TransferOperator.SmallCoupling
import Vendor.Whole.Dec24.TransferCluster.VacuumCluster

/-!
# The 4D lattice gauge theory with a general plaquette weight has a volume-uniform gap when the weight is near constant

`RH.TransferOperator.uniformGap_small` (`Vendor/Whole/Dec23/TransferOperator/SmallCoupling.lean`) proves the 4D gap for Wilson's
weight at `0 ≤ β ≤ 1/160`. What its proof uses of the weight is a pointwise bound of its density, `c ≤ w ≤ 1`, through the swap
of two copies (`swap_bound`), and the positivity of the transfer operator. An operator bound on the slice kernel does not
enter. Here the same proof runs for every `PlaqWeight`, with the positivity removed (`SymmetricGap.lean`):

* **`weight_hasRatio`**: for a plaquette weight with values in `[c, 1]` the transfer operator of the 4D lattice with gauge group
  `SU(N)` has the ratio `40 (1 - c²)` at every side `L`.
* `UniformGapW ω`: one ratio `e^{-δ}` for every side from some side on; **`uniformGapW_of_lo`**: it holds when
  `40 (1 - c²) < 1`. `weight_cluster`: then the correlations of slice observables decay at that rate at every side.
* `uniformGapW_wilson_iff`: for Wilson's weight `UniformGapW` is the tree's `UniformGap`.

Used by name: `swap_bound`, `LocalWeight`, `cellSites`, `card_cells_le`, `level_cell`, `slabCut`, `measurePreserving_slabCut`,
`integral_two`, `twist`, `twist_swap`, `continuous_twist`, `abs_twist_le`, `chainZ_eigen`, `chainZ_one_le`,
`exists_continuous_eigen`, `RH.TransferCluster.hasRatio_cluster`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.HurwitzGauge

open MeasureTheory StatementsV3 Filter Topology RH.TransferOperator

variable {N n L : ℕ} [NeZero L] (ω : PlaqWeight N)

/-! ## The slab -/

/-- The weight of a cell of the slab: `w` on a time plaquette, `√w` on a spatial plaquette of one end of a step. -/
def cellW (p : SCell n L) (x : SLink n L → SUN N) : ℝ :=
  match p.2.2 with
  | Sum.inl _ => ω.w (hol p x)
  | Sum.inr _ => ω.v (hol p x)

theorem continuous_hol (p : SCell n L) : Continuous fun x : SLink n L → SUN N => hol p x := by
  unfold hol; fun_prop

theorem continuous_cellW (p : SCell n L) : Continuous (cellW (N := N) ω p) := by
  obtain ⟨t, y, i | a⟩ := p
  · exact ω.cont.comp (continuous_hol _)
  · exact ω.cont_v.comp (continuous_hol _)

theorem cellW_local : LocalWeight (cellSites (n := n) (L := L)) (cellW (N := N) ω) ω.c where
  meas p := (continuous_cellW ω p).measurable
  dep p x y h := by
    have hh : hol p x = hol p y := by
      unfold hol
      rw [h _ (edge_mem p 0), h _ (edge_mem p 1), h _ (edge_mem p 2), h _ (edge_mem p 3)]
    unfold cellW
    rw [hh]
  pos := ω.c_pos
  lo p x := by
    obtain ⟨t, y, i | a⟩ := p
    · exact ω.lo _
    · exact ω.lo_v _
  hi p x := by
    obtain ⟨t, y, i | a⟩ := p
    · exact ω.hi _
    · exact ω.hi_v _

theorem prod_cellW (x : SLink n L → SUN N) :
    ∏ p, cellW ω p x = ∏ t : Fin n, (sliceW ω (slabSlice x t.castSucc) *
      timeW ω (slabSlice x t.castSucc) (slabRung x t) (slabSlice x t.succ) * sliceW ω (slabSlice x t.succ)) := by
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun t _ => ?_
  have hS : ∀ b : Bool, sliceW ω (slabSlice x (endOf t b)) =
      ∏ y : SliceSite L, ∏ j : Fin 3, cellW ω (t, y, Sum.inr (b, j)) x := fun b => rfl
  have hT : timeW ω (slabSlice x t.castSucc) (slabRung x t) (slabSlice x t.succ) =
      ∏ y : SliceSite L, ∏ i : Fin 3, cellW ω (t, y, Sum.inl i) x := rfl
  have h0 : sliceW ω (slabSlice x t.castSucc) = _ := hS false
  have h1 : sliceW ω (slabSlice x t.succ) = _ := hS true
  rw [h0, h1, hT, Fintype.prod_prod_type]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_bool, Finset.prod_mul_distrib]
  ring

/-- **`n` steps of the transfer operator as an integral over the links of the slab.** -/
theorem slabW_integral (a b : C(SliceConfig N L, ℝ)) :
    ∫ x, a (slabSlice x 0) * b (slabSlice x (Fin.last n)) * ∏ p, cellW ω p x ∂(Measure.pi fun _ : SLink n L => sunHaar N) =
      chainZ (sliceHaar N L) (kernelW ω L) n a b := by
  let F : (Fin (n + 1) → SliceConfig N L) × (Fin n → SliceGauge N L) → ℝ := fun q =>
    a (q.1 0) * b (q.1 (Fin.last n)) * ∏ t : Fin n, (sliceW ω (q.1 t.castSucc) *
      timeW ω (q.1 t.castSucc) (q.2 t) (q.1 t.succ) * sliceW ω (q.1 t.succ))
  have h1 : ∫ x, a (slabSlice x 0) * b (slabSlice x (Fin.last n)) * ∏ p, cellW ω p x
      ∂(Measure.pi fun _ : SLink n L => sunHaar N) =
      ∫ q, F q ∂((Measure.pi fun _ : Fin (n + 1) => sliceHaar N L).prod (Measure.pi fun _ : Fin n => gaugeHaar N L)) := by
    rw [← (measurePreserving_slabCut N n L).integral_comp' (f := slabCut N n L)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [prod_cellW]
    rfl
  have hc : Continuous F := by
    refine ((a.continuous.comp (by fun_prop)).mul (b.continuous.comp (by fun_prop))).mul (continuous_finsetProd _ fun t _ => ?_)
    refine Continuous.mul (Continuous.mul ?_ ?_) ?_
    · exact (continuous_sliceW ω).comp (by fun_prop)
    · exact (continuous_timeW ω).comp
        (f := fun q : (Fin (n + 1) → SliceConfig N L) × (Fin n → SliceGauge N L) => ((q.1 t.castSucc, q.1 t.succ), q.2 t))
        (by fun_prop)
    · exact (continuous_sliceW ω).comp (by fun_prop)
  rw [h1, integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  unfold chainZ
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  show ∫ W, F (u, W) ∂(Measure.pi fun _ : Fin n => gaugeHaar N L) = _
  simp only [F]
  rw [integral_const_mul]
  congr 1
  rw [integral_fintype_prod_eq_prod (f := fun (t : Fin n) (W : SliceGauge N L) =>
    sliceW ω (u t.castSucc) * timeW ω (u t.castSucc) W (u t.succ) * sliceW ω (u t.succ))]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [integral_mul_const, integral_const_mul, kernelW_apply]
  rfl

/-! ## Two copies -/

/-- The weight of `n` steps between `a` on the first slice and `b` on the last. -/
def formW (a b : C(SliceConfig N L, ℝ)) (x : SLink n L → SUN N) : ℝ :=
  a (slabSlice x 0) * b (slabSlice x (Fin.last n)) * ∏ p, cellW ω p x

theorem continuous_formW (a b : C(SliceConfig N L, ℝ)) : Continuous (formW (n := n) ω a b) :=
  ((a.continuous.comp (continuous_slabSlice 0)).mul (b.continuous.comp (continuous_slabSlice (Fin.last n)))).mul
    (continuous_finsetProd _ fun p _ => continuous_cellW ω p)

theorem integral_formW_two (a b a' b' : C(SliceConfig N L, ℝ)) :
    ∫ x : SLink n L → SUN N × SUN N, formW ω a b (fun i => (x i).1) * formW ω a' b' (fun i => (x i).2)
        ∂(Measure.pi fun _ : SLink n L => (sunHaar N).prod (sunHaar N)) =
      chainZ (sliceHaar N L) (kernelW ω L) n a b * chainZ (sliceHaar N L) (kernelW ω L) n a' b' := by
  rw [integral_two (sunHaar N) (formW ω a b) (formW ω a' b')]
  exact congrArg₂ (· * ·) (slabW_integral ω a b) (slabW_integral ω a' b')

theorem integrable_formW_two (a b a' b' : C(SliceConfig N L, ℝ)) :
    Integrable (fun x : SLink n L → SUN N × SUN N => formW ω a b (fun i => (x i).1) * formW ω a' b' (fun i => (x i).2))
      (Measure.pi fun _ : SLink n L => (sunHaar N).prod (sunHaar N)) :=
  (((continuous_formW ω a b).comp (by fun_prop)).mul
    ((continuous_formW ω a' b').comp (by fun_prop))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem prod_dwW (x : SLink n L → SUN N × SUN N) :
    ∏ p : SCell n L, dw (cellW ω) p x =
      (∏ p : SCell n L, cellW ω p fun i => (x i).1) * ∏ p : SCell n L, cellW ω p fun i => (x i).2 := by
  unfold dw
  exact Finset.prod_mul_distrib

theorem integral_twistW (f h : C(SliceConfig N L, ℝ)) :
    ∫ x, twist (n := n) f h x * ∏ p : SCell n L, dw (cellW ω) p x
        ∂(Measure.pi fun _ : SLink n L => (sunHaar N).prod (sunHaar N)) =
      2 * (chainZ (sliceHaar N L) (kernelW ω L) n f f * chainZ (sliceHaar N L) (kernelW ω L) n h h -
        chainZ (sliceHaar N L) (kernelW ω L) n f h * chainZ (sliceHaar N L) (kernelW ω L) n h f) := by
  have e : ∀ x : SLink n L → SUN N × SUN N, twist (n := n) f h x * ∏ p : SCell n L, dw (cellW ω) p x =
      (formW ω f f (fun i => (x i).1) * formW ω h h (fun i => (x i).2) -
        formW ω f h (fun i => (x i).1) * formW ω h f (fun i => (x i).2)) -
      (formW ω h f (fun i => (x i).1) * formW ω f h (fun i => (x i).2) -
        formW ω h h (fun i => (x i).1) * formW ω f f (fun i => (x i).2)) := fun x => by
    rw [prod_dwW]
    unfold twist formW
    ring
  simp only [e]
  refine (integral_four (integrable_formW_two ω f f h h) (integrable_formW_two ω f h h f)
    (integrable_formW_two ω h f f h) (integrable_formW_two ω h h f f)).trans ?_
  rw [integral_formW_two, integral_formW_two, integral_formW_two, integral_formW_two]
  ring

/-! ## The ratio -/

/-- The transfer operator of the 4D lattice with the plaquette weight `ω`. -/
def transferW (L : ℕ) [NeZero L] : L2 (sliceHaar N L) →L[ℝ] L2 (sliceHaar N L) := kerOp (sliceHaar N L) (kernelW ω L)

/-- The rate: `40` neighbouring cells, each worth `1 - c²`. -/
def rateW : ℝ := 40 * (1 - ω.c ^ 2)

theorem one_sub_sq_nonneg : 0 ≤ 1 - ω.c ^ 2 := by nlinarith [ω.c_pos, ω.c_le_one]

theorem rateW_nonneg : 0 ≤ rateW ω := by
  have := one_sub_sq_nonneg ω
  unfold rateW; linarith

/-- **Every eigenvalue off the top one, of either sign, decays at a rate that does not depend on the volume.** -/
theorem eigenW_pow_le (L : ℕ) [NeZero L] {lam κ : ℝ} {Ω η : L2 (sliceHaar N L)} (hl : 0 < lam)
    (hκ : κ ≠ 0) (hΩ1 : ‖Ω‖ = 1) (hη1 : ‖η‖ = 1) (hΩ : transferW ω L Ω = lam • Ω) (hη : transferW ω L η = κ • η)
    (ho : inner ℝ Ω η = 0) (hle : ∀ g, ‖transferW ω L g‖ ≤ lam * ‖g‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, (|κ| / lam) ^ (k + 1) ≤ C * ((k + 1 : ℕ) * rateW ω ^ (k + 1)) := by
  obtain ⟨f, hf, hfe⟩ := exists_continuous_eigen (sliceHaar N L) (kernelW ω L) hl.ne' hΩ
  obtain ⟨h, hh, hhe⟩ := exists_continuous_eigen (sliceHaar N L) (kernelW ω L) hκ hη
  have i1 : ∫ x, f x * f x ∂sliceHaar N L = 1 := by
    rw [← inner_cls, hf, real_inner_self_eq_norm_sq, hΩ1]; norm_num
  have i2 : ∫ x, h x * h x ∂sliceHaar N L = 1 := by
    rw [← inner_cls, hh, real_inner_self_eq_norm_sq, hη1]; norm_num
  have i3 : ∫ x, f x * h x ∂sliceHaar N L = 0 := by rw [← inner_cls, hf, hh, ho]
  set M := (2 * (‖f‖ * ‖h‖)) ^ 2 with hM
  set S := Fintype.card (SliceSite L) with hS
  have hκ' : 0 < |κ| := abs_pos.2 hκ
  refine ⟨M * (S * 9), by positivity, fun k => ?_⟩
  have hJ : ∫ x, twist (n := k + 1) f h x * ∏ p : SCell (k + 1) L, dw (cellW ω) p x
      ∂(Measure.pi fun _ : SLink (k + 1) L => (sunHaar N).prod (sunHaar N)) = 2 * (lam ^ (k + 1) * κ ^ (k + 1)) := by
    rw [integral_twistW, chainZ_eigen _ _ _ f hfe, chainZ_eigen _ _ _ h hhe, chainZ_eigen _ _ _ f hhe, i1, i2, i3]
    ring
  have hW : ∫ x, ∏ p : SCell (k + 1) L, dw (cellW ω) p x
      ∂(Measure.pi fun _ : SLink (k + 1) L => (sunHaar N).prod (sunHaar N)) ≤ lam ^ (k + 1) * lam ^ (k + 1) := by
    have h1 : ∀ x : SLink (k + 1) L → SUN N × SUN N, ∏ p : SCell (k + 1) L, dw (cellW ω) p x =
        formW ω 1 1 (fun i => (x i).1) * formW ω 1 1 (fun i => (x i).2) := fun x => by
      rw [prod_dwW]; simp [formW]
    simp only [h1]
    rw [integral_formW_two]
    have h2 := chainZ_one_le (sliceHaar N L) (kernelW ω L) hl.le hle (k + 1)
    have h3 : 0 ≤ chainZ (sliceHaar N L) (kernelW ω L) (k + 1) 1 1 := by
      unfold chainZ
      exact integral_nonneg fun u => mul_nonneg (by simp) (Finset.prod_nonneg fun t _ => (kernelW_pos ω _).le)
    exact mul_le_mul h2 h2 h3 (by positivity)
  have hb := swap_bound (sunHaar N) (cellW_local (n := k + 1) (L := L) ω) ω.c_le_one
    (S₀ := sliceLinks 0) (S₁ := sliceLinks (Fin.last (k + 1))) level
    (fun i hi => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hi; rfl) (k := k)
    (fun i hi => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hi; exact le_of_eq rfl)
    level_cell card_cells_le (continuous_twist f h).measurable (abs_twist_le f h) (twist_swap f h)
  rw [hJ, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hl, abs_two] at hb
  have hcard : Fintype.card (SCell (k + 1) L) = (k + 1) * (S * 9) := by
    simp [SCell, Kind, hS, Fintype.card_prod, Fintype.card_sum]
  have hq := one_sub_sq_nonneg ω
  rw [hcard] at hb
  set q := 1 - ω.c ^ 2 with hqdef
  have hP : 0 ≤ M * (((k + 1) * (S * 9) * 40 ^ k : ℕ) : ℝ) * q ^ (k + 1) := by positivity
  have hb2 : 2 * (lam ^ (k + 1) * |κ| ^ (k + 1)) ≤
      M * (((k + 1) * (S * 9) * 40 ^ k : ℕ) : ℝ) * q ^ (k + 1) * (lam ^ (k + 1) * lam ^ (k + 1)) :=
    hb.trans (mul_le_mul_of_nonneg_left hW hP)
  have hlp : 0 < lam ^ (k + 1) := pow_pos hl _
  have hb3 : 2 * |κ| ^ (k + 1) ≤ M * (((k + 1) * (S * 9) * 40 ^ k : ℕ) : ℝ) * q ^ (k + 1) * lam ^ (k + 1) := by
    refine le_of_mul_le_mul_left ?_ hlp
    calc lam ^ (k + 1) * (2 * |κ| ^ (k + 1)) = 2 * (lam ^ (k + 1) * |κ| ^ (k + 1)) := by ring
      _ ≤ _ := hb2
      _ = _ := by ring
  rw [div_pow, div_le_iff₀ hlp]
  have hrate : rateW ω ^ (k + 1) = 40 * 40 ^ k * q ^ (k + 1) := by
    unfold rateW; rw [mul_pow, pow_succ (40 : ℝ) k]; ring
  have hX : 0 ≤ M * (((k + 1) * (S * 9) * 40 ^ k : ℕ) : ℝ) * q ^ (k + 1) * lam ^ (k + 1) := mul_nonneg hP hlp.le
  calc |κ| ^ (k + 1) ≤ M * (((k + 1) * (S * 9) * 40 ^ k : ℕ) : ℝ) * q ^ (k + 1) * lam ^ (k + 1) := by
        linarith [pow_pos hκ' (k + 1)]
    _ ≤ 40 * (M * (((k + 1) * (S * 9) * 40 ^ k : ℕ) : ℝ) * q ^ (k + 1) * lam ^ (k + 1)) := by linarith
    _ = M * (S * 9) * ((k + 1 : ℕ) * rateW ω ^ (k + 1)) * lam ^ (k + 1) := by
        rw [hrate]; push_cast; ring

/-- **The ratio of the transfer operator of the 4D lattice with the plaquette weight `ω`, `c ≤ w ≤ 1`, is at most
`40 (1 - c²)` at every side.** -/
theorem weight_hasRatio (L : ℕ) [NeZero L] : HasRatio (transferW ω L) (rateW ω) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨c, hc, hKc⟩ := kernelW_ge ω L
  have hs := kerOp_symm (sliceHaar N L) (kernelW_symm (L := L) ω)
  obtain ⟨r₀, -, hr₀, lam, Ω, hl, hΩ1, hΩ, hf⟩ := exists_hasRatio_symm (sliceHaar N L) (kernelW_symm ω) hc hKc
  refine hasRatio_of_eigen_symm (kerOp_compact (sliceHaar N L) (kernelW ω L)) hs hl hr₀ (rateW_nonneg ω)
    hΩ1 hΩ hf fun κ η hκ hη1 hη ho => ?_
  obtain ⟨C, hC, hb⟩ := eigenW_pow_le ω L hl hκ hΩ1 hη1 hΩ hη ho (norm_le_of_ratio hs hl hr₀.le hΩ1 hΩ hf)
  by_contra hcon
  push Not at hcon
  set ρ := |κ| / lam with hρ
  have hρ0 : 0 < ρ := div_pos (abs_pos.2 hκ) hl
  have hlt : rateW ω < ρ := by rwa [hρ, lt_div_iff₀ hl]
  set s := rateW ω / ρ with hsd
  have hs0 : 0 ≤ s := div_nonneg (rateW_nonneg ω) hρ0.le
  have hs1 : s < 1 := (div_lt_one hρ0).2 hlt
  have ht : Tendsto (fun k : ℕ => C * (((k + 1 : ℕ) : ℝ) * s ^ (k + 1))) atTop (𝓝 0) := by
    have h1 := ((tendsto_self_mul_const_pow_of_lt_one hs0 hs1).comp (tendsto_add_atTop_nat 1)).const_mul C
    simpa using h1
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds one_pos)).exists
  have h2 := hb k
  have h3 : rateW ω ^ (k + 1) = s ^ (k + 1) * ρ ^ (k + 1) := by
    rw [← mul_pow, hsd, div_mul_cancel₀ _ hρ0.ne']
  rw [h3] at h2
  have h4 : 0 < ρ ^ (k + 1) := pow_pos hρ0 _
  have h5 : 1 * ρ ^ (k + 1) ≤ C * (((k + 1 : ℕ) : ℝ) * s ^ (k + 1)) * ρ ^ (k + 1) := by linarith
  linarith [le_of_mul_le_mul_right h5 h4]

/-- **The volume-uniform gap of the 4D theory with the plaquette weight `ω`.** -/
def UniformGapW : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → HasRatio (transferW ω L) (Real.exp (-δ))

/-- **The gap from the floor of the weight**: `40 (1 - c²) < 1` gives it. -/
theorem uniformGapW_of_lo (h : rateW ω < 1) : UniformGapW ω := by
  have hm : max (rateW ω) (1 / 2) < 1 := max_lt h (by norm_num)
  have hp : 0 < max (rateW ω) (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨-Real.log (max (rateW ω) (1 / 2)), neg_pos.2 (Real.log_neg hp hm), 0, fun L _ _ => ?_⟩
  rw [neg_neg, Real.exp_log hp]
  exact (weight_hasRatio ω L).mono (le_max_left _ _)

/-- **Correlations of slice observables decay at the rate `40 (1 - c²)` at every side of the lattice.** -/
theorem weight_cluster (L : ℕ) [NeZero L] :
    ∃ (lam : ℝ) (Ω : L2 (sliceHaar N L)), 0 < lam ∧ ‖Ω‖ = 1 ∧ transferW ω L Ω = lam • Ω ∧
      ∀ (φ ψ : L2 (sliceHaar N L)) (t : ℕ),
        |inner ℝ φ ((transferW ω L ^ t) ψ) / lam ^ t - inner ℝ φ Ω * inner ℝ Ω ψ| ≤ rateW ω ^ t * ‖φ‖ * ‖ψ‖ := by
  obtain ⟨lam, Ω, hl, hΩ, hT, hf⟩ := weight_hasRatio ω L
  exact ⟨lam, Ω, hl, hΩ, hT, fun φ ψ t => RH.TransferCluster.hasRatio_cluster
    (kerOp_symm (sliceHaar N L) (kernelW_symm (L := L) ω)) hl (rateW_nonneg ω) hΩ hT hf φ ψ t⟩

/-- **For Wilson's weight it is the tree's `UniformGap`.** -/
theorem uniformGapW_wilson_iff {β : ℝ} (hβ : 0 ≤ β) : UniformGapW (wilson N hβ) ↔ UniformGap N β := by
  have h : ∀ (L : ℕ) [NeZero L], transferW (wilson N hβ) L = transfer N L β := fun L _ => by
    unfold transferW transfer
    rw [kernelW_wilson]
  unfold UniformGapW UniformGap
  simp only [h]

end RH.HurwitzGauge

#print axioms RH.HurwitzGauge.weight_hasRatio
#print axioms RH.HurwitzGauge.uniformGapW_of_lo
#print axioms RH.HurwitzGauge.weight_cluster
#print axioms RH.HurwitzGauge.uniformGapW_wilson_iff
