import Vendor.Whole.Dec25.SpectralWeight.SlabFlip

/-!
# The ratio of the 4D transfer operator from the influence of one plaquette

* `iterate_act_eq`: `n` steps of a kernel at a point, as an integral over the later slices.
* `mean_step`: `n` steps of `kernelS` from a fixed slice, normalised, are the mean of the slab with that slice as its boundary
  condition; `step_decay`: so two starting slices give the same mean up to `C/s^n`.
* **`infl_hasRatio`**: if the influence of one plaquette is at most `τ` and `τ (s + 1/s + 12) < 1`, `s ≥ 1`, the transfer
  operator of the 4D lattice with the weight `ω` has the ratio `1/s` at every side `L ≥ 2`.
* **`uniformGapW_of_infl`**: so `14 τ < 1` gives `UniformGapW ω`, with the ratio `1/(2 - 14 τ)`.

Used by name: `act`, `cls`, `cls_act`, `inner_cls`, `exists_continuous_eigen`, `measurePreserving_curry`, `norm_le_of_ratio`,
`exists_hasRatio_symm`, `hasRatio_of_eigen_symm`, `kernelW_symm`, `kernelW_ge`, `kerOp_compact`; the frame of the last proof is
that of `RH.HurwitzGauge.weight_hasRatio`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SpectralWeight

open MeasureTheory StatementsV3 Filter Topology Function RH.TransferOperator RH.HurwitzGauge

/-! ## Steps of a kernel at a point -/

section chain

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

/-- The integrand of `n` steps from `u 0`. -/
def path (K : C(X × X, ℝ)) (a : C(X, ℝ)) (n : ℕ) (u : Fin (n + 1) → X) : ℝ :=
  a (u (Fin.last n)) * ∏ t : Fin n, K (u t.castSucc, u t.succ)

theorem continuous_path (K : C(X × X, ℝ)) (a : C(X, ℝ)) (n : ℕ) : Continuous (path K a n) :=
  (a.continuous.comp (continuous_apply _)).mul (continuous_finsetProd _ fun t _ => K.continuous.comp (by fun_prop))

theorem continuous_cons {n : ℕ} : Continuous fun p : X × (Fin n → X) => (Fin.cons p.1 p.2 : Fin (n + 1) → X) := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact continuous_fst
  · simp only [Fin.cons_succ]; exact (continuous_apply j).comp continuous_snd

theorem integral_cons {n : ℕ} {F : (Fin (n + 1) → X) → ℝ} (hF : Continuous F) :
    ∫ u, F u ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      ∫ V, ∫ x, F (Fin.cons V x : Fin (n + 1) → X) ∂(Measure.pi fun _ : Fin n => μ) ∂μ := by
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  rw [← hmp.integral_comp' (f := (MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm)]
  have hv : ∀ p : X × (Fin n → X), ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm p : Fin (n + 1) → X) =
      Fin.cons p.1 p.2 := fun p => Fin.insertNth_zero' p.1 p.2
  simp only [hv]
  exact integral_prod _ (int_cont (μ.prod (Measure.pi fun _ : Fin n => μ)) (hF.comp continuous_cons))

/-- **`n` steps at the point `U`.** -/
theorem iterate_act_eq (K : C(X × X, ℝ)) (a : C(X, ℝ)) (n : ℕ) (U : X) :
    ((act μ K)^[n] a) U = ∫ x, path K a n (Fin.cons U x : Fin (n + 1) → X) ∂(Measure.pi fun _ : Fin n => μ) := by
  induction n generalizing U with
  | zero =>
    have h : ∀ x : Fin 0 → X, path K a 0 (Fin.cons U x : Fin 1 → X) = a U := fun x => by simp [path]
    simp only [h, iterate_zero, id_eq, integral_const, probReal_univ, one_smul]
  | succ n ih =>
    rw [iterate_succ_apply', act_apply]
    have hc : Continuous fun x : Fin (n + 1) → X => path K a (n + 1) (Fin.cons U x : Fin (n + 2) → X) :=
      (continuous_path K a (n + 1)).comp (continuous_cons.comp (Continuous.prodMk_right U))
    rw [integral_cons μ hc]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    show K (U, V) * ((act μ K)^[n] a) V = _
    rw [ih V, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show K (U, V) * path K a n (Fin.cons V x) = path K a (n + 1) (Fin.cons U (Fin.cons V x : Fin (n + 1) → X))
    unfold path
    rw [Fin.prod_univ_succ]
    have e1 : (Fin.cons U (Fin.cons V x : Fin (n + 1) → X) : Fin (n + 2) → X) (Fin.last (n + 1)) =
        (Fin.cons V x : Fin (n + 1) → X) (Fin.last n) := by rw [← Fin.succ_last, Fin.cons_succ]
    have e2 : ∀ t : Fin n, (Fin.cons U (Fin.cons V x : Fin (n + 1) → X) : Fin (n + 2) → X) t.succ.castSucc =
        (Fin.cons V x : Fin (n + 1) → X) t.castSucc := fun t => by rw [← Fin.succ_castSucc, Fin.cons_succ]
    simp only [e1, e2, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
    ring

/-- The same over all the slices, the first one overwritten. -/
theorem iterate_act_update (K : C(X × X, ℝ)) (a : C(X, ℝ)) (n : ℕ) (U : X) :
    ((act μ K)^[n] a) U = ∫ u, path K a n (update u 0 U) ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
  have hc : Continuous fun u : Fin (n + 1) → X => path K a n (update u 0 U) :=
    (continuous_path K a n).comp (Continuous.update continuous_id 0 continuous_const)
  rw [iterate_act_eq, integral_cons μ hc]
  simp only [Fin.update_cons_zero, integral_const, probReal_univ, one_smul]

theorem norm_cls_iterate_le (K : C(X × X, ℝ)) {lam : ℝ} (h0 : 0 ≤ lam) (h : ∀ g : L2 μ, ‖kerOp μ K g‖ ≤ lam * ‖g‖)
    (b : C(X, ℝ)) (n : ℕ) : ‖cls μ ((act μ K)^[n] b)‖ ≤ lam ^ n * ‖cls μ b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', cls_act, pow_succ']
    exact (h _).trans ((mul_le_mul_of_nonneg_left ih h0).trans (le_of_eq (by ring)))

theorem iterate_eigen {K : C(X × X, ℝ)} {f : C(X, ℝ)} {κ : ℝ} (hf : act μ K f = κ • f) (n : ℕ) (U : X) :
    ((act μ K)^[n] f) U = κ ^ n * f U := by
  have hsm : ∀ c : ℝ, act μ K (c • f) = c • act μ K f := fun c => by
    ext x
    rw [ContinuousMap.smul_apply, act_apply, act_apply, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [ContinuousMap.smul_apply, smul_eq_mul]; ring
  have h : (act μ K)^[n] f = κ ^ n • f := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', ih, hsm, hf, smul_smul, pow_succ]
  rw [h]; rfl

end chain

/-! ## The slab -/

variable {N n L : ℕ} [NeZero L] (ω : PlaqWeight N)

/-- The links of the slab as its slices. -/
def cut (N n L : ℕ) [NeZero L] : (Lk n L → SUN N) ≃ᵐ (Fin (n + 1) → SliceConfig N L) :=
  (MeasurableEquiv.curry (Fin (n + 1)) (SliceSite L × Fin 3) (SUN N)).trans
    (MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.curry (SliceSite L) (Fin 3) (SUN N))

theorem cut_apply (z : Lk n L → SUN N) (t : Fin (n + 1)) (x : SliceSite L) (i : Fin 3) : cut N n L z t x i = z (t, x, i) := rfl

theorem continuous_cut : Continuous fun z : Lk n L → SUN N => cut N n L z :=
  continuous_pi fun t => continuous_pi fun x => continuous_pi fun i => continuous_apply (t, x, i)

theorem measurePreserving_cut (N n L : ℕ) [NeZero L] :
    MeasurePreserving (cut N n L) (Measure.pi fun _ : Lk n L => sunHaar N) (Measure.pi fun _ : Fin (n + 1) => sliceHaar N L) := by
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin (n + 1) =>
      MeasurableEquiv.curry (SliceSite L) (Fin 3) (SUN N))
      (Measure.pi fun _ => Measure.pi fun _ : SliceSite L × Fin 3 => sunHaar N)
      (Measure.pi fun _ => sliceHaar N L) := measurePreserving_pi _ _ fun _ => measurePreserving_curry (sunHaar N)
  exact h2.comp (measurePreserving_curry (ι := Fin (n + 1)) (κ := SliceSite L × Fin 3) (sunHaar N))

/-- The slice `U` at every time. -/
def still (n : ℕ) (U : SliceConfig N L) : Lk n L → SUN N := fun i => U i.2.1 i.2.2

theorem cut_ov (U : SliceConfig N L) (z : Lk n L → SUN N) :
    cut N n L (ov (later n L) (still n U) z) = update (cut N n L z) 0 U := by
  funext t x i
  rw [cut_apply]
  unfold ov still later
  by_cases ht : t = 0
  · subst ht; simp
  · simp [ht, cut_apply]

theorem prod_kernelS (z : Lk n L → SUN N) :
    ∏ t : Fin n, kernelS ω L (cut N n L z t.castSucc, cut N n L z t.succ) = rho ω z := by
  have hsq : ∀ U : SliceConfig N L, sliceW ω U ^ 2 = ∏ x : SliceSite L, ∏ j : Fin 3, ω.w (slicePlaquette U x (pl1 j) (pl2 j)) :=
    fun U => by
      unfold sliceW
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j _ => Real.sq_sqrt (ω.w_pos _).le
  unfold rho
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  show timeOne ω (cut N n L z t.castSucc, cut N n L z t.succ) * sliceW ω (cut N n L z t.succ) ^ 2 = _
  rw [hsq, Fintype.prod_prod_type, Fintype.prod_prod_type]
  rfl

/-- A function of the last slice. -/
def lastF (n : ℕ) (a : C(SliceConfig N L, ℝ)) (z : Lk n L → SUN N) : ℝ := a (cut N n L z (Fin.last n))

theorem continuous_lastF (a : C(SliceConfig N L, ℝ)) : Continuous (lastF n a) :=
  a.continuous.comp ((continuous_apply _).comp continuous_cut)

theorem iterate_kernelS (a : C(SliceConfig N L, ℝ)) (U : SliceConfig N L) :
    ((act (sliceHaar N L) (kernelS ω L))^[n] a) U =
      ∫ z, lastF n a (ov (later n L) (still n U) z) * rho ω (ov (later n L) (still n U) z)
        ∂(Measure.pi fun _ : Lk n L => sunHaar N) := by
  rw [iterate_act_update, ← (measurePreserving_cut N n L).integral_comp' (f := cut N n L)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show path (kernelS ω L) a n (update (cut N n L z) 0 U) = _
  rw [← cut_ov]
  unfold path
  rw [prod_kernelS]
  rfl

theorem iterate_one_pos (U : SliceConfig N L) : 0 < ((act (sliceHaar N L) (kernelS ω L))^[n] 1) U := by
  rw [iterate_kernelS]
  have h : ∀ z : Lk n L → SUN N, lastF n (1 : C(SliceConfig N L, ℝ)) z = 1 := fun _ => rfl
  simp only [h, one_mul]
  exact int_pos _ ((continuous_rho ω).comp (continuous_ov _ _)) fun _ => rho_pos ω _

/-- `n` steps from `U`, normalised. -/
def avgF (n : ℕ) (a : C(SliceConfig N L, ℝ)) (U : SliceConfig N L) : ℝ :=
  mean (Measure.pi fun _ : Lk n L => sunHaar N) (fun z => rho ω (ov (later n L) (still n U) z))
    fun z => lastF n a (ov (later n L) (still n U) z)

theorem mean_step (a : C(SliceConfig N L, ℝ)) (U : SliceConfig N L) :
    ((act (sliceHaar N L) (kernelS ω L))^[n] a) U = avgF ω n a U * ((act (sliceHaar N L) (kernelS ω L))^[n] 1) U := by
  have h1 := (iterate_one_pos ω (n := n) U).ne'
  have h2 : ((act (sliceHaar N L) (kernelS ω L))^[n] 1) U =
      ∫ z, rho ω (ov (later n L) (still n U) z) ∂(Measure.pi fun _ : Lk n L => sunHaar N) := by
    rw [iterate_kernelS]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show (1 : ℝ) * _ = _
    rw [one_mul]
  unfold avgF mean
  rw [← h2, ← iterate_kernelS, div_mul_cancel₀ _ h1]

theorem abs_avgF_le (a : C(SliceConfig N L, ℝ)) (U : SliceConfig N L) : |avgF ω n a U| ≤ ‖a‖ := by
  have c0 := continuous_ov (G := SUN N) (later n L) (still n U)
  have h := abs_mean_sub_le (Measure.pi fun _ : Lk n L => sunHaar N) ((continuous_rho ω).comp c0) (fun _ => rho_pos ω _)
    ((continuous_lastF a).comp c0) (continuous_const (y := (0 : ℝ))) (d := ‖a‖) fun z => by
      rw [sub_zero]; exact a.norm_coe_le_norm _
  rw [mean_const _ ((continuous_rho ω).comp c0) (fun _ => rho_pos ω _), sub_zero] at h
  exact h

/-- The number of spatial links of a slice. -/
def nLinks (L : ℕ) [NeZero L] : ℝ := Fintype.card (SliceSite L × Fin 3)

/-- **Two starting slices give the same mean up to `4 #links ‖a‖/s^n`.** -/
theorem step_decay (hL : 2 ≤ L) {τ s : ℝ} (h : Infl ω τ) (hs : 1 ≤ s) (hα : τ * (s + s⁻¹ + 12) < 1)
    (a : C(SliceConfig N L, ℝ)) (U U' : SliceConfig N L) :
    |avgF ω n a U - avgF ω n a U'| ≤ 4 * nLinks L * ‖a‖ / s ^ n := by
  let ℓ : Lk n L → ℝ := fun i => if i.1 = Fin.last n then 2 * ‖a‖ else 0
  have hℓ0 : ∀ k, 0 ≤ ℓ k := fun k => by simp only [ℓ]; split_ifs <;> positivity
  have hℓ : OscBound (X := fun _ : Lk n L => SUN N) (lastF n a) ℓ := by
    intro i z z' hz
    simp only [ℓ]
    split_ifs with hi
    · have h1 : |lastF n a z| ≤ ‖a‖ := a.norm_coe_le_norm _
      have h2 : |lastF n a z'| ≤ ‖a‖ := a.norm_coe_le_norm _
      exact (abs_sub _ _).trans (by linarith)
    · have : cut N n L z (Fin.last n) = cut N n L z' (Fin.last n) := by
        funext x j
        exact hz _ fun h' => hi (h' ▸ rfl)
      unfold lastF
      rw [this, sub_self, abs_zero]
  have hm : mass (wt s) ℓ = nLinks L * (2 * ‖a‖) := by
    unfold mass
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (Fin.last n)]
    · simp [ℓ, wt, nLinks]
    · intro t _ ht
      simp [ℓ, ht]
    · simp
  have := slab_decay (n := n) ω hL h hs hα (continuous_lastF a) hℓ hℓ0 (still n U) (still n U')
  rw [hm] at this
  exact this.trans (le_of_eq (by ring))

/-! ## The second eigenvalue -/

theorem two_copies {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f h p : C(X, ℝ)} (h1 : ∫ x, f x * f x ∂μ = 1) (h2 : ∫ x, h x * h x ∂μ = 1)
    (h3 : ∫ x, f x * h x ∂μ = 0) {A B : ℝ} (hb : ∀ x y, |A * (f x * h y - h x * f y)| ≤ B * (p x * p y)) :
    2 * A ^ 2 ≤ B ^ 2 * (∫ x, p x * p x ∂μ) ^ 2 := by
  have hI : ∀ F : X × X → ℝ, Continuous F → Integrable F (μ.prod μ) := fun F hF => int_cont _ hF
  have e1 : ∫ q : X × X, (A * (f q.1 * h q.2 - h q.1 * f q.2)) ^ 2 ∂(μ.prod μ) = 2 * A ^ 2 := by
    have e : ∀ q : X × X, (A * (f q.1 * h q.2 - h q.1 * f q.2)) ^ 2 =
        A ^ 2 * (((f q.1 * f q.1) * (h q.2 * h q.2) + (h q.1 * h q.1) * (f q.2 * f q.2)) -
          2 * ((f q.1 * h q.1) * (f q.2 * h q.2))) := fun q => by ring
    simp only [e]
    rw [integral_const_mul, integral_sub (hI _ (by fun_prop)) (hI _ (by fun_prop)),
      integral_add (hI _ (by fun_prop)) (hI _ (by fun_prop)), integral_const_mul,
      integral_prod_mul (fun x => f x * f x) fun x => h x * h x, integral_prod_mul (fun x => h x * h x) fun x => f x * f x,
      integral_prod_mul (fun x => f x * h x) fun x => f x * h x, h1, h2, h3]
    ring
  have e2 : ∫ q : X × X, (B * (p q.1 * p q.2)) ^ 2 ∂(μ.prod μ) = B ^ 2 * (∫ x, p x * p x ∂μ) ^ 2 := by
    have e : ∀ q : X × X, (B * (p q.1 * p q.2)) ^ 2 = B ^ 2 * ((p q.1 * p q.1) * (p q.2 * p q.2)) := fun q => by ring
    simp only [e]
    rw [integral_const_mul, integral_prod_mul (fun x => p x * p x) fun x => p x * p x, sq (∫ x, p x * p x ∂μ)]
  rw [← e1, ← e2]
  refine integral_mono (hI _ (by fun_prop)) (hI _ (by fun_prop)) fun q => ?_
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb q.1 q.2) 2

/-- **The second eigenvalue**: `(|κ|/λ · s)^n` is bounded. -/
theorem eigen_bounded (hL : 2 ≤ L) {τ s : ℝ} (h : Infl ω τ) (hs : 1 ≤ s) (hα : τ * (s + s⁻¹ + 12) < 1) {lam κ : ℝ}
    {Ω η : L2 (sliceHaar N L)} (hl : 0 < lam) (hκ : κ ≠ 0) (hΩ1 : ‖Ω‖ = 1) (hη1 : ‖η‖ = 1)
    (hΩ : transferW ω L Ω = lam • Ω) (hη : transferW ω L η = κ • η) (ho : inner ℝ Ω η = 0)
    (hle : ∀ g, ‖transferW ω L g‖ ≤ lam * ‖g‖) : ∃ C : ℝ, ∀ n : ℕ, (|κ| / lam * s) ^ n ≤ C := by
  have hs0 : 0 < s := by linarith
  obtain ⟨f, hf, hfe⟩ := exists_continuous_eigen (sliceHaar N L) (kernelW ω L) hl.ne' hΩ
  obtain ⟨g, hg, hge⟩ := exists_continuous_eigen (sliceHaar N L) (kernelW ω L) hκ hη
  have i1 : ∫ x, f x * f x ∂sliceHaar N L = 1 := by
    rw [← inner_cls, hf, real_inner_self_eq_norm_sq, hΩ1]; norm_num
  have i2 : ∫ x, g x * g x ∂sliceHaar N L = 1 := by
    rw [← inner_cls, hg, real_inner_self_eq_norm_sq, hη1]; norm_num
  have i3 : ∫ x, f x * g x ∂sliceHaar N L = 0 := by rw [← inner_cls, hf, hg, ho]
  set a := overS ω f with ha
  set b := overS ω g with hb
  set Q := 8 * nLinks L * ‖a‖ * ‖b‖ with hQ
  have hn0 : 0 ≤ nLinks L := Nat.cast_nonneg _
  have hQ0 : 0 ≤ Q := by positivity
  set σ := ‖cls (sliceHaar N L) (sC ω L)‖ ^ 2 with hσ
  refine ⟨Q * σ, fun n => ?_⟩
  set p := (act (sliceHaar N L) (kernelW ω L))^[n] (sC ω L) with hp
  have hpU : ∀ U, sliceW ω U * ((act (sliceHaar N L) (kernelS ω L))^[n] 1) U = p U := fun U =>
    congrArg (fun F : C(SliceConfig N L, ℝ) => F U) (iterate_kernelS_one ω (L := L) n).1
  have hstep : ∀ {f : C(SliceConfig N L, ℝ)} {κ : ℝ}, κ ≠ 0 → act (sliceHaar N L) (kernelW ω L) f = κ • f → ∀ U,
      κ ^ n * f U = p U * avgF ω n (overS ω f) U := fun {f κ} hκ hf U => by
    have h1 := iterate_eigen (sliceHaar N L) (eigen_kernelS ω hκ hf) n U
    rw [mean_step] at h1
    have h2 : sliceW ω U * overS ω f U = f U :=
      congrArg (fun F : C(SliceConfig N L, ℝ) => F U) (sC_mul_overS ω f)
    rw [← hpU, ← h2]
    linear_combination (-(sliceW ω U)) * h1
  have hppos : ∀ U, 0 < p U := fun U => by
    rw [← hpU]; exact mul_pos (sliceW_pos ω U) (iterate_one_pos ω U)
  have hbd : ∀ U V, |lam ^ n * κ ^ n * (f U * g V - g U * f V)| ≤ Q / s ^ n * (p U * p V) := fun U V => by
    have e : lam ^ n * κ ^ n * (f U * g V - g U * f V) =
        p U * p V * (avgF ω n a U * (avgF ω n b V - avgF ω n b U) + avgF ω n b U * (avgF ω n a U - avgF ω n a V)) := by
      have h1 := hstep hl.ne' hfe U
      have h2 := hstep hl.ne' hfe V
      have h3 := hstep hκ hge U
      have h4 := hstep hκ hge V
      calc lam ^ n * κ ^ n * (f U * g V - g U * f V) =
          (lam ^ n * f U) * (κ ^ n * g V) - (κ ^ n * g U) * (lam ^ n * f V) := by ring
        _ = _ := by rw [h1, h2, h3, h4]; ring
    have h5 := step_decay (n := n) ω hL h hs hα b V U
    have h6 := step_decay (n := n) ω hL h hs hα a U V
    have h7 := abs_avgF_le (n := n) ω a U
    have h8 := abs_avgF_le (n := n) ω b U
    have hpp := mul_pos (hppos U) (hppos V)
    rw [e, abs_mul, abs_of_pos hpp, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hpp.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul h7 h5 (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul h8 h6 (abs_nonneg _) (norm_nonneg _))).trans (le_of_eq ?_)
    rw [hQ]; ring
  have h2 := two_copies (sliceHaar N L) i1 i2 i3 hbd
  have h3 : ∫ x, p x * p x ∂sliceHaar N L ≤ lam ^ (2 * n) * σ := by
    rw [← inner_cls, real_inner_self_eq_norm_sq, hσ, mul_comm 2 n, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_cls_iterate_le (sliceHaar N L) (kernelW ω L) hl.le hle _ n) 2
  have h4 : 0 ≤ ∫ x, p x * p x ∂sliceHaar N L := integral_nonneg fun x => mul_self_nonneg _
  have hln : 0 < lam ^ n := pow_pos hl n
  have hsn : 0 < s ^ n := pow_pos hs0 n
  have h5 : (lam ^ n * |κ| ^ n) ^ 2 ≤ (Q / s ^ n * (lam ^ (2 * n) * σ)) ^ 2 := by
    have h6 : (lam ^ n * κ ^ n) ^ 2 ≤ (Q / s ^ n) ^ 2 * (lam ^ (2 * n) * σ) ^ 2 :=
      (by nlinarith [sq_nonneg (lam ^ n * κ ^ n)] : (lam ^ n * κ ^ n) ^ 2 ≤ 2 * (lam ^ n * κ ^ n) ^ 2).trans
        (h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h4 h3 2) (sq_nonneg _)))
    rw [mul_pow (Q / s ^ n), ← abs_pow κ n, mul_pow, sq_abs, ← mul_pow]
    exact h6
  have h7 := abs_le_of_sq_le_sq h5 (by positivity)
  rw [abs_of_nonneg (by positivity)] at h7
  rw [mul_pow, div_pow, div_mul_eq_mul_div, div_le_iff₀ hln]
  have h8 : lam ^ n * (|κ| ^ n * s ^ n) ≤ lam ^ n * (Q * σ * lam ^ n) := by
    have h9 := mul_le_mul_of_nonneg_right h7 hsn.le
    have e : Q / s ^ n * (lam ^ (2 * n) * σ) * s ^ n = lam ^ n * (Q * σ * lam ^ n) := by
      rw [two_mul, pow_add]; field_simp
    rw [e] at h9
    linarith
  exact le_of_mul_le_mul_left h8 hln

/-- **The ratio of the 4D transfer operator from the influence of one plaquette**: `1/s` whenever `τ (s + 1/s + 12) < 1`. -/
theorem infl_hasRatio (hL : 2 ≤ L) {τ s : ℝ} (h : Infl ω τ) (hs : 1 ≤ s) (hα : τ * (s + s⁻¹ + 12) < 1) :
    HasRatio (transferW ω L) s⁻¹ := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hs0 : 0 < s := by linarith
  obtain ⟨c, hc, hKc⟩ := kernelW_ge ω L
  have hsy := kerOp_symm (sliceHaar N L) (kernelW_symm (L := L) ω)
  obtain ⟨r₀, -, hr₀, lam, Ω, hl, hΩ1, hΩ, hf⟩ := exists_hasRatio_symm (sliceHaar N L) (kernelW_symm ω) hc hKc
  refine hasRatio_of_eigen_symm (kerOp_compact (sliceHaar N L) (kernelW ω L)) hsy hl hr₀ (inv_nonneg.2 hs0.le)
    hΩ1 hΩ hf fun κ η hκ hη1 hη ho => ?_
  obtain ⟨C, hC⟩ := eigen_bounded ω hL h hs hα hl hκ hΩ1 hη1 hΩ hη ho (norm_le_of_ratio hsy hl hr₀.le hΩ1 hΩ hf)
  have h1 : |κ| / lam * s ≤ 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hcon).eventually (eventually_gt_atTop C)).exists
    exact absurd (hC n) (not_le.2 hn)
  rw [div_mul_eq_mul_div, div_le_one hl] at h1
  rw [inv_mul_eq_div, le_div_iff₀ hs0]
  exact h1

/-- **The rate at influence `τ`**: `1/(2 - 14 τ)`. -/
theorem infl_hasRatio_explicit (hL : 2 ≤ L) {τ : ℝ} (h : Infl ω τ) (hτ : 14 * τ < 1) :
    HasRatio (transferW ω L) (2 - 14 * τ)⁻¹ := by
  have h0 := h.nonneg
  refine infl_hasRatio ω hL h (by linarith) ?_
  have hs : 0 < 2 - 14 * τ := by linarith
  have e : 2 - 14 * τ + (2 - 14 * τ)⁻¹ ≤ 2 + (1 - 14 * τ) ^ 2 := by
    rw [← le_sub_iff_add_le', inv_le_iff_one_le_mul₀ hs]
    nlinarith [mul_nonneg (sq_nonneg (1 - 14 * τ)) (by linarith : 0 ≤ 1 - 14 * τ)]
  calc τ * (2 - 14 * τ + (2 - 14 * τ)⁻¹ + 12) ≤ τ * (14 + (1 - 14 * τ) ^ 2) := mul_le_mul_of_nonneg_left (by linarith) h0
    _ < 1 := by nlinarith [mul_nonneg h0 (by linarith : 0 ≤ 1 - 14 * τ), sq_nonneg (1 - 14 * τ)]

/-- **A volume-uniform gap of the 4D theory from the influence of one plaquette**: `14 τ < 1`. -/
theorem uniformGapW_of_infl {τ : ℝ} (h : Infl ω τ) (hτ : 14 * τ < 1) : UniformGapW ω := by
  have hs : 1 < 2 - 14 * τ := by linarith
  refine ⟨Real.log (2 - 14 * τ), Real.log_pos hs, 2, fun L _ hL => ?_⟩
  rw [Real.exp_neg, Real.exp_log (by linarith)]
  exact infl_hasRatio_explicit ω hL h hτ

/-! ## The influence from the floor of the weight -/

theorem exists_range {φ : SUN N → ℝ} (hφ : Continuous φ) {d : ℝ} (hd : ∀ g g', |φ g - φ g'| ≤ d) :
    ∃ c, ∀ g, c ≤ φ g ∧ φ g ≤ c + d := by
  obtain ⟨g₀, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨(1 : SUN N), trivial⟩ hφ.continuousOn
  exact ⟨φ g₀, fun g => ⟨hmin (Set.mem_univ g), by linarith [(abs_le.1 (hd g g₀)).2]⟩⟩

/-- **For any weight with values in `[c, 1]` the influence is at most `(1 - c)/(1 + c)`** (ym_gap's `tilt_two`). -/
theorem infl_floor : Infl ω ((1 - ω.c) / (1 + ω.c)) := by
  intro l _ a b φ d hφ hd
  have hd0 : 0 ≤ d := (abs_nonneg _).trans (hd 1 1)
  have hc0 := ω.c_pos
  rcases ω.c_le_one.eq_or_lt with hc1 | hc1
  · have hw : ∀ g, ω.w g = 1 := fun g => le_antisymm (ω.hi g) (hc1 ▸ ω.lo g)
    simp [hw, hc1]
  obtain ⟨c₀, hc₀⟩ := exists_range hφ hd
  set Q : SUN N → ℝ := fun g => (l.map fun s => ω.w (g * s)).prod with hQ
  have hQc : Continuous Q := by
    simp only [hQ]
    exact continuous_list_prod _ fun s _ => ω.cont.comp (by fun_prop)
  have hQpos : ∀ g, 0 < Q g := fun g => List.prod_pos fun x hx => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
    exact ω.w_pos _
  have hWc : Continuous fun g => ω.w (g * a) * Q g := (ω.cont.comp (by fun_prop)).mul hQc
  obtain ⟨g₁, _, h1⟩ := isCompact_univ.exists_isMinOn ⟨(1 : SUN N), trivial⟩ hWc.continuousOn
  obtain ⟨g₂, _, h2⟩ := isCompact_univ.exists_isMaxOn ⟨(1 : SUN N), trivial⟩ hWc.continuousOn
  have hhc : Continuous fun g => ω.w (g * b) / ω.w (g * a) :=
    (ω.cont.comp (by fun_prop)).div (ω.cont.comp (by fun_prop)) fun g => (ω.w_pos _).ne'
  have ht := tilt_two (sunHaar N) (g := φ) (W := fun g => ω.w (g * a) * Q g) (h := fun g => ω.w (g * b) / ω.w (g * a))
    hφ.measurable hWc.measurable hhc.measurable (m := ω.c) (M := ω.c⁻¹) hd0 hc0
    (hc1.trans (one_lt_inv_iff₀.2 ⟨hc0, hc1⟩)) (mul_pos (ω.w_pos (g₁ * a)) (hQpos g₁)) hc₀
    (fun g => ⟨h1 (Set.mem_univ g), h2 (Set.mem_univ g)⟩) fun g => by
      have ha := ω.w_pos (g * a)
      constructor
      · rw [le_div_iff₀ ha]
        nlinarith [ω.lo (g * b), ω.hi (g * a)]
      · rw [div_le_iff₀ ha, inv_mul_eq_div, le_div_iff₀ hc0]
        nlinarith [ω.hi (g * b), ω.lo (g * a), ω.w_pos (g * b)]
  have e : ∀ g, ω.w (g * b) / ω.w (g * a) * (ω.w (g * a) * Q g) = ω.w (g * b) * Q g := fun g => by
    have := (ω.w_pos (g * a)).ne'
    field_simp
  simp only [e] at ht
  have hsq : (Real.sqrt ω.c⁻¹ - Real.sqrt ω.c) / (Real.sqrt ω.c⁻¹ + Real.sqrt ω.c) = (1 - ω.c) / (1 + ω.c) := by
    have h3 := Real.sqrt_pos.2 hc0
    have h4 := Real.sq_sqrt hc0.le
    rw [Real.sqrt_inv]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    rw [h4]
  rw [hsq] at ht
  rw [abs_sub_comm]
  unfold mean
  rw [mul_comm _ d]
  exact ht

/-! ## Wilson's weight -/

/-- `14 tanh β < 1` at `β ≤ 1/14`, `tanh β = (1 - c)/(1 + c)` with `c = e^{-2β}`. -/
theorem floor_fourteenth (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 14) :
    14 * ((1 - (wilson N hβ).c) / (1 + (wilson N hβ).c)) < 1 := by
  show 14 * ((1 - Real.exp (-(2 * β))) / (1 + Real.exp (-(2 * β)))) < 1
  have hpos := Real.exp_pos (-(2 * β))
  have hE : 13 / 15 < Real.exp (-(2 * β)) := by
    refine lt_of_lt_of_le ?_ (Real.exp_le_exp.2 (by linarith : -(1 / 7 : ℝ) ≤ -(2 * β)))
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    refine lt_of_pow_lt_pow_left₀ 7 (by norm_num) ?_
    rw [← Real.exp_nat_mul, show ((7 : ℕ) : ℝ) * (1 / 7) = 1 by norm_num]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  rw [← mul_div_assoc, div_lt_one (by linarith)]
  linarith

/-- **The lattice mass gap of 4D `SU(N)` Wilson theory for `0 ≤ β ≤ 1/14`, uniform in the volume**, every `N`. -/
theorem uniformGap_fourteenth (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 14) : UniformGap N β := by
  rw [← uniformGapW_wilson_iff hβ]
  exact uniformGapW_of_infl _ (infl_floor _) (floor_fourteenth N hβ h)

end RH.SpectralWeight

#print axioms RH.SpectralWeight.infl_hasRatio
#print axioms RH.SpectralWeight.uniformGapW_of_infl
#print axioms RH.SpectralWeight.infl_floor
#print axioms RH.SpectralWeight.uniformGap_fourteenth
