import Vendor.Whole.Dec25.PatchGap.SlabCells

/-!
# The ratio of the 4D transfer operator from the loss of a plaquette taken as a unit

* `SlabLoss ω L δt δs`: on every slab over a slice of side `L`, with any slice `0`, each time plaquette has the patch loss `δt` and each
  spatial plaquette the patch loss `δs` (`PatchLoss`, `PatchDecay.lean`).
* `slab_forget_patch`: so two starting slices give the same mean after `n` steps up to `C ‖a‖ r^n`, `r = √(576/(576 + 1 - 2 δt - 4 δs))`.
* **`patch_hasRatio`**: if `2 δt + 4 δs < 1`, the transfer operator of the 4D lattice has the ratio `r` at the side `L`, for `L ≥ 3`.
* **`uniformGapW_of_slabLoss`**: so a loss `2 δt + 4 δs < 1` at every side gives `UniformGapW ω`.

`eigen_bounded_of_decay` is `RH.SpectralWeight.eigen_bounded` with the decay as a hypothesis; its proof is the one there.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.PatchGap

open MeasureTheory StatementsV3 Filter Topology Function Finset RH.SpectralWeight RH.TransferOperator RH.HurwitzGauge

variable {N L : ℕ} [NeZero L] (ω : PlaqWeight N)

/-- **The losses of the plaquettes of the slabs over a slice of side `L`.** -/
def SlabLoss (L : ℕ) [NeZero L] (δt δs : ℝ) : Prop :=
  ∀ (n : ℕ) (y : Lk n L → SUN N) (p : Cl n L), PatchLoss (sunHaar N) (slabW ω y) (cellS p) (cellD δt δs p)

/-- The ratio. -/
def patchR (δt δs : ℝ) : ℝ := Real.sqrt ((24 : ℕ) ^ 2 / ((24 : ℕ) ^ 2 + (1 - (2 * δt + 4 * δs))))

/-! ## Changing the first slice -/

theorem cont_quot {I : Type*} (i : I) (a b : SUN N) : Continuous fun z : I → SUN N => ω.w (z i * a) / ω.w (z i * b) := by
  have h : ∀ c : SUN N, Continuous fun z : I → SUN N => z i * c := fun c => by fun_prop
  exact (ω.cont.comp (h a)).div (ω.cont.comp (h b)) fun _ => (ω.w_pos _).ne'

/-- The change of the weight of the slab when the slice `0` goes from `y` to `y'`: a function of the slice `1`. -/
def chgF {n : ℕ} (y y' : Lk (n + 1) L → SUN N) (z : Lk (n + 1) L → SUN N) : ℝ :=
  ∏ e : SliceSite L × Fin 3, ω.w (z ((0 : Fin (n + 1)).succ, e) * (y' (0, e))⁻¹) / ω.w (z ((0 : Fin (n + 1)).succ, e) * (y (0, e))⁻¹)

theorem continuous_chgF {n : ℕ} (y y' : Lk (n + 1) L → SUN N) : Continuous (chgF ω y y') :=
  continuous_finsetProd _ fun e _ => cont_quot ω ((0 : Fin (n + 1)).succ, e) (y' (0, e))⁻¹ (y (0, e))⁻¹

def chg {n : ℕ} (y y' : Lk (n + 1) L → SUN N) : C(Lk (n + 1) L → SUN N, ℝ) := ⟨chgF ω y y', continuous_chgF ω y y'⟩

theorem chg_apply {n : ℕ} (y y' z : Lk (n + 1) L → SUN N) : chg ω y y' z = chgF ω y y' z := rfl

section change

variable {n : ℕ} (y y' z : Lk (n + 1) L → SUN N)

theorem ov_succ (t : Fin (n + 1)) (e : SliceSite L × Fin 3) : ov (later (n + 1) L) y z (t.succ, e) = z (t.succ, e) :=
  if_pos (mem_later.2 (Fin.succ_ne_zero t))

theorem ov_zero (e : SliceSite L × Fin 3) : ov (later (n + 1) L) y z (0, e) = y (0, e) :=
  if_neg fun h => mem_later.1 h rfl

theorem hl_space (c : Fin (n + 1) × SliceSite L × Fin 3) :
    hl (Sum.inr c : Cl (n + 1) L) (ov (later (n + 1) L) y' z) = hl (Sum.inr c) (ov (later (n + 1) L) y z) :=
  hl_congr _ fun j hj => by
    obtain ⟨k, -, rfl⟩ := mem_image.1 hj
    have : sEdge c k = (c.1.succ, (sEdge c k).2) := Prod.ext (sEdge_time c k) rfl
    rw [this, ov_succ, ov_succ]

theorem hl_time_zero (e : SliceSite L × Fin 3) :
    hl (Sum.inl (0, e) : Cl (n + 1) L) (ov (later (n + 1) L) y z) = z ((0 : Fin (n + 1)).succ, e) * (y (0, e))⁻¹ := by
  have h1 := ov_succ y z 0 e
  have h2 := ov_zero y z e
  show ov (later (n + 1) L) y z ((0 : Fin (n + 1)).succ, e) * (ov (later (n + 1) L) y z (0, e))⁻¹ = _
  rw [h1, h2]

theorem hl_time_succ (t : Fin n) (e : SliceSite L × Fin 3) :
    hl (Sum.inl (t.succ, e) : Cl (n + 1) L) (ov (later (n + 1) L) y' z) = hl (Sum.inl (t.succ, e)) (ov (later (n + 1) L) y z) := by
  have h1 := fun y : Lk (n + 1) L → SUN N => ov_succ y z t.succ e
  have h2 := fun y : Lk (n + 1) L → SUN N => ov_succ y z t.castSucc e
  show ov (later (n + 1) L) y' z (t.succ.succ, e) * (ov (later (n + 1) L) y' z (t.castSucc.succ, e))⁻¹ =
    ov (later (n + 1) L) y z (t.succ.succ, e) * (ov (later (n + 1) L) y z (t.castSucc.succ, e))⁻¹
  rw [h1, h1, h2, h2]

theorem slabW_split : (slabW ω y).w z = ((∏ e : SliceSite L × Fin 3, ω.w (hl (Sum.inl (0, e) : Cl (n + 1) L) (ov (later (n + 1) L) y z))) *
    ∏ t : Fin n, ∏ e : SliceSite L × Fin 3, ω.w (hl (Sum.inl (t.succ, e) : Cl (n + 1) L) (ov (later (n + 1) L) y z))) *
      ∏ c : Fin (n + 1) × SliceSite L × Fin 3, ω.w (hl (Sum.inr c : Cl (n + 1) L) (ov (later (n + 1) L) y z)) := by
  rw [slabW_apply, Fintype.prod_sum_type, Fintype.prod_prod_type, Fin.prod_univ_succ]

theorem slabW_chg : (slabW ω y').w z = chg ω y y' z * (slabW ω y).w z := by
  rw [slabW_split, slabW_split, prod_congr rfl fun c _ => congrArg ω.w (hl_space y y' z c),
    prod_congr rfl fun t _ => prod_congr rfl fun e _ => congrArg ω.w (hl_time_succ y y' z t e), ← mul_assoc, ← mul_assoc]
  congr 2
  rw [chg_apply]
  unfold chgF
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  rw [hl_time_zero, hl_time_zero, div_mul_cancel₀ _ (ω.w_pos _).ne']

end change

/-- The bound of the change, with no dependence on the number of steps. -/
def chgC (L : ℕ) [NeZero L] : ℝ := ω.c ^ Fintype.card (SliceSite L × Fin 3)

theorem chgC_pos : 0 < chgC ω L := pow_pos ω.c_pos _

theorem chgC_le_one : chgC ω L ≤ 1 := pow_le_one₀ ω.c_pos.le ω.c_le_one

theorem chg_bounds {n : ℕ} (y y' z : Lk (n + 1) L → SUN N) : chgC ω L ≤ chg ω y y' z ∧ chg ω y y' z ≤ (chgC ω L)⁻¹ := by
  have hc := ω.c_pos
  constructor
  · rw [chg_apply]
    unfold chgF
    calc chgC ω L = ∏ _e : SliceSite L × Fin 3, ω.c := by rw [prod_const, card_univ]; rfl
      _ ≤ _ := prod_le_prod (fun _ _ => hc.le) fun e _ => by
          rw [le_div_iff₀ (ω.w_pos _)]
          exact (mul_le_of_le_one_right hc.le (ω.hi _)).trans (ω.lo _)
  · rw [chg_apply]
    unfold chgF
    calc _ ≤ ∏ _e : SliceSite L × Fin 3, ω.c⁻¹ := prod_le_prod (fun e _ => (div_pos (ω.w_pos _) (ω.w_pos _)).le) fun e _ => by
          rw [div_le_iff₀ (ω.w_pos _), inv_mul_eq_div, le_div_iff₀ hc]
          exact (mul_le_of_le_one_left hc.le (ω.hi _)).trans (ω.lo _)
      _ = _ := by rw [prod_const, card_univ, inv_pow]; rfl

theorem chg_free {n : ℕ} (y y' : Lk (n + 1) L → SUN N) (i : Lk (n + 1) L) (hi : 2 ≤ i.1.val) : Free i (chg ω y y') := fun z g => by
  rw [chg_apply, chg_apply]
  unfold chgF
  refine prod_congr rfl fun e _ => ?_
  rw [update_of_ne]
  intro h
  rw [← h] at hi
  simp at hi

/-! ## The first slice is forgotten -/

/-- **Two starting slices give the same mean up to `C ‖a‖ r^n`**, `C` independent of `n`. -/
theorem slab_forget_patch (hL : 3 ≤ L) {δt δs : ℝ} (ht : 0 ≤ δt) (hs : 0 ≤ δs) (h1 : 2 * δt + 4 * δs < 1) (h : SlabLoss ω L δt δs)
    (n : ℕ) (a : C(SliceConfig N L, ℝ)) (U U' : SliceConfig N L) :
    |avgF ω n a U - avgF ω n a U'| ≤ 2 * ((chgC ω L)⁻¹) ^ 2 * (patchR δt δs)⁻¹ * ‖a‖ * patchR δt δs ^ n := by
  set r := patchR δt δs with hr
  set C := (chgC ω L)⁻¹ with hC
  have hc0 := chgC_pos (L := L) ω
  have hC1 : 1 ≤ C := (one_le_inv₀ hc0).2 (chgC_le_one ω)
  have hq0 : 0 < ((24 : ℕ) : ℝ) ^ 2 / ((24 : ℕ) ^ 2 + (1 - (2 * δt + 4 * δs))) := by
    have : 0 < 1 - (2 * δt + 4 * δs) := by linarith
    positivity
  have hr0 : 0 < r := Real.sqrt_pos.2 hq0
  have hr2 : r ^ 2 = ((24 : ℕ) : ℝ) ^ 2 / ((24 : ℕ) ^ 2 + (1 - (2 * δt + 4 * δs))) := Real.sq_sqrt hq0.le
  have hr1 : r ≤ 1 := by
    rw [hr]; unfold patchR
    have : 0 < 1 - (2 * δt + 4 * δs) := by linarith
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    rw [one_pow, div_le_one (by positivity)]; linarith
  have ha := norm_nonneg a
  rcases n with - | n
  · have h2 := abs_avgF_le (n := 0) ω a U
    have h3 := abs_avgF_le (n := 0) ω a U'
    have h4 : 1 ≤ C ^ 2 * r⁻¹ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC1) ((one_le_inv₀ hr0).2 hr1)
    rw [pow_zero, mul_one]
    calc _ ≤ |avgF ω 0 a U| + |avgF ω 0 a U'| := abs_sub _ _
      _ ≤ 2 * 1 * ‖a‖ := by linarith
      _ ≤ 2 * (C ^ 2 * r⁻¹) * ‖a‖ := by gcongr
      _ = _ := by ring
  · set y : Lk (n + 1) L → SUN N := still (n + 1) U with hy
    set y' : Lk (n + 1) L → SUN N := still (n + 1) U' with hy'
    set μ := pr (sunHaar N) (Lk (n + 1) L) with hμ
    set ρ := slabW ω y with hρ
    set H := chg ω y y' with hH
    -- the last slice is free
    have hlast : ∀ (y z : Lk (n + 1) L → SUN N), lastF (n + 1) a (ov (later (n + 1) L) y z) = lastF (n + 1) a z := fun y z => by
      unfold lastF
      congr 1
      funext x i
      show ov _ y z _ = z _
      unfold ov
      rw [if_pos (mem_later.2 (by simp [Fin.last]))]
    set φ : C(Lk (n + 1) L → SUN N, ℝ) := ⟨lastF (n + 1) a, continuous_lastF a⟩ with hφ
    set M := ∫ z, ρ.w z ∂μ with hM
    have hM0 : 0 < M := int_pos μ ρ.w.continuous ρ.pos
    set m := avgF ω (n + 1) a U with hm
    have em : m * M = ∫ z, φ z * ρ.w z ∂μ := by
      rw [hm]; unfold avgF mean
      simp only [hlast]
      exact div_mul_cancel₀ _ hM0.ne'
    set ψ : C(Lk (n + 1) L → SUN N, ℝ) := φ - ContinuousMap.const _ m with hψ
    have eψ : ∀ z, ψ z = φ z - m := fun z => rfl
    have cρ := ρ.w.continuous
    have h0 : ∫ z, ψ z * ρ.w z ∂μ = 0 := by
      simp only [eψ, sub_mul]
      rw [integral_sub (int_c _ (by fun_prop)) (int_c _ (by fun_prop)), integral_const_mul, ← em, ← hM, sub_self]
    -- the other mean
    set M' := ∫ z, H z * ρ.w z ∂μ with hM'
    have hMM : chgC ω L * M ≤ M' := by
      rw [hM, hM', ← integral_const_mul]
      exact integral_mono (int_c _ (by fun_prop)) (int_c _ (by fun_prop)) fun z =>
        mul_le_mul_of_nonneg_right (chg_bounds ω y y' z).1 (ρ.pos z).le
    have hM'0 : 0 < M' := (mul_pos hc0 hM0).trans_le hMM
    have em' : (avgF ω (n + 1) a U' - m) * M' = ∫ z, H z * ψ z * ρ.w z ∂μ := by
      have e1 : avgF ω (n + 1) a U' * M' = ∫ z, φ z * (H z * ρ.w z) ∂μ := by
        unfold avgF mean
        simp only [hlast]
        have e2 : ∀ z, rho ω (ov (later (n + 1) L) (still (n + 1) U') z) = H z * ρ.w z := fun z => slabW_chg ω y y' z
        simp only [e2]
        exact div_mul_cancel₀ _ hM'0.ne'
      rw [sub_mul, e1, hM', ← integral_const_mul, ← integral_sub (int_c _ (by fun_prop)) (int_c _ (by fun_prop))]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [eψ]; ring
    -- the covariance
    have hdeep : Deep (fun i : Lk (n + 1) L => i.1.val) (n + 1) ψ := fun j hj z g => by
      rw [eψ, eψ]
      congr 1
      show a (cut N (n + 1) L (update z j g) (Fin.last (n + 1))) = a (cut N (n + 1) L z (Fin.last (n + 1)))
      congr 1
      funext x i
      show update z j g _ = z _
      refine update_of_ne (fun h => ?_) _ _
      rw [← h] at hj
      simp at hj
    have hcov := cov_decay (sunHaar N) ρ (fun i : Lk (n + 1) L => i.1.val) univ cellS (cellD δt δs)
      (fun i j hij => card_le_one.2 fun p hp q hq => by
        have hp := (mem_filter.1 hp).2
        have hq := (mem_filter.1 hq).2
        exact cell_unique hL hij ⟨(mem_cellS.1 hp.1).1, (mem_cellS.1 hp.2).1⟩ ⟨(mem_cellS.1 hq.1).1, (mem_cellS.1 hq.2).1⟩)
      (fun i j hij hn => slab_splits ω y hij fun p => hn p (mem_univ p)) (fun p _ => h (n + 1) y p) (cell_sum ht hs) h1
      (fun p _ i hi j hj => cell_depth p hi hj) card_near (Nat.succ_pos n) H ψ (fun i hi => chg_free ω y y' i hi) hdeep h0
    rw [← em', ← hr2, Nat.succ_sub_one] at hcov
    have hmle := abs_avgF_le (n := n + 1) ω a U
    have b1 : ∫ z, H z ^ 2 * ρ.w z ∂μ ≤ C ^ 2 * M := by
      rw [hM, ← integral_const_mul]
      refine integral_mono (int_c _ (by fun_prop)) (int_c _ (by fun_prop)) fun z => mul_le_mul_of_nonneg_right ?_ (ρ.pos z).le
      exact pow_le_pow_left₀ (hc0.le.trans (chg_bounds ω y y' z).1) (chg_bounds ω y y' z).2 2
    have b2 : ∫ z, ψ z ^ 2 * ρ.w z ∂μ ≤ (2 * ‖a‖) ^ 2 * M := by
      rw [hM, ← integral_const_mul]
      refine integral_mono (int_c _ (by fun_prop)) (int_c _ (by fun_prop)) fun z => mul_le_mul_of_nonneg_right ?_ (ρ.pos z).le
      have h2 : |ψ z| ≤ 2 * ‖a‖ := by
        rw [eψ]
        have h3 : |φ z| ≤ ‖a‖ := a.norm_coe_le_norm _
        exact (abs_sub _ _).trans (by linarith)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have b3 : (avgF ω (n + 1) a U' - m) ^ 2 * M' ^ 2 ≤ (C * (r ^ n * (2 * ‖a‖)) * M) ^ 2 := by
      rw [← mul_pow]
      refine hcov.trans ?_
      calc _ ≤ C ^ 2 * M * ((r ^ 2) ^ n * ((2 * ‖a‖) ^ 2 * M)) :=
            mul_le_mul b1 (mul_le_mul_of_nonneg_left b2 (by positivity))
              (mul_nonneg (by positivity) (integral_nonneg fun z => mul_nonneg (sq_nonneg _) (ρ.pos z).le)) (by positivity)
        _ = _ := by rw [← pow_mul, mul_comm 2 n, pow_mul]; ring
    have b4 : |avgF ω (n + 1) a U' - m| * M' ≤ C * (r ^ n * (2 * ‖a‖)) * M := by
      refine abs_le_of_sq_le_sq' (a := |avgF ω (n + 1) a U' - m| * M') ?_ (by positivity) |>.2
      rw [mul_pow, sq_abs]; exact b3
    have b5 : |avgF ω (n + 1) a U' - m| * (chgC ω L * M) ≤ C * (r ^ n * (2 * ‖a‖)) * M :=
      (mul_le_mul_of_nonneg_left hMM (abs_nonneg _)).trans b4
    have b6 : |avgF ω (n + 1) a U' - m| * chgC ω L ≤ C * (r ^ n * (2 * ‖a‖)) :=
      le_of_mul_le_mul_right (by linarith : _ * M ≤ _ * M) hM0
    rw [abs_sub_comm]
    have b7 : |avgF ω (n + 1) a U' - m| ≤ C * (r ^ n * (2 * ‖a‖)) * C := by
      rw [hC, ← div_eq_mul_inv _ (chgC ω L), le_div_iff₀ hc0]; exact b6
    refine b7.trans (le_of_eq ?_)
    have e : r ^ (n + 1) = r ^ n * r := pow_succ r n
    rw [e]
    have hrr : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0.ne'
    linear_combination (-(2 * C ^ 2 * ‖a‖ * r ^ n)) * hrr

/-! ## The ratio -/

/-- **The second eigenvalue** from any decay of the first slice (the proof of `RH.SpectralWeight.eigen_bounded`). -/
theorem eigen_bounded_of_decay {s C₀ : ℝ} (hs0 : 0 < s) (hC₀ : 0 ≤ C₀)
    (hdec : ∀ (n : ℕ) (a : C(SliceConfig N L, ℝ)) (U U' : SliceConfig N L), |avgF ω n a U - avgF ω n a U'| ≤ C₀ * ‖a‖ / s ^ n) {lam κ : ℝ}
    {Ω η : L2 (sliceHaar N L)} (hl : 0 < lam) (hκ : κ ≠ 0) (hΩ1 : ‖Ω‖ = 1) (hη1 : ‖η‖ = 1)
    (hΩ : transferW ω L Ω = lam • Ω) (hη : transferW ω L η = κ • η) (ho : inner ℝ Ω η = 0)
    (hle : ∀ g, ‖transferW ω L g‖ ≤ lam * ‖g‖) : ∃ C : ℝ, ∀ n : ℕ, (|κ| / lam * s) ^ n ≤ C := by
  obtain ⟨f, hf, hfe⟩ := exists_continuous_eigen (sliceHaar N L) (kernelW ω L) hl.ne' hΩ
  obtain ⟨g, hg, hge⟩ := exists_continuous_eigen (sliceHaar N L) (kernelW ω L) hκ hη
  have i1 : ∫ x, f x * f x ∂sliceHaar N L = 1 := by
    rw [← inner_cls, hf, real_inner_self_eq_norm_sq, hΩ1]; norm_num
  have i2 : ∫ x, g x * g x ∂sliceHaar N L = 1 := by
    rw [← inner_cls, hg, real_inner_self_eq_norm_sq, hη1]; norm_num
  have i3 : ∫ x, f x * g x ∂sliceHaar N L = 0 := by rw [← inner_cls, hf, hg, ho]
  set a := overS ω f with ha
  set b := overS ω g with hb
  set Q := 2 * C₀ * ‖a‖ * ‖b‖ with hQ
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
    have h5 := hdec n b V U
    have h6 := hdec n a U V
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

/-- **The ratio of the 4D transfer operator from the loss of a plaquette taken as a unit.** -/
theorem patch_hasRatio (hL : 3 ≤ L) {δt δs : ℝ} (ht : 0 ≤ δt) (hs : 0 ≤ δs) (h1 : 2 * δt + 4 * δs < 1) (h : SlabLoss ω L δt δs) :
    HasRatio (transferW ω L) (patchR δt δs) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  set r := patchR δt δs with hr
  have hr0 : 0 < r := by
    have : 0 < 1 - (2 * δt + 4 * δs) := by linarith
    exact Real.sqrt_pos.2 (by positivity)
  have hs0 : 0 < r⁻¹ := inv_pos.2 hr0
  have hc0 := chgC_pos (L := L) ω
  obtain ⟨c, hc, hKc⟩ := kernelW_ge ω L
  have hsy := kerOp_symm (sliceHaar N L) (kernelW_symm (L := L) ω)
  obtain ⟨r₀, -, hr₀, lam, Ω, hl, hΩ1, hΩ, hf⟩ := exists_hasRatio_symm (sliceHaar N L) (kernelW_symm ω) hc hKc
  refine hasRatio_of_eigen_symm (kerOp_compact (sliceHaar N L) (kernelW ω L)) hsy hl hr₀ hr0.le
    hΩ1 hΩ hf fun κ η hκ hη1 hη ho => ?_
  obtain ⟨C, hC⟩ := eigen_bounded_of_decay ω hs0 (C₀ := 2 * ((chgC ω L)⁻¹) ^ 2 * r⁻¹) (by positivity)
    (fun n a U U' => (slab_forget_patch ω hL ht hs h1 h n a U U').trans (le_of_eq (by rw [← hr, inv_pow r n, div_inv_eq_mul])))
    hl hκ hΩ1 hη1 hΩ hη ho (norm_le_of_ratio hsy hl hr₀.le hΩ1 hΩ hf)
  have h2 : |κ| / lam * r⁻¹ ≤ 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hcon).eventually (eventually_gt_atTop C)).exists
    exact absurd (hC n) (not_le.2 hn)
  rw [← div_eq_mul_inv, div_le_one hr0, div_le_iff₀ hl] at h2
  exact h2

theorem patchR_lt_one {δt δs : ℝ} (h1 : 2 * δt + 4 * δs < 1) : patchR δt δs < 1 := by
  have : 0 < 1 - (2 * δt + 4 * δs) := by linarith
  unfold patchR
  rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one (by positivity)]
  linarith

theorem patchR_pos {δt δs : ℝ} (h1 : 2 * δt + 4 * δs < 1) : 0 < patchR δt δs := by
  have : 0 < 1 - (2 * δt + 4 * δs) := by linarith
  exact Real.sqrt_pos.2 (by positivity)

/-- **A volume-uniform gap of the 4D theory from the losses of its plaquettes**: `2 δt + 4 δs < 1`. -/
theorem uniformGapW_of_slabLoss {δt δs : ℝ} (ht : 0 ≤ δt) (hs : 0 ≤ δs) (h1 : 2 * δt + 4 * δs < 1)
    (h : ∀ (L : ℕ) [NeZero L], 3 ≤ L → SlabLoss ω L δt δs) : UniformGapW ω := by
  refine ⟨-Real.log (patchR δt δs), neg_pos.2 (Real.log_neg (patchR_pos h1) (patchR_lt_one h1)), 3, fun L _ hL => ?_⟩
  rw [neg_neg, Real.exp_log (patchR_pos h1)]
  exact patch_hasRatio ω hL ht hs h1 (h L hL)

end RH.PatchGap

#print axioms RH.PatchGap.slab_forget_patch
#print axioms RH.PatchGap.patch_hasRatio
#print axioms RH.PatchGap.uniformGapW_of_slabLoss
