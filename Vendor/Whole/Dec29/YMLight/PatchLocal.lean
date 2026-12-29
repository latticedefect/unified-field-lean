import Vendor.Whole.Dec29.YMLight.Entry
import Vendor.Whole.Dec25.PatchGap.PatchRatio

/-!
# The slab-loss forgetting in local form, and the box from any forgetting of the first slice (light layer)

Tom, 2026-12-29: "Local slab-loss forgetting. Prove PatchGap's forgetting with a volume-free constant, closing the box between influence 1/14
and 1/4".

**Where the volume came from.** PatchGap's `slab_forget_patch` bounds the change of the mean of a function of the last slice when the first slice
goes from `U` to `U'` by `2 (chgC)⁻² r⁻¹ ‖a‖ rⁿ`, `chgC = c^{3L³}`. The covariance bound under it, `cov_decay`, does not see the volume. The factor
comes only from the change of the weight `chg ω y y'`, a product of one ratio `w(·y'⁻¹)/w(·y⁻¹)` per link of the first slice. A link that does not
change contributes `1`.

**(A) The local forgetting, proved.**
* **`chg_local`**: if `U` and `U'` agree off a set `E` of links, `c^{|E|} ≤ chg ≤ c^{−|E|}`.
* **`slab_forget_patch_gen`**: PatchGap's argument with any bound `κ ≤ chg ≤ κ⁻¹`: the change of the mean is at most `2κ⁻² r⁻¹ ‖a‖ r^{n+1}`.
* **`slab_forget_local`**: so a change of the first slice on `E` moves the mean by at most `2 c^{−2|E|} r⁻¹ ‖a‖ r^{n+1}`. For one link, **`slab_forget_one`**,
  the constant `2c⁻² r⁻¹` does not see the volume.
* **`slab_forget_poly`**: any change of the first slice moves it by at most `3L³ · 2c⁻² r⁻¹ ‖a‖ r^{n+1}`, link by link. A factor polynomial in `L`
  replaces `c^{−6L³}`.

**(B) The box from any forgetting of the first slice, proved.** DoublingDefect's chain (`endD_one_link`, `endD_cross`, `cross_ratio`,
`trace_doubling`) uses its Dobrushin forgetting only through one estimate. In the slab with the last slice `V` fixed, the mean of a function of a
set `Λ` of links (each of oscillation `ℓ`) moves by at most `D·|Λ|ℓ` when the first slice changes. That is **`EndForget ω L n D`**.
* **`endD_one_link_gen`**, **`endD_cross_gen`**, **`cross_ratio_gen`**, **`trace_doubling_gen`**: from `EndForget ω L (n + 1) D`,
  `(Tr T^{n+1})² ≤ e^{3L³ · 24 c⁻¹² D} Tr T^{2(n+1)}`.
* **`defW_le_of_forget`**, **`defB_le_of_forget`**: the box `n + 1` has defect at most `24(n + 1)³ · 24 c⁻¹² Dₙ`, `Dₙ` the forgetting rate of the
  slab of `n + 1` steps over the slice of side `2(n + 1)`.
* **`eventually_defB_small_of_forget`**: if `(n + 1)³ Dₙ → 0`, the box is pure at every large side.

**(C) What is left for the box between influence `1/14` and `1/4`.** `EndForget` from slab losses: `cov_decay` applied to the slab with both ends
fixed, with the losses of its cells (`SlabLoss` with the last slice frozen), one link of the first slice at a time as in (A). That gives
`Dₙ ≤ 3L³ · C rⁿ`, and `(n + 1)³ · (n + 1)³ rⁿ → 0` does the rest. Two inputs are not here: the cov_decay plumbing for the slab with both ends fixed,
and the losses of a weight's cells near the crossover. The tree computes the losses only for Wilson's weight (`loss_space`, `loss_time`, up to
`β = 2/5`).

**What it teaches.** PatchGap's criterion fails to give a box only because its proof changes the whole first slice at once. Changed link by
link, the slab-loss forgetting costs one constant per link, and a polynomial in the side is beaten by `rⁿ`. The box chain needs nothing from
Dobrushin except a forgetting rate. So the criterion with 6 neighbours, which reaches `β = 2/5` for Wilson's weight, will give a box as soon as its
forgetting is shown with the last slice fixed. The count of 14 neighbours is not intrinsic to the box; it was a feature of the proof.

**What is not trivial and what is.** `slab_forget_patch_gen` is PatchGap's proof with the constant made a parameter, and `chg_local` is the
observation that unchanged links contribute `1`. The telescoping is SameTable-style induction. The (B) chain is DoublingDefect's with the
Dobrushin estimate replaced by the hypothesis. `EndForget` from slab losses is not proved.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.YMLight

open MeasureTheory Filter Topology StatementsV3 Function Finset RH.SpectralWeight RH.TransferOperator RH.HurwitzGauge RH.PatchGap

variable {N L : ℕ} [NeZero L] (ω : PlaqWeight N)

/-! ## (A) The local slab-loss forgetting -/

theorem ratio_bounds (a b : SUN N) : ω.c ≤ ω.w a / ω.w b ∧ ω.w a / ω.w b ≤ ω.c⁻¹ := by
  have hc := ω.c_pos
  constructor
  · rw [le_div_iff₀ (ω.w_pos _)]
    exact (mul_le_of_le_one_right hc.le (ω.hi _)).trans (ω.lo _)
  · rw [div_le_iff₀ (ω.w_pos _), inv_mul_eq_div, le_div_iff₀ hc]
    exact (mul_le_of_le_one_left hc.le (ω.hi _)).trans (ω.lo _)

/-- **The change of the weight is bounded by the links that change.** -/
theorem chg_local {n : ℕ} (U U' : SliceConfig N L) (E : Finset (SliceSite L × Fin 3))
    (hE : ∀ e ∉ E, U e.1 e.2 = U' e.1 e.2) (z : Lk (n + 1) L → SUN N) :
    ω.c ^ E.card ≤ chg ω (still (n + 1) U) (still (n + 1) U') z ∧
      chg ω (still (n + 1) U) (still (n + 1) U') z ≤ (ω.c ^ E.card)⁻¹ := by
  have hc := ω.c_pos
  have hprod : chg ω (still (n + 1) U) (still (n + 1) U') z =
      ∏ e ∈ E, ω.w (z ((0 : Fin (n + 1)).succ, e) * (U' e.1 e.2)⁻¹) / ω.w (z ((0 : Fin (n + 1)).succ, e) * (U e.1 e.2)⁻¹) := by
    rw [chg_apply]
    unfold chgF
    refine (Finset.prod_subset (Finset.subset_univ E) fun e _ he => ?_).symm
    show ω.w (z ((0 : Fin (n + 1)).succ, e) * (U' e.1 e.2)⁻¹) / ω.w (z ((0 : Fin (n + 1)).succ, e) * (U e.1 e.2)⁻¹) = 1
    rw [hE e he, div_self (ω.w_pos _).ne']
  rw [hprod]
  constructor
  · calc ω.c ^ E.card = ∏ _e ∈ E, ω.c := by rw [Finset.prod_const]
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => hc.le) fun e _ => (ratio_bounds ω _ _).1
  · calc _ ≤ ∏ _e ∈ E, ω.c⁻¹ := Finset.prod_le_prod (fun e _ => (div_pos (ω.w_pos _) (ω.w_pos _)).le)
          fun e _ => (ratio_bounds ω _ _).2
      _ = _ := by rw [Finset.prod_const, inv_pow]

/-- **PatchGap's forgetting with the bound of the change as a parameter.** -/
theorem slab_forget_patch_gen (hL : 3 ≤ L) {δt δs : ℝ} (ht : 0 ≤ δt) (hs : 0 ≤ δs) (h1 : 2 * δt + 4 * δs < 1)
    (h : SlabLoss ω L δt δs) (n : ℕ) (a : C(SliceConfig N L, ℝ)) (U U' : SliceConfig N L) {κ : ℝ} (hκ0 : 0 < κ)
    (hb : ∀ z : Lk (n + 1) L → SUN N, κ ≤ chg ω (still (n + 1) U) (still (n + 1) U') z ∧
      chg ω (still (n + 1) U) (still (n + 1) U') z ≤ κ⁻¹) :
    |avgF ω (n + 1) a U - avgF ω (n + 1) a U'| ≤ 2 * (κ⁻¹) ^ 2 * (patchR δt δs)⁻¹ * ‖a‖ * patchR δt δs ^ (n + 1) := by
  set r := patchR δt δs with hr
  set C := κ⁻¹ with hC
  have hq0 : 0 < ((24 : ℕ) : ℝ) ^ 2 / ((24 : ℕ) ^ 2 + (1 - (2 * δt + 4 * δs))) := by
    have : 0 < 1 - (2 * δt + 4 * δs) := by linarith
    positivity
  have hr0 : 0 < r := Real.sqrt_pos.2 hq0
  have hr2 : r ^ 2 = ((24 : ℕ) : ℝ) ^ 2 / ((24 : ℕ) ^ 2 + (1 - (2 * δt + 4 * δs))) := Real.sq_sqrt hq0.le
  have ha := norm_nonneg a
  set y : Lk (n + 1) L → SUN N := still (n + 1) U with hy
  set y' : Lk (n + 1) L → SUN N := still (n + 1) U' with hy'
  set μ := pr (sunHaar N) (Lk (n + 1) L) with hμ
  set ρ := slabW ω y with hρ
  set H := chg ω y y' with hH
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
  set M' := ∫ z, H z * ρ.w z ∂μ with hM'
  have hMM : κ * M ≤ M' := by
    rw [hM, hM', ← integral_const_mul]
    exact integral_mono (int_c _ (by fun_prop)) (int_c _ (by fun_prop)) fun z =>
      mul_le_mul_of_nonneg_right (hb z).1 (ρ.pos z).le
  have hM'0 : 0 < M' := (mul_pos hκ0 hM0).trans_le hMM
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
  have b1 : ∫ z, H z ^ 2 * ρ.w z ∂μ ≤ C ^ 2 * M := by
    rw [hM, ← integral_const_mul]
    refine integral_mono (int_c _ (by fun_prop)) (int_c _ (by fun_prop)) fun z => mul_le_mul_of_nonneg_right ?_ (ρ.pos z).le
    exact pow_le_pow_left₀ (hκ0.le.trans (hb z).1) (hb z).2 2
  have b2 : ∫ z, ψ z ^ 2 * ρ.w z ∂μ ≤ (2 * ‖a‖) ^ 2 * M := by
    rw [hM, ← integral_const_mul]
    refine integral_mono (int_c _ (by fun_prop)) (int_c _ (by fun_prop)) fun z => mul_le_mul_of_nonneg_right ?_ (ρ.pos z).le
    have h2 : |ψ z| ≤ 2 * ‖a‖ := by
      rw [eψ]
      have h3 : |φ z| ≤ ‖a‖ := a.norm_coe_le_norm _
      have h4 := abs_avgF_le (n := n + 1) ω a U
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
  have hC0 : 0 < C := inv_pos.2 hκ0
  have b4 : |avgF ω (n + 1) a U' - m| * M' ≤ C * (r ^ n * (2 * ‖a‖)) * M := by
    refine abs_le_of_sq_le_sq' (a := |avgF ω (n + 1) a U' - m| * M') ?_ (by positivity) |>.2
    rw [mul_pow, sq_abs]; exact b3
  have b5 : |avgF ω (n + 1) a U' - m| * (κ * M) ≤ C * (r ^ n * (2 * ‖a‖)) * M :=
    (mul_le_mul_of_nonneg_left hMM (abs_nonneg _)).trans b4
  have b6 : |avgF ω (n + 1) a U' - m| * κ ≤ C * (r ^ n * (2 * ‖a‖)) :=
    le_of_mul_le_mul_right (by linarith : _ * M ≤ _ * M) hM0
  rw [abs_sub_comm]
  have b7 : |avgF ω (n + 1) a U' - m| ≤ C * (r ^ n * (2 * ‖a‖)) * C := by
    rw [hC, ← div_eq_mul_inv _ κ, le_div_iff₀ hκ0]; exact b6
  refine b7.trans (le_of_eq ?_)
  have e : r ^ (n + 1) = r ^ n * r := pow_succ r n
  rw [e]
  have hrr : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0.ne'
  linear_combination (-(2 * C ^ 2 * ‖a‖ * r ^ n)) * hrr

/-- **The local slab-loss forgetting**: a change of the first slice on the links `E` moves the mean by at most `2 c^{−2|E|} r⁻¹ ‖a‖ r^{n+1}`. -/
theorem slab_forget_local (hL : 3 ≤ L) {δt δs : ℝ} (ht : 0 ≤ δt) (hs : 0 ≤ δs) (h1 : 2 * δt + 4 * δs < 1) (h : SlabLoss ω L δt δs)
    (n : ℕ) (a : C(SliceConfig N L, ℝ)) (U U' : SliceConfig N L) (E : Finset (SliceSite L × Fin 3))
    (hE : ∀ e ∉ E, U e.1 e.2 = U' e.1 e.2) :
    |avgF ω (n + 1) a U - avgF ω (n + 1) a U'| ≤
      2 * (ω.c⁻¹) ^ (2 * E.card) * (patchR δt δs)⁻¹ * ‖a‖ * patchR δt δs ^ (n + 1) := by
  have h2 := slab_forget_patch_gen ω hL ht hs h1 h n a U U' (pow_pos ω.c_pos E.card) (chg_local ω U U' E hE)
  have e : ((ω.c ^ E.card)⁻¹) ^ 2 = (ω.c⁻¹) ^ (2 * E.card) := by rw [← inv_pow, ← pow_mul, mul_comm]
  rwa [e] at h2

/-- **One link of the first slice: a constant that does not see the volume.** -/
theorem slab_forget_one (hL : 3 ≤ L) {δt δs : ℝ} (ht : 0 ≤ δt) (hs : 0 ≤ δs) (h1 : 2 * δt + 4 * δs < 1) (h : SlabLoss ω L δt δs)
    (n : ℕ) (a : C(SliceConfig N L, ℝ)) (U U' : SliceConfig N L) (e₀ : SliceSite L × Fin 3)
    (hE : ∀ e, e ≠ e₀ → U e.1 e.2 = U' e.1 e.2) :
    |avgF ω (n + 1) a U - avgF ω (n + 1) a U'| ≤ 2 * (ω.c⁻¹) ^ 2 * (patchR δt δs)⁻¹ * ‖a‖ * patchR δt δs ^ (n + 1) := by
  have h2 := slab_forget_local ω hL ht hs h1 h n a U U' {e₀} fun e he => hE e fun h' => he (h' ▸ Finset.mem_singleton_self e₀)
  rwa [Finset.card_singleton, mul_one] at h2

/-- **Any change of the first slice**: at most `3L³ · 2c⁻² r⁻¹ ‖a‖ r^{n+1}`, one link at a time. -/
theorem slab_forget_poly (hL : 3 ≤ L) {δt δs : ℝ} (ht : 0 ≤ δt) (hs : 0 ≤ δs) (h1 : 2 * δt + 4 * δs < 1) (h : SlabLoss ω L δt δs)
    (n : ℕ) (a : C(SliceConfig N L, ℝ)) (U U' : SliceConfig N L) :
    |avgF ω (n + 1) a U - avgF ω (n + 1) a U'| ≤
      nLinks L * (2 * (ω.c⁻¹) ^ 2 * (patchR δt δs)⁻¹ * ‖a‖ * patchR δt δs ^ (n + 1)) := by
  classical
  set B := 2 * (ω.c⁻¹) ^ 2 * (patchR δt δs)⁻¹ * ‖a‖ * patchR δt δs ^ (n + 1) with hB
  let W : Finset (SliceSite L × Fin 3) → SliceConfig N L := fun T x i => if (x, i) ∈ T then U' x i else U x i
  have key : ∀ T : Finset (SliceSite L × Fin 3), |avgF ω (n + 1) a U - avgF ω (n + 1) a (W T)| ≤ T.card * B := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have : W ∅ = U := by funext x i; simp [W]
      rw [this, sub_self, abs_zero, Finset.card_empty, Nat.cast_zero, zero_mul]
    | insert e T he ih =>
      have h2 := slab_forget_one ω hL ht hs h1 h n a (W T) (W (insert e T)) e fun e' he' => by
        show (if (e'.1, e'.2) ∈ T then U' e'.1 e'.2 else U e'.1 e'.2) =
          if (e'.1, e'.2) ∈ insert e T then U' e'.1 e'.2 else U e'.1 e'.2
        simp [Finset.mem_insert, he']
      rw [Finset.card_insert_of_notMem he]
      push_cast
      calc |avgF ω (n + 1) a U - avgF ω (n + 1) a (W (insert e T))|
          ≤ |avgF ω (n + 1) a U - avgF ω (n + 1) a (W T)| + |avgF ω (n + 1) a (W T) - avgF ω (n + 1) a (W (insert e T))| :=
            abs_sub_le _ _ _
        _ ≤ T.card * B + B := add_le_add ih h2
        _ = (T.card + 1) * B := by ring
  have h2 := key Finset.univ
  have hW : W Finset.univ = U' := by funext x i; simp [W]
  rw [hW, Finset.card_univ] at h2
  exact h2

/-! ## (B) The box from any forgetting of the first slice -/

/-- **The first slice forgotten in the slab with the last slice fixed**, at the rate `D` for functions of a few links next to the last slice. -/
def EndForget (ω : PlaqWeight N) (L : ℕ) [NeZero L] (n : ℕ) (D : ℝ) : Prop :=
  ∀ (V U U' : SliceConfig N L) (φ : (Lk n L → SUN N) → ℝ), Continuous φ → ∀ (Λ : Finset (Lk n L)) (ℓ : ℝ), 0 ≤ ℓ →
    (∀ i ∈ Λ, n ≤ i.1.val + 1) →
    (∀ i ∈ Λ, ∀ z z' : Lk n L → SUN N, (∀ k, k ≠ i → z k = z' k) → |φ z - φ z'| ≤ ℓ) →
    (∀ i ∉ Λ, ∀ z z' : Lk n L → SUN N, (∀ k, k ≠ i → z k = z' k) → φ z = φ z') →
    |mean (Measure.pi fun _ : Lk n L => sunHaar N) (fun z => rhoV ω V (ov (later n L) (still n U) z))
        (fun z => φ (ov (later n L) (still n U) z)) -
      mean (Measure.pi fun _ : Lk n L => sunHaar N) (fun z => rhoV ω V (ov (later n L) (still n U') z))
        (fun z => φ (ov (later n L) (still n U') z))| ≤ D * (Λ.card * ℓ)

variable {n : ℕ}

/-- **One link of the last slice, from any forgetting rate.** -/
theorem endD_one_link_gen {D : ℝ} (hD : 0 ≤ D) (hf : EndForget ω L n D) (U U' : SliceConfig N L) {V V' : SliceConfig N L}
    {e : SliceSite L × Fin 3} (hV : ∀ x i, (x, i) ≠ e → V x i = V' x i) :
    endD ω n U V' * endD ω n U' V ≤ Real.exp (24 * (ω.c⁻¹) ^ 12 * D) * (endD ω n U' V' * endD ω n U V) := by
  classical
  have hc0 := ω.c_pos
  set K := (ω.c⁻¹) ^ 6 with hK
  have hK0 : 0 < K := by positivity
  set i₀ : Lk n L := (Fin.last n, e.1, e.2) with hi₀
  set φ : (Lk n L → SUN N) → ℝ := fun z => rhoV ω V' z / rhoV ω V z with hφ
  have hφc : Continuous φ := (continuous_rhoV ω V').div (continuous_rhoV ω V) fun z => (rhoV_pos ω V z).ne'
  have hoff : ∀ z : Lk n L → SUN N, ∀ k, k ≠ i₀ →
      ov (early n L) (still n V) z k = ov (early n L) (still n V') z k := fun z k hk => by
    unfold ov
    split_ifs with hk1
    · rfl
    · have ht : k.1 = Fin.last n := by
        by_contra hne; exact hk1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)
      refine hV k.2.1 k.2.2 fun h' => hk ?_
      rw [hi₀, ← h', ← ht]
  have hform : ∀ z, φ z = (∏ p ∈ star i₀, ω.w (hl p (ov (early n L) (still n V') z))) /
      ∏ p ∈ star i₀, ω.w (hl p (ov (early n L) (still n V) z)) := fun z => rho_ratio ω (hoff z)
  have hb : ∀ z, K⁻¹ ≤ φ z ∧ φ z ≤ K := fun z => by
    rw [hform]
    obtain ⟨a1, a2⟩ := prod_star_bounds ω i₀ (ov (early n L) (still n V') z)
    obtain ⟨b1, b2⟩ := prod_star_bounds ω i₀ (ov (early n L) (still n V) z)
    have hb0 : 0 < ∏ p ∈ star i₀, ω.w (hl p (ov (early n L) (still n V) z)) := lt_of_lt_of_le (by positivity) b1
    have hKi : K⁻¹ = ω.c ^ 6 := by rw [hK, inv_pow, inv_inv]
    constructor
    · rw [le_div_iff₀ hb0, hKi]
      exact (mul_le_of_le_one_right (by positivity) b2).trans a1
    · rw [div_le_iff₀ hb0]
      calc _ ≤ 1 := a2
        _ = K * ω.c ^ 6 := by rw [← hKi, mul_inv_cancel₀ hK0.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left b1 hK0.le
  set Λ : Finset (Lk n L) := (star i₀).biUnion lks with hΛ
  have hcard : (Λ.card : ℝ) ≤ 24 := by
    have h1 : Λ.card ≤ (star i₀).card * 4 := Finset.card_biUnion_le_card_mul _ _ 4 fun p _ => card_lks_le p
    have h2 : Λ.card ≤ 24 := h1.trans (by have := card_star_le i₀; omega)
    exact_mod_cast h2
  have hin : ∀ k ∈ Λ, ∀ z z' : Lk n L → SUN N, (∀ j, j ≠ k → z j = z' j) → |φ z - φ z'| ≤ K := fun k _ z z' _ => by
    have h1 := hb z
    have h2 := hb z'
    have h3 : 0 < K⁻¹ := by positivity
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hout : ∀ k ∉ Λ, ∀ z z' : Lk n L → SUN N, (∀ j, j ≠ k → z j = z' j) → φ z = φ z' := fun k hk z z' hz => by
    rw [hform, hform]
    have h1 : ∀ W : SliceConfig N L, ∏ p ∈ star i₀, ω.w (hl p (ov (early n L) (still n W) z)) =
        ∏ p ∈ star i₀, ω.w (hl p (ov (early n L) (still n W) z')) := fun W => Finset.prod_congr rfl fun p hp => by
      congr 1
      refine hl_congr p fun j hj => ?_
      have hjk : j ≠ k := fun h' => hk (h' ▸ Finset.mem_biUnion.2 ⟨p, hp, hj⟩)
      unfold ov
      split_ifs
      · exact hz j hjk
      · rfl
    rw [h1, h1]
  have hdepth : ∀ k ∈ Λ, n ≤ k.1.val + 1 := fun k hk => by
    obtain ⟨p, hp, hkp⟩ := Finset.mem_biUnion.1 hk
    have hip := (Finset.mem_filter.1 hp).2
    rcases p with c | c
    · simp only [lks, Finset.mem_insert, Finset.mem_singleton] at hip hkp
      have hlast : c.1.val + 1 = n := by
        rcases hip with hip | hip
        · have h1 := congrArg (fun j : Lk n L => j.1.val) hip
          simp only [hi₀, upL, Fin.val_last, Fin.val_succ] at h1
          omega
        · have h1 := congrArg (fun j : Lk n L => j.1.val) hip
          simp only [hi₀, loL, Fin.val_last, Fin.val_castSucc] at h1
          have := c.1.isLt
          omega
      rcases hkp with hkp | hkp
      · rw [hkp]; simp only [upL, Fin.val_succ]; omega
      · rw [hkp]; simp only [loL, Fin.val_castSucc]; omega
    · obtain ⟨m, -, hm⟩ := Finset.mem_image.1 hip
      obtain ⟨m', -, hm'⟩ := Finset.mem_image.1 hkp
      have h1 : k.1 = Fin.last n := by
        rw [← hm', sEdge_time, ← sEdge_time c m, hm]
      rw [h1]; simp
  have hdec := hf V U U' φ hφc Λ K hK0.le hdepth hin hout
  have hmean : ∀ U : SliceConfig N L, mean (Measure.pi fun _ : Lk n L => sunHaar N)
      (fun z => rhoV ω V (ov (later n L) (still n U) z)) (fun z => φ (ov (later n L) (still n U) z)) =
      endD ω n U V' / endD ω n U V := fun U => by
    unfold mean endD
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    exact div_mul_cancel₀ _ (rhoV_pos ω V _).ne'
  have hlow : K⁻¹ ≤ endD ω n U' V' / endD ω n U' V := by
    rw [le_div_iff₀ (endD_pos ω U' V), endD, endD, ← integral_const_mul]
    refine integral_mono (integrable_cont _ (continuous_const.mul ((continuous_rhoV ω V).comp (continuous_ov _ _))))
      (integrable_cont _ ((continuous_rhoV ω V').comp (continuous_ov _ _))) fun z => ?_
    exact (le_div_iff₀ (rhoV_pos ω V _)).1 (hb _).1
  rw [hmean, hmean] at hdec
  set A := endD ω n U V' / endD ω n U V with hA
  set B := endD ω n U' V' / endD ω n U' V with hB
  have h1 : A ≤ B + 24 * K * D := by
    have h2 := (abs_le.1 hdec).2
    have h3 : D * (Λ.card * K) ≤ 24 * K * D := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hK0.le) hD
      linarith
    linarith
  have h2 : 24 * K * D ≤ B * (24 * (ω.c⁻¹) ^ 12 * D) := by
    have e : 24 * K * D = K⁻¹ * (24 * (ω.c⁻¹) ^ 12 * D) := by
      rw [show (ω.c⁻¹) ^ 12 = K * K by rw [hK]; ring]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hlow (by positivity)
  have hB0 : 0 < B := lt_of_lt_of_le (by positivity) hlow
  have h3 : A ≤ B * Real.exp (24 * (ω.c⁻¹) ^ 12 * D) := by
    have := Real.add_one_le_exp (24 * (ω.c⁻¹) ^ 12 * D)
    nlinarith
  have p1 := endD_pos ω (n := n) U V
  have p2 := endD_pos ω (n := n) U' V
  rw [hA, div_le_iff₀ p1, hB] at h3
  calc endD ω n U V' * endD ω n U' V ≤
        endD ω n U' V' / endD ω n U' V * Real.exp (24 * (ω.c⁻¹) ^ 12 * D) * endD ω n U V * endD ω n U' V :=
        mul_le_mul_of_nonneg_right h3 p2.le
    _ = _ := by field_simp

/-- **The cross ratio of the slab with both ends fixed, from any forgetting rate.** -/
theorem endD_cross_gen {D : ℝ} (hD : 0 ≤ D) (hf : EndForget ω L n D) (U U' V V' : SliceConfig N L) :
    endD ω n U V' * endD ω n U' V ≤ Real.exp (nLinks L * (24 * (ω.c⁻¹) ^ 12 * D)) * (endD ω n U' V' * endD ω n U V) := by
  classical
  set θ := 24 * (ω.c⁻¹) ^ 12 * D with hθ
  let W : Finset (SliceSite L × Fin 3) → SliceConfig N L := fun T x i => if (x, i) ∈ T then V' x i else V x i
  have key : ∀ T : Finset (SliceSite L × Fin 3), endD ω n U (W T) * endD ω n U' V ≤
      Real.exp (T.card * θ) * (endD ω n U' (W T) * endD ω n U V) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have : W ∅ = V := by funext x i; simp [W]
      rw [this]; simp only [Finset.card_empty, Nat.cast_zero, zero_mul, Real.exp_zero, one_mul]
      exact le_of_eq (mul_comm _ _)
    | insert e T he ih =>
      have h1 := endD_one_link_gen ω hD hf U U' (V := W T) (V' := W (insert e T)) (e := e) fun x i hx => by
        simp [W, hx]
      rw [Finset.card_insert_of_notMem he]
      have e1 : Real.exp (((T.card + 1 : ℕ) : ℝ) * θ) = Real.exp θ * Real.exp (T.card * θ) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [e1]
      exact cross_step (endD_pos ω U (W T)) (endD_pos ω U' (W T)) (endD_pos ω U' V) (endD_pos ω U' (W (insert e T)))
        (Real.exp_pos _) h1 ih
  have h1 := key Finset.univ
  have hW : W Finset.univ = V' := by funext x i; simp [W]
  rw [hW, Finset.card_univ] at h1
  exact h1

/-- **The cross ratio of `n + 1` steps of the transfer operator, from any forgetting rate.** -/
theorem cross_ratio_gen {D : ℝ} (hD : 0 ≤ D) (hf : EndForget ω L (n + 1) D) (U U' V V' : SliceConfig N L) :
    iter (sliceHaar N L) (kernelW ω L) n (U, V') * iter (sliceHaar N L) (kernelW ω L) n (U', V) ≤
      Real.exp (nLinks L * (24 * (ω.c⁻¹) ^ 12 * D)) *
        (iter (sliceHaar N L) (kernelW ω L) n (U', V') * iter (sliceHaar N L) (kernelW ω L) n (U, V)) := by
  set E := Real.exp (nLinks L * (24 * (ω.c⁻¹) ^ 12 * D)) with hE
  have hT : ∀ V V' : SliceConfig N L, iter (sliceHaar N L) (kernelT ω L) n (U, V') * iter (sliceHaar N L) (kernelT ω L) n (U', V) ≤
      E * (iter (sliceHaar N L) (kernelT ω L) n (U', V') * iter (sliceHaar N L) (kernelT ω L) n (U, V)) := fun V V' => by
    simp only [iter_kernelT, iter_kernelS]
    exact cross_scale (sliceW_pos ω U) (sliceW_pos ω U') (sliceW_pos ω V) (sliceW_pos ω V')
      (endD_cross_gen ω hD hf U U' V V')
  exact cross_of_average (gaugeHaar N L) (r := sliceRotate) continuous_rotate_swap (iter_kernelW ω) hT V V'

/-- **The doubling of the time extent, from any forgetting rate**: `(Tr T^{n+1})² ≤ e^{3L³ · 24 c⁻¹² D} Tr T^{2(n+1)}`. -/
theorem trace_doubling_gen {D : ℝ} (hD : 0 ≤ D) (hf : EndForget ω L (n + 1) D) :
    cyclic (sliceHaar N L) (kernelW ω L) (n + 1) ^ 2 ≤
      Real.exp (nLinks L * (24 * (ω.c⁻¹) ^ 12 * D)) * cyclic (sliceHaar N L) (kernelW ω L) (n + n + 1 + 1) :=
  trace_of_cross (sliceHaar N L) n fun U U' V V' => cross_ratio_gen ω hD hf U U' V V'

theorem nLinks_double (n : ℕ) : nLinks (2 * (n + 1)) = 24 * ((n + 1 : ℕ) : ℝ) ^ 3 := by
  unfold nLinks
  simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, ZMod.card, Finset.prod_const, Finset.card_univ]
  push_cast; ring

/-- **The box defect from any forgetting rate**: `defW ω n ≤ 24(n + 1)³ · 24 c⁻¹² D`. -/
theorem defW_le_of_forget {D : ℝ} (hD : 0 ≤ D) (hf : EndForget ω (2 * (n + 1)) (n + 1) D) :
    RH.BoxPurity.defW ω n ≤ 24 * ((n + 1 : ℕ) : ℝ) ^ 3 * (24 * (ω.c⁻¹) ^ 12 * D) := by
  have : NeZero (2 * (n + 1)) := ⟨by omega⟩
  have hd := trace_doubling_gen (L := 2 * (n + 1)) ω hD hf
  rw [nLinks_double, RH.BoxPurity.cyclic_congr _ _ (show n + n + 1 + 1 = 2 * (n + 1) by ring)] at hd
  set θ := 24 * ((n + 1 : ℕ) : ℝ) ^ 3 * (24 * (ω.c⁻¹) ^ 12 * D)
  set A := cyclic (sliceHaar N (2 * (n + 1))) (kernelW ω (2 * (n + 1))) (n + 1) with hA
  set B := cyclic (sliceHaar N (2 * (n + 1))) (kernelW ω (2 * (n + 1))) (2 * (n + 1)) with hB
  have hA0 : 0 < A := RH.BoxPurity.cyclic_pos _ (kernelW_pos ω) n
  have h1 : Real.exp (-θ) ≤ B / A ^ 2 := by
    rw [le_div_iff₀ (pow_pos hA0 2), Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos θ)]
    exact hd
  have h2 := Real.add_one_le_exp (-θ)
  show 1 - B / A ^ 2 ≤ θ
  linarith

end RH.YMLight

namespace RH.YMLight

open Filter Topology RH.HurwitzGauge

variable (ω : PlaqWeight 2)

/-- **SameTable's box defect from any forgetting rate**, through the bridge. -/
theorem defB_le_of_forget {n : ℕ} {D : ℝ} (hD : 0 ≤ D) (hf : EndForget ω (2 * (n + 1)) (n + 1) D) :
    RH.SameTable.defB ω (n + 1) ≤ 24 * ((n + 1 : ℕ) : ℝ) ^ 3 * (24 * (ω.c⁻¹) ^ 12 * D) := by
  rw [defB_eq_defW]
  exact defW_le_of_forget ω hD hf

/-- **A forgetting rate faster than the volume makes the box pure at every large side.** -/
theorem eventually_defB_small_of_forget (D : ℕ → ℝ) (hD : ∀ n, 0 ≤ D n)
    (hf : ∀ n, 1 ≤ n → EndForget ω (2 * (n + 1)) (n + 1) (D n))
    (hlim : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 3 * D n) atTop (𝓝 0)) :
    ∀ᶠ L in atTop, RH.SameTable.defB ω L ≤ 1 / 100 := by
  have ht := hlim.const_mul (24 * (24 * (ω.c⁻¹) ^ 12))
  rw [mul_zero] at ht
  have h2 : ∀ᶠ n : ℕ in atTop, RH.SameTable.defB ω (n + 1) ≤ 1 / 100 := by
    filter_upwards [ht.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num)), eventually_ge_atTop 1] with n hn hn1
    refine (defB_le_of_forget ω (hD n) (hf n hn1)).trans (le_of_eq_of_le ?_ hn)
    ring
  obtain ⟨M, hM⟩ := eventually_atTop.1 h2
  filter_upwards [eventually_ge_atTop (M + 1)] with L hL
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  exact hM n (by omega)

end RH.YMLight
