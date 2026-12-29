import Vendor.Whole.Dec29.YMLight.PatchLocal

/-!
# The slab-loss forgetting with both ends held, and the box from slab losses (light layer)

Tom, 2026-12-29: "Local slab-loss forgetting. Prove PatchGap's forgetting with a volume-free constant, closing the box between influence 1/14
and 1/4". Part (C) of `PatchLocal.lean`.

The box chain of `PatchLocal.lean` needs `EndForget`: the first slice forgotten in the slab whose last slice is held too. Here it comes from slab
losses, by PatchGap's covariance bound `cov_decay`, one link of the first slice at a time.

* `middle`, `ends`, **`endW ω U V`**: the slab with the first slice held at `U` and the last at `V`. **`ov_ends`**: it is the weight of
  `rhoV ω V` read through `still n U`, the one in `endD`.
* `cellM`: the free links of a cell, inside `cellS`. So two links share at most one cell, a cell spans two depths, at most 24 links share a cell
  with a given one, and the losses through a link add up to at most `2δt + 4δs`, all by inclusion (`cell_unique`, `cell_depth`, `card_near`,
  `cell_sum`). **`end_splits`**: the weight factorises between links that share no cell (`slab_splits`, with both ends held).
* **`EndLoss ω L δt δs`** (named): each cell of the slab with both ends held has the patch loss `δt` (time) or `δs` (space). It is PatchGap's
  `SlabLoss` with the last slice frozen too.
* **`end_ratio_bounds`**, **`end_ratio_free`**: changing one link of the first slice multiplies the weight by a factor in `[c⁶, c⁻⁶]`
  (`rho_ratio`, `prod_star_bounds`) that reads only depths `0` and `1`.
* **`end_forget_one`**: so the mean of a function of links next to the last slice moves by at most `c⁻¹² r^{n−2} · |Λ|ℓ`. The constant does not
  see the volume.
* **`end_forget_all`**, **`endForget_of_endLoss`**: link by link, `EndForget ω L n (3L³ · c⁻¹² r^{n−2})`.
* **`eventually_defB_small_of_endLoss`**: **slab losses with `2δt + 4δs < 1`, both ends held, at every side, make the box pure at every large
  side.** `(n + 1)³ · 24(n + 1)³ c⁻¹² r^{n−1} → 0`.
* **`wilsonStop_of_endLoss`**, **`uniformGap_of_steps_endLoss`**: the end of the repaired descent for a stopped weight that meets the slab-loss
  criterion. The descent can stop at PatchGap's criterion in place of `Entered`.

**What it teaches.** The box needs only a forgetting rate, and the slab-loss criterion gives one, link by link, with a constant that does not
see the volume. The 14 of Dobrushin's count is gone from the box. What decides where the descent can stop is the size of a weight's patch losses.
For Wilson's weight they are computed up to `β = 2/5`, `a ≈ 0.1`, past the crossover `a = 1/16` (`loss_space`, `loss_time`, free last slice).

**What is not trivial and what is.** `end_forget_one` is PatchGap's covariance argument on the slab with both ends held, with the change factor
of one link in place of the whole slice. Splits, depths and counts are inclusions into PatchGap's cells. The rest is the box chain. `EndLoss` is
not proved here, for any weight. For Wilson's weight it is the computation of `loss_space`, `loss_time` with the cells at the last slice reduced to
their free links; for the weights of the Migdal–Kadanoff flow it is not computed. That is what stands between this theorem and the box between
influence `1/14` and `1/4`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.YMLight

open MeasureTheory Filter Topology StatementsV3 Function Finset RH.SpectralWeight RH.TransferOperator RH.HurwitzGauge RH.PatchGap

variable {N L : ℕ} [NeZero L] (ω : PlaqWeight N) {n : ℕ}

/-! ## Functions of a few links -/

/-- **A function of the links `Λ`** (one link of `Λ` moves it by at most `ℓ`, links outside `Λ` not at all) moves by at most `ℓ` per link of `Λ`. -/
theorem local_osc {ι X : Type*} [Fintype ι] [DecidableEq ι] (φ : (ι → X) → ℝ) (Λ : Finset ι) {ℓ : ℝ} (_hℓ : 0 ≤ ℓ)
    (hin : ∀ i ∈ Λ, ∀ z z' : ι → X, (∀ k, k ≠ i → z k = z' k) → |φ z - φ z'| ≤ ℓ)
    (hout : ∀ i ∉ Λ, ∀ z z' : ι → X, (∀ k, k ≠ i → z k = z' k) → φ z = φ z') (z z' : ι → X) :
    |φ z - φ z'| ≤ Λ.card * ℓ := by
  let W : Finset ι → ι → X := fun T k => if k ∈ T then z' k else z k
  have key : ∀ T : Finset ι, |φ z - φ (W T)| ≤ ((T ∩ Λ).card : ℝ) * ℓ := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have : W ∅ = z := by funext k; simp [W]
      rw [this, sub_self, abs_zero, Finset.empty_inter, Finset.card_empty, Nat.cast_zero, zero_mul]
    | insert e T he ih =>
      have hdiff : ∀ k, k ≠ e → W T k = W (insert e T) k := fun k hk => by simp [W, hk]
      by_cases hΛ : e ∈ Λ
      · have h2 := hin e hΛ (W T) (W (insert e T)) hdiff
        rw [Finset.insert_inter_of_mem hΛ, Finset.card_insert_of_notMem (fun h => he (Finset.mem_inter.1 h).1)]
        push_cast
        calc |φ z - φ (W (insert e T))| ≤ |φ z - φ (W T)| + |φ (W T) - φ (W (insert e T))| := abs_sub_le _ _ _
          _ ≤ _ := by linarith
      · rw [Finset.insert_inter_of_notMem hΛ, ← hout e hΛ (W T) (W (insert e T)) hdiff]
        exact ih
  have h1 := key Finset.univ
  have hW : W Finset.univ = z' := by funext k; simp [W]
  rwa [hW, Finset.univ_inter] at h1

/-- **It does not see the links outside `Λ`.** -/
theorem local_eq {ι X : Type*} [Fintype ι] [DecidableEq ι] (φ : (ι → X) → ℝ) (Λ : Finset ι)
    (hout : ∀ i ∉ Λ, ∀ z z' : ι → X, (∀ k, k ≠ i → z k = z' k) → φ z = φ z') {z z' : ι → X} (h : ∀ k ∈ Λ, z k = z' k) :
    φ z = φ z' := by
  let W : Finset ι → ι → X := fun T k => if k ∈ T then z' k else z k
  have key : ∀ T : Finset ι, φ z = φ (W T) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have : W ∅ = z := by funext k; simp [W]
      rw [this]
    | insert e T he ih =>
      have hdiff : ∀ k, k ≠ e → W T k = W (insert e T) k := fun k hk => by simp [W, hk]
      by_cases hΛ : e ∈ Λ
      · have : W T = W (insert e T) := by
          funext k
          by_cases hk : k = e
          · subst hk; simp [W, he, h k hΛ]
          · exact hdiff k hk
        rw [ih, this]
      · rw [ih]; exact hout e hΛ (W T) (W (insert e T)) hdiff
  have h1 := key Finset.univ
  have hW : W Finset.univ = z' := by funext k; simp [W]
  rwa [hW] at h1

/-! ## The slab with both ends held -/

/-- The free links of the slab with both ends held. -/
def middle (n L : ℕ) [NeZero L] : Finset (Lk n L) := univ.filter fun i => i.1 ≠ 0 ∧ i.1 ≠ Fin.last n

theorem mem_middle {i : Lk n L} : i ∈ middle n L ↔ i.1 ≠ 0 ∧ i.1 ≠ Fin.last n := by simp [middle]

/-- The two ends. -/
def ends (n : ℕ) (U V : SliceConfig N L) : Lk n L → SUN N := fun i => if i.1 = Fin.last n then V i.2.1 i.2.2 else U i.2.1 i.2.2

theorem last_ne_zero (hn : 1 ≤ n) : Fin.last n ≠ (0 : Fin (n + 1)) := fun h => by
  have := congrArg Fin.val h
  simp at this
  omega

/-- **The weight of `endD` is the slab with both ends held.** -/
theorem ov_ends (hn : 1 ≤ n) (U V : SliceConfig N L) (z : Lk n L → SUN N) :
    ov (early n L) (still n V) (ov (later n L) (still n U) z) = ov (middle n L) (ends n U V) z := by
  have hl0 := last_ne_zero hn
  funext i
  simp only [ov, early, later, middle, ends, still, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h1 : i.1 = Fin.last n
  · simp [h1, hl0]
  · by_cases h0 : i.1 = 0
    · simp [h0, h1, Ne.symm hl0]
    · simp [h0, h1]

/-- **The slab with the first slice held at `U` and the last at `V`.** -/
def endW (U V : SliceConfig N L) : Wt (SUN N) (Lk n L) where
  w := ⟨fun z => rho ω (ov (middle n L) (ends n U V) z), (continuous_rho ω).comp (continuous_ov _ _)⟩
  pos _ := rho_pos ω _

theorem endW_apply (U V : SliceConfig N L) (z : Lk n L → SUN N) :
    (endW (n := n) ω U V).w z = ∏ p : Cl n L, ω.w (hl p (ov (middle n L) (ends n U V) z)) := rfl

/-- The free links of a cell. -/
def cellM (p : Cl n L) : Finset (Lk n L) := (lks p).filter fun i => i ∈ middle n L

theorem cellM_sub (p : Cl n L) : cellM p ⊆ cellS p := fun i hi => by
  have h := Finset.mem_filter.1 hi
  exact mem_cellS.2 ⟨h.1, (mem_middle.1 h.2).1⟩

theorem cellM_free (U V : SliceConfig N L) {p : Cl n L} {i : Lk n L} (hi : i ∉ cellM p) :
    Free i fun z : Lk n L → SUN N => ω.w (hl p (ov (middle n L) (ends n U V) z)) := fun z g => by
  show ω.w (hl p (ov (middle n L) (ends n U V) (update z i g))) = ω.w (hl p (ov (middle n L) (ends n U V) z))
  congr 1
  refine hl_congr p fun k hk => ?_
  unfold ov
  split_ifs with h
  · exact update_of_ne (fun h' : k = i => hi (h' ▸ Finset.mem_filter.2 ⟨hk, h⟩)) _ _
  · rfl

/-- **The weight factorises between links that share no cell**, with both ends held. -/
theorem end_splits (U V : SliceConfig N L) {i j : Lk n L} (hij : i ≠ j) (h : ∀ p : Cl n L, ¬(i ∈ cellM p ∧ j ∈ cellM p)) :
    Splits (endW ω U V) i j := fun z g k => by
  simp only [endW_apply]
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  have hF : ∀ {l : Lk n L}, l ∉ cellM p → ∀ (z : Lk n L → SUN N) (g : SUN N),
      ω.w (hl p (ov (middle n L) (ends n U V) (update z l g))) = ω.w (hl p (ov (middle n L) (ends n U V) z)) :=
    fun hl z g => cellM_free ω U V hl z g
  by_cases hi : i ∈ cellM p
  · have hj : j ∉ cellM p := fun hj => h p ⟨hi, hj⟩
    rw [hF hj, hF hj]
  · rw [update_comm hij, hF hi, hF hi, mul_comm]

/-- **The losses of the cells of the slab with both ends held** (named): `δt` for a time cell, `δs` for a spatial one. -/
def EndLoss (ω : PlaqWeight N) (L : ℕ) [NeZero L] (δt δs : ℝ) : Prop :=
  ∀ (n : ℕ) (U V : SliceConfig N L) (p : Cl n L), PatchLoss (sunHaar N) (endW (n := n) ω U V) (cellM p) (cellD δt δs p)

/-! ## One link of the first slice -/

/-- The links of the cells through a link of the first slice have depth at most `1`. -/
theorem star_first_depth (e₀ : SliceSite L × Fin 3) {p : Cl n L} (hp : p ∈ star ((0 : Fin (n + 1)), e₀.1, e₀.2))
    {j : Lk n L} (hj : j ∈ lks p) : j.1.val ≤ 1 := by
  have hip := (Finset.mem_filter.1 hp).2
  rcases p with c | c
  · simp only [lks, Finset.mem_insert, Finset.mem_singleton] at hip hj
    have hc : c.1.val = 0 := by
      rcases hip with hip | hip
      · have h1 := congrArg (fun k : Lk n L => k.1.val) hip
        simp only [upL, Fin.val_succ, Fin.val_zero] at h1
        omega
      · have h1 := congrArg (fun k : Lk n L => k.1.val) hip
        simp only [loL, Fin.val_castSucc, Fin.val_zero] at h1
        omega
    rcases hj with hj | hj
    · rw [hj]; simp only [upL, Fin.val_succ]; omega
    · rw [hj]; simp only [loL, Fin.val_castSucc]; omega
  · obtain ⟨m, -, hm⟩ := Finset.mem_image.1 hip
    have h1 := congrArg (fun k : Lk n L => k.1.val) hm
    simp only [sEdge_time, Fin.val_succ, Fin.val_zero] at h1
    omega

theorem ends_off (hn : 1 ≤ n) {U U' : SliceConfig N L} {e₀ : SliceSite L × Fin 3} (hU : ∀ e, e ≠ e₀ → U e.1 e.2 = U' e.1 e.2)
    (V : SliceConfig N L) (z : Lk n L → SUN N) :
    ∀ k, k ≠ ((0 : Fin (n + 1)), e₀.1, e₀.2) → ov (middle n L) (ends n U V) z k = ov (middle n L) (ends n U' V) z k := fun k hk => by
  unfold ov ends
  split_ifs with h1 h2 <;> try rfl
  have hk0 : k.1 = 0 := by
    by_contra h0
    exact h1 (mem_middle.2 ⟨h0, h2⟩)
  refine hU (k.2.1, k.2.2) fun he => hk ?_
  rw [Prod.ext_iff] at he
  exact Prod.ext hk0 (Prod.ext he.1 he.2)

/-- **The change of the weight under one link of the first slice**, as a ratio over the cells through it. -/
theorem end_ratio (hn : 1 ≤ n) {U U' : SliceConfig N L} {e₀ : SliceSite L × Fin 3} (hU : ∀ e, e ≠ e₀ → U e.1 e.2 = U' e.1 e.2)
    (V : SliceConfig N L) (z : Lk n L → SUN N) :
    (endW ω U' V).w z / (endW ω U V).w z =
      (∏ p ∈ star ((0 : Fin (n + 1)), e₀.1, e₀.2), ω.w (hl p (ov (middle n L) (ends n U' V) z))) /
        ∏ p ∈ star ((0 : Fin (n + 1)), e₀.1, e₀.2), ω.w (hl p (ov (middle n L) (ends n U V) z)) :=
  rho_ratio ω (ends_off hn hU V z)

theorem end_ratio_bounds (hn : 1 ≤ n) {U U' : SliceConfig N L} {e₀ : SliceSite L × Fin 3} (hU : ∀ e, e ≠ e₀ → U e.1 e.2 = U' e.1 e.2)
    (V : SliceConfig N L) (z : Lk n L → SUN N) :
    ω.c ^ 6 ≤ (endW ω U' V).w z / (endW ω U V).w z ∧ (endW ω U' V).w z / (endW ω U V).w z ≤ (ω.c ^ 6)⁻¹ := by
  rw [end_ratio ω hn hU V z]
  obtain ⟨a1, a2⟩ := prod_star_bounds ω ((0 : Fin (n + 1)), e₀.1, e₀.2) (ov (middle n L) (ends n U' V) z)
  obtain ⟨b1, b2⟩ := prod_star_bounds ω ((0 : Fin (n + 1)), e₀.1, e₀.2) (ov (middle n L) (ends n U V) z)
  have hc := ω.c_pos
  have hb0 : 0 < ∏ p ∈ star ((0 : Fin (n + 1)), e₀.1, e₀.2), ω.w (hl p (ov (middle n L) (ends n U V) z)) :=
    lt_of_lt_of_le (by positivity) b1
  constructor
  · rw [le_div_iff₀ hb0]
    exact (mul_le_of_le_one_right (by positivity) b2).trans a1
  · rw [div_le_iff₀ hb0]
    calc _ ≤ 1 := a2
      _ = (ω.c ^ 6)⁻¹ * ω.c ^ 6 := by rw [inv_mul_cancel₀ (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_left b1 (by positivity)

theorem end_ratio_free (hn : 1 ≤ n) {U U' : SliceConfig N L} {e₀ : SliceSite L × Fin 3} (hU : ∀ e, e ≠ e₀ → U e.1 e.2 = U' e.1 e.2)
    (V : SliceConfig N L) (i : Lk n L) (hi : 2 ≤ i.1.val) :
    Free i fun z => (endW ω U' V).w z / (endW ω U V).w z := fun z g => by
  simp only [end_ratio ω hn hU V]
  have h : ∀ W : SliceConfig N L, ∏ p ∈ star ((0 : Fin (n + 1)), e₀.1, e₀.2), ω.w (hl p (ov (middle n L) (ends n W V) (update z i g))) =
      ∏ p ∈ star ((0 : Fin (n + 1)), e₀.1, e₀.2), ω.w (hl p (ov (middle n L) (ends n W V) z)) := fun W =>
    prod_congr rfl fun p hp => by
      congr 1
      refine hl_congr p fun k hk => ?_
      have hk1 := star_first_depth e₀ hp hk
      unfold ov
      split_ifs
      · exact update_of_ne (fun h' : k = i => by rw [h'] at hk1; omega) _ _
      · rfl
  rw [h U', h U]

/-- **One link of the first slice, with both ends held**: the mean of a function of links next to the last slice moves by at most
`c⁻¹² r^{n−2} |Λ|ℓ`. -/
theorem end_forget_one (hL : 3 ≤ L) (hn : 2 ≤ n) {δt δs : ℝ} (ht : 0 ≤ δt) (hs : 0 ≤ δs) (h1 : 2 * δt + 4 * δs < 1)
    (hloss : EndLoss ω L δt δs) (V : SliceConfig N L) {U U' : SliceConfig N L} {e₀ : SliceSite L × Fin 3}
    (hU : ∀ e, e ≠ e₀ → U e.1 e.2 = U' e.1 e.2) (φ : (Lk n L → SUN N) → ℝ) (hφ : Continuous φ) (Λ : Finset (Lk n L)) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hΛ : ∀ i ∈ Λ, n ≤ i.1.val + 1)
    (hin : ∀ i ∈ Λ, ∀ z z' : Lk n L → SUN N, (∀ k, k ≠ i → z k = z' k) → |φ z - φ z'| ≤ ℓ)
    (hout : ∀ i ∉ Λ, ∀ z z' : Lk n L → SUN N, (∀ k, k ≠ i → z k = z' k) → φ z = φ z') :
    |mean (Measure.pi fun _ : Lk n L => sunHaar N) (endW ω U V).w φ - mean (Measure.pi fun _ : Lk n L => sunHaar N) (endW ω U' V).w φ| ≤
      (ω.c⁻¹) ^ 12 * patchR δt δs ^ (n - 2) * (Λ.card * ℓ) := by
  classical
  have hn1 : 1 ≤ n := by omega
  set r := patchR δt δs with hr
  have hq0 : 0 < ((24 : ℕ) : ℝ) ^ 2 / ((24 : ℕ) ^ 2 + (1 - (2 * δt + 4 * δs))) := by
    have : 0 < 1 - (2 * δt + 4 * δs) := by linarith
    positivity
  have hr2 : r ^ 2 = ((24 : ℕ) : ℝ) ^ 2 / ((24 : ℕ) ^ 2 + (1 - (2 * δt + 4 * δs))) := Real.sq_sqrt hq0.le
  have hc := ω.c_pos
  set μ := pr (sunHaar N) (Lk n L) with hμ
  set ρ := endW (n := n) ω U V with hρ
  set κ := ω.c ^ 6 with hκ
  have hκ0 : 0 < κ := by positivity
  set O := (Λ.card : ℝ) * ℓ with hO
  have hO0 : 0 ≤ O := by positivity
  have cρ := ρ.w.continuous
  have cρ' := (endW (n := n) ω U' V).w.continuous
  set H : C(Lk n L → SUN N, ℝ) := ⟨fun z => (endW ω U' V).w z / (endW ω U V).w z,
    cρ'.div cρ fun z => (ρ.pos z).ne'⟩ with hH
  have eH : ∀ z, (endW (n := n) ω U' V).w z = H z * ρ.w z := fun z => by
    show _ = (endW ω U' V).w z / (endW ω U V).w z * (endW ω U V).w z
    rw [div_mul_cancel₀ _ ((endW ω U V).pos z).ne']
  have hb : ∀ z, κ ≤ H z ∧ H z ≤ κ⁻¹ := fun z => end_ratio_bounds ω hn1 hU V z
  set φc : C(Lk n L → SUN N, ℝ) := ⟨φ, hφ⟩ with hφc
  set M := ∫ z, ρ.w z ∂μ with hM
  have hM0 : 0 < M := int_pos μ cρ ρ.pos
  set m := mean (Measure.pi fun _ : Lk n L => sunHaar N) ρ.w φ with hm
  have em : m * M = ∫ z, φ z * ρ.w z ∂μ := by
    rw [hm]; unfold mean
    exact div_mul_cancel₀ _ hM0.ne'
  set ψ : C(Lk n L → SUN N, ℝ) := φc - ContinuousMap.const _ m with hψ
  have eψ : ∀ z, ψ z = φ z - m := fun z => rfl
  have h0 : ∫ z, ψ z * ρ.w z ∂μ = 0 := by
    simp only [eψ, sub_mul]
    rw [integral_sub (int_c _ (by fun_prop)) (int_c _ (by fun_prop)), integral_const_mul, ← em, ← hM, sub_self]
  set M' := ∫ z, H z * ρ.w z ∂μ with hM'
  have hMM : κ * M ≤ M' := by
    rw [hM, hM', ← integral_const_mul]
    exact integral_mono (int_c _ (by fun_prop)) (int_c _ (by fun_prop)) fun z =>
      mul_le_mul_of_nonneg_right (hb z).1 (ρ.pos z).le
  have hM'0 : 0 < M' := (mul_pos hκ0 hM0).trans_le hMM
  set m' := mean (Measure.pi fun _ : Lk n L => sunHaar N) (endW (n := n) ω U' V).w φ with hm'
  have em' : (m' - m) * M' = ∫ z, H z * ψ z * ρ.w z ∂μ := by
    have e1 : m' * M' = ∫ z, φ z * (H z * ρ.w z) ∂μ := by
      rw [hm']; unfold mean
      simp only [eH]
      exact div_mul_cancel₀ _ hM'0.ne'
    rw [sub_mul, e1, hM', ← integral_const_mul, ← integral_sub (int_c _ (by fun_prop)) (int_c _ (by fun_prop))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [eψ]; ring
  have hdeep : Deep (fun i : Lk n L => i.1.val) (n - 1) ψ := fun j hj z g => by
    have hj' : j.1.val < n - 1 := hj
    rw [eψ, eψ]
    congr 1
    refine hout j (fun hjΛ => ?_) _ _ fun k hk => (update_of_ne hk _ _)
    have := hΛ j hjΛ
    omega
  have hcov := cov_decay (sunHaar N) ρ (fun i : Lk n L => i.1.val) univ cellM (cellD δt δs)
    (fun i j hij => card_le_one.2 fun p hp q hq => by
      have hp := (mem_filter.1 hp).2
      have hq := (mem_filter.1 hq).2
      exact cell_unique hL hij ⟨(mem_cellS.1 (cellM_sub p hp.1)).1, (mem_cellS.1 (cellM_sub p hp.2)).1⟩
        ⟨(mem_cellS.1 (cellM_sub q hq.1)).1, (mem_cellS.1 (cellM_sub q hq.2)).1⟩)
    (fun i j hij hn => end_splits ω U V hij fun p => hn p (mem_univ p)) (fun p _ => hloss n U V p)
    (fun i => (sum_le_sum_of_subset_of_nonneg (fun p hp => mem_filter.2 ⟨mem_univ _, cellM_sub p (mem_filter.1 hp).2⟩)
      fun p _ _ => by rcases p with c | c; exacts [ht, hs]).trans (cell_sum ht hs i)) h1
    (fun p _ i hi j hj => cell_depth p (cellM_sub p hi) (cellM_sub p hj))
    (fun j => (card_le_card fun i hi => by
      obtain ⟨p, -, h1', h2'⟩ := (mem_filter.1 hi).2
      exact mem_filter.2 ⟨mem_univ _, p, mem_univ _, cellM_sub p h1', cellM_sub p h2'⟩).trans (card_near j))
    (by omega : 1 ≤ n - 1) H ψ (fun i hi => end_ratio_free ω hn1 hU V i hi) hdeep h0
  rw [← em', ← hr2] at hcov
  have hpsi : ∀ z, |ψ z| ≤ O := fun z => by
    rw [eψ]
    have h2 := abs_mean_sub_le (Measure.pi fun _ : Lk n L => sunHaar N) cρ ρ.pos (continuous_const (y := φ z)) hφ
      (d := O) fun z' => local_osc φ Λ hℓ hin hout z z'
    have h3 : mean (Measure.pi fun _ : Lk n L => sunHaar N) ρ.w (fun _ => φ z) = φ z := by
      unfold mean
      rw [integral_const_mul]
      exact mul_div_cancel_right₀ _ hM0.ne'
    rw [h3] at h2
    rw [abs_sub_comm] at h2 ⊢
    rwa [hm]
  have b1 : ∫ z, H z ^ 2 * ρ.w z ∂μ ≤ (κ⁻¹) ^ 2 * M := by
    rw [hM, ← integral_const_mul]
    refine integral_mono (int_c _ (by fun_prop)) (int_c _ (by fun_prop)) fun z => mul_le_mul_of_nonneg_right ?_ (ρ.pos z).le
    exact pow_le_pow_left₀ (hκ0.le.trans (hb z).1) (hb z).2 2
  have b2 : ∫ z, ψ z ^ 2 * ρ.w z ∂μ ≤ O ^ 2 * M := by
    rw [hM, ← integral_const_mul]
    refine integral_mono (int_c _ (by fun_prop)) (int_c _ (by fun_prop)) fun z => mul_le_mul_of_nonneg_right ?_ (ρ.pos z).le
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hpsi z) 2
  have b3 : (m' - m) ^ 2 * M' ^ 2 ≤ (κ⁻¹ * (r ^ (n - 2) * O) * M) ^ 2 := by
    rw [← mul_pow]
    refine hcov.trans ?_
    have e2 : n - 1 - 1 = n - 2 := by omega
    rw [e2]
    calc _ ≤ (κ⁻¹) ^ 2 * M * ((r ^ 2) ^ (n - 2) * (O ^ 2 * M)) :=
          mul_le_mul b1 (mul_le_mul_of_nonneg_left b2 (by positivity))
            (mul_nonneg (by positivity) (integral_nonneg fun z => mul_nonneg (sq_nonneg _) (ρ.pos z).le)) (by positivity)
      _ = _ := by rw [← pow_mul, mul_comm 2 (n - 2), pow_mul]; ring
  have b4 : |m' - m| * M' ≤ κ⁻¹ * (r ^ (n - 2) * O) * M := by
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hnn : 0 ≤ κ⁻¹ * (r ^ (n - 2) * O) * M :=
      mul_nonneg (mul_nonneg (inv_nonneg.2 hκ0.le) (mul_nonneg (pow_nonneg hr0 _) hO0)) hM0.le
    refine abs_le_of_sq_le_sq' (a := |m' - m| * M') ?_ hnn |>.2
    rw [mul_pow, sq_abs]; exact b3
  have b5 : |m' - m| * (κ * M) ≤ κ⁻¹ * (r ^ (n - 2) * O) * M := (mul_le_mul_of_nonneg_left hMM (abs_nonneg _)).trans b4
  have b6 : |m' - m| * κ ≤ κ⁻¹ * (r ^ (n - 2) * O) := le_of_mul_le_mul_right (by linarith : _ * M ≤ _ * M) hM0
  have b7 : |m' - m| ≤ κ⁻¹ * (r ^ (n - 2) * O) * κ⁻¹ := by
    rw [← div_eq_mul_inv _ κ, le_div_iff₀ hκ0]; exact b6
  rw [abs_sub_comm]
  refine b7.trans (le_of_eq ?_)
  rw [hκ, inv_pow]
  ring

/-- **Any change of the first slice, with both ends held**: at most `3L³ · c⁻¹² r^{n−2} |Λ|ℓ`, one link at a time. -/
theorem end_forget_all (hL : 3 ≤ L) (hn : 2 ≤ n) {δt δs : ℝ} (ht : 0 ≤ δt) (hs : 0 ≤ δs) (h1 : 2 * δt + 4 * δs < 1)
    (hloss : EndLoss ω L δt δs) (V U U' : SliceConfig N L) (φ : (Lk n L → SUN N) → ℝ) (hφ : Continuous φ) (Λ : Finset (Lk n L))
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hΛ : ∀ i ∈ Λ, n ≤ i.1.val + 1)
    (hin : ∀ i ∈ Λ, ∀ z z' : Lk n L → SUN N, (∀ k, k ≠ i → z k = z' k) → |φ z - φ z'| ≤ ℓ)
    (hout : ∀ i ∉ Λ, ∀ z z' : Lk n L → SUN N, (∀ k, k ≠ i → z k = z' k) → φ z = φ z') :
    |mean (Measure.pi fun _ : Lk n L => sunHaar N) (endW ω U V).w φ - mean (Measure.pi fun _ : Lk n L => sunHaar N) (endW ω U' V).w φ| ≤
      nLinks L * ((ω.c⁻¹) ^ 12 * patchR δt δs ^ (n - 2) * (Λ.card * ℓ)) := by
  classical
  set B := (ω.c⁻¹) ^ 12 * patchR δt δs ^ (n - 2) * (Λ.card * ℓ) with hB
  let W : Finset (SliceSite L × Fin 3) → SliceConfig N L := fun T x i => if (x, i) ∈ T then U' x i else U x i
  have key : ∀ T : Finset (SliceSite L × Fin 3),
      |mean (Measure.pi fun _ : Lk n L => sunHaar N) (endW ω U V).w φ -
        mean (Measure.pi fun _ : Lk n L => sunHaar N) (endW ω (W T) V).w φ| ≤ T.card * B := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      have : W ∅ = U := by funext x i; simp [W]
      rw [this, sub_self, abs_zero, Finset.card_empty, Nat.cast_zero, zero_mul]
    | insert e T he ih =>
      have h2 := end_forget_one ω hL hn ht hs h1 hloss V (U := W T) (U' := W (insert e T)) (e₀ := e) (fun e' he' => by
        show (if (e'.1, e'.2) ∈ T then U' e'.1 e'.2 else U e'.1 e'.2) =
          if (e'.1, e'.2) ∈ insert e T then U' e'.1 e'.2 else U e'.1 e'.2
        simp [Finset.mem_insert, he']) φ hφ Λ hℓ hΛ hin hout
      rw [Finset.card_insert_of_notMem he]
      push_cast
      refine (abs_sub_le _ (mean (Measure.pi fun _ : Lk n L => sunHaar N) (endW ω (W T) V).w φ) _).trans ?_
      linarith
  have h2 := key Finset.univ
  have hW : W Finset.univ = U' := by funext x i; simp [W]
  rw [hW, Finset.card_univ] at h2
  exact h2

/-- **The first slice forgotten, with both ends held, from slab losses**: `EndForget ω L n (3L³ · c⁻¹² r^{n−2})`. -/
theorem endForget_of_endLoss (hL : 3 ≤ L) (hn : 2 ≤ n) {δt δs : ℝ} (ht : 0 ≤ δt) (hs : 0 ≤ δs) (h1 : 2 * δt + 4 * δs < 1)
    (hloss : EndLoss ω L δt δs) : EndForget ω L n (nLinks L * ((ω.c⁻¹) ^ 12 * patchR δt δs ^ (n - 2))) := by
  classical
  intro V U U' φ hφ Λ ℓ hℓ hΛ hin hout
  have hn1 : 1 ≤ n := by omega
  have hmean : ∀ W : SliceConfig N L, mean (Measure.pi fun _ : Lk n L => sunHaar N) (fun z => rhoV ω V (ov (later n L) (still n W) z))
      (fun z => φ (ov (later n L) (still n W) z)) = mean (Measure.pi fun _ : Lk n L => sunHaar N) (endW ω W V).w φ := fun W => by
    have hw : (fun z => rhoV ω V (ov (later n L) (still n W) z)) = fun z => (endW (n := n) ω W V).w z := by
      funext z
      show rho ω (ov (early n L) (still n V) (ov (later n L) (still n W) z)) = rho ω (ov (middle n L) (ends n W V) z)
      rw [ov_ends hn1]
    have hf : (fun z => φ (ov (later n L) (still n W) z)) = φ := by
      funext z
      refine local_eq φ Λ hout fun k hk => ?_
      have hk1 := hΛ k hk
      unfold ov
      rw [if_pos (mem_later.2 fun h0 => by rw [h0] at hk1; simp at hk1; omega)]
    rw [hw, hf]
  rw [hmean, hmean]
  refine (end_forget_all ω hL hn ht hs h1 hloss V U U' φ hφ Λ hℓ hΛ hin hout).trans (le_of_eq ?_)
  ring

end RH.YMLight

namespace RH.YMLight

open Filter Topology StatementsV3 RH.OneBox RH.TransferOperator RH.HurwitzGauge RH.SpectralWeight RH.PatchGap

variable (ω : PlaqWeight 2)

/-- **Slab losses with both ends held, `2δt + 4δs < 1` at every side, make the box pure at every large side.** -/
theorem eventually_defB_small_of_endLoss {δt δs : ℝ} (ht : 0 ≤ δt) (hs : 0 ≤ δs) (h1 : 2 * δt + 4 * δs < 1)
    (hloss : ∀ (L : ℕ) [NeZero L], 3 ≤ L → EndLoss ω L δt δs) : ∀ᶠ L in atTop, RH.SameTable.defB ω L ≤ 1 / 100 := by
  set r := patchR δt δs with hr
  have hr0 : 0 < r := patchR_pos h1
  have hr1 : r < 1 := patchR_lt_one h1
  set C := (ω.c⁻¹) ^ 12 with hC
  have hC0 : 0 ≤ C := by have := ω.c_pos; positivity
  set D : ℕ → ℝ := fun n => 24 * ((n + 1 : ℕ) : ℝ) ^ 3 * (C * r ^ (n + 1 - 2)) with hD
  have hD0 : ∀ n, 0 ≤ D n := fun n => by positivity
  have hf : ∀ n, 1 ≤ n → EndForget ω (2 * (n + 1)) (n + 1) (D n) := fun n hn => by
    have : NeZero (2 * (n + 1)) := ⟨by omega⟩
    have h2 := endForget_of_endLoss (L := 2 * (n + 1)) (n := n + 1) ω (by omega) (by omega) ht hs h1 (hloss _ (by omega))
    rw [nLinks_double] at h2
    exact h2
  have hlim : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 3 * D n) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) ^ 6 * r ^ n) atTop (𝓝 0) :=
      tendsto_pow_const_mul_const_pow_of_abs_lt_one 6 (by rw [abs_of_pos hr0]; exact hr1)
    have h3 := ((h2.comp (tendsto_add_atTop_nat 1)).const_mul (24 * C / r ^ 2))
    rw [mul_zero] at h3
    refine h3.congr' (Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
    show 24 * C / r ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 6 * r ^ (n + 1)) = ((n + 1 : ℕ) : ℝ) ^ 3 * D n
    have e : r ^ (n + 1) = r ^ (n + 1 - 2) * r ^ 2 := by rw [← pow_add]; congr 1; omega
    rw [e, hD]
    field_simp
  exact eventually_defB_small_of_forget ω D hD0 hf hlim

/-- **The end of the repaired descent at a weight that meets the slab-loss criterion with both ends held.** -/
theorem wilsonStop_of_endLoss {P : ℝ} (hP : 0 ≤ P) {j : ℕ} {δt δs : ℝ} (ht : 0 ≤ δt) (hs : 0 ≤ δs) (h1 : 2 * δt + 4 * δs < 1)
    (hloss : ∀ (L : ℕ) [NeZero L], 3 ≤ L → EndLoss (RH.WeakCoupling.mkIter j (wilson 2 hP)) L δt δs) :
    ∃ L₁ : ℕ, ∀ L, L₁ ≤ L → (∀ i < j, RH.SameTable.Purer (RH.WeakCoupling.mkIter i (wilson 2 hP)) (2 ^ (j - 1 - i) * L)) →
      WilsonStop P hP j L := by
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (eventually_defB_small_of_endLoss _ ht hs h1 hloss)
  exact ⟨L₁, fun L hL hst => ⟨hst, hL₁ L hL⟩⟩

/-- **The gap at `P` from the steps alone**, stopped at a weight that meets the slab-loss criterion. -/
theorem uniformGap_of_steps_endLoss {P : ℝ} (hP : 0 ≤ P) {j : ℕ} {δt δs : ℝ} (ht : 0 ≤ δt) (hs : 0 ≤ δs) (h1 : 2 * δt + 4 * δs < 1)
    (hloss : ∀ (L : ℕ) [NeZero L], 3 ≤ L → EndLoss (RH.WeakCoupling.mkIter j (wilson 2 hP)) L δt δs) :
    ∃ L₁ : ℕ, ∀ L, max L₁ 2 ≤ L →
      (∀ i < j, RH.SameTable.Purer (RH.WeakCoupling.mkIter i (wilson 2 hP)) (2 ^ (j - 1 - i) * L)) → UniformGap 2 P := by
  obtain ⟨L₁, hL₁⟩ := wilsonStop_of_endLoss hP ht hs h1 hloss
  refine ⟨L₁, fun L hL hst => uniformGap_of_stop hP ?_ (hL₁ L (le_trans (le_max_left _ _) hL) hst)⟩
  exact (le_trans (le_max_right _ _) hL).trans (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)

end RH.YMLight
