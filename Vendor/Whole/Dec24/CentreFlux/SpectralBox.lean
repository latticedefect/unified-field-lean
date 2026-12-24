import Vendor.Whole.Dec24.CentreFlux.GaussVacuum
import Vendor.Whole.Dec23.TransferOperator.SmallCoupling

/-!
# One box from the spectral ratio of the transfer operator

* `transferKernel_ge`: the transfer kernel of the cubic slice `(ℤ/L)³` is at least `e^{-12 β L³}` for `β ≥ 0`, so the top
  eigenvalue `λ` of the transfer operator is at least `e^{-12 β L³}` (`exp_le_top`).
* **`boxDefect_le_spectral`**: if the transfer operator on the slice of side `2L₀` has the spectral ratio `r < 1`, then
  `boxDefect N β L₀ ≤ 2 r^{L₀-2} (1 - λ²)/λ²`, with `λ ≥ e^{-12 β (2L₀)³}` its top eigenvalue.
* **`smallBox_rate`**: with the small-coupling rate `RH.TransferOperator.rate β = 40 (1 - e^{-4β})`, the box `L₀ = 3` is
  small for `0 ≤ β ≤ 1/20000`, so `SmallBox N β` holds there.

Why it is here: it joins the transfer operator's volume-independent rate (`transfer_hasRatio_rate`) to the one-box input
`RH.OneBox.SmallBox` of the doubling criterion: the defect of one box is at most twice the thermal weight off the vacuum.
`smallBox_rate` asks `β ≤ 1/20000`, where `RH.OneBox.smallBox_strong` asks `β < 1/245760`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.CentreFlux

open MeasureTheory Filter Topology StatementsV3 RH.TransferOperator RH.OneBox

variable {N L : ℕ} [NeZero L]

theorem card_sliceSite (L : ℕ) [NeZero L] : (Fintype.card (SliceSite L) : ℝ) = (L : ℝ) ^ 3 := by
  simp [SliceSite, ZMod.card, Fintype.card_fin]

theorem sliceAction_le (U : SliceConfig N L) : sliceAction U ≤ 6 * Fintype.card (SliceSite L) := by
  have h : ∀ x : SliceSite L,
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j), plaq N (slicePlaquette U x i j) ≤ 6 := fun x => by
    calc _ ≤ ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j), (2 : ℝ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => RH.TransferOperator.plaq_le_two N _
      _ = 6 := by simp only [Finset.sum_filter, Fin.sum_univ_three]; norm_num [Fin.lt_def]
  calc sliceAction U ≤ ∑ _x : SliceSite L, (6 : ℝ) := Finset.sum_le_sum fun x _ => h x
    _ = 6 * Fintype.card (SliceSite L) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem timeAction_le (U : SliceConfig N L) (W : SliceGauge N L) (V : SliceConfig N L) :
    timeAction U W V ≤ 6 * Fintype.card (SliceSite L) := by
  have h : ∀ x : SliceSite L, ∑ i : Fin 3, plaq N (timePlaquette U W V x i) ≤ 6 := fun x => by
    calc _ ≤ ∑ _i : Fin 3, (2 : ℝ) := Finset.sum_le_sum fun i _ => RH.TransferOperator.plaq_le_two N _
      _ = 6 := by simp only [Fin.sum_univ_three]; norm_num
  calc timeAction U W V ≤ ∑ _x : SliceSite L, (6 : ℝ) := Finset.sum_le_sum fun x _ => h x
    _ = 6 * Fintype.card (SliceSite L) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- **The transfer kernel is at least `e^{-12 β |S|}`.** -/
theorem transferKernel_ge {β : ℝ} (hβ : 0 ≤ β) (U V : SliceConfig N L) :
    Real.exp (-(12 * β * Fintype.card (SliceSite L))) ≤ transferKernel N L β (U, V) := by
  have hs : ∀ U : SliceConfig N L,
      Real.exp (-(3 * β * Fintype.card (SliceSite L))) ≤ Real.exp (-(β / 2 * sliceAction U)) := fun U => by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have := mul_le_mul_of_nonneg_left (sliceAction_le U) hβ
    linarith
  have hk : Real.exp (-(6 * β * Fintype.card (SliceSite L))) ≤ linkKernel β U V := by
    have h := integral_mono (integrable_const (Real.exp (-(6 * β * Fintype.card (SliceSite L)))))
      (integrable_linkIntegrand β U V) fun W => by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        have := mul_le_mul_of_nonneg_left (timeAction_le U W V) hβ
        linarith
    unfold linkKernel
    simpa using h
  rw [transferKernel_apply]
  have e : Real.exp (-(12 * β * Fintype.card (SliceSite L))) =
      Real.exp (-(3 * β * Fintype.card (SliceSite L))) * Real.exp (-(6 * β * Fintype.card (SliceSite L))) *
        Real.exp (-(3 * β * Fintype.card (SliceSite L))) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [e]
  exact mul_le_mul (mul_le_mul (hs U) hk (Real.exp_pos _).le (Real.exp_pos _).le) (hs V) (Real.exp_pos _).le
    (mul_nonneg (Real.exp_pos _).le (linkKernel_pos β U V).le)

/-- **The top of the transfer operator is at least `e^{-12 β |S|}`**: a bound `‖T g‖ ≤ λ ‖g‖` forces it. -/
theorem exp_le_top {β : ℝ} (hβ : 0 ≤ β) {lam : ℝ}
    (hle : ∀ g : L2 (sliceHaar N L), ‖transfer N L β g‖ ≤ lam * ‖g‖) :
    Real.exp (-(12 * β * Fintype.card (SliceSite L))) ≤ lam := by
  set one : L2 (sliceHaar N L) := cls (sliceHaar N L) (1 : C(SliceConfig N L, ℝ))
  have h1 : ‖one‖ = 1 := by
    have := inner_cls (sliceHaar N L) (1 : C(SliceConfig N L, ℝ)) 1
    rw [real_inner_self_eq_norm_sq] at this
    simp only [ContinuousMap.one_apply, mul_one, integral_const, probReal_univ, smul_eq_mul] at this
    nlinarith [norm_nonneg one]
  have h2 : inner ℝ one (transfer N L β one) =
      ∫ U, act (sliceHaar N L) (transferKernel N L β) 1 U ∂sliceHaar N L := by
    show inner ℝ one (kerOp (sliceHaar N L) (transferKernel N L β) one) = _
    rw [← cls_act, inner_cls]
    simp only [ContinuousMap.one_apply, one_mul]
  have hU : ∀ U, Real.exp (-(12 * β * Fintype.card (SliceSite L))) ≤
      act (sliceHaar N L) (transferKernel N L β) 1 U := fun U => by
    rw [act_apply]
    have hc : Continuous fun V => transferKernel N L β (U, V) * (1 : C(SliceConfig N L, ℝ)) V :=
      ((transferKernel N L β).continuous.comp (Continuous.prodMk_right U)).mul (1 : C(SliceConfig N L, ℝ)).continuous
    have h := integral_mono (integrable_const (Real.exp (-(12 * β * Fintype.card (SliceSite L)))))
      (cint (sliceHaar N L) hc) fun V => by
        show Real.exp _ ≤ transferKernel N L β (U, V) * (1 : C(SliceConfig N L, ℝ)) V
        rw [ContinuousMap.one_apply, mul_one]
        exact transferKernel_ge hβ U V
    rwa [integral_const, probReal_univ, one_smul] at h
  have h3 : Real.exp (-(12 * β * Fintype.card (SliceSite L))) ≤
      ∫ U, act (sliceHaar N L) (transferKernel N L β) 1 U ∂sliceHaar N L := by
    have h := integral_mono (integrable_const (Real.exp (-(12 * β * Fintype.card (SliceSite L)))))
      (cint (sliceHaar N L) (act (sliceHaar N L) (transferKernel N L β) 1).continuous) hU
    rwa [integral_const, probReal_univ, one_smul] at h
  have h4 : inner ℝ one (transfer N L β one) ≤ lam := by
    calc _ ≤ ‖one‖ * ‖transfer N L β one‖ := real_inner_le_norm _ _
      _ ≤ lam := by rw [h1, one_mul]; have := hle one; rwa [h1, mul_one] at this
  linarith

/-- **The defect of one box from the spectral ratio**: if the transfer operator of the slice of side `2L₀` has ratio
`r < 1`, its top eigenvalue `λ` is at least `e^{-12 β (2L₀)³}` and `boxDefect N β L₀ ≤ 2 r^{L₀-2} (1 - λ²)/λ²`. -/
theorem boxDefect_le_spectral {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} [NeZero L₀] (hL₀ : 2 ≤ L₀) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 1) (h : HasRatio (transfer N (2 * L₀) β) r) :
    ∃ lam : ℝ, Real.exp (-(12 * β * ((2 * L₀ : ℕ) : ℝ) ^ 3)) ≤ lam ∧
      RH.OneBox.boxDefect N β L₀ ≤ 2 * r ^ (L₀ - 2) * ((1 - lam ^ 2) / lam ^ 2) := by
  classical
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨lam, Ω, hl, hΩ1, hΩ, hf⟩ := h
  have hle := norm_le_of_ratio (transfer_symm N (2 * L₀) β) hl hr.le hΩ1 hΩ hf
  refine ⟨lam, ?_, ?_⟩
  · have := exp_le_top (N := N) (L := 2 * L₀) hβ hle
    rwa [card_sliceSite] at this
  obtain ⟨ι, -, e, ls, he, hs⟩ := hasSum_eigenvalues (sliceHaar N (2 * L₀)) (K := transferKernel N (2 * L₀) β)
    (transferKernel_symm β)
  have hnn : ∀ i, 0 ≤ ls i := fun i => by
    have h := transfer_nonneg N (2 * L₀) hβ (e i)
    rw [show transfer N (2 * L₀) β (e i) = ls i • e i from he i, inner_smul_right, real_inner_self_eq_norm_sq,
      e.orthonormal.1 i] at h
    simpa using h
  have hZ : ∀ m, 2 ≤ m → HasSum (fun i => ls i ^ m) (boxZ N β m (2 * L₀) (2 * L₀) (2 * L₀)) := fun m hm => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [← boxZ_cube N (2 * L₀) β (j + 2)]
    exact hs j
  -- the top of the eigenbasis
  obtain ⟨i₀, hi₀⟩ : ∃ i, inner ℝ (e i) Ω ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h := e.hasSum_inner_mul_inner Ω Ω
    have h0 : (fun i => inner ℝ Ω (e i) * inner ℝ (e i) Ω) = fun _ => (0 : ℝ) :=
      funext fun i => by rw [hcon i, mul_zero]
    rw [h0, real_inner_self_eq_norm_sq, hΩ1] at h
    have := h.unique hasSum_zero
    norm_num at this
  have hl0 : ls i₀ = lam := by
    have e1 : inner ℝ (transfer N (2 * L₀) β (e i₀)) Ω = inner ℝ (e i₀) (transfer N (2 * L₀) β Ω) :=
      transfer_symm N (2 * L₀) β (e i₀) Ω
    rw [show transfer N (2 * L₀) β (e i₀) = ls i₀ • e i₀ from he i₀, hΩ, real_inner_smul_left, inner_smul_right] at e1
    exact mul_right_cancel₀ hi₀ e1
  have hv : transfer N (2 * L₀) β (e i₀) = lam • e i₀ := by
    rw [← hl0]; exact he i₀
  have hei0 := eq_smul_top hl hr hΩ hΩ1 hf hv
  have ha : inner ℝ Ω (e i₀) ≠ 0 := by rwa [real_inner_comm]
  have hoff : ∀ i, i ≠ i₀ → ls i ≤ r * lam := fun i hi => by
    have ho : inner ℝ Ω (e i) = 0 := by
      have h0 : inner ℝ (e i₀) (e i) = 0 := e.orthonormal.2 (Ne.symm hi)
      rw [hei0, real_inner_smul_left] at h0
      exact (mul_eq_zero.1 h0).resolve_left ha
    have h1 := hf (e i) ho
    rw [show transfer N (2 * L₀) β (e i) = ls i • e i from he i, norm_smul, e.orthonormal.1 i, mul_one, mul_one,
      Real.norm_eq_abs] at h1
    exact (le_abs_self _).trans h1
  -- the weight off the top
  have hrem : ∀ m, 2 ≤ m → HasSum (fun i => if i = i₀ then 0 else ls i ^ m)
      (boxZ N β m (2 * L₀) (2 * L₀) (2 * L₀) - lam ^ m) := fun m hm => by
    refine ((hZ m hm).sub (hasSum_ite_eq i₀ (lam ^ m))).congr_fun fun i => ?_
    by_cases hi : i = i₀
    · subst hi; simp [hl0]
    · simp [hi]
  set Z := boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀)
  set Z₂ := boxZ N β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀)
  set ℓ := lam ^ L₀
  have hℓ : 0 < ℓ := pow_pos hl L₀
  have hA0 : 0 ≤ Z - ℓ := (hrem L₀ hL₀).nonneg fun i => by
    split_ifs
    · exact le_rfl
    · exact pow_nonneg (hnn i) _
  have hc0 : 0 ≤ (r * lam) ^ (L₀ - 2) := pow_nonneg (mul_nonneg hr0 hl.le) _
  have hA : Z - ℓ ≤ (r * lam) ^ (L₀ - 2) * (boxZ N β 2 (2 * L₀) (2 * L₀) (2 * L₀) - lam ^ 2) := by
    refine hasSum_le (fun i => ?_) (hrem L₀ hL₀) ((hrem 2 le_rfl).mul_left ((r * lam) ^ (L₀ - 2)))
    by_cases hi : i = i₀
    · simp [hi]
    · simp only [hi, if_false]
      have e1 : ls i ^ L₀ = ls i ^ (L₀ - 2) * ls i ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hL₀]
      rw [e1]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hnn i) (hoff i hi) _) (sq_nonneg _)
  have hZ₂1 : boxZ N β 2 (2 * L₀) (2 * L₀) (2 * L₀) ≤ 1 := (siteZ_bounds _ hβ).2
  have hB : ℓ ^ 2 ≤ Z₂ := by
    have h := le_hasSum (hZ (2 * L₀) (by omega)) i₀ fun j _ => pow_nonneg (hnn j) _
    rw [hl0] at h
    calc ℓ ^ 2 = lam ^ (2 * L₀) := by rw [← pow_mul, mul_comm]
      _ ≤ Z₂ := h
  have hZpos : 0 < Z := by linarith
  -- `1 - Z₂/Z² ≤ 1 - ℓ²/Z² ≤ 2 (Z - ℓ)/ℓ`
  have s1 : 1 - Z₂ / Z ^ 2 ≤ 1 - ℓ ^ 2 / Z ^ 2 := by
    have := div_le_div_of_nonneg_right hB (sq_nonneg Z)
    linarith
  have s2 : 1 - ℓ ^ 2 / Z ^ 2 ≤ 2 * ((Z - ℓ) / ℓ) := by
    have hZ2 : 0 < Z ^ 2 := by positivity
    rw [one_sub_div hZ2.ne', mul_div_assoc', div_le_div_iff₀ hZ2 hℓ]
    nlinarith [mul_nonneg (mul_nonneg hA0 hA0) hℓ.le, pow_nonneg hA0 3]
  have s3 : (Z - ℓ) / ℓ ≤ r ^ (L₀ - 2) * ((1 - lam ^ 2) / lam ^ 2) := by
    rw [div_le_iff₀ hℓ]
    have e2 : r ^ (L₀ - 2) * ((1 - lam ^ 2) / lam ^ 2) * ℓ = (r * lam) ^ (L₀ - 2) * (1 - lam ^ 2) := by
      have hl2 : lam ^ 2 ≠ 0 := by positivity
      have e3 : ℓ = lam ^ (L₀ - 2) * lam ^ 2 := by rw [← pow_add, Nat.sub_add_cancel hL₀]
      rw [e3, mul_pow]
      field_simp
    rw [e2]
    nlinarith [mul_le_mul_of_nonneg_left hZ₂1 hc0]
  show 1 - Z₂ / Z ^ 2 ≤ _
  nlinarith

/-- **`SmallBox` from the rate of the transfer operator**: for `0 ≤ β ≤ 1/20000` the box `L₀ = 3` is small. -/
theorem smallBox_rate (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 20000) : RH.OneBox.SmallBox N β := by
  have hrate : rate β ≤ 160 * β := by
    have := Real.add_one_le_exp (-(4 * β))
    unfold rate
    linarith
  have hr1 : rate β < 1 := by linarith
  obtain ⟨lam, hlam, hdef⟩ := boxDefect_le_spectral (N := N) (L₀ := 3) hβ (by norm_num) (rate_nonneg hβ) hr1
    (transfer_hasRatio_rate N (2 * 3) hβ)
  have e1 : (((2 * 3 : ℕ) : ℝ)) ^ 3 = 216 := by norm_num
  rw [e1] at hlam
  have e2 : (3 : ℕ) - 2 = 1 := rfl
  rw [e2, pow_one] at hdef
  have hl0 : 0 < lam := lt_of_lt_of_le (Real.exp_pos _) hlam
  -- `(1 - λ²)/λ² ≤ e^{5184 β} - 1 ≤ 2/5`
  have hsq : Real.exp (-(5184 * β)) ≤ lam ^ 2 := by
    have h1 : Real.exp (-(5184 * β)) = Real.exp (-(12 * β * 216)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h1]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hlam 2
  have hx : Real.exp (5184 * β) ≤ 1 / (1 - 5184 * β) :=
    Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)
  have hx2 : 1 / (1 - 5184 * β) ≤ 7 / 5 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hX : (1 - lam ^ 2) / lam ^ 2 ≤ 2 / 5 := by
    have hl2 : 0 < lam ^ 2 := by positivity
    have h1 : 1 / lam ^ 2 ≤ Real.exp (5184 * β) := by
      rw [div_le_iff₀ hl2]
      have h2 : Real.exp (5184 * β) * Real.exp (-(5184 * β)) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (5184 * β)]
    rw [sub_div, div_self hl2.ne']
    linarith
  refine ⟨3, by norm_num, hdef.trans_lt ?_⟩
  have hr0 := rate_nonneg hβ
  nlinarith [mul_le_mul_of_nonneg_left hX hr0]

end RH.CentreFlux
