import Vendor.Whole.Dec31.ThermalFlow.Kms

/-!
# The thermal state, and the theorem

* `wt`, `part`: the weight `e^{−βE}` and its sum `Z`. `therm`: the state `b ↦ ∑ e^{−βE i} ⟪e i, b e i⟫ / Z`.
* `therm_state`, **`therm_kms`**: where `Z` is finite it is a state, in heat balance with the clock at the temperature `1/β`.
* **`kms_iff`**: a state is in heat balance iff `Z` is finite and it is the thermal state. **`exists_kms_iff`**: there is one iff `Z` is finite. **`kms_unique`**: never two.
* `exists_clock`: every list of energies has a clock.

**What it is not.** States that do not live on the basis (`NState.normal` is asked); with them there can be heat balance where `Z` is infinite. The flow has a discrete set of energies.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ThermalFlow

open Set Filter Complex

open scoped Topology InnerProductSpace ComplexOrder

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The weight of a level. -/
def wt (E : ι → ℝ) (β : ℝ) (i : ι) : ℝ := Real.exp (-(β * E i))

/-- **The partition function.** -/
def part (E : ι → ℝ) (β : ℝ) : ℝ := ∑' i, wt E β i

theorem wt_pos (E : ι → ℝ) (β : ℝ) (i : ι) : 0 < wt E β i := Real.exp_pos _

section matrix
variable (e : HilbertBasis ι ℂ H)

theorem parseval (v : H) : HasSum (fun j => ‖⟪e j, v⟫_ℂ‖ ^ 2) (‖v‖ ^ 2) := by
  have h := Complex.hasSum_re (e.hasSum_inner_mul_inner v v)
  have e1 : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  rw [e1] at h
  refine h.congr_fun ?_ |> fun h => h
  intro j
  rw [← inner_conj_symm v (e j), mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- The product of two entries. -/
def ent (x y : H →L[ℂ] H) (p : ι × ι) : ℂ := ⟪e p.1, x (e p.2)⟫_ℂ * ⟪e p.2, y (e p.1)⟫_ℂ

theorem ent_hasSum (x y : H →L[ℂ] H) (i : ι) : HasSum (fun j => ent e x y (i, j)) ⟪e i, (x * y) (e i)⟫_ℂ := by
  have h := e.hasSum_inner_mul_inner (ContinuousLinearMap.adjoint x (e i)) (y (e i))
  simp only [ContinuousLinearMap.adjoint_inner_left] at h
  exact h

theorem ent_swap (x y : H →L[ℂ] H) (p : ι × ι) : ent e x y p.swap = ent e y x p := mul_comm _ _

variable {E : ι → ℝ} {β : ℝ}

theorem parseval_row (x : H →L[ℂ] H) (i : ι) : HasSum (fun j => ‖⟪e i, x (e j)⟫_ℂ‖ ^ 2) (‖ContinuousLinearMap.adjoint x (e i)‖ ^ 2) := by
  have h := parseval e (ContinuousLinearMap.adjoint x (e i))
  simp only [ContinuousLinearMap.adjoint_inner_right] at h
  have e1 : ∀ j, ‖⟪x (e j), e i⟫_ℂ‖ = ‖⟪e i, x (e j)⟫_ℂ‖ := fun j => norm_inner_symm _ _
  simpa only [e1] using h

theorem ent_le (x y : H →L[ℂ] H) (i j : ι) : ‖ent e x y (i, j)‖ ≤ ‖⟪e i, x (e j)⟫_ℂ‖ ^ 2 + ‖⟪e j, y (e i)⟫_ℂ‖ ^ 2 := by
  have h : ‖ent e x y (i, j)‖ = ‖⟪e i, x (e j)⟫_ℂ‖ * ‖⟪e j, y (e i)⟫_ℂ‖ := norm_mul _ _
  rw [h]
  generalize ‖⟪e i, x (e j)⟫_ℂ‖ = a
  generalize ‖⟪e j, y (e i)⟫_ℂ‖ = b
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]

theorem op_sq (x : H →L[ℂ] H) (i : ι) : ‖x (e i)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have a := x.le_opNorm (e i)
  rw [e.orthonormal.1 i, mul_one] at a
  exact pow_le_pow_left₀ (norm_nonneg _) a 2

/-- One row of the products. -/
theorem ent_row (x y : H →L[ℂ] H) (i : ι) : Summable (fun j => ‖ent e x y (i, j)‖) ∧ ∑' j, ‖ent e x y (i, j)‖ ≤ ‖ContinuousLinearMap.adjoint x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h := (parseval_row e x i).add (parseval e (y (e i)))
  have s1 : Summable fun j => ‖ent e x y (i, j)‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (ent_le e x y i) h.summable
  refine ⟨s1, (s1.tsum_le_tsum (ent_le e x y i) h.summable).trans ?_⟩
  rw [h.tsum_eq]
  exact add_le_add (op_sq e _ i) (op_sq e _ i)

theorem summable_left (hZ : Summable (wt E β)) (x y : H →L[ℂ] H) : Summable fun p : ι × ι => wt E β p.1 * ‖ent e x y p‖ := by
  have h0 : 0 ≤ fun p : ι × ι => wt E β p.1 * ‖ent e x y p‖ := fun p => mul_nonneg (wt_pos E β _).le (norm_nonneg _)
  rw [summable_prod_of_nonneg h0]
  refine ⟨fun i => ((ent_row e x y i).1.mul_left (wt E β i) :), ?_⟩
  have e1 : (fun i => ∑' j, wt E β (i, j).1 * ‖ent e x y (i, j)‖) = fun i => wt E β i * ∑' j, ‖ent e x y (i, j)‖ := funext fun i => by
    show ∑' j, wt E β i * ‖ent e x y (i, j)‖ = _
    exact tsum_mul_left
  rw [e1]
  exact Summable.of_nonneg_of_le (fun i => mul_nonneg (wt_pos E β i).le (tsum_nonneg fun _ => norm_nonneg _)) (fun i => mul_le_mul_of_nonneg_left (ent_row e x y i).2 (wt_pos E β i).le) (hZ.mul_right _)

theorem summable_right (hZ : Summable (wt E β)) (x y : H →L[ℂ] H) : Summable fun p : ι × ι => wt E β p.2 * ‖ent e x y p‖ := by
  have h := (Equiv.prodComm ι ι).summable_iff.2 (summable_left e hZ y x)
  refine h.congr fun p => ?_
  show wt E β p.2 * ‖ent e y x p.swap‖ = _
  rw [ent_swap]

theorem diag_summable (hZ : Summable (wt E β)) (b : H →L[ℂ] H) : Summable fun i => (wt E β i : ℂ) * ⟪e i, b (e i)⟫_ℂ := by
  refine .of_norm_bounded (hZ.mul_right ‖b‖) fun i => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_pos E β i).le]
  refine mul_le_mul_of_nonneg_left ?_ (wt_pos E β i).le
  have := (norm_inner_le_norm (𝕜 := ℂ) (e i) (b (e i))).trans (mul_le_mul_of_nonneg_left (b.le_opNorm (e i)) (norm_nonneg _))
  simpa [e.orthonormal.1 i] using this

/-- **The thermal state.** -/
def therm (E : ι → ℝ) (β : ℝ) (hZ : Summable (wt E β)) : (H →L[ℂ] H) →ₗ[ℂ] ℂ where
  toFun b := (∑' i, (wt E β i : ℂ) * ⟪e i, b (e i)⟫_ℂ) / part E β
  map_add' a b := by
    rw [← add_div, ← (diag_summable e hZ a).tsum_add (diag_summable e hZ b)]
    congr 1; refine tsum_congr fun i => ?_
    rw [add_apply, inner_add_right, mul_add]
  map_smul' c a := by
    rw [RingHom.id_apply, smul_eq_mul, ← mul_div_assoc, ← tsum_mul_left]
    congr 1; refine tsum_congr fun i => ?_
    rw [smul_apply, inner_smul_right]; ring

theorem therm_apply (hZ : Summable (wt E β)) (b : H →L[ℂ] H) : therm e E β hZ b = (∑' i, (wt E β i : ℂ) * ⟪e i, b (e i)⟫_ℂ) / part E β := rfl

theorem part_pos [Nonempty ι] (hZ : Summable (wt E β)) : 0 < part E β := hZ.tsum_pos (fun i => (wt_pos E β i).le) (Classical.arbitrary ι) (wt_pos E β _)

/-- The thermal state on a product, entry by entry. -/
theorem therm_mul (hZ : Summable (wt E β)) (x y : H →L[ℂ] H) : therm e E β hZ (x * y) = (∑' p : ι × ι, (wt E β p.1 : ℂ) * ent e x y p) / part E β := by
  have hs : Summable fun p : ι × ι => (wt E β p.1 : ℂ) * ent e x y p := by
    refine Summable.of_norm ((summable_left e hZ x y).congr fun p => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wt_pos E β _).le]
  rw [therm_apply, hs.tsum_prod]
  congr 1; refine tsum_congr fun i => ?_
  show _ = ∑' j, (wt E β i : ℂ) * ent e x y (i, j)
  rw [tsum_mul_left, (ent_hasSum e x y i).tsum_eq]

theorem therm_mul' (hZ : Summable (wt E β)) (x y : H →L[ℂ] H) : therm e E β hZ (y * x) = (∑' p : ι × ι, (wt E β p.2 : ℂ) * ent e x y p) / part E β := by
  rw [therm_mul]
  congr 1
  rw [← (Equiv.prodComm ι ι).tsum_eq]
  exact tsum_congr fun p => by show (wt E β p.2 : ℂ) * ent e y x p.swap = _; rw [ent_swap]

/-- Its weights on the levels. -/
theorem therm_jump (hZ : Summable (wt E β)) (i : ι) : therm e E β hZ (jump e i i) = ((wt E β i / part E β : ℝ) : ℂ) := by
  classical
  rw [therm_apply, tsum_eq_single i fun j hj => ?_]
  · rw [jump_apply, inner_smul_right, inner_e, if_pos rfl, mul_one, mul_one]; push_cast; rfl
  · rw [jump_apply, inner_smul_right, inner_e, inner_e, if_neg hj.symm]; simp

/-- **It is a state.** -/
theorem therm_state [Nonempty ι] (hZ : Summable (wt E β)) : NState e (therm e E β hZ) := by
  classical
  have hp := part_pos hZ
  have hpc : (part E β : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hsum : HasSum (fun i => (wt E β i : ℂ)) (part E β : ℂ) := by exact_mod_cast hZ.hasSum
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [therm_apply]
    have e1 : ∀ i, (wt E β i : ℂ) * ⟪e i, (star a * a) (e i)⟫_ℂ = ((wt E β i * ‖a (e i)‖ ^ 2 : ℝ) : ℂ) := fun i => by
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    simp only [e1]
    rw [← Complex.ofReal_tsum, ← Complex.ofReal_div]
    exact Complex.zero_le_real.2 (div_nonneg (tsum_nonneg fun i => mul_nonneg (wt_pos E β i).le (sq_nonneg _)) hp.le)
  · rw [therm_apply]
    have e1 : ∀ i, (wt E β i : ℂ) * ⟪e i, (1 : H →L[ℂ] H) (e i)⟫_ℂ = wt E β i := fun i => by rw [one_apply_eq_self, inner_e, if_pos rfl, mul_one]
    simp only [e1]
    rw [hsum.tsum_eq, div_self hpc]
  · have e1 : ∀ i, therm e E β hZ (jump e i i) = wt E β i / part E β := fun i => by
      rw [therm_apply, tsum_eq_single i fun j hj => ?_]
      · rw [jump_apply, inner_smul_right, inner_e, if_pos rfl, mul_one, mul_one]
      · rw [jump_apply, inner_smul_right, inner_e, inner_e, if_neg hj.symm]; simp
    simp only [e1]
    have := hsum.div_const (part E β : ℂ)
    rwa [div_self hpc] at this

end matrix

/-! ## Heat balance of the thermal state -/

variable {e : HilbertBasis ι ℂ H} {E : ι → ℝ} {U : ℝ → H ≃ₗᵢ[ℂ] H} {β : ℝ}

theorem Clock.ent_flow (hU : Clock e E U) (t : ℝ) (x y : H →L[ℂ] H) (p : ι × ι) : ent e x (flow U t y) p = exp (I * t * (E p.2 - E p.1)) * ent e x y p := by
  have h1 : ⟪e p.2, flow U t y (e p.1)⟫_ℂ = exp (I * t * (E p.2 - E p.1)) * ⟪e p.2, y (e p.1)⟫_ℂ := by
    have h2 : flow U t y (e p.1) = U t (y ((U t).symm (e p.1))) := rfl
    have h3 : e p.2 = U t ((U t).symm (e p.2)) := ((U t).apply_symm_apply _).symm
    rw [h2]
    conv_lhs => rw [h3]
    rw [LinearIsometryEquiv.inner_map_map, hU.symm_apply, hU.symm_apply, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.exp_conj, ← Complex.exp_add]
    congr 2
    simp; ring
  rw [ent, h1, ent]; ring

/-- **The thermal state is in heat balance with the clock.** -/
theorem therm_kms (hU : Clock e E U) (hβ : 0 < β) (hZ : Summable (wt E β)) : Kms U β (therm e E β hZ) := by
  intro x y
  obtain ⟨f, hf⟩ : ∃ f : ι × ι → ℂ → ℂ, f = fun p z => exp (-(β * E p.1) + I * z * (E p.2 - E p.1)) * ent e x y p := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ι × ι → ℝ, u = fun p => wt E β p.1 * ‖ent e x y p‖ + wt E β p.2 * ‖ent e x y p‖ := ⟨_, rfl⟩
  have su : Summable u := hu ▸ (summable_left e hZ x y).add (summable_right e hZ x y)
  have bd : ∀ p z, z.im ∈ Icc 0 β → ‖f p z‖ ≤ u p := fun p z hz => by
    have e1 : (-((β : ℂ) * E p.1) + I * z * (E p.2 - E p.1)).re = -(β * E p.1) - z.im * (E p.2 - E p.1) := by
      simp [mul_re, sub_re, sub_im]; ring
    have h1 : -(β * E p.1) - z.im * (E p.2 - E p.1) ≤ max (-(β * E p.1)) (-(β * E p.2)) := by
      rcases le_total (E p.1) (E p.2) with h | h
      · exact le_max_of_le_left (by nlinarith [mul_nonneg hz.1 (sub_nonneg.2 h)])
      · exact le_max_of_le_right (by nlinarith [mul_nonneg (sub_nonneg.2 hz.2) (sub_nonneg.2 h)])
    have h2 : Real.exp (-(β * E p.1) - z.im * (E p.2 - E p.1)) ≤ wt E β p.1 + wt E β p.2 := by
      refine (Real.exp_le_exp.2 h1).trans ?_
      rcases max_cases (-(β * E p.1)) (-(β * E p.2)) with h | h <;> rw [h.1]
      · exact le_add_of_nonneg_right (wt_pos E β _).le
      · exact le_add_of_nonneg_left (wt_pos E β _).le
    rw [hf, hu]; beta_reduce
    rw [norm_mul, Complex.norm_exp, e1, ← add_mul]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have df : ∀ p, Differentiable ℂ (f p) := fun p => by rw [hf]; fun_prop
  refine ⟨fun z => (∑' p, f p z) / part E β, ?_, ?_, ⟨(∑' p, u p) / |part E β|, fun z hz => ?_⟩, fun t => ⟨?_, ?_⟩⟩
  · exact (continuousOn_tsum (fun p => (df p).continuous.continuousOn) su fun p z hz => bd p z hz).div_const _
  · exact (differentiableOn_tsum_of_summable_norm su (fun p => (df p).differentiableOn) (isOpen_Ioo.preimage continuous_im) fun p z hz => bd p z (Ioo_subset_Icc_self hz)).div_const _
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right (tsum_of_norm_bounded su.hasSum fun p => bd p z hz) (abs_nonneg _)
  · show (∑' p, f p t) / (part E β : ℂ) = _
    rw [therm_mul]
    congr 1; refine tsum_congr fun p => ?_
    rw [hU.ent_flow, hf, wt]; beta_reduce
    rw [Complex.exp_add]; push_cast; ring
  · show (∑' p, f p (t + β * I)) / (part E β : ℂ) = _
    rw [therm_mul' e hZ x (flow U t y)]
    congr 1; refine tsum_congr fun p => ?_
    rw [hU.ent_flow, hf, wt]; beta_reduce
    rw [← mul_assoc]
    congr 1
    push_cast
    rw [← Complex.exp_add]
    congr 1
    linear_combination (β * ((E p.2 : ℂ) - E p.1)) * I_mul_I

/-! ## The theorem -/

/-- **The flow fixes the thermal state.** A state is in heat balance with the clock of the energies `E` at the temperature `1/β` exactly when `Z = ∑ e^{−βE}` is finite and it is `b ↦ ∑ e^{−βE i} ⟪e i, b e i⟫ / Z`. -/
theorem kms_iff (hU : Clock e E U) (hβ : 0 < β) {φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ} (hφ : NState e φ) : Kms U β φ ↔ ∃ hZ : Summable (wt E β), φ = therm e E β hZ := by
  constructor
  swap
  · rintro ⟨hZ, rfl⟩; exact therm_kms hU hβ hZ
  intro h
  have hne : Nonempty ι := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have := hφ.normal.unique hasSum_empty
    exact one_ne_zero this
  obtain ⟨k⟩ := id hne
  obtain ⟨c, hc⟩ : ∃ c, c = exp (β * E k) * φ (jump e k k) := ⟨_, rfl⟩
  have hw : ∀ i, φ (jump e i i) = wt E β i * c := fun i => by
    rw [h.weight hU hβ i k, hc, wt, ← mul_assoc]
    congr 1
    push_cast
    rw [← Complex.exp_add]; congr 1; ring
  have hs := hφ.normal
  simp only [hw] at hs
  have hc0 : c ≠ 0 := fun h0 => by
    rw [h0] at hs; simp only [mul_zero] at hs
    exact one_ne_zero (hs.unique hasSum_zero)
  have hs2 : HasSum (fun i => (wt E β i : ℂ)) (1 / c) := by
    have := hs.div_const c
    simpa only [mul_div_cancel_right₀ _ hc0] using this
  have hZ : Summable (wt E β) := Complex.summable_ofReal.1 hs2.summable
  have hpc : (part E β : ℂ) = 1 / c := (by exact_mod_cast hZ.hasSum : HasSum (fun i => (wt E β i : ℂ)) (part E β : ℂ)).unique hs2
  refine ⟨hZ, LinearMap.ext fun b => ?_⟩
  rw [therm_apply, hpc, div_div_eq_mul_div, div_one, ← tsum_mul_right, ← (h.hasSum hU hβ hφ b).tsum_eq]
  exact tsum_congr fun i => by rw [hw]; ring

/-- **There is a state in heat balance exactly when the partition function is finite.** -/
theorem exists_kms_iff [Nonempty ι] (hU : Clock e E U) (hβ : 0 < β) : (∃ φ, NState e φ ∧ Kms U β φ) ↔ Summable (wt E β) :=
  ⟨fun ⟨_, h1, h2⟩ => ((kms_iff hU hβ h1).1 h2).1, fun hZ => ⟨_, therm_state e hZ, therm_kms hU hβ hZ⟩⟩

/-- **Never two.** -/
theorem kms_unique (hU : Clock e E U) (hβ : 0 < β) {φ ψ : (H →L[ℂ] H) →ₗ[ℂ] ℂ} (h1 : NState e φ) (h2 : NState e ψ) (k1 : Kms U β φ) (k2 : Kms U β ψ) : φ = ψ := by
  obtain ⟨_, a⟩ := (kms_iff hU hβ h1).1 k1
  obtain ⟨_, b⟩ := (kms_iff hU hβ h2).1 k2
  rw [a, b]

/-- **Every list of energies has a clock.** -/
theorem exists_clock (e : HilbertBasis ι ℂ H) (E : ι → ℝ) : ∃ U : ℝ → H ≃ₗᵢ[ℂ] H, Clock e E U := by
  classical
  have n1 : ∀ (t : ℝ) i, ‖exp (I * t * E i)‖ = 1 := fun t i => by rw [show I * (t : ℂ) * E i = ((t * E i : ℝ) : ℂ) * I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
  have ho : ∀ t : ℝ, Orthonormal ℂ fun i => exp (I * t * E i) • e i := fun t => by
    refine orthonormal_iff_ite.2 fun i j => ?_
    rw [inner_smul_left, inner_smul_right, inner_e]
    split_ifs with h
    · subst h
      rw [mul_one, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, n1]; simp
    · simp
  have hd : ∀ t : ℝ, ⊤ ≤ (Submodule.span ℂ (range fun i => exp (I * t * E i) • e i)).topologicalClosure := fun t => by
    rw [← e.dense_span]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    have := Submodule.smul_mem _ (exp (I * t * E i))⁻¹ (Submodule.subset_span (R := ℂ) (mem_range_self (f := fun i => exp (I * t * E i) • e i) i))
    simpa only [smul_smul, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_smul, SetLike.mem_coe] using this
  refine ⟨fun t => e.repr.trans (HilbertBasis.mk (ho t) (hd t)).repr.symm, fun t i => ?_⟩
  rw [LinearIsometryEquiv.trans_apply, e.repr_self, HilbertBasis.repr_symm_single, HilbertBasis.coe_mk]

end RH.ThermalFlow

#print axioms RH.ThermalFlow.kms_iff
#print axioms RH.ThermalFlow.exists_kms_iff
#print axioms RH.ThermalFlow.exists_clock
