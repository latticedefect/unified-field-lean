import Vendor.Whole.Dec31.ThermalFlow.Levels

/-!
# Constant in time, with the thermal counts: when is it the thermal state?

**In plain words.** Count how often each level is found, and watch that nothing changes in time. Is a system that passes both tests warm? Exactly when no two of its levels have one energy. If two do, the two can
stand in a fixed relation to each other that no count of levels sees and that time does not wash out.

* `Steady`: a state that is constant in time. `NState.right`, `NState.left`: a state is the sum of its parts on the levels.
* `known_of_off`: a state with no entry between two different levels is known from its counts. `Steady.off`: in a state that is constant in time, every entry between levels of different energy is zero.
* **`steady_known`**: if no two levels have one energy, a steady state is known from its counts.
* `twin`: for two levels of one energy, the thermal state with the two joined. `twin_state`, `twin_steady`, `twin_counts`, `twin_ne`.
* **`counts_iff`**: every steady state with the thermal counts is the thermal state iff no two levels have one energy.
* **`primes_counted`**: for the energies `log n` every steady state is known from its counts; with the counts `n^{−β}/ζ(β)` it is the state in heat balance.

For gravity's lattice the answer is the other one, at every coupling: `Twins.lean`.

Used by name: `Clock`, `NState`, `Kms`, `NState.cs`, `Clock.flow_jump`, `therm`, `therm_state`, `therm_kms`, `kms_iff`, `wt_logE` (`Dec31/ThermalFlow`). The question is that of `Derivations/StationaryCoherence.lean`
(github.com/emad-ii/physics), which has one example with eight modes; the equivalence and both applications are for our objects.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.LeadJoins

open Set Filter Complex RH.ThermalFlow RH.BostConnes

open scoped Topology InnerProductSpace ComplexOrder

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {e : HilbertBasis ι ℂ H} {E : ι → ℝ} {U : ℝ → H ≃ₗᵢ[ℂ] H} {β : ℝ} {φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ}

/-- **Constant in time.** -/
def Steady (U : ℝ → H ≃ₗᵢ[ℂ] H) (φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ) : Prop := ∀ (t : ℝ) (b : H →L[ℂ] H), φ (flow U t b) = φ b

/-! ## 1. A state is the sum of its parts on the levels -/

/-- The part of the space on finitely many levels. -/
def slab (e : HilbertBasis ι ℂ H) (s : Finset ι) : H →L[ℂ] H := ∑ i ∈ s, jump e i i

theorem slab_star (s : Finset ι) : star (1 - slab e s) = 1 - slab e s := by
  rw [slab, star_sub, star_one, star_sum]; simp only [star_jump]

theorem slab_sq (s : Finset ι) : (1 - slab e s) * (1 - slab e s) = 1 - slab e s := by
  classical
  have h4 : slab e s * slab e s = slab e s := by
    rw [slab, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => jump_mul_jump_ne e hj.symm) fun hn => absurd hi hn, jump_mul_jump]
  rw [mul_sub, mul_one, sub_mul, one_mul, h4, sub_self, sub_zero]

/-- What is left outside finitely many levels goes to zero. -/
theorem _root_.RH.ThermalFlow.NState.tail (hφ : NState e φ) (C : ℝ) : Tendsto (fun s : Finset ι => √(C * (φ (1 - slab e s)).re)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : Finset ι => C * (φ (1 - slab e s)).re) atTop (𝓝 0) := by
    have := ((continuous_re.tendsto _).comp (tendsto_const_nhds.sub hφ.normal : Tendsto (fun s : Finset ι => 1 - ∑ i ∈ s, φ (jump e i i)) atTop (𝓝 (1 - 1)))).const_mul C
    simp only [sub_self, zero_re, mul_zero] at this
    refine this.congr fun s => ?_
    rw [Function.comp_apply, map_sub, hφ.one, slab, map_sum]
  have := (Real.continuous_sqrt.tendsto 0).comp h1
  rwa [Real.sqrt_zero] at this

theorem _root_.RH.ThermalFlow.NState.right (hφ : NState e φ) (b : H →L[ℂ] H) : HasSum (fun i => φ (b * jump e i i)) (φ b) := by
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) (hφ.tail (φ (star (star b) * star b)).re)
  refine Real.le_sqrt_of_sq_le ?_
  have h := hφ.cs (star b) (1 - slab e s)
  rw [slab_star, slab_sq, star_star, mul_sub, mul_one, map_sub, slab, Finset.mul_sum, map_sum] at h
  rw [norm_sub_rev, star_star, slab]
  exact h

theorem _root_.RH.ThermalFlow.NState.left (hφ : NState e φ) (b : H →L[ℂ] H) : HasSum (fun i => φ (jump e i i * b)) (φ b) := by
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) (hφ.tail (φ (star b * b)).re)
  refine Real.le_sqrt_of_sq_le ?_
  have h := hφ.cs (1 - slab e s) b
  rw [slab_star, slab_sq, sub_mul, one_mul, map_sub, slab, Finset.sum_mul, map_sum] at h
  rw [norm_sub_rev, mul_comm, slab]
  exact h

theorem jump_mid (i j : ι) (b : H →L[ℂ] H) : jump e i i * (b * jump e j j) = ⟪e i, b (e j)⟫_ℂ • jump e i j := by
  ext x; simp [jump_apply, mul_apply_eq_comp, smul_smul, mul_comm]

/-- **A state with no entry between two different levels is known from its counts.** -/
theorem known_of_off (hφ : NState e φ) (h : ∀ i j, i ≠ j → φ (jump e i j) = 0) (b : H →L[ℂ] H) :
    HasSum (fun i => φ (jump e i i) * ⟪e i, b (e i)⟫_ℂ) (φ b) := by
  refine (hφ.right b).congr_fun fun j => ?_
  have h1 := hφ.left (b * jump e j j)
  simp only [jump_mid, map_smul, smul_eq_mul] at h1
  rw [h1.unique (hasSum_single j fun i hi => by rw [h i j hi, mul_zero]), mul_comm]

/-- **In a steady state the entries between levels of different energy are zero.** -/
theorem Steady.off (hU : Clock e E U) (h : Steady U φ) {i j : ι} (hE : E i ≠ E j) : φ (jump e i j) = 0 := by
  have hd : (E i : ℂ) - E j ≠ 0 := by rw [← ofReal_sub]; exact_mod_cast sub_ne_zero.2 hE
  have h1 := h (Real.pi / (E i - E j)) (jump e i j)
  rw [hU.flow_jump, map_smul, smul_eq_mul] at h1
  have e1 : I * ((Real.pi / (E i - E j) : ℝ) : ℂ) * (E i - E j) = Real.pi * I := by push_cast; field_simp
  rw [e1, exp_pi_mul_I] at h1
  linear_combination (-1 / 2 : ℂ) * h1

/-- **With no two levels of one energy, a steady state is known from its counts.** -/
theorem steady_known (hU : Clock e E U) (hE : Function.Injective E) (hφ : NState e φ) (h : Steady U φ) (b : H →L[ℂ] H) :
    HasSum (fun i => φ (jump e i i) * ⟪e i, b (e i)⟫_ℂ) (φ b) := known_of_off hφ (fun _ _ hij => h.off hU (hE.ne hij)) b

/-! ## 2. Two levels of one energy, joined -/

/-- The entries of an observable after the time `t`. -/
theorem entry_flow (hU : Clock e E U) (t : ℝ) (b : H →L[ℂ] H) (i j : ι) : ⟪e i, flow U t b (e j)⟫_ℂ = exp (I * t * (E i - E j)) * ⟪e i, b (e j)⟫_ℂ := by
  have h2 : flow U t b (e j) = U t (b ((U t).symm (e j))) := rfl
  have h3 : e i = U t ((U t).symm (e i)) := ((U t).apply_symm_apply _).symm
  rw [h2]
  conv_lhs => rw [h3]
  rw [LinearIsometryEquiv.inner_map_map, hU.symm_apply, hU.symm_apply, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.exp_conj, ← Complex.exp_add]
  congr 2
  simp; ring

theorem entry_flow_same (hU : Clock e E U) (t : ℝ) (b : H →L[ℂ] H) {i j : ι} (h : E i = E j) : ⟪e i, flow U t b (e j)⟫_ℂ = ⟪e i, b (e j)⟫_ℂ := by
  rw [entry_flow hU, h, sub_self, mul_zero, exp_zero, one_mul]

/-- The thermal state is constant in time. -/
theorem therm_steady (hU : Clock e E U) (hZ : Summable (wt E β)) : Steady U (therm e E β hZ) := fun t b => by
  simp only [therm_apply, entry_flow_same hU t b rfl]

/-- **The thermal state with the levels `i` and `j` joined.** -/
def twin (e : HilbertBasis ι ℂ H) (E : ι → ℝ) (β : ℝ) (hZ : Summable (wt E β)) (i j : ι) : (H →L[ℂ] H) →ₗ[ℂ] ℂ where
  toFun b := therm e E β hZ b + ((wt E β i / part E β : ℝ) : ℂ) * (⟪e i, b (e j)⟫_ℂ + ⟪e j, b (e i)⟫_ℂ)
  map_add' a b := by simp only [map_add, add_apply, inner_add_right]; ring
  map_smul' c a := by simp only [map_smul, smul_apply, inner_smul_right, smul_eq_mul, RingHom.id_apply]; ring

variable {hZ : Summable (wt E β)} {i j : ι}

theorem twin_apply (b : H →L[ℂ] H) : twin e E β hZ i j b = therm e E β hZ b + ((wt E β i / part E β : ℝ) : ℂ) * (⟪e i, b (e j)⟫_ℂ + ⟪e j, b (e i)⟫_ℂ) := rfl

/-- It has the thermal counts. -/
theorem twin_counts (hij : i ≠ j) (k : ι) : twin e E β hZ i j (jump e k k) = ((wt E β k / part E β : ℝ) : ℂ) := by
  classical
  have h : ∀ a b : ι, a ≠ b → ⟪e a, jump e k k (e b)⟫_ℂ = 0 := fun a b hab => by
    rw [jump_apply, inner_smul_right, inner_e, inner_e]
    by_cases h1 : k = b
    · rw [if_neg (show a ≠ k from fun h => hab (h.trans h1)), mul_zero]
    · rw [if_neg h1, zero_mul]
  rw [twin_apply, h i j hij, h j i hij.symm, add_zero, mul_zero, add_zero, therm_jump]

theorem twin_state (hij : i ≠ j) (hE : E i = E j) : NState e (twin e E β hZ i j) := by
  classical
  have hne : Nonempty ι := ⟨i⟩
  have hp := part_pos hZ
  have hs := therm_state e hZ
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have e1 : ∀ k l, ⟪e k, (star a * a) (e l)⟫_ℂ = ⟪a (e k), a (e l)⟫_ℂ := fun k l => by
      rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have e2 : ∀ k, (wt E β k : ℂ) * ⟪e k, (star a * a) (e k)⟫_ℂ = ((wt E β k * ‖a (e k)‖ ^ 2 : ℝ) : ℂ) := fun k => by
      rw [e1, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have e3 : ⟪a (e i), a (e j)⟫_ℂ + ⟪a (e j), a (e i)⟫_ℂ = ((2 * (⟪a (e i), a (e j)⟫_ℂ).re : ℝ) : ℂ) := by
      rw [← inner_conj_symm (a (e j)) (a (e i)), Complex.add_conj]
    have sm : Summable fun k => wt E β k * ‖a (e k)‖ ^ 2 := by
      have := diag_summable e hZ (star a * a)
      simp only [e2] at this
      exact Complex.summable_ofReal.1 this
    have h1 : wt E β i * ‖a (e i)‖ ^ 2 + wt E β j * ‖a (e j)‖ ^ 2 ≤ ∑' k, wt E β k * ‖a (e k)‖ ^ 2 := by
      have := sm.sum_le_tsum {i, j} fun k _ => mul_nonneg (wt_pos E β k).le (sq_nonneg _)
      rwa [Finset.sum_pair hij] at this
    have hw : wt E β j = wt E β i := by rw [wt, wt, hE]
    have h2 : 0 ≤ ‖a (e i)‖ ^ 2 + 2 * (⟪a (e i), a (e j)⟫_ℂ).re + ‖a (e j)‖ ^ 2 := by
      have := norm_add_sq (𝕜 := ℂ) (a (e i)) (a (e j))
      rw [show (⟪a (e i), a (e j)⟫_ℂ).re = RCLike.re ⟪a (e i), a (e j)⟫_ℂ from rfl, ← this]
      positivity
    rw [twin_apply, therm_apply, e1, e1, e3]
    simp only [e2]
    rw [← Complex.ofReal_tsum, ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.zero_le_real, div_mul_eq_mul_div, ← add_div]
    refine div_nonneg ?_ hp.le
    rw [hw] at h1
    nlinarith [mul_nonneg (wt_pos E β i).le h2]
  · rw [twin_apply, hs.one, one_apply_eq_self, one_apply_eq_self, inner_e, inner_e, if_neg hij, if_neg hij.symm, add_zero, mul_zero, add_zero]
  · simp only [twin_counts hij, ← therm_jump e hZ]
    exact hs.normal

theorem twin_steady (hU : Clock e E U) (hE : E i = E j) : Steady U (twin e E β hZ i j) := fun t b => by
  rw [twin_apply, twin_apply, entry_flow_same hU t b hE, entry_flow_same hU t b hE.symm, therm_steady hU hZ t b]

/-- And it is not the thermal state. -/
theorem twin_ne (hij : i ≠ j) : twin e E β hZ i j ≠ therm e E β hZ := fun h => by
  classical
  have hne : Nonempty ι := ⟨i⟩
  have h1 := LinearMap.congr_fun h (jump e i j)
  rw [twin_apply, add_eq_left, jump_apply, jump_apply, inner_smul_right, inner_smul_right] at h1
  simp only [inner_e, if_pos, if_neg hij.symm, zero_mul, add_zero, mul_one] at h1
  exact (div_pos (wt_pos E β i) (part_pos hZ)).ne' (by exact_mod_cast h1)

/-- **A steady state with the thermal counts is always the thermal state, exactly when no two levels have one energy.** -/
theorem counts_iff (hU : Clock e E U) (hZ : Summable (wt E β)) :
    (∀ φ, NState e φ → Steady U φ → (∀ k, φ (jump e k k) = ((wt E β k / part E β : ℝ) : ℂ)) → φ = therm e E β hZ) ↔ Function.Injective E := by
  constructor
  · intro h i j hE
    by_contra hij
    exact twin_ne hij (h _ (twin_state hij hE) (twin_steady hU hE) (twin_counts hij))
  · intro hE φ hφ h1 h2
    have hne : Nonempty ι := by
      by_contra hn
      rw [not_nonempty_iff] at hn
      exact one_ne_zero (hφ.normal.unique hasSum_empty)
    refine LinearMap.ext fun b => (steady_known hU hE hφ h1 b).unique ?_
    have := steady_known hU hE (therm_state e hZ) (therm_steady hU hZ) b
    simpa only [h2, therm_jump] using this

/-! ## 3. The primes -/

/-- No two states of the primon gas have one energy. -/
theorem logE_injective : Function.Injective logE := fun m n h => by
  have h1 : (m : ℝ) + 1 = n + 1 := Real.log_injOn_pos (by rw [mem_Ioi]; positivity) (by rw [mem_Ioi]; positivity) h
  exact_mod_cast add_right_cancel h1

/-- **The primes are known from their counts**: every steady state of the gas with energies `log n` is the sum of its counts, and one with the counts `n^{−β}/ζ(β)` is in heat balance at `1/β`. -/
theorem primes_counted {e : HilbertBasis ℕ ℂ H} {U : ℝ → H ≃ₗᵢ[ℂ] H} (hU : Clock e logE U) {φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ} (hφ : NState e φ) (h : Steady U φ) :
    (∀ b, HasSum (fun n => φ (jump e n n) * ⟪e n, b (e n)⟫_ℂ) (φ b)) ∧
      ∀ β : ℝ, 1 < β → (∀ n, φ (jump e n n) = ((((n : ℝ) + 1) ^ (-β) : ℝ) : ℂ) / riemannZeta β) → Kms U β φ := by
  refine ⟨steady_known hU logE_injective hφ h, fun β hβ hc => ?_⟩
  have hZ : Summable (wt logE β) := by rw [wt_logE]; exact (bcZ_summable_iff β).2 hβ
  have h0 : (0 : ℝ) < β := by linarith
  have e1 : ((part logE β : ℝ) : ℂ) = riemannZeta β := ((primes_kms hU h0).2 hβ).2
  rw [(counts_iff hU hZ).2 logE_injective φ hφ h fun n => ?_]
  · exact therm_kms hU h0 hZ
  · rw [hc, ← e1, ← ofReal_div]
    congr 2
    rw [wt, logE, Real.rpow_def_of_pos (by positivity)]; congr 1; ring

end RH.LeadJoins

#print axioms RH.LeadJoins.steady_known
#print axioms RH.LeadJoins.counts_iff
#print axioms RH.LeadJoins.primes_counted
