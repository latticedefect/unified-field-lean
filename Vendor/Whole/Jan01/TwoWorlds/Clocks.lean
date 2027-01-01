import Vendor.Whole.Jan01.FrontPage.World

/-!
# The warm state knows the clock

**In plain words.** The clock of a world fixes its warm state (`RH.ThermalFlow.kms_iff`). Here is the way back: from the warm state at one temperature the clock can be read off, up to the zero of energy. So heat and time say the same thing, in both directions.

* `coef_clock`, `turn_of_eigen`, `clock_ext`: a vector made of levels of one energy turns at that energy; a clock is known from its levels.
* `therm_other`: the warm state lives on every basis of the space, not only on its own levels.
* **`heat_turns`**: if the warm state has no entry between two different vectors of a basis `v`, then each vector of `v` turns under the clock at the rate `−log(w Z)/β`, `w` its weight.
* **`heat_fixes_clock`**: two worlds on one space have the same warm state at the temperature `1/β` exactly if their clocks differ by a phase `e^{itc}`, the zero of energy. `therm_shift`: moving the zero changes nothing.
* `clock_deriv`, `clock_continuous`: the speed of the clock on a vector of finite energy; it runs without jumps.

**What it is not.** It is the easy case, with a list of energies, of the theorem of Tomita and Takesaki that every faithful state has a flow of its own. The finite case, for tables of weights, is `energy_fibre` in `Physics/Thermal/Statistics.lean` of github.com/emad-ii/physics.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwoWorlds

open Complex Set Filter RH.ThermalFlow RH.LeadJoins RH.CascadeScout

open scoped Topology InnerProductSpace ComplexOrder

variable {ι ι' : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {e : HilbertBasis ι ℂ H} {E : ι → ℝ} {U : ℝ → H ≃ₗᵢ[ℂ] H} {e' : HilbertBasis ι' ℂ H} {E' : ι' → ℝ} {U' : ℝ → H ≃ₗᵢ[ℂ] H} {β : ℝ}

/-! ## 1. Vectors under the clock -/

theorem coef_clock (hU : Clock e E U) (t : ℝ) (i : ι) (x : H) : ⟪e i, U t x⟫_ℂ = exp (I * t * E i) * ⟪e i, x⟫_ℂ := by
  have h3 : e i = U t ((U t).symm (e i)) := ((U t).apply_symm_apply _).symm
  conv_lhs => rw [h3]
  rw [LinearIsometryEquiv.inner_map_map, hU.symm_apply, inner_smul_left, ← Complex.exp_conj]
  congr 2
  simp

theorem ext_basis (e : HilbertBasis ι ℂ H) {x y : H} (h : ∀ i, ⟪e i, x⟫_ℂ = ⟪e i, y⟫_ℂ) : x = y :=
  e.repr.injective (lp.ext (funext fun i => by rw [e.repr_apply_apply, e.repr_apply_apply, h]))

/-- **A vector made of levels of one energy turns at that energy.** -/
theorem turn_of_eigen (hU : Clock e E U) {v : H} {c : ℝ} (h : ∀ i, ⟪e i, v⟫_ℂ ≠ 0 → E i = c) (t : ℝ) : U t v = exp (I * t * c) • v :=
  ext_basis e fun i => by
    rw [coef_clock hU, inner_smul_right]
    by_cases h0 : ⟪e i, v⟫_ℂ = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [h i h0]

/-- A clock is known from its levels. -/
theorem clock_ext {V : ℝ → H ≃ₗᵢ[ℂ] H} (hU : Clock e E U) (hV : Clock e E V) (t : ℝ) : U t = V t :=
  LinearIsometryEquiv.ext fun x => ext_basis e fun i => by rw [coef_clock hU, coef_clock hV]

/-- **The speed of the clock** on a vector `x` of finite energy, `g` the energy times `x`. -/
theorem clock_deriv (hU : Clock e E U) {x g : H} (hg : ∀ i, ⟪e i, g⟫_ℂ = E i * ⟪e i, x⟫_ℂ) (y : H) :
    HasDerivAt (fun t : ℝ => ⟪y, U t x⟫_ℂ) (I * ⟪y, g⟫_ℂ) 0 := by
  have s : ∀ t : ℝ, HasSum (fun i => ⟪y, e i⟫_ℂ * (exp (I * t * E i) * ⟪e i, x⟫_ℂ)) ⟪y, U t x⟫_ℂ := fun t => by
    have := e.hasSum_inner_mul_inner y (U t x)
    simpa only [coef_clock hU] using this
  have d : ∀ (i : ι) (t : ℝ), HasDerivAt (fun t : ℝ => ⟪y, e i⟫_ℂ * (exp (I * t * E i) * ⟪e i, x⟫_ℂ)) (⟪y, e i⟫_ℂ * (I * exp (I * t * E i) * ⟪e i, g⟫_ℂ)) t := fun i t => by
    have h1 : HasDerivAt (fun t : ℝ => I * (t : ℂ) * E i) (I * E i) t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul I).mul_const (E i : ℂ)
    have h2 := (h1.cexp.mul_const ⟪e i, x⟫_ℂ).const_mul ⟪y, e i⟫_ℂ
    exact h2.congr_deriv (by rw [hg]; ring)
  have b : ∀ (i : ι) (t : ℝ), ‖⟪y, e i⟫_ℂ * (I * exp (I * t * E i) * ⟪e i, g⟫_ℂ)‖ ≤ ‖⟪e i, y⟫_ℂ‖ ^ 2 + ‖⟪e i, g⟫_ℂ‖ ^ 2 := fun i t => by
    have h1 : ‖exp (I * t * E i)‖ = 1 := by
      have := norm_phase (t * E i); rw [← this]; congr 2; push_cast; ring
    rw [norm_mul, norm_mul, norm_mul, norm_I, h1, one_mul, one_mul, norm_inner_symm]
    nlinarith [sq_nonneg (‖⟪e i, y⟫_ℂ‖ - ‖⟪e i, g⟫_ℂ‖), sq_nonneg (‖⟪e i, y⟫_ℂ‖ + ‖⟪e i, g⟫_ℂ‖)]
  have k := hasDerivAt_tsum ((parseval e y).add (parseval e g)).summable d b (s 0).summable 0
  have e1 : (fun t : ℝ => ∑' i, ⟪y, e i⟫_ℂ * (exp (I * t * E i) * ⟪e i, x⟫_ℂ)) = fun t => ⟪y, U t x⟫_ℂ := funext fun t => (s t).tsum_eq
  rw [e1] at k
  refine k.congr_deriv ?_
  symm
  rw [← (e.hasSum_inner_mul_inner y g).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  simp only [ofReal_zero, mul_zero, zero_mul, exp_zero, mul_one]; ring

/-- The clock runs without jumps. -/
theorem clock_continuous (hU : Clock e E U) (y x : H) : Continuous fun t : ℝ => ⟪y, U t x⟫_ℂ := by
  have s : ∀ t : ℝ, ∑' i, ⟪y, e i⟫_ℂ * (exp (I * t * E i) * ⟪e i, x⟫_ℂ) = ⟪y, U t x⟫_ℂ := fun t => by
    have := e.hasSum_inner_mul_inner y (U t x)
    simpa only [coef_clock hU] using this.tsum_eq
  rw [← funext s]
  refine continuous_tsum (fun i => by fun_prop) ((parseval e y).add (parseval e x)).summable fun i t => ?_
  have h1 : ‖exp (I * t * E i)‖ = 1 := by
    have := norm_phase (t * E i); rw [← this]; congr 2; push_cast; ring
  rw [norm_mul, norm_mul, h1, one_mul, norm_inner_symm]
  nlinarith [sq_nonneg (‖⟪e i, y⟫_ℂ‖ - ‖⟪e i, x⟫_ℂ‖), sq_nonneg (‖⟪e i, y⟫_ℂ‖ + ‖⟪e i, x⟫_ℂ‖)]

/-! ## 2. The warm state on another basis -/

/-- **The warm state lives on every basis.** -/
theorem therm_other [Nonempty ι] (hZ : Summable (wt E β)) (v : HilbertBasis ι' ℂ H) : NState v (therm e E β hZ) where
  pos := (therm_state e hZ).pos
  one := (therm_state e hZ).one
  normal := by
    have hp : (part E β : ℂ) ≠ 0 := by exact_mod_cast (part_pos hZ).ne'
    obtain ⟨g, hg⟩ : ∃ g : ι × ι' → ℝ, g = fun p => wt E β p.1 * ‖⟪v p.2, e p.1⟫_ℂ‖ ^ 2 := ⟨_, rfl⟩
    have g0 : 0 ≤ g := fun p => by rw [hg]; exact mul_nonneg (wt_pos _ _ _).le (sq_nonneg _)
    have row : ∀ k, HasSum (fun i => g (k, i)) (wt E β k) := fun k => by
      have a := (parseval v (e k)).mul_left (wt E β k)
      rw [e.orthonormal.1 k, one_pow, mul_one] at a
      rw [hg]; exact a
    have sg : Summable g := (summable_prod_of_nonneg g0).2 ⟨fun k => (row k).summable, by simpa only [(row _).tsum_eq] using hZ⟩
    have tot : ∑' p, g p = part E β := by rw [sg.tsum_prod]; exact tsum_congr fun k => (row k).tsum_eq
    have col : HasSum (fun i => ∑' k, g (k, i)) (part E β) := by
      have a := ((Equiv.prodComm ι' ι).hasSum_iff.2 sg.hasSum)
      rw [tot] at a
      exact a.prod_fiberwise fun i => (sg.prod_symm.prod_factor i).hasSum
    have b : HasSum (fun i => ((∑' k, g (k, i) : ℝ) : ℂ) / part E β) ((part E β : ℂ) / part E β) :=
      (show HasSum (fun i => ((∑' k, g (k, i) : ℝ) : ℂ)) (part E β : ℂ) by exact_mod_cast col).div_const _
    rw [div_self hp] at b
    refine b.congr_fun fun i => ?_
    rw [therm_apply, Complex.ofReal_tsum]
    congr 1
    refine tsum_congr fun k => ?_
    rw [hg, jump_apply, inner_smul_right, ← inner_conj_symm (e k) (v i), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl

/-- **The warm state sees everything**: the mean of `|a|²` is positive unless `a = 0`. -/
theorem therm_faithful [Nonempty ι] (hZ : Summable (wt E β)) {a : H →L[ℂ] H} (ha : a ≠ 0) : 0 < (therm e E β hZ (star a * a)).re := by
  obtain ⟨i, hi⟩ : ∃ i, a (e i) ≠ 0 := by
    by_contra h
    push Not at h
    refine ha (ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 e.dense_span) ?_)
    rintro _ ⟨i, rfl⟩
    rw [h i]; rfl
  have e1 : ∀ i, (wt E β i : ℂ) * ⟪e i, (star a * a) (e i)⟫_ℂ = ((wt E β i * ‖a (e i)‖ ^ 2 : ℝ) : ℂ) := fun i => by
    rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have s := diag_summable e hZ (star a * a)
  simp only [e1] at s
  have s' := Complex.summable_ofReal.1 s
  rw [therm_apply]
  simp only [e1]
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_div, ofReal_re]
  refine div_pos (s'.tsum_pos (fun i => mul_nonneg (wt_pos E β i).le (sq_nonneg _)) i ?_) (part_pos hZ)
  exact mul_pos (wt_pos E β i) (pow_pos (norm_pos_iff.2 hi) 2)

/-! ## 3. The clock from the heat -/

/-- **The clock read off the warm state.** -/
theorem heat_turns [Nonempty ι] (hU : Clock e E U) (hβ : 0 < β) (hZ : Summable (wt E β)) (v : HilbertBasis ι' ℂ H)
    (off : ∀ j k, j ≠ k → therm e E β hZ (jump v j k) = 0) (j : ι') (t : ℝ) :
    U t (v j) = exp (I * t * ((-(Real.log ((therm e E β hZ (jump v j j)).re * part E β) / β) : ℝ) : ℂ)) • v j := by
  classical
  refine turn_of_eigen hU (fun i hi => ?_) t
  have h1 := known_of_off (therm_other hZ v) off (InnerProductSpace.rankOne ℂ (v j) (e i))
  have h2 := h1.unique (hasSum_single j fun k hk => by
    rw [InnerProductSpace.rankOne_apply, inner_smul_right, inner_e, if_neg hk, mul_zero, mul_zero])
  rw [InnerProductSpace.rankOne_apply, inner_smul_right, inner_e, if_pos rfl, mul_one, therm_apply, tsum_eq_single i fun k hk => ?_] at h2
  swap
  · rw [InnerProductSpace.rankOne_apply, inner_smul_right, inner_e, if_neg hk.symm, zero_mul, mul_zero]
  rw [InnerProductSpace.rankOne_apply, inner_smul_right, inner_e, if_pos rfl, one_mul] at h2
  have hp := part_pos hZ
  have hpc : (part E β : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h3 : therm e E β hZ (jump v j j) = ((wt E β i / part E β : ℝ) : ℂ) := by
    refine mul_right_cancel₀ hi ?_
    rw [← h2]; push_cast; ring
  rw [h3, ofReal_re, div_mul_cancel₀ _ hp.ne', wt, Real.log_exp]
  field_simp

/-- **The warm state fixes the clock**, up to the zero of energy. -/
theorem heat_fixes_clock [Nonempty ι] [Nonempty ι'] (hU : Clock e E U) (hU' : Clock e' E' U') (hβ : 0 < β) (hZ : Summable (wt E β)) (hZ' : Summable (wt E' β)) :
    therm e E β hZ = therm e' E' β hZ' ↔ ∃ c : ℝ, ∀ t x, U t x = exp (I * t * c) • U' t x := by
  classical
  constructor
  · intro h
    have off : ∀ j k, j ≠ k → therm e' E' β hZ' (jump e' j k) = 0 := fun j k hjk => by
      rw [therm_apply]
      have : ∀ i, (wt E' β i : ℂ) * ⟪e' i, jump e' j k (e' i)⟫_ℂ = 0 := fun i => by
        rw [jump_apply, inner_smul_right, inner_e, inner_e]
        by_cases h1 : k = i
        · rw [if_neg (show i ≠ j from fun h => hjk (h ▸ h1.symm)), mul_zero, mul_zero]
        · rw [if_neg h1, zero_mul, mul_zero]
      simp only [this, tsum_zero, zero_div]
    have k := heat_turns hU hβ hZ e' (by rw [h]; exact off)
    have hp := part_pos hZ
    have hp' := part_pos hZ'
    refine ⟨-(Real.log (part E β / part E' β) / β), fun t x => ext_basis e' fun j => ?_⟩
    have h1 : Clock e' (fun j => -(Real.log ((therm e E β hZ (jump e' j j)).re * part E β) / β)) U := fun t j => k j t
    rw [coef_clock h1, inner_smul_right, coef_clock hU', ← mul_assoc, ← exp_add]
    congr 2
    have h2 : Real.log ((therm e E β hZ (jump e' j j)).re * part E β) = -(β * E' j) + Real.log (part E β / part E' β) := by
      rw [h, therm_jump, ofReal_re, div_mul_eq_mul_div, mul_div_assoc, Real.log_mul (wt_pos _ _ _).ne' (div_pos hp hp').ne', wt, Real.log_exp]
    rw [h2]
    have : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    push_cast
    field_simp
    ring
  · rintro ⟨c, hc⟩
    have hs : ∀ t x, (U t).symm x = exp (-(I * t * c)) • (U' t).symm x := fun t x => by
      rw [LinearIsometryEquiv.symm_apply_eq, map_smul, hc, LinearIsometryEquiv.apply_symm_apply, smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul]
    have hf : ∀ t b, flow U t b = flow U' t b := fun t b => by
      ext x
      show U t (b ((U t).symm x)) = U' t (b ((U' t).symm x))
      rw [hs, map_smul, map_smul, hc, smul_smul, ← exp_add, neg_add_cancel, exp_zero, one_smul]
    have k : Kms U' β (therm e E β hZ) := fun a b => by
      obtain ⟨F, h1, h2, h3, h4⟩ := therm_kms hU hβ hZ a b
      exact ⟨F, h1, h2, h3, fun t => by rw [← hf]; exact h4 t⟩
    obtain ⟨_, h⟩ := (kms_iff hU' hβ (therm_other hZ e')).1 k
    exact h

/-- The zero of energy does not change the warm state. -/
theorem therm_shift [Nonempty ι] (hβ : 0 < β) (m : ℝ) (hZ : Summable (wt E β)) (hZ' : Summable (wt (fun i => E i - m) β)) :
    therm e (fun i => E i - m) β hZ' = therm e E β hZ := by
  obtain ⟨V, hV⟩ := exists_clock e E
  obtain ⟨V', hV'⟩ := exists_clock e fun i => E i - m
  refine (heat_fixes_clock hV' hV hβ hZ' hZ).2 ⟨-m, fun t x => ext_basis e fun k => ?_⟩
  rw [coef_clock hV', inner_smul_right, coef_clock hV, ← mul_assoc, ← exp_add]
  congr 2
  push_cast; ring

end RH.TwoWorlds
