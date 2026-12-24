import Vendor.Whole.Dec24.GravityLaw.ManyPoints.GroundOne

/-!
# The vacuum of `N` coupled points of space is unique

* `indV A`: multiplication by the indicator of a set of configurations.
* `res_nonneg`: the resolvent `(ham + 1)⁻¹` maps nonnegative states to nonnegative states.
* `res_comm_ind`: it commutes with the indicator of the set where a nonnegative state of lowest energy is nonzero.
* `cross_zero`: hence the energy form splits over this set and its complement; the coupling is a multiplication operator
  and splits as well, so the uncoupled energy form does too.
* `ground_ne_zero`: a nonzero state of lowest energy is nonzero almost everywhere, at every coupling.
* `ground_unique`: **the state of lowest energy is unique up to a factor, and it can be taken positive almost
  everywhere**. `lamN_gap`: the lowest eigenvalue is simple, `λ_0(ε) < λ_1(ε)`.

On the proof path: the correlations of the lattice theory do not depend on a choice of vacuum.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound

open scoped Topology ENNReal NNReal ComplexConjugate Real InnerProductSpace

/-! ## 1. Limits of bounded sequences, with their inner products -/

theorem weak_limit' {Q K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (A : Q →L[ℂ] K) (u : ℕ → Q) {C : ℝ}
    (hC : ∀ n, ‖u n‖ ≤ C) {x : K} (hx : Tendsto (fun n => A (u n)) atTop (𝓝 x)) :
    ∃ v, A v = x ∧ ∀ w, (∀ n, ⟪u n, w⟫_ℂ = 0) → ⟪v, w⟫_ℂ = 0 := by
  let S : Submodule ℂ Q := (Submodule.span ℂ (range u)).topologicalClosure
  have : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hu : ∀ n, u n ∈ S := fun n => Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)
  obtain ⟨v, h1, -⟩ := weak_limit (A ∘L S.subtypeL) (fun n => (⟨u n, hu n⟩ : S)) hC hx
  refine ⟨v, h1, fun w hw => ?_⟩
  have h2 : S ≤ (ℂ ∙ w)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) (Submodule.isClosed_orthogonal _)
    rintro _ ⟨n, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact hw n
  exact (Submodule.mem_orthogonal_singleton_iff_inner_left).1 (h2 v.2)

/-! ## 2. Indicators and nonnegative states -/

variable {N : ℕ}

theorem memLp_ind {A : Set (Fin N → ℍ)} (hA : MeasurableSet A) (F : HN N) :
    MemLp (A.indicator (F : (Fin N → ℍ) → ℂ)) 2 (muN N) := (Lp.memLp F).indicator hA

/-- **Multiplication by the indicator of a set of configurations.** -/
def indV {A : Set (Fin N → ℍ)} (hA : MeasurableSet A) : HN N →L[ℂ] HN N :=
  LinearMap.mkContinuous
    { toFun := fun F => (memLp_ind hA F).toLp _
      map_add' := fun F G => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add F G] with z h
        rw [Pi.add_apply]
        by_cases hz : z ∈ A
        · rw [indicator_of_mem hz, indicator_of_mem hz, indicator_of_mem hz]; exact h
        · rw [indicator_of_notMem hz, indicator_of_notMem hz, indicator_of_notMem hz, add_zero]
      map_smul' := fun c F => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c F] with z h
        rw [Pi.smul_apply]
        by_cases hz : z ∈ A
        · rw [indicator_of_mem hz, indicator_of_mem hz]; exact h
        · rw [indicator_of_notMem hz, indicator_of_notMem hz, smul_zero] } 1 fun F => by
    rw [one_mul]
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [(memLp_ind hA F).coeFn_toLp] with z h
    show ‖((memLp_ind hA F).toLp _ : HN N) z‖ ≤ _
    rw [h]
    exact norm_indicator_le_norm_self _ _

section ind

variable {A : Set (Fin N → ℍ)} (hA : MeasurableSet A)

theorem indV_ae (F : HN N) : (indV hA F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] A.indicator F := (memLp_ind hA F).coeFn_toLp

theorem indV_idem (F : HN N) : indV hA (indV hA F) = indV hA F := by
  refine Lp.ext ?_
  filter_upwards [indV_ae hA (indV hA F), indV_ae hA F] with z a b
  rw [a, b]
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz, b]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz]

theorem indV_symm (F G : HN N) : ⟪indV hA F, G⟫_ℂ = ⟪F, indV hA G⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [indV_ae hA F, indV_ae hA G] with z a b
  rw [a, b]
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz, indicator_of_mem hz]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, inner_zero_left, inner_zero_right]

theorem norm_split (F : HN N) : ‖indV hA F‖ ^ 2 + ‖F - indV hA F‖ ^ 2 = ‖F‖ ^ 2 := by
  have h : ⟪indV hA F, F - indV hA F⟫_ℂ = 0 := by
    rw [indV_symm, map_sub, indV_idem, sub_self, inner_zero_right]
  have := @norm_add_sq ℂ _ _ _ _ (indV hA F) (F - indV hA F)
  rw [add_sub_cancel, h] at this
  simpa using this.symm

end ind

/-- The state is nonnegative almost everywhere. -/
def Nonneg (F : HN N) : Prop := ∀ᵐ z ∂muN N, F z = ((‖F z‖ : ℝ) : ℂ)

theorem nonneg_absV (F : HN N) : Nonneg (absV F) := by
  filter_upwards [absV_ae F] with z h
  rw [h, Complex.norm_real, norm_norm]

theorem absV_of_nonneg {F : HN N} (h : Nonneg F) : absV F = F :=
  Lp.ext (by filter_upwards [absV_ae F, h] with z a b; rw [a, ← b])

theorem nonneg_of_ae {F : HN N} {g : (Fin N → ℍ) → ℝ} (h : (F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ((g z : ℝ) : ℂ))
    (h0 : ∀ᵐ z ∂muN N, 0 ≤ g z) : Nonneg F := by
  filter_upwards [h, h0] with z a b
  rw [a, Complex.norm_real, Real.norm_of_nonneg b]

section ham

variable {κ : Type*} (T : WaveSystem κ) {ε : ℝ} (hε : 0 ≤ ε)

/-- The resolvent. -/
abbrev Rs (N : ℕ) (ε : ℝ) : HN N →L[ℂ] HN N := res (formE T N) (formM N ε)

/-- The vector of the form domain whose image is the resolvent. -/
def uR (N : ℕ) (ε : ℝ) (f : HN N) : QN N :=
  Ring.inverse (formM N ε) (ContinuousLinearMap.adjoint (formE T N).emb f)

theorem emb_uR (f : HN N) : embN N (uR T N ε f) = Rs T N ε f := rfl

include hε in
theorem inner_uR (w : QN N) (f : HN N) : ⟪w, formM N ε (uR T N ε f)⟫_ℂ = ⟪embN N w, f⟫_ℂ :=
  (res_eq_iff (formE T N) (one_le_formM N hε) (uR T N ε f) f).1 rfl w

include hε in
/-- **The resolvent maps nonnegative states to nonnegative states.** -/
theorem res_nonneg {f : HN N} (hf : Nonneg f) : Nonneg (Rs T N ε f) := by
  set u := uR T N ε f with hu
  obtain ⟨v, h1, h2⟩ := abs_energy T ε u
  have hM := one_le_formM N hε
  have e1 : ⟪v - u, formM N ε (v - u)⟫_ℂ = ⟪v, formM N ε v⟫_ℂ - ⟪embN N v, f⟫_ℂ - conj ⟪embN N v, f⟫_ℂ +
      ⟪embN N u, f⟫_ℂ := by
    have k1 : ⟪v, formM N ε u⟫_ℂ = ⟪embN N v, f⟫_ℂ := inner_uR T hε v f
    have k2 : ⟪u, formM N ε u⟫_ℂ = ⟪embN N u, f⟫_ℂ := inner_uR T hε u f
    have k3 : ⟪u, formM N ε v⟫_ℂ = conj ⟪embN N v, f⟫_ℂ := by
      rw [← k1]
      exact (symm_of_one_le hM u v).symm.trans (inner_conj_symm (formM N ε u) v).symm
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, k1, k2, k3]
    ring
  have k2 : ⟪u, formM N ε u⟫_ℂ = ⟪embN N u, f⟫_ℂ := inner_uR T hε u f
  have e2 : (⟪embN N u, f⟫_ℂ).re ≤ (⟪embN N v, f⟫_ℂ).re := by
    have i1 : Integrable (fun z => ⟪embN N u z, f z⟫_ℂ) (muN N) := L2.integrable_inner (embN N u) f
    have i2 : Integrable (fun z => ⟪embN N v z, f z⟫_ℂ) (muN N) := L2.integrable_inner (embN N v) f
    rw [L2.inner_def, L2.inner_def]
    have r1 : (∫ z, ⟪embN N u z, f z⟫_ℂ ∂muN N).re = ∫ z, (⟪embN N u z, f z⟫_ℂ).re ∂muN N := (integral_re i1).symm
    have r2 : (∫ z, ⟪embN N v z, f z⟫_ℂ ∂muN N).re = ∫ z, (⟪embN N v z, f z⟫_ℂ).re ∂muN N := (integral_re i2).symm
    rw [r1, r2]
    refine integral_mono_ae i1.re i2.re ?_
    rw [h1]
    filter_upwards [absV_ae (embN N u), hf] with z a b
    show (⟪embN N u z, f z⟫_ℂ).re ≤ (⟪absV (embN N u) z, f z⟫_ℂ).re
    rw [a]
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans (le_of_eq ?_))
    conv_rhs => rw [b]
    rw [RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  have h3 := norm_sq_le_inner hM (v - u)
  rw [e1] at h3
  rw [k2] at h2
  simp only [Complex.add_re, Complex.sub_re, Complex.conj_re] at h3
  have h4 : ‖v - u‖ = 0 := by
    have : ‖v - u‖ ^ 2 ≤ 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  have h5 : v = u := sub_eq_zero.1 (norm_eq_zero.1 h4)
  rw [← emb_uR, ← hu, ← h5, h1]
  exact nonneg_absV _

variable [NeZero N]

include hε in
theorem Rs_ground {x : HN N} (hx : IsGround T N ε x) : (1 + lamN T N 0 ε : ℂ) • Rs T N ε x = x := by
  obtain ⟨u, h1, h2⟩ := hx
  rw [← map_smul, ← h1]
  refine (res_eq_iff (formE T N) (one_le_formM N hε) u _).2 fun v => ?_
  rw [h2, inner_smul_right, h1]
  rfl

include hε in
theorem lam_nonneg : 0 ≤ lamN T N 0 ε := le_trans (by positivity) (lamN_lower_bound T N hε 0)

include hε in
/-- **The resolvent commutes with the indicator of the set where a nonnegative state of lowest energy is nonzero.** -/
theorem res_comm_ind {w : HN N} (hw : IsGround T N ε w) (hw0 : Nonneg w) (hA : MeasurableSet {z | w z ≠ 0}) (f : HN N) :
    Rs T N ε (indV hA f) = indV hA (Rs T N ε f) := by
  set A : Set (Fin N → ℍ) := {z | w z ≠ 0} with hAdef
  have hM := one_le_formM N hε
  let B : ℕ → Set (Fin N → ℍ) := fun n => {z | 1 / ((n : ℝ) + 1) < ‖w z‖}
  have hB : ∀ n, MeasurableSet (B n) := fun n =>
    measurableSet_lt measurable_const (Lp.stronglyMeasurable w).measurable.norm
  have hl : (0 : ℝ) < 1 + lamN T N 0 ε := by linarith [lam_nonneg (N := N) T hε]
  -- the resolvent of an indicator inside `B n` vanishes off `A`
  have k1 : ∀ n (E : Set (Fin N → ℍ)) (hE : MeasurableSet E),
      ∀ᵐ z ∂muN N, z ∉ A → Rs T N ε (indicatorConstLp 2 (hE.inter (hB n)) (measure_ne_top _ _) (1 : ℂ)) z = 0 := by
    intro n E hE
    set q := indicatorConstLp 2 (hE.inter (hB n)) (measure_ne_top (muN N) _) (1 : ℂ) with hq
    have hqae : (q : (Fin N → ℍ) → ℂ) =ᵐ[muN N] (E ∩ B n).indicator fun _ => 1 := indicatorConstLp_coeFn
    have h1 : Nonneg q := by
      refine nonneg_of_ae (g := (E ∩ B n).indicator fun _ => 1) ?_ (ae_of_all _ fun z => indicator_nonneg (fun _ _ => zero_le_one) z)
      filter_upwards [hqae] with z a
      rw [a]
      by_cases hz : z ∈ E ∩ B n
      · rw [indicator_of_mem hz, indicator_of_mem hz]; simp
      · rw [indicator_of_notMem hz, indicator_of_notMem hz]; simp
    have h2 : Nonneg ((((n : ℝ) + 1 : ℝ) : ℂ) • w - q) := by
      refine nonneg_of_ae (g := fun z => ((n : ℝ) + 1) * ‖w z‖ - (E ∩ B n).indicator (fun _ => 1) z) ?_ ?_
      · filter_upwards [Lp.coeFn_sub ((((n : ℝ) + 1 : ℝ) : ℂ) • w) q, Lp.coeFn_smul (((n : ℝ) + 1 : ℝ) : ℂ) w, hqae, hw0]
          with z a b c d
        rw [a, Pi.sub_apply, b, c, Pi.smul_apply, d, smul_eq_mul, Complex.norm_real, norm_norm]
        by_cases hz : z ∈ E ∩ B n
        · rw [indicator_of_mem hz, indicator_of_mem hz]; push_cast; ring
        · rw [indicator_of_notMem hz, indicator_of_notMem hz]; push_cast; ring
      · refine ae_of_all _ fun z => ?_
        by_cases hz : z ∈ E ∩ B n
        · rw [indicator_of_mem hz]
          have h3 : 1 / ((n : ℝ) + 1) < ‖w z‖ := hz.2
          rw [div_lt_iff₀ (by positivity)] at h3
          linarith
        · rw [indicator_of_notMem hz]
          have := norm_nonneg (w z)
          simp only [sub_zero]
          positivity
    have h3 := res_nonneg T hε h1
    have h4 := res_nonneg T hε h2
    have h5 : Rs T N ε w = (((1 + lamN T N 0 ε)⁻¹ : ℝ) : ℂ) • w := by
      have e : (1 + lamN T N 0 ε : ℂ) = ((1 + lamN T N 0 ε : ℝ) : ℂ) := by push_cast; ring
      have h6 := Rs_ground T hε hw
      rw [e] at h6
      conv_rhs => rw [← h6]
      rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hl.ne', Complex.ofReal_one, one_smul]
    rw [map_sub, map_smul, h5] at h4
    filter_upwards [h3, h4, Lp.coeFn_sub ((((n : ℝ) + 1 : ℝ) : ℂ) • (((1 + lamN T N 0 ε)⁻¹ : ℝ) : ℂ) • w) (Rs T N ε q),
      Lp.coeFn_smul (((n : ℝ) + 1 : ℝ) : ℂ) ((((1 + lamN T N 0 ε)⁻¹ : ℝ) : ℂ) • w),
      Lp.coeFn_smul (((1 + lamN T N 0 ε)⁻¹ : ℝ) : ℂ) w] with z a b c d e hz
    have hz0 : w z = 0 := by simpa [hAdef] using hz
    rw [c, Pi.sub_apply, d, Pi.smul_apply, e, Pi.smul_apply, hz0, smul_zero, smul_zero, zero_sub, norm_neg] at b
    have h7 : ((‖Rs T N ε q z‖ : ℝ) : ℂ) = 0 := by linear_combination (1 / 2 : ℂ) * (-a - b)
    exact norm_eq_zero.1 (by exact_mod_cast h7)
  -- so the resolvent of a state off `A` vanishes on `A`
  have k2 : ∀ g : HN N, indV hA (Rs T N ε (g - indV hA g)) = 0 := by
    intro g
    set h := Rs T N ε (g - indV hA g) with hh
    have hint : Integrable (h : (Fin N → ℍ) → ℂ) (muN N) := (Lp.memLp h).integrable (by norm_num)
    have h1 : ∀ n, ∀ᵐ z ∂muN N, z ∈ B n → h z = 0 := by
      intro n
      have h2 : ∀ E, MeasurableSet E → ∫ z in E, (B n).indicator h z ∂muN N = 0 := by
        intro E hE
        have h3 : ⟪indicatorConstLp 2 (hE.inter (hB n)) (measure_ne_top (muN N) _) (1 : ℂ), h⟫_ℂ = 0 := by
          rw [hh, ← res_symm (formE T N) hM, L2.inner_def]
          refine integral_eq_zero_of_ae ?_
          filter_upwards [k1 n E hE, Lp.coeFn_sub g (indV hA g), indV_ae hA g] with z a b c
          by_cases hz : z ∈ A
          · rw [b, Pi.sub_apply, c, indicator_of_mem hz, sub_self, inner_zero_right]; rfl
          · rw [show Rs T N ε _ z = 0 from a hz, inner_zero_left]; rfl
        rw [L2.inner_indicatorConstLp_one] at h3
        rw [setIntegral_indicator (hB n)]
        exact h3
      have h4 := ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (μ := muN N) (f := (B n).indicator h)
        (fun _ _ _ => (hint.indicator (hB n)).integrableOn) fun E hE _ => h2 E hE
      filter_upwards [h4] with z a hz
      rwa [indicator_of_mem hz] at a
    refine Lp.ext ?_
    filter_upwards [indV_ae hA h, ae_all_iff.2 h1, Lp.coeFn_zero ℂ 2 (muN N)] with z a b c
    rw [a, c]
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz]
      have : 0 < ‖w z‖ := norm_pos_iff.2 hz
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt this
      exact b n hn
    · rw [indicator_of_notMem hz]; rfl
  have k3 : ∀ g : HN N, Rs T N ε (indV hA g) = indV hA (Rs T N ε (indV hA g)) := by
    intro g
    rw [← sub_eq_zero]
    refine ext_inner_left ℂ fun y => ?_
    rw [inner_zero_right, inner_sub_right, ← indV_symm, ← inner_sub_left, ← res_symm (formE T N) hM, ← indV_symm]
    rw [show indV hA (res (formE T N) (formM N ε) (y - indV hA y)) = 0 from k2 y, inner_zero_left]
  have h6 := k2 f
  rw [map_sub, map_sub, sub_eq_zero] at h6
  rw [h6]
  exact k3 f

/-! ## 3. The energy form splits -/

theorem q_norm_inner (u v : QN N) : ‖⟪u, v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v

theorem q_conj (u v : QN N) : conj ⟪u, v⟫_ℂ = ⟪v, u⟫_ℂ := inner_conj_symm v u

include hε in
/-- **The energy form splits over an invariant set.** A state `b` of the form domain cut to the set `A` is in the form
domain, and has no cross term with any state of the form domain that vanishes on `A`. -/
theorem cross_zero {A : Set (Fin N → ℍ)} (hA : MeasurableSet A)
    (hc : ∀ f, Rs T N ε (indV hA f) = indV hA (Rs T N ε f)) (b : QN N) :
    ∃ v : QN N, embN N v = indV hA (embN N b) ∧ ∀ a : QN N, indV hA (embN N a) = 0 → ⟪v, formM N ε a⟫_ℂ = 0 := by
  have hM := one_le_formM N hε
  have hd : DenseRange (uR T N ε) := by
    have h1 : DenseRange (ContinuousLinearMap.adjoint (formE T N).emb) := by
      have h2 : Dense (LinearMap.range (ContinuousLinearMap.adjoint (formE T N).emb : HN N →ₗ[ℂ] QN N) : Set (QN N)) := by
        rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
        intro x hx
        rw [Submodule.mem_orthogonal] at hx
        have h3 : ∀ y, ⟪y, embN N x⟫_ℂ = 0 := fun y => by
          have := hx _ ⟨y, rfl⟩
          rw [← this]
          exact (ContinuousLinearMap.adjoint_inner_left (formE T N).emb x y).symm
        have h4 : embN N x = 0 := inner_self_eq_zero.1 (h3 _)
        exact embN_injective (h4.trans (map_zero _).symm)
      exact h2
    have h5 : Function.Surjective (Ring.inverse (formM N ε) : QN N →L[ℂ] QN N) := fun x => ⟨formM N ε x, inverse_mul_apply hM x⟩
    exact h5.denseRange.comp h1 (Ring.inverse (formM N ε) : QN N →L[ℂ] QN N).continuous
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 (hd b)
  choose g hg using hy
  obtain ⟨C, hC⟩ := hlim.norm.bddAbove_range
  have hC' : ∀ n, ‖uR T N ε (g n)‖ ≤ C := fun n => by rw [hg]; exact hC ⟨n, rfl⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC' 0)
  have hself : ∀ f, ⟪uR T N ε f, formM N ε (uR T N ε f)⟫_ℂ = ⟪Rs T N ε f, f⟫_ℂ := fun f => inner_uR T hε _ f
  have hbd : ∀ n, ‖uR T N ε (indV hA (g n))‖ ≤ √(‖formM N ε‖ * C ^ 2) := fun n => by
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := norm_sq_le_inner hM (uR T N ε (indV hA (g n)))
    rw [hself, hc, indV_symm, indV_idem] at h1
    have h2 : (⟪Rs T N ε (g n), indV hA (g n)⟫_ℂ).re ≤ (⟪Rs T N ε (g n), g n⟫_ℂ).re := by
      have e : g n = indV hA (g n) + (g n - indV hA (g n)) := by abel
      have h3 : 0 ≤ (⟪Rs T N ε (g n - indV hA (g n)), g n - indV hA (g n)⟫_ℂ).re := by
        have := res_pos (formE T N) hM (g n - indV hA (g n))
        rw [← res_symm (formE T N) hM] at this
        exact (sq_nonneg _).trans this
      have h4 : ⟪Rs T N ε (g n - indV hA (g n)), g n - indV hA (g n)⟫_ℂ = ⟪Rs T N ε (g n), g n⟫_ℂ -
          ⟪Rs T N ε (g n), indV hA (g n)⟫_ℂ := by
        rw [map_sub, hc, inner_sub_left, inner_sub_right, indV_symm, map_sub, indV_idem, sub_self, inner_zero_right,
          sub_zero]
      rw [h4, Complex.sub_re] at h3
      linarith
    refine h1.trans (h2.trans ?_)
    rw [← hself]
    refine (Complex.re_le_norm _).trans ((q_norm_inner _ _).trans ?_)
    have h5 := (formM N ε).le_opNorm (uR T N ε (g n))
    have h6 := hC' n
    calc ‖uR T N ε (g n)‖ * ‖formM N ε (uR T N ε (g n))‖ ≤ C * (‖formM N ε‖ * C) := by
          refine mul_le_mul h6 (h5.trans (mul_le_mul_of_nonneg_left h6 (by positivity))) (norm_nonneg _) hC0
      _ = ‖formM N ε‖ * C ^ 2 := by ring
  have hx : Tendsto (fun n => embN N (uR T N ε (indV hA (g n)))) atTop (𝓝 (indV hA (embN N b))) := by
    refine (((indV hA).continuous.tendsto _).comp (((embN N).continuous.tendsto b).comp hlim)).congr fun n => ?_
    rw [Function.comp_apply, Function.comp_apply, ← hg n, emb_uR, emb_uR]
    exact (hc _).symm
  obtain ⟨v, h1, h2⟩ := weak_limit' (embN N) _ hbd hx
  refine ⟨v, h1, fun a ha => h2 _ fun n => ?_⟩
  have h3 := inner_uR T hε a (indV hA (g n))
  rw [← indV_symm, ha, inner_zero_left] at h3
  have h4 := symm_of_one_le hM (uR T N ε (indV hA (g n))) a
  rw [← h4, ← q_conj, h3, map_zero]

include hε in
/-- **A nonzero state of lowest energy is nonzero almost everywhere**, at every coupling. -/
theorem ground_ne_zero {x : HN N} (hx : IsGround T N ε x) (hx0 : x ≠ 0) : ∀ᵐ z ∂muN N, x z ≠ 0 := by
  set w := absV x with hw
  have hA : MeasurableSet {z | w z ≠ 0} := (Lp.stronglyMeasurable w).measurable (measurableSet_singleton (0 : ℂ)).compl
  have hcomm := res_comm_ind T hε (hx.abs hε) (nonneg_absV x) hA
  obtain ⟨J₀, hJ, huniq, hne⟩ := ground_zero T N
  set Ψ := T.waveBasis N J₀ with hΨ
  obtain ⟨b, hb1, hb2⟩ := hJ
  obtain ⟨v, hv1, hv2⟩ := cross_zero T hε hA hcomm b
  let a : QN N := b - v
  have ha1 : embN N a = Ψ - indV hA Ψ := by rw [map_sub, hv1, hb1]
  have ha0 : indV hA (embN N a) = 0 := by rw [ha1, map_sub, indV_idem, sub_self]
  -- the cross term of the coupling vanishes, so that of the uncoupled form does
  have hV : ⟪v, coupOp N a⟫_ℂ = 0 := by
    rw [inner_coupOp, hv1, ha1, hb1]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [indV_ae hA Ψ, Lp.coeFn_sub Ψ (indV hA Ψ)] with z h1 h2
    rw [h2, Pi.sub_apply, h1]
    by_cases hz : z ∈ {z | w z ≠ 0}
    · rw [indicator_of_mem hz, sub_self, mul_zero, mul_zero]; rfl
    · rw [indicator_of_notMem hz, map_zero, zero_mul, mul_zero]; rfl
  have h0 : ⟪v, a⟫_ℂ = 0 := by
    have := hv2 a ha0
    rwa [inner_pert, hV, mul_zero, add_zero] at this
  have hbn : ‖b‖ ^ 2 = ‖v‖ ^ 2 + ‖a‖ ^ 2 := by
    have := @norm_add_sq ℂ _ _ _ _ v a
    rw [show v + a = b by simp only [a]; abel, h0] at this
    simpa using this
  have hE : ‖b‖ ^ 2 = (1 + lamN T N 0 0) * ‖embN N b‖ ^ 2 := by
    have := IsGround.energy (T := T) hb1 hb2
    rwa [re_inner_pert, zero_mul, add_zero] at this
  have r1 := rayleigh T N le_rfl v
  have r2 := rayleigh T N le_rfl a
  rw [re_inner_pert, zero_mul, add_zero] at r1 r2
  have hsplit := norm_split hA Ψ
  rw [← ha1, ← hb1, ← hv1] at hsplit
  have hgr : IsGround T N 0 (embN N v) := by
    refine isGround_of_le T N le_rfl v ?_
    rw [re_inner_pert, zero_mul, add_zero]
    rw [← hsplit, mul_add] at hE
    linarith
  obtain ⟨c, hcΨ⟩ := huniq _ hgr
  rw [hv1, hb1] at hcΨ
  -- the indicator is constant
  have hconst : ∀ᵐ z ∂muN N, (w z ≠ 0 → c = 1) ∧ (w z = 0 → c = 0) := by
    filter_upwards [indV_ae hA Ψ, Lp.coeFn_smul c Ψ, hne] with z h1 h2 h3
    rw [hcΨ, h2, Pi.smul_apply, smul_eq_mul] at h1
    constructor
    · intro hz
      rw [indicator_of_mem (show z ∈ {z | w z ≠ 0} from hz)] at h1
      exact mul_right_cancel₀ h3 (by rw [h1, one_mul])
    · intro hz
      rw [indicator_of_notMem (show z ∉ {z | w z ≠ 0} from fun h => h hz)] at h1
      exact (mul_eq_zero.1 h1).resolve_right h3
  have hxw : ∀ᵐ z ∂muN N, x z = 0 ↔ w z = 0 := by
    filter_upwards [absV_ae x] with z h1
    rw [hw, h1]; simp
  by_cases hc1 : c = 0
  · exfalso
    refine hx0 (Lp.ext ?_)
    filter_upwards [hconst, hxw, Lp.coeFn_zero ℂ 2 (muN N)] with z h1 h2 h3
    rw [h3, h2.2 (by_contra fun h => by rw [hc1] at h1; exact zero_ne_one (h1.1 h))]
    rfl
  · filter_upwards [hconst, hxw] with z h1 h2 h3
    exact hc1 (h1.2 (h2.1 h3))

/-! ## 4. Uniqueness -/

theorem conjV_sub_smul (x w : HN N) (hw : Nonneg w) (hx : conjV x = x) (t : ℝ) :
    conjV (x - (t : ℂ) • w) = x - (t : ℂ) • w := by
  refine Lp.ext ?_
  have h0 := conjV_ae x
  rw [hx] at h0
  filter_upwards [conjV_ae (x - (t : ℂ) • w), Lp.coeFn_sub x ((t : ℂ) • w), Lp.coeFn_smul (t : ℂ) w, hw, h0]
    with z a b c d e
  rw [a, b, Pi.sub_apply, c, Pi.smul_apply, map_sub, ← e, smul_eq_mul, map_mul, Complex.conj_ofReal, d, Complex.conj_ofReal]

include hε in
/-- **A real state of lowest energy has a constant sign.** -/
theorem ground_sign {x : HN N} (hx : IsGround T N ε x) (hr : conjV x = x) : absV x = x ∨ absV x = -x := by
  by_cases h : absV x + x = 0
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  · left
    have h1 := ground_ne_zero T hε ((hx.abs hε).add hx) h
    have h0 := conjV_ae x
    rw [hr] at h0
    refine Lp.ext ?_
    filter_upwards [h1, Lp.coeFn_add (absV x) x, absV_ae x, h0] with z a b c d
    rw [b, Pi.add_apply, c] at a
    rw [c]
    have e : x z = (((x z).re : ℝ) : ℂ) := (Complex.conj_eq_iff_re.1 d.symm).symm
    rw [e] at a ⊢
    rw [Complex.norm_real, Real.norm_eq_abs] at a ⊢
    rcases le_total 0 (x z).re with h2 | h2
    · rw [abs_of_nonneg h2]
    · rw [abs_of_nonpos h2] at a
      exact absurd (by push_cast; ring) a

/-- Two nonnegative states that are nonzero almost everywhere are not orthogonal. -/
theorem inner_pos_of_pos {x w : HN N} (hx : Nonneg x) (hw : Nonneg w) (hx0 : ∀ᵐ z ∂muN N, x z ≠ 0)
    (hw0 : ∀ᵐ z ∂muN N, w z ≠ 0) : ⟪w, x⟫_ℂ ≠ 0 := by
  intro h
  have h1 : ∀ᵐ z ∂muN N, ⟪w z, x z⟫_ℂ = ((‖w z‖ * ‖x z‖ : ℝ) : ℂ) := by
    filter_upwards [hx, hw] with z a b
    rw [RCLike.inner_apply]
    conv_lhs => rw [a, b, Complex.conj_ofReal]
    push_cast
    ring
  rw [L2.inner_def, integral_congr_ae h1, integral_complex_ofReal] at h
  have h2 : ∫ z, ‖w z‖ * ‖x z‖ ∂muN N = 0 := by exact_mod_cast h
  have h3 : Integrable (fun z => ‖w z‖ * ‖x z‖) (muN N) := (Lp.memLp w).norm.integrable_mul (Lp.memLp x).norm
  have h4 := (integral_eq_zero_iff_of_nonneg (fun z => by positivity) h3).1 h2
  obtain ⟨z₀, hz₀⟩ := exists_tile_point
  have hpos := muN_pos (N := N) isOpen_univ (mem_univ fun _ => z₀) fun _ => hz₀
  have : NeZero (muN N) := ⟨fun h => by rw [h] at hpos; simp at hpos⟩
  obtain ⟨z, a, b, c⟩ := (h4.and (hx0.and hw0)).exists
  exact (mul_pos (norm_pos_iff.2 c) (norm_pos_iff.2 b)).ne' a

include hε in
/-- **The vacuum of `N` coupled points of space is unique**: there is a state of lowest energy of norm `1`, positive almost
everywhere, and every state of lowest energy is a multiple of it. -/
theorem ground_unique : ∃ w : HN N, IsGround T N ε w ∧ ‖w‖ = 1 ∧ Nonneg w ∧ (∀ᵐ z ∂muN N, w z ≠ 0) ∧
    ∀ x, IsGround T N ε x → ∃ c : ℂ, x = c • w := by
  obtain ⟨y, hy, hy1⟩ := exists_isGround T N hε
  have hy0 : y ≠ 0 := fun h => by rw [h, norm_zero] at hy1; exact zero_ne_one hy1
  set w := absV y with hw
  have hwg : IsGround T N ε w := hy.abs hε
  have hw1 : ‖w‖ = 1 := by rw [hw, norm_absV, hy1]
  have hwn : Nonneg w := nonneg_absV y
  have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw1; exact zero_ne_one hw1
  have hwa := ground_ne_zero T hε hwg hw0
  -- real states
  have hreal : ∀ x, IsGround T N ε x → conjV x = x → ∃ c : ℂ, x = c • w := by
    intro x hx hr
    have hxr := conjV_ae x
    rw [hr] at hxr
    set t := (⟪w, x⟫_ℂ).re with ht
    have ht' : ⟪w, x⟫_ℂ = (t : ℂ) := by
      refine (Complex.conj_eq_iff_re.1 ?_).symm
      rw [L2.inner_def, ← integral_conj]
      refine integral_congr_ae ?_
      filter_upwards [hxr, hwn] with z a b
      rw [RCLike.inner_apply, map_mul, ← a, b, Complex.conj_ofReal, Complex.conj_ofReal]
    refine ⟨t, ?_⟩
    set x' := x - (t : ℂ) • w with hx'
    have h1 : IsGround T N ε x' := hx.sub (hwg.smul _)
    have h2 : conjV x' = x' := conjV_sub_smul x w hwn hr t
    have h3 : ⟪w, x'⟫_ℂ = 0 := by
      have : ⟪w, w⟫_ℂ = 1 := by
        have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) w; rw [hw1] at this; simpa using this
      rw [hx', inner_sub_right, inner_smul_right, this, ht', mul_one, sub_self]
    by_contra hne
    have h4 : x' ≠ 0 := fun h => hne (sub_eq_zero.1 h)
    have h5 : ⟪w, absV x'⟫_ℂ = 0 := by
      rcases ground_sign T hε h1 h2 with h | h
      · rw [h, h3]
      · rw [h, inner_neg_right, h3, neg_zero]
    have h6 : absV x' ≠ 0 := fun h => h4 (norm_eq_zero.1 (by rw [← norm_absV, h, norm_zero]))
    exact inner_pos_of_pos (nonneg_absV x') hwn (ground_ne_zero T hε (h1.abs hε) h6) hwa h5
  refine ⟨w, hwg, hw1, hwn, hwa, fun x hx => ?_⟩
  have hc := hx.conj hε
  obtain ⟨c1, h1⟩ := hreal (x + conjV x) (hx.add hc) (by
    refine Lp.ext ?_
    filter_upwards [conjV_ae (x + conjV x), Lp.coeFn_add x (conjV x), conjV_ae x] with z a b d
    rw [a, b, Pi.add_apply, d, map_add, Complex.conj_conj, add_comm])
  obtain ⟨c2, h2⟩ := hreal (Complex.I • (x - conjV x)) ((hx.sub hc).smul _) (by
    refine Lp.ext ?_
    filter_upwards [conjV_ae (Complex.I • (x - conjV x)), Lp.coeFn_smul Complex.I (x - conjV x),
      Lp.coeFn_sub x (conjV x), conjV_ae x] with z a b d e
    rw [a, b, Pi.smul_apply, d, Pi.sub_apply, e, smul_eq_mul, map_mul, map_sub, Complex.conj_conj, Complex.conj_I]
    ring)
  refine ⟨(1 / 2 : ℂ) * (c1 - Complex.I * c2), ?_⟩
  have e : x = (1 / 2 : ℂ) • ((x + conjV x) - Complex.I • (Complex.I • (x - conjV x))) := by
    rw [smul_smul, Complex.I_mul_I]
    module
  conv_lhs => rw [e, h1, h2]
  module

include hε in
/-- **The lowest eigenvalue is simple.** -/
theorem lamN_gap : lamN T N 0 ε < lamN T N 1 ε := by
  obtain ⟨e, he, hm, -⟩ := exists_ham_eigenbasis T N hε
  refine lt_of_le_of_ne (hm (Nat.zero_le 1)) fun h => ?_
  obtain ⟨w, -, -, -, -, hu⟩ := ground_unique (N := N) T hε
  obtain ⟨c0, h0⟩ := hu _ ((isGround_iff_ham T N hε _).2 (he 0))
  obtain ⟨c1, h1⟩ := hu _ ((isGround_iff_ham T N hε _).2 (by rw [h]; exact he 1))
  have horth : ⟪e 0, e 1⟫_ℂ = 0 := e.orthonormal.2 zero_ne_one
  have n0 := e.orthonormal.1 0
  have n1 := e.orthonormal.1 1
  rw [h0] at n0 horth
  rw [h1] at n1 horth
  rw [inner_smul_left, inner_smul_right] at horth
  have c0' : c0 ≠ 0 := fun h => by rw [h, zero_smul, norm_zero] at n0; exact zero_ne_one n0
  have c1' : c1 ≠ 0 := fun h => by rw [h, zero_smul, norm_zero] at n1; exact zero_ne_one n1
  have hw : w ≠ 0 := fun h => by rw [h, smul_zero, norm_zero] at n0; exact zero_ne_one n0
  refine hw ((inner_self_eq_zero (𝕜 := ℂ)).1 ?_)
  exact ((mul_eq_zero.1 horth).resolve_left ((map_ne_zero _).2 c0') |> mul_eq_zero.1).resolve_left c1'

end ham

end RH.GravityLaw.ManyPoints
