import Vendor.Whole.Dec23.RotorLeeYang.RotorWeights
import Theorems.Thm_RH_Hurwitz_hurwitz_ne_zero
import Theorems.Thm_RH_VitaliLeeYang_tendstoLocallyUniformlyOn_of_segment

/-!
# The Lee–Yang theorem for rotors

`leeYangRotors : LeeYangRotors`: for every number of components `D ≥ 2`, every finite set of rotors with couplings
`J x y = J y x ≥ 0`, weights `c ≥ 0` and unit vector `e`, the zeros in `z` of the partition function in the field `z c_x e` are
purely imaginary.

`hecke_rotor_zeros'`: hence the same for rotors on the classes of a genus coupled by a Hecke operator, with no hypothesis beyond its
reciprocity.

The polynomial weights of `RotorWeights` tend to the Boltzmann weight; their integrals have no zero for `Re z > 0`
(`weight_integral_ne_zero`), and Hurwitz's theorem with Vitali's passes this to the limit.

Why it is here: it proves the hypothesis of `hecke_rotor_zeros`.
-/

set_option autoImplicit false

namespace RH.RotorLeeYang

open MvPolynomial Filter Topology MeasureTheory RH.HeckeLeeYang

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-- An integral over a compact space of entire functions, jointly continuous, may be differentiated under the integral sign. -/
theorem hasDerivAt_integral {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    [SecondCountableTopology Θ] {μ : Measure Θ} [IsFiniteMeasure μ] {K : Θ → ℂ → ℂ} (hK : Continuous (Function.uncurry K))
    (hd : ∀ θ, Differentiable ℂ (K θ)) (z₀ : ℂ) : HasDerivAt (fun z => ∫ θ, K θ z ∂μ) (∫ θ, deriv (K θ) z₀ ∂μ) z₀ := by
  obtain ⟨C, hC⟩ := ((isCompact_univ (X := Θ)).prod (isCompact_closedBall z₀ 2)).exists_bound_of_continuousOn hK.continuousOn
  have hC' : ∀ θ, ∀ z ∈ Metric.closedBall z₀ 2, ‖K θ z‖ ≤ C := fun θ z hz => hC (θ, z) ⟨trivial, hz⟩
  have hcθ : ∀ z, Continuous fun θ => K θ z := fun z => hK.comp (continuous_id.prodMk continuous_const)
  have hbound : ∀ θ, ∀ z ∈ Metric.ball z₀ 1, ‖deriv (K θ) z‖ ≤ C := by
    intro θ z hz
    have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 1) (C := C) one_pos (hd θ).diffContOnCl (fun w hw => by
      refine hC' θ w ?_
      rw [Metric.mem_closedBall]
      calc dist w z₀ ≤ dist w z + dist z z₀ := dist_triangle _ _ _
        _ ≤ 1 + 1 := add_le_add (Metric.mem_sphere.1 hw).le (Metric.mem_ball.1 hz).le
        _ = 2 := by norm_num)
    simpa using this
  have hmeas : AEStronglyMeasurable (fun θ => deriv (K θ) z₀) μ := by
    have h1 : ∀ θ, Tendsto (fun n : ℕ => ((1 / ((n : ℂ) + 1))⁻¹ * (K θ (z₀ + 1 / ((n : ℂ) + 1)) - K θ z₀))) atTop (𝓝 (deriv (K θ) z₀)) := by
      intro θ
      have h2 := ((hd θ) z₀).hasDerivAt.tendsto_slope_zero
      have h3 : Tendsto (fun n : ℕ => (1 / ((n : ℂ) + 1))) atTop (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => ?_⟩
        exact one_div_ne_zero (Nat.cast_add_one_ne_zero n)
      exact h2.comp h3
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => ?_) (Eventually.of_forall h1)
    exact (continuous_const.mul ((hcθ _).sub (hcθ _))).aestronglyMeasurable
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := fun z θ => K θ z) (F' := fun z θ => deriv (K θ) z)
    (x₀ := z₀) (bound := fun _ => C) (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => (hcθ z).aestronglyMeasurable)
    ((hcθ z₀).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hmeas
    (Eventually.of_forall fun θ z hz => hbound θ z hz) (integrable_const C)
    (Eventually.of_forall fun θ z _ => ((hd θ) z).hasDerivAt)
  exact h.2

/-- An integral over a compact space of entire functions, jointly continuous, is entire. -/
theorem differentiable_integral {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    [SecondCountableTopology Θ] {μ : Measure Θ} [IsFiniteMeasure μ] {K : Θ → ℂ → ℂ} (hK : Continuous (Function.uncurry K))
    (hd : ∀ θ, Differentiable ℂ (K θ)) : Differentiable ℂ fun z => ∫ θ, K θ z ∂μ :=
  fun z₀ => (hasDerivAt_integral hK hd z₀).differentiableAt

/-- The integral of a positive continuous function of the spins is not zero. -/
theorem integral_pos_ne_zero {f : (V → Rotor m) → ℂ} {g : (V → Rotor m) → ℝ} (hg : Continuous g) (hpos : ∀ s, 0 < g s)
    (hfg : ∀ s, f s = (g s : ℂ)) : ∫ s, f s ∂spins V m ≠ 0 := by
  haveI : Nonempty (V → Rotor m) := ⟨fun _ => ⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨s₀, hs₀⟩ := (isCompact_univ (X := V → Rotor m)).exists_isMinOn Set.univ_nonempty hg.continuousOn |>.imp fun _ h => h.2
  have hi : Integrable g (spins V m) := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have h1 : g s₀ ≤ ∫ s, g s ∂spins V m := by
    have := integral_mono (μ := spins V m) (integrable_const (g s₀)) hi fun s => hs₀ (Set.mem_univ s)
    simpa using this
  simp only [hfg]
  rw [integral_complex_ofReal]
  exact_mod_cast ((hpos s₀).trans_le h1).ne'

/-- The product of two spins, a real number in `[-1, 1]`. -/
noncomputable def dotR (s t : Rotor m) : ℝ := ∑ j, (s : EuclideanSpace ℝ (Fin (m + 2))) j * (t : EuclideanSpace ℝ (Fin (m + 2))) j

theorem spin_dot (s t : Rotor m) : spin s ⬝ᵥ spin t = (dotR s t : ℂ) := by simp [dotR, dotProduct, spin]

theorem dotR_eq_inner (s t : Rotor m) : dotR s t = inner ℝ (s : EuclideanSpace ℝ (Fin (m + 2))) (t : EuclideanSpace ℝ (Fin (m + 2))) := by
  rw [PiLp.inner_apply, dotR]; exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]

theorem abs_dotR_le (s t : Rotor m) : |dotR s t| ≤ 1 := by
  rw [dotR_eq_inner]
  have := abs_real_inner_le_norm (s : EuclideanSpace ℝ (Fin (m + 2))) (t : EuclideanSpace ℝ (Fin (m + 2)))
  rwa [mem_sphere_zero_iff_norm.1 s.2, mem_sphere_zero_iff_norm.1 t.2, one_mul] at this

/-- The first component of a spin. -/
noncomputable def fst (s : Rotor m) : ℝ := (s : EuclideanSpace ℝ (Fin (m + 2))) 0

theorem abs_fst_le (s : Rotor m) : |fst s| ≤ 1 := by
  have h := EuclideanSpace.norm_sq_eq (𝕜 := ℝ) (s : EuclideanSpace ℝ (Fin (m + 2)))
  rw [mem_sphere_zero_iff_norm.1 s.2] at h
  have h1 : (fst s) ^ 2 ≤ 1 := by
    have h2 := Finset.single_le_sum (f := fun j => ‖(s : EuclideanSpace ℝ (Fin (m + 2))) j‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ 0)
    simp only [Real.norm_eq_abs, sq_abs] at h2 h
    rw [one_pow] at h; rw [h]; exact h2
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)

theorem continuous_dotR (x y : V) : Continuous fun s : V → Rotor m => dotR (s x) (s y) := by
  have h : ∀ (x : V) j, Continuous fun s : V → Rotor m => ((s x : EuclideanSpace ℝ (Fin (m + 2))) j) := fun x j =>
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val).comp (continuous_apply x)
  exact continuous_finset_sum _ fun j _ => (h x j).mul (h y j)

theorem continuous_fst' (x : V) : Continuous fun s : V → Rotor m => fst (s x) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_subtype_val).comp (continuous_apply x)

theorem pairW_one1 (ε : ℝ) (s t : Rotor m) : pairW ε (one1 s) (one1 t) = ((1 + ε * dotR s t : ℝ) : ℂ) := by
  have := spin_dot s t
  rw [dotProduct] at this
  simp only [pairW, one1, Pi.add_apply, t0_none, t0_some, emb_none, emb_some, zero_add, add_zero, one_mul, this]
  push_cast; ring

theorem fieldW_one1 (ζ : ℂ) (s : Rotor m) : fieldW ζ (one1 s) = 1 + ζ * (fst s : ℂ) := by
  simp [fieldW, one1, spin, fst]

section Limit

variable (J : V → V → ℝ) (c : V → ℝ)

/-- The weight at step `M`. -/
noncomputable def stepW (M : ℕ) (r : ℂ) (z : ℂ) (s : V → Rotor m) : ℂ :=
  weight (fun x y => J x y / 2 / M) (fun x => z * c x / M) M fun x => dil r (one1 (s x))

/-- The Boltzmann weight in the field `z c_x` along the first component. -/
noncomputable def boltz (z : ℂ) (s : V → Rotor m) : ℂ :=
  Complex.exp ((∑ x, ∑ y, if x = y then 0 else (J x y / 2 * dotR (s x) (s y) : ℝ)) + ∑ x, z * c x * fst (s x))

theorem continuous_stepW (M : ℕ) {X : Type*} [TopologicalSpace X] {r : X → ℝ} {z : X → ℂ} {s : X → V → Rotor m}
    (hr : Continuous r) (hz : Continuous z) (hs : Continuous s) : Continuous fun p => stepW J c M (r p) (z p) (s p) := by
  refine continuous_weight (X := X) _ (continuous_pi fun x => by fun_prop) M fun x => ?_
  exact continuous_dil.comp ((Complex.continuous_ofReal.comp hr).prodMk (continuous_one1.comp ((continuous_apply x).comp hs)))

theorem differentiable_stepW (M : ℕ) (r : ℂ) (s : V → Rotor m) : Differentiable ℂ fun z => stepW J c M r z s := by
  unfold stepW weight fieldW
  refine Differentiable.const_mul (Differentiable.fun_pow (Differentiable.fun_finset_prod fun x _ => ?_) _) _
  fun_prop

theorem stepW_one (M : ℕ) (z : ℂ) (s : V → Rotor m) :
    stepW J c M 1 z s = (∏ x, ∏ y, if x = y then 1 else (1 + ((J x y / 2 * dotR (s x) (s y) : ℝ) : ℂ) / M) ^ M)
      * ∏ x, (1 + z * c x * fst (s x) / M) ^ M := by
  simp only [stepW, weight, dil_one, pairW_one1, fieldW_one1, ← Finset.prod_pow]
  congr 1
  · refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun y _ => ?_
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [if_neg hxy]; congr 1; push_cast; ring
  · exact Finset.prod_congr rfl fun x _ => by congr 1; ring

theorem norm_one_add_div_pow_le (w : ℂ) (M : ℕ) : ‖(1 + w / M) ^ M‖ ≤ Real.exp ‖w‖ := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    rw [norm_pow]
    have h1 : ‖1 + w / M‖ ≤ Real.exp (‖w‖ / M) := by
      calc ‖1 + w / M‖ ≤ ‖(1 : ℂ)‖ + ‖w / M‖ := norm_add_le _ _
        _ = ‖w‖ / M + 1 := by rw [norm_one, norm_div, Complex.norm_natCast]; ring
        _ ≤ _ := Real.add_one_le_exp _
    calc ‖1 + w / M‖ ^ M ≤ Real.exp (‖w‖ / M) ^ M := pow_le_pow_left₀ (norm_nonneg _) h1 M
      _ = Real.exp ‖w‖ := by rw [← Real.exp_nat_mul]; congr 1; field_simp

theorem norm_stepW_le (M : ℕ) (z : ℂ) (s : V → Rotor m) :
    ‖stepW J c M 1 z s‖ ≤ Real.exp (∑ x, ∑ y, |J x y| + ‖z‖ * ∑ x, |c x|) := by
  rw [stepW_one, norm_mul, Real.exp_add]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (Real.exp_nonneg _)
  · rw [Finset.prod_congr rfl fun x _ => rfl, norm_prod, Real.exp_sum]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun x _ => ?_
    rw [norm_prod, Real.exp_sum]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun y _ => ?_
    by_cases hxy : x = y
    · simp only [if_pos hxy, norm_one]; exact Real.one_le_exp (abs_nonneg _)
    · simp only [if_neg hxy]
      refine (norm_one_add_div_pow_le _ _).trans (Real.exp_le_exp.2 ?_)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_two]
      have := abs_dotR_le (s x) (s y)
      have h1 := abs_nonneg (J x y)
      nlinarith [abs_nonneg (dotR (s x) (s y))]
  · rw [norm_prod, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun x _ => ?_
    refine (norm_one_add_div_pow_le _ _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (by positivity) (abs_fst_le _)

theorem tendsto_stepW (z : ℂ) (s : V → Rotor m) : Tendsto (fun M : ℕ => stepW J c M 1 z s) atTop (𝓝 (boltz J c z s)) := by
  have h : boltz J c z s = (∏ x, ∏ y, if x = y then 1 else Complex.exp ((J x y / 2 * dotR (s x) (s y) : ℝ) : ℂ))
      * ∏ x, Complex.exp (z * c x * fst (s x)) := by
    rw [boltz, Complex.exp_add, Complex.exp_sum, Complex.ofReal_sum, Complex.exp_sum]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [Complex.ofReal_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun y _ => ?_
    by_cases hxy : x = y <;> simp [hxy]
  rw [h]
  simp only [stepW_one]
  refine (tendsto_finset_prod _ fun x _ => tendsto_finset_prod _ fun y _ => ?_).mul (tendsto_finset_prod _ fun x _ => ?_)
  · by_cases hxy : x = y
    · simp only [if_pos hxy]; exact tendsto_const_nhds
    · simp only [if_neg hxy]; exact Complex.tendsto_one_add_div_pow_exp _
  · exact Complex.tendsto_one_add_div_pow_exp _

theorem continuous_boltz {X : Type*} [TopologicalSpace X] {z : X → ℂ} {s : X → V → Rotor m} (hz : Continuous z)
    (hs : Continuous s) : Continuous fun p => boltz J c (z p) (s p) := by
  have h1 : ∀ x y : V, Continuous fun p => dotR (s p x) (s p y) := fun x y => (continuous_dotR x y).comp hs
  have h2 : ∀ x : V, Continuous fun p => fst (s p x) := fun x => (continuous_fst' x).comp hs
  unfold boltz
  refine Complex.continuous_exp.comp (Continuous.add ?_ (continuous_finset_sum _ fun x _ => ?_))
  · refine Complex.continuous_ofReal.comp (continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun y _ => ?_)
    by_cases hxy : x = y
    · simp only [if_pos hxy]; exact continuous_const
    · simp only [if_neg hxy]; exact continuous_const.mul (h1 x y)
  · exact (hz.mul continuous_const).mul (Complex.continuous_ofReal.comp (h2 x))

theorem continuous_stepInt (M : ℕ) : Continuous fun p : ℝ × ℂ => ∫ s : V → Rotor m, stepW J c M p.1 p.2 s ∂spins V m := by
  have h : Continuous fun q : (ℝ × ℂ) × (V → Rotor m) => stepW J c M q.1.1 q.1.2 q.2 :=
    continuous_stepW J c M (by fun_prop) (by fun_prop) continuous_snd
  have := continuous_parametric_integral_of_continuous (μ := spins V m) (f := fun (p : ℝ × ℂ) (s : V → Rotor m) => stepW J c M p.1 p.2 s)
    h isCompact_univ
  simpa using this

theorem differentiable_stepInt (M : ℕ) (r : ℝ) : Differentiable ℂ fun z => ∫ s : V → Rotor m, stepW J c M r z s ∂spins V m := by
  refine differentiable_integral ?_ fun s => differentiable_stepW J c M r s
  exact continuous_stepW (m := m) J c M (r := fun _ : (V → Rotor m) × ℂ => r) continuous_const continuous_snd continuous_fst

variable {J c}

/-- At `r = 1`, `z = 1` the integral at step `M` is not zero: the weight is positive. -/
theorem stepInt_one_ne_zero (hJ : ∀ x y, 0 ≤ J x y) (hc : ∀ x, 0 ≤ c x) {M : ℕ} (hMpos : (0 : ℝ) < M) (hJM : ∀ x y, J x y < M)
    (hcM : ∀ x, c x < M) : ∫ s : V → Rotor m, stepW J c M ((1 : ℝ) : ℂ) 1 s ∂spins V m ≠ 0 := by
  refine integral_pos_ne_zero (g := fun s => (∏ x, ∏ y, if x = y then 1 else (1 + J x y / 2 * dotR (s x) (s y) / M) ^ M)
    * ∏ x, (1 + c x * fst (s x) / M) ^ M) ?_ (fun s => ?_) (fun s => ?_)
  · refine (continuous_finset_prod _ fun x _ => continuous_finset_prod _ fun y _ => ?_).mul (continuous_finset_prod _ fun x _ => ?_)
    · by_cases hxy : x = y
      · simp only [if_pos hxy]; exact continuous_const
      · simp only [if_neg hxy]; have := continuous_dotR (m := m) x y; fun_prop
    · have := continuous_fst' (m := m) x; fun_prop
  · refine mul_pos (Finset.prod_pos fun x _ => Finset.prod_pos fun y _ => ?_) (Finset.prod_pos fun x _ => pow_pos ?_ _)
    · by_cases hxy : x = y
      · simp only [if_pos hxy]; exact one_pos
      · simp only [if_neg hxy]
        refine pow_pos ?_ _
        have h2 := (abs_le.1 (abs_dotR_le (s x) (s y))).1
        have h3 : -1 < J x y / 2 * dotR (s x) (s y) / M := by
          rw [lt_div_iff₀ hMpos]; nlinarith [hJM x y, hJ x y]
        linarith
    · have h2 := (abs_le.1 (abs_fst_le (s x))).1
      have h3 : -1 < c x * fst (s x) / M := by
        rw [lt_div_iff₀ hMpos]; nlinarith [hcM x, hc x]
      linarith
  · rw [Complex.ofReal_one, stepW_one]
    push_cast
    congr 1
    · refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun y _ => ?_
      by_cases hxy : x = y <;> simp [hxy]
    · exact Finset.prod_congr rfl fun x _ => by rw [one_mul]

/-- **The polynomial weights have no zero for `Re z > 0`.** -/
theorem stepInt_ne_zero (hJ : ∀ x y, 0 ≤ J x y) (hc : ∀ x, 0 ≤ c x) {M : ℕ} (hMpos : (0 : ℝ) < M) (hJM : ∀ x y, J x y < M)
    (hcM : ∀ x, c x < M) {z : ℂ} (hz : 0 < z.re) : ∫ s : V → Rotor m, stepW J c M ((1 : ℝ) : ℂ) z s ∂spins V m ≠ 0 := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hne : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), ∀ z ∈ {z : ℂ | 0 < z.re}, ∫ s : V → Rotor m, stepW J c M (r : ℂ) z s ∂spins V m ≠ 0 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr z hz
    refine weight_integral_ne_zero (fun x y => ?_) (fun x y => ?_) (fun x => ?_) hr.1.le hr.2
    · exact div_nonneg (div_nonneg (hJ x y) two_pos.le) hMpos.le
    · rw [div_le_one hMpos]; linarith [hJM x y, hJ x y]
    · have : z * c x / (M : ℂ) = ((c x / M : ℝ) : ℂ) * z := by push_cast; ring
      rw [this, Complex.re_ofReal_mul]; exact mul_nonneg (div_nonneg (hc x) hMpos.le) (le_of_lt hz)
  exact hurwitz_param (K := fun (r : ℝ) (z : ℂ) => ∫ s : V → Rotor m, stepW J c M (r : ℂ) z s ∂spins V m) (l := 𝓝[<] (1 : ℝ))
    (continuous_stepInt J c M) (differentiable_stepInt J c M) nhdsWithin_le_nhds hU hUc hne (z₁ := 1) (by simp)
    (stepInt_one_ne_zero hJ hc hMpos hJM hcM) z hz

theorem boltzInt_one_ne_zero : ∫ s, boltz (m := m) J c 1 s ∂spins V m ≠ 0 := by
  refine integral_pos_ne_zero (g := fun s => Real.exp ((∑ x, ∑ y, if x = y then 0 else J x y / 2 * dotR (s x) (s y))
    + ∑ x, c x * fst (s x))) ?_ (fun s => Real.exp_pos _) (fun s => ?_)
  · refine Real.continuous_exp.comp (Continuous.add ?_ ?_)
    · refine continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun y _ => ?_
      by_cases hxy : x = y
      · simp only [if_pos hxy]; exact continuous_const
      · simp only [if_neg hxy]; exact continuous_const.mul (continuous_dotR x y)
    · exact continuous_finset_sum _ fun x _ => continuous_const.mul (continuous_fst' x)
  · rw [boltz, Complex.ofReal_exp]; push_cast; simp only [one_mul]

theorem differentiable_boltzInt : Differentiable ℂ fun z => ∫ s, boltz (m := m) J c z s ∂spins V m := by
  refine differentiable_integral (continuous_boltz (m := m) J c continuous_snd continuous_fst) fun s => ?_
  unfold boltz; fun_prop

theorem tendsto_stepInt (M₀ : ℕ) (z : ℂ) : Tendsto (fun k : ℕ => ∫ s : V → Rotor m, stepW J c (M₀ + k) ((1 : ℝ) : ℂ) z s ∂spins V m) atTop
    (𝓝 (∫ s, boltz (m := m) J c z s ∂spins V m)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp (∑ x, ∑ y, |J x y| + ‖z‖ * ∑ x, |c x|)) (fun k => ?_)
    (integrable_const _) (fun k => Eventually.of_forall fun s => ?_) (Eventually.of_forall fun s => ?_)
  · exact (continuous_stepW (m := m) J c (M₀ + k) (r := fun _ : V → Rotor m => 1) (z := fun _ => z) continuous_const continuous_const
      continuous_id).aestronglyMeasurable
  · rw [Complex.ofReal_one]; exact norm_stepW_le J c _ z s
  · simp only [Complex.ofReal_one]
    exact (tendsto_stepW J c z s).comp (tendsto_atTop_mono (fun k => Nat.le_add_left k M₀) tendsto_id)

theorem norm_stepInt_le (M : ℕ) (z : ℂ) : ‖∫ s : V → Rotor m, stepW J c M ((1 : ℝ) : ℂ) z s ∂spins V m‖
    ≤ Real.exp (∑ x, ∑ y, |J x y| + ‖z‖ * ∑ x, |c x|) := by
  have h3 := norm_integral_le_of_norm_le_const (μ := spins V m) (f := fun s : V → Rotor m => stepW J c M ((1 : ℝ) : ℂ) z s)
    (C := Real.exp (∑ x, ∑ y, |J x y| + ‖z‖ * ∑ x, |c x|))
    (Eventually.of_forall fun s => by simp only [Complex.ofReal_one]; exact norm_stepW_le (m := m) J c M z s)
  rwa [probReal_univ, mul_one] at h3

/-- **No zero for `Re z > 0`, in a field along the first component.** -/
theorem boltz_ne_zero (hJ : ∀ x y, 0 ≤ J x y) (hc : ∀ x, 0 ≤ c x) {z : ℂ} (hz : 0 < z.re) :
    ∫ s, boltz (m := m) J c z s ∂spins V m ≠ 0 := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (∑ x, ∑ y, J x y + ∑ x, c x)
  have hsJ : ∀ x y, J x y ≤ ∑ x, ∑ y, J x y := fun x y =>
    (Finset.single_le_sum (f := fun y => J x y) (fun y _ => hJ x y) (Finset.mem_univ y)).trans
      (Finset.single_le_sum (f := fun x => ∑ y, J x y) (fun x _ => Finset.sum_nonneg fun y _ => hJ x y) (Finset.mem_univ x))
  have hsc : ∀ x, c x ≤ ∑ x, c x := fun x => Finset.single_le_sum (f := c) (fun x _ => hc x) (Finset.mem_univ x)
  have hJ0 : 0 ≤ ∑ x, ∑ y, J x y := Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hJ x y
  have hc0 : 0 ≤ ∑ x, c x := Finset.sum_nonneg fun x _ => hc x
  have hMge : ∀ k : ℕ, (M₀ : ℝ) ≤ ((M₀ + k : ℕ) : ℝ) := fun k => by exact_mod_cast Nat.le_add_right M₀ k
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hbd : ∀ x ∈ {z : ℂ | 0 < z.re}, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, ∀ z ∈ Metric.ball x r,
      ‖∫ s : V → Rotor m, stepW J c (M₀ + k) ((1 : ℝ) : ℂ) z s ∂spins V m‖ ≤ C := by
    intro x _
    refine ⟨1, one_pos, Real.exp (∑ x, ∑ y, |J x y| + (‖x‖ + 1) * ∑ x, |c x|), Eventually.of_forall fun k z hz => ?_⟩
    have hz' : ‖z‖ ≤ ‖x‖ + 1 := by
      have h1 : ‖z - x‖ < 1 := by simpa [dist_eq_norm] using hz
      have h2 := norm_le_norm_add_norm_sub' z x
      linarith
    have h4 : 0 ≤ ∑ x, |c x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    exact (norm_stepInt_le _ z).trans (Real.exp_le_exp.2 (by nlinarith))
  have hFd : ∀ k : ℕ, DifferentiableOn ℂ (fun z => ∫ s : V → Rotor m, stepW J c (M₀ + k) ((1 : ℝ) : ℂ) z s ∂spins V m) {z : ℂ | 0 < z.re} :=
    fun k => (differentiable_stepInt J c (M₀ + k) 1).differentiableOn
  have hconv := RH.VitaliLeeYang.tendstoLocallyUniformlyOn_of_segment hU hUc hFd
    (differentiable_boltzInt (m := m) (J := J) (c := c)).differentiableOn hbd
    (a := 1) (b := 2) (by norm_num) (fun t ht => by simpa using lt_of_lt_of_le one_pos ht.1) (fun t _ => tendsto_stepInt M₀ t)
  exact RH.Hurwitz.hurwitz_ne_zero hU hUc hFd (fun k z hz => stepInt_ne_zero hJ hc (by linarith [hMge k])
    (fun x y => by linarith [hMge k, hsJ x y]) (fun x => by linarith [hMge k, hsc x]) hz) hconv (z₁ := 1) (by simp)
    boltzInt_one_ne_zero z hz

end Limit

/-! ## Any direction of the field -/

/-- The product measure is invariant under one isometry applied to every spin. -/
theorem integral_rotate (U : EuclideanSpace ℝ (Fin (m + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 2))) {f : (V → Rotor m) → ℂ}
    (hf : Continuous f) : ∫ s, f (fun x => sphereMap U (s x)) ∂spins V m = ∫ s, f s ∂spins V m := by
  have hmp : MeasurePreserving (fun (s : V → Rotor m) x => sphereMap U (s x)) (spins V m) (spins V m) :=
    measurePreserving_pi _ _ fun _ => ⟨(continuous_sphereMap U).measurable, map_sphereMap U⟩
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]

theorem dotR_sphereMap (U : EuclideanSpace ℝ (Fin (m + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 2))) (s t : Rotor m) :
    dotR (sphereMap U s) (sphereMap U t) = dotR s t := by
  rw [dotR_eq_inner, dotR_eq_inner]; exact U.inner_map_map _ _

theorem rotorZ_ne_zero {J : V → V → ℝ} (hJ : ∀ x y, 0 ≤ J x y) {c : V → ℝ} (hc : ∀ x, 0 ≤ c x)
    {e : EuclideanSpace ℝ (Fin (m + 2))} (he : ‖e‖ = 1) {z : ℂ} (hz : 0 < z.re) :
    rotorZ J (fun x j => z * c x * ((e j : ℝ) : ℂ)) ≠ 0 := by
  -- the field in terms of the inner product with `e`
  have hfield : ∀ (x : V) (s : Rotor m), (fun j => z * c x * ((e j : ℝ) : ℂ)) ⬝ᵥ spin s
      = z * c x * ((inner ℝ e (s : EuclideanSpace ℝ (Fin (m + 2))) : ℝ) : ℂ) := by
    intro x s
    rw [PiLp.inner_apply, dotProduct, Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [spin]; ring
  let E : ℂ → (V → Rotor m) → ℂ := fun z s => Complex.exp ((∑ x, ∑ y, if x = y then 0 else (J x y / 2 * dotR (s x) (s y) : ℝ))
    + ∑ x, z * c x * ((inner ℝ e (s x : EuclideanSpace ℝ (Fin (m + 2))) : ℝ) : ℂ))
  have h1 : rotorZ J (fun x j => z * c x * ((e j : ℝ) : ℂ)) = ∫ s, E z s ∂spins V m := by
    unfold rotorZ
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [E, hfield]
    congr 2
    rw [Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [if_neg hxy, spin_dot]; push_cast; ring
  have hEc : Continuous (E z) := by
    refine Complex.continuous_exp.comp (Continuous.add ?_ (continuous_finset_sum _ fun x _ => ?_))
    · refine Complex.continuous_ofReal.comp (continuous_finset_sum _ fun x _ => continuous_finset_sum _ fun y _ => ?_)
      by_cases hxy : x = y
      · simp only [if_pos hxy]; exact continuous_const
      · simp only [if_neg hxy]; exact continuous_const.mul (continuous_dotR x y)
    · refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
      exact continuous_const.inner (continuous_subtype_val.comp (continuous_apply x))
  -- an isometry taking the first basis vector to `e`
  let b : EuclideanSpace ℝ (Fin (m + 2)) := EuclideanSpace.single 0 1
  have hb : ‖b‖ = 1 := by simp [b]
  let U : EuclideanSpace ℝ (Fin (m + 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 2)) := (ℝ ∙ (b - e))ᗮ.reflection
  have hU : U b = e := Submodule.reflection_sub (by rw [hb, he])
  have h2 : ∀ s, E z (fun x => sphereMap U (s x)) = boltz J c z s := by
    intro s
    have h3 : ∀ t : Rotor m, inner ℝ e (sphereMap U t : EuclideanSpace ℝ (Fin (m + 2))) = fst t := by
      intro t
      rw [← hU]
      change inner ℝ (U b) (U t) = _
      rw [U.inner_map_map]; simp [b, fst, EuclideanSpace.inner_single_left]
    simp only [E, boltz, dotR_sphereMap, h3]
  rw [h1, ← integral_rotate U hEc]
  simp only [h2]
  exact boltz_ne_zero hJ hc hz

/-- **The Lee–Yang theorem for rotors with any number of components.** -/
theorem leeYangRotors : LeeYangRotors := by
  intro m V _ _ J _ hJ c hc e he z h0
  rcases lt_trichotomy z.re 0 with hz | hz | hz
  · exfalso
    have h1 := rotorZ_ne_zero (V := V) (m := m) hJ hc (e := -e) (by rw [norm_neg]; exact he) (z := -z) (by simpa using hz)
    apply h1
    rw [← h0]
    congr 1
    funext x j
    simp
  · exact hz
  · exact absurd h0 (rotorZ_ne_zero hJ hc he hz)

/-- **Rotors on the classes of a genus, coupled by a Hecke operator**: for every reciprocal gluing `B ≥ 0`, every `β ≥ 0` and every
number of components `D ≥ 2`, the zeros of the partition function in a uniform field are purely imaginary. -/
theorem hecke_rotor_zeros' {n : ℕ} {w : Fin n → ℝ} {B : Fin n → Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hB : ∀ i j, 0 ≤ B i j)
    (hrec : ∀ i j, w i * B i j = w j * B j i) {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {e : EuclideanSpace ℝ (Fin (m + 2))} (he : ‖e‖ = 1)
    {z : ℂ} (h0 : rotorZ (fun i j => β * flux w B i j) (fun _ j => z * ((e j : ℝ) : ℂ)) = 0) : z.re = 0 :=
  hecke_rotor_zeros leeYangRotors hw hB hrec hβ he h0

end RH.RotorLeeYang
