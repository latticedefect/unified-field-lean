import Vendor.Whole.Dec26.DiracTwistor.AngularPoly

/-!
# The angular operator moves across the integral

* `Pair k u v g₁ g₂`: the angular operator without spin takes the pair `(u, v)` to `(g₁, g₂)`.
* **`green`**: with the weight `sin θ` it can be taken off one pair and put on the other. Both boundary terms carry `sin θ`.
* `vec`, `green_inner`, `polι`: the same in the space of square-integrable pairs, with the polynomial pairs of `AngularPoly.lean` in it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Set MeasureTheory Filter Topology Polynomial
open scoped InnerProductSpace ComplexConjugate

/-- **The angular operator without spin, on a pair**: `i(d/dθ ± k/sin θ + cos θ/(2 sin θ))` takes `(u, v)` to `(g₁, g₂)`, everything bounded between the poles. -/
structure Pair (k : ℝ) (u v g₁ g₂ : ℝ → ℂ) : Prop where
  du : ∀ θ ∈ Ioo 0 Real.pi, HasDerivAt u (-Complex.I * g₂ θ - ((-(k / Real.sin θ) + Real.cos θ / (2 * Real.sin θ) : ℝ) : ℂ) * u θ) θ
  dv : ∀ θ ∈ Ioo 0 Real.pi, HasDerivAt v (-Complex.I * g₁ θ - ((k / Real.sin θ + Real.cos θ / (2 * Real.sin θ) : ℝ) : ℂ) * v θ) θ
  c₁ : ContinuousOn g₁ (Ioo 0 Real.pi)
  c₂ : ContinuousOn g₂ (Ioo 0 Real.pi)
  bdd : ∃ B : ℝ, ∀ θ ∈ Ioo 0 Real.pi, ‖u θ‖ ≤ B ∧ ‖v θ‖ ≤ B ∧ ‖g₁ θ‖ ≤ B ∧ ‖g₂ θ‖ ≤ B

variable {k : ℝ} {p₁ p₂ g₁ g₂ u v h₁ h₂ : ℝ → ℂ}

theorem Pair.cu (h : Pair k u v g₁ g₂) : ContinuousOn u (Ioo 0 Real.pi) := fun θ hθ => (h.du θ hθ).continuousAt.continuousWithinAt
theorem Pair.cv (h : Pair k u v g₁ g₂) : ContinuousOn v (Ioo 0 Real.pi) := fun θ hθ => (h.dv θ hθ).continuousAt.continuousWithinAt

theorem integrable_of_bdd {f : ℝ → ℂ} (hc : ContinuousOn f (Ioo 0 Real.pi)) {C : ℝ} (hC : ∀ θ ∈ Ioo 0 Real.pi, ‖f θ‖ ≤ C) : IntegrableOn f (Ioo 0 Real.pi) :=
  Integrable.of_bound (hc.aestronglyMeasurable measurableSet_Ioo) C ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hC))

theorem csin_cont : ContinuousOn (fun θ : ℝ => ((Real.sin θ : ℝ) : ℂ)) (Ioo 0 Real.pi) := (Complex.continuous_ofReal.comp Real.continuous_sin).continuousOn

theorem conj_cont {f : ℝ → ℂ} {s : Set ℝ} (h : ContinuousOn f s) : ContinuousOn (fun θ => conj (f θ)) s := Complex.continuous_conj.comp_continuousOn h

theorem pairing_bound {x y z w : ℂ} {A B : ℝ} (θ : ℝ) (hx : ‖x‖ ≤ A) (hy : ‖y‖ ≤ B) (hz : ‖z‖ ≤ A) (hw : ‖w‖ ≤ B) :
    ‖((Real.sin θ : ℝ) : ℂ) * (conj x * y + conj z * w)‖ ≤ |Real.sin θ| * (2 * (A * B)) := by
  have hA := (norm_nonneg x).trans hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
  have h1 := mul_le_mul hx hy (norm_nonneg _) hA
  have h2 := mul_le_mul hz hw (norm_nonneg _) hA
  linarith

/-- **The operator moves across**: integrated with the weight `sin θ`, it can be taken off one pair and put on the other. The boundary terms carry `sin θ`, which is zero at both poles. -/
theorem green (hp : Pair k p₁ p₂ g₁ g₂) (hu : Pair k u v h₁ h₂) :
    ∫ θ in Ioo 0 Real.pi, ((Real.sin θ : ℝ) : ℂ) * (conj (g₁ θ) * u θ + conj (g₂ θ) * v θ) = ∫ θ in Ioo 0 Real.pi, ((Real.sin θ : ℝ) : ℂ) * (conj (p₁ θ) * h₁ θ + conj (p₂ θ) * h₂ θ) := by
  obtain ⟨A, hA⟩ := hp.bdd
  obtain ⟨B, hB⟩ := hu.bdd
  have s1 : ∀ θ : ℝ, ∀ x : ℝ, 0 ≤ x → |Real.sin θ| * x ≤ x := fun θ x hx => mul_le_of_le_one_left hx (Real.abs_sin_le_one θ)
  have hAB : 0 ≤ 2 * (A * B) := by
    have h : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have := mul_nonneg ((norm_nonneg _).trans (hA _ h).1) ((norm_nonneg _).trans (hB _ h).1)
    linarith
  have i1 : IntegrableOn (fun θ => ((Real.sin θ : ℝ) : ℂ) * (conj (g₁ θ) * u θ + conj (g₂ θ) * v θ)) (Ioo 0 Real.pi) :=
    integrable_of_bdd (csin_cont.mul (((conj_cont hp.c₁).mul hu.cu).add ((conj_cont hp.c₂).mul hu.cv)))
      fun θ hθ => (pairing_bound θ (hA θ hθ).2.2.1 (hB θ hθ).1 (hA θ hθ).2.2.2 (hB θ hθ).2.1).trans (s1 θ _ hAB)
  have i2 : IntegrableOn (fun θ => ((Real.sin θ : ℝ) : ℂ) * (conj (p₁ θ) * h₁ θ + conj (p₂ θ) * h₂ θ)) (Ioo 0 Real.pi) :=
    integrable_of_bdd (csin_cont.mul (((conj_cont hp.cu).mul hu.c₁).add ((conj_cont hp.cv).mul hu.c₂)))
      fun θ hθ => (pairing_bound θ (hA θ hθ).1 (hB θ hθ).2.2.1 (hA θ hθ).2.1 (hB θ hθ).2.2.2).trans (s1 θ _ hAB)
  set F : ℝ → ℂ := fun θ => ((Real.sin θ : ℝ) : ℂ) * (conj (p₁ θ) * v θ + conj (p₂ θ) * u θ) with hF
  have hd : ∀ θ ∈ Ioo 0 Real.pi, HasDerivAt F (Complex.I * (((Real.sin θ : ℝ) : ℂ) * (conj (g₁ θ) * u θ + conj (g₂ θ) * v θ) - ((Real.sin θ : ℝ) : ℂ) * (conj (p₁ θ) * h₁ θ + conj (p₂ θ) * h₂ θ))) θ :=
    fun θ hθ => by
      have hs : ((Real.sin θ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sin_pos_of_mem_Ioo hθ).ne'
      have q1 : HasDerivAt (fun x => conj (p₁ x)) _ θ := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ (hp.du θ hθ)
      have q2 : HasDerivAt (fun x => conj (p₂ x)) _ θ := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ (hp.dv θ hθ)
      refine ((Real.hasDerivAt_sin θ).ofReal_comp.fun_mul ((q1.fun_mul (hu.dv θ hθ)).fun_add (q2.fun_mul (hu.du θ hθ)))).congr_deriv ?_
      simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_sub, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      push_cast at hs
      have he : Complex.cos θ / (2 * Complex.sin θ) * (2 * Complex.sin θ) = Complex.cos θ := by field_simp
      linear_combination (-(conj (p₁ θ) * v θ + conj (p₂ θ) * u θ)) * he
  have lim : ∀ {G : Filter ℝ}, Tendsto Real.sin G (𝓝 0) → (∀ᶠ θ in G, θ ∈ Ioo 0 Real.pi) → Tendsto F G (𝓝 0) := fun {G} l1 l2 => by
    refine squeeze_zero_norm' (a := fun θ => |Real.sin θ| * (2 * (A * B))) (l2.mono fun θ hθ => ?_) (by simpa using l1.abs.mul_const (2 * (A * B)))
    exact pairing_bound θ (hA θ hθ).1 (hB θ hθ).2.1 (hA θ hθ).2.1 (hB θ hθ).1
  have int := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto Real.pi_pos hd ?_
    (lim (by simpa using (Real.continuous_sin.tendsto 0).mono_left nhdsWithin_le_nhds) (Ioo_mem_nhdsGT Real.pi_pos))
    (lim (by simpa using (Real.continuous_sin.tendsto Real.pi).mono_left nhdsWithin_le_nhds) (Ioo_mem_nhdsLT Real.pi_pos))
  · rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo, integral_const_mul, integral_sub i1 i2, sub_zero, mul_eq_zero, sub_eq_zero] at int
    exact int.resolve_left Complex.I_ne_zero
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
    exact (i1.sub i2).const_mul _

/-! ## The space of square-integrable pairs -/

/-- Pairs of complex numbers. -/
abbrev Two := EuclideanSpace ℂ (Fin 2)

/-- The measure on the angles. -/
abbrev angν : Measure ℝ := volume.restrict (Ioo 0 Real.pi)

/-- The pair as one vector, with the weight `sin θ` shared between the two sides of the inner product. -/
def vec (u v : ℝ → ℂ) (θ : ℝ) : Two := !₂[((√(Real.sin θ) : ℝ) : ℂ) * u θ, ((√(Real.sin θ) : ℝ) : ℂ) * v θ]

theorem vec_inner (p₁ p₂ u v : ℝ → ℂ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    ⟪vec p₁ p₂ θ, vec u v θ⟫_ℂ = ((Real.sin θ : ℝ) : ℂ) * (conj (p₁ θ) * u θ + conj (p₂ θ) * v θ) := by
  have h : ((√(Real.sin θ) : ℝ) : ℂ) * ((√(Real.sin θ) : ℝ) : ℂ) = ((Real.sin θ : ℝ) : ℂ) := by exact_mod_cast Real.mul_self_sqrt (Real.sin_pos_of_mem_Ioo hθ).le
  rw [← h, vec, vec, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem vec_norm_sq (u v : ℝ → ℂ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : ‖vec u v θ‖ ^ 2 = Real.sin θ * (Complex.normSq (u θ) + Complex.normSq (v θ)) := by
  have h : √(Real.sin θ) ^ 2 = Real.sin θ := Real.sq_sqrt (Real.sin_pos_of_mem_Ioo hθ).le
  rw [vec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, h, ← Complex.normSq_eq_norm_sq]
  ring

theorem vec_cont (hu : ContinuousOn u (Ioo 0 Real.pi)) (hv : ContinuousOn v (Ioo 0 Real.pi)) : ContinuousOn (vec u v) (Ioo 0 Real.pi) := by
  have hs : ContinuousOn (fun θ : ℝ => ((√(Real.sin θ) : ℝ) : ℂ)) (Ioo 0 Real.pi) := (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp Real.continuous_sin)).continuousOn
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  fin_cases i
  · exact hs.mul hu
  · exact hs.mul hv

theorem vec_mem {B : ℝ} (hu : ContinuousOn u (Ioo 0 Real.pi)) (hv : ContinuousOn v (Ioo 0 Real.pi)) (hB : ∀ θ ∈ Ioo 0 Real.pi, ‖u θ‖ ≤ B ∧ ‖v θ‖ ≤ B) : MemLp (vec u v) 2 angν := by
  refine MemLp.of_bound ((vec_cont hu hv).aestronglyMeasurable measurableSet_Ioo) (2 * B) ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun θ hθ => ?_))
  obtain ⟨h1, h2⟩ := hB θ hθ
  have hB0 := (norm_nonneg _).trans h1
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [vec_norm_sq u v hθ, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have h3 : ‖u θ‖ ^ 2 ≤ B ^ 2 := by gcongr
  have h4 : ‖v θ‖ ^ 2 ≤ B ^ 2 := by gcongr
  nlinarith [Real.sin_le_one θ, (Real.sin_pos_of_mem_Ioo hθ).le, sq_nonneg ‖u θ‖, sq_nonneg ‖v θ‖, sq_nonneg B]

theorem Pair.memL (h : Pair k u v g₁ g₂) : MemLp (vec u v) 2 angν := by
  obtain ⟨B, hB⟩ := h.bdd
  exact vec_mem h.cu h.cv fun θ hθ => ⟨(hB θ hθ).1, (hB θ hθ).2.1⟩

theorem Pair.memR (h : Pair k u v g₁ g₂) : MemLp (vec g₁ g₂) 2 angν := by
  obtain ⟨B, hB⟩ := h.bdd
  exact vec_mem h.c₁ h.c₂ fun θ hθ => ⟨(hB θ hθ).2.2.1, (hB θ hθ).2.2.2⟩

theorem inner_toLp {u v p₁ p₂ : ℝ → ℂ} (h1 : MemLp (vec p₁ p₂) 2 angν) (h2 : MemLp (vec u v) 2 angν) :
    ⟪h1.toLp, h2.toLp⟫_ℂ = ∫ θ in Ioo 0 Real.pi, ((Real.sin θ : ℝ) : ℂ) * (conj (p₁ θ) * u θ + conj (p₂ θ) * v θ) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h1.coeFn_toLp, h2.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with θ e1 e2 hθ
  rw [e1, e2, vec_inner _ _ _ _ hθ]

/-- The exchange as a statement about vectors. -/
theorem green_inner (hp : Pair k p₁ p₂ g₁ g₂) (hu : Pair k u v h₁ h₂) : ⟪hp.memR.toLp, hu.memL.toLp⟫_ℂ = ⟪hp.memL.toLp, hu.memR.toLp⟫_ℂ := by
  rw [inner_toLp, inner_toLp, green hp hu]

/-! ## Polynomial pairs in this space -/

theorem polm_cont (m : ℕ) (P : ℂ[X]) : Continuous (polm m P) := by
  unfold polm wtm
  exact (by fun_prop : Continuous fun θ : ℝ => ((Real.sin (θ / 2) ^ m * Real.cos (θ / 2) ^ (m + 1) : ℝ) : ℂ)).mul (P.continuous.comp (Complex.continuous_ofReal.comp Real.continuous_cos))

theorem polp_cont (m : ℕ) (P : ℂ[X]) : Continuous (polp m P) := by
  unfold polp wtp
  exact (by fun_prop : Continuous fun θ : ℝ => ((Real.sin (θ / 2) ^ (m + 1) * Real.cos (θ / 2) ^ m : ℝ) : ℂ)).mul (continuous_const.mul (P.continuous.comp (Complex.continuous_ofReal.comp Real.continuous_cos)))

theorem polPair (m : ℕ) (Φ : ℂ[X] × ℂ[X]) : Pair (m + 1 / 2) (polm m Φ.1) (polp m Φ.2) (polm m (polT m Φ).1) (polp m (polT m Φ).2) where
  du θ hθ := polm_deriv m Φ hθ
  dv θ hθ := polp_deriv m Φ hθ
  c₁ := (polm_cont m _).continuousOn
  c₂ := (polp_cont m _).continuousOn
  bdd := by
    obtain ⟨B1, h1⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Real.pi) (polm_cont m Φ.1).continuousOn
    obtain ⟨B2, h2⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Real.pi) (polp_cont m Φ.2).continuousOn
    obtain ⟨B3, h3⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Real.pi) (polm_cont m (polT m Φ).1).continuousOn
    obtain ⟨B4, h4⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Real.pi) (polp_cont m (polT m Φ).2).continuousOn
    refine ⟨max (max B1 B2) (max B3 B4), fun θ hθ => ?_⟩
    have h := Ioo_subset_Icc_self hθ
    exact ⟨(h1 θ h).trans (by simp), (h2 θ h).trans (by simp), (h3 θ h).trans (by simp), (h4 θ h).trans (by simp)⟩

theorem polm_add (m : ℕ) (P Q : ℂ[X]) (θ : ℝ) : polm m (P + Q) θ = polm m P θ + polm m Q θ := by simp only [polm, eval_add]; ring
theorem polp_add (m : ℕ) (P Q : ℂ[X]) (θ : ℝ) : polp m (P + Q) θ = polp m P θ + polp m Q θ := by simp only [polp, eval_add]; ring
theorem polm_smul (m : ℕ) (c : ℂ) (P : ℂ[X]) (θ : ℝ) : polm m (c • P) θ = c * polm m P θ := by simp only [polm, eval_smul, smul_eq_mul]; ring
theorem polp_smul (m : ℕ) (c : ℂ) (P : ℂ[X]) (θ : ℝ) : polp m (c • P) θ = c * polp m P θ := by simp only [polp, eval_smul, smul_eq_mul]; ring

theorem vec_add (u v u' v' : ℝ → ℂ) : (vec (fun θ => u θ + u' θ) fun θ => v θ + v' θ) = vec u v + vec u' v' := by
  funext θ; ext i; fin_cases i <;> simp [vec, mul_add]

theorem vec_smul (c : ℂ) (u v : ℝ → ℂ) : (vec (fun θ => c * u θ) fun θ => c * v θ) = c • vec u v := by
  funext θ; ext i; fin_cases i <;> simp [vec] <;> ring

/-- Polynomial pairs as vectors. -/
def polι (m : ℕ) : ℂ[X] × ℂ[X] →ₗ[ℂ] Lp Two 2 angν where
  toFun Φ := (polPair m Φ).memL.toLp
  map_add' Φ Ψ := by
    rw [← MemLp.toLp_add]
    congr 1
    rw [← vec_add]
    congr 1 <;> funext θ
    · exact polm_add m _ _ θ
    · exact polp_add m _ _ θ
  map_smul' c Φ := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    congr 1
    rw [← vec_smul]
    congr 1 <;> funext θ
    · exact polm_smul m _ _ θ
    · exact polp_smul m _ _ θ

theorem polι_apply (m : ℕ) (Φ : ℂ[X] × ℂ[X]) : polι m Φ = (polPair m Φ).memL.toLp := rfl

end RH.DiracTwistor
