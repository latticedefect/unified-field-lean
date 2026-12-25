import Vendor.Whole.Dec25.RootIILimit.Words

/-!
# The exponential of a smeared field raises the energy by an amount that does not grow with the number of points

* `Slope C A`: on the table the observable `A` is a `C¹` function whose hyperbolic gradient has components at most `C`.
* `exists_lift`: a bounded operator of the state space that maps the core into the form domain, with a bound, acts on the form domain by a bounded operator.
* **`phase_form`**: for observables with `Slope C`, multiplication by `e^{±iΦ}`, `Φ = ∑_i c_i A(z_i)`, keeps the form domain of `N` points, and
  `E_ε(e^{iΦ} u) + E_ε(e^{−iΦ} u) ≤ 2 E_ε(u) + 2 γ ‖u‖²` with `γ = 2 C² ∑_i c_i²`, at every coupling `ε`. The terms with one derivative of `u` cancel in the sum, and the
  coupling is not changed.
* **`smear_cost`**: for the smeared field `c_i = (L/(n+1)) h(x_i)`, so `(n + 1) γ ≤ 2 C² L² sup|h|²`, whatever `n`. The weights `1/n` of the smearing make the cost of an
  insertion `1/n`, and the rate of the evolution, `n`, makes that a bounded energy.

Used by name: `mem_form_of_weak`, `green_two_core`, `IsForm` (`ManyPoints/GreenTwo.lean`), `form_map` (`ManyPoints/Modulus.lean`), `inner_coupOp`
(`ManyPoints/Coupling.lean`), `phaseU` (`Root/Circle.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal ComplexConjugate

/-- **The observable `A` is, on the table, a `C¹` function whose hyperbolic gradient `y (∂_x, ∂_y)` has components at most `C`.** -/
def Slope (C : ℝ) (A : Obs) : Prop := ∃ a : ℂ → ℝ, ContDiffOn ℝ 1 a upper ∧ (∀ z ∈ tile, a z = A.1 z) ∧
  ∀ z : ℍ, |z.im * fderiv ℝ a z 1| ≤ C ∧ |z.im * fderiv ℝ a z Complex.I| ≤ C

variable {N : ℕ}

/-! ## 1. Operators on the form domain -/

/-- **A bounded operator that maps the core into the form domain, with a bound, acts on the form domain.** -/
theorem exists_lift (S : HN N →L[ℂ] HN N) {K : ℝ} (hK : 0 < K) (h : ∀ F : Core N, ∃ v : QN N, embN N v = S (cv none F) ∧ ‖v‖ ≤ K * ‖toQ F‖) :
    ∃ m : QN N →L[ℂ] QN N, ∀ u, embN N (m u) = S (embN N u) := by
  have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have h1 : ∀ u : QN N, ∃ v : QN N, embN N v = S (embN N u) ∧ ‖v‖ ≤ K * ‖u‖ := fun u => by
    obtain ⟨v, e, hv⟩ := form_map (Φ := fun x => (K : ℂ)⁻¹ • S x) ((K : ℂ)⁻¹ • S).continuous (fun F => by
      obtain ⟨v, e, hv⟩ := h F
      refine ⟨(K : ℂ)⁻¹ • v, by rw [map_smul, e], ?_⟩
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hK.le, inv_mul_le_iff₀ hK]
      exact hv) u
    refine ⟨(K : ℂ) • v, by rw [map_smul, e, smul_smul, mul_inv_cancel₀ hK', one_smul], ?_⟩
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hK.le]
    exact mul_le_mul_of_nonneg_left hv hK.le
  choose f e hf using h1
  exact ⟨LinearMap.mkContinuous
    { toFun := f
      map_add' := fun u v => embN_injective (by rw [e, map_add, map_add, map_add, e, e])
      map_smul' := fun c u => embN_injective (by rw [e, RingHom.id_apply, map_smul, map_smul, map_smul, e]) } K hf, e⟩

/-! ## 2. The exponential on the core -/

section core

variable (a : ℂ → ℝ) (c : Fin N → ℝ)

/-- `∑_i c_i a(ζ_i)`. -/
def phi (ζ : Fin N → ℂ) : ℝ := ∑ i, c i * a (ζ i)

/-- The function times the exponential. -/
def expF (F : (Fin N → ℂ) → ℂ) (ζ : Fin N → ℂ) : ℂ := Complex.exp ((phi a c ζ : ℂ) * Complex.I) * F ζ

/-- The components of the hyperbolic gradient of `phi`. -/
def gphi : Comp N → (Fin N → ℍ) → ℝ
  | none => fun _ => 0
  | some (i, true) => fun z => c i * ((z i).im * fderiv ℝ a (z i) 1)
  | some (i, false) => fun z => c i * ((z i).im * fderiv ℝ a (z i) Complex.I)

variable {a} (ha : ContDiffOn ℝ 1 a upper)
include ha

theorem phi_contDiffOn : ContDiffOn ℝ 1 (phi a c) (upN N) := by
  refine ContDiffOn.sum fun i _ => contDiffOn_const.mul ?_
  exact ha.comp (contDiff_apply ℝ ℂ i).contDiffOn fun ζ hζ => hζ i

theorem fderiv_phi (z : Fin N → ℍ) (i : Fin N) (v : ℂ) : fderiv ℝ (phi a c) (cz z) (Pi.single i v) = c i * fderiv ℝ a (z i) v := by
  have h1 : ∀ k : Fin N, HasFDerivAt (fun ζ : Fin N → ℂ => c k * a (ζ k))
      (c k • (fderiv ℝ a (z k)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) k)) (cz z) := fun k => by
    have k1 : HasFDerivAt a (fderiv ℝ a (z k)) ((cz z) k) :=
      ((ha.differentiableOn one_ne_zero).differentiableAt (isOpen_upper.mem_nhds (show ((z k : ℍ) : ℂ) ∈ upper from (z k).im_pos))).hasFDerivAt
    have k2 : HasFDerivAt (fun ζ : Fin N → ℂ => ζ k) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) k) (cz z) := hasFDerivAt_apply k _
    exact (k1.comp (cz z) k2).const_mul (c k)
  have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => h1 k
  have h3 : fderiv ℝ (phi a c) (cz z) = _ := h2.fderiv
  rw [h3, sum_apply, Finset.sum_eq_single i]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · exact fun h => absurd (Finset.mem_univ i) h

theorem expF_contDiffOn {F : (Fin N → ℂ) → ℂ} (hF : ContDiffOn ℝ 1 F (upN N)) : ContDiffOn ℝ 1 (expF a c F) (upN N) :=
  (((Complex.ofRealCLM.contDiff.comp_contDiffOn (phi_contDiffOn c ha)).mul contDiffOn_const).cexp).mul hF

/-- **The gradient of the product.** -/
theorem comp_expF {F : (Fin N → ℂ) → ℂ} (hF : ContDiffOn ℝ 1 F (upN N)) (k : Comp N) (z : Fin N → ℍ) :
    comp (expF a c F) k z = Complex.exp ((phi a c (cz z) : ℂ) * Complex.I) * (comp F k z + Complex.I * ((gphi a c k z : ℂ) * F (cz z))) := by
  have key : ∀ (i : Fin N) (v : ℂ), fderiv ℝ (expF a c F) (cz z) (Pi.single i v) = Complex.exp ((phi a c (cz z) : ℂ) * Complex.I) *
      (fderiv ℝ F (cz z) (Pi.single i v) + Complex.I * (((c i * fderiv ℝ a (z i) v : ℝ) : ℂ) * F (cz z))) := fun i v => by
    have hn := isOpen_upN.mem_nhds (cz_mem z)
    have h1 : HasFDerivAt F (fderiv ℝ F (cz z)) (cz z) := ((hF.differentiableOn one_ne_zero).differentiableAt hn).hasFDerivAt
    have h2 : HasFDerivAt (phi a c) (fderiv ℝ (phi a c) (cz z)) (cz z) :=
      (((phi_contDiffOn c ha).differentiableOn one_ne_zero).differentiableAt hn).hasFDerivAt
    have h3 := ((Complex.ofRealCLM.hasFDerivAt.comp (cz z) h2).mul_const Complex.I).cexp.mul h1
    have h4 : fderiv ℝ (expF a c F) (cz z) = _ := h3.fderiv
    rw [h4]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, Function.comp_apply, Complex.ofRealCLM_apply, fderiv_phi c ha]
    ring
  rcases k with _ | ⟨i, _ | _⟩
  · simp [comp, gphi, expF]
  · show Dy i (expF a c F) z = _ * (Dy i F z + _)
    rw [Dy_eq (expF_contDiffOn c ha hF), Dy_eq hF, key, gphi]
    push_cast
    ring
  · show Dx i (expF a c F) z = _ * (Dx i F z + _)
    rw [Dx_eq (expF_contDiffOn c ha hF), Dx_eq hF, key, gphi]
    push_cast
    ring

theorem continuous_gphi (k : Comp N) : Continuous (gphi a c k) := by
  have h : ∀ (i : Fin N) (v : ℂ), Continuous fun z : Fin N → ℍ => c i * ((z i).im * fderiv ℝ a (z i) v) := fun i v => by
    have h1 : Continuous fun z : Fin N → ℍ => fderiv ℝ a (z i) :=
      (ha.continuousOn_fderiv_of_isOpen isOpen_upper le_rfl).comp_continuous (continuous_coe.comp (continuous_apply i)) fun z => (z i).im_pos
    exact continuous_const.mul ((continuous_im.comp (continuous_apply i)).mul (h1.clm_apply continuous_const))
  rcases k with _ | ⟨i, _ | _⟩
  · exact continuous_const
  · exact h i _
  · exact h i _

end core

/-- The bound of the component of the gradient. -/
def gbd (C : ℝ) (c : Fin N → ℝ) : Comp N → ℝ
  | none => 0
  | some (i, _) => |c i| * C

theorem abs_gphi_le {a : ℂ → ℝ} {C : ℝ} (hC : ∀ z : ℍ, |z.im * fderiv ℝ a z 1| ≤ C ∧ |z.im * fderiv ℝ a z Complex.I| ≤ C) (c : Fin N → ℝ) (k : Comp N)
    (z : Fin N → ℍ) : |gphi a c k z| ≤ gbd C c k := by
  rcases k with _ | ⟨i, _ | _⟩
  · simp [gphi, gbd]
  · rw [gphi, gbd, abs_mul]; exact mul_le_mul_of_nonneg_left (hC _).2 (abs_nonneg _)
  · rw [gphi, gbd, abs_mul]; exact mul_le_mul_of_nonneg_left (hC _).1 (abs_nonneg _)

theorem sum_gbd (C : ℝ) (c : Fin N → ℝ) : ∑ k, gbd C c k ^ 2 = 2 * C ^ 2 * ∑ i, c i ^ 2 := by
  rw [Fintype.sum_option, Fintype.sum_prod_type, Finset.mul_sum]
  simp only [gbd, Fintype.sum_bool, mul_pow, sq_abs]
  rw [zero_pow two_ne_zero, zero_add]
  exact Finset.sum_congr rfl fun i _ => by ring

section lift

variable {κ : Type*} (T : WaveSystem κ) {a : ℂ → ℝ} (ha : ContDiffOn ℝ 1 a upper) {C : ℝ}
  (hC : ∀ z : ℍ, |z.im * fderiv ℝ a z 1| ≤ C ∧ |z.im * fderiv ℝ a z Complex.I| ≤ C)
include T ha hC

/-- A component of the gradient of `phi` times a state. -/
theorem exists_gmul (c : Fin N → ℝ) (k : Comp N) (F : HN N) :
    ∃ G : HN N, (G : (Fin N → ℍ) → ℂ) =ᵐ[muN N] (fun z => (gphi a c k z : ℂ) * F z) ∧ ‖G‖ ≤ gbd C c k * ‖F‖ := by
  have hb : ∀ z, ‖(gphi a c k z : ℂ) * F z‖ ≤ gbd C c k * ‖F z‖ := fun z => by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (abs_gphi_le hC c k z) (norm_nonneg _)
  have hm : MemLp (fun z => (gphi a c k z : ℂ) * F z) 2 (muN N) :=
    MemLp.of_le_mul (Lp.memLp F) ((Complex.continuous_ofReal.comp (continuous_gphi c ha k)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable F))
      (ae_of_all _ hb)
  refine ⟨hm.toLp _, hm.coeFn_toLp, Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
  filter_upwards [hm.coeFn_toLp] with z hz
  rw [hz]; exact hb z

/-- On the core: the exponential of `phi` keeps the form domain, with the components of the gradient. -/
theorem exp_core (c : Fin N → ℝ) (s : C(Fin N → ℍ, ℝ)) (hs : ∀ᵐ z ∂muN N, s z = phi a c (cz z)) (F : Core N) (G : Comp N → HN N)
    (hG : ∀ k, (G k : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (gphi a c k z : ℂ) * cv none F z) :
    ∃ v : QN N, embN N v = phaseOp s (cv none F) ∧ ‖v‖ ^ 2 ≤ ∑ k, ‖cv k F + Complex.I • G k‖ ^ 2 := by
  have hc := IsCore.c1 F.2
  have hae : ∀ k, (phaseOp s (cv k F + Complex.I • G k) : (Fin N → ℍ) → ℂ) =ᵐ[muN N] comp (expF a c F.1) k := fun k => by
    filter_upwards [phaseOp_ae s (cv k F + Complex.I • G k), Lp.coeFn_add (cv k F) (Complex.I • G k), Lp.coeFn_smul Complex.I (G k), hG k, cv_ae k F,
      cv_ae none F, hs] with z h1 h2 h3 h4 h5 h6 h7
    rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, h6, h7, comp_expF c ha hc, smul_eq_mul]
    rfl
  have hform : IsForm (expF a c F.1) :=
    { smooth := expF_contDiffOn c ha hc
      walls := fun i z hz x y h1 h2 h3 h4 h5 => by
        show _ * sl F.1 (cz z) i _ = 0
        rw [IsCore.walls F.2 i z hz x y h1 h2 h3 h4 h5, mul_zero]
      memc := fun k => (Lp.memLp _).ae_eq (hae k) }
  let X : GS N := WithLp.toLp 2 fun k => (hform.memc k).toLp _
  have hX : ∀ k, (hform.memc k).toLp _ = phaseOp s (cv k F + Complex.I • G k) := fun k =>
    Lp.ext ((hform.memc k).coeFn_toLp.trans (hae k).symm)
  obtain ⟨v, h1, h2⟩ := mem_form_of_weak T X fun J i => green_two_core i hform (T.waveC J)
  refine ⟨v, h1.trans ?_, ?_⟩
  · refine (hX none).trans ?_
    have : G none = 0 := by
      refine Lp.ext ?_
      filter_upwards [hG none, Lp.coeFn_zero ℂ 2 (muN N)] with z h3 h4
      rw [h3, h4]; simp [gphi]
    rw [this, smul_zero, add_zero]
  · refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    show ‖(hform.memc k).toLp _‖ ≤ _
    rw [hX]; exact norm_phaseOp_le _ _

/-- **The exponential of a sum of one-point observables, and its inverse, on the form domain.** -/
theorem exp_form (c : Fin N → ℝ) (s : C(Fin N → ℍ, ℝ)) (hs : ∀ᵐ z ∂muN N, s z = phi a c (cz z)) :
    ∃ m m' : QN N →L[ℂ] QN N, (∀ u, embN N (m u) = phaseOp s (embN N u)) ∧ (∀ u, embN N (m' u) = phaseOp (-s) (embN N u)) ∧
      ∀ u, ‖m u‖ ^ 2 + ‖m' u‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * (2 * C ^ 2 * ∑ i, c i ^ 2) * ‖embN N u‖ ^ 2 := by
  set γ := 2 * C ^ 2 * ∑ i, c i ^ 2 with hγ
  have hγ0 : 0 ≤ γ := by have := Finset.sum_nonneg fun (i : Fin N) (_ : i ∈ Finset.univ) => sq_nonneg (c i); positivity
  have hneg : ∀ ζ, phi a (fun i => -c i) ζ = -phi a c ζ := fun ζ => by simp only [phi, neg_mul, Finset.sum_neg_distrib]
  have hgneg : ∀ k z, gphi a (fun i => -c i) k z = -gphi a c k z := fun k z => by
    rcases k with _ | ⟨i, _ | _⟩ <;> simp [gphi]
  have hs' : ∀ᵐ z ∂muN N, (-s) z = phi a (fun i => -c i) (cz z) := by
    filter_upwards [hs] with z hz
    rw [ContinuousMap.neg_apply, hz, hneg]
  -- on the core, both signs together
  have hcore : ∀ F : Core N, ∃ v v' : QN N, embN N v = phaseOp s (cv none F) ∧ embN N v' = phaseOp (-s) (cv none F) ∧
      ‖v‖ ^ 2 + ‖v'‖ ^ 2 ≤ 2 * ‖toQ F‖ ^ 2 + 2 * γ * ‖cv none F‖ ^ 2 := fun F => by
    choose G hG hGn using fun k => exists_gmul T ha hC c k (cv none F)
    obtain ⟨v, h1, h2⟩ := exp_core T ha hC c s hs F G hG
    obtain ⟨v', h3, h4⟩ := exp_core T ha hC (fun i => -c i) (-s) hs' F (fun k => -G k) fun k => by
      filter_upwards [hG k, Lp.coeFn_neg (G k)] with z h5 h6
      rw [h6, Pi.neg_apply, h5, hgneg]; push_cast; ring
    refine ⟨v, v', h1, h3, (add_le_add h2 h4).trans ?_⟩
    rw [← Finset.sum_add_distrib]
    have h5 : ∀ k ∈ (Finset.univ : Finset (Comp N)), ‖cv k F + Complex.I • G k‖ ^ 2 + ‖cv k F + Complex.I • -G k‖ ^ 2 ≤
        2 * ‖cv k F‖ ^ 2 + 2 * (gbd C c k ^ 2 * ‖cv none F‖ ^ 2) := fun k _ => by
      have k1 := parallelogram_law_with_norm ℂ (cv k F) (Complex.I • G k)
      have k2 : ‖Complex.I • G k‖ = ‖G k‖ := by rw [norm_smul, Complex.norm_I, one_mul]
      have k3 := pow_le_pow_left₀ (norm_nonneg _) (hGn k) 2
      rw [mul_pow] at k3
      rw [k2] at k1
      rw [smul_neg, ← sub_eq_add_neg]
      nlinarith
    refine (Finset.sum_le_sum h5).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, sum_gbd, norm_QN]
    simp only [toQ_apply]
    ring
  have hK : 0 < √(2 + 2 * γ) := by positivity
  have hbd : ∀ (F : Core N) (x y : ℝ), 0 ≤ x → x ^ 2 + y ^ 2 ≤ 2 * ‖toQ F‖ ^ 2 + 2 * γ * ‖cv none F‖ ^ 2 → x ≤ √(2 + 2 * γ) * ‖toQ F‖ := fun F x y hx h => by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h1 : ‖cv none F‖ ^ 2 ≤ ‖toQ F‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (embN_contr (toQ F)) 2
    nlinarith [sq_nonneg y, mul_le_mul_of_nonneg_left h1 hγ0]
  obtain ⟨m, hm⟩ := exists_lift (phaseOp s) hK fun F => by
    obtain ⟨v, v', h1, -, h3⟩ := hcore F
    exact ⟨v, h1, hbd F _ _ (norm_nonneg _) h3⟩
  obtain ⟨m', hm'⟩ := exists_lift (phaseOp (-s)) hK fun F => by
    obtain ⟨v, v', -, h2, h3⟩ := hcore F
    exact ⟨v', h2, hbd F _ ‖v‖ (norm_nonneg _) (by rw [add_comm]; exact h3)⟩
  refine ⟨m, m', hm, hm', fun u => ?_⟩
  refine (dense_toQ (N := N)).induction_on (p := fun u => ‖m u‖ ^ 2 + ‖m' u‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * γ * ‖embN N u‖ ^ 2) u ?_ fun F => ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · obtain ⟨v, v', h1, h2, h3⟩ := hcore F
    have e1 : m (toQ F) = v := embN_injective ((hm _).trans h1.symm)
    have e2 : m' (toQ F) = v' := embN_injective ((hm' _).trans h2.symm)
    rw [e1, e2]
    exact h3

end lift

/-! ## 3. The coupling -/

/-- Multiplication by a phase does not change the energy of the coupling. -/
theorem coup_phase (s : C(Fin N → ℍ, ℝ)) {u v : QN N} (h : embN N v = phaseOp s (embN N u)) : ⟪v, coupOp N v⟫_ℂ = ⟪u, coupOp N u⟫_ℂ := by
  rw [inner_coupOp, inner_coupOp]
  refine integral_congr_ae ?_
  filter_upwards [phaseOp_ae s (embN N u)] with z hz
  rw [h, Complex.conj_mul', Complex.conj_mul', hz, norm_mul, norm_phase, one_mul]

/-- **The exponential of a sum of one-point observables raises the energy at every coupling by at most the square of its gradient**, in the mean over the two
signs. -/
theorem phase_form {κ : Type*} (T : WaveSystem κ) {A : Obs} {C : ℝ} (hA : Slope C A) (c : Fin N → ℝ) (s : C(Fin N → ℍ, ℝ))
    (hs : ∀ z, s z = ∑ i, c i * A.1 (z i)) : ∃ m m' : QN N →L[ℂ] QN N, (∀ u, embN N (m u) = phaseU s (embN N u)) ∧
      (∀ u, embN N (m' u) = (phaseU s).symm (embN N u)) ∧ ∀ (ε : ℝ) (u : QN N), (⟪m u, formM N ε (m u)⟫_ℂ).re + (⟪m' u, formM N ε (m' u)⟫_ℂ).re ≤
        2 * (⟪u, formM N ε u⟫_ℂ).re + 2 * (2 * C ^ 2 * ∑ i, c i ^ 2) * ‖embN N u‖ ^ 2 := by
  obtain ⟨a, ha, h1, h2⟩ := hA
  obtain ⟨m, m', hm, hm', h⟩ := exp_form T ha h2 c s (by
    filter_upwards [ae_mem_tile N] with z hz
    rw [hs, phi]
    exact Finset.sum_congr rfl fun i _ => by rw [cz, h1 _ (hz i)])
  refine ⟨m, m', hm, hm', fun ε u => ?_⟩
  rw [re_inner_pert, re_inner_pert, re_inner_pert, coup_phase s (hm u), coup_phase (-s) (hm' u)]
  linarith [h u]

/-! ## 4. The smeared field -/

/-- The weight of the point `i` in the smeared field. -/
def wgt (L : ℝ) (n : ℕ) (h : Test L) (i : Fin (n + 1)) : ℝ := L / (n + 1) * h.1 (i * (L / (n + 1)))

/-- **The smearing pays for the number of points**: `(n + 1) ∑_i c_i² ≤ L² sup |h|²`. -/
theorem smear_cost {L : ℝ} (n : ℕ) (h : Test L) {B : ℝ} (hB : ∀ x, |h.1 x| ≤ B) : ((n : ℝ) + 1) * ∑ i, wgt L n h i ^ 2 ≤ L ^ 2 * B ^ 2 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), wgt L n h i ^ 2 ≤ (L / (n + 1)) ^ 2 * B ^ 2 := fun i _ => by
    rw [wgt, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hB _) 2
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1) hn.le).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

/-- A test function is bounded. -/
theorem test_bound {L : ℝ} (hL : 0 < L) (h : Test L) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |h.1 x| ≤ B := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn h.2.1.continuous.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x => ?_⟩
  obtain ⟨y, hy, e⟩ := h.2.2.exists_mem_Ico₀ hL x
  rw [e]
  exact (hM y ⟨hy.1, hy.2.le⟩).trans (le_max_left _ _)

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.phase_form
#print axioms RH.GravityLaw.RootIILimit.smear_cost
