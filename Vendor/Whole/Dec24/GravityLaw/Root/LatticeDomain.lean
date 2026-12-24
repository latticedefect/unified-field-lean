import Vendor.Whole.Dec24.GravityLaw.Root.Wave

/-!
# The domain of the lattice Hamiltonian does not depend on the coupling

* `coup_exists`: the coupling `∑_i d(z_i, z_{i+1})²` maps the form domain of `N` points boundedly into the state space. On the core it is at
  most `16 ∑_i Im z_i`, and the energy controls the heights.
* `ham_dom`: a vector `f` of the domain of the uncoupled Hamiltonian is in the domain at every coupling `ε`, with
  `ham_ε f = ham_0 f + ε c`, `c` the coupling times `f`.
* `ham_of_coef`: a vector whose coefficients in the eigenbasis, times the eigenvalues, are those of a vector `g` is in the domain, with value `g`.

On the proof path: the Schrödinger equation with the couplings of the Gowdy metric is an equation on one domain for all times.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.Root

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints

open scoped Topology ENNReal ComplexConjugate Real InnerProductSpace

section core

variable (N : ℕ)

/-- The height at one point times a function of the core has norm at most that of the function in the form domain. -/
theorem norm_height_le (F : Core N) (i : Fin N) : ‖(memLp_height N F.2 i).toLp _‖ ≤ ‖toQ F‖ := by
  have h1 := mass_core F.2 i
  have e1 : ‖(memLp_height N F.2 i).toLp _‖ₑ ^ 2 = ∫⁻ z, (ENNReal.ofReal (z i).im * ‖F.1 (cz z)‖ₑ) ^ 2 ∂muN N := by
    rw [enorm_sq_Lp]
    refine lintegral_congr_ae ?_
    filter_upwards [(memLp_height N F.2 i).coeFn_toLp] with z hz
    rw [hz, enorm_mul]
    congr 2
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (z i).im_pos.le]
  have e2 : ‖cv (some (i, true)) F‖ₑ ^ 2 = ∫⁻ z, ‖Dx i F.1 z‖ₑ ^ 2 ∂muN N := enorm_sq_cv _ F
  rw [← e1, ← e2, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h2 := sum_dx_le (toQ F)
  have h3 := Finset.single_le_sum (f := fun i => ‖((toQ F : QN N) : GS N) (some (i, true))‖ ^ 2) (fun _ _ => by positivity)
    (Finset.mem_univ i)
  have h4 : ((toQ F : QN N) : GS N) (some (i, true)) = cv (some (i, true)) F := rfl
  beta_reduce at h3
  rw [h4] at h3
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  have h5 : 1 ≤ 4 * π ^ 2 := by nlinarith [Real.pi_gt_three]
  have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖(memLp_height N F.2 i).toLp _‖)
  linarith [sq_nonneg ‖embN N (toQ F)‖]

/-- The coupling times a function of the core. -/
def coupC (F : Core N) : HN N := (memLp_coupling_core N F.2).toLp _

theorem coupC_ae (F : Core N) : (coupC N F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ((coupling z : ℝ) : ℂ) * F.1 (cz z) :=
  (memLp_coupling_core N F.2).coeFn_toLp

theorem coupC_sub (F G : Core N) : coupC N (F - G) = coupC N F - coupC N G := by
  refine Lp.ext ?_
  filter_upwards [coupC_ae N (F - G), coupC_ae N F, coupC_ae N G, Lp.coeFn_sub (coupC N F) (coupC N G)] with z a b c d
  rw [a, d, Pi.sub_apply, b, c, ← mul_sub]
  rfl

theorem norm_coupC_le (F : Core N) : ‖coupC N F‖ ≤ 16 * N * ‖toQ F‖ := by
  have h1 : ‖coupC N F‖ ≤ ‖∑ i, (16 : ℂ) • (memLp_height N F.2 i).toLp _‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    have h2 : ∀ᵐ z ∂muN N, ∀ i, ((memLp_height N F.2 i).toLp _ : (Fin N → ℍ) → ℂ) z = (((z i).im : ℝ) : ℂ) * F.1 (cz z) :=
      ae_all_iff.2 fun i => (memLp_height N F.2 i).coeFn_toLp
    have h3 : ∀ᵐ z ∂muN N, ∀ i, ((16 : ℂ) • (memLp_height N F.2 i).toLp _ : HN N) z =
        (16 : ℂ) • ((memLp_height N F.2 i).toLp _ : (Fin N → ℍ) → ℂ) z := ae_all_iff.2 fun i => Lp.coeFn_smul _ _
    filter_upwards [coupC_ae N F, h2, h3, Lp.coeFn_finsetSum Finset.univ fun i => (16 : ℂ) • (memLp_height N F.2 i).toLp _,
      ae_mem_tile N] with z a b c d hz
    rw [a, d, Finset.sum_apply]
    simp only [c, b, smul_eq_mul]
    have h4 := coupling_le_im N hz
    have h5 : 0 ≤ ∑ i, (z i).im := Finset.sum_nonneg fun i _ => (z i).im_pos.le
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (coupling_nonneg N z), Real.norm_of_nonneg h5, ← mul_assoc, RCLike.norm_ofNat]
    exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
  refine h1.trans ((norm_sum_le _ _).trans ?_)
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin N)), ‖(16 : ℂ) • (memLp_height N F.2 i).toLp _‖ ≤ 16 * ‖toQ F‖ := fun i _ => by
    rw [norm_smul, RCLike.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (norm_height_le N F i) (by norm_num)
  refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem inner_coupC (u : QN N) (F : Core N) : ⟪u, coupOp N (toQ F)⟫_ℂ = ⟪embN N u, coupC N F⟫_ℂ := by
  rw [inner_coupOp, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coupC_ae N F, cv_ae none F] with z a b
  rw [a, RCLike.inner_apply]
  have : embN N (toQ F) z = F.1 (cz z) := b
  rw [this]
  ring

/-- **The coupling maps the form domain boundedly into the state space.** -/
theorem coup_exists (v : QN N) : ∃ c : HN N, (∀ u, ⟪u, coupOp N v⟫_ℂ = ⟪embN N u, c⟫_ℂ) ∧ ‖c‖ ≤ 16 * N * ‖v‖ := by
  obtain ⟨w, hw, hlim⟩ := mem_closure_iff_seq_limit.1 (dense_toQ (N := N) v)
  choose F hF using hw
  have hlim : Tendsto (fun n => toQ (F n)) atTop (𝓝 v) := hlim.congr fun n => (hF n).symm
  have hc : CauchySeq fun n => coupC N (F n) := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (δ / (16 * N + 1)) (by positivity)
    refine ⟨M, fun m hm n hn => ?_⟩
    have h1 := hM m hm n hn
    rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at h1
    rw [dist_eq_norm, ← coupC_sub]
    refine (norm_coupC_le N _).trans_lt ?_
    rw [map_sub]
    nlinarith [norm_nonneg (toQ (F m) - toQ (F n))]
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨c, fun u => ?_, le_of_tendsto_of_tendsto hc.norm (hlim.norm.const_mul _) (Eventually.of_forall fun n => norm_coupC_le N (F n))⟩
  refine tendsto_nhds_unique ((tendsto_const_nhds (x := u)).inner (𝕜 := ℂ) (((coupOp N).continuous.tendsto v).comp hlim)) ?_
  exact ((tendsto_const_nhds (x := embN N u)).inner (𝕜 := ℂ) hc).congr fun n => (inner_coupC N u (F n)).symm

end core

section dom

variable {κ : Type*} (T : WaveSystem κ) (N : ℕ)

/-- **A vector of the domain of the uncoupled Hamiltonian is in the domain at every coupling**, and there the Hamiltonian is
`ham_0 f + ε c`, `c` the coupling times `f`. -/
theorem ham_dom (f : (ham T N le_rfl).domain) : ∃ (φ : QN N) (c : HN N), embN N φ = f ∧
    (∀ v, ⟪v, φ⟫_ℂ = ⟪embN N v, ham T N le_rfl f + f⟫_ℂ) ∧ (∀ v, ⟪v, coupOp N φ⟫_ℂ = ⟪embN N v, c⟫_ℂ) ∧ ‖c‖ ≤ 16 * N * ‖φ‖ ∧
    ∀ {ε : ℝ} (hε : 0 ≤ ε), ∃ h : (f : HN N) ∈ (ham T N hε).domain, ham T N hε ⟨f, h⟩ = ham T N le_rfl f + (ε : ℂ) • c := by
  obtain ⟨φ, h1, h2⟩ := (mem_op_iff (formE T N) (one_le_formM N le_rfl) f (ham T N le_rfl f)).1 ⟨f.2, rfl⟩
  have h1 : embN N φ = f := h1
  obtain ⟨c, h3, h4⟩ := coup_exists N φ
  have h5 : ∀ v, ⟪v, φ⟫_ℂ - ⟪embN N v, embN N φ⟫_ℂ = ⟪embN N v, ham T N le_rfl f⟫_ℂ := fun v => by
    have := h2 v
    rw [inner_pert, Complex.ofReal_zero, zero_mul, add_zero] at this
    exact this
  refine ⟨φ, c, h1, fun v => ?_, h3, h4, fun {ε} hε => ?_⟩
  · rw [inner_add_right, ← h5, h1]; ring
  · refine (mem_op_iff (formE T N) (one_le_formM N hε) _ _).2 ⟨φ, h1, fun v => ?_⟩
    show ⟪v, formM N ε φ⟫_ℂ - ⟪embN N v, embN N φ⟫_ℂ = ⟪embN N v, _⟫_ℂ
    rw [inner_pert, h3, inner_add_right, inner_smul_right, ← h5]
    ring

variable [NeZero N]

/-- In the basis of eigenvectors the Hamiltonian multiplies the coefficients by the eigenvalues. -/
theorem repr_ham {ε : ℝ} (hε : 0 ≤ ε) (x : (ham T N hε).domain) (j : ℕ) :
    (eigB T N hε).repr (ham T N hε x) j = (lamN T N j ε : ℂ) * (eigB T N hε).repr (x : HN N) j := by
  obtain ⟨h, e⟩ := eigB_eigen T N hε j
  have hs : ⟪ham T N hε ⟨eigB T N hε j, h⟩, (x : HN N)⟫_ℂ = ⟪eigB T N hε j, ham T N hε x⟫_ℂ :=
    op_formalAdjoint _ _ ⟨eigB T N hε j, h⟩ x
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, ← hs, e, inner_smul_left, Complex.conj_ofReal]

/-- A vector whose coefficients times the eigenvalues are those of `g` is in the domain, with value `g`. -/
theorem ham_of_coef {ε : ℝ} (hε : 0 ≤ ε) {x g : HN N}
    (h : ∀ j, (eigB T N hε).repr g j = (lamN T N j ε : ℂ) * (eigB T N hε).repr x j) :
    ∃ hx : x ∈ (ham T N hε).domain, ham T N hε ⟨x, hx⟩ = g := by
  obtain ⟨hd, e⟩ := (ham_resolvent_compact T N hε).2.1 (g + x)
  set y := res (formE T N) (formM N ε) (g + x) with hy
  have hyx : y = x := Evolution.ext_coef (eigB T N hε) fun j => by
    have h1 := congrArg (fun z => (eigB T N hε).repr z j) e
    beta_reduce at h1
    rw [Evolution.repr_add', Evolution.repr_add', repr_ham, h] at h1
    have h2 : 0 ≤ lamN T N j ε := le_trans (by positivity) (lamN_lower_bound T N hε j)
    have h3 : (1 + lamN T N j ε : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 + lamN T N j ε : ℝ) ≠ 0)
    refine mul_left_cancel₀ h3 ?_
    linear_combination h1
  have key : ∀ y, y = x → ∀ hd : y ∈ (ham T N hε).domain, ham T N hε ⟨y, hd⟩ + y = g + x →
      ∃ hx : x ∈ (ham T N hε).domain, ham T N hε ⟨x, hx⟩ = g := by
    rintro _ rfl hd e
    exact ⟨hd, add_right_cancel e⟩
  exact key y hyx hd e

end dom

end RH.GravityLaw.Root
