import Vendor.Whole.Dec24.GravityLaw.ManyPoints.WaveProducts
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Coupling

/-!
# `N` coupled points of space

`T` is a Hilbert basis of `L²` of the table made of Hecke waves. `ham T N ε` is the self-adjoint operator of the form
`∑_i ‖∇_i u‖² + ε ∫ (∑_i d(z_i, z_{i+1})²) |u|²` on functions of `N` points that vanish on the walls.

* `ham_isSelfAdjoint`, `ham_core`: it is self-adjoint and acts on every function of the core as
  `∑_i −y_i²Δ_i + ε ∑_i d(z_i, z_{i+1})²`. The coupling times a function of the core is square-integrable
  (`memLp_coupling_core`): on the table `d(z, w)² ≤ 8 (Im z + Im w)`, and the energy controls the height.
* `ham_form_closed`, `ham_lower_bound`: the form is closed and at least `4π² N ‖u‖²`.
* `ham_resolvent_compact`: `(ham + 1)⁻¹` is compact. `ham_resolvent_continuous`: it is norm-continuous in `ε`.
* `exists_ham_eigenbasis`: a Hilbert basis of eigenvectors, eigenvalues `lamN T N n ε` increasing to infinity.
* `ham_zero_waveBasis`: at `ε = 0` the products of waves are eigenvectors, eigenvalue `∑_i s(1 − s)`.
* `lamN_bounds`, `lamN_continuousOn`, `lamN_decoupling`: `λ_n(0) ≤ λ_n(ε) ≤ (1 + ε/π²) λ_n(0)`, with the constant `1/π²`
  for every `N` and `n`; `λ_n` is continuous in `ε`, and `λ_n(e^{−2τ}) → λ_n(0)` as `τ → ∞`.

On the proof path: near the singularity the spatial derivatives carry the factor `e^{−2τ}`, and the spectrum of `N`
points of space tends to that of `N` independent billiards.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound

open scoped Topology ENNReal ComplexConjugate Real InnerProductSpace

/-! ## 1. The spaces are infinite-dimensional -/

theorem not_finiteDimensional_H : ¬ FiniteDimensional ℂ H := fun h => by
  have h1 := Pop_bump_linearIndependent
  have := h1.finite
  exact not_finite ℕ

namespace WaveSystem

variable {κ : Type*} (T : WaveSystem κ)
include T

theorem infinite_index : Infinite κ := by
  classical
  by_contra h
  have hf : Finite κ := not_infinite_iff_finite.1 h
  have := Fintype.ofFinite κ
  exact not_finiteDimensional_H (Module.Basis.finiteDimensional_of_finite T.b.toOrthonormalBasis.toBasis)

theorem countable_index : Countable κ := by
  have h : (univ : Set κ) = ⋃ n : ℕ, {k | T.ev k ≤ n} := by
    ext k
    simp only [mem_univ, mem_iUnion, true_iff]
    exact exists_nat_ge (T.ev k)
  exact countable_univ_iff.1 (h ▸ countable_iUnion fun n => (T.finite_ev n).countable)

end WaveSystem

theorem not_finiteDimensional_HN {κ : Type*} (T : WaveSystem κ) (N : ℕ) [NeZero N] : ¬ FiniteDimensional ℂ (HN N) :=
  fun h => by
    have := T.infinite_index
    have : Nonempty (Fin N) := ⟨0⟩
    have h1 := (T.waveBasis N).orthonormal.linearIndependent.finite
    exact not_finite (Fin N → κ)

theorem separable_HN {κ : Type*} (T : WaveSystem κ) (N : ℕ) : TopologicalSpace.SeparableSpace (HN N) := by
  have := T.countable_index
  have h1 : TopologicalSpace.IsSeparable (Submodule.span ℂ (range (T.waveBasis N)) : Set (HN N)) :=
    (countable_range _).isSeparable.span
  have h2 := h1.closure
  rw [← Submodule.topologicalClosure_coe, (T.waveBasis N).dense_span] at h2
  exact TopologicalSpace.isSeparable_univ_iff.1 h2

/-! ## 2. The operator -/

section ham

variable {κ : Type*} (T : WaveSystem κ) (N : ℕ)

/-- The form domain of `N` points embedded in the state space. -/
def formE : FormEmb (QN N) (HN N) where
  emb := embN N
  inj := embN_injective
  dense := by
    have h1 : range (T.waveBasis N) ⊆ range (embN N) := by
      rintro _ ⟨J, rfl⟩
      exact ⟨toQ (T.waveC J), T.embN_waveC J⟩
    have h2 : (Submodule.span ℂ (range (T.waveBasis N)) : Set (HN N)) ⊆ range (embN N) := by
      have : Submodule.span ℂ (range (T.waveBasis N)) ≤ LinearMap.range (embN N : QN N →ₗ[ℂ] HN N) :=
        Submodule.span_le.2 h1
      exact this
    refine Dense.mono h2 ?_
    rw [Submodule.dense_iff_topologicalClosure_eq_top]
    exact (T.waveBasis N).dense_span
  contr := embN_contr

/-- The form `‖u‖² + ∑_i ‖∇_i u‖² + ε ∫ (∑_i d(z_i, z_{i+1})²) |u|²` as an operator on the form domain. -/
abbrev formM (ε : ℝ) : QN N →L[ℂ] QN N := pert (coupOp N) ε

theorem one_le_formM {ε : ℝ} (hε : 0 ≤ ε) : 1 ≤ formM N ε := one_le_pert (coupOp_isPositive N) hε

/-- The energy of a vector of the form domain at coupling `ε`. -/
def energyN (ε : ℝ) (u : QN N) : ℝ :=
  ∑ i, (‖(u : GS N) (some (i, true))‖ ^ 2 + ‖(u : GS N) (some (i, false))‖ ^ 2) +
    ε * ∫ z, coupling z * ‖embN N u z‖ ^ 2 ∂muN N

theorem re_inner_formM (ε : ℝ) (u : QN N) : (⟪u, formM N ε u⟫_ℂ).re - ‖embN N u‖ ^ 2 = energyN N ε u := by
  rw [re_inner_pert, norm_QN', energyN, inner_coupOp]
  have h : ∫ z, ((coupling z : ℝ) : ℂ) * (conj (embN N u z) * embN N u z) ∂muN N =
      ((∫ z, coupling z * ‖embN N u z‖ ^ 2 ∂muN N : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [Complex.conj_mul']
    push_cast
    rfl
  rw [h, Complex.ofReal_re]
  ring

/-- **The Hamiltonian of `N` points of space at coupling `ε`**: the operator of the energy form `energyN N ε`. -/
def ham {ε : ℝ} (hε : 0 ≤ ε) : HN N →ₗ.[ℂ] HN N := op (formE T N) (one_le_formM N hε)

/-- **The Hamiltonian is self-adjoint.** -/
theorem ham_isSelfAdjoint {ε : ℝ} (hε : 0 ≤ ε) : IsSelfAdjoint (ham T N hε) := op_isSelfAdjoint _ _

include T in
/-- **The energy form is closed**: a sequence that converges in the state space and is Cauchy for the energy converges in
energy, to a vector of the form domain. -/
theorem ham_form_closed {ε : ℝ} (hε : 0 ≤ ε) (u : ℕ → QN N) (x : HN N)
    (hx : Tendsto (fun n => embN N (u n)) atTop (𝓝 x))
    (hq : ∀ δ > 0, ∃ M, ∀ m ≥ M, ∀ n ≥ M, energyN N ε (u m - u n) < δ) :
    ∃ v, embN N v = x ∧ Tendsto (fun n => energyN N ε (u n - v)) atTop (𝓝 0) := by
  obtain ⟨v, h1, -, h3⟩ := form_closed (formE T N) (one_le_formM N hε) u x hx fun δ hδ => by
    obtain ⟨M, hM⟩ := hq δ hδ
    exact ⟨M, fun m hm n hn => by
      have := hM m hm n hn
      rwa [← re_inner_formM] at this⟩
  refine ⟨v, h1, h3.congr fun n => ?_⟩
  exact re_inner_formM N ε (u n - v)

theorem norm_bound (u : QN N) (i : Fin N) :
    4 * π ^ 2 * ‖embN N u‖ ^ 2 ≤ ‖(u : GS N) (some (i, true))‖ ^ 2 := by
  refine QN_induction (P := fun u : GS N => 4 * π ^ 2 * ‖u none‖ ^ 2 ≤ ‖u (some (i, true))‖ ^ 2) ?_ (fun F => ?_) u
  · have hc : ∀ c : Comp N, Continuous fun u : GS N => u c := fun c =>
      (PiLp.proj 2 (fun _ : Comp N => HN N) c : GS N →L[ℂ] HN N).continuous
    exact isClosed_le (continuous_const.mul ((hc _).norm.pow 2)) ((hc _).norm.pow 2)
  · have h := norm_core F.2 i
    have h1 : ‖cv none F‖ₑ ^ 2 = ∫⁻ z, ‖F.1 (cz z)‖ₑ ^ 2 ∂muN N := enorm_sq_cv none F
    have h2 : ‖cv (some (i, true)) F‖ₑ ^ 2 = ∫⁻ z, ‖Dx i F.1 z‖ₑ ^ 2 ∂muN N := enorm_sq_cv _ F
    rw [← h1, ← h2, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

theorem coupling_nonneg (z : Fin N → ℍ) : 0 ≤ coupling z := Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **The energy of `N` points is at least `4π² N ‖u‖²`**, at every coupling. -/
theorem energyN_lower_bound {ε : ℝ} (hε : 0 ≤ ε) (u : QN N) : 4 * π ^ 2 * N * ‖embN N u‖ ^ 2 ≤ energyN N ε u := by
  have h1 : ∑ _i : Fin N, 4 * π ^ 2 * ‖embN N u‖ ^ 2 ≤
      ∑ i, (‖(u : GS N) (some (i, true))‖ ^ 2 + ‖(u : GS N) (some (i, false))‖ ^ 2) :=
    Finset.sum_le_sum fun i _ => (norm_bound N u i).trans (le_add_of_nonneg_right (by positivity))
  have h2 : 0 ≤ ε * ∫ z, coupling z * ‖embN N u z‖ ^ 2 ∂muN N :=
    mul_nonneg hε (integral_nonneg fun z => mul_nonneg (coupling_nonneg N z) (by positivity))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  rw [energyN]
  linarith

theorem ham_lower_bound {ε : ℝ} (hε : 0 ≤ ε) (x : (ham T N hε).domain) :
    4 * π ^ 2 * N * ‖(x : HN N)‖ ^ 2 ≤ (⟪(x : HN N), ham T N hε x⟫_ℂ).re :=
  op_lower_bound (formE T N) (one_le_formM N hε) (fun u => by
    have h := energyN_lower_bound N hε u
    rw [← re_inner_formM] at h
    have : (formE T N).emb u = embN N u := rfl
    rw [this]
    linarith) x

/-- On the table the distance to `i` satisfies `d² ≤ 4 Im z`: it grows like the logarithm of the height. -/
theorem dist_I_sq_le_im {z : ℍ} (hz : z ∈ tile) : dist z UpperHalfPlane.I ^ 2 ≤ 4 * z.im := by
  obtain ⟨h1, h2, h3⟩ := hz
  have hy := z.im_pos
  rw [Complex.normSq_apply] at h3
  have h3 : 1 < z.re * z.re + z.im * z.im := h3
  have hh : 17 / 20 < z.im := by nlinarith
  set d := dist z UpperHalfPlane.I with hd
  have e : 2 * (Real.cosh d - 1) = (z.re ^ 2 + (z.im - 1) ^ 2) / z.im := by
    rw [hd, cosh_dist', I_re, I_im]
    field_simp
    ring
  have h4 : 2 * (Real.cosh d - 1) ≤ z.im ^ 2 := by
    rw [e, div_le_iff₀ hy]
    have h4 : z.re ^ 2 ≤ 1 / 4 := by nlinarith
    nlinarith [mul_pos hy hy, sq_nonneg (z.im - 1), mul_nonneg (sub_nonneg.2 hh.le) (sq_nonneg (z.im - 1)),
      mul_nonneg (sub_nonneg.2 hh.le) (sq_nonneg z.im)]
  have h5 : (d / 2) ^ 2 ≤ 2 * (Real.cosh (d / 2) - 1) := sq_le_two_cosh_sub_one (d / 2)
  have h6 : Real.cosh d = 2 * Real.cosh (d / 2) ^ 2 - 1 := by
    have h7 := Real.cosh_two_mul (d / 2)
    have h8 := Real.cosh_sq (d / 2)
    rw [show 2 * (d / 2) = d by ring] at h7
    linarith
  have h9 : d ^ 2 / 8 ≤ Real.cosh (d / 2) - 1 := by nlinarith
  have h10 : (d ^ 2) ^ 2 ≤ (4 * z.im) ^ 2 := by nlinarith [sq_nonneg d]
  exact le_of_sq_le_sq h10 (by positivity)

/-- `d(z, w)² ≤ 8 (Im z + Im w)` on the table. -/
theorem dist_sq_le_im {z w : ℍ} (hz : z ∈ tile) (hw : w ∈ tile) : dist z w ^ 2 ≤ 8 * (z.im + w.im) := by
  have h1 := dist_I_sq_le_im hz
  have h2 := dist_I_sq_le_im hw
  have h3 := dist_triangle_right z w UpperHalfPlane.I
  have h4 : dist z w ^ 2 ≤ (dist z UpperHalfPlane.I + dist w UpperHalfPlane.I) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg h3 2
  nlinarith [sq_nonneg (dist z UpperHalfPlane.I - dist w UpperHalfPlane.I)]

/-- On the table the coupling is at most `16 ∑_i Im z_i`. -/
theorem coupling_le_im {z : Fin N → ℍ} (hz : ∀ i, z i ∈ tile) : coupling z ≤ 16 * ∑ i, (z i).im := by
  have h1 : coupling z ≤ ∑ i, 8 * ((z i).im + (z (finRotate N i)).im) :=
    Finset.sum_le_sum fun i _ => dist_sq_le_im (hz i) (hz _)
  refine h1.trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Equiv.sum_comp (finRotate N) fun i => (z i).im]
  ring

/-- The height at one point times a function of the core is square-integrable. -/
theorem memLp_height {F : (Fin N → ℂ) → ℂ} (h : IsCore F) (i : Fin N) :
    MemLp (fun z => (((z i).im : ℝ) : ℂ) * F (cz z)) 2 (muN N) := by
  have hc : Continuous fun z : Fin N → ℍ => (((z i).im : ℝ) : ℂ) * F (cz z) :=
    (Complex.continuous_ofReal.comp (continuous_im.comp (continuous_apply i))).mul (continuous_F h.c1)
  refine ⟨hc.aestronglyMeasurable, lt_top_iff_ne_top.2 fun htop => ?_⟩
  have e := eLpNorm_sq (fun z : Fin N → ℍ => (((z i).im : ℝ) : ℂ) * F (cz z)) (muN N)
  rw [htop, ENNReal.top_pow two_ne_zero] at e
  have e2 : ∫⁻ z, ‖(((z i).im : ℝ) : ℂ) * F (cz z)‖ₑ ^ 2 ∂muN N =
      ∫⁻ z, (ENNReal.ofReal (z i).im * ‖F (cz z)‖ₑ) ^ 2 ∂muN N := by
    refine lintegral_congr fun z => ?_
    rw [enorm_mul]
    congr 2
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (z i).im_pos.le]
  have h1 := mass_core h i
  have h2 := eLpNorm_sq (Dx i F) (muN N)
  rw [← e2, ← e, ← h2, ENNReal.mul_top (by simp)] at h1
  exact (ENNReal.pow_ne_top (h.memx i).2.ne) (top_le_iff.1 h1)

/-- **The coupling times a function of the core is square-integrable.** -/
theorem memLp_coupling_core {F : (Fin N → ℂ) → ℂ} (h : IsCore F) :
    MemLp (fun z => ((coupling z : ℝ) : ℂ) * F (cz z)) 2 (muN N) := by
  have h1 : MemLp (fun z => ∑ i, (((z i).im : ℝ) : ℂ) * F (cz z)) 2 (muN N) :=
    memLp_finsetSum _ fun i _ => memLp_height N h i
  have hc : Continuous (coupling : (Fin N → ℍ) → ℝ) := continuous_finsetSum _ fun i _ => (continuous_gap i).pow 2
  refine MemLp.of_le_mul (c := 16) h1
    ((Complex.continuous_ofReal.comp hc).mul (continuous_F h.c1)).aestronglyMeasurable ?_
  filter_upwards [ae_mem_tile N] with z hz
  have h2 := coupling_le_im N hz
  have h3 : 0 ≤ ∑ i, (z i).im := Finset.sum_nonneg fun i _ => (z i).im_pos.le
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (coupling_nonneg N z), Real.norm_of_nonneg h3, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

/-- **On the core the Hamiltonian is `∑_i −y_i²Δ_i + ε ∑_i d(z_i, z_{i+1})²`.** -/
theorem ham_core {ε : ℝ} (hε : 0 ≤ ε) (F : Core N) :
    ∃ h : cv none F ∈ (ham T N hε).domain, (ham T N hε ⟨cv none F, h⟩ : (Fin N → ℍ) → ℂ) =ᵐ[muN N]
      fun z => ∑ i, lapAt i F.1 z + ε * (coupling z * F.1 (cz z)) := by
  have hV := memLp_coupling_core N F.2
  obtain ⟨h, e⟩ := (mem_op_iff (formE T N) (one_le_formM N hε) (cv none F)
    (∑ i, lv i F + (ε : ℂ) • hV.toLp _)).2 ⟨toQ F, rfl, fun v => by
      have h1 : ⟪v, coupOp N (toQ F)⟫_ℂ = ⟪embN N v, hV.toLp _⟫_ℂ := by
        rw [inner_coupOp, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hV.coeFn_toLp, cv_ae none F] with z a b
        rw [a, RCLike.inner_apply]
        have : embN N (toQ F) z = F.1 (cz z) := b
        rw [this]
        ring
      have h2 : ⟪(formE T N).emb v, (formE T N).emb (toQ F)⟫_ℂ = ⟪embN N v, cv none F⟫_ℂ := rfl
      have h3 : ∀ y, ⟪(formE T N).emb v, y⟫_ℂ = ⟪embN N v, y⟫_ℂ := fun _ => rfl
      rw [inner_pert, h1, h2, h3, inner_toQ, inner_add_right, inner_add_right, inner_smul_right]
      ring⟩
  refine ⟨h, ?_⟩
  have e' : ham T N hε ⟨cv none F, h⟩ = ∑ i, lv i F + (ε : ℂ) • hV.toLp _ := e
  rw [e']
  have hs : ((∑ i, lv i F : HN N) : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ∑ i, lapAt i F.1 z := by
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have h1 : ∀ᵐ z ∂muN N, ∀ i, (lv i F : (Fin N → ℍ) → ℂ) z = lapAt i F.1 z := ae_all_iff.2 fun i => lv_ae i F
    filter_upwards [h1] with z hz
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hz i
  filter_upwards [Lp.coeFn_add (∑ i, lv i F) ((ε : ℂ) • hV.toLp _), Lp.coeFn_smul (ε : ℂ) (hV.toLp _), hV.coeFn_toLp,
    hs] with z a b c d
  rw [a, Pi.add_apply, b, Pi.smul_apply, c, d, smul_eq_mul]

/-- **At zero coupling the products of waves are eigenvectors**, with eigenvalue `∑_i s_{J i}(1 − s_{J i})`. -/
theorem ham_zero_waveBasis (J : Fin N → κ) : ∃ h : T.waveBasis N J ∈ (ham T N le_rfl).domain,
    ham T N le_rfl ⟨T.waveBasis N J, h⟩ = (∑ i, T.s (J i) * (1 - T.s (J i))) • T.waveBasis N J := by
  refine (mem_op_iff (formE T N) (one_le_formM N le_rfl) _ _).2 ⟨toQ (T.waveC J), T.embN_waveC J, fun v => ?_⟩
  have h1 : (formE T N).emb (toQ (T.waveC J)) = T.waveBasis N J := T.embN_waveC J
  have h2 : ∀ y, ⟪(formE T N).emb v, y⟫_ℂ = ⟪embN N v, y⟫_ℂ := fun _ => rfl
  rw [inner_pert, h1, h2, h2, T.weak_eigen, inner_smul_right, ← T.evN_eq]
  push_cast
  ring

/-! ## 3. The spectrum -/

variable [NeZero N]

/-- The uncoupled eigenvalues: an increasing list of the numbers `∑_i s_{J i}(1 − s_{J i})`, each as often as it occurs. -/
theorem exists_uncoupled : ∃ (g : ℕ ≃ (Fin N → κ)) (S : Spectral (formE T N) (1 : QN N →L[ℂ] QN N)),
    (∀ n, S.e n = T.waveBasis N (g n)) ∧ S.lam = T.evN ∘ g := by
  have := T.countable_index
  have := T.infinite_index
  have : Nonempty (Fin N) := ⟨0⟩
  exact spectral_of_family (T.waveBasis N) (fun J => toQ (T.waveC J)) T.evN T.embN_waveC
    (fun J v => T.weak_eigen J v) T.finite_evN

/-- The uncoupled eigenvector data. -/
def spec0 : Spectral (formE T N) (1 : QN N →L[ℂ] QN N) := (exists_uncoupled T N).choose_spec.choose

/-- The form domain embeds compactly in the state space. -/
theorem compact_formE : IsCompactOperator (formE T N).emb := (spec0 T N).isCompact_emb

/-- **The Hamiltonian has compact resolvent**: `res = (ham + 1)⁻¹` is compact. -/
theorem ham_resolvent_compact {ε : ℝ} (hε : 0 ≤ ε) : IsCompactOperator (res (formE T N) (formM N ε)) ∧
    (∀ f, ∃ h : res (formE T N) (formM N ε) f ∈ (ham T N hε).domain,
      ham T N hε ⟨_, h⟩ + res (formE T N) (formM N ε) f = f) ∧
    ∀ x : (ham T N hε).domain, res (formE T N) (formM N ε) (ham T N hε x + x) = x := by
  refine ⟨(compact_formE T N).comp_clm (Ring.inverse (formM N ε) ∘L ContinuousLinearMap.adjoint (formE T N).emb),
    fun f => ⟨⟨f, rfl⟩, ?_⟩, ?_⟩
  · have h := op_res (formE T N) (one_le_formM N hε) f ⟨f, rfl⟩
    have h' : ham T N hε ⟨res (formE T N) (formM N ε) f, ⟨f, rfl⟩⟩ = f - res (formE T N) (formM N ε) f := h
    rw [h', sub_add_cancel]
  · rintro ⟨_, f, rfl⟩
    have h := op_res (formE T N) (one_le_formM N hε) f ⟨f, rfl⟩
    have h' : ham T N hε ⟨res (formE T N) (formM N ε) f, ⟨f, rfl⟩⟩ = f - res (formE T N) (formM N ε) f := h
    show res (formE T N) (formM N ε) (ham T N hε ⟨res (formE T N) (formM N ε) f, ⟨f, rfl⟩⟩ +
      res (formE T N) (formM N ε) f) = _
    rw [h', sub_add_cancel]
    rfl

/-- **The resolvent is norm-continuous in the coupling**, on `ε ≥ 0`. -/
theorem ham_resolvent_continuous :
    ContinuousOn (fun ε : ℝ => res (formE T N) (formM N ε)) (Ici 0) := fun _ hε =>
  ((continuousAt_res (formE T N) (one_le_formM N hε)).comp (f := formM N)
    (continuous_pert (coupOp N)).continuousAt).continuousWithinAt

/-- The `n`-th eigenvalue of the Hamiltonian of `N` points at coupling `ε`, in increasing order with multiplicity. -/
def lamN (n : ℕ) (ε : ℝ) : ℝ :=
  haveI := separable_HN T N
  lamAt (not_finiteDimensional_HN T N) (spec0 T N) (coupOp_isPositive N) n ε

/-- **The Hamiltonian has a Hilbert basis of eigenvectors**, with eigenvalues `lamN T N n ε` increasing to infinity. -/
theorem exists_ham_eigenbasis {ε : ℝ} (hε : 0 ≤ ε) : ∃ e : HilbertBasis ℕ ℂ (HN N),
    (∀ n, ∃ h : e n ∈ (ham T N hε).domain, ham T N hε ⟨e n, h⟩ = (lamN T N n ε : ℂ) • e n) ∧
    Monotone (fun n => lamN T N n ε) ∧ Tendsto (fun n => lamN T N n ε) atTop atTop := by
  have := separable_HN T N
  let S := specAt (not_finiteDimensional_HN T N) (spec0 T N) (coupOp_isPositive N) ε hε
  have h : ∀ n, lamN T N n ε = S.lam n := fun n =>
    lamAt_eq (not_finiteDimensional_HN T N) (spec0 T N) (coupOp_isPositive N) hε S n
  refine ⟨S.e, fun n => ?_, ?_, ?_⟩
  · rw [h]
    exact S.op_eigen (one_le_formM N hε) n
  · rw [funext h]; exact S.mono
  · rw [funext h]; exact S.tend

/-- At zero coupling the list is that of the products of waves. -/
theorem lamN_zero : ∃ g : ℕ ≃ (Fin N → κ), ∀ n, lamN T N n 0 = T.evN (g n) := by
  have := separable_HN T N
  refine ⟨(exists_uncoupled T N).choose, fun n => ?_⟩
  rw [lamN, lamAt_zero]
  exact congrFun (exists_uncoupled T N).choose_spec.choose_spec.2 n

theorem inv_pi_sq_nonneg : 0 ≤ 1 / π ^ 2 := by positivity

/-- **The coupling raises each eigenvalue by a factor at most `1 + (ε' − ε)/π²`**, for every number of points. -/
theorem lamN_bounds {ε ε' : ℝ} (hε : 0 ≤ ε) (h : ε ≤ ε') (n : ℕ) :
    lamN T N n ε ≤ lamN T N n ε' ∧ lamN T N n ε' ≤ (1 + 1 / π ^ 2 * (ε' - ε)) * lamN T N n ε := by
  have := separable_HN T N
  exact lamAt_bounds (not_finiteDimensional_HN T N) (spec0 T N) (coupOp_isPositive N) inv_pi_sq_nonneg
    (fun u => coupOp_le u) hε h n

/-- **The eigenvalues are continuous in the coupling.** -/
theorem lamN_continuousOn (n : ℕ) : ContinuousOn (lamN T N n) (Ici 0) := by
  have := separable_HN T N
  exact continuousOn_lamAt (not_finiteDimensional_HN T N) (spec0 T N) (coupOp_isPositive N) inv_pi_sq_nonneg
    (fun u => coupOp_le u) n

/-- **The coupled eigenvalues tend to the uncoupled ones as the coupling tends to `0`.** -/
theorem lamN_tendsto_zero (n : ℕ) : Tendsto (lamN T N n) (𝓝[≥] 0) (𝓝 (lamN T N n 0)) :=
  lamN_continuousOn T N n 0 (mem_Ici.2 le_rfl)

/-- **Decoupling at the singularity**: with the coupling `e^{−2τ}` the eigenvalues of `N` points of space satisfy
`λ_n ≤ λ_n(e^{−2τ}) ≤ (1 + e^{−2τ}/π²) λ_n` and tend to those of `N` independent billiards as `τ → ∞`. -/
theorem lamN_decoupling (n : ℕ) :
    (∀ τ : ℝ, lamN T N n 0 ≤ lamN T N n (Real.exp (-2 * τ)) ∧
      lamN T N n (Real.exp (-2 * τ)) ≤ (1 + 1 / π ^ 2 * Real.exp (-2 * τ)) * lamN T N n 0) ∧
    Tendsto (fun τ : ℝ => lamN T N n (Real.exp (-2 * τ))) atTop (𝓝 (lamN T N n 0)) := by
  have := separable_HN T N
  have h := tendsto_lamAt_exp (not_finiteDimensional_HN T N) (spec0 T N) (coupOp_isPositive N) inv_pi_sq_nonneg
    (fun u => coupOp_le u) n
  have h0 : lamN T N n 0 = (spec0 T N).lam n := lamAt_zero _ _ _ n
  rw [h0]
  exact h

/-- Every eigenvalue is at least `4π² N`. -/
theorem lamN_lower_bound {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) : 4 * π ^ 2 * N ≤ lamN T N n ε := by
  obtain ⟨e, he, -, -⟩ := exists_ham_eigenbasis T N hε
  obtain ⟨h, h1⟩ := he n
  have h2 := ham_lower_bound T N hε ⟨e n, h⟩
  rw [h1] at h2
  simp only [inner_smul_right] at h2
  have h3 : ⟪e n, e n⟫_ℂ = 1 := by
    have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (e n)
    rw [e.orthonormal.1 n] at this
    simpa using this
  rw [h3, e.orthonormal.1 n] at h2
  simpa using h2

end ham

end RH.GravityLaw.ManyPoints
