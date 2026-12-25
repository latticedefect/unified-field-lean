import Vendor.Whole.Dec25.RootIILimit.BilliardForm
import Vendor.Whole.Dec25.RootIILimit.CausalCone

/-!
# The coupling can be cut at a distance of the size of the logarithm of the number of points

The coupling `∑_j d(z_j, z_{j+1})²` of the tree's lattices has no bound, because the table has a cusp; the speed bound of `CausalCone.lean` is for the coupling cut at a distance `κ`,
and what was missing (`CausalClause.CutRemovable`) is that the cut can be removed uniformly in the number of points. Here it is removed, with a cut that grows with `n`.

* **`sq_sub_cut_le`**: on the table `d² − min(d, κ)² ≤ 32 e^{−κ/2} (Im z + Im w)`. The distance is a logarithm of the height, so the part above the cut costs a height times an
  exponentially small factor.
* **`tail_le`**: so the coupling and the cut coupling differ, as operators from the form domain of `N` points to the state space, by at most `64 e^{−κ/2} N`.
* **`Sys.overlap_cut`**: the overlap of a solution with one coupling and a solution with another moves at most at the rate of the difference of the couplings on the first. The
  Laplacians, unbounded, are the same in both and cancel exactly.
* **`flow_cut_close`**: the lattice evolution and the cut one, from a state of the form domain: the distance squared is at most `const · (n+1)² e^{−κ/2} ‖q‖`.
* **`act_cut_close`**: every product of insertions of the lattices is within `C_w √((n+1)^{5/2} e^{−κ/2})` in norm of that of the cut lattices, on the lowest state, for every `n` and every cut `κ`, when
  `ħ Z ħ n ≥ z > 0` and nothing else is assumed. A cut `κ = 6 log (n+1)` makes this tend to `0`.

Used by name: `IsCutFlow`, `cutOp`, `cutOp_ae` (`CausalCut.lean`), `IsGowdyCut` (`CausalCone.lean`), `Sys.WeakAt`, `exists_coupC` (`FlowUnique.lean`), `coupC`, `inner_coupC`, `norm_height_le`
(`Root/LatticeDomain.lean`), `act_form`, `flow_form` (`BilliardForm.lean`). The proof of `overlap_cut` is that of `Sys.weak_unique`, with a second operator. New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.Root.Sys

open Set Filter MeasureTheory RH.GravityLaw.ManyPoints

open scoped Topology InnerProductSpace ComplexConjugate

universe w

variable {Q : Type*} {H : Type w} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (Y : Sys Q H) (C : Q →L[ℂ] H) (hC : ∀ v q, ⟪v, Y.B q⟫_ℂ = ⟪Y.j.emb v, C q⟫_ℂ)

include hC in
/-- **The overlap of two solutions with different couplings**: `u` with the coupling `C`, `v` with the bounded coupling `W`, the same rate, shift and uncoupled Hamiltonian. -/
theorem overlap_cut {W : H →L[ℂ] H} {u v : ℝ → H} (cu : Continuous u) (cv : Continuous v) (hu : Y.WeakAt C u)
    (hv : ∀ (k : ℕ) (t : ℝ), HasDerivAt (fun t => ⟪Y.S.e k, v t⟫_ℂ)
      (-Complex.I * (Y.r t : ℂ) * (((Y.S.lam k - Y.l t : ℝ) : ℂ) * ⟪Y.S.e k, v t⟫_ℂ + (Y.ε t : ℂ) * ⟪W (Y.S.e k), v t⟫_ℂ)) t)
    {s t D δ ρ m : ℝ} (hδ0 : 0 ≤ δ) (hD : ∀ r ∈ uIcc s t, ∃ q, Y.j.emb q = u r ∧ ‖q‖ ≤ D) (hδ : ∀ q, ‖C q - W (Y.j.emb q)‖ ≤ δ * ‖q‖)
    (hρ : ∀ r ∈ uIcc s t, |Y.r r * Y.ε r| ≤ ρ) (hm : ∀ r ∈ uIcc s t, ‖v r‖ ≤ m) :
    ‖⟪v t, u t⟫_ℂ - ⟪v s, u s⟫_ℂ‖ ≤ ρ * (m * (δ * D)) * |t - s| := by
  set F : ℕ → ℝ → ℂ := fun N r => ⟪v r, Y.P N (u r)⟫_ℂ with hF
  set F' : ℕ → ℝ → ℂ := fun N r => Complex.I * ((Y.r r * Y.ε r : ℝ) : ℂ) * (⟪v r, W (Y.P N (u r))⟫_ℂ - ⟪C (Y.J N (v r)), u r⟫_ℂ) with hF'
  have hder : ∀ N r, HasDerivAt (F N) (F' N r) r := fun N r => by
    have e : F N = fun r => ∑ k ∈ Finset.range N, ⟪Y.S.e k, u r⟫_ℂ * conj ⟪Y.S.e k, v r⟫_ℂ := funext fun r => by
      simp only [hF]
      rw [P_apply, inner_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [inner_smul_right, inner_conj_symm]
    rw [e]
    have h1 := HasDerivAt.fun_sum (u := Finset.range N) fun k _ => (hu k r).mul (hv k r).star
    refine h1.congr_deriv ?_
    simp only [hF']
    rw [J_apply, P_apply, map_sum, map_sum, inner_sum, sum_inner, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right]
    simp only [Complex.star_def, map_mul, map_add, map_neg, Complex.conj_I, Complex.conj_ofReal, inner_conj_symm]
    push_cast
    ring
  have cr : Continuous fun r => Complex.I * ((Y.r r * Y.ε r : ℝ) : ℂ) := continuous_const.mul (Complex.continuous_ofReal.comp (Y.cr.mul Y.cε))
  have cF' : ∀ N, Continuous (F' N) := fun N =>
    cr.mul ((cv.inner (W.continuous.comp ((Y.P N).continuous.comp cu))).sub ((C.continuous.comp ((Y.J N).continuous.comp cv)).inner cu))
  have hint : ∀ N, ∫ r in s..t, F' N r = F N t - F N s := fun N =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hder N r) ((cF' N).intervalIntegrable _ _)
  have hP : ∀ N (x : H), ‖Y.P N x‖ ≤ ‖x‖ := fun N x => by
    have k1 : ‖Y.P N x‖ ^ 2 ≤ ‖x‖ * ‖Y.P N x‖ := by
      have k2 : (⟪Y.P N x, Y.P N x⟫_ℂ).re = ‖Y.P N x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
      have k3 : Y.P N (Y.P N x) = Y.P N x := congrArg Y.j.emb (Y.J_P N x)
      rw [← k2, P_symm, k3]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    by_contra hc
    push Not at hc
    nlinarith [norm_nonneg x]
  choose! q hq1 hq2 using hD
  have hsw : ∀ r ∈ uIcc s t, ∀ N, ⟪C (Y.J N (v r)), u r⟫_ℂ = ⟪Y.P N (v r), C (q r)⟫_ℂ := fun r hr N => by
    rw [← hq1 r hr, ← Y.symm_C C hC]; rfl
  set G : ℝ → ℂ := fun r => Complex.I * ((Y.r r * Y.ε r : ℝ) : ℂ) * (⟪v r, W (u r)⟫_ℂ - ⟪v r, C (q r)⟫_ℂ) with hG
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hq2 s left_mem_uIcc)
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm s left_mem_uIcc)
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (hρ s left_mem_uIcc)
  have nI : ∀ r, ‖Complex.I * ((Y.r r * Y.ε r : ℝ) : ℂ)‖ = |Y.r r * Y.ε r| := fun r => by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hlim : Tendsto (fun N => ∫ r in s..t, F' N r) atTop (𝓝 (∫ r in s..t, G r)) := by
    obtain ⟨b, hb⟩ := (isCompact_uIcc (a := s) (b := t)).exists_bound_of_continuousOn cu.continuousOn
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => ρ * (m * (‖W‖ * b) + m * (‖C‖ * D)))
      (Eventually.of_forall fun N => (cF' N).aestronglyMeasurable) (Eventually.of_forall fun N => ae_of_all _ fun r hr => ?_)
      intervalIntegrable_const (ae_of_all _ fun r hr => ?_)
    · have hr := uIoc_subset_uIcc hr
      simp only [hF']
      rw [norm_mul, nI, hsw r hr N]
      refine mul_le_mul (hρ r hr) ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _) hρ0
      · refine (norm_inner_le_norm _ _).trans (mul_le_mul (hm r hr) ((W.le_opNorm _).trans ?_) (norm_nonneg _) hm0)
        exact mul_le_mul_of_nonneg_left ((hP N _).trans (hb r hr)) (norm_nonneg _)
      · refine (norm_inner_le_norm _ _).trans (mul_le_mul ((hP N _).trans (hm r hr)) ((C.le_opNorm _).trans ?_) (norm_nonneg _) hm0)
        exact mul_le_mul_of_nonneg_left (hq2 r hr) (norm_nonneg _)
    · have hr := uIoc_subset_uIcc hr
      have k1 : Tendsto (fun N => ⟪v r, W (Y.P N (u r))⟫_ℂ) atTop (𝓝 ⟪v r, W (u r)⟫_ℂ) :=
        tendsto_const_nhds.inner ((W.continuous.tendsto _).comp (Y.P_tendsto (u r)))
      have k2 : Tendsto (fun N => ⟪C (Y.J N (v r)), u r⟫_ℂ) atTop (𝓝 ⟪v r, C (q r)⟫_ℂ) :=
        ((Y.P_tendsto (v r)).inner tendsto_const_nhds).congr fun N => (hsw r hr N).symm
      exact (k1.sub k2).const_mul _
  have hval : ∀ r, Tendsto (fun N => F N r) atTop (𝓝 ⟪v r, u r⟫_ℂ) := fun r => tendsto_const_nhds.inner (Y.P_tendsto (u r))
  have h1 : Tendsto (fun N => F N t - F N s) atTop (𝓝 (⟪v t, u t⟫_ℂ - ⟪v s, u s⟫_ℂ)) := (hval t).sub (hval s)
  rw [tendsto_nhds_unique h1 (hlim.congr hint)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
  have hr := uIoc_subset_uIcc hr
  simp only [hG]
  rw [norm_mul, nI, ← inner_sub_right]
  refine mul_le_mul (hρ r hr) ((norm_inner_le_norm _ _).trans (mul_le_mul (hm r hr) ?_ (norm_nonneg _) hm0)) (norm_nonneg _) hρ0
  rw [norm_sub_rev, ← hq1 r hr]
  exact (hδ _).trans (mul_le_mul_of_nonneg_left (hq2 r hr) hδ0)

end RH.GravityLaw.Root.Sys

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal Real ComplexConjugate

/-! ## 1. The part of the coupling above the cut -/

/-- On the table the exponential of the distance is at most `4 (Im z + Im w)`. -/
theorem exp_dist_le {z w : ℍ} (hz : z ∈ tile) (hw : w ∈ tile) : Real.exp (dist z w) ≤ 4 * (z.im + w.im) := by
  have him : ∀ {z : ℍ}, z ∈ tile → 17 / 20 < z.im := fun {z} hz => by
    obtain ⟨h1, h2, h3⟩ := hz
    rw [Complex.normSq_apply] at h3
    have h3 : 1 < z.re * z.re + z.im * z.im := h3
    nlinarith [z.im_pos]
  have a := him hz
  have b := him hw
  have h1 : (z.re - w.re) ^ 2 ≤ 1 / 4 := by
    have := hz.1; have := hz.2.1; have := hw.1; have := hw.2.1
    nlinarith
  have h2 : Real.cosh (dist z w) ≤ 2 * (z.im + w.im) := by
    rw [cosh_dist', div_le_iff₀ (by have := z.im_pos; have := w.im_pos; positivity)]
    nlinarith [mul_pos z.im_pos w.im_pos, mul_nonneg (sub_nonneg.2 a.le) (sub_nonneg.2 b.le), mul_pos z.im_pos (mul_pos z.im_pos w.im_pos),
      mul_nonneg (mul_nonneg z.im_pos.le w.im_pos.le) (sub_nonneg.2 a.le), mul_nonneg (mul_nonneg z.im_pos.le w.im_pos.le) (sub_nonneg.2 b.le), sq_nonneg (z.im - w.im),
      mul_nonneg z.im_pos.le (sub_nonneg.2 b.le), mul_nonneg w.im_pos.le (sub_nonneg.2 a.le)]
  have h3 := Real.cosh_eq (dist z w)
  have h4 := Real.exp_pos (-dist z w)
  linarith

/-- **The part of `d²` above the cut.** -/
theorem sq_sub_cut_le {z w : ℍ} (hz : z ∈ tile) (hw : w ∈ tile) {κ : ℝ} (hκ : 0 ≤ κ) :
    dist z w ^ 2 - min (dist z w) κ ^ 2 ≤ 32 * Real.exp (-κ / 2) * (z.im + w.im) := by
  have hs : 0 < z.im + w.im := add_pos z.im_pos w.im_pos
  rcases le_total (dist z w) κ with h | h
  · rw [min_eq_left h, sub_self]; positivity
  · set d := dist z w with hd
    have h1 : d ^ 2 ≤ 8 * Real.exp (d / 2) := by
      have := Real.quadratic_le_exp_of_nonneg (x := d / 2) (by have : 0 ≤ d := dist_nonneg; linarith)
      have : 0 ≤ d := dist_nonneg
      nlinarith
    have h2 : Real.exp (d / 2) ≤ Real.exp d * Real.exp (-κ / 2) := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have h3 := mul_le_mul_of_nonneg_right (exp_dist_le hz hw) (Real.exp_pos (-κ / 2)).le
    nlinarith [sq_nonneg (min d κ)]

section tail

variable {N : ℕ}

theorem coupling_sub_cut_le {z : Fin N → ℍ} (hz : ∀ i, z i ∈ tile) (κ : ℝ) :
    |coupling z - ∑ j, min (gap j z) |κ| ^ 2| ≤ 64 * Real.exp (-|κ| / 2) * ∑ i, (z i).im := by
  have h0 : 0 ≤ coupling z - ∑ j, min (gap j z) |κ| ^ 2 := by
    rw [coupling, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun j _ => sub_nonneg.2 (pow_le_pow_left₀ (le_min (gap_nonneg j z) (abs_nonneg κ)) (min_le_left _ _) 2)
  rw [abs_of_nonneg h0, coupling, ← Finset.sum_sub_distrib]
  have h1 : ∑ j, (gap j z ^ 2 - min (gap j z) |κ| ^ 2) ≤ ∑ j, 32 * Real.exp (-|κ| / 2) * ((z j).im + (z (finRotate N j)).im) :=
    Finset.sum_le_sum fun j _ => sq_sub_cut_le (hz j) (hz _) (abs_nonneg κ)
  refine h1.trans (le_of_eq ?_)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Equiv.sum_comp (finRotate N) fun i => (z i).im]
  ring

/-- On the core. -/
theorem tail_core (κ : ℝ) (F : Core N) : ‖coupC N F - cutOp N κ (cv none F)‖ ≤ 64 * Real.exp (-|κ| / 2) * N * ‖toQ F‖ := by
  set c := 64 * Real.exp (-|κ| / 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have h1 : ‖coupC N F - cutOp N κ (cv none F)‖ ≤ ‖∑ i, (c : ℂ) • (memLp_height N F.2 i).toLp _‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    have h2 : ∀ᵐ z ∂muN N, ∀ i, ((memLp_height N F.2 i).toLp _ : (Fin N → ℍ) → ℂ) z = (((z i).im : ℝ) : ℂ) * F.1 (cz z) :=
      ae_all_iff.2 fun i => (memLp_height N F.2 i).coeFn_toLp
    have h3 : ∀ᵐ z ∂muN N, ∀ i, ((c : ℂ) • (memLp_height N F.2 i).toLp _ : HN N) z =
        (c : ℂ) • ((memLp_height N F.2 i).toLp _ : (Fin N → ℍ) → ℂ) z := ae_all_iff.2 fun i => Lp.coeFn_smul _ _
    filter_upwards [coupC_ae N F, h2, h3, Lp.coeFn_finsetSum Finset.univ fun i => (c : ℂ) • (memLp_height N F.2 i).toLp _,
      ae_mem_tile N, cutOp_ae κ (cv none F), cv_ae none F, Lp.coeFn_sub (coupC N F) (cutOp N κ (cv none F))] with z a b e d hz f g k
    have g : cv none F z = F.1 (cz z) := g
    rw [k, Pi.sub_apply, a, f, g, d, Finset.sum_apply]
    simp only [e, b, smul_eq_mul]
    have h5 : 0 ≤ ∑ i, (z i).im := Finset.sum_nonneg fun i _ => (z i).im_pos.le
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, ← sub_mul, ← Complex.ofReal_sub, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg h5, Real.norm_of_nonneg hc0, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (coupling_sub_cut_le hz κ) (norm_nonneg _)
  refine h1.trans ((norm_sum_le _ _).trans ?_)
  have h2 : ∀ i ∈ (Finset.univ : Finset (Fin N)), ‖(c : ℂ) • (memLp_height N F.2 i).toLp _‖ ≤ c * ‖toQ F‖ := fun i _ => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc0]
    exact mul_le_mul_of_nonneg_left (norm_height_le N F i) hc0
  refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The coupling and the cut coupling on the form domain.** -/
theorem tail_le [NeZero N] {C : QN N →L[ℂ] HN N} (hC : ∀ v q, ⟪v, coupOp N q⟫_ℂ = ⟪embN N v, C q⟫_ℂ) (κ : ℝ) (q : QN N) :
    ‖C q - cutOp N κ (embN N q)‖ ≤ 64 * Real.exp (-|κ| / 2) * N * ‖q‖ := by
  refine (dense_toQ (N := N)).induction_on (p := fun q => ‖C q - cutOp N κ (embN N q)‖ ≤ 64 * Real.exp (-|κ| / 2) * N * ‖q‖) q ?_ fun F => ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · have e : C (toQ F) = coupC N F := by
      obtain ⟨T⟩ := exists_waveSystem
      refine ext_inner_left ℂ fun y => congrFun ((formE T N).dense.equalizer (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const) (funext fun v => ?_)) y
      show ⟪embN N v, C (toQ F)⟫_ℂ = ⟪embN N v, coupC N F⟫_ℂ
      rw [← hC, inner_coupC]
    rw [e]
    exact tail_core κ F

end tail

/-! ## 2. The two evolutions -/

section flow

variable {L : ℝ} (T : WaveSystem ℕ)

/-- The eigenvectors of the uncoupled form are in the domain of the uncoupled Hamiltonian. -/
theorem spec_dom (N : ℕ) [NeZero N] (k : ℕ) : ∃ h : (spec0 T N).e k ∈ (ham T N le_rfl).domain,
    ham T N le_rfl ⟨(spec0 T N).e k, h⟩ = ((spec0 T N).lam k : ℂ) • (spec0 T N).e k := by
  refine (mem_op_iff (formE T N) (one_le_formM N le_rfl) _ _).2 ⟨(spec0 T N).φ k, (spec0 T N).emb_φ k, fun v => ?_⟩
  have h1 := (spec0 T N).eig k v
  rw [one_apply_eq_self] at h1
  rw [inner_pert, Complex.ofReal_zero, zero_mul, add_zero, h1, (spec0 T N).emb_φ, inner_smul_right]
  ring

/-- The size of the coupling between the times `s` and `t`: `e^{−2 min(s, t)}`. -/
def early (s t : ℝ) : ℝ := Real.exp (-2 * min s t)

theorem early_pos (s t : ℝ) : 0 < early s t := Real.exp_pos _

theorem le_early {s t r : ℝ} (hr : r ∈ uIcc s t) : Real.exp (-2 * r) ≤ early s t := Real.exp_le_exp.2 (by have := hr.1; linarith)

/-- The constant of the comparison between the times `s` and `t`. -/
def closeK (L z s t : ℝ) : ℝ := 64 * early s t / (L * z) * √(Real.exp (early s t / z ^ 2) * (1 + Real.exp (-2 * s) / z ^ 2)) * |t - s|

/-- The size of what the cut `κ` leaves out on `n + 1` points, `(n + 1)^{5/2} e^{−|κ|/2}`. -/
def left (n : ℕ) (κ : ℝ) : ℝ := ((n : ℝ) + 1) ^ 2 * √((n : ℝ) + 1) * Real.exp (-|κ| / 2)

theorem left_nonneg (n : ℕ) (κ : ℝ) : 0 ≤ left n κ := by unfold left; positivity

variable {Z : ℝ → ℕ → ℝ} {ħ z : ℝ} (hz : 0 < z) (hL : 0 < L)
include T hz hL

theorem closeK_nonneg (s t : ℝ) : 0 ≤ closeK L z s t := by have := early_pos s t; unfold closeK; positivity

/-- **The lattice evolution and the evolution with the cut coupling**, from a state of the form domain. -/
theorem flow_cut_close {n : ℕ} (hn : z ≤ ħ * Z ħ n) {V W : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V) {κ : ℝ}
    (hW : IsGowdyCut L T Z ħ κ n W) (s t : ℝ) (q : QN (n + 1)) (hq : ‖embN (n + 1) q‖ ≤ 1) :
    ‖V t s (embN (n + 1) q) - W t s (embN (n + 1) q)‖ ^ 2 ≤ closeK L z s t * (((n : ℝ) + 1) ^ 2 * Real.exp (-|κ| / 2) * ‖q‖) := by
  have hn0 := hz.trans_le hn
  have hE := early_pos s t
  set Y := latSys T L (gRen Z ħ) (cCl ħ) n (gRen_data n hn0 hL).1 (gRen_data n hn0 hL).2.1 (gRen_data n hn0 hL).2.2 with hY
  obtain ⟨C, hC⟩ := exists_coupC (n + 1)
  set x := embN (n + 1) q with hx
  set B := Real.exp (early s t / z ^ 2) * (1 + Real.exp (-2 * s) / z ^ 2) with hB
  have hB0 : 0 ≤ B := by positivity
  set δ := 64 * Real.exp (-|κ| / 2) * ((n + 1 : ℕ) : ℝ) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  set ρ := ((n : ℝ) + 1) * early s t / (2 * L * z) with hρ
  have key := Y.overlap_cut C hC (W := cutOp (n + 1) κ) (u := fun r => V r s x) (v := fun r => W r s x) (hV.continuous s x) (hW.continuous s x)
    (weakAt_of_flow T _ _ _ hV C hC s x) (fun k r => by
      obtain ⟨hm, e0⟩ := spec_dom T (n + 1) k
      refine (hW.schrodinger s x ⟨_, hm⟩ r).congr_deriv ?_
      show -Complex.I * ((rate L (gRen Z ħ) (cCl ħ) n r : ℝ) * (⟪ham T (n + 1) le_rfl ⟨(spec0 T (n + 1)).e k, hm⟩ + (eps (gRen Z ħ) n r : ℂ) •
          cutOp (n + 1) κ ((spec0 T (n + 1)).e k), W r s x⟫_ℂ - (lamN T (n + 1) 0 (eps (gRen Z ħ) n r) : ℝ) * ⟪(spec0 T (n + 1)).e k, W r s x⟫_ℂ)) =
        -Complex.I * (rate L (gRen Z ħ) (cCl ħ) n r : ℂ) * ((((spec0 T (n + 1)).lam k - lamN T (n + 1) 0 (eps (gRen Z ħ) n r) : ℝ) : ℂ) *
          ⟪(spec0 T (n + 1)).e k, W r s x⟫_ℂ + (eps (gRen Z ħ) n r : ℂ) * ⟪cutOp (n + 1) κ ((spec0 T (n + 1)).e k), W r s x⟫_ℂ)
      rw [e0, inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]
      push_cast
      ring)
    (s := s) (t := t) (D := √B * ‖q‖) (δ := δ) (ρ := ρ) (m := 1) hδ0 (fun r hr => by
      obtain ⟨q', h1, h2⟩ := flow_form T hz hL hn hV s r q
      refine ⟨q', h1, ?_⟩
      refine le_of_sq_le_sq (h2.trans ?_) (by positivity)
      rw [mul_pow, Real.sq_sqrt hB0, hB, formK]
      have := le_early hr
      gcongr) (fun p => tail_le hC κ p) (fun r hr => by
      show |rate L (gRen Z ħ) (cCl ħ) n r * eps (gRen Z ħ) n r| ≤ ρ
      rw [gRen_rate n hn0 hL, gRen_eps n hn0.le, abs_of_nonneg (by positivity)]
      have h1 := le_early hr
      calc _ = ((n : ℝ) + 1) * Real.exp (-2 * r) / (2 * L * (ħ * Z ħ n)) := by
            have h2 := hn0.ne'
            clear_value ρ
            generalize ħ * Z ħ n = y at h2 ⊢
            field_simp
        _ ≤ ρ := by rw [hρ]; gcongr) (fun r _ => by rw [LinearIsometryEquiv.norm_map]; exact hq)
  beta_reduce at key
  have e1 : ‖V t s x - W t s x‖ ^ 2 = -2 * (⟪W t s x, V t s x⟫_ℂ - ⟪W s s x, V s s x⟫_ℂ).re := by
    have k1 : ‖V t s x - W t s x‖ ^ 2 = ‖V t s x‖ ^ 2 - 2 * (⟪V t s x, W t s x⟫_ℂ).re + ‖W t s x‖ ^ 2 := @norm_sub_sq ℂ _ _ _ _ _ _
    have k2 : (⟪W s s x, V s s x⟫_ℂ).re = ‖x‖ ^ 2 := by
      rw [hV.refl, hW.refl]; exact inner_self_eq_norm_sq (𝕜 := ℂ) x
    rw [k1, Complex.sub_re, k2, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, ← inner_conj_symm (V t s x), Complex.conj_re]
    ring
  rw [e1]
  have h3 := (abs_le.1 ((Complex.abs_re_le_norm _).trans key)).1
  calc _ ≤ 2 * (ρ * (1 * (δ * (√B * ‖q‖))) * |t - s|) := by linarith
    _ = _ := by
      rw [closeK, ← hB, hρ, hδ]
      push_cast
      generalize √B = b
      field_simp

theorem flow_cut_close' {n : ℕ} (hn : z ≤ ħ * Z ħ n) {V W : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V) {κ : ℝ}
    (hW : IsGowdyCut L T Z ħ κ n W) (s t : ℝ) {C : ℝ} (hC : 0 ≤ C) {q : QN (n + 1)} {x : HN (n + 1)} (hx : embN (n + 1) q = x) (hq : ‖x‖ ≤ 1)
    (h : ‖q‖ ^ 2 ≤ C * ((n : ℝ) + 1)) : ‖V t s x - W t s x‖ ≤ √(closeK L z s t * √C) * √(left n κ) := by
  subst hx
  have hK := closeK_nonneg T hz hL s t
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ((flow_cut_close T hz hL hn hV hW s t q hq).trans ?_)
  have h1 : ‖q‖ ≤ √C * √((n : ℝ) + 1) := by rw [← Real.sqrt_mul hC]; exact Real.le_sqrt_of_sq_le h
  calc _ ≤ closeK L z s t * (((n : ℝ) + 1) ^ 2 * Real.exp (-|κ| / 2) * (√C * √((n : ℝ) + 1))) := by gcongr
    _ = _ := by rw [left]; ring

variable {S : Set ℕ} (hn : ∀ n ∈ S, z ≤ ħ * Z ħ n) {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n))
  {A : ℝ → ℕ → ℕ → Obs} (hA : ∀ τ v, ∃ C, ∀ n, Slope C (A τ n v))
include hn hV hA

/-- **The states made by insertions, on the lattices and on the cut lattices**: at every number of points and for every cut, a constant that depends on neither times what the cut leaves out. -/
theorem act_cut_close (w : List (Insertion L)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n ∈ S, ∀ (κ : ℝ) (W : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)), IsGowdyCut L T Z ħ κ n W →
    ‖act n A (V n) (vac0 T (gRen Z ħ) n ()) w - act n A W (vac0 T (gRen Z ħ) n ()) w‖ ≤ C * √(left n κ) := by
  induction w with
  | nil => exact ⟨0, le_rfl, fun n _ κ W _ => by rw [act, act, sub_self, norm_zero, zero_mul]⟩
  | cons a w ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    obtain ⟨C₁, h10, h1⟩ := act_form T hz hL hn hV hA w
    obtain ⟨K, hK0, hK⟩ := phase_bound T hz hL hn hA a.1 a.2.1 a.2.2
    have p1 := formK_pos z 0 a.1
    refine ⟨√(closeK L z a.1 0 * √(K * (formK z 0 a.1 * C₁))) + √(closeK L z 0 a.1 * √C₁) + C, by positivity, fun n hS κ W hW => ?_⟩
    obtain ⟨q, k1, k2⟩ := h1 n hS
    obtain ⟨q₁, k3, k4⟩ := flow_form T hz hL (hn n hS) (hV n) 0 a.1 q
    obtain ⟨q₂, k5, k6⟩ := hK n q₁
    set x := act n A (V n) (vac0 T (gRen Z ħ) n ()) w with hx
    set x' := act n A W (vac0 T (gRen Z ħ) n ()) w with hx'
    have nx : ‖x‖ = 1 := by rw [hx, norm_act]; exact norm_vac _ _ _
    set P := phaseU (smear L (A a.1) n a.2.1 a.2.2) with hP
    have k7 : embN (n + 1) q₂ = P (V n a.1 0 x) := by rw [k5, k3, k1]
    have k8 : ‖q₂‖ ^ 2 ≤ K * (formK z 0 a.1 * C₁) * ((n : ℝ) + 1) := by
      calc _ ≤ K * (formK z 0 a.1 * (C₁ * ((n : ℝ) + 1))) := k6.trans (mul_le_mul_of_nonneg_left (k4.trans (mul_le_mul_of_nonneg_left k2 p1.le)) hK0)
        _ = _ := by ring
    have m1 := flow_cut_close' T hz hL (hn n hS) (hV n) hW a.1 0 (by positivity) k7 (by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, nx]) k8
    have m2 := flow_cut_close' T hz hL (hn n hS) (hV n) hW 0 a.1 h10 k1 nx.le k2
    have m3 := hC n hS κ W hW
    have e : act n A (V n) (vac0 T (gRen Z ħ) n ()) (a :: w) - act n A W (vac0 T (gRen Z ħ) n ()) (a :: w) =
        (V n 0 a.1 (P (V n a.1 0 x)) - W 0 a.1 (P (V n a.1 0 x))) + W 0 a.1 (P (V n a.1 0 x - W a.1 0 x)) + W 0 a.1 (P (W a.1 0 (x - x'))) := by
      show V n 0 a.1 (P (V n a.1 0 x)) - W 0 a.1 (P (W a.1 0 x')) = _
      simp only [map_sub]
      abel
    rw [e]
    refine (norm_add₃_le).trans ?_
    simp only [LinearIsometryEquiv.norm_map]
    linarith

end flow

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.Root.Sys.overlap_cut
#print axioms RH.GravityLaw.RootIILimit.tail_le
#print axioms RH.GravityLaw.RootIILimit.flow_cut_close
#print axioms RH.GravityLaw.RootIILimit.act_cut_close
