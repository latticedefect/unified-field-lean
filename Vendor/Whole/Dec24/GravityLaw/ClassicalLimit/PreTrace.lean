import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.WaveEigen
import Vendor.Whole.Dec24.GravityLaw.WeylLaw.OnTable

/-!
# The sum over the waves is the integral of the folded kernel along the diagonal

`fo G w = ∑_g χ(g) G(g w)` over the reflection group `W` of the table.

* `exists_fin`: on the table only finitely many `g` contribute, for `G` of compact support.
* `pretrace_point`: `∑_j conj(hsel k s_j) |ψ_j(z)|² = ∑_g χ(g) k(u(z, g z))` at a point of the table where the left side converges
  absolutely.
* `pretrace`: **`∑_j conj(hsel k s_j) = ∫_tile ∑_g χ(g) k(u(z, g z)) dz`** when the left side converges absolutely.

On the proof path: the right side is a sum over the elements of the reflection group, which its conjugacy classes turn into the
area, elliptic, boundary and orbit terms of the trace formula.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped Topology Real MatrixGroups ComplexConjugate ENNReal
open UpperHalfPlane MeasureTheory Set Filter RH.BilliardBound RH.GravityLaw.WaveBasis

/-! ## Heights -/

/-- An element of the group keeps the height, or sends `y` below `1/y`. -/
theorem im_W (g : W) (w : ℍ) : (g • w).im = w.im ∨ (g • w).im * w.im ≤ 1 := by
  have key : ∀ σ : SL(2, ℤ), (σ • w).im = w.im ∨ (σ • w).im * w.im ≤ 1 := by
    intro σ
    have h0 := w.im_pos
    have hd : (denom σ w : ℂ) = ((σ.1 1 0 : ℤ) : ℂ) * w + ((σ.1 1 1 : ℤ) : ℂ) := by
      rw [ModularGroup.denom_apply]
    have hn : Complex.normSq (denom σ w) = ((σ.1 1 0 : ℝ) * w.re + σ.1 1 1) ^ 2 + ((σ.1 1 0 : ℝ) * w.im) ^ 2 := by
      rw [hd, Complex.normSq_apply]; simp; ring
    rw [ModularGroup.im_smul_eq_div_normSq, hn]
    by_cases hc : σ.1 1 0 = 0
    · left
      have hdet := σ.2
      rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
      have h1 : (σ.1 1 1 : ℝ) ^ 2 = 1 := by
        have : σ.1 1 1 = 1 ∨ σ.1 1 1 = -1 := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one (σ.1 0 0) (by rw [mul_comm]; exact hdet))
        rcases this with h | h <;> rw [h] <;> norm_num
      rw [hc]; simp [h1]
    · right
      have h2 : (1 : ℝ) ≤ (σ.1 1 0 : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ (σ.1 1 0) ^ 2 := by have := sq_pos_of_ne_zero hc; omega
        exact_mod_cast this
      have h3 : 0 < ((σ.1 1 0 : ℝ) * w.re + σ.1 1 1) ^ 2 + ((σ.1 1 0 : ℝ) * w.im) ^ 2 := by nlinarith [sq_nonneg ((σ.1 1 0 : ℝ) * w.re + σ.1 1 1), sq_pos_of_pos h0]
      rw [div_mul_eq_mul_div, div_le_one h3]
      nlinarith [sq_nonneg ((σ.1 1 0 : ℝ) * w.re + σ.1 1 1), sq_pos_of_pos h0]
  obtain ⟨σ, h | h⟩ := W_cases g
  · rw [h.2]; exact key σ
  · rw [h.2, J_im]; exact key σ

/-- The part of the table below the height `Y`, closed. -/
def KY (Y : ℝ) : Set ℍ := {w | (0 ≤ w.re ∧ w.re ≤ 1 / 2) ∧ (1 / 2 ≤ w.im ∧ w.im ≤ Y)}

theorem isCompact_KY (Y : ℝ) : IsCompact (KY Y) := by
  rw [isOpenEmbedding_coe.isInducing.isCompact_iff]
  have e : UpperHalfPlane.coe '' KY Y = Icc (0 : ℝ) (1 / 2) ×ℂ Icc (1 / 2 : ℝ) Y := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hz
      have h1 : 0 < z.im := lt_of_lt_of_le (by norm_num) hz.2.1
      exact ⟨⟨z, h1⟩, hz, rfl⟩
  rw [e]
  exact isCompact_Icc.reProdIm isCompact_Icc

theorem tile_half {w : ℍ} (hw : w ∈ tile) : 1 / 2 < w.im := by
  obtain ⟨h1, h2, h3⟩ := hw
  rw [Complex.normSq_apply] at h3
  have h4 : 1 < w.re * w.re + w.im * w.im := h3
  have := w.im_pos
  nlinarith

theorem mem_KY {w : ℍ} (hw : w ∈ tile) {Y : ℝ} (hY : w.im ≤ Y) : w ∈ KY Y :=
  ⟨⟨hw.1.le, hw.2.1.le⟩, (tile_half hw).le, hY⟩

/-- Only finitely many elements move a point of the table into a compact set. -/
theorem exists_fin {B : Set ℍ} (hB : IsCompact B) : ∃ S : Finset W, ∀ w ∈ tile, ∀ g : W, g • w ∈ B → g ∈ S := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, fun _ _ _ h => absurd h (notMem_empty _)⟩
  obtain ⟨a, -, ha⟩ := hB.exists_isMinOn hne continuous_im.continuousOn
  obtain ⟨c, -, hc⟩ := hB.exists_isMaxOn hne continuous_im.continuousOn
  have ha0 := a.im_pos
  refine ⟨(finite_meet (isCompact_KY (max c.im a.im⁻¹)) hB).toFinset, fun w hw g hg => ?_⟩
  rw [Set.Finite.mem_toFinset]
  refine ⟨w, mem_KY hw ?_, hg⟩
  have h1 : a.im ≤ (g • w).im := ha hg
  have h2 : (g • w).im ≤ c.im := hc hg
  rcases im_W g w with h | h
  · rw [h] at h2; exact h2.trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    rw [le_inv_comm₀ w.im_pos ha0, ← one_div, le_div_iff₀ w.im_pos]
    have := w.im_pos
    nlinarith

/-! ## Folding -/

/-- The sum over the reflection group with its sign. -/
def fo (G : ℍ → ℂ) (w : ℍ) : ℂ := ∑' g : W, (chi g : ℂ) * G (g • w)

theorem fo_eq {G : ℍ → ℂ} {B : Set ℍ} (hG : ∀ w, w ∉ B → G w = 0) {S : Finset W}
    (hS : ∀ w ∈ tile, ∀ g : W, g • w ∈ B → g ∈ S) {w : ℍ} (hw : w ∈ tile) : fo G w = ∑ g ∈ S, (chi g : ℂ) * G (g • w) := by
  refine tsum_eq_sum fun g hg => ?_
  rw [hG _ fun h => hg (hS w hw g h), mul_zero]

/-- **Unfolding**: an odd function against `G` over the half plane is itself against `fo G` over the table. -/
theorem unfold_odd {F G : ℍ → ℂ} (hF : Continuous F) (hodd : BilliardBound.Odd F) (hGc : Continuous G) {B : Set ℍ} (hB : IsCompact B)
    (hG : ∀ w, w ∉ B → G w = 0) : ∫ w : ℍ, F w * G w = ∫ w in tile, F w * fo G w := by
  obtain ⟨S, hS⟩ := exists_fin hB
  have hi : Integrable fun w => F w * G w := (hF.mul hGc).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hB fun w hw => by show F w * G w = 0; rw [hG w hw, mul_zero])
  rw [isFundamentalDomain_tile.integral_eq_tsum'' _ hi]
  have h1 : ∀ g : W, ∫ w in tile, F (g • w) * G (g • w) = ∫ w in tile, F w * ((chi g : ℂ) * G (g • w)) := fun g => by
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only; rw [hodd g w]; ring
  simp_rw [h1]
  rw [tsum_eq_sum (s := S) fun g hg => ?_]
  · rw [← integral_finset_sum]
    · refine setIntegral_congr_fun measurableSet_tile fun w hw => ?_
      rw [fo_eq hG hS hw, Finset.mul_sum]
    · intro g _
      have h2 : Integrable ((fun w => F w * G w) ∘ fun w : ℍ => g • w) volume :=
        (measurePreserving_smul g (volume : Measure ℍ)).integrable_comp_of_integrable hi
      have h3 : Integrable (fun w : ℍ => F w * ((chi g : ℂ) * G (g • w))) volume := by
        refine h2.congr (ae_of_all _ fun w => ?_)
        show F (g • w) * G (g • w) = _
        rw [hodd g w]; ring
      exact h3.integrableOn
  · refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
    rw [hG _ fun h => hg (hS w hw g h)]; ring

/-! ## The two vectors -/

instance finite_tile : IsFiniteMeasure ((volume : Measure ℍ).restrict tile) :=
  ⟨by rw [Measure.restrict_apply_univ, WeylLaw.area_tile]; exact ENNReal.ofReal_lt_top⟩

variable {b : HilbertBasis ℕ ℂ H} {ψ : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {lam : ℕ → ℕ → ℂ}

theorem Prf.supp {k : ℝ → ℝ} {R : ℝ} (h : Prf k R) (z w : ℍ) (hw : w ∉ Metric.closedBall z (rad R)) : (k (uu z w) : ℂ) = 0 := by
  rw [h.zero_of_dist (by rwa [Metric.mem_closedBall, not_le, dist_comm] at hw), Complex.ofReal_zero]

/-- The folded kernel at `z` as a vector of `L²(tile)`, with its coefficients on the waves. -/
theorem exists_vec (hb : IsWaveBasis b ψ s lam) {k : ℝ → ℝ} {R : ℝ} (hk : Prf k R) (z : ℍ) :
    ∃ v : H, (v : ℍ → ℂ) =ᵐ[volume.restrict tile] fo (fun w => (k (uu z w) : ℂ)) ∧
      ∀ j, inner ℂ (b j) v = conj (hsel k (s j) * ψ j z) := by
  set G : ℍ → ℂ := fun w => (k (uu z w) : ℂ) with hGdef
  have hGc : Continuous G := hk.continuous_right z
  have hB := isCompact_closedBall z (rad R)
  obtain ⟨S, hS⟩ := exists_fin hB
  obtain ⟨M, hM0, hM⟩ := hk.bounded
  set V : ℍ → ℂ := fun w => ∑ g ∈ S, (chi g : ℂ) * G (g • w) with hV
  have hVc : Continuous V := continuous_finset_sum _ fun g _ => continuous_const.mul (hGc.comp (continuous_const_smul g))
  have hVb : ∀ w, ‖V w‖ ≤ S.card * M := fun w => by
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun g _ => ?_
    rw [norm_mul, norm_chi, one_mul, hGdef]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    exact hM _ (uu_nonneg _ _)
  have hVm : MemLp V 2 ((volume : Measure ℍ).restrict tile) := MemLp.of_bound hVc.aestronglyMeasurable _ (ae_of_all _ hVb)
  have hVf : V =ᵐ[volume.restrict tile] fo G := by
    filter_upwards [ae_restrict_mem measurableSet_tile] with w hw using (fo_eq (hk.supp z) hS hw).symm
  refine ⟨hVm.toLp V, hVm.coeFn_toLp.trans hVf, fun j => ?_⟩
  have hw := (hb j).wave
  rw [inner_eq _ _ (hb j).rep (hVm.coeFn_toLp.trans hVf)]
  have hFc : Continuous fun w : ℍ => conj (ψ j w) := Complex.continuous_conj.comp hw.continuous_upper
  have hFo : BilliardBound.Odd fun w : ℍ => conj (ψ j w) := fun g w => by
    have := hw.oddW g w
    simp only at this ⊢
    rw [this, map_mul, Complex.conj_ofReal]
  have h1 := unfold_odd hFc hFo hGc hB (hk.supp z)
  rw [← opk_wave hk hw z, opk, ← integral_conj]
  have h2 : ∀ w : ℍ, conj (ψ j w * (k (uu z w) : ℂ)) = conj (ψ j w) * G w := fun w => by
    rw [map_mul, Complex.conj_ofReal]
  simp_rw [h2, h1]
  exact integral_congr_ae (ae_of_all _ fun w => mul_comm _ _)

/-! ## The approximate identity -/

theorem kap_prf {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : Prf (kapF t) (t / 100) :=
  ⟨(kapF_contDiff t).continuous, fun _ hu => kapF_zero ht.1 hu⟩

/-- The scales `1/(n + 2)`. -/
def tn (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)

theorem tn_mem (n : ℕ) : tn n ∈ Ioo (0 : ℝ) 1 := by
  have h : (0 : ℝ) ≤ n := n.cast_nonneg
  exact ⟨by unfold tn; positivity, by unfold tn; rw [div_lt_one (by positivity)]; linarith⟩

theorem tendsto_tn : Tendsto tn atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (tn_mem n).1⟩
  have h := (tendsto_add_atTop_iff_nat 1).2 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine h.congr fun n => ?_
  unfold tn; push_cast; ring_nf

theorem hsel_kap_tendsto (s : ℂ) : Tendsto (fun n => hsel (kapF (tn n)) s) atTop (𝓝 M0) := by
  have h := (op_kap_tendsto (continuous_im_cpow s) I).comp tendsto_tn
  have e : (M0 : ℂ) * (I.im : ℂ) ^ s = M0 := by simp
  rw [e] at h
  exact h.congr fun n => opk_I_cpow (kap_prf (tn_mem n)) s

theorem hsel_kap_le {s : ℂ} (hs : s.re = 1 / 2) (n : ℕ) : ‖hsel (kapF (tn n)) s‖ ≤ 2 * M0 := by
  have ht := tn_mem n
  rw [← opk_I_cpow (kap_prf ht), opk, ← mass_kap I ht, mass, ← integral_const_mul]
  have hi : Integrable fun w : ℍ => kapF (tn n) (uu I w) := integrable_prof (kap _ ht) I
  refine norm_integral_le_of_norm_le (hi.const_mul 2) (ae_of_all _ fun w => ?_)
  have h0 := kapF_nonneg ht (uu_nonneg I w)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0, Complex.norm_cpow_eq_rpow_re_of_pos w.im_pos, hs]
  rcases le_or_gt (tn n / 100) (uu I w) with h | h
  · rw [kapF_zero ht.1 h]; simp
  · refine mul_le_mul_of_nonneg_right ?_ h0
    rw [uu_I, crd, div_lt_iff₀ w.im_pos] at h
    have h1 := ht.2
    have h2 := w.im_pos
    have h3 : w.im ≤ 4 := by
      by_contra hcon
      push Not at hcon
      nlinarith [sq_nonneg w.re, mul_pos ht.1 h2]
    calc w.im ^ (1 / 2 : ℝ) ≤ 4 ^ (1 / 2 : ℝ) := Real.rpow_le_rpow h2.le h3 (by norm_num)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num

/-- **The expansion on the diagonal** at a point of the table where the series converges absolutely. -/
theorem pretrace_point (hb : IsWaveBasis b ψ s lam) {k : ℝ → ℝ} {R : ℝ} (hk : Prf k R) {z : ℍ} (hz : z ∈ tile)
    (hsum : Summable fun j => ‖hsel k (s j)‖ * ‖ψ j z‖ ^ 2) :
    ∑' j, conj (hsel k (s j)) * ((‖ψ j z‖ ^ 2 : ℝ) : ℂ) = fo (fun w => (k (uu z w) : ℂ)) z := by
  obtain ⟨v, hv, hvj⟩ := exists_vec hb hk z
  choose u hu huj using fun n => exists_vec hb (kap_prf (tn_mem n)) z
  -- the left side
  have hL : ∀ n, ∑' j, hsel (kapF (tn n)) (s j) * (conj (hsel k (s j)) * ((‖ψ j z‖ ^ 2 : ℝ) : ℂ)) = inner ℂ (u n) v := fun n => by
    rw [← b.tsum_inner_mul_inner (u n) v]
    refine tsum_congr fun j => ?_
    rw [← inner_conj_symm (u n) (b j), huj, hvj, Complex.conj_conj, map_mul]
    have : ((‖ψ j z‖ ^ 2 : ℝ) : ℂ) = ψ j z * conj (ψ j z) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [this]; ring
  have hL2 : Tendsto (fun n => inner ℂ (u n) v) atTop (𝓝 (M0 * ∑' j, conj (hsel k (s j)) * ((‖ψ j z‖ ^ 2 : ℝ) : ℂ))) := by
    rw [← tsum_mul_left]
    simp_rw [← hL]
    refine tendsto_tsum_of_dominated_convergence (bound := fun j => 2 * M0 * (‖hsel k (s j)‖ * ‖ψ j z‖ ^ 2)) (hsum.mul_left _)
      (fun j => (hsel_kap_tendsto (s j)).mul_const _) (Eventually.of_forall fun n j => ?_)
    have e : ‖conj (hsel k (s j)) * ((‖ψ j z‖ ^ 2 : ℝ) : ℂ)‖ = ‖hsel k (s j)‖ * ‖ψ j z‖ ^ 2 := by
      rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [norm_mul, e]
    exact mul_le_mul_of_nonneg_right (hsel_kap_le (hb j).wave.half n) (by positivity)
  -- the right side
  set G : ℍ → ℂ := fun w => (k (uu z w) : ℂ) with hGdef
  obtain ⟨S, hS⟩ := exists_fin (isCompact_closedBall z (rad R))
  set V : ℍ → ℂ := fun w => ∑ g ∈ S, (chi g : ℂ) * G (g • w) with hV
  have hVc : Continuous V := continuous_finset_sum _ fun g _ =>
    continuous_const.mul ((hk.continuous_right z).comp (continuous_const_smul g))
  have hVf : ∀ w ∈ tile, fo G w = V w := fun w hw => fo_eq (hk.supp z) hS hw
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_tile z hz
  have hsm : ∀ᶠ n in atTop, tn n / 100 < δ ^ 2 := by
    have h := (tendsto_nhds_of_tendsto_nhdsWithin tendsto_tn).div_const 100
    rw [zero_div] at h
    exact h.eventually (gt_mem_nhds (by positivity))
  have hR : ∀ᶠ n in atTop, inner ℂ (u n) v = opk (kapF (tn n)) V z := by
    filter_upwards [hsm] with n hn
    have hnear : ∀ w : ℍ, kapF (tn n) (uu z w) ≠ 0 → w ∈ tile := fun w hw => by
      by_contra hcon
      refine hw (kapF_zero (tn_mem n).1 (hn.le.trans ?_))
      have h1 : ¬dist w z < δ := fun h => hcon (hball h)
      push Not at h1
      rw [dist_comm] at h1
      exact (pow_le_pow_left₀ hδ.le h1 2).trans (sq_dist_le_uu z w)
    have hU : ∀ w ∈ tile, fo (fun w => (kapF (tn n) (uu z w) : ℂ)) w = (kapF (tn n) (uu z w) : ℂ) := fun w hw => by
      rw [fo, tsum_eq_single 1 fun g hg => ?_]
      · rw [chi_one, one_smul]; simp
      · have h2 : kapF (tn n) (uu z (g • w : ℍ)) = 0 := by
          by_contra h3
          exact hg (eq_one_of_mem_tile hw (hnear _ h3))
        rw [h2]; simp
    have h4 : ∫ w in tile, V w * (kapF (tn n) (uu z w) : ℂ) = ∫ w : ℍ, V w * (kapF (tn n) (uu z w) : ℂ) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => by
        have : kapF (tn n) (uu z w) = 0 := by_contra fun h => hw (hnear w h)
        rw [this]; simp
    rw [inner_eq _ _ (hu n) hv, opk, ← h4]
    refine setIntegral_congr_fun measurableSet_tile fun w hw => ?_
    show fo G w * conj (fo (fun w => (kapF (tn n) (uu z w) : ℂ)) w) = _
    rw [hU w hw, hVf w hw, Complex.conj_ofReal]
  have hR2 : Tendsto (fun n => inner ℂ (u n) v) atTop (𝓝 (M0 * V z)) :=
    ((op_kap_tendsto hVc z).comp tendsto_tn).congr' (hR.mono fun n hn => hn.symm)
  have h := tendsto_nhds_unique hL2 hR2
  rw [hVf z hz]
  exact mul_left_cancel₀ (by exact_mod_cast M0_pos.ne') h

/-! ## The trace -/

theorem norm_wave (hb : IsWaveBasis b ψ s lam) (j : ℕ) :
    IntegrableOn (fun z : ℍ => ((‖ψ j z‖ ^ 2 : ℝ) : ℂ)) tile ∧ ∫ z in tile, ((‖ψ j z‖ ^ 2 : ℝ) : ℂ) = 1 := by
  have h1 : inner ℂ (b j) (b j) = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]; simp
  have e : ∀ z : ℍ, ((‖ψ j z‖ ^ 2 : ℝ) : ℂ) = ψ j z * conj (ψ j z) := fun z => by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [inner_eq _ _ (hb j).rep (hb j).rep] at h1
  simp_rw [e]
  refine ⟨?_, h1⟩
  by_contra hcon
  rw [integral_undef hcon] at h1
  exact zero_ne_one h1

/-- The folded kernel on the diagonal. -/
def Kd (k : ℝ → ℝ) (z : ℍ) : ℂ := ∑' g : W, (chi g : ℂ) * (k (uu z (g • z : ℍ)) : ℂ)

/-- **The trace of the kernel**: the sum over the waves is the integral of the folded kernel along the diagonal. -/
theorem pretrace (hb : IsWaveBasis b ψ s lam) {k : ℝ → ℝ} {R : ℝ} (hk : Prf k R) (hsum : Summable fun j => ‖hsel k (s j)‖) :
    IntegrableOn (Kd k) tile ∧ ∫ z in tile, Kd k z = ∑' j, conj (hsel k (s j)) := by
  set f : ℕ → ℍ → ℂ := fun j z => conj (hsel k (s j)) * ((‖ψ j z‖ ^ 2 : ℝ) : ℂ) with hf
  have hfi : ∀ j, Integrable (f j) ((volume : Measure ℍ).restrict tile) := fun j => (norm_wave hb j).1.const_mul _
  have hfn : ∀ j z, ‖f j z‖ = ‖hsel k (s j)‖ * ‖ψ j z‖ ^ 2 := fun j z => by
    rw [hf]; simp only
    rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hn : ∀ j, ∫ z in tile, ‖f j z‖ = ‖hsel k (s j)‖ := fun j => by
    simp_rw [hfn]
    rw [integral_const_mul]
    have h1 : ((∫ z in tile, ‖ψ j z‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [← integral_complex_ofReal]; exact (norm_wave hb j).2
    have h2 : (∫ z in tile, ‖ψ j z‖ ^ 2 : ℝ) = 1 := by exact_mod_cast h1
    rw [h2, mul_one]
  have hsum' : Summable fun j => ∫ z in tile, ‖f j z‖ := by simpa only [hn] using hsum
  have hfin : ∑' j, ∫⁻ z in tile, ‖f j z‖ₑ ≠ ⊤ := by
    have h1 : ∀ j, ∫⁻ z in tile, ‖f j z‖ₑ = ENNReal.ofReal ‖hsel k (s j)‖ := fun j => by
      rw [← hn j, ofReal_integral_norm_eq_lintegral_enorm (hfi j)]
    simp_rw [h1]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum]
    exact ENNReal.ofReal_ne_top
  have hm : ∀ j, AEMeasurable (fun z => ‖f j z‖ₑ) ((volume : Measure ℍ).restrict tile) := fun j => (hfi j).aestronglyMeasurable.enorm
  rw [← lintegral_tsum hm] at hfin
  have hae := ae_lt_top' (AEMeasurable.ennreal_tsum hm) hfin
  have heq : (fun z => ∑' j, f j z) =ᵐ[volume.restrict tile] Kd k := by
    filter_upwards [hae, ae_restrict_mem measurableSet_tile] with z h1 h2
    refine pretrace_point hb hk h2 ?_
    have h3 : Summable fun j => ‖f j z‖ := by
      have := ENNReal.summable_toReal h1.ne
      simpa using this
    simpa only [hfn] using h3
  have hint : Integrable (fun z => ∑' j, f j z) ((volume : Measure ℍ).restrict tile) := by
    refine ⟨?_, ?_⟩
    · have hms : ∀ j, StronglyMeasurable (f j) := fun j => by
        refine Continuous.stronglyMeasurable (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
        exact ((hb j).wave.continuous_upper.norm).pow 2
      exact (Measurable.tsum fun j => (hms j).measurable).aestronglyMeasurable
    · refine lt_of_le_of_lt (lintegral_mono fun z => ?_) hfin.lt_top
      exact enorm_tsum_le_tsum_enorm
  refine ⟨hint.congr heq, ?_⟩
  rw [← integral_congr_ae heq, ← (hasSum_integral_of_summable_integral_norm hfi hsum').tsum_eq]
  refine tsum_congr fun j => ?_
  rw [hf]; simp only
  rw [integral_const_mul, (norm_wave hb j).2, mul_one]

end RH.GravityLaw.ClassicalLimit
