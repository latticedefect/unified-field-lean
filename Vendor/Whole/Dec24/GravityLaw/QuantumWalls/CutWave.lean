import Vendor.Whole.Dec24.GravityLaw.QuantumWalls.WeakGreen
import Vendor.Whole.Dec24.GravityLaw.WaveBasis

/-!
# Hecke waves cut off in the cusps

`cw Y ψ = χ_Y ψ` with `χ_Y` a function of the exponents that is `0` where a sum `βᵢ + βⱼ` is below `1/Y` and `1` where all are above
`2/Y`. For a Hecke wave it is a cut function (`cut_cw`): the wave is zero on the walls because it is odd under the reflections. Its
Laplacian is odd under the relabellings (`hypLap_rel`), and on the tile it differs from that of the wave by two bounded terms that are zero at a given point
once `Y` is large (`hypLap_cw`, `exists_e_bound`, `e_eventually_zero`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.QuantumWalls

open MeasureTheory Set Filter UpperHalfPlane
open scoped Topology
open RH.GravityLaw.BianchiNine RH.BilliardBound
open RH.Paths.Scattering (hypLap)
open RH.GravityLaw.ManyPoints (lap1 C2 lap1_W hypLap_congr)
open Real (smoothTransition)
open scoped ComplexConjugate ContDiff

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} {Y : ℝ}

/-! ## 1. The cut-off -/

/-- `0` in the cusps, `1` in the thick part, a symmetric function of the exponents. -/
def chiY (Y : ℝ) (z : ℂ) : ℝ := ∏ k, smoothTransition (Y * (∑ i, bc i z - bc k z) - 1)

theorem chiY_smooth (Y : ℝ) : ContDiffOn ℝ 2 (chiY Y) upper := by
  unfold chiY
  refine contDiffOn_prod fun k _ => (Real.smoothTransition.contDiff (n := 2)).comp_contDiffOn ?_
  exact (contDiffOn_const.mul ((ContDiffOn.sum fun i _ => bc_smooth i).sub (bc_smooth k))).sub contDiffOn_const

theorem chiY_nonneg (Y : ℝ) (z : ℂ) : 0 ≤ chiY Y z := Finset.prod_nonneg fun _ _ => Real.smoothTransition.nonneg _

theorem chiY_le_one (Y : ℝ) (z : ℂ) : chiY Y z ≤ 1 :=
  Finset.prod_le_one (fun _ _ => Real.smoothTransition.nonneg _) fun _ _ => Real.smoothTransition.le_one _

theorem chiY_thin (hY : 0 < Y) {z : ℍ} (hz : ¬ Thick Y z) : chiY Y z = 0 := by
  have key : ∃ k, ∑ i, bc i z - bc k z < 1 / Y := by
    by_contra hc
    push Not at hc
    simp only [Fin.sum_univ_three, bc_coe] at hc
    exact hz ⟨by linarith [hc 2], by linarith [hc 0], by linarith [hc 1]⟩
  obtain ⟨k, hk⟩ := key
  refine Finset.prod_eq_zero (Finset.mem_univ k) (Real.smoothTransition.zero_of_nonpos ?_)
  rw [lt_div_iff₀ hY] at hk
  linarith

/-- An element of the relabelling group permutes the exponents. -/
theorem relabel_perm {g : Equiv.Perm ℍ} (hg : g ∈ relabelGroup) : ∃ σ : Equiv.Perm (Fin 3), ∀ (z : ℍ) i, betaOf 1 (g z) i = betaOf 1 z (σ i) := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨Equiv.swap 0 1, fun z i => congrFun (beta_halfRefl 1 z) i⟩
    · exact ⟨Equiv.swap 1 2, fun z i => congrFun (beta_unitRefl 1 z) i⟩
  | one => exact ⟨1, fun z i => rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨σ, h1⟩ := hx
    obtain ⟨τ, h2⟩ := hy
    exact ⟨τ * σ, fun z i => by rw [Equiv.Perm.mul_apply, h1, h2]; rfl⟩
  | inv x _ hx =>
    obtain ⟨σ, h1⟩ := hx
    refine ⟨σ⁻¹, fun z i => ?_⟩
    have h2 := h1 (x⁻¹ z) (σ⁻¹ i)
    rw [show x (x⁻¹ z) = z from x.apply_symm_apply z, show σ (σ⁻¹ i) = i from σ.apply_symm_apply i] at h2
    exact h2.symm

theorem chiY_rel (Y : ℝ) {g : W} (hg : (g : Equiv.Perm ℍ) ∈ relabelGroup) (z : ℍ) : chiY Y ((g • z : ℍ) : ℂ) = chiY Y z := by
  obtain ⟨σ, h⟩ := relabel_perm hg
  have h : ∀ i, bc i ((g • z : ℍ) : ℂ) = bc (σ i) z := fun i => by rw [bc_coe, bc_coe]; exact h z i
  unfold chiY
  simp only [h]
  rw [Equiv.sum_comp σ fun i => bc i (z : ℂ)]
  exact Equiv.prod_comp σ fun k => smoothTransition (Y * (∑ i, bc i (z : ℂ) - bc k z) - 1)

/-- The cut-off wave. -/
def cw (Y : ℝ) (ψ : ℂ → ℂ) (z : ℂ) : ℂ := (chiY Y z : ℂ) * ψ z

theorem zero_of_beta_zero {F : ℍ → ℂ} (hF : BilliardBound.Odd F) {z : ℍ} {i : Fin 3} (hz : betaOf 1 z i = 0) : F z = 0 := by
  have h0 : ∀ w : ℍ, betaOf 1 w 0 = 0 → F w = 0 := fun w hw => by
    obtain ⟨g, hg1, hg2⟩ := exists_W_J
    refine hF.zero_of_fixed hg1 ?_
    rw [hg2]
    rw [beta_zero, div_eq_zero_iff] at hw
    have hre := hw.resolve_right w.im_pos.ne'
    apply UpperHalfPlane.ext_re_im
    · rw [J_re, hre, neg_zero]
    · exact J_im w
  have h1 := h0 (relW (Equiv.swap 0 i) • z) (by rw [beta_relW, Equiv.swap_apply_left]; exact hz)
  rw [hF] at h1
  refine (mul_eq_zero.1 h1).resolve_left fun h2 => ?_
  have := norm_chi (relW (Equiv.swap 0 i))
  rw [h2, norm_zero] at this
  exact zero_ne_one this

/-- **An odd function is zero on the walls of the big table**: each is a mirror. -/
theorem bigWalls_of_odd (h : BilliardBound.Odd fun z : ℍ => ψ z) : BigWalls ψ := by
  intro z hz hw
  have key : ∃ i, betaOf 1 (⟨z, hz⟩ : ℍ) i = 0 := by
    obtain ⟨-, -, -, h1 | h1 | h1⟩ := hw
    · exact ⟨0, by rw [beta_zero]; show z.re / z.im = 0; rw [h1, zero_div]⟩
    · exact ⟨1, by rw [beta_one]; show (1 - z.re) / z.im = 0; rw [h1, sub_self, zero_div]⟩
    · exact ⟨2, by
        rw [beta_two]
        show (z.re ^ 2 - z.re + z.im ^ 2) / z.im = 0
        rw [show z.re ^ 2 - z.re + z.im ^ 2 = 0 by linarith, zero_div]⟩
  obtain ⟨i, hi⟩ := key
  exact zero_of_beta_zero h hi

theorem cut_cw (h : HeckeWave ψ s lam) (hY : 1 ≤ Y) : Cut Y (cw Y ψ) where
  one_le := hY
  smooth := (Complex.ofRealCLM.contDiff.comp_contDiffOn (chiY_smooth Y)).mul (by exact_mod_cast h.smooth 2)
  walls z hz hw := by
    show (chiY Y z : ℂ) * ψ z = 0
    rw [bigWalls_of_odd h.oddW z hz hw, mul_zero]
  thin z hz := by
    show (chiY Y z : ℂ) * ψ z = 0
    rw [chiY_thin (by linarith) hz, Complex.ofReal_zero, zero_mul]

theorem Cut.conj {Φ : ℂ → ℂ} (h : Cut Y Φ) : Cut Y fun z => conj (Φ z) where
  one_le := h.one_le
  smooth := Complex.conjCLE.contDiff.comp_contDiffOn h.smooth
  walls z hz hw := by show conj (Φ z) = 0; rw [h.walls z hz hw, map_zero]
  thin z hz := by show conj (Φ z) = 0; rw [h.thin z hz, map_zero]

/-- Odd under the relabellings, at every point. -/
def RelPt (F : ℍ → ℂ) : Prop := ∀ g : W, (g : Equiv.Perm ℍ) ∈ relabelGroup → ∀ z, F (g • z) = (chi g : ℂ) * F z

theorem relPt_cw (h : HeckeWave ψ s lam) (Y : ℝ) : RelPt fun z : ℍ => cw Y ψ z := fun g hg z => by
  show (chiY Y ((g • z : ℍ) : ℂ) : ℂ) * ψ ((g • z : ℍ) : ℂ) = _
  rw [chiY_rel Y hg, show ψ ((g • z : ℍ) : ℂ) = (chi g : ℂ) * ψ z from h.oddW g z]
  show _ = (chi g : ℂ) * ((chiY Y z : ℂ) * ψ z)
  ring

theorem RelPt.conj {F : ℍ → ℂ} (h : RelPt F) : RelPt fun z => conj (F z) := fun g hg z => by
  show conj (F (g • z)) = (chi g : ℂ) * conj (F z)
  rw [h g hg z, map_mul, Complex.conj_ofReal]

theorem WeakGrad.congr {u u' g g' k k' : ℍ → ℂ} (h : WeakGrad u g k) (h1 : u' =ᵐ[volume] u) (h2 : g' =ᵐ[volume] g)
    (h3 : k' =ᵐ[volume] k) : WeakGrad u' g' k' := fun A hA => by
  have e : ∀ {a b : ℍ → ℂ} (F : ℍ → ℂ), a =ᵐ[volume] b → ∫ z, a z * F z = ∫ z, b z * F z := fun F hab =>
    integral_congr_ae (hab.mono fun z hz => by simp only [hz])
  rw [e _ h1, e _ h2, e _ h3, e _ h1]
  exact h A hA

theorem RelOdd.congr {u u' : ℍ → ℂ} (h : RelOdd u) (e : u' =ᵐ[volume] u) : RelOdd u' := fun g hg => by
  have h1 := (measurePreserving_smul g (volume : Measure ℍ)).quasiMeasurePreserving.ae e
  filter_upwards [h1, e, h g hg] with z a b d
  rw [a, d, b]

/-! ## 2. The Laplacian is odd under the relabellings -/

theorem lap1_coe (Θ : ℂ → ℂ) (z : ℍ) : lap1 (fun w : ℍ => Θ w) z = hypLap Θ z :=
  hypLap_congr (fun w hw => by show Θ (ofComplex w) = Θ w; rw [ofComplex_apply_of_im_pos hw]) z

theorem hypLap_rel {Θ : ℂ → ℂ} (hΘ : ContDiffOn ℝ 2 Θ upper) (h : RelPt fun z : ℍ => Θ z) : RelPt fun z : ℍ => hypLap Θ z := by
  intro g hg z
  have hC : C2 fun w : ℍ => Θ w := hΘ.congr fun w hw => by rw [ofComplex_apply_of_im_pos hw]
  have h1 := lap1_W hC g z
  have h2 : (fun w : ℍ => Θ ((g • w : ℍ) : ℂ)) = fun w : ℍ => (fun u : ℂ => (chi g : ℂ) * Θ u) w := funext fun w => h g hg w
  rw [h2, lap1_coe Θ] at h1
  have h3 := (lap1_coe (fun u : ℂ => (chi g : ℂ) * Θ u) z).symm.trans h1
  rw [RH.GravityLaw.WaveBasis.hypLap_smul] at h3
  exact h3.symm

/-! ## 3. On the tile only one cusp is left -/

theorem tile_pairs {z : ℍ} (hz : z ∈ tile) : 1 ≤ betaOf 1 z 1 + betaOf 1 z 2 ∧ 1 ≤ betaOf 1 z 2 + betaOf 1 z 0 := by
  have hy := z.im_pos
  obtain ⟨h1, h2, h3⟩ := hz
  rw [Complex.normSq_apply] at h3
  simp only [coe_re, coe_im] at h3
  have h4 : z.im ≤ z.re ^ 2 + z.im ^ 2 := by nlinarith [sq_nonneg (z.im - 1), sq_nonneg z.re]
  rw [pair_one_two, pair_two_zero, le_div_iff₀ hy, le_div_iff₀ hy]
  constructor <;> nlinarith

/-- The cut-off in the height. -/
def kY (Y y : ℝ) : ℝ := smoothTransition (Y / y - 1)

theorem chiY_tile (hY : 2 ≤ Y) {z : ℍ} (hz : z ∈ tile) : chiY Y z = kY Y z.im := by
  obtain ⟨h1, h2⟩ := tile_pairs hz
  unfold chiY kY
  rw [Fin.prod_univ_three]
  simp only [Fin.sum_univ_three, bc_coe]
  rw [Real.smoothTransition.one_of_one_le (by nlinarith), Real.smoothTransition.one_of_one_le (by nlinarith), one_mul, one_mul]
  congr 1
  have := pair_zero_one z
  rw [show betaOf 1 z 0 + betaOf 1 z 1 + betaOf 1 z 2 - betaOf 1 z 2 = 1 / z.im by linarith]
  ring

theorem kY_deriv (Y : ℝ) {y : ℝ} (hy : 0 < y) : HasDerivAt (kY Y) (deriv smoothTransition (Y / y - 1) * (-Y / y ^ 2)) y := by
  have h1 : HasDerivAt (fun y : ℝ => Y / y - 1) (-Y / y ^ 2) y := by
    have := ((hasDerivAt_inv hy.ne').const_mul Y).sub_const 1
    simpa [div_eq_mul_inv, mul_comm] using this
  exact ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero).differentiableAt.hasDerivAt.comp y h1

theorem kY_deriv2 (Y : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y : ℝ => deriv smoothTransition (Y / y - 1) * (-Y / y ^ 2))
      (deriv (deriv smoothTransition) (Y / y - 1) * (Y / y ^ 2) ^ 2 + deriv smoothTransition (Y / y - 1) * (2 * Y / y ^ 3)) y := by
  have h1 : HasDerivAt (fun y : ℝ => Y / y - 1) (-Y / y ^ 2) y := by
    have := ((hasDerivAt_inv hy.ne').const_mul Y).sub_const 1
    simpa [div_eq_mul_inv, mul_comm] using this
  have hd : Differentiable ℝ (deriv smoothTransition) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 (Real.smoothTransition.contDiff (n := 2))).2.2.differentiable one_ne_zero
  have h2 := hd.differentiableAt.hasDerivAt.comp y h1
  have h3 : HasDerivAt (fun y : ℝ => -Y / y ^ 2) (2 * Y / y ^ 3) y := by
    have := ((hasDerivAt_pow 2 y).fun_inv (pow_ne_zero 2 hy.ne')).const_mul (-Y)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun u => by simp [div_eq_mul_inv])
    field_simp
    push_cast
    ring
  refine (h2.mul h3).congr_deriv ?_
  simp only [Function.comp_apply]
  field_simp

/-- The derivative is zero on an open set where the function is constant. -/
theorem deriv_zero_off {f : ℝ → ℝ} {c : ℝ} {U : Set ℝ} (hU : IsOpen U) (h : ∀ t ∈ U, f t = c) {t : ℝ} (ht : t ∈ U) : deriv f t = 0 := by
  have : f =ᶠ[𝓝 t] fun _ => c := by filter_upwards [hU.mem_nhds ht] with u hu using h u hu
  rw [this.deriv_eq]; simp

theorem st1_off {t : ℝ} (ht : t < 0 ∨ 1 < t) : deriv smoothTransition t = 0 := by
  rcases ht with h | h
  · exact deriv_zero_off isOpen_Iio (fun u hu => Real.smoothTransition.zero_of_nonpos (le_of_lt hu)) h
  · exact deriv_zero_off isOpen_Ioi (fun u hu => Real.smoothTransition.one_of_one_le (le_of_lt hu)) h

theorem st2_off {t : ℝ} (ht : t < 0 ∨ 1 < t) : deriv (deriv smoothTransition) t = 0 := by
  rcases ht with h | h
  · exact deriv_zero_off isOpen_Iio (fun u hu => st1_off (Or.inl hu)) h
  · exact deriv_zero_off isOpen_Ioi (fun u hu => st1_off (Or.inr hu)) h

theorem exists_st_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |deriv smoothTransition t| ≤ C ∧ |deriv (deriv smoothTransition) t| ≤ C := by
  have h2 : ContDiff ℝ 1 (deriv smoothTransition) :=
    ((contDiff_succ_iff_deriv (n := 1)).1 (Real.smoothTransition.contDiff (n := 2))).2.2
  have c1 : Continuous (deriv smoothTransition) := h2.continuous
  have c2 : Continuous (deriv (deriv smoothTransition)) := h2.continuous_deriv le_rfl
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn c1.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn c2.continuousOn
  refine ⟨max |A| |B|, (abs_nonneg A).trans (le_max_left _ _), fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact ⟨(hA t ht).trans ((le_abs_self A).trans (le_max_left _ _)), (hB t ht).trans ((le_abs_self B).trans (le_max_right _ _))⟩
  · have h0 : t < 0 ∨ 1 < t := by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht; exact ht
    rw [st1_off h0, st2_off h0, abs_zero]
    exact ⟨(abs_nonneg A).trans (le_max_left _ _), (abs_nonneg A).trans (le_max_left _ _)⟩

/-- The two terms by which the Laplacian of the cut-off wave differs from the cut-off of its Laplacian. -/
def e1 (Y y : ℝ) : ℝ := deriv (deriv smoothTransition) (Y / y - 1) * (Y / y) ^ 2 + deriv smoothTransition (Y / y - 1) * (2 * (Y / y))
def e2 (Y y : ℝ) : ℝ := -(2 * deriv smoothTransition (Y / y - 1) * (Y / y))

theorem exists_e_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ Y y : ℝ, |e1 Y y| ≤ C ∧ |e2 Y y| ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_st_bound
  refine ⟨8 * C, by positivity, fun Y y => ?_⟩
  set t := Y / y - 1 with ht
  have hτ : Y / y = t + 1 := by rw [ht]; ring
  unfold e1 e2
  rw [← ht, hτ]
  by_cases h0 : t < 0 ∨ 1 < t
  · rw [st1_off h0, st2_off h0]; simp; exact hC
  · push Not at h0
    obtain ⟨h1, h2⟩ := h t
    have a1 : |t + 1| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have a2 : |(t + 1) ^ 2| ≤ 4 := by rw [abs_pow]; nlinarith [abs_nonneg (t + 1)]
    constructor
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_two]
      nlinarith [mul_le_mul h2 a2 (abs_nonneg _) hC, mul_le_mul h1 a1 (abs_nonneg _) hC]
    · rw [abs_neg, abs_mul, abs_mul, abs_two]
      nlinarith [mul_le_mul h1 a1 (abs_nonneg _) hC]

theorem e_eventually_zero {y : ℝ} (hy : 0 < y) : ∀ᶠ n : ℕ in atTop, kY n y = 1 ∧ e1 n y = 0 ∧ e2 n y = 0 := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) / y - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_div_const hy)
  filter_upwards [h1.eventually_gt_atTop 1] with n hn
  refine ⟨Real.smoothTransition.one_of_one_le hn.le, ?_, ?_⟩
  · unfold e1; rw [st1_off (Or.inr hn), st2_off (Or.inr hn)]; ring
  · unfold e2; rw [st1_off (Or.inr hn)]; ring

/-- **The Laplacian of the cut-off wave on the tile.** -/
theorem hypLap_cw (h : HeckeWave ψ s lam) (hY : 2 ≤ Y) {z : ℍ} (hz : z ∈ tile) : hypLap (cw Y ψ) z =
    (kY Y z.im : ℂ) * hypLap ψ z - ((e1 Y z.im : ℝ) : ℂ) * ψ z - ((e2 Y z.im : ℝ) : ℂ) * ((z.im : ℂ) * py ψ (z.re, z.im)) := by
  have hy := z.im_pos
  have h2 : ContDiffOn ℝ 2 ψ upper := by exact_mod_cast h.smooth 2
  have h1 : ContDiffOn ℝ 1 ψ upper := by exact_mod_cast h.smooth 1
  -- near `z` the cut-off depends on the height only
  have hnear : cw Y ψ =ᶠ[𝓝 (z : ℂ)] fun w => (kY Y w.im : ℂ) * ψ w := by
    have ho : ((↑) '' tile : Set ℂ) ∈ 𝓝 (z : ℂ) := (isOpenEmbedding_coe.isOpenMap _ isOpen_tile).mem_nhds (mem_image_of_mem _ hz)
    filter_upwards [ho] with u hu
    obtain ⟨u', hu', rfl⟩ := hu
    show (chiY Y u' : ℂ) * ψ u' = _
    rw [chiY_tile hY hu']; rfl
  have hc : ∀ x y : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I).im = y := fun x y => by simp
  have ct : ContinuousAt (fun p : ℝ × ℝ => ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (z.re, z.im) := by fun_prop
  have hzc : ((z.re : ℂ) + (z.im : ℂ) * Complex.I) = (z : ℂ) := Complex.re_add_im (z : ℂ)
  have hp : ∀ᶠ p : ℝ × ℝ in 𝓝 (z.re, z.im), cw Y ψ (p.1 + p.2 * Complex.I) = (kY Y p.2 : ℂ) * ψ (p.1 + p.2 * Complex.I) := by
    have := ct.tendsto
    simp only [hzc] at this
    filter_upwards [this.eventually hnear] with p hp
    rw [hp, hc]
  have hpos : ∀ᶠ p : ℝ × ℝ in 𝓝 (z.re, z.im), 0 < p.2 := continuousAt_snd.eventually (lt_mem_nhds hy)
  -- the derivatives in `x`
  have ex : ∀ᶠ p : ℝ × ℝ in 𝓝 (z.re, z.im), px (cw Y ψ) p = (kY Y p.2 : ℂ) * px ψ p := by
    filter_upwards [hp.eventually_nhds, hpos] with p h3 h4
    have h5 : (fun x : ℝ => cw Y ψ (x + p.2 * Complex.I)) =ᶠ[𝓝 p.1] fun x : ℝ => (kY Y p.2 : ℂ) * ψ (x + p.2 * Complex.I) :=
      (Continuous.prodMk_left p.2).continuousAt.eventually h3
    rw [px, h5.deriv_eq, px]
    exact ((fderiv_x h1 h4 p.1).const_mul _).deriv.trans (by rw [(fderiv_x h1 h4 p.1).deriv])
  have exx : pxx (cw Y ψ) (z.re, z.im) = (kY Y z.im : ℂ) * pxx ψ (z.re, z.im) := by
    have h5 : (fun x : ℝ => px (cw Y ψ) (x, z.im)) =ᶠ[𝓝 z.re] fun x : ℝ => (kY Y z.im : ℂ) * px ψ (x, z.im) :=
      (Continuous.prodMk_left z.im).continuousAt.eventually ex
    rw [pxx, h5.deriv_eq]
    exact ((hasDerivAt_pxx h2 hy z.re).const_mul _).deriv
  -- the derivatives in `y`
  have dk : ∀ {y : ℝ}, 0 < y → HasDerivAt (fun y : ℝ => (kY Y y : ℂ)) ((deriv smoothTransition (Y / y - 1) * (-Y / y ^ 2) : ℝ) : ℂ) y :=
    fun hy => (kY_deriv Y hy).ofReal_comp
  have ey : ∀ᶠ p : ℝ × ℝ in 𝓝 (z.re, z.im), py (cw Y ψ) p =
      ((deriv smoothTransition (Y / p.2 - 1) * (-Y / p.2 ^ 2) : ℝ) : ℂ) * ψ (p.1 + p.2 * Complex.I) + (kY Y p.2 : ℂ) * py ψ p := by
    filter_upwards [hp.eventually_nhds, hpos] with p h3 h4
    have h5 : (fun y : ℝ => cw Y ψ (p.1 + y * Complex.I)) =ᶠ[𝓝 p.2] fun y : ℝ => (kY Y y : ℂ) * ψ (p.1 + y * Complex.I) :=
      (Continuous.prodMk_right p.1).continuousAt.eventually h3
    rw [py, h5.deriv_eq]
    exact ((dk h4).mul (hasDerivAt_py h1 h4 p.1)).deriv
  have eyy : pyy (cw Y ψ) (z.re, z.im) =
      ((deriv (deriv smoothTransition) (Y / z.im - 1) * (Y / z.im ^ 2) ^ 2 +
        deriv smoothTransition (Y / z.im - 1) * (2 * Y / z.im ^ 3) : ℝ) : ℂ) * ψ z +
      2 * ((deriv smoothTransition (Y / z.im - 1) * (-Y / z.im ^ 2) : ℝ) : ℂ) * py ψ (z.re, z.im) +
      (kY Y z.im : ℂ) * pyy ψ (z.re, z.im) := by
    have h5 : (fun y : ℝ => py (cw Y ψ) (z.re, y)) =ᶠ[𝓝 z.im] fun y : ℝ =>
        ((deriv smoothTransition (Y / y - 1) * (-Y / y ^ 2) : ℝ) : ℂ) * ψ (z.re + y * Complex.I) + (kY Y y : ℂ) * py ψ (z.re, y) :=
      (Continuous.prodMk_right z.re).continuousAt.eventually ey
    rw [pyy, h5.deriv_eq]
    have h6 := (((kY_deriv2 Y hy).ofReal_comp).mul (hasDerivAt_py h1 hy z.re)).add ((dk hy).mul (hasDerivAt_pyy h2 hy z.re))
    refine h6.deriv.trans ?_
    rw [hzc]
    ring
  have l1 := hypLap_eq (cw Y ψ) (z.re, z.im)
  have l2 := hypLap_eq ψ (z.re, z.im)
  rw [BilliardBound.coe_eq] at l1 l2
  rw [l1, l2, exx, eyy]
  unfold e1 e2
  push_cast
  have hne : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
  field_simp
  ring

end RH.GravityLaw.QuantumWalls
