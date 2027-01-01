import Vendor.Whole.Dec31.DeepLine.Perron
import Vendor.Whole.Dec26.PrimesInAP.DirichletRiesz

/-!
# DeepLine.QuarterEdges: the rectangle `[¼, c] × [−T, T]` for the kernel `Φ(s) u^s/s`

For an entire `g` with `g(1) ≠ 0` whose zeros with `Re > 0` all lie on `Re s = ½`, and `Φ = e/(s − 1) − g′/g`:
* **`q_rect`**: `Rectangle.residues` on `[¼, c] × [−T, T]` at a height where `g(σ ± iT) ≠ 0`: the residue at `1` is `e u`,
  at a zero `ρ` of order `m` it is `−m u^ρ/ρ` (the templates `RH.NFExplicit.riesz_rect`, `RH.PrimesInAP.chi_rect`);
* **`q_right_edge`**: the right edge is `perronInt a u c T` when `L(a, s) = Φ(s)` on `Re s > 1`;
* **`q_horizontal`**: `‖H₋ − H₊‖ ≤ B c u^c/T` where `‖Φ(σ ± iT)‖ ≤ B`;
* **`q_left_edge`**: `‖V_¼‖ ≤ B u^{1/4} arsinh(4T)` where `‖Φ(¼ + it)‖ ≤ B` on `|t| ≤ T`
  (`∫_{−T}^{T} dt/|¼ + it| = 2 arsinh(4T)`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.DeepLine.QE

open Complex MeasureTheory Filter Topology Set RH.NFExplicit
open OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle (boundaryIntegral closedRect innerRect residues
  verticalEdge horizontalEdge xy)

/-- `u^s/s`. -/
def pk (u : ℝ) (s : ℂ) : ℂ := (u : ℂ) ^ s / s

/-- The kernel `(e/(s − 1) − g′/g(s)) u^s/s`. -/
def qKernel (g : ℂ → ℂ) (e : ℂ) (u : ℝ) (s : ℂ) : ℂ := (e / (s - 1) - logDeriv g s) * pk u s

theorem norm_pk {u : ℝ} (hu : 0 < u) (s : ℂ) : ‖pk u s‖ = u ^ s.re / ‖s‖ := by
  rw [pk, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu]

theorem differentiableAt_pk {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : s ≠ 0) : DifferentiableAt ℂ (pk u) s :=
  (DifferentiableAt.const_cpow differentiableAt_id (Or.inl (ofReal_ne_zero.mpr hu.ne'))).div differentiableAt_id hs

theorem continuousAt_logDeriv_of {g : ℂ → ℂ} (hg : EntireOne g) {z : ℂ} (hz : g z ≠ 0) :
    ContinuousAt (logDeriv g) z := by
  unfold logDeriv
  exact ((hg.1.analyticAt z).deriv.continuousAt).div (hg.1.continuous.continuousAt) hz

theorem differentiableAt_logDeriv_of {g : ℂ → ℂ} (hg : EntireOne g) {z : ℂ} (hz : g z ≠ 0) :
    DifferentiableAt ℂ (logDeriv g) z := by
  unfold logDeriv
  exact ((hg.1.analyticAt z).deriv.differentiableAt).div (hg.1 z) hz

theorem qKernel_residue_one {g : ℂ → ℂ} (hg : EntireOne g) (e : ℂ) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun z => qKernel g e u z * (z - 1)) (𝓝[≠] 1) (𝓝 (e * u)) := by
  have hc : ContinuousAt (fun z => (e - (z - 1) * logDeriv g z) * pk u z) 1 :=
    (continuousAt_const.sub ((continuousAt_id.sub continuousAt_const).mul
      (continuousAt_logDeriv_of hg hg.2))).mul (differentiableAt_pk hu one_ne_zero).continuousAt
  have ht := hc.tendsto
  simp only [sub_self, zero_mul, sub_zero, pk, cpow_one, div_one] at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  simp only [qKernel, pk]
  field_simp

theorem qKernel_residue_zero {g : ℂ → ℂ} (hg : EntireOne g) (e : ℂ) {u : ℝ} (hu : 0 < u)
    {ρ : ℂ} (hρ1 : ρ ≠ 1) (hρ0 : ρ ≠ 0) :
    Tendsto (fun z => qKernel g e u z * (z - ρ)) (𝓝[≠] ρ)
      (𝓝 (-(analyticOrderNatAt g ρ : ℂ) * pk u ρ)) := by
  have hord : meromorphicOrderAt g ρ = ((analyticOrderNatAt g ρ : ℤ) : WithTop ℤ) := by
    rw [(hg.1.analyticAt ρ).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt
      (RH.PrimesInAP.order_ne_top_of hg ρ)]
    rfl
  have hL := RH.DensityFunctional.tendsto_sub_mul_logDeriv_of_order (hg.1.analyticAt ρ).meromorphicAt hord
  have hq : ContinuousAt (fun z => e * (z - ρ) / (z - 1)) ρ :=
    (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
      (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hρ1)
  have hq' := hq.tendsto
  simp only [sub_self, mul_zero, zero_div] at hq'
  have hk : ContinuousAt (pk u) ρ := (differentiableAt_pk hu hρ0).continuousAt
  have hlim := ((hq'.mono_left nhdsWithin_le_nhds).sub hL).mul (hk.tendsto.mono_left nhdsWithin_le_nhds)
  have hv : (0 - ((analyticOrderNatAt g ρ : ℤ) : ℂ)) * pk u ρ =
      -(analyticOrderNatAt g ρ : ℂ) * pk u ρ := by push_cast; ring
  rw [hv] at hlim
  refine hlim.congr' (Eventually.of_forall fun z => ?_)
  simp only [qKernel]
  ring

/-- **The rectangle `[¼, c] × [−T, T]`**: `e u` minus the zeros of the box. -/
theorem q_rect {g : ℂ → ℂ} (hg : EntireOne g) (hz : ∀ z, g z = 0 → 0 < z.re → z.re = 1 / 2) (e : ℂ)
    {u c T : ℝ} (hu : 0 < u) (hc : 1 < c) (hT : 0 < T)
    (hgood : ∀ σ : ℝ, 1 / 4 ≤ σ → σ ≤ c → g (σ + T * I) ≠ 0 ∧ g (σ - T * I) ≠ 0) :
    boundaryIntegral (qKernel g e u) (1 / 4) c (-T) T =
      e * u - ∑ ρ ∈ (zerosBox_finite_of g hg T).toFinset, (analyticOrderNatAt g ρ : ℂ) * pk u ρ := by
  set Zs := (zerosBox_finite_of g hg T).toFinset with hZs
  have h1Z : (1 : ℂ) ∉ Zs := fun h => by
    rw [hZs, Set.Finite.mem_toFinset] at h
    exact absurd h.2.2.1 (by simp)
  have hZprops : ∀ ρ ∈ Zs, g ρ = 0 ∧ ρ.re = 1 / 2 ∧ -T < ρ.im ∧ ρ.im < T := by
    intro ρ hρ
    rw [hZs, Set.Finite.mem_toFinset] at hρ
    obtain ⟨hz0, h0, -, him⟩ := hρ
    have hre := hz ρ hz0 h0
    refine ⟨hz0, hre, lt_of_le_of_ne (neg_le_of_abs_le him) fun he => ?_,
      lt_of_le_of_ne (le_of_abs_le him) fun he => ?_⟩
    · have e' : ρ = ((1 / 2 : ℝ) : ℂ) - T * I := by
        apply Complex.ext <;> simp [hre, ← he]
      rw [e'] at hz0
      exact (hgood (1 / 2) (by norm_num) (by linarith)).2 hz0
    · have e' : ρ = ((1 / 2 : ℝ) : ℂ) + T * I := by
        apply Complex.ext <;> simp [hre, he]
      rw [e'] at hz0
      exact (hgood (1 / 2) (by norm_num) (by linarith)).1 hz0
  set r : ℂ → ℂ := fun p => if p = 1 then e * u else -(analyticOrderNatAt g p : ℂ) * pk u p with hr
  have hres := residues (f := qKernel g e u) (s := insert 1 Zs) (r := r) (a := 1 / 4) (b := c) (c := -T) (d := T)
    (fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hp
      · simp only [innerRect, mem_reProdIm, Complex.one_re, Complex.one_im, mem_Ioo]
        exact ⟨⟨by norm_num, hc⟩, ⟨by linarith, hT⟩⟩
      · obtain ⟨_, hre, h3, h4⟩ := hZprops p hp
        simp only [innerRect, mem_reProdIm, mem_Ioo, hre]
        exact ⟨⟨by norm_num, by linarith⟩, ⟨h3, h4⟩⟩)
    (by
      intro z hz'
      have hzrect := hz'.1
      have hznot : z ∉ insert (1 : ℂ) Zs := hz'.2
      have hz1 : z ≠ 1 := fun h => hznot (h ▸ Finset.mem_insert_self _ _)
      have hzZ : z ∉ Zs := fun h => hznot (Finset.mem_insert_of_mem h)
      obtain ⟨hre, him⟩ := mem_reProdIm.mp hzrect
      rw [Set.uIcc_of_le (by linarith)] at hre
      rw [Set.uIcc_of_le (by linarith)] at him
      have hre0 : 0 < z.re := by linarith [hre.1]
      have hz0 : z ≠ 0 := fun h => by rw [h] at hre0; simp at hre0
      have hgz : g z ≠ 0 := by
        intro h0
        have hhalf := hz z h0 hre0
        refine hzZ ?_
        rw [hZs, Set.Finite.mem_toFinset]
        exact ⟨h0, by rw [hhalf]; norm_num, by rw [hhalf]; norm_num, abs_le.mpr ⟨him.1, him.2⟩⟩
      have hd1 : DifferentiableAt ℂ (fun w : ℂ => e / (w - 1)) z :=
        (differentiableAt_const _).div (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hz1)
      have hd2 := differentiableAt_logDeriv_of hg hgz
      have hd3 := differentiableAt_pk hu hz0
      exact ((hd1.sub hd2).mul hd3).differentiableWithinAt)
    (by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · simp only [hr, if_pos rfl]; exact qKernel_residue_one hg e hu
      · have hp1 : p ≠ 1 := fun h => h1Z (h ▸ hp)
        obtain ⟨_, hre, _, _⟩ := hZprops p hp
        have hp0 : p ≠ 0 := fun h => by rw [h] at hre; norm_num at hre
        simp only [hr, if_neg hp1]
        exact qKernel_residue_zero hg e hu hp1 hp0)
  rw [hres, Finset.sum_insert h1Z]
  simp only [hr, if_pos rfl]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp1 : p ≠ 1 := fun h => h1Z (h ▸ hp)
  simp [hp1]

/-- **The right edge is the Perron integral.** -/
theorem q_right_edge {g : ℂ → ℂ} (e : ℂ) (a : ℕ → ℂ) {c : ℝ} (hc : 1 < c)
    (ha : ∀ s : ℂ, 1 < s.re → LSeries a s = e / (s - 1) - logDeriv g s) (u T : ℝ) :
    verticalEdge (qKernel g e u) c (-T) T = perronInt a u c T := by
  rw [verticalEdge, perronInt]
  have : (∫ t in (-T)..T, qKernel g e u (xy c t)) = ∫ t in (-T)..T,
      LSeries a (c + t * I) * (u : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hre : 1 < ((c : ℂ) + t * I).re := by simpa using hc
    simp only [qKernel, xy, pk]
    rw [← ha _ hre]
    ring
  rw [this]
  ring

/-- `‖pk u (σ ± iT)‖ ≤ u^c/T` on a horizontal edge, `u ≥ 1`, `σ ≤ c`. -/
theorem norm_pk_horizontal {u c T σ y : ℝ} (hu : 1 ≤ u) (hT : 0 < T) (hσ : σ ≤ c) (hy : |y| = T) :
    ‖pk u (xy σ y)‖ ≤ u ^ c / T := by
  rw [norm_pk (by linarith)]
  simp only [xy, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  have hs : T ≤ ‖(σ : ℂ) + y * I‖ := by
    have := Complex.abs_im_le_norm ((σ : ℂ) + y * I)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_add] at this
    rw [add_zero, hy] at this
    exact this
  have hu0 : 0 < u := by linarith
  calc u ^ σ / ‖(σ : ℂ) + y * I‖ ≤ u ^ c / ‖(σ : ℂ) + y * I‖ :=
        div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hu hσ) (norm_nonneg _)
    _ ≤ u ^ c / T := div_le_div_of_nonneg_left (by positivity) hT hs

/-- **The horizontal edges**: `‖H₋ − H₊‖ ≤ B c u^c/T` where `‖Φ(σ ± iT)‖ ≤ B` on `¼ ≤ σ ≤ c`. -/
theorem q_horizontal (g : ℂ → ℂ) (e : ℂ) {u c T B : ℝ} (hu : 1 ≤ u) (hc : 1 ≤ c) (hT : 0 < T)
    (hb : ∀ σ : ℝ, 1 / 4 ≤ σ → σ ≤ c →
      ‖e / ((σ + T * I) - 1) - logDeriv g (σ + T * I)‖ ≤ B ∧ ‖e / ((σ - T * I) - 1) - logDeriv g (σ - T * I)‖ ≤ B) :
    ‖horizontalEdge (qKernel g e u) (-T) (1 / 4) c - horizontalEdge (qKernel g e u) T (1 / 4) c‖ ≤
      B * c * u ^ c / T := by
  have hB : 0 ≤ B := le_trans (norm_nonneg _) (hb 1 (by norm_num) hc).1
  set W : ℝ := B * (u ^ c / T) with hW
  have hone : ∀ y : ℝ, |y| = T → (∀ σ : ℝ, 1 / 4 ≤ σ → σ ≤ c →
      ‖e / (xy σ y - 1) - logDeriv g (xy σ y)‖ ≤ B) →
      ‖horizontalEdge (qKernel g e u) y (1 / 4) c‖ ≤ W * c / (2 * Real.pi) := by
    intro y hy hby
    have hbound : ∀ σ ∈ Set.uIoc (1 / 4 : ℝ) c, ‖qKernel g e u (xy σ y)‖ ≤ W := by
      intro σ hσ
      rw [Set.uIoc_of_le (by linarith)] at hσ
      rw [qKernel, norm_mul, hW]
      exact mul_le_mul (hby σ (by linarith [hσ.1]) hσ.2) (norm_pk_horizontal hu hT hσ.2 hy)
        (norm_nonneg _) hB
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    have hW0 : 0 ≤ W := by positivity
    rw [horizontalEdge, norm_div, norm_two_pi_I]
    refine div_le_div_of_nonneg_right (hint.trans ?_) (by positivity)
    rw [abs_of_pos (by linarith : (0 : ℝ) < c - 1 / 4)]
    nlinarith
  have hm := hone (-T) (by rw [abs_neg, abs_of_pos hT]) fun σ h1 h2 => by
    have e' : xy σ (-T) = (σ : ℂ) - T * I := by simp [xy]; ring
    rw [e']; exact (hb σ h1 h2).2
  have hp := hone T (abs_of_pos hT) fun σ h1 h2 => by
    have e' : xy σ T = (σ : ℂ) + T * I := rfl
    rw [e']; exact (hb σ h1 h2).1
  have hpi : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hWc : 0 ≤ W * c := by positivity
  calc _ ≤ ‖horizontalEdge (qKernel g e u) (-T) (1 / 4) c‖ + ‖horizontalEdge (qKernel g e u) T (1 / 4) c‖ :=
        norm_sub_le _ _
    _ ≤ W * c / (2 * Real.pi) + W * c / (2 * Real.pi) := add_le_add hm hp
    _ = W * c / Real.pi := by field_simp; ring
    _ ≤ W * c := div_le_self hWc (by linarith [Real.pi_gt_three])
    _ = B * c * u ^ c / T := by rw [hW]; ring

/-! ### The left edge -/

theorem sqrt_sixteen (t : ℝ) : √(1 + (4 * t) ^ 2) = 4 * √(1 / 16 + t ^ 2) := by
  rw [show 1 + (4 * t) ^ 2 = 16 * (1 / 16 + t ^ 2) by ring, Real.sqrt_mul (by norm_num),
    show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem continuous_inv_sqrt : Continuous fun t : ℝ => (√(1 / 16 + t ^ 2))⁻¹ :=
  (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).inv₀ fun t =>
    (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg t] : (0 : ℝ) < 1 / 16 + t ^ 2)).ne'

/-- `∫_{−T}^{T} dt/√(1/16 + t²) = 2 arsinh(4T)`. -/
theorem integral_inv_sqrt (T : ℝ) : ∫ t in (-T)..T, (√(1 / 16 + t ^ 2))⁻¹ = 2 * Real.arsinh (4 * T) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t => Real.arsinh (4 * t)) ((√(1 / 16 + t ^ 2))⁻¹) t := by
    intro t
    have h : HasDerivAt (fun t => Real.arsinh (4 * t)) ((√(1 + (4 * t) ^ 2))⁻¹ * (4 * 1)) t :=
      (Real.hasDerivAt_arsinh (4 * t)).comp t ((hasDerivAt_id t).const_mul 4)
    have hpos : 0 < √(1 / 16 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    refine h.congr_deriv ?_
    rw [sqrt_sixteen]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (continuous_inv_sqrt.intervalIntegrable _ _)]
  rw [show 4 * -T = -(4 * T) by ring, Real.arsinh_neg]
  ring

theorem arsinh_le_log {x : ℝ} (hx : 0 ≤ x) : Real.arsinh x ≤ Real.log (2 * x + 1) := by
  rw [Real.arsinh]
  have hs : √(1 + x ^ 2) ≤ 1 + x := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hpos : 0 < x + √(1 + x ^ 2) := by
    have := Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + x ^ 2); linarith
  exact Real.log_le_log hpos (by linarith)

/-- **The left edge**: `‖V_¼‖ ≤ B u^{1/4} arsinh(4T)` where `‖Φ(¼ + it)‖ ≤ B` on `|t| ≤ T`. -/
theorem q_left_edge (g : ℂ → ℂ) (e : ℂ) {u T B : ℝ} (hu : 0 < u) (hT : 0 ≤ T)
    (hb : ∀ t : ℝ, |t| ≤ T →
      ‖e / (((1 / 4 : ℝ) : ℂ) + t * I - 1) - logDeriv g (((1 / 4 : ℝ) : ℂ) + t * I)‖ ≤ B) :
    ‖verticalEdge (qKernel g e u) (1 / 4) (-T) T‖ ≤ B * u ^ (1 / 4 : ℝ) * Real.arsinh (4 * T) := by
  have hB : 0 ≤ B := le_trans (norm_nonneg _) (hb 0 (by simpa using hT))
  have hpt : ∀ t ∈ Set.Ioc (-T) T, ‖qKernel g e u (xy (1 / 4) t)‖ ≤
      B * u ^ (1 / 4 : ℝ) * (√(1 / 16 + t ^ 2))⁻¹ := by
    intro t ht
    have hta : |t| ≤ T := abs_le.mpr ⟨ht.1.le, ht.2⟩
    rw [qKernel, norm_mul, norm_pk hu]
    have hre : (xy (1 / 4) t).re = 1 / 4 := by simp [xy]
    have hn : ‖xy (1 / 4) t‖ = √(1 / 16 + t ^ 2) := by
      rw [xy, Complex.norm_add_mul_I]; norm_num
    rw [hre, hn]
    calc _ ≤ B * (u ^ (1 / 4 : ℝ) / √(1 / 16 + t ^ 2)) :=
          mul_le_mul_of_nonneg_right (hb t hta) (by positivity)
      _ = _ := by ring
  have hint := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -T ≤ T)
    (Eventually.of_forall hpt) ((continuous_const (y := B * u ^ (1 / 4 : ℝ)).mul continuous_inv_sqrt).intervalIntegrable (μ := volume) _ _)
  rw [intervalIntegral.integral_const_mul, integral_inv_sqrt] at hint
  have ha0 : 0 ≤ Real.arsinh (4 * T) := Real.arsinh_nonneg_iff.mpr (by linarith)
  rw [verticalEdge, norm_div, norm_two_pi_complex, div_le_iff₀ Real.two_pi_pos]
  refine hint.trans ?_
  have : 0 ≤ B * u ^ (1 / 4 : ℝ) * Real.arsinh (4 * T) := by positivity
  nlinarith [Real.pi_gt_three]

/-! ### The zeros between two heights -/

/-- Zeros with `T < |γ| ≤ T + 1` are counted by the two unit windows at `±(T + ½)`. -/
theorem strip_count (g : ℂ → ℂ) (hg : EntireOne g) (T : ℝ) (F : Finset ℂ)
    (hF : ∀ ρ ∈ F, g ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im| ∧ |ρ.im| ≤ T + 1) :
    ∑ ρ ∈ F, (analyticOrderNatAt g ρ : ℝ) ≤ countNear g (T + 1 / 2) + countNear g (-(T + 1 / 2)) := by
  rw [← Finset.sum_filter_add_sum_filter_not F (fun ρ => 0 ≤ ρ.im)]
  refine add_le_add ?_ ?_
  · rw [countNear_eq_of g hg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    obtain ⟨hρF, him⟩ := hρ
    obtain ⟨h0, hre0, hre1, a, b⟩ := hF ρ hρF
    rw [abs_of_nonneg him] at a b
    rw [Set.Finite.mem_toFinset]
    refine ⟨h0, hre0, hre1, ?_⟩
    rw [abs_le]; constructor <;> linarith
  · rw [countNear_eq_of g hg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    obtain ⟨hρF, him⟩ := hρ
    obtain ⟨h0, hre0, hre1, a, b⟩ := hF ρ hρF
    rw [abs_of_neg (not_le.mp him)] at a b
    rw [Set.Finite.mem_toFinset]
    refine ⟨h0, hre0, hre1, ?_⟩
    rw [abs_le]; constructor <;> linarith

/-- The box sum at `T'` minus the box sum at `T`, `T ≤ T' ≤ T + 1`, zeros on `Re = ½`:
`≤ (countNear(T + ½) + countNear(−(T + ½))) √u/T`. -/
theorem box_diff (g : ℂ → ℂ) (hg : EntireOne g) (hz : ∀ z, g z = 0 → 0 < z.re → z.re = 1 / 2)
    {u T T' : ℝ} (hu : 0 < u) (hT : 0 < T) (hTT : T ≤ T') (hT' : T' ≤ T + 1) :
    ‖∑ ρ ∈ (zerosBox_finite_of g hg T').toFinset, (analyticOrderNatAt g ρ : ℂ) * pk u ρ -
      ∑ ρ ∈ (zerosBox_finite_of g hg T).toFinset, (analyticOrderNatAt g ρ : ℂ) * pk u ρ‖ ≤
      (countNear g (T + 1 / 2) + countNear g (-(T + 1 / 2))) * (Real.sqrt u / T) := by
  set A := (zerosBox_finite_of g hg T').toFinset
  set B := (zerosBox_finite_of g hg T).toFinset
  have hBA : B ⊆ A := by
    intro ρ hρ
    simp only [B, A, Set.Finite.mem_toFinset] at hρ ⊢
    exact ⟨hρ.1, hρ.2.1, hρ.2.2.1, hρ.2.2.2.trans hTT⟩
  rw [← Finset.sum_sdiff hBA, add_sub_cancel_right]
  have hF : ∀ ρ ∈ A \ B, g ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im| ∧ |ρ.im| ≤ T + 1 := by
    intro ρ hρ
    rw [Finset.mem_sdiff] at hρ
    obtain ⟨h1, h2⟩ := hρ
    simp only [B, A, Set.Finite.mem_toFinset] at h1 h2
    obtain ⟨a, b, c, d⟩ := h1
    exact ⟨a, b, c, lt_of_not_ge fun h => h2 ⟨a, b, c, h⟩, d.trans hT'⟩
  refine (norm_sum_le _ _).trans ?_
  calc ∑ ρ ∈ A \ B, ‖(analyticOrderNatAt g ρ : ℂ) * pk u ρ‖
      ≤ ∑ ρ ∈ A \ B, (analyticOrderNatAt g ρ : ℝ) * (Real.sqrt u / T) := by
        refine Finset.sum_le_sum fun ρ hρ => ?_
        obtain ⟨a, b, -, d, -⟩ := hF ρ hρ
        have hre := hz ρ a b
        rw [norm_mul, Complex.norm_natCast, norm_pk hu, hre, ← Real.sqrt_eq_rpow]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hT
          (d.le.trans (Complex.abs_im_le_norm ρ))
    _ = (∑ ρ ∈ A \ B, (analyticOrderNatAt g ρ : ℝ)) * (Real.sqrt u / T) := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (strip_count g hg T _ hF) (by positivity)

end RH.DeepLine.QE
