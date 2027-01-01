import Vendor.Whole.Dec31.UnfoldedOnly.Gauge

/-!
# The current is the rate of change of the position, and the cut-off costs only what is far

Twelfth file of the second half of Root II on the unfolded lattice. `ϑ` is a function with values in `[0, 1]` that a common relabelling does not change; where it is not `1` the point `j` is near the path.

* `cauchy`: the inequality of Cauchy and Schwarz for two real functions.
* **`cm_le`**: what the cut-off costs the Hamiltonian is bounded by `ϑu` and `ϑ∇_j u`.
* **`compare`**: for a combination `∑ c_k f_k` of site functions whose gradient is, up to `δ` where `ϑ ≠ 1` and up to `A` everywhere, the field cut off, `∑ c_k Im ⟪∇f_k u, ∇u⟫` is the current up to `2(δ‖u‖ + A‖ϑu‖)` times the square root of the kinetic energy of the point `j`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow
open RH.GravityLaw.UnfoldedLimit (gS gS_ae)

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real ContDiff

variable {N : ℕ}

theorem cauchy {μ : Measure (Cf N)} {a b : Cf N → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) : |∫ z, a z * b z ∂μ| ≤ √(∫ z, a z ^ 2 ∂μ) * √(∫ z, b z ^ 2 ∂μ) := by
  have k : ∀ {f : Cf N → ℝ} (hf : MemLp f 2 μ), ‖hf.toLp f‖ = √(∫ z, f z ^ 2 ∂μ) := fun {f} hf => by
    have h1 : ‖hf.toLp f‖ ^ 2 = ∫ z, f z ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with z hz
      rw [hz]
      show f z * f z = _
      ring
    rw [← h1, Real.sqrt_sq (norm_nonneg _)]
  have h2 : inner ℝ (ha.toLp a) (hb.toLp b) = ∫ z, a z * b z ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with z hz hz'
    rw [hz, hz']
    show b z * a z = _
    ring
  rw [← h2, ← k ha, ← k hb]
  exact abs_real_inner_le_norm _ _

/-! ## 1. What is far -/

/-- A function that tells what is far: `ϑ`, between `0` and `1`. -/
structure Far (ϑ : Cf N → ℝ) (Bϑ : ℝ) : Prop where
  inv : Inv ϑ Bϑ
  nonneg : ∀ z, 0 ≤ ϑ z
  le_one : ∀ z, ϑ z ≤ 1

theorem Far.fn_le_one {ϑ : Cf N → ℝ} {Bϑ : ℝ} (hϑ : Far ϑ Bϑ) (z : Cf N) : ‖hϑ.inv.fn z‖ ≤ 1 := by
  show ‖(ϑ z : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg (hϑ.nonneg z)]; exact hϑ.le_one z

/-- The part of a state that is far. -/
def Far.cut {ϑ : Cf N → ℝ} {Bϑ : ℝ} (hϑ : Far ϑ Bϑ) : HU N →L[ℂ] HU N := bmul hϑ.inv.fn 1 hϑ.fn_le_one

theorem Far.cut_ae {ϑ : Cf N → ℝ} {Bϑ : ℝ} (hϑ : Far ϑ Bϑ) (x : HU N) : (hϑ.cut x : Cf N → ℂ) =ᵐ[muU N] fun z => (ϑ z : ℂ) * x z := bmul_ae _ hϑ.fn_le_one x

theorem Far.cut_eq {ϑ : Cf N → ℝ} {Bϑ : ℝ} (hϑ : Far ϑ Bϑ) (x : HU N) : bmul hϑ.inv.fn Bϑ hϑ.inv.fn_le x = hϑ.cut x := Lp.ext ((bmul_ae _ hϑ.inv.fn_le x).trans (hϑ.cut_ae x).symm)

section one

variable {χ χ₂ : ℂ → ℝ} {K K₂ : Set ℍ} {α β s₀ C : ℝ} (hc : Cut χ χ₂ K K₂ α β s₀ C) (j : Fin (N + 1)) {ϑ : Cf N → ℝ} {Bϑ : ℝ} (hϑ : Far ϑ Bϑ)

/-- The gradient of a site function is carried along, and vanishes at the other points. -/
theorem gr_ne {f : ℂ → ℝ} {K : Set ℍ} (hf : SiteF f K) {B : ℝ} (h : Inv (tg j (siteU (N := N) f j)) B) {i : Fin (N + 1)} {b : Bool} {z : Cf N} (hz : h.gr i b z ≠ 0) :
    i = j ∧ ∃ g : W, g • z ∈ gset j ∧ ¬∀ v, dS f v ((g • z) j) = 0 := by
  rcases tg_cases (j := j) hf.sub z with ⟨g, hg⟩ | h0
  · have h1 := gden_tg (j := j) (c2_site hf.smooth j) hg i
    have h2 : gden i (fun z => (tg j (siteU f j) z : ℂ)) z ≠ 0 := by
      have h3 : 0 < ‖h.gr i b z‖ ^ 2 := by have := norm_pos_iff.2 hz; positivity
      have h4 : ‖h.gr i b z‖ ^ 2 ≤ gden i (fun z => (tg j (siteU f j) z : ℂ)) z := by
        rw [gden]
        cases b
        · exact le_add_of_nonneg_left (by positivity)
        · exact le_add_of_nonneg_right (by positivity)
      exact (h3.trans_le h4).ne'
    rw [h1, gden, DD_site hf.smooth, DD_site hf.smooth] at h2
    by_cases hi : i = j
    · refine ⟨hi, g, hg, fun h5 => h2 ?_⟩
      rw [if_pos hi, if_pos hi, h5, h5]; simp
    · rw [if_neg hi, if_neg hi] at h2; simp at h2
  · refine absurd ?_ hz
    show DD (dir b) i (fun z => (tg j (siteU f j) z : ℂ)) z = 0
    rw [DD_congr (tg_near_zeroC (U := siteU f j) hf.cpt (fun z hz => hf.off _ hz) h0), DD_const]

/-- **The cut-off costs the Hamiltonian only what is far.** -/
theorem cm_le {χ : ℂ → ℝ} {K : Set ℍ} (hχ : SiteF χ K) {B B' : ℝ} (h : Inv (tg j (siteU (N := N) χ j)) B) (h' : ∀ i z, ‖h.lp i z‖ ≤ B')
    (hf : ∀ z ∈ gset j, ϑ z ≠ 1 → χ =ᶠ[𝓝 (z j : ℂ)] fun _ => 1) (u : QU N 1) :
    ‖h.cm h' u‖ ≤ B' * ‖hϑ.cut (embU N 1 u)‖ + 2 * B * ∑ b, ‖hϑ.cut (gradU j b u)‖ := by
  have flat : ∀ {f : ℂ → ℝ} {c : ℝ} {w : ℂ}, f =ᶠ[𝓝 w] (fun _ => c) → ∀ v, dS f v =ᶠ[𝓝 w] fun _ => 0 := fun h1 v => h1.eventuallyEq_nhds.mono fun w hw => by
    rw [dS, hw.fderiv_eq]; simp
  have d0 : ∀ z ∈ gset j, ϑ z ≠ 1 → ∀ v, dS χ v =ᶠ[𝓝 (z j : ℂ)] fun _ => 0 := fun z hz h1 v => flat (hf z hz h1) v
  have g1 : ∀ i b z, h.gr i b z ≠ 0 → hϑ.inv.fn z = 1 := fun i b z hz => by
    obtain ⟨-, g, hg, h1⟩ := gr_ne j hχ h hz
    by_contra h2
    refine h1 fun v => (d0 (g • z) hg (fun h3 => h2 ?_) v).self_of_nhds
    show (ϑ z : ℂ) = 1
    rw [← hϑ.inv.inv g z, h3, Complex.ofReal_one]
  have g2 : ∀ i z, h.lp i z ≠ 0 → i = j ∧ hϑ.inv.fn z = 1 := fun i z hz => by
    have h0 : h.lp i z = lapH i (fun z => (tg j (siteU χ j) z : ℂ)) z := rfl
    rcases tg_cases (j := j) hχ.sub z with ⟨g, hg⟩ | h3
    · rw [h0, lapH_tg (U := siteU χ j) hχ.cpt hχ.sub (fun z hz => hχ.off _ hz) (c2_site hχ.smooth j) hg, lapH_site hχ.smooth] at hz
      by_cases hi : i = j
      · refine ⟨hi, ?_⟩
        by_contra h2
        have h4 : ϑ (g • z) ≠ 1 := fun h3 => h2 (by show (ϑ z : ℂ) = 1; rw [← hϑ.inv.inv g z, h3, Complex.ofReal_one])
        rw [if_pos hi, (flat (d0 _ hg h4 1) 1).self_of_nhds, (flat (d0 _ hg h4 Complex.I) Complex.I).self_of_nhds, (d0 _ hg h4 Complex.I).self_of_nhds] at hz
        simp at hz
      · rw [if_neg hi] at hz; exact absurd rfl hz
    · rw [h0, lapH_congr (c2_tg (U := siteU χ j) hχ.cpt hχ.sub (fun z hz => hχ.off _ hz) (c2_site hχ.smooth j)) UnfoldedLimit.c2_zero (tg_near_zeroC (U := siteU χ j) hχ.cpt (fun z hz => hχ.off _ hz) h3), lapH_const0] at hz
      exact absurd rfl hz
  have zero : ∀ {w : C(Cf N, ℂ)} {B : ℝ} (hw : ∀ z, ‖w z‖ ≤ B), (∀ z, w z = 0) → ∀ x, bmul w B hw x = 0 := fun hw h0 x => by
    refine Lp.ext ?_
    filter_upwards [bmul_ae _ hw x, Lp.coeFn_zero ℂ 2 (muU N)] with z a b
    rw [a, b, h0, zero_mul]; rfl
  have e : h.cm h' u = bmul (h.lp j) B' (h' j) (hϑ.cut (embU N 1 u)) - (2 : ℂ) • ∑ b, bmul (h.gr j b) B (h.grad j b) (hϑ.cut (gradU j b u)) := by
    have e1 : h.cm h' u = ∑ i, (bmul (h.lp i) B' (h' i) (embU N 1 u) - (2 : ℂ) • ∑ b, bmul (h.gr i b) B (h.grad i b) (gradU i b u)) := by
      rw [Inv.cm, sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sub_apply, smul_apply, sum_apply]; rfl
    rw [e1, Finset.sum_eq_single j (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ j) h]
    · rw [off_mul (h' j) hϑ.fn_le_one (fun z hz => (g2 j z hz).2)]
      congr 2
      exact Finset.sum_congr rfl fun b _ => off_mul (h.grad j b) hϑ.fn_le_one (g1 j b) _
    · rw [zero (h' i) (fun z => by by_contra h; exact hi (g2 i z h).1)]
      have zb : ∀ b, bmul (h.gr i b) B (h.grad i b) (gradU i b u) = 0 := fun b => zero (w := h.gr i b) (h.grad i b) (fun z => by by_contra h'; exact hi (gr_ne j hχ h h').1) _
      simp only [zb]
      simp
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add (norm_bmul_le _ _ _) ?_)
  rw [norm_smul, Complex.norm_ofNat, mul_assoc, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => norm_bmul_le _ _ _)) (by norm_num)

/-! ## 2. The comparison -/

/-- The covector of the field cut off: `χ² ⟨k(z), v⟩ / y`. -/
def kv (χ : ℂ → ℝ) (α β : ℝ) (v z : ℂ) : ℝ := χ z ^ 2 * ((conj ((α : ℂ) + β * z) * v).re / z.im)

/-- **The current is the rate of change of the position**, up to what is far. -/
theorem compare {B : ℝ} (h : Inv (tg j (siteU (N := N) χ j)) B) {ι : Type*} [Fintype ι] {f : ι → ℂ → ℝ} (hf : ∀ k, SiteF (f k) K) {Bf : ℝ} (hk : ∀ k, Inv (tg j (siteU (N := N) (f k) j)) Bf) (c : ι → ℝ)
    {A δ : ℝ} (hδ : 0 ≤ δ) (hA : ∀ b, ∀ z : ℍ, |∑ k, c k * dS (f k) (dir b) z - kv χ α β (dir b) z| ≤ A)
    (hnear : ∀ z ∈ gset j, ϑ z ≠ 1 → ∀ b, |∑ k, c k * dS (f k) (dir b) (z j) - kv χ α β (dir b) (z j)| ≤ δ) (u : QU N 1) :
    |∑ k, c k * (∑ i, ∑ b, ⟪bmul ((hk k).gr i b) Bf ((hk k).grad i b) (embU N 1 u), gradU i b u⟫_ℂ).im - cu hc j h u| ≤
      2 * (δ * ‖embU N 1 u‖ + A * ‖hϑ.cut (embU N 1 u)‖) * √(∑ b, ‖gradU j b u‖ ^ 2) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA true UpperHalfPlane.I)
  refine (dense_toQU (N := N) 1).induction_on (p := fun u => |∑ k, c k * (∑ i, ∑ b, ⟪bmul ((hk k).gr i b) Bf ((hk k).grad i b) (embU N 1 u), gradU i b u⟫_ℂ).im - cu hc j h u| ≤
      2 * (δ * ‖embU N 1 u‖ + A * ‖hϑ.cut (embU N 1 u)‖) * √(∑ b, ‖gradU j b u‖ ^ 2)) u (isClosed_le ?_ ?_) fun F => ?_
  · have c1 : Continuous (cu hc j h) := Complex.continuous_im.comp (((embU N 1).continuous.comp h.mulQ.continuous).inner (hc.DU j).continuous)
    refine ((continuous_finsetSum _ fun k _ => continuous_const.mul (Complex.continuous_im.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun b _ => ?_))).sub c1).abs
    exact ((bmul ((hk k).gr i b) Bf ((hk k).grad i b)).continuous.comp (embU N 1).continuous).inner (gradU i b).continuous
  · fun_prop
  have hF : IsCoreU F.1 := F.2
  have hoff : ∀ k (z : Cf N), z j ∉ K → siteU (f k) j z = 0 := fun k z hz => (hf k).off _ hz
  obtain ⟨Kf, hK, hKj, h0⟩ := exists_cpt hc.one j hc.roomK F
  have h00 := h0 0 hc.zero_le
  have hV := c2_VF hc.one j F
  have hd : Continuous (dmv α β j (VF χ j F.1) 0) := (continuous_dmv hV.c1).comp (by fun_prop : Continuous fun z : Cf N => ((0 : ℝ), z))
  have hnr := nr_sub (N := N) hKj
  obtain ⟨Gl, hGl⟩ : ∃ Gl : Cf N → ℂ, Gl = glue Kf (dmv α β j (VF χ j F.1) 0) := ⟨_, rfl⟩
  have cGl : Continuous Gl := by rw [hGl]; exact UnfoldedLimit.continuous_glue hnr hK j hd fun z hz => (h00 z hz).2
  have eD : (hc.DU j (toQU 1 F) : Cf N → ℂ) =ᵐ[muU N] Gl := by
    have e1 : hc.DU j (toQU 1 F) = gS Kf (dmv α β j (VF χ j F.1) 0) := by
      rw [DU_toQU hc j h]
      have hs0 : |(0 : ℝ)| < s₀ := by rw [abs_zero]; exact hc.pos
      refine ((shC_deriv hc.one j hc.roomK F hK hKj h0 hs0).congr_of_eventuallyEq ?_).deriv
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc.pos] with s hs
      have hs : |s| ≤ s₀ := by rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs; exact hs.le
      rw [pth_eq hc j F hs]
      exact stU_shC hc.one j hc.roomK F hs hK hKj fun z hz => (h0 s hs z hz).1
    rw [e1, hGl]; exact gS_ae hnr hK hd fun z hz => (h00 z hz).2
  -- the densities
  obtain ⟨P, hP⟩ : ∃ P : Cf N → ℂ, P = fun z => ∑ k, (c k : ℂ) * (conj (F.1 z) * pol j (fun z => (tg j (siteU (f k) j) z : ℂ)) F.1 z) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Cf N → ℂ, Q = fun z => conj ((tg j (siteU χ j) z : ℂ) * F.1 z) * Gl z := ⟨_, rfl⟩
  have mF : ∀ c, MemLp (compU 1 F.1 c) 2 (muU N) := fun c => hF.memc 1 0 c
  have iPk : ∀ k b, Integrable (fun z => conj ((hk k).gr j b z * F.1 z) * DD (dir b) j F.1 z) (muU N) := fun k b => by
    have m1 : MemLp (fun z => (hk k).gr j b z * F.1 z) 2 (muU N) := (mF (Sum.inl none)).of_le_mul (c := Bf) (((hk k).gr j b).continuous.aestronglyMeasurable.mul (mF (Sum.inl none)).1) (ae_of_all _ fun z => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hk k).grad j b z) (norm_nonneg _))
    exact intg_conj_mul m1 (mF (Sum.inl (some (j, b))))
  have iP : Integrable P (muU N) := by
    rw [hP]
    refine integrable_finsetSum _ fun k _ => ?_
    have : Integrable (fun z => ∑ b, conj ((hk k).gr j b z * F.1 z) * DD (dir b) j F.1 z) (muU N) := integrable_finsetSum _ fun b _ => iPk k b
    refine (this.congr (ae_of_all _ fun z => ?_)).const_mul _
    show _ = conj (F.1 z) * ∑ b, conj ((hk k).gr j b z) * DD (dir b) j F.1 z
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by rw [map_mul]; ring
  have eP : ∑ k, c k * (∑ i, ∑ b, ⟪bmul ((hk k).gr i b) Bf ((hk k).grad i b) (embU N 1 (toQU 1 F)), gradU i b (toQU 1 F)⟫_ℂ).im = (∫ z, P z ∂muU N).im := by
    have e1 : ∀ k, ∑ i, ∑ b, ⟪bmul ((hk k).gr i b) Bf ((hk k).grad i b) (embU N 1 (toQU 1 F)), gradU i b (toQU 1 F)⟫_ℂ = ∫ z, conj (F.1 z) * pol j (fun z => (tg j (siteU (f k) j) z : ℂ)) F.1 z ∂muU N := fun k => by
      rw [Finset.sum_eq_single j (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ j) h]
      · have e2 : ∀ b, ⟪bmul ((hk k).gr j b) Bf ((hk k).grad j b) (embU N 1 (toQU 1 F)), gradU j b (toQU 1 F)⟫_ℂ = ∫ z, conj ((hk k).gr j b z * F.1 z) * DD (dir b) j F.1 z ∂muU N := fun b => by
          refine UnfoldedLattice.inner_ae ?_ (cvU_ae 1 (Sum.inl (some (j, b))) F)
          filter_upwards [bmul_ae ((hk k).gr j b) ((hk k).grad j b) (embU N 1 (toQU 1 F)), cvU_ae 1 (Sum.inl none) F] with z a b
          rw [a, show embU N 1 (toQU 1 F) z = _ from b]; rfl
        simp only [e2]
        rw [← integral_finsetSum _ fun b _ => iPk k b]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        show ∑ b, conj ((hk k).gr j b z * F.1 z) * DD (dir b) j F.1 z = conj (F.1 z) * ∑ b, conj ((hk k).gr j b z) * DD (dir b) j F.1 z
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by rw [map_mul]; ring
      · refine Finset.sum_eq_zero fun b _ => ?_
        have : bmul ((hk k).gr i b) Bf ((hk k).grad i b) (embU N 1 (toQU 1 F)) = 0 := by
          refine Lp.ext ?_
          filter_upwards [bmul_ae ((hk k).gr i b) ((hk k).grad i b) (embU N 1 (toQU 1 F)), Lp.coeFn_zero ℂ 2 (muU N)] with z a b'
          rw [a, b', show (hk k).gr i b z = 0 by by_contra h'; exact hi (gr_ne j (hf k) (hk k) h').1, zero_mul]; rfl
        rw [this, inner_zero_left]
    have iPk' : ∀ k, Integrable (fun z => (c k : ℂ) * (conj (F.1 z) * pol j (fun z => (tg j (siteU (f k) j) z : ℂ)) F.1 z)) (muU N) := fun k => by
      have : Integrable (fun z => ∑ b, conj ((hk k).gr j b z * F.1 z) * DD (dir b) j F.1 z) (muU N) := integrable_finsetSum _ fun b _ => iPk k b
      refine (this.congr (ae_of_all _ fun z => ?_)).const_mul _
      show _ = conj (F.1 z) * ∑ b, conj ((hk k).gr j b z) * DD (dir b) j F.1 z
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by rw [map_mul]; ring
    rw [hP, integral_finsetSum _ fun k _ => iPk' k, Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [e1, integral_const_mul, Complex.im_ofReal_mul]
  have mG : MemLp Gl 2 (muU N) := (memLp_congr_ae eD).1 (Lp.memLp _)
  have mT : MemLp (fun z => (tg j (siteU χ j) z : ℂ) * F.1 z) 2 (muU N) := (mF (Sum.inl none)).of_le_mul (c := B) (h.fn.continuous.aestronglyMeasurable.mul (mF (Sum.inl none)).1) (ae_of_all _ fun z => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (h.fn_le z) (norm_nonneg _))
  have iQ : Integrable Q (muU N) := by rw [hQ]; exact intg_conj_mul mT mG
  have eQ : cu hc j h (toQU 1 F) = (∫ z, Q z ∂muU N).im := by
    rw [cu, hQ, h.mulQ_none]
    congr 1
    refine UnfoldedLattice.inner_ae ?_ eD
    filter_upwards [bmul_ae _ h.fn_le (embU N 1 (toQU 1 F)), cvU_ae 1 (Sum.inl none) F] with z a b
    rw [a, show embU N 1 (toQU 1 F) z = _ from b]; rfl
  -- they do not change after a common relabelling
  have oF : ∀ (g : W) z, F.1 (g • z) = (chi g : ℂ) * F.1 z := fun g z => hF.odd g z
  have invP : ∀ (g : W) z, P (g • z) = P z := fun g z => by
    rw [hP]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e1 := pol_smul j (hk k).smooth hF.smooth g z
    simp only [tg_inv] at e1
    have e2 : pol j (fun z => (tg j (siteU (f k) j) z : ℂ)) (fun z => F.1 (g • z)) z = (chi g : ℂ) * pol j (fun z => (tg j (siteU (f k) j) z : ℂ)) F.1 z := by
      rw [pol, pol, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [show (fun z => F.1 (g • z)) = fun z => (chi g : ℂ) * F.1 z from funext (oF g), DD_smul _ hF.smooth.c1]; ring
    show (c k : ℂ) * (conj (F.1 (g • z)) * pol j (fun z => (tg j (siteU (f k) j) z : ℂ)) F.1 (g • z)) = _
    rw [← e1, e2, oF, conj_chi_mul]
  have invQ : ∀ (g : W) z, Q (g • z) = Q z := fun g z => by
    have e1 : Gl (g • z) = (chi g : ℂ) * Gl z := by rw [hGl]; exact glue_odd hnr g z
    rw [hQ]
    show conj ((tg j (siteU χ j) (g • z) : ℂ) * F.1 (g • z)) * Gl (g • z) = conj ((tg j (siteU χ j) z : ℂ) * F.1 z) * Gl z
    rw [tg_inv, oF, e1, mul_left_comm (tg j (siteU χ j) z : ℂ), conj_chi_mul]
  obtain ⟨R, hR⟩ : ∃ R : Cf N → ℝ, R = fun z => ((δ + A * ϑ z) * ‖F.1 z‖) * (2 * √(gden j F.1 z)) := ⟨_, rfl⟩
  have invR : ∀ (g : W) z, R (g • z) = R z := fun g z => by
    rw [hR]
    show ((δ + A * ϑ (g • z)) * ‖F.1 (g • z)‖) * (2 * √(gden j F.1 (g • z))) = ((δ + A * ϑ z) * ‖F.1 z‖) * (2 * √(gden j F.1 z))
    rw [hϑ.inv.inv, oF, norm_mul, norm_chi, one_mul, hF.gden_inv]
  have cϑ : Continuous ϑ := by
    have := Complex.continuous_re.comp hϑ.inv.smooth.c1.continuous
    exact this.congr fun z => Complex.ofReal_re _
  have cR : Continuous R := by
    rw [hR]
    have := continuous_gden hF.smooth.c1 j
    have := hF.smooth.c1.continuous
    fun_prop
  have iR : Integrable R (muG j) := by
    obtain ⟨K₀, hK₀, k0⟩ := hF.cpt_over j reach_tile
    have h1 := (memLp_cpt (isOpen_gset j).measurableSet (f := fun z => (R z : ℂ)) (Complex.continuous_ofReal.comp cR) hK₀ fun z hz hn => by rw [hR]; simp only [k0 z hz hn]; simp).2
    exact h1.re.congr (ae_of_all _ fun z => by simp)
  -- the densities in the gauge of the point
  have near1 : ∀ {f : ℂ → ℝ} {z : Cf N}, z ∈ gset j → (fun z => (tg j (siteU f j) z : ℂ)) =ᶠ[𝓝 z] fun w => (siteU f j w : ℂ) := fun {f z} hz => by
    have := tg_nearC (U := siteU f j) (g := 1) (z := z) (by rwa [one_smul])
    simpa only [one_smul] using this
  have key : ∀ z ∈ gset j, ‖((P z - Q z).im : ℝ)‖ ≤ R z := fun z hz => by
    have hy := (z j).im_pos
    have hyc : ((z j).im : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
    obtain ⟨p, hp⟩ : ∃ p : Bool → ℂ, p = fun b => DD (dir b) j F.1 z := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : ℂ, w = (α : ℂ) + β * z j := ⟨_, rfl⟩
    have q1 : P z = conj (F.1 z) * ∑ b, ((∑ k, c k * dS (f k) (dir b) (z j) : ℝ) : ℂ) * p b := by
      have e1 : ∀ k, pol j (fun z => (tg j (siteU (f k) j) z : ℂ)) F.1 z = ∑ b, (dS (f k) (dir b) (z j) : ℂ) * p b := fun k => by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [DD_congr (near1 hz), DD_site (hf k).smooth, if_pos rfl, Complex.conj_ofReal, hp]
      rw [hP]
      simp only [e1]
      push_cast
      simp only [Finset.mul_sum, Finset.sum_mul, Fintype.sum_bool, mul_add, Finset.sum_add_distrib]
      congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring
    have q2 : Gl z = ((w.re / (z j).im : ℝ) : ℂ) * ((dS χ 1 (z j) : ℂ) * F.1 z + (χ (z j) : ℂ) * p true) + ((w.im / (z j).im : ℝ) : ℂ) * ((dS χ Complex.I (z j) : ℂ) * F.1 z + (χ (z j) : ℂ) * p false) := by
      have e0 : Gl z = dmv α β j (VF χ j F.1) 0 z := by
        rw [hGl, glue_gset hKj fun z hz => (h00 z hz).2, glue_of_mem (gset_nr j) (g := 1) (by rwa [one_smul]), one_smul]
        have : (chi 1 : ℂ) = 1 := by
          have h1 : chi (1 : W) * chi 1 = chi 1 := by rw [← chi_mul, one_mul]
          have h2 : chi (1 : W) ≠ 0 := fun h3 => by have := norm_chi (1 : W); rw [h3] at this; simp at this
          exact_mod_cast mul_right_cancel₀ h2 (h1.trans (one_mul _).symm)
        rw [this, one_mul]
      have e1 : ∀ v, DD v j (VF χ j F.1) z = (dS χ v (z j) : ℂ) * F.1 z + (χ (z j) : ℂ) * DD v j F.1 z := fun v => by
        show DD v j (fun z => (siteU χ j z : ℂ) * F.1 z) z = _
        rw [DD_mul (c2_site hc.one.smooth j).c1 hF.smooth.c1, DD_site hc.one.smooth, if_pos rfl]; rfl
      have e2 : (Pi.single j w : Fin (N + 1) → ℂ) = w.re • (Pi.single j (1 : ℂ) : Fin (N + 1) → ℂ) + w.im • (Pi.single j Complex.I : Fin (N + 1) → ℂ) := by
        rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]; congr 1; simp
      have e3 : vel α β 0 (z j) = w := by rw [vel, hw]; simp; ring
      rw [e0, dmv, mvj_zero, e3, e2, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, hp]
      show _ = _ * ((dS χ 1 (z j) : ℂ) * F.1 z + (χ (z j) : ℂ) * DD 1 j F.1 z) + _ * ((dS χ Complex.I (z j) : ℂ) * F.1 z + (χ (z j) : ℂ) * DD Complex.I j F.1 z)
      rw [← e1, ← e1, DD, DD]
      push_cast; field_simp
    have q3 : tg j (siteU χ j) z = χ (z j) := by rw [tg_of_mem (g := 1) (by rwa [one_smul]), one_smul]; rfl
    have q4 : ∀ b, kv χ α β (dir b) (z j) = χ (z j) ^ 2 * ((if b then w.re else w.im) / (z j).im) := fun b => by
      rw [kv, ← hw]; cases b <;> simp [dir]
    have q5 : (P z - Q z).im = (conj (F.1 z) * ∑ b, ((∑ k, c k * dS (f k) (dir b) (z j) - kv χ α β (dir b) (z j) : ℝ) : ℂ) * p b).im := by
      rw [q1, hQ]
      simp only [q2, q3, q4, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
      obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ‖F.1 z‖ ^ 2 := ⟨_, rfl⟩
      have hm' : conj (F.1 z) * F.1 z = (m : ℂ) := by rw [hm, Complex.conj_mul']; push_cast; rfl
      obtain ⟨r, hr⟩ : ∃ r : ℝ, r = χ (z j) * (w.re / (z j).im * dS χ 1 (z j) + w.im / (z j).im * dS χ Complex.I (z j)) * m := ⟨_, rfl⟩
      have h9 : ∀ x y : ℂ, x - y = (r : ℂ) → x.im = y.im := fun x y hxy => by
        have := congrArg Complex.im hxy
        rw [Complex.sub_im, Complex.ofReal_im] at this; linarith
      symm
      refine h9 _ _ ?_
      rw [hr, map_mul, Complex.conj_ofReal]
      push_cast
      linear_combination ((χ (z j) : ℂ) * ((w.re : ℂ) / ((z j).im : ℂ) * dS χ 1 (z j) + (w.im : ℂ) / ((z j).im : ℂ) * dS χ Complex.I (z j))) * hm'
    have q6 : ∀ b, |∑ k, c k * dS (f k) (dir b) (z j) - kv χ α β (dir b) (z j)| ≤ δ + A * ϑ z := fun b => by
      by_cases h1 : ϑ z = 1
      · rw [h1]; linarith [hA b (z j)]
      · have := hnear z hz h1 b
        have := mul_nonneg hA0 (hϑ.nonneg z)
        linarith
    have q7 : ∀ b, ‖p b‖ ≤ √(gden j F.1 z) := fun b => by
      refine Real.le_sqrt_of_sq_le ?_
      rw [gden, hp]
      cases b
      · exact le_add_of_nonneg_left (by positivity)
      · exact le_add_of_nonneg_right (by positivity)
    have d0 : 0 ≤ δ + A * ϑ z := (abs_nonneg _).trans (q6 true)
    rw [q5, Real.norm_eq_abs]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, hR, Fintype.sum_bool]
    have t1 : ∀ b, ‖((∑ k, c k * dS (f k) (dir b) (z j) - kv χ α β (dir b) (z j) : ℝ) : ℂ) * p b‖ ≤ (δ + A * ϑ z) * √(gden j F.1 z) := fun b => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_mul (q6 b) (q7 b) (norm_nonneg _) d0
    calc _ ≤ ‖F.1 z‖ * ((δ + A * ϑ z) * √(gden j F.1 z) + (δ + A * ϑ z) * √(gden j F.1 z)) := mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (t1 true) (t1 false))) (norm_nonneg _)
      _ = _ := by ring
  -- the integral
  have e3 : (∫ z, P z ∂muU N).im - (∫ z, Q z ∂muU N).im = ∫ z, (P z - Q z).im ∂muU N := by
    rw [← Complex.sub_im, ← integral_sub iP iQ]
    exact (integral_im (𝕜 := ℂ) (iP.sub iQ)).symm
  rw [eP, eQ, e3, int_gauge j fun g z => by rw [invP, invQ]]
  have h1 := norm_integral_le_of_norm_le (f := fun z => (P z - Q z).im) iR ((ae_restrict_mem (isOpen_gset j).measurableSet).mono key)
  rw [Real.norm_eq_abs, ← int_gauge j invR] at h1
  refine h1.trans ?_
  -- Cauchy and Schwarz
  obtain ⟨x, hx⟩ : ∃ x : HU N, x = (δ : ℂ) • embU N 1 (toQU 1 F) + (A : ℂ) • hϑ.cut (embU N 1 (toQU 1 F)) := ⟨_, rfl⟩
  have ex : (fun z => ‖x z‖) =ᵐ[muU N] fun z => (δ + A * ϑ z) * ‖F.1 z‖ := by
    rw [hx]
    filter_upwards [Lp.coeFn_add ((δ : ℂ) • embU N 1 (toQU 1 F)) ((A : ℂ) • hϑ.cut (embU N 1 (toQU 1 F))), Lp.coeFn_smul (δ : ℂ) (embU N 1 (toQU 1 F)), Lp.coeFn_smul (A : ℂ) (hϑ.cut (embU N 1 (toQU 1 F))), hϑ.cut_ae (embU N 1 (toQU 1 F)), cvU_ae 1 (Sum.inl none) F] with z a1 a2 a3 a4 a5
    rw [a1, Pi.add_apply, a2, a3, Pi.smul_apply, Pi.smul_apply, a4, show embU N 1 (toQU 1 F) z = F.1 z from a5]
    have : (δ : ℂ) • F.1 z + (A : ℂ) • ((ϑ z : ℂ) * F.1 z) = ((δ + A * ϑ z : ℝ) : ℂ) * F.1 z := by simp only [smul_eq_mul]; push_cast; ring
    rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by have := hϑ.nonneg z; positivity)]
  have m1 : MemLp (fun z => (δ + A * ϑ z) * ‖F.1 z‖) 2 (muU N) := (memLp_congr_ae ex).1 (Lp.memLp x).norm
  have s1 : ∫ z, ((δ + A * ϑ z) * ‖F.1 z‖) ^ 2 ∂muU N = ‖x‖ ^ 2 := by
    rw [norm_sq_ae (EventuallyEq.refl _ _)]
    exact integral_congr_ae (ex.mono fun z hz => by simp only at hz ⊢; rw [← hz])
  have s2 : ∫ z, gden j F.1 z ∂muU N = ∑ b, ‖gradU j b (toQU 1 F)‖ ^ 2 := by
    have e : ∀ b, ‖gradU j b (toQU 1 F)‖ ^ 2 = ∫ z, ‖DD (dir b) j F.1 z‖ ^ 2 ∂muU N := fun b => norm_sq_ae (cvU_ae 1 (Sum.inl (some (j, b))) _)
    have hi : ∀ b, Integrable (fun z => ‖DD (dir b) j F.1 z‖ ^ 2) (muU N) := fun b => (mF (Sum.inl (some (j, b)))).integrable_norm_pow two_ne_zero
    rw [Fintype.sum_bool, e, e, ← integral_add (hi _) (hi _)]; rfl
  have gn : ∀ z, 0 ≤ gden j F.1 z := fun z => by rw [gden]; positivity
  have ig : Integrable (gden j F.1) (muU N) := by
    have hi : ∀ b, Integrable (fun z => ‖DD (dir b) j F.1 z‖ ^ 2) (muU N) := fun b => (mF (Sum.inl (some (j, b)))).integrable_norm_pow two_ne_zero
    exact (hi true).add (hi false)
  have m2 : MemLp (fun z => √(gden j F.1 z)) 2 (muU N) := (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp (continuous_gden hF.smooth.c1 j)).aestronglyMeasurable).2 (ig.congr (ae_of_all _ fun z => (Real.sq_sqrt (gn z)).symm))
  have h2 := (le_abs_self _).trans (cauchy m1 m2)
  rw [s1, Real.sqrt_sq (norm_nonneg _), integral_congr_ae (ae_of_all _ fun z => Real.sq_sqrt (gn z)), s2] at h2
  have h3 : ∫ z, R z ∂muU N = 2 * ∫ z, ((δ + A * ϑ z) * ‖F.1 z‖) * √(gden j F.1 z) ∂muU N := by
    rw [hR, ← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun z => by simp only; ring)
  have h4 : ‖x‖ ≤ δ * ‖embU N 1 (toQU 1 F)‖ + A * ‖hϑ.cut (embU N 1 (toQU 1 F))‖ := by
    rw [hx]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hδ, Real.norm_of_nonneg hA0]
  rw [h3, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _))) (by norm_num)

end one

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.cm_le
#print axioms RH.GravityLaw.UnfoldedOnly.compare
