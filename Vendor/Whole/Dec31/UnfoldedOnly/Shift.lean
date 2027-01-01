import Vendor.Whole.Dec31.UnfoldedOnly.ShiftCore
import Vendor.Whole.Dec25.RootIILimit.ConeBond

/-!
# Integrals against the coupling, and its change when one point moves

Seventh file of the second half of Root II on the unfolded lattice.

* `wq w x = ∫ w (1 + V)|x|²`, for a bounded function `w`; `tendsto_wq`, `wq_lin`.
* `gap_mij`, `coupling_mij`: the distances of neighbours and the coupling when one point moves.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow
open RH.GravityLaw.UnfoldedLimit (gS gS_ae gS_size gS_mono gS_add_smul gS_deriv size gC stU_gC NoReturn)
open RH.GravityLaw.RootIILimit (sB sB_cz contDiffOn_sB differentiableAt_up)

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real ContDiff

variable {N : ℕ}

/-! ## 1. Integrals against `1 + V` -/

/-- `∫ w (1 + V)|x|²` for a bounded function `w` of the configuration. -/
def wq (w : C(Cf N, ℂ)) (B : ℝ) (hw : ∀ z, ‖w z‖ ≤ B) (x : QU N 1) : ℝ := (⟪embU N 1 x, bmul w B hw (embU N 1 x)⟫_ℂ).re + ∑ i, (⟪gapC N i x, bmul w B hw (gapC N i x)⟫_ℂ).re

theorem continuous_wq (w : C(Cf N, ℂ)) (B : ℝ) (hw : ∀ z, ‖w z‖ ≤ B) : Continuous (wq w B hw) := by
  unfold wq
  refine (Complex.continuous_re.comp ((embU N 1).continuous.inner ((bmul w B hw).continuous.comp (embU N 1).continuous))).add (continuous_finsetSum _ fun i _ => ?_)
  exact Complex.continuous_re.comp ((gapC N i).continuous.inner ((bmul w B hw).continuous.comp (gapC N i).continuous))

theorem inner_bmul (w : C(Cf N, ℂ)) {B : ℝ} (hw : ∀ z, ‖w z‖ ≤ B) (x : HU N) : ⟪x, bmul w B hw x⟫_ℂ = ∫ z, w z * ((‖x z‖ ^ 2 : ℝ) : ℂ) ∂muU N := by
  rw [UnfoldedLattice.inner_ae (Filter.EventuallyEq.refl _ _) (bmul_ae w hw x)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show conj (x z) * (w z * x z) = w z * ((‖x z‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.ofReal_pow, ← Complex.conj_mul']; ring

theorem integrable_sq (x : HU N) : Integrable (fun z => ‖x z‖ ^ 2) (muU N) := (Lp.memLp x).integrable_norm_pow two_ne_zero

/-- If bounded functions converge at every configuration, so do the integrals. -/
theorem tendsto_inner_bmul {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → C(Cf N, ℂ)} {B : ℝ} (hw : ∀ i z, ‖w i z‖ ≤ B) {w₀ : C(Cf N, ℂ)} (hw₀ : ∀ z, ‖w₀ z‖ ≤ B) (h : ∀ z, Tendsto (fun i => w i z) l (𝓝 (w₀ z))) (x : HU N) :
    Tendsto (fun i => ⟪x, bmul (w i) B (hw i) x⟫_ℂ) l (𝓝 ⟪x, bmul w₀ B hw₀ x⟫_ℂ) := by
  simp only [inner_bmul]
  have hx := integrable_sq x
  refine tendsto_integral_filter_of_dominated_convergence (fun z => B * ‖x z‖ ^ 2) (Eventually.of_forall fun i => ?_) (Eventually.of_forall fun i => ae_of_all _ fun z => ?_) (hx.const_mul B) (ae_of_all _ fun z => (h z).mul_const _)
  · exact (w i).continuous.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hx.aestronglyMeasurable)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (hw i z) (by positivity)

theorem tendsto_wq {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {w : ι → C(Cf N, ℂ)} {B : ℝ} (hw : ∀ i z, ‖w i z‖ ≤ B) {w₀ : C(Cf N, ℂ)} (hw₀ : ∀ z, ‖w₀ z‖ ≤ B) (h : ∀ z, Tendsto (fun i => w i z) l (𝓝 (w₀ z))) (x : QU N 1) :
    Tendsto (fun i => wq (w i) B (hw i) x) l (𝓝 (wq w₀ B hw₀ x)) :=
  ((Complex.continuous_re.tendsto _).comp (tendsto_inner_bmul hw hw₀ h _)).add (tendsto_finsetSum _ fun _ _ => (Complex.continuous_re.tendsto _).comp (tendsto_inner_bmul hw hw₀ h _))

/-- `wq` is additive and homogeneous in the function. -/
theorem inner_bmul_lin {w w' w'' : C(Cf N, ℂ)} {B B' B'' : ℝ} (hw : ∀ z, ‖w z‖ ≤ B) (hw' : ∀ z, ‖w' z‖ ≤ B') (hw'' : ∀ z, ‖w'' z‖ ≤ B'') {a : ℝ} (h : ∀ z, w'' z = a * (w z - w' z)) (x : HU N) :
    ⟪x, bmul w'' B'' hw'' x⟫_ℂ = a * (⟪x, bmul w B hw x⟫_ℂ - ⟪x, bmul w' B' hw' x⟫_ℂ) := by
  rw [← inner_sub_right, ← inner_smul_right]
  congr 1
  refine Lp.ext ?_
  filter_upwards [bmul_ae w hw x, bmul_ae w' hw' x, bmul_ae w'' hw'' x, Lp.coeFn_sub (bmul w B hw x) (bmul w' B' hw' x), Lp.coeFn_smul (a : ℂ) (bmul w B hw x - bmul w' B' hw' x)] with z a1 a2 a3 a4 a5
  rw [a3, a5, Pi.smul_apply, a4, Pi.sub_apply, a1, a2, h, smul_eq_mul]; ring

theorem wq_lin {w w' w'' : C(Cf N, ℂ)} {B B' B'' : ℝ} (hw : ∀ z, ‖w z‖ ≤ B) (hw' : ∀ z, ‖w' z‖ ≤ B') (hw'' : ∀ z, ‖w'' z‖ ≤ B'') {a : ℝ} (h : ∀ z, w'' z = a * (w z - w' z)) (x : QU N 1) :
    wq w'' B'' hw'' x = a * (wq w B hw x - wq w' B' hw' x) := by
  simp only [wq, inner_bmul_lin hw hw' hw'' h, Complex.re_ofReal_mul, Complex.sub_re]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]; ring

/-! ## 2. The bonds of the configuration moved back -/

theorem coupling_nn (z : Cf N) : 0 ≤ coupling z := Finset.sum_nonneg fun _ _ => by positivity

section bonds

variable {χ : ℂ → ℝ} {K : Set ℍ} (hχ : SiteF χ K) (j : Fin (N + 1)) {α β s₀ C : ℝ} (hr : Room K α β s₀ C) (hC : 0 ≤ C)

/-- The distances of neighbours change by at most `2 C |s|`. -/
theorem gap_mij (hr : Room K α β s₀ C) (hC : 0 ≤ C) {s : ℝ} (hs : |s| ≤ s₀) {z : Cf N} (hz : z j ∈ K) (i : Fin (N + 1)) : |gap i (mij α β j s z) - gap i z| ≤ 2 * (C * |s|) := by
  have h1 : ∀ k, dist (mij α β j s z k) (z k) ≤ C * |s| := fun k => by
    by_cases hk : k = j
    · subst hk; rw [mij_self]; exact (hr s hs _ hz).2.1
    · rw [mij, Function.update_of_ne hk, dist_self]; positivity
  have h2 := dist_dist_dist_le (mij α β j s z i) (mij α β j s z (finRotate (N + 1) i)) (z i) (z (finRotate (N + 1) i))
  rw [Real.dist_eq] at h2
  have h3 := h1 i
  have h4 := h1 (finRotate (N + 1) i)
  show |dist _ _ - dist _ _| ≤ _
  linarith

/-- **The change of the coupling**, with constants that depend on the number of points. -/
theorem coupling_mij (hr : Room K α β s₀ C) (hC : 0 ≤ C) {s : ℝ} (hs : |s| ≤ s₀) {z : Cf N} (hz : z j ∈ K) : |coupling (mij α β j s z) - coupling z| ≤ ((N + 1 : ℕ) * (2 * C + 4 * C ^ 2 * s₀) + 2 * C) * |s| * (1 + coupling z) := by
  have hs0 := abs_nonneg s
  have h1 : ∀ i, |gap i (mij α β j s z) ^ 2 - gap i z ^ 2| ≤ (2 * C + 4 * C ^ 2 * s₀) * |s| + 2 * C * |s| * gap i z ^ 2 := fun i => by
    have h2 := gap_mij j hr hC hs hz i
    have h3 : 0 ≤ gap i z := dist_nonneg
    obtain ⟨d, hd⟩ : ∃ d, d = gap i (mij α β j s z) - gap i z := ⟨_, rfl⟩
    have e : gap i (mij α β j s z) ^ 2 - gap i z ^ 2 = 2 * gap i z * d + d ^ 2 := by rw [hd]; ring
    rw [← hd] at h2
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * gap i z), abs_of_nonneg (sq_nonneg d), ← sq_abs d]
    have h4 : 2 * gap i z ≤ 1 + gap i z ^ 2 := by nlinarith [sq_nonneg (gap i z - 1)]
    have h5 : |d| ^ 2 ≤ 4 * C ^ 2 * s₀ * |s| := by
      calc |d| ^ 2 ≤ (2 * (C * |s|)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        _ = 4 * C ^ 2 * |s| * |s| := by ring
        _ ≤ 4 * C ^ 2 * s₀ * |s| := by gcongr
    have h6 : 2 * gap i z * |d| ≤ (1 + gap i z ^ 2) * (2 * (C * |s|)) := mul_le_mul h4 h2 (abs_nonneg _) (by positivity)
    nlinarith
  have hs₀ : 0 ≤ s₀ := hs0.trans hs
  calc |coupling (mij α β j s z) - coupling z| = |∑ i, (gap i (mij α β j s z) ^ 2 - gap i z ^ 2)| := by rw [coupling, coupling, Finset.sum_sub_distrib]
    _ ≤ ∑ i, |gap i (mij α β j s z) ^ 2 - gap i z ^ 2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ((2 * C + 4 * C ^ 2 * s₀) * |s| + 2 * C * |s| * gap i z ^ 2) := Finset.sum_le_sum fun i _ => h1 i
    _ = (N + 1 : ℕ) * ((2 * C + 4 * C ^ 2 * s₀) * |s|) + 2 * C * |s| * coupling z := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, coupling]
    _ ≤ _ := by
      have a1 := coupling_nn z
      have a2 : 0 ≤ ((N + 1 : ℕ) : ℝ) * ((2 * C + 4 * C ^ 2 * s₀) * |s|) * coupling z := by positivity
      have a3 : 0 ≤ 2 * C * |s| := by positivity
      nlinarith

end bonds

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.tendsto_wq
#print axioms RH.GravityLaw.UnfoldedOnly.coupling_mij
