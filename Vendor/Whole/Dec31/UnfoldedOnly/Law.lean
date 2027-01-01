import Vendor.Whole.Dec31.UnfoldedOnly.Bonds

/-!
# The law of the current, at one point of the lattice

Ninth file of the second half of Root II on the unfolded lattice.

* `SU s`: the vector `θu` with the point `j` moved, on the form domain: `SU_grad` (the kinetic energy is that of `θu`), `SU_pot` (the bonds are those of the configuration moved back), `SU_sub_le`.
* **`DU`**: its derivative at `s = 0`, a bounded map into the states (`tendsto_DU`). **`DU_anti`**: `⟪D a, θ b⟫ = −⟪θ a, D b⟫`. `DU_le`: `‖D u‖² ≤ 2C² ‖∇_j θu‖²`.
* **`law`**: if `frm ε (w, u) = ⟪w, g⟩` for all `w`, then `2 Re ⟪D u, θ g + cm u⟫ = −ε ∫ (k·∇_j V) |θu|²`. The proof compares the energy of `θu` with that of the moved vector, for `s > 0` and for `s < 0`. No second derivative of `u` is used.

**What it teaches.** Conservation of the current is one comparison of energies. It does not ask for a complete set of waves, only for a motion that leaves the kinetic energy alone.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow
open RH.GravityLaw.UnfoldedLimit (gS)

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real ContDiff

variable {N : ℕ} {χ χ₂ : ℂ → ℝ} {K K₂ : Set ℍ} {α β s₀ C : ℝ} (hc : Cut χ χ₂ K K₂ α β s₀ C) (j : Fin (N + 1)) {B : ℝ} (h : Inv (tg j (siteU (N := N) χ j)) B)

theorem ext_Q {E : Type*} [TopologicalSpace E] [T2Space E] {f g : QU N 1 → E} (hf : Continuous f) (hg : Continuous g) (H : ∀ F : CoreU (N + 1), f (toQU 1 F) = g (toQU 1 F)) (u : QU N 1) : f u = g u :=
  congrFun ((dense_toQU (N := N) 1).equalizer hf hg (funext H)) u

/-! ## 1. The moved vector -/

/-- The norm of a vector of the form domain, by its parts. -/
theorem norm_parts (u : QU N 1) : ‖u‖ ^ 2 = ‖embU N 1 u‖ ^ 2 + ∑ i, ∑ b, ‖gradU i b u‖ ^ 2 + ∑ i, ‖gapC N i u‖ ^ 2 := by rw [en_le_Q, en, one_mul, add_assoc]

theorem wq_le {w : C(Cf N, ℂ)} {B : ℝ} (hw : ∀ z, ‖w z‖ ≤ B) (x : QU N 1) : |wq w B hw x| ≤ B * (‖embU N 1 x‖ ^ 2 + ∑ i, ‖gapC N i x‖ ^ 2) := by
  have h1 : ∀ y : HU N, |(⟪y, bmul w B hw y⟫_ℂ).re| ≤ B * ‖y‖ ^ 2 := fun y => by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have := mul_le_mul_of_nonneg_left (norm_bmul_le w hw y) (norm_nonneg y)
    linarith [sq ‖y‖]
  rw [wq]
  refine (abs_add_le _ _).trans ?_
  rw [mul_add, Finset.mul_sum]
  exact add_le_add (h1 _) ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h1 _))

theorem parts_arith {n g p b w : ℝ} (hn : 0 ≤ n) (hg : 0 ≤ g) (hp : 0 ≤ p) (hb : 1 ≤ b) (hw : w ≤ b * (n + p)) : n + g + w ≤ (1 + b) ^ 2 * (n + g + p) := by
  have h1 : 1 + b ≤ (1 + b) ^ 2 := by nlinarith
  have h2 : n + g + b * (n + p) ≤ (1 + b) * (n + g + p) := by nlinarith [mul_nonneg (by linarith : 0 ≤ b) hg]
  have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ n + g + p)
  linarith

include hc in
theorem SU_bound {s : ℝ} (hs : |s| ≤ s₀) (F : CoreU (N + 1)) : ‖toQU 1 (shC hc.one j hc.roomK hs F)‖ ≤ (1 + (1 + BN N C s₀ * s₀)) * ‖h.mulQ‖ * ‖toQU 1 F‖ := by
  have hB : 0 ≤ BN N C s₀ * s₀ := mul_nonneg (BN_nonneg (N := N) hc) hc.pos.le
  obtain ⟨b, hb⟩ : ∃ b, b = 1 + BN N C s₀ * s₀ := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = h.mulQ (toQU 1 F) := ⟨_, rfl⟩
  have h1 : ‖toQU 1 (shC hc.one j hc.roomK hs F)‖ ^ 2 ≤ ((1 + b) * ‖v‖) ^ 2 := by
    rw [norm_parts, core_pot hc j h F hs, ← hv]
    have a1 : ‖embU N 1 (toQU 1 (shC hc.one j hc.roomK hs F))‖ ^ 2 = ‖embU N 1 v‖ ^ 2 := by rw [hv, core_norm hc j h F]; exact shC_norm hc.one j hc.roomK F hs
    have a2 : ∀ i, ∑ b, ‖gradU i b (toQU 1 (shC hc.one j hc.roomK hs F))‖ ^ 2 = ∑ b, ‖gradU i b v‖ ^ 2 := fun i => by rw [hv, core_grad hc j h F i]; exact shC_grad hc.one j hc.roomK F hs i
    have a3 := (le_abs_self _).trans (wq_le (wS_le hc j hs) v)
    obtain ⟨Wq, hWq⟩ : ∃ x, x = wq (hc.wS j s) _ (wS_le hc j hs) v := ⟨_, rfl⟩
    rw [← hWq] at a3 ⊢
    rw [← hb] at a3
    rw [a1, Finset.sum_congr rfl fun i _ => a2 i, mul_pow, norm_parts v]
    exact parts_arith (sq_nonneg _) (grad_nonneg v) (Finset.sum_nonneg fun _ _ => by positivity) hb1 a3
  have h2 := le_of_sq_le_sq h1 (by positivity)
  have h3 : ‖v‖ ≤ ‖h.mulQ‖ * ‖toQU 1 F‖ := hv ▸ h.mulQ.le_opNorm _
  rw [← hb, mul_assoc]
  exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))

/-- **The cut-off vector with the point `j` moved, on the form domain.** -/
def Cut.SU {s : ℝ} (hs : |s| ≤ s₀) : QU N 1 →L[ℂ] QU N 1 := (toQU 1 ∘ₗ shC hc.one j hc.roomK hs).extendOfNorm (toQU 1)

include h in
theorem SU_toQU {s : ℝ} (hs : |s| ≤ s₀) (F : CoreU (N + 1)) : hc.SU j hs (toQU 1 F) = toQU 1 (shC hc.one j hc.roomK hs F) :=
  LinearMap.extendOfNorm_eq (f := toQU 1 ∘ₗ shC hc.one j hc.roomK hs) (e := toQU 1) (dense_toQU 1) ⟨_, SU_bound hc j h hs⟩ F

theorem SU_zero (u : QU N 1) : hc.SU j hc.zero_le u = h.mulQ u :=
  ext_Q (hc.SU j hc.zero_le).continuous h.mulQ.continuous (fun F => by rw [SU_toQU hc j h, shC_zero hc j h, h.mulQ_toQU]) u

theorem SU_grad {s : ℝ} (hs : |s| ≤ s₀) (u : QU N 1) (i : Fin (N + 1)) : ∑ b, ‖gradU i b (hc.SU j hs u)‖ ^ 2 = ∑ b, ‖gradU i b (h.mulQ u)‖ ^ 2 :=
  ext_Q (f := fun u => ∑ b, ‖gradU i b (hc.SU j hs u)‖ ^ 2) (g := fun u => ∑ b, ‖gradU i b (h.mulQ u)‖ ^ 2) (by fun_prop) (by fun_prop)
    (fun F => by simp only [SU_toQU hc j h hs F, core_grad hc j h F i]; exact shC_grad hc.one j hc.roomK F hs i) u

theorem SU_norm {s : ℝ} (hs : |s| ≤ s₀) (u : QU N 1) : ‖embU N 1 (hc.SU j hs u)‖ = ‖embU N 1 (h.mulQ u)‖ :=
  ext_Q (f := fun u => ‖embU N 1 (hc.SU j hs u)‖) (g := fun u => ‖embU N 1 (h.mulQ u)‖) (by fun_prop) (by fun_prop)
    (fun F => by
      have h1 : ‖embU N 1 (hc.SU j hs (toQU 1 F))‖ ^ 2 = ‖embU N 1 (h.mulQ (toQU 1 F))‖ ^ 2 := by rw [SU_toQU hc j h hs F, core_norm hc j h F]; exact shC_norm hc.one j hc.roomK F hs
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1) u

theorem SU_pot {s : ℝ} (hs : |s| ≤ s₀) (u : QU N 1) : ∑ i, ‖gapC N i (hc.SU j hs u)‖ ^ 2 = wq (hc.wS j s) _ (wS_le hc j hs) (h.mulQ u) :=
  ext_Q (f := fun u => ∑ i, ‖gapC N i (hc.SU j hs u)‖ ^ 2) (g := fun u => wq (hc.wS j s) _ (wS_le hc j hs) (h.mulQ u)) (by fun_prop) ((continuous_wq _ _ _).comp h.mulQ.continuous)
    (fun F => by simp only [SU_toQU hc j h hs F]; exact core_pot hc j h F hs) u

/-- The product of two moved vectors. -/
theorem SU_inner {s : ℝ} (hs : |s| ≤ s₀) (a b : QU N 1) : ⟪embU N 1 (hc.SU j hs a), embU N 1 (hc.SU j hs b)⟫_ℂ = ⟪embU N 1 (h.mulQ a), embU N 1 (h.mulQ b)⟫_ℂ := by
  have k : ∀ c : ℂ, ‖embU N 1 (hc.SU j hs a) + c • embU N 1 (hc.SU j hs b)‖ = ‖embU N 1 (h.mulQ a) + c • embU N 1 (h.mulQ b)‖ := fun c => by
    have := SU_norm hc j h hs (a + c • b)
    simpa only [map_add, map_smul] using this
  have k' : ∀ c : ℂ, ‖embU N 1 (hc.SU j hs a) - c • embU N 1 (hc.SU j hs b)‖ = ‖embU N 1 (h.mulQ a) - c • embU N 1 (h.mulQ b)‖ := fun c => by
    have := SU_norm hc j h hs (a - c • b)
    simpa only [map_sub, map_smul] using this
  have k1 := k 1
  have k2 := k' 1
  have k3 := k Complex.I
  have k4 := k' Complex.I
  simp only [one_smul] at k1 k2
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ), inner_eq_sum_norm_sq_div_four (𝕜 := ℂ)]
  simp only [RCLike.I_to_complex, k1, k2, k3, k4]

/-- **The moved vector is near.** -/
theorem SU_sub_le {s : ℝ} (hs : |s| < s₀) (u : QU N 1) : ‖embU N 1 (hc.SU j hs.le u) - embU N 1 (h.mulQ u)‖ ≤ 2 * C * |s| * √(∑ b, ‖gradU j b (h.mulQ u)‖ ^ 2) := by
  have hcl : IsClosed {u : QU N 1 | ‖embU N 1 (hc.SU j hs.le u) - embU N 1 (h.mulQ u)‖ ≤ 2 * C * |s| * √(∑ b, ‖gradU j b (h.mulQ u)‖ ^ 2)} := isClosed_le (by fun_prop) (by fun_prop)
  refine (dense_toQU (N := N) 1).induction_on (p := fun u => ‖embU N 1 (hc.SU j hs.le u) - embU N 1 (h.mulQ u)‖ ≤ 2 * C * |s| * √(∑ b, ‖gradU j b (h.mulQ u)‖ ^ 2)) u hcl fun F => ?_
  have h1 := shC_sub_le hc.one j hc.roomK hc.const F hs (h00 := hc.zero_le)
  rw [shC_zero hc j h] at h1
  rw [SU_toQU hc j h hs.le F, core_grad hc j h F j, h.mulQ_toQU]
  refine h1.trans (le_of_eq (by ring))

/-! ## 2. The derivative -/

/-- The path of the moved function. -/
def Cut.pth (F : CoreU (N + 1)) (s : ℝ) : HU N := open Classical in if hs : |s| ≤ s₀ then stU (shC hc.one j hc.roomK hs F) else 0

theorem pth_eq (F : CoreU (N + 1)) {s : ℝ} (hs : |s| ≤ s₀) : hc.pth j F s = stU (shC hc.one j hc.roomK hs F) := dif_pos hs

theorem pth_deriv (F : CoreU (N + 1)) : ∃ Kf : Set (Cf N), HasDerivAt (hc.pth j F) (gS Kf (dmv α β j (VF χ j F.1) 0)) 0 ∧ ‖gS Kf (dmv α β j (VF χ j F.1) 0)‖ ^ 2 ≤ 2 * C ^ 2 * ∫ z, gden j (VF χ j F.1) z ∂volN (N + 1) := by
  obtain ⟨Kf, hK, hKj, h0⟩ := exists_cpt hc.one j hc.roomK F
  have hs0 : |(0 : ℝ)| < s₀ := by rw [abs_zero]; exact hc.pos
  refine ⟨Kf, (shC_deriv hc.one j hc.roomK F hK hKj h0 hs0).congr_of_eventuallyEq ?_, dmv_size hc.one j hc.roomK hc.const F hK hKj h0 hs0.le⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc.pos] with s hs
  have hs : |s| ≤ s₀ := by rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs; exact hs.le
  rw [pth_eq hc j F hs]
  exact stU_shC hc.one j hc.roomK F hs hK hKj fun z hz => (h0 s hs z hz).1

theorem pth_diff (F : CoreU (N + 1)) : HasDerivAt (hc.pth j F) (deriv (hc.pth j F) 0) 0 := by
  obtain ⟨Kf, h1, -⟩ := pth_deriv hc j F
  exact h1.differentiableAt.hasDerivAt

/-- The derivative on the core. -/
def Cut.dC : CoreU (N + 1) →ₗ[ℂ] HU N where
  toFun F := deriv (hc.pth j F) 0
  map_add' F G := by
    have e : hc.pth j (F + G) = fun s => hc.pth j F s + hc.pth j G s := by
      funext s
      by_cases hs : |s| ≤ s₀
      · rw [pth_eq hc j _ hs, pth_eq hc j _ hs, pth_eq hc j _ hs, map_add, map_add]
      · rw [Cut.pth, Cut.pth, Cut.pth, dif_neg hs, dif_neg hs, dif_neg hs, add_zero]
    rw [e]; exact ((pth_diff hc j F).add (pth_diff hc j G)).deriv
  map_smul' c F := by
    have e : hc.pth j (c • F) = fun s => c • hc.pth j F s := by
      funext s
      by_cases hs : |s| ≤ s₀
      · rw [pth_eq hc j _ hs, pth_eq hc j _ hs, map_smul, map_smul]
      · rw [Cut.pth, Cut.pth, dif_neg hs, dif_neg hs, smul_zero]
    rw [e]; exact ((pth_diff hc j F).const_smul c).deriv

theorem dC_le (F : CoreU (N + 1)) : ‖hc.dC j F‖ ^ 2 ≤ 2 * C ^ 2 * ∑ b, ‖gradU j b (h.mulQ (toQU 1 F))‖ ^ 2 := by
  obtain ⟨Kf, h1, h2⟩ := pth_deriv hc j F
  rw [core_grad hc j h F j]
  show ‖deriv (hc.pth j F) 0‖ ^ 2 ≤ _
  rw [h1.deriv]; exact h2

theorem grad_le_norm (i : Fin (N + 1)) (u : QU N 1) : ∑ b, ‖gradU i b u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have h1 := Finset.single_le_sum (f := fun i => ∑ b, ‖gradU i b u‖ ^ 2) (fun i _ => Finset.sum_nonneg fun b _ => by positivity) (Finset.mem_univ i)
  have h2 := norm_parts u
  have h3 : 0 ≤ ∑ i, ‖gapC N i u‖ ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have h4 := sq_nonneg ‖embU N 1 u‖
  have h1 : ∑ b, ‖gradU i b u‖ ^ 2 ≤ ∑ i, ∑ b, ‖gradU i b u‖ ^ 2 := h1
  linarith

theorem dC_bound (F : CoreU (N + 1)) : ‖hc.dC j F‖ ≤ 2 * C * ‖h.mulQ‖ * ‖toQU 1 F‖ := by
  have hC := hc.const
  refine le_of_sq_le_sq ((dC_le hc j h F).trans ?_) (by positivity)
  have h1 := (grad_le_norm j (h.mulQ (toQU 1 F))).trans (pow_le_pow_left₀ (norm_nonneg _) (h.mulQ.le_opNorm _) 2)
  calc _ ≤ 2 * C ^ 2 * (‖h.mulQ‖ * ‖toQU 1 F‖) ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (2 * C * ‖h.mulQ‖ * ‖toQU 1 F‖) ^ 2 := by
      have : 0 ≤ C ^ 2 * (‖h.mulQ‖ * ‖toQU 1 F‖) ^ 2 := by positivity
      nlinarith

/-- **The derivative along the motion**, a bounded map from the form domain into the states. -/
def Cut.DU : QU N 1 →L[ℂ] HU N := (hc.dC j).extendOfNorm (toQU 1)

include h in
theorem DU_toQU (F : CoreU (N + 1)) : hc.DU j (toQU 1 F) = hc.dC j F := LinearMap.extendOfNorm_eq (f := hc.dC j) (e := toQU 1) (dense_toQU 1) ⟨_, dC_bound hc j h⟩ F

/-- **Its size is that of the gradient.** -/
theorem DU_le (u : QU N 1) : ‖hc.DU j u‖ ^ 2 ≤ 2 * C ^ 2 * ∑ b, ‖gradU j b (h.mulQ u)‖ ^ 2 := by
  have hcl : IsClosed {u : QU N 1 | ‖hc.DU j u‖ ^ 2 ≤ 2 * C ^ 2 * ∑ b, ‖gradU j b (h.mulQ u)‖ ^ 2} := isClosed_le (by fun_prop) (by fun_prop)
  exact (dense_toQU (N := N) 1).induction_on (p := fun u => ‖hc.DU j u‖ ^ 2 ≤ 2 * C ^ 2 * ∑ b, ‖gradU j b (h.mulQ u)‖ ^ 2) u hcl fun F => by rw [DU_toQU hc j h]; exact dC_le hc j h F

/-- The quotient of the moved vector, `0` where there is no room. -/
def Cut.quo (u : QU N 1) (s : ℝ) : HU N := open Classical in if hs : |s| ≤ s₀ then ((s : ℂ)⁻¹) • (embU N 1 (hc.SU j hs u) - embU N 1 (hc.SU j hc.zero_le u)) else 0

theorem quo_eq (u : QU N 1) {s : ℝ} (hs : |s| ≤ s₀) : hc.quo j u s = ((s : ℂ)⁻¹) • (embU N 1 (hc.SU j hs u) - embU N 1 (h.mulQ u)) := by rw [Cut.quo, dif_pos hs, SU_zero hc j h]

theorem quo_sub (u v : QU N 1) (s : ℝ) : hc.quo j (u - v) s = hc.quo j u s - hc.quo j v s := by
  unfold Cut.quo
  split_ifs
  · simp only [map_sub]; module
  · rw [sub_zero]

theorem quo_le (u : QU N 1) {s : ℝ} (hs : |s| < s₀) : ‖hc.quo j u s‖ ≤ 2 * C * ‖h.mulQ‖ * ‖u‖ := by
  have hC := hc.const
  rw [quo_eq hc j h u hs.le, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  have h1 := SU_sub_le hc j h hs u
  have h2 : √(∑ b, ‖gradU j b (h.mulQ u)‖ ^ 2) ≤ ‖h.mulQ‖ * ‖u‖ := Real.sqrt_le_iff.2 ⟨by positivity, (grad_le_norm j _).trans (pow_le_pow_left₀ (norm_nonneg _) (h.mulQ.le_opNorm _) 2)⟩
  rcases (abs_nonneg s).eq_or_lt with h0 | h0
  · have h00 : |s|⁻¹ = 0 := by rw [← h0, inv_zero]
    rw [h00, zero_mul]; positivity
  · rw [inv_mul_le_iff₀ h0]
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * C * |s| by positivity)
    linarith

include h in
/-- **The quotients tend to the derivative**, for every vector of the form domain. -/
theorem tendsto_DU (u : QU N 1) : Tendsto (hc.quo j u) (𝓝[≠] 0) (𝓝 (hc.DU j u)) := by
  have hC := hc.const
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * C * ‖h.mulQ‖ + ‖hc.DU j‖ + 1 := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨F, hF⟩ := Metric.denseRange_iff.1 (dense_toQU (N := N) 1) u (ε / (4 * M)) (by positivity)
  rw [dist_eq_norm] at hF
  have h1 := (hasDerivAt_iff_tendsto_slope.1 (pth_diff hc j F))
  have h2 := Metric.tendsto_nhds.1 h1 (ε / 2) (by positivity)
  have h3 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), |s| < s₀ := nhdsWithin_le_nhds (by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc.pos] with s hs
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hs)
  filter_upwards [h2, h3] with s a b
  have e1 : slope (hc.pth j F) 0 s = hc.quo j (toQU 1 F) s := by
    rw [slope_def_module, sub_zero, pth_eq hc j F b.le, pth_eq hc j F hc.zero_le, quo_eq hc j h _ b.le, SU_toQU hc j h, shC_zero hc j h, h.mulQ_toQU, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    push_cast; rfl
  rw [e1, dist_eq_norm] at a
  rw [dist_eq_norm]
  have e2 : hc.quo j u s - hc.DU j u = hc.quo j (u - toQU 1 F) s + (hc.quo j (toQU 1 F) s - hc.dC j F) - hc.DU j (u - toQU 1 F) := by rw [quo_sub, map_sub, DU_toQU hc j h]; abel
  have b1 := quo_le hc j h (u - toQU 1 F) b
  have b2 := (hc.DU j).le_opNorm (u - toQU 1 F)
  have b3 : ‖hc.quo j (toQU 1 F) s - hc.dC j F‖ < ε / 2 := a
  have b4 : M * ‖u - toQU 1 F‖ ≤ ε / 4 := by
    have := (lt_div_iff₀ (by positivity)).1 hF
    nlinarith
  rw [e2]
  refine (norm_sub_le _ _).trans_lt ((add_le_add_left (norm_add_le _ _) _).trans_lt ?_)
  have : M * ‖u - toQU 1 F‖ = 2 * C * ‖h.mulQ‖ * ‖u - toQU 1 F‖ + ‖hc.DU j‖ * ‖u - toQU 1 F‖ + ‖u - toQU 1 F‖ := by rw [hM]; ring
  have := norm_nonneg (u - toQU 1 F)
  linarith

/-- **The derivative is antisymmetric.** -/
theorem DU_anti (a b : QU N 1) : ⟪hc.DU j a, embU N 1 (h.mulQ b)⟫_ℂ = -⟪embU N 1 (h.mulQ a), hc.DU j b⟫_ℂ := by
  have ne : (𝓝[≠] (0 : ℝ)).NeBot := inferInstance
  have t1 := (tendsto_DU hc j h a).inner (𝕜 := ℂ) (tendsto_const_nhds (x := embU N 1 (h.mulQ b)))
  have t2 := (tendsto_const_nhds (x := embU N 1 (h.mulQ a)) (f := 𝓝[≠] (0 : ℝ))).inner (𝕜 := ℂ) (tendsto_DU hc j h b)
  have t3 : Tendsto (fun s : ℝ => (s : ℂ) * ⟪hc.quo j a s, hc.quo j b s⟫_ℂ) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
      have : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝 0) (𝓝 ((0 : ℝ) : ℂ)) := Complex.continuous_ofReal.tendsto 0
      rw [Complex.ofReal_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using h0.mul ((tendsto_DU hc j h a).inner (𝕜 := ℂ) (tendsto_DU hc j h b))
  have key : ∀ᶠ s : ℝ in 𝓝[≠] 0, ⟪hc.quo j a s, embU N 1 (h.mulQ b)⟫_ℂ + ⟪embU N 1 (h.mulQ a), hc.quo j b s⟫_ℂ + (s : ℂ) * ⟪hc.quo j a s, hc.quo j b s⟫_ℂ = 0 := by
    have h3 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), |s| < s₀ := nhdsWithin_le_nhds (by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc.pos] with s hs
      rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hs)
    filter_upwards [h3, self_mem_nhdsWithin] with s hs hne
    have hne' : (s : ℂ) ≠ 0 := by exact_mod_cast hne
    have k := SU_inner hc j h hs.le a b
    simp only [quo_eq hc j h _ hs.le, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, map_inv₀, Complex.conj_ofReal, k]
    field_simp
    ring
  have t4 := tendsto_nhds_unique ((t1.add t2).add t3) (tendsto_const_nhds.congr' (key.mono fun s hs => hs.symm))
  rw [add_zero] at t4
  exact eq_neg_of_add_eq_zero_left t4

/-! ## 3. The law -/

theorem en_sub (ε : ℝ) (a v : QU N 1) : en ε a = en ε v + 2 * (frm ε (a - v) v).re + en ε (a - v) := by
  have k : ∀ x y : HU N, ‖x‖ ^ 2 = ‖y‖ ^ 2 + 2 * (⟪x - y, y⟫_ℂ).re + ‖x - y‖ ^ 2 := fun x y => by
    have h1 := norm_add_sq (𝕜 := ℂ) (x - y) y
    rw [sub_add_cancel] at h1
    have h2 : RCLike.re ⟪x - y, y⟫_ℂ = (⟪x - y, y⟫_ℂ).re := rfl
    rw [h1, h2]; ring
  have k1 : ∀ i b, ‖gradU i b a‖ ^ 2 = ‖gradU i b v‖ ^ 2 + 2 * (⟪gradU i b (a - v), gradU i b v⟫_ℂ).re + ‖gradU i b (a - v)‖ ^ 2 := fun i b => by rw [map_sub]; exact k _ _
  have k2 : ∀ i, ‖gapC N i a‖ ^ 2 = ‖gapC N i v‖ ^ 2 + 2 * (⟪gapC N i (a - v), gapC N i v⟫_ℂ).re + ‖gapC N i (a - v)‖ ^ 2 := fun i => by rw [map_sub]; exact k _ _
  rw [en, en, en, frm, Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum, Complex.re_sum]
  simp only [k1, k2, Finset.sum_add_distrib, ← Finset.mul_sum, Complex.re_sum]
  ring

/-- **The law of the current at the point `j`.** -/
theorem law {B' : ℝ} (h' : ∀ i z, ‖h.lp i z‖ ≤ B') {ε : ℝ} (hε : 0 ≤ ε) {u : QU N 1} {g : HU N} (hu : ∀ w, frm ε w u = ⟪embU N 1 w, g⟫_ℂ) :
    2 * (⟪hc.DU j u, bmul h.fn B h.fn_le g + h.cm h' u⟫_ℂ).re = -(ε * wq (hc.wD j) _ (wD_le hc j) (h.mulQ u)) := by
  obtain ⟨g', hg'⟩ : ∃ g', g' = bmul h.fn B h.fn_le g + h.cm h' u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = h.mulQ u := ⟨_, rfl⟩
  rw [← hg', ← hv]
  have hfr : ∀ w, frm ε w v = ⟪embU N 1 w, g'⟫_ℂ := fun w => by
    rw [hv, frm_mul h h', hu, h.mulQ_none, bmul_symm _ _ h.fn_real, hg', inner_add_right]
  -- the weights of the quotient
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℝ, p = fun s => 2 * (⟪hc.quo j u s, g'⟫_ℂ).re := ⟨_, rfl⟩
  have tp : Tendsto p (𝓝[≠] 0) (𝓝 (2 * (⟪hc.DU j u, g'⟫_ℂ).re)) := by
    rw [hp]; exact ((Complex.continuous_re.tendsto _).comp ((tendsto_DU hc j h u).inner (𝕜 := ℂ) tendsto_const_nhds)).const_mul 2
  let w : ℝ → C(Cf N, ℂ) := fun s => open Classical in if |s| ≤ s₀ then ⟨fun z => ((s⁻¹ : ℝ) : ℂ) * (hc.wS j s z - hc.wS j 0 z), by fun_prop⟩ else 0
  have hw : ∀ s z, ‖w s z‖ ≤ BN N C s₀ := fun s z => by
    have hB := BN_nonneg (N := N) hc
    simp only [w]
    split_ifs with hs
    · show ‖((s⁻¹ : ℝ) : ℂ) * (hc.wS j s z - hc.wS j 0 z)‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv]
      rcases (abs_nonneg s).eq_or_lt with h0 | h0
      · rw [← h0, inv_zero, zero_mul]; exact hB
      · rw [inv_mul_le_iff₀ h0, mul_comm]; exact wS_sub hc j hs z
    · show ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]; exact hB
  let wm : C(Cf N, ℂ) := -hc.wD j
  have hwm : ∀ z, ‖wm z‖ ≤ BN N C s₀ := fun z => by show ‖-hc.wD j z‖ ≤ _; rw [norm_neg]; exact wD_le hc j z
  have near : ∀ᶠ s in 𝓝[≠] (0 : ℝ), |s| < s₀ := nhdsWithin_le_nhds (by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc.pos] with s hs
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at hs)
  have tw : Tendsto (fun s => wq (w s) _ (hw s) v) (𝓝[≠] 0) (𝓝 (wq wm _ hwm v)) := by
    refine tendsto_wq hw hwm (fun z => ?_) v
    refine (hasDerivAt_iff_tendsto_slope.1 (wS_deriv hc j z)).congr' ?_
    filter_upwards [near] with s hs
    simp only [w, if_pos hs.le]
    rw [slope_def_module, sub_zero, RCLike.real_smul_eq_coe_smul (K := ℂ)]; rfl
  have em : wq wm _ hwm v = -wq (hc.wD j) _ (wD_le hc j) v := by
    have z0 : ∀ z, ‖(0 : C(Cf N, ℂ)) z‖ ≤ 0 := fun z => by show ‖(0 : ℂ)‖ ≤ 0; rw [norm_zero]
    have h0 : wq (0 : C(Cf N, ℂ)) 0 z0 v = 0 := by have := wq_le z0 v; rw [zero_mul] at this; exact abs_nonpos_iff.1 this
    have := wq_lin (wD_le hc j) z0 hwm (a := -1) (fun z => by show -hc.wD j z = _ * (_ - (0 : ℂ)); push_cast; ring) v
    rw [this, h0]; ring
  -- the comparison of the energies
  have cmp : ∀ s, |s| < s₀ → s ≠ 0 → (0 < s → p s ≤ ε * wq (w s) _ (hw s) v) ∧ (s < 0 → ε * wq (w s) _ (hw s) v ≤ p s) := fun s hs hne => by
    obtain ⟨a, ha⟩ : ∃ a, a = hc.SU j hs.le u := ⟨_, rfl⟩
    have e1 := en_sub ε a v
    have e2 : en ε a - en ε v = ε * (wq (hc.wS j s) _ (wS_le hc j hs.le) v - wq (hc.wS j 0) _ (wS_le hc j hc.zero_le) v) := by
      have b1 : ∑ i, ‖gapC N i v‖ ^ 2 = wq (hc.wS j 0) _ (wS_le hc j hc.zero_le) v := by
        have := SU_pot hc j h hc.zero_le u
        rwa [SU_zero hc j h, ← hv] at this
      have b2 : ∑ i, ‖gapC N i a‖ ^ 2 = wq (hc.wS j s) _ (wS_le hc j hs.le) v := by rw [ha, hv]; exact SU_pot hc j h hs.le u
      have b3 : ∑ i, ∑ b, ‖gradU i b a‖ ^ 2 = ∑ i, ∑ b, ‖gradU i b v‖ ^ 2 := Finset.sum_congr rfl fun i _ => by rw [ha, hv]; exact SU_grad hc j h hs.le u i
      rw [en, en, b3, b2, b1]; ring
    have e3 : wq (w s) _ (hw s) v = s⁻¹ * (wq (hc.wS j s) _ (wS_le hc j hs.le) v - wq (hc.wS j 0) _ (wS_le hc j hc.zero_le) v) :=
      wq_lin (wS_le hc j hs.le) (wS_le hc j hc.zero_le) (hw s) (fun z => by simp only [w, if_pos hs.le]; rfl) v
    have e4 : p s = s⁻¹ * (2 * (frm ε (a - v) v).re) := by
      rw [hp, hfr]
      show 2 * (⟪hc.quo j u s, g'⟫_ℂ).re = _
      rw [quo_eq hc j h u hs.le, inner_smul_left, map_inv₀, Complex.conj_ofReal, ← Complex.ofReal_inv, Complex.re_ofReal_mul, map_sub, ha, hv]; ring
    have e5 := en_nonneg hε (a - v)
    have e6 : 2 * (frm ε (a - v) v).re ≤ ε * (wq (hc.wS j s) _ (wS_le hc j hs.le) v - wq (hc.wS j 0) _ (wS_le hc j hc.zero_le) v) := by rw [← e2]; linarith
    have e7 : ε * wq (w s) _ (hw s) v = s⁻¹ * (ε * (wq (hc.wS j s) _ (wS_le hc j hs.le) v - wq (hc.wS j 0) _ (wS_le hc j hc.zero_le) v)) := by rw [e3]; ring
    rw [e4, e7]
    exact ⟨fun h0 => mul_le_mul_of_nonneg_left e6 (inv_nonneg.2 h0.le), fun h0 => mul_le_mul_of_nonpos_left e6 (inv_nonpos.2 h0.le)⟩
  have tw' := tw.const_mul ε
  rw [em] at tw'
  have hpos : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun s hs => ne_of_gt hs
  have hneg : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun s hs => ne_of_lt hs
  have i1 : 2 * (⟪hc.DU j u, g'⟫_ℂ).re ≤ ε * -wq (hc.wD j) _ (wD_le hc j) v := le_of_tendsto_of_tendsto (tp.mono_left hpos) (tw'.mono_left hpos) (by
    filter_upwards [hpos near, self_mem_nhdsWithin] with s hs h0 using (cmp s hs (ne_of_gt h0)).1 h0)
  have i2 : ε * -wq (hc.wD j) _ (wD_le hc j) v ≤ 2 * (⟪hc.DU j u, g'⟫_ℂ).re := le_of_tendsto_of_tendsto (tw'.mono_left hneg) (tp.mono_left hneg) (by
    filter_upwards [hneg near, self_mem_nhdsWithin] with s hs h0 using (cmp s hs (ne_of_lt h0)).2 h0)
  linarith

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.tendsto_DU
#print axioms RH.GravityLaw.UnfoldedOnly.DU_anti
#print axioms RH.GravityLaw.UnfoldedOnly.law
