import Vendor.Whole.Jan01.CrystalStep.ChainForm
import Vendor.Whole.Dec29.TwistedTorus.Orbit

/-!
# The traces of the quantum step as the coupling goes to zero

* `GG r`: what fixes the axes of the chain: the four numbers at the first layer, and a penalty away from the flux. `exists_r`: with the cost it vanishes only at the flux.
* `fixed_limit`: Laplace's method for the cost with the axes fixed.
* `centre_limit`: the average over the axes of `e^{−β GG}`, near the flux: three places in `SU(3)` count, the centre.
* **`trace_limit`**: `∫ e^{−β SS 0}`, scaled, tends to `3 I₁/I₀`, two Gaussian integrals over the colours.
* **`twist_small`**: with a turn in the chain the integral is below `e^{−β δ}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CrystalStep

open MeasureTheory StatementsV3 Real Filter Topology Metric RH.TwistedTorus
open scoped ComplexConjugate

variable {m : ℕ}

theorem decay3 (k n : ℕ) {c : ℝ} (hc : 0 < c) : Tendsto (fun β => (√β) ^ k * gm β ^ n * exp (-(β * c))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun β : ℝ => β ^ ((k : ℝ) / 2) * exp (-c * β)) atTop (𝓝 0) := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k : ℝ) / 2) c hc
  have h2 := h1.mul_const (gm 1 ^ n)
  rw [zero_mul] at h2
  refine squeeze_zero' ((eventually_ge_atTop 1).mono fun β hβ => ?_) ((eventually_ge_atTop 1).mono fun β hβ => ?_) h2
  · have := gm_pos (show (0 : ℝ) < β by linarith); positivity
  · have hβ0 : (0 : ℝ) < β := by linarith
    have e1 : (√β) ^ k = β ^ ((k : ℝ) / 2) := by rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hβ0.le]; congr 1; ring
    have h3 : gm β ^ n ≤ gm 1 ^ n := pow_le_pow_left₀ (gm_pos hβ0).le (gm_le hβ) n
    have e2 : exp (-(β * c)) = exp (-c * β) := by congr 1; ring
    rw [e1, e2]
    have h4 : 0 ≤ β ^ ((k : ℝ) / 2) * exp (-c * β) := by positivity
    calc _ = β ^ ((k : ℝ) / 2) * exp (-c * β) * gm β ^ n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 h4

/-- The scale of one factor. -/
def om1 (β : ℝ) : ℝ := (√β) ^ 12 * gm β
theorem om1_pos {β : ℝ} (hβ : 0 < β) : 0 < om1 β := mul_pos (pow_pos (sqrt_pos.2 hβ) _) (gm_pos hβ)

theorem om1_decay (n : ℕ) {c : ℝ} (hc : 0 < c) : Tendsto (fun β => om1 β ^ n * exp (-(β * c))) atTop (𝓝 0) := by
  refine (decay3 (12 * n) n hc).congr fun β => ?_
  unfold om1; rw [mul_pow, ← pow_mul]

/-! ## Fixing the axes -/

/-- Half the squares of the four numbers that fix the axes. -/
def ax (w : Cfg m) : ℝ := 1 / 2 * ∑ c, ‖axF (fun j => en3 (cX w 0 j)) c‖ ^ 2

def oneK : Kap m → FF := fun _ => one3

/-- The penalty away from the flux. -/
def pn (r : ℝ) (w : Cfg m) : ℝ := max 0 (dist (enK w) oneK - r)

/-- **What fixes the axes.** -/
def GG (r : ℝ) (w : Cfg m) : ℝ := ax w + pn r w

theorem ax_nonneg (w : Cfg m) : 0 ≤ ax w := by unfold ax; positivity
theorem pn_nonneg (r : ℝ) (w : Cfg m) : 0 ≤ pn r w := le_max_left _ _
theorem GG_nonneg (r : ℝ) (w : Cfg m) : 0 ≤ GG r w := add_nonneg (ax_nonneg w) (pn_nonneg r w)

theorem continuous_enK : Continuous (enK (κ := Kap m)) := continuous_pi fun k => continuous_en3.comp (continuous_apply k)

theorem continuous_GG (r : ℝ) : Continuous (GG (m := m) r) := by
  have h1 : ∀ c, Continuous fun w : Cfg m => axF (fun j => en3 (cX w 0 j)) c := fun c => by
    have h := (cd_axF (E := Fin 3 → FF) (X := fun x => x) (fun j => contDiff_apply ℝ FF j) c).continuous
    exact h.comp (continuous_pi fun j => continuous_en3.comp (by unfold cX; fun_prop : Continuous fun w : Cfg m => cX w 0 j))
  unfold GG ax pn
  exact (continuous_const.mul (continuous_finsetSum _ fun c _ => (h1 c).norm.pow 2)).add (continuous_const.max ((continuous_enK.dist continuous_const).sub continuous_const))

theorem enK_one : enK (1 : Cfg m) = oneK := funext fun _ => en3_one

theorem isEmbedding_enK : Topology.IsEmbedding (enK (κ := Kap m)) := by
  refine ⟨⟨?_⟩, fun u v h => funext fun k => isEmbedding_en3.injective (congrFun h k)⟩
  rw [Pi.topologicalSpace, Pi.topologicalSpace, induced_iInf]
  refine iInf_congr fun k => ?_
  rw [isEmbedding_en3.eq_induced, induced_compose, induced_compose]; rfl

/-- **For some `r` the cost and what fixes the axes vanish together only at the flux.** -/
theorem exists_r (m : ℕ) : ∃ r : ℝ, 0 < r ∧ ∀ w : Cfg m, SS 0 w = 0 → GG r w = 0 → w = 1 := by
  obtain ⟨O, hO, h⟩ := zero_near (FM_strict (m := m)) FM_zero LFM_inj
  rw [isEmbedding_enK.nhds_eq_comap, mem_comap] at hO
  obtain ⟨t, ht, hsub⟩ := hO
  rw [enK_one] at ht
  obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ht
  refine ⟨r, hr, fun w h1 h2 => h w (hsub (hrt ?_)) ?_⟩
  · have h3 := ax_nonneg w
    have h4 := pn_nonneg r w
    unfold GG at h2
    have h5 : pn r w = 0 := by linarith
    have h6 := le_max_right (0 : ℝ) (dist (enK w) oneK - r)
    unfold pn at h5
    rw [mem_closedBall]; linarith
  · have h3 := ax_nonneg w
    have h4 := pn_nonneg r w
    unfold GG at h2
    have h5 : ax w = 0 := by linarith
    have h6 := SS_sq w
    unfold ax at h5
    rw [h1, h5] at h6
    have h7 : ∑ k, ‖FM (enK w) k‖ ^ 2 = 0 := by linarith
    funext k
    have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h7 k (Finset.mem_univ k)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

theorem pn_near {r : ℝ} (hr : 0 < r) : ∀ᶠ w in 𝓝 (1 : Cfg m), pn r w = 0 := by
  have h : Tendsto (fun w : Cfg m => dist (enK w) oneK) (𝓝 1) (𝓝 0) := by
    have := (continuous_enK.dist (continuous_const (y := (oneK : Kap m → FF)))).tendsto (1 : Cfg m)
    simpa [enK_one] using this
  exact (h.eventually (gt_mem_nhds hr)).mono fun w hw => max_eq_left (by linarith)

/-- The Gaussian integral of the chain in the eight colours. -/
def I1 (m : ℕ) : ℝ := ∫ ξ : Kap m → Col, exp (-∑ c, qC c (gC ξ c) (wC ξ c))
/-- And of the axes. -/
def I0 : ℝ := ∫ ξ : Col, exp (-(1 / 2 * ∑ c, ‖ξ c‖ ^ 2))

attribute [local irreducible] qC in
theorem continuous_form : Continuous fun ξ : Kap m → Col => ∑ c, qC c (gC ξ c) (wC ξ c) := by
  refine continuous_finsetSum _ fun c _ => ?_
  have h1 : Continuous fun ξ : Kap m → Col => gC ξ c := by unfold gC; fun_prop
  have h2 : Continuous fun ξ : Kap m → Col => wC ξ c := by unfold wC; fun_prop
  have h3 : Continuous fun ξ : Kap m → Col => (gC ξ c, wC ξ c) := h1.prodMk h2
  exact (continuous_qC c).comp h3

/-- **Laplace's method with the axes fixed.** -/
theorem fixed_limit {r : ℝ} (hr : 0 < r) (hz : ∀ w : Cfg m, SS 0 w = 0 → GG r w = 0 → w = 1) :
    Tendsto (fun β => om1 β ^ Fintype.card (Kap m) * ∫ w : Cfg m, exp (-(β * (SS 0 w + GG r w))) ∂hQ (Kap m)) atTop (𝓝 (cS ^ Fintype.card (Kap m) * I1 m)) := by
  have h := haar_fixed (κ := Kap m) (Φ := fun w => SS 0 w + GG r w) ((continuous_SS 0).add (continuous_GG r)) (fun w => add_nonneg (SS_nonneg 0 w) (GG_nonneg r w))
    (fun w h => hz w (by linarith [SS_nonneg 0 w, GG_nonneg r w]) (by linarith [SS_nonneg 0 w, GG_nonneg r w])) FM_strict FM_zero
    ((pn_near hr).mono fun w hw => by rw [← SS_sq w]; unfold GG; rw [hw, add_zero]; rfl) LFM_inj
  have e : ∫ h, exp (-Q1 (LFM (m := m)) h) = cS ^ Fintype.card (Kap m) * I1 m := by
    rw [I1, ← gauss_split continuous_form]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    show exp _ = exp _
    congr 2
    unfold Q1
    rw [Fintype.sum_sum_type, mul_add, ← sum_LFM]
    have h2 : ∀ i, io (pr (DF (h i))) = DF (h i) := fun i => io_pr (DF_skew (h i)) (DF_trace (h i))
    congr 1
    · simp only [h2, L1_inl]
    · rw [Fintype.sum_prod_type]
      congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [L1_inr, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rwa [e] at h

/-! ## The average over the axes -/

theorem gA_gA (g h : SUN 3) (w : Cfg m) : gA g (gA h w) = gA (g * h) w := by
  funext q
  rcases q with q | p
  · show g * (h * cc w * h⁻¹) * g⁻¹ = g * h * cc w * (g * h)⁻¹; group
  · show g * (h * w (Sum.inr p) * (ta p.2.succ h)⁻¹) * (ta p.2.succ g)⁻¹ = g * h * w (Sum.inr p) * (ta p.2.succ (g * h))⁻¹; rw [ta_mul]; group

theorem gA_ce (k : ZMod 3) (w : Cfg m) : gA (ce k) w = w := by
  funext q
  rcases q with q | p
  · show ce k * cc w * (ce k)⁻¹ = cc w; rw [ce_comm]; group
  · exact congrFun (ga_ce k fun j => w (Sum.inr (p.1, j))) p.2

theorem gA_one' (w : Cfg m) : gA 1 w = w := by rw [← ce_zero, gA_ce]

theorem continuous_gA : Continuous fun p : SUN 3 × Cfg m => gA p.1 p.2 := by
  have h := fun i => continuous_ta i
  refine continuous_pi fun q => ?_
  rcases q with q | p
  · show Continuous fun p : SUN 3 × Cfg m => p.1 * p.2 (Sum.inl ()) * p.1⁻¹; fun_prop
  · show Continuous fun x : SUN 3 × Cfg m => x.1 * x.2 (Sum.inr p) * (ta p.2.succ x.1)⁻¹; fun_prop

theorem mp_gA (g : SUN 3) : MeasurePreserving (gA (m := m) g) (hQ (Kap m)) (hQ (Kap m)) := by
  have h := measurePreserving_pi (fun _ : Kap m => sunHaar 3) (fun _ : Kap m => sunHaar 3) (f := fun q v => Sum.elim (fun _ : Unit => g * v * g⁻¹) (fun p : (Fin (m + 1) ⊕ Fin (m + 1)) × Fin 3 => g * v * (ta p.2.succ g)⁻¹) q) fun q => by
    rcases q with q | p <;> exact mp_both _ _
  have e : (fun (w : Cfg m) (q : Kap m) => Sum.elim (fun _ : Unit => g * w q * g⁻¹) (fun p : (Fin (m + 1) ⊕ Fin (m + 1)) × Fin 3 => g * w q * (ta p.2.succ g)⁻¹) q) = gA g := by
    funext w q; rcases q with q | p <;> rfl
  rwa [e] at h

theorem continuous_fA (p : ZMod 3 × ZMod 3) : Continuous (fA (m := m) p) := by
  refine continuous_pi fun q => ?_
  rcases q with q | q
  · show Continuous fun w : Cfg m => ce p.2 * w (Sum.inl ()); fun_prop
  · show Continuous fun w : Cfg m => ce ((![p.1, 0, 0] : Fin 3 → ZMod 3) q.2) * w (Sum.inr q); fun_prop

theorem mp_fA (p : ZMod 3 × ZMod 3) : MeasurePreserving (fA (m := m) p) (hQ (Kap m)) (hQ (Kap m)) := by
  have h := measurePreserving_pi (fun _ : Kap m => sunHaar 3) (fun _ : Kap m => sunHaar 3) (f := fun q v => Sum.elim (fun _ : Unit => ce p.2 * v) (fun q : (Fin (m + 1) ⊕ Fin (m + 1)) × Fin 3 => ce ((![p.1, 0, 0] : Fin 3 → ZMod 3) q.2) * v) q) fun q => by
    rcases q with q | q <;> exact measurePreserving_mul_left _ _
  have e : (fun (w : Cfg m) (q : Kap m) => Sum.elim (fun _ : Unit => ce p.2 * w q) (fun q' : (Fin (m + 1) ⊕ Fin (m + 1)) × Fin 3 => ce ((![p.1, 0, 0] : Fin 3 → ZMod 3) q'.2) * w q) q) = fA p := by
    funext w q; rcases q with q | q <;> rfl
  rwa [e] at h

/-- The eight real parts of what fixes the axes, after a change of axes `M`. -/
def F8 (z : FF × (Fin 3 → FF)) : I8 → ℝ := fun k => (![(axF (gaM z.1 z.2) k.1).re, (axF (gaM z.1 z.2) k.1).im] : Fin 2 → ℝ) k.2

theorem cd_F8 : ContDiff ℝ 1 F8 := by
  have h := fun c => cd_axF (X := fun z : FF × (Fin 3 → FF) => gaM z.1 z.2) (fun j => cd_gaM contDiff_fst (fun j => (contDiff_apply ℝ FF j).comp contDiff_snd) j) c
  refine contDiff_pi.2 fun k => ?_
  obtain ⟨c, s⟩ := k
  fin_cases s
  · exact Complex.reCLM.contDiff.comp (h c)
  · exact Complex.imCLM.contDiff.comp (h c)

def one3Q : Fin 3 → FF := fun _ => one3
def LF8 : FF × (Fin 3 → FF) →L[ℝ] (I8 → ℝ) := fderiv ℝ F8 (one3, one3Q)
theorem F8_strict : HasStrictFDerivAt F8 LF8 (one3, one3Q) := cd_F8.contDiffAt.hasStrictFDerivAt one_ne_zero

theorem lg_shift (c : Fin 4) (γ : ℂ) : lg c (fun j => (1 - al j.succ c) * γ) = γ := by
  have h := mX_shift c 0 γ
  rw [zero_add, map_zero] at h
  have e : (fun j : Fin 3 => (0 : T3) j + (1 - al j.succ c) * γ) = fun j => (1 - al j.succ c) * γ := funext fun j => by rw [Pi.zero_apply, zero_add]
  rw [e] at h
  rw [h, lg_mX, Pi.single_eq_same]

/-- **The derivative along a change of axes is the change itself.** -/
theorem LF8_io (ξ : Col) (k : I8) : LF8 (io ξ, 0) k = (![(ξ k.1).re, (ξ k.1).im] : Fin 2 → ℝ) k.2 := by
  have hl : HasDerivAt (fun s : ℝ => one3 + s • io ξ) (io ξ) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (io ξ)).const_add one3
    simpa using this
  have h0 : one3 + (0 : ℝ) • io ξ = one3 := by rw [zero_smul, add_zero]
  have hline : HasDerivAt (fun s : ℝ => F8 (one3 + s • io ξ, one3Q)) (LF8 (io ξ, 0)) 0 := by
    have h2 : HasFDerivAt F8 LF8 ((fun s : ℝ => (one3 + s • io ξ, one3Q)) 0) := by
      show HasFDerivAt F8 LF8 (one3 + (0 : ℝ) • io ξ, one3Q); rw [h0]; exact F8_strict.hasFDerivAt
    have hp : HasDerivAt (fun s : ℝ => ((one3 + s • io ξ, one3Q) : FF × (Fin 3 → FF))) (io ξ, 0) 0 := hl.prodMk (hasDerivAt_const (0 : ℝ) one3Q)
    exact h2.comp_hasDerivAt (0 : ℝ) hp
  have hax : ∀ c, HasDerivAt (fun s : ℝ => axF (gaM (one3 + s • io ξ) one3Q) c) (ξ c) 0 := fun c => by
    have hg : ∀ j, HasDerivAt (fun s : ℝ => gaM (one3 + s • io ξ) one3Q j) (io fun c => (1 - al j.succ c) * ξ c) 0 := fun j => by
      have h1 := ld_mu hl (hasDerivAt_const (0 : ℝ) one3) h0 rfl
      have h2 := ld_hh (ld_tm j.succ hl)
      have h3 := ld_mu h1 h2 (by show mu (one3 + (0 : ℝ) • io ξ) one3 = one3; rw [h0, mu_one]) (by rw [h0, tm_one, hh_one])
      rw [tm_io, hh_io, add_zero, ← map_neg, ← map_add] at h3
      have e3 : ξ + -(fun c => al j.succ c * ξ c) = fun c => (1 - al j.succ c) * ξ c := by
        funext c; show ξ c + -(al j.succ c * ξ c) = _; ring
      rw [e3] at h3
      exact h3
    have h4 : ∀ j, HasDerivAt (fun s : ℝ => pr (gaM (one3 + s • io ξ) one3Q j - one3) c) ((1 - al j.succ c) * ξ c) 0 := fun j => by
      have h5 := pr.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hg j).sub_const one3)
      rw [pr_io] at h5
      exact hasDerivAt_pi.1 h5 c
    have h6 : HasDerivAt (fun s : ℝ => axF (gaM (one3 + s • io ξ) one3Q) c) (lg c fun j => (1 - al j.succ c) * ξ c) 0 := by
      unfold axF lg
      exact ((HasDerivAt.fun_sum fun j _ => (h4 j).const_mul _).neg).div_const _
    rwa [lg_shift] at h6
  have h7 := hasDerivAt_pi.1 hline k
  refine h7.unique ?_
  obtain ⟨c, s⟩ := k
  fin_cases s
  · exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hax c))
  · exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hax c))

theorem sum_I8 (z : Fin 4 → ℂ) : ∑ k : I8, (![(z k.1).re, (z k.1).im] : Fin 2 → ℝ) k.2 ^ 2 = ∑ c, ‖z c‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

theorem F8_zero : F8 (one3, one3Q) = 0 := by
  have h1 : ∀ c, axF (gaM one3 one3Q) c = 0 := fun c => by
    have h2 : gaM one3 one3Q = fun _ => one3 := funext fun j => by show mu (mu one3 one3) (hh (tm j.succ one3)) = one3; rw [tm_one, hh_one, mu_one, mu_one]
    unfold axF; rw [h2]
    have : (fun _ : Fin 3 => pr (one3 - one3) c) = 0 := funext fun _ => by rw [sub_self, map_zero]; rfl
    rw [this]; simp [lg]
  funext k
  obtain ⟨c, s⟩ := k
  fin_cases s <;> simp [F8, h1]

theorem ax_gA (g : SUN 3) (w : Cfg m) : ax (gA g w) = 1 / 2 * ∑ k, F8 (en3 g, fun j => en3 (cX w 0 j)) k ^ 2 := by
  unfold ax F8
  rw [sum_I8]
  have e : (fun j => en3 (cX (gA g w) 0 j)) = gaM (en3 g) fun j => en3 (cX w 0 j) := funext fun j => by
    show en3 (g * cX w 0 j * (ta j.succ g)⁻¹) = mu (mu (en3 g) (en3 (cX w 0 j))) (hh (tm j.succ (en3 g)))
    rw [en_mul, en_mul, en_inv, en_ta]
  rw [e]

/-- A function positive at a point, on a compact set of the other variable, stays above a constant nearby. -/
theorem tube_low {W G : Type} [TopologicalSpace W] [TopologicalSpace G] {f : W × G → ℝ} (hf : Continuous f) {w₀ : W} {K : Set G} (hK : IsCompact K) (h : ∀ g ∈ K, 0 < f (w₀, g)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ w in 𝓝 w₀, ∀ g ∈ K, c ≤ f (w, g) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, Eventually.of_forall fun w g hg => absurd hg (Set.notMem_empty g)⟩
  · obtain ⟨g₀, hg₀, hmin⟩ := hK.exists_isMinOn hne (hf.comp (Continuous.prodMk_right w₀)).continuousOn
    have h0 := h g₀ hg₀
    refine ⟨f (w₀, g₀) / 2, half_pos h0, ?_⟩
    have h1 : ∀ g ∈ K, ∀ᶠ p in 𝓝 w₀ ×ˢ 𝓝 g, f (w₀, g₀) / 2 < f p := fun g hg => by
      rw [← nhds_prod_eq]
      exact (hf.tendsto (w₀, g)).eventually (lt_mem_nhds (by have : f (w₀, g₀) ≤ f (w₀, g) := hmin hg; linarith))
    have h2 := hK.eventually_forall_of_forall_eventually (P := fun w g => f (w₀, g₀) / 2 < f (w, g)) fun g hg => by rw [nhds_prod_eq]; exact h1 g hg
    exact h2.mono fun w hw g hg => (hw g hg).le

/-- The elements near `1`. -/
def Nr : Set (SUN 3) := {g | dist (en3 g) one3 < 1 / 2}
theorem Nr_open : IsOpen Nr := isOpen_lt (continuous_en3.dist continuous_const) continuous_const

theorem om_far {k : ZMod 3} (hk : k ≠ 0) : 1 < ‖om ^ k.val - 1‖ := by
  have hs := om_sum
  have h3 := om_cube
  have hc := om_conj
  have key : ∀ z : ℂ, z = om ∨ z = om ^ 2 → ‖z - 1‖ ^ 2 = 3 := fun z hz => by
    have h1 : ((‖z - 1‖ ^ 2 : ℝ) : ℂ) = 3 := by
      rw [nsc, map_sub, map_one]
      rcases hz with rfl | rfl
      · rw [hc]; linear_combination h3 - hs
      · rw [map_pow, hc]; linear_combination (om ^ 3 + 1) * h3 - om ^ 2 * 0 - hs - om * h3
    exact_mod_cast h1
  have h2 : ‖om ^ k.val - 1‖ ^ 2 = 3 := by
    refine key _ ?_
    have hv : k.val = 1 ∨ k.val = 2 := by revert hk; revert k; decide
    rcases hv with h | h
    · left; rw [h, pow_one]
    · right; rw [h]
  nlinarith [norm_nonneg (om ^ k.val - 1)]

theorem entry_close {g : SUN 3} (h : dist (en3 g) one3 ≤ 1 / 2) : ‖en3 g 0 0 - 1‖ ≤ 1 / 2 := by
  have h1 := (dist_le_pi_dist (en3 g) one3 0).trans h
  have h2 := (dist_le_pi_dist (en3 g 0) (one3 0) 0).trans h1
  rw [dist_eq_norm] at h2
  exact h2

/-- Two different translates of the neighbourhood by the centre do not meet, nor their closures. -/
theorem centre_apart {g : SUN 3} {k : ZMod 3} (h1 : dist (en3 g) one3 ≤ 1 / 2) (h2 : dist (en3 (ce k * g)) one3 ≤ 1 / 2) : k = 0 := by
  by_contra hk
  have a1 := entry_close h1
  have a2 := entry_close h2
  have e : en3 (ce k * g) 0 0 = om ^ k.val * en3 g 0 0 := by
    show (((ce k : SUN 3) : M3) * (g : M3)) 0 0 = _
    rw [ce_coe, Matrix.smul_mul, Matrix.one_mul]; rfl
  rw [e] at a2
  have hn : ‖om ^ k.val‖ = 1 := by rw [norm_pow, show ‖om‖ = 1 from RH.ColourLattice.norm_centreSU3, one_pow]
  have a3 : ‖om ^ k.val - 1‖ ≤ 1 := by
    have e2 : om ^ k.val - 1 = (om ^ k.val * en3 g 0 0 - 1) - om ^ k.val * (en3 g 0 0 - 1) := by ring
    rw [e2]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hn, one_mul]; linarith
  linarith [om_far hk]

/-- **An integral over `SU(3)` of a function that does not see the centre**: three times the one near `1`, and the rest. -/
theorem three_part {f : SUN 3 → ℝ} (hf : Continuous f) (hc : ∀ k g, f (ce k * g) = f g) :
    ∃ R : Set (SUN 3), IsClosed R ∧ (∀ k, ce k ∉ R) ∧ R = (⋃ k : ZMod 3, (fun g => ce k * g) ⁻¹' Nr)ᶜ ∧ ∫ g, f g ∂sunHaar 3 = 3 * ∫ g in Nr, f g ∂sunHaar 3 + ∫ g in R, f g ∂sunHaar 3 := by
  have hi : Integrable f (sunHaar 3) := ci hf
  have hop : ∀ k : ZMod 3, IsOpen ((fun g => ce k * g) ⁻¹' Nr) := fun k => Nr_open.preimage (by fun_prop)
  have hU : IsOpen (⋃ k : ZMod 3, (fun g => ce k * g) ⁻¹' Nr) := isOpen_iUnion hop
  refine ⟨_, hU.isClosed_compl, fun k hk => hk (Set.mem_iUnion.2 ⟨-k, ?_⟩), rfl, ?_⟩
  · show dist (en3 (ce (-k) * ce k)) one3 < 1 / 2
    rw [← ce_add, neg_add_cancel, ce_zero, en3_one, dist_self]; norm_num
  · have hd : Pairwise (Function.onFun Disjoint fun k : ZMod 3 => (fun g => ce k * g) ⁻¹' Nr) := fun k l hkl => Set.disjoint_left.2 fun g hg hg' => hkl (by
      have h1 : dist (en3 (ce k * g)) one3 ≤ 1 / 2 := le_of_lt hg
      have h2 : dist (en3 (ce (l - k) * (ce k * g))) one3 ≤ 1 / 2 := by rw [← mul_assoc, ← ce_add, sub_add_cancel]; exact le_of_lt hg'
      exact (sub_eq_zero.1 (centre_apart h1 h2)).symm)
    rw [← integral_add_compl hU.measurableSet hi, integral_iUnion_fintype (fun k => (hop k).measurableSet) hd fun k => hi.integrableOn]
    congr 1
    have h1 : ∀ k : ZMod 3, ∫ g in (fun g => ce k * g) ⁻¹' Nr, f g ∂sunHaar 3 = ∫ g in Nr, f g ∂sunHaar 3 := fun k => by
      have h2 := (measurePreserving_mul_left (sunHaar 3) (ce k)).setIntegral_preimage_emb (measurableEmbedding_mulLeft (ce k)) f Nr
      rw [← h2]
      exact integral_congr_ae (Eventually.of_forall fun g => (hc k g).symm)
    simp only [h1]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; push_cast; rfl

/-- The scaled average over the axes. -/
def sv (r : ℝ) (z : ℝ × Cfg m) : ℝ := om1 z.1 * gfix (sunHaar 3) gA (GG r) z.1 z.2

theorem zero_centre {r : ℝ} (hz : ∀ w : Cfg m, SS 0 w = 0 → GG r w = 0 → w = 1) {g : SUN 3} (h : GG r (gA g (1 : Cfg m)) = 0) : ∃ k, g = ce k := by
  have hs : SS 0 (1 : Cfg m) = 0 := by
    have h1 := SS_sq (1 : Cfg m)
    rw [enK_one, show FM (m := m) oneK = 0 from FM_zero] at h1
    simp only [Pi.zero_apply, norm_zero] at h1
    have h2 : (1 : ℝ) / 2 * ∑ _k : Idx m, (0 : ℝ) ^ 2 = 0 := by simp
    rw [h2] at h1
    linarith [SS_nonneg 0 (1 : Cfg m), ax_nonneg (1 : Cfg m), show ax (1 : Cfg m) = 1 / 2 * ∑ c, ‖axF (fun j => en3 (cX (1 : Cfg m) 0 j)) c‖ ^ 2 from rfl]
  have h3 := hz (gA g 1) (by rw [SS_gA, hs]) h
  exact fix_centre (congrArg (fun w => cX w 0) h3)

attribute [local irreducible] GG gA in
theorem continuous_GGA (r : ℝ) : Continuous fun p : Cfg m × SUN 3 => GG r (gA p.2 p.1) := by
  have h0 : Continuous fun p : Cfg m × SUN 3 => gA p.2 p.1 := continuous_gA.comp continuous_swap
  exact (continuous_GG r).comp h0

attribute [local irreducible] pn gA in
theorem pn_gA_near {r : ℝ} (hr : 0 < r) : ∀ᶠ z : Cfg m × SUN 3 in 𝓝 1 ×ˢ 𝓝 1, pn r (gA z.2 z.1) = 0 := by
  have hc : Continuous fun z : Cfg m × SUN 3 => gA z.2 z.1 := continuous_gA.comp continuous_swap
  have h2 : Tendsto (fun z : Cfg m × SUN 3 => gA z.2 z.1) (𝓝 ((1 : Cfg m), (1 : SUN 3))) (𝓝 (gA (1 : SUN 3) (1 : Cfg m))) := hc.tendsto _
  rw [gA_one' 1, nhds_prod_eq] at h2
  exact h2.eventually (pn_near hr)

set_option maxHeartbeats 1000000 in
/-- **Laplace's method on the axes**, near the flux. -/
theorem centre_limit {r : ℝ} (hr : 0 < r) (hz : ∀ w : Cfg m, SS 0 w = 0 → GG r w = 0 → w = 1) : Tendsto (sv (m := m) r) (atTop ×ˢ 𝓝 1) (𝓝 (3 * (cS * I0))) := by
  classical
  have hGc : Continuous fun p : Cfg m × SUN 3 => GG r (gA p.2 p.1) := continuous_GGA r
  set Φ : Cfg m → SUN 3 → ℝ := fun w g => if g ∈ Nr then GG r (gA g w) else 1 with hΦ
  have hmeas : ∀ w, Measurable (Φ w) := fun w => Measurable.ite Nr_open.measurableSet (hGc.comp (Continuous.prodMk_right w)).measurable measurable_const
  have hmc : Continuous fun (w : Cfg m) (j : Fin 3) => en3 (cX w 0 j) := continuous_pi fun j => continuous_en3.comp (by unfold cX; fun_prop)
  have hm1 : (fun j : Fin 3 => en3 (cX (1 : Cfg m) 0 j)) = one3Q := funext fun _ => en3_one
  have h := haar_moving (P := Cfg m) (p₀ := 1) (m := fun w j => en3 (cX w 0 j)) hmc.continuousAt (Φ := Φ) hmeas
    (fun w g => by simp only [hΦ]; split_ifs; exacts [GG_nonneg r _, zero_le_one]) (F := F8) (LF := LF8) (by rw [hm1]; exact F8_strict) (by rw [hm1]; exact F8_zero) ?_ ?_ ?_
  · have hQ0 : ∫ x, exp (-Q0 LF8 x) = cS * I0 := by
      have h1 := gauss_split (κ := Unit) (q := fun ξ => 1 / 2 * ∑ c, ‖ξ () c‖ ^ 2) (by fun_prop)
      rw [Fintype.card_unit, pow_one] at h1
      have h2 : ∫ ξ : Unit → Col, exp (-(1 / 2 * ∑ c, ‖ξ () c‖ ^ 2)) = I0 := (volume_preserving_funUnique Unit Col).integral_comp' (fun ξ : Col => exp (-(1 / 2 * ∑ c, ‖ξ c‖ ^ 2)))
      have h3 := (volume_preserving_funUnique Unit Pr).integral_comp' (fun h : Pr => exp (-Q0 LF8 h))
      rw [h2] at h1
      rw [← h1, ← h3]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      show exp (-Q0 LF8 (x ())) = exp _
      congr 2
      unfold Q0
      rw [Fintype.sum_sum_type, mul_add]
      have hio : io (pr (DF (x ()))) = DF (x ()) := io_pr (DF_skew _) (DF_trace _)
      congr 1
      · congr 1
        rw [← sum_I8]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [L0_inl, Real.norm_eq_abs, sq_abs, ← LF8_io, hio]
      · have hu : ∑ i, ∑ k, DW (x i) k ^ 2 = ∑ k, DW (x ()) k ^ 2 := Fintype.sum_unique _
        rw [hu]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by rw [L0_inr, Real.norm_eq_abs, sq_abs]
    rw [hQ0] at h
    -- the rest of the group
    obtain ⟨R, hR, hRc, hRe, -⟩ := three_part (f := fun _ => 0) continuous_const fun _ _ => rfl
    obtain ⟨c, hc, hce⟩ := tube_low hGc (w₀ := (1 : Cfg m)) (K := R) hR.isCompact fun g hg => by
      refine lt_of_le_of_ne (GG_nonneg r _) fun h0 => ?_
      obtain ⟨k, rfl⟩ := zero_centre hz h0.symm
      exact hRc k hg
    have hsplit : ∀ β w, gfix (sunHaar 3) gA (GG r) β w = 3 * (∫ g, exp (-(β * Φ w g)) ∂sunHaar 3 - exp (-β) * (sunHaar 3).real Nrᶜ) + ∫ g in R, exp (-(β * GG r (gA g w))) ∂sunHaar 3 := fun β w => by
      have hcw : Continuous fun g => exp (-(β * GG r (gA g w))) := by have := hGc.comp (Continuous.prodMk_right w); fun_prop
      obtain ⟨R', -, -, hRe', h3⟩ := three_part hcw fun k g => by rw [← gA_gA, gA_ce]
      rw [hRe'] at h3
      rw [hRe]
      unfold gfix
      rw [h3]
      congr 2
      have hint : Integrable (fun g => exp (-(β * Φ w g))) (sunHaar 3) := by
        refine Integrable.of_bound (by have := hmeas w; fun_prop) (exp |β| * exp (|β| * ‖(⟨_, hGc.comp (Continuous.prodMk_right w)⟩ : C(SUN 3, ℝ))‖)) (Eventually.of_forall fun g => ?_)
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add, exp_le_exp]
        have hb := (⟨_, hGc.comp (Continuous.prodMk_right w)⟩ : C(SUN 3, ℝ)).norm_coe_le_norm g
        have hb' : |GG r (gA g w)| ≤ ‖(⟨_, hGc.comp (Continuous.prodMk_right w)⟩ : C(SUN 3, ℝ))‖ := hb
        have hb0 := (abs_nonneg _).trans hb'
        simp only [hΦ]
        split_ifs
        · have h1 : -(β * GG r (gA g w)) ≤ |β| * |GG r (gA g w)| := by rw [← abs_mul]; exact neg_le_abs _
          have h2 := mul_le_mul_of_nonneg_left hb' (abs_nonneg β)
          linarith [abs_nonneg β]
        · have h1 := neg_le_abs β
          have h2 := mul_nonneg (abs_nonneg β) hb0
          linarith
      rw [← integral_add_compl Nr_open.measurableSet hint]
      have e1 : ∫ g in Nr, exp (-(β * Φ w g)) ∂sunHaar 3 = ∫ g in Nr, exp (-(β * GG r (gA g w))) ∂sunHaar 3 := setIntegral_congr_fun Nr_open.measurableSet fun g hg => by simp only [hΦ, if_pos hg]
      have e2 : ∫ g in Nrᶜ, exp (-(β * Φ w g)) ∂sunHaar 3 = exp (-β) * (sunHaar 3).real Nrᶜ := by
        rw [setIntegral_congr_fun (g := fun _ => exp (-β)) Nr_open.measurableSet.compl fun g hg => by simp only [hΦ, if_neg hg, mul_one], setIntegral_const, smul_eq_mul, mul_comm]
      rw [e1, e2]; ring
    have hd1 := (om1_decay 1 one_pos).comp (tendsto_fst : Tendsto Prod.fst ((atTop : Filter ℝ) ×ˢ 𝓝 (1 : Cfg m)) atTop)
    have hd2 := (om1_decay 1 hc).comp (tendsto_fst : Tendsto Prod.fst ((atTop : Filter ℝ) ×ˢ 𝓝 (1 : Cfg m)) atTop)
    have hrest : Tendsto (fun z : ℝ × Cfg m => om1 z.1 * ∫ g in R, exp (-(z.1 * GG r (gA g z.2))) ∂sunHaar 3) (atTop ×ˢ 𝓝 1) (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hd2
      · filter_upwards [(eventually_gt_atTop (0 : ℝ)).prod_inl (𝓝 (1 : Cfg m))] with z hz0
        exact mul_nonneg (om1_pos hz0).le (integral_nonneg fun _ => (exp_pos _).le)
      · filter_upwards [(eventually_gt_atTop (0 : ℝ)).prod_inl (𝓝 (1 : Cfg m)), hce.prod_inr atTop] with z hz0 hz1
        show _ ≤ om1 z.1 ^ 1 * exp (-(z.1 * c))
        rw [pow_one]
        refine mul_le_mul_of_nonneg_left ?_ (om1_pos hz0).le
        have hcw : Continuous fun g => exp (-(z.1 * GG r (gA g z.2))) := by have := hGc.comp (Continuous.prodMk_right z.2); fun_prop
        have h3 := setIntegral_mono_on (μ := sunHaar 3) (ci hcw).integrableOn (integrable_const (exp (-(z.1 * c)))).integrableOn hR.measurableSet fun g hg =>
          exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hz1 g hg) hz0.le))
        rw [setIntegral_const, smul_eq_mul] at h3
        exact h3.trans (mul_le_of_le_one_left (exp_pos _).le measureReal_le_one)
    have hsum := ((h.sub (hd1.mul_const ((sunHaar 3).real Nrᶜ))).const_mul 3).add hrest
    rw [zero_mul, sub_zero, add_zero] at hsum
    refine hsum.congr fun z => ?_
    unfold sv
    rw [hsplit]
    show 3 * ((√z.1) ^ 12 * gm z.1 * ∫ u, exp (-(z.1 * Φ z.2 u)) ∂sunHaar 3 - om1 z.1 ^ 1 * exp (-(z.1 * 1)) * (sunHaar 3).real Nrᶜ) + _ = _
    rw [pow_one, mul_one]; unfold om1; ring
  · -- near the flux
    have h1 : ∀ᶠ z : Cfg m × SUN 3 in 𝓝 1 ×ˢ 𝓝 1, pn r (gA z.2 z.1) = 0 := pn_gA_near hr
    have h3 : ∀ᶠ g in 𝓝 (1 : SUN 3), g ∈ Nr := Nr_open.mem_nhds (by show dist (en3 1) one3 < 1 / 2; rw [en3_one, dist_self]; norm_num)
    filter_upwards [h1, h3.prod_inr (𝓝 (1 : Cfg m))] with z hz1 hz2
    simp only [hΦ, if_pos hz2]
    unfold GG; rw [hz1, add_zero, ax_gA]
  · intro ξ h0
    funext c
    have h1 := congrFun h0 (c, 0)
    have h2 := congrFun h0 (c, 1)
    rw [LF8_io] at h1 h2
    exact Complex.ext h1 h2
  · intro O hO
    obtain ⟨O', hO', hO'o, h1O⟩ := mem_nhds_iff.1 hO
    have hK : IsCompact ({g : SUN 3 | dist (en3 g) one3 ≤ 1 / 2} ∩ O'ᶜ) := ((isClosed_le (continuous_en3.dist continuous_const) continuous_const).inter hO'o.isClosed_compl).isCompact
    obtain ⟨c, hc, hce⟩ := tube_low hGc (w₀ := (1 : Cfg m)) hK fun g hg => by
      refine lt_of_le_of_ne (GG_nonneg r _) fun h0 => ?_
      obtain ⟨k, rfl⟩ := zero_centre hz h0.symm
      have hk : k = 0 := centre_apart (g := 1) (by rw [en3_one, dist_self]; norm_num) (by rw [mul_one]; exact hg.1)
      exact hg.2 (by rw [hk, ce_zero]; exact h1O)
    refine ⟨min c 1, lt_min hc one_pos, hce.mono fun w hw g hg => ?_⟩
    simp only [hΦ]
    split_ifs with hN
    · exact (min_le_left _ _).trans (hw g ⟨show dist (en3 g) one3 ≤ 1 / 2 from le_of_lt hN, fun h => hg (hO' h)⟩)
    · exact min_le_right _ _

/-! ## The limit -/

theorem gfix_gA (G : Cfg m → ℝ) (β : ℝ) (h : SUN 3) (w : Cfg m) : gfix (sunHaar 3) gA G β (gA h w) = gfix (sunHaar 3) gA G β w := by
  unfold gfix
  simp only [gA_gA]
  exact integral_mul_right_eq_self (fun g => exp (-(β * G (gA g w)))) h

theorem fA_fA (p q : ZMod 3 × ZMod 3) (w : Cfg m) : fA p (fA q w) = fA (p + q) w := by
  funext x
  rcases x with x | x
  · show ce p.2 * (ce q.2 * cc w) = ce (p.2 + q.2) * cc w; rw [ce_add, mul_assoc]
  · have h := congrFun (trn_add p.1 q.1 fun j => w (Sum.inr (x.1, j))) x.2; exact h

theorem fA_zero (w : Cfg m) : fA 0 w = w := by
  funext x
  rcases x with x | x
  · show ce 0 * cc w = cc w; rw [ce_zero, one_mul]
  · exact congrFun (trn_zero fun j => w (Sum.inr (x.1, j))) x.2

theorem fA_gA (p : ZMod 3 × ZMod 3) (g : SUN 3) (w : Cfg m) : fA p (gA g w) = gA g (fA p w) := by
  funext x
  rcases x with x | x
  · show ce p.2 * (g * cc w * g⁻¹) = g * (ce p.2 * cc w) * g⁻¹; rw [← mul_assoc g, ← ce_comm]; group
  · exact congrFun (trn_ga ![p.1, 0, 0] g fun j => w (Sum.inr (x.1, j))) x.2

theorem SS_one : SS 0 (1 : Cfg m) = 0 := by
  have h1 := SS_sq (1 : Cfg m)
  rw [enK_one, show FM (m := m) oneK = 0 from FM_zero] at h1
  simp only [Pi.zero_apply, norm_zero] at h1
  have h2 : (1 : ℝ) / 2 * ∑ _k : Idx m, (0 : ℝ) ^ 2 = 0 := by simp
  rw [h2] at h1
  linarith [SS_nonneg 0 (1 : Cfg m), ax_nonneg (1 : Cfg m), show ax (1 : Cfg m) = 1 / 2 * ∑ c, ‖axF (fun j => en3 (cX (1 : Cfg m) 0 j)) c‖ ^ 2 from rfl]

theorem off_zero {r : ℝ} (hz : ∀ w : Cfg m, SS 0 w = 0 → GG r w = 0 → w = 1) {p : ZMod 3 × ZMod 3} (hp : p ≠ 0) : Tendsto (sv (m := m) r) (atTop ×ˢ 𝓝 (fA p 1)) (𝓝 0) := by
  have hGc : Continuous fun p : Cfg m × SUN 3 => GG r (gA p.2 p.1) := continuous_GGA r
  obtain ⟨c, hc, hce⟩ := tube_low hGc (w₀ := fA p (1 : Cfg m)) (K := Set.univ) isCompact_univ fun g _ => by
    refine lt_of_le_of_ne (GG_nonneg r _) fun h0 => hp ?_
    have h1 := hz (gA g (fA p 1)) (by rw [SS_gA, SS_fA, SS_one]) h0.symm
    rw [← fA_gA] at h1
    exact fA_apart h1
  have hd := (om1_decay 1 hc).comp (tendsto_fst : Tendsto Prod.fst ((atTop : Filter ℝ) ×ˢ 𝓝 (fA p (1 : Cfg m))) atTop)
  refine squeeze_zero' ?_ ?_ hd
  · filter_upwards [(eventually_gt_atTop (0 : ℝ)).prod_inl (𝓝 (fA p (1 : Cfg m)))] with z hz0
    exact mul_nonneg (om1_pos hz0).le (gfix_nonneg _ _)
  · filter_upwards [(eventually_gt_atTop (0 : ℝ)).prod_inl (𝓝 (fA p (1 : Cfg m))), hce.prod_inr atTop] with z hz0 hz1
    show _ ≤ om1 z.1 ^ 1 * exp (-(z.1 * c))
    rw [pow_one]
    refine mul_le_mul_of_nonneg_left ?_ (om1_pos hz0).le
    have hcw : Continuous fun g => exp (-(z.1 * GG r (gA g z.2))) := by have := hGc.comp (Continuous.prodMk_right z.2); fun_prop
    have h3 := integral_mono (μ := sunHaar 3) (ci hcw) (integrable_const (exp (-(z.1 * c)))) fun g => exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hz1 g (Set.mem_univ g)) hz0.le))
    simpa [gfix] using h3

theorem flip_limit3 {r : ℝ} (hr : 0 < r) (hz : ∀ w : Cfg m, SS 0 w = 0 → GG r w = 0 → w = 1) (i p : ZMod 3 × ZMod 3) (g : SUN 3) :
    Tendsto (fun z : ℝ × Cfg m => sv r (z.1, fA i z.2)) (atTop ×ˢ 𝓝 (fA p (gA g 1))) (𝓝 (if i = -p then 3 * (cS * I0) else 0)) := by
  set a : Cfg m → Cfg m := fun w => gA g⁻¹ (fA i w) with ha
  have hac : Continuous a := (continuous_gA.comp (Continuous.prodMk_right g⁻¹)).comp (continuous_fA i)
  have hav : a (fA p (gA g 1)) = fA (i + p) 1 := by
    simp only [ha]; rw [fA_fA, fA_gA, gA_gA, inv_mul_cancel, gA_one']
  have hmove : Tendsto a (𝓝 (fA p (gA g 1))) (𝓝 (fA (i + p) 1)) := by rw [← hav]; exact hac.tendsto _
  have hprod : Tendsto (fun z : ℝ × Cfg m => (z.1, a z.2)) (atTop ×ˢ 𝓝 (fA p (gA g 1))) (atTop ×ˢ 𝓝 (fA (i + p) 1)) := tendsto_fst.prodMk (hmove.comp tendsto_snd)
  have hlim : Tendsto (sv (m := m) r) (atTop ×ˢ 𝓝 (fA (i + p) 1)) (𝓝 (if i = -p then 3 * (cS * I0) else 0)) := by
    by_cases hip : i = -p
    · rw [if_pos hip, hip, neg_add_cancel, fA_zero]; exact centre_limit hr hz
    · rw [if_neg hip]; exact off_zero hz fun h => hip (eq_neg_of_add_eq_zero_left h)
  refine (hlim.comp hprod).congr fun z => ?_
  show om1 z.1 * gfix _ _ _ z.1 (gA g⁻¹ (fA i z.2)) = om1 z.1 * gfix _ _ _ z.1 (fA i z.2)
  rw [gfix_gA]

theorem I0_pos : 0 < I0 := by
  have h : QForm fun ξ : Col => 1 / 2 * ∑ c, ‖ξ c‖ ^ 2 := by
    have := qform_of_inj (ContinuousLinearMap.id ℝ (Fin 4 → ℂ)) Function.injective_id
    exact this
  exact h.integral_pos volume

/-- **The trace as the coupling goes to zero.** -/
theorem trace_limit (m : ℕ) : Tendsto (fun β => om1 β ^ (6 * (m + 1)) * ∫ w : Cfg m, exp (-(β * SS 0 w)) ∂hQ (Kap m)) atTop (𝓝 (3 * (cS ^ (6 * (m + 1)) * I1 m / I0))) := by
  obtain ⟨r, hr, hz⟩ := exists_r m
  have hcard : Fintype.card (Kap m) = 6 * (m + 1) + 1 := by simp [Fintype.card_sum, Fintype.card_prod]; ring
  have hn : 0 < 3 * (cS * I0) := mul_pos (by norm_num) (mul_pos cS_pos I0_pos)
  have hN : ∀ u : Cfg m, SS 0 u = 0 → Tendsto (fun z : ℝ × Cfg m => om1 z.1 * ∑ i : ZMod 3 × ZMod 3, gfix (sunHaar 3) gA (GG r) z.1 (fA i z.2)) (atTop ×ˢ 𝓝 u) (𝓝 (3 * (cS * I0))) := fun u hu => by
    obtain ⟨p, g, rfl⟩ := SS_zero hu
    have h1 := tendsto_finsetSum (Finset.univ : Finset (ZMod 3 × ZMod 3)) fun i _ => flip_limit3 hr hz i p g
    rw [Finset.sum_ite_eq' Finset.univ (-p), if_pos (Finset.mem_univ _)] at h1
    refine h1.congr fun z => ?_
    rw [Finset.mul_sum]; rfl
  have hq : ∀ β, 0 < β → om1 β ^ Fintype.card (Kap m) / om1 β = om1 β ^ (6 * (m + 1)) := fun β hβ => by rw [hcard, pow_succ, mul_div_assoc, div_self (om1_pos hβ).ne', mul_one]
  have h := orbit_limit (μ := hQ (Kap m)) (ν := sunHaar 3) (S := SS 0) (G := GG r) (act := gA) (fl := fA) (continuous_SS 0) (SS_nonneg 0) (continuous_GG r) (GG_nonneg r) continuous_gA mp_gA (SS_gA 0)
    continuous_fA mp_fA (SS_fA 0) (ω := om1) (ω₂ := fun β => om1 β ^ Fintype.card (Kap m)) hn (fun β hβ => om1_pos hβ) (fun β hβ => pow_pos (om1_pos hβ) _) hN (fixed_limit hr hz)
    (fun c hc => (om1_decay (6 * (m + 1)) hc).congr' ((eventually_gt_atTop 0).mono fun β hβ => by beta_reduce; rw [hq β hβ])) fun c hc => om1_decay _ hc
  have e : (Fintype.card (ZMod 3 × ZMod 3) : ℝ) * (cS ^ Fintype.card (Kap m) * I1 m) / (3 * (cS * I0)) = 3 * (cS ^ (6 * (m + 1)) * I1 m / I0) := by
    have h1 := cS_pos.ne'
    have h2 := I0_pos.ne'
    rw [hcard, Fintype.card_prod, ZMod.card]; push_cast
    field_simp; ring
  rw [e] at h
  exact h.congr' ((eventually_gt_atTop 0).mono fun β hβ => by beta_reduce; rw [hq β hβ])

/-- **With a turn in the chain the integral is exponentially small.** -/
theorem twist_small (m : ℕ) {k : ZMod 3} (hk : k ≠ 0) : ∃ δ : ℝ, 0 < δ ∧ ∀ β, 0 ≤ β → 0 ≤ ∫ w : Cfg m, exp (-(β * SS k w)) ∂hQ (Kap m) ∧ ∫ w : Cfg m, exp (-(β * SS k w)) ∂hQ (Kap m) ≤ exp (-(β * δ)) := by
  obtain ⟨w₀, -, hmin⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := Cfg m)) (continuous_SS k).continuousOn
  refine ⟨SS k w₀, SS_pos hk w₀, fun β hβ => ⟨integral_nonneg fun _ => (exp_pos _).le, ?_⟩⟩
  have hc : Continuous fun w : Cfg m => exp (-(β * SS k w)) := by have := continuous_SS (m := m) k; fun_prop
  have h := integral_mono (μ := hQ (Kap m)) (ci hc) (integrable_const (exp (-(β * SS k w₀)))) fun w => exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hmin (Set.mem_univ w)) hβ))
  simpa using h

end RH.CrystalStep
