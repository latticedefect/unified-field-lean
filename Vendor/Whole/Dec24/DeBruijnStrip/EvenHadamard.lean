import OAI.NumberTheory.HeckeWeil.E1.Hadamard
import Vendor.P2M.Definitions.Def_Zeta23_ZetaReflect
import Definitions.Def_RH_Jensen_DeBruijnWired
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# A real even entire function of growth `exp (o(|z|²))` with zeros in a strip is a limit of real polynomials with zeros there

`stripApprox_of_even`: let `F` be entire with `F 0 ≠ 0`, `F (-z) = F z`, `F (conj z) = conj (F z)`,
`‖F z‖ ≤ exp (C_ε + ε ‖z‖²)` for every `ε > 0`, and every zero in `|Im z| ≤ δ`. Then `StripApprox F δ`: `F` is a locally
uniform limit of constants times real polynomials whose roots lie in `|Im z| ≤ δ`.

The polynomial at stage `n` is `P_n = ∏ (X - r)` over the zeros `r` of `F` with `|r| ≤ 4n`, with multiplicity. Then
`F = P_n g_n` with `g_n` entire and zero-free on `|z| < 4n`, and `(log g_n)'` moves by at most `8 δ |z|` from its value at `0`
as soon as `‖F‖ ≤ ‖F 0‖ exp (δ n²)` on `|z| = 8n`. Since `F` is even, `(log g_n)' (0) = 0`, so `g_n (z) / g_n (0) → 1` locally
uniformly and `g_n (0) P_n → F`. No canonical product and no exponential factor appears.

Used by name:
* OpenAI's ERH proof (`Ports/OpenaiErh`, `OAI.NumberTheory.HeckeWeil.E1`): `Root` (zeros with multiplicity), `Entire.disk`,
  `Entire.factor_disk` (`F = P_n g_n`), `SmallGrowth`, `SmallGrowth.disk`, `logDeriv_dist` (Borel–Carathéodory for the
  logarithmic derivative);
* the platform's `Zeta23.analyticOrderAt_conj_conj` (orders of vanishing under conjugation);
* `StripApprox`, `IsReal` of `Definitions.Def_RH_Jensen_DeBruijnWired`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DeBruijnStrip

open Complex Polynomial Filter Topology Metric Set
open OAI.NumberTheory.HeckeWeil.E1
open RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn (IsReal StripApprox)

variable {F : ℂ → ℂ}

/-! ## The zeros under a symmetry of the plane -/

/-- Two listed zeros with the same location and the same multiplicity index are equal. -/
theorem root_ext {r s : Root F} (hv : r.val = s.val) (hi : (r.idx : ℕ) = s.idx) : r = s := by
  obtain ⟨v, i⟩ := r
  obtain ⟨w, j⟩ := s
  subst hv
  congr 1
  exact Fin.ext hi

/-- A map of the plane that preserves the orders of vanishing of `F` moves the listed zeros of `F`. -/
def rootMap (σ : ℂ → ℂ) (h : ∀ z, analyticOrderNatAt F (σ z) = analyticOrderNatAt F z) (r : Root F) : Root F :=
  ⟨σ r.val, Fin.cast (h r.val).symm r.idx⟩

/-- A product over the zeros in a disk about `0` is unchanged by an involution of the plane that fixes distances to `0` and
the orders of vanishing. -/
@[to_additive /-- A sum over the zeros in a disk about `0` is unchanged by an involution of the plane that fixes distances to
`0` and the orders of vanishing. -/]
theorem prod_disk_symm (hF : Entire F) {σ : ℂ → ℂ} (h : ∀ z, analyticOrderNatAt F (σ z) = analyticOrderNatAt F z)
    (hσ : ∀ z, σ (σ z) = z) (hn : ∀ z, dist (σ z) 0 = dist z 0) (R : ℝ) {M : Type*} [CommMonoid M] (g : ℂ → M) :
    ∏ r ∈ hF.disk 0 R, g (σ r.val) = ∏ r ∈ hF.disk 0 R, g r.val := by
  refine Finset.prod_nbij' (rootMap σ h) (rootMap σ h) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    rw [hF.mem_disk] at hr ⊢
    exact (hn r.val).le.trans hr
  · intro r hr
    rw [hF.mem_disk] at hr ⊢
    exact (hn r.val).le.trans hr
  · intro r _
    exact root_ext (hσ r.val) rfl
  · intro r _
    exact root_ext (hσ r.val) rfl
  · intro r _
    rfl

/-- An even function vanishes to the same order at `-z` and at `z`. -/
theorem order_neg (heven : ∀ z, F (-z) = F z) (z : ℂ) : analyticOrderNatAt F (-z) = analyticOrderNatAt F z := by
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := F) (g := fun w : ℂ => -w) (z₀ := z) (by fun_prop) (by simp)
  have hF : F ∘ (fun w : ℂ => -w) = F := funext heven
  rw [hF] at h
  rw [analyticOrderNatAt, analyticOrderNatAt, ← h]

/-- A function that is real on the real axis vanishes to the same order at `conj z` and at `z`. -/
theorem order_conj (hreal : ∀ z, F ((starRingEnd ℂ) z) = (starRingEnd ℂ) (F z)) (z : ℂ) :
    analyticOrderNatAt F ((starRingEnd ℂ) z) = analyticOrderNatAt F z := by
  have h := Zeta23.analyticOrderAt_conj_conj F z
  have hF : (fun w => (starRingEnd ℂ) (F ((starRingEnd ℂ) w))) = F := by
    funext w
    rw [hreal, Complex.conj_conj]
  rw [hF] at h
  rw [analyticOrderNatAt, analyticOrderNatAt, h]

/-! ## The polynomial of the zeros in a disk -/

/-- The monic polynomial whose roots are the zeros `r` of `F` with `|r| ≤ R`, with multiplicity. -/
def zeroPoly (hF : Entire F) (R : ℝ) : ℂ[X] := ∏ r ∈ hF.disk 0 R, (X - C r.val)

theorem eval_zeroPoly (hF : Entire F) (R : ℝ) (z : ℂ) :
    (zeroPoly hF R).eval z = ∏ r ∈ hF.disk 0 R, (z - r.val) := by
  simp [zeroPoly, Polynomial.eval_prod]

theorem zeroPoly_ne_zero (hF : Entire F) (R : ℝ) : zeroPoly hF R ≠ 0 :=
  (monic_prod_of_monic _ _ fun r _ => monic_X_sub_C r.val).ne_zero

/-- Every root of `zeroPoly` is a zero of `F`. -/
theorem zeroPoly_root (hF : Entire F) {R : ℝ} {z : ℂ} (hz : (zeroPoly hF R).eval z = 0) : F z = 0 := by
  rw [eval_zeroPoly, Finset.prod_eq_zero_iff] at hz
  obtain ⟨r, -, hr⟩ := hz
  rw [sub_eq_zero.mp hr]
  exact r.zero

/-- If `F` is real on the real axis, `zeroPoly` has real coefficients. -/
theorem zeroPoly_isReal (hF : Entire F) (hreal : ∀ z, F ((starRingEnd ℂ) z) = (starRingEnd ℂ) (F z)) (R : ℝ) :
    IsReal (zeroPoly hF R) := by
  unfold IsReal zeroPoly
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  exact prod_disk_symm hF (σ := fun z => (starRingEnd ℂ) z) (order_conj hreal) (fun z => Complex.conj_conj z)
    (fun z => by simp [dist_zero_right]) R (fun v => (X - C v : ℂ[X]))

/-! ## The cofactor `g_n` has no linear term -/

/-- If `F` is even, `F 0 ≠ 0` and `F = zeroPoly · g`, then `(log g)' (0) = 0`. -/
theorem logDeriv_cofactor_zero (hF : Entire F) (h0 : F 0 ≠ 0) (heven : ∀ z, F (-z) = F z) {R : ℝ} {g : ℂ → ℂ}
    (hg : Entire g) (eq : ∀ z, F z = (∏ r ∈ hF.disk 0 R, (z - r.val)) * g z) : logDeriv g 0 = 0 := by
  -- `F' (0) = 0`
  have hF' : logDeriv F 0 = 0 := by
    have hd : deriv F 0 = -deriv F 0 := by
      have h1 := deriv_comp_neg F (0 : ℂ)
      rw [neg_zero, funext heven] at h1
      exact h1
    have hd0 : deriv F 0 = 0 := by linear_combination hd / 2
    rw [logDeriv_apply, hd0, zero_div]
  -- the sum of the reciprocals of the zeros in the disk is `0`
  have hsum : ∑ r ∈ hF.disk 0 R, (0 - r.val)⁻¹ = 0 := by
    have h := sum_disk_symm hF (σ := fun z => -z) (order_neg heven) (fun z => neg_neg z)
      (fun z => by simp [dist_zero_right]) R (fun v => (0 - v)⁻¹)
    have h2 : ∑ r ∈ hF.disk 0 R, (0 - -r.val)⁻¹ = -∑ r ∈ hF.disk 0 R, (0 - r.val)⁻¹ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [zero_sub, zero_sub, neg_neg, inv_neg, neg_neg]
    rw [h2] at h
    linear_combination -h / 2
  have hP : (∏ r ∈ hF.disk 0 R, ((0 : ℂ) - r.val)) ≠ 0 := by
    intro h; exact h0 (by rw [eq, h, zero_mul])
  have hg0 : g 0 ≠ 0 := by
    intro h; exact h0 (by rw [eq, h, mul_zero])
  have hmul := logDeriv_mul (f := fun z => ∏ r ∈ hF.disk 0 R, (z - r.val)) (g := g) 0 hP hg0 (by fun_prop) (hg.diff 0)
  rw [← funext eq, hF', logDeriv_fun_prod (f := fun (r : Root F) z => z - r.val)
    (Finset.prod_ne_zero_iff.mp hP) (by intros; fun_prop)] at hmul
  have hterm : ∑ r ∈ hF.disk 0 R, logDeriv (fun z : ℂ => z - r.val) 0 = ∑ r ∈ hF.disk 0 R, (0 - r.val)⁻¹ :=
    Finset.sum_congr rfl fun r _ => by simp [logDeriv_apply]
  rw [hterm, hsum, zero_add] at hmul
  exact hmul.symm

/-- **The estimate at one stage.** If `F` is even, `F = P g` with `P` the product over the zeros in `|z| ≤ 4R`, and
`‖F‖ ≤ ‖F 0‖ exp (δ R²)` on `|z| = 8R`, then `‖F z - g 0 · P z‖ ≤ 16 δ |z|² ‖F z‖` for `|z| < R` with `8 δ |z|² ≤ 1`. -/
theorem norm_sub_zeroPoly_le (hF : Entire F) (h0 : F 0 ≠ 0) (heven : ∀ z, F (-z) = F z) {R δ : ℝ} (hR : 0 < R)
    (hδ : 0 < δ) (hh : ∀ z ∈ sphere (0 : ℂ) (8 * R), ‖F z‖ ≤ ‖F 0‖ * Real.exp (δ * R ^ 2)) {g : ℂ → ℂ} (hg : Entire g)
    (eq : ∀ z, F z = (∏ r ∈ hF.disk 0 (4 * R), (z - r.val)) * g z) (hn : ∀ z ∈ ball (0 : ℂ) (4 * R), g z ≠ 0)
    {z : ℂ} (hz : ‖z‖ < R) (hsm : 8 * δ * ‖z‖ ^ 2 ≤ 1) :
    ‖F z - g 0 * ∏ r ∈ hF.disk 0 (4 * R), (z - r.val)‖ ≤ 16 * δ * ‖z‖ ^ 2 * ‖F z‖ := by
  set P : ℂ → ℂ := fun z => ∏ r ∈ hF.disk 0 (4 * R), (z - r.val) with hPdef
  change ∀ z, F z = P z * g z at eq
  have hp : 0 < ‖P 0‖ := by
    refine norm_pos_iff.mpr fun h => h0 ?_
    rw [eq, h, zero_mul]
  -- the growth bound passes to `g` on `|z| < 4R` by the maximum principle (as in OpenAI's `Entire.approx`)
  have hg' (w) (hw : w ∈ ball (0 : ℂ) (4 * R)) : ‖g w‖ ≤ ‖g 0‖ * Real.exp (δ * R ^ 2) := by
    refine norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) (8 * R)) isBounded_ball
      hg.diff.diffContOnCl ?_ (subset_closure (ball_subset_ball (by linarith) hw))
    intro y hy
    rw [frontier_ball _ (by positivity)] at hy
    rw [← mul_le_mul_iff_right₀ hp]
    have hy' := hh y hy
    rw [eq, eq, norm_mul, norm_mul, mul_assoc] at hy'
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hy'
    simp only [hPdef, norm_prod, ← dist_eq_norm]
    refine Finset.prod_le_prod₀ (fun _ _ => dist_nonneg) (fun r hr => ?_)
    rw [dist_comm (0 : ℂ)]
    linarith only [hF.mem_disk.mp hr, mem_sphere.mp hy, dist_triangle y r.val 0]
  -- so `(log g)'` is at most `8 δ |w|` on `|w| < R`
  have hL (w : ℂ) (hw : ‖w‖ < R) : ‖logDeriv g w‖ ≤ 8 * δ * ‖w‖ := by
    have key := logDeriv_dist hR (by positivity : 0 < δ * R ^ 2) hg.diff.differentiableOn hn hg'
      (by rwa [dist_zero_right] : dist w 0 < R)
    rw [logDeriv_cofactor_zero hF h0 heven hg eq, dist_zero_right, dist_zero_right] at key
    refine key.trans (le_of_eq ?_)
    field_simp
  -- a logarithm `L` of `g` on `|w| < R`
  have hsub : ball (0 : ℂ) R ⊆ ball 0 (4 * R) := ball_subset_ball (by linarith)
  have hD : DifferentiableOn ℂ (logDeriv g) (ball 0 R) :=
    (hg.diff.differentiableOn.deriv isOpen_ball).div hg.diff.differentiableOn fun w hw => hn w (hsub hw)
  obtain ⟨L, hLd⟩ := hD.isExactOn_ball
  have hv (w) (hw : w ∈ ball (0 : ℂ) R) : HasDerivAt (fun x => g x * cexp (-L x)) 0 w := by
    convert! (hg.diff w).hasDerivAt.mul ((hLd w hw).neg.cexp) using 1
    rw [logDeriv_apply]; field_simp [hn w (hsub hw)]; ring
  have hzR : z ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr hz
  have hc : g z * cexp (-L z) = g 0 * cexp (-L 0) :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) R).isPreconnected
      (fun w hw => (hv w hw).differentiableAt.differentiableWithinAt) (fun w hw => (hv w hw).deriv) hzR (mem_ball_self hR)
  have hg0z : g 0 = g z * cexp (L 0 - L z) := by
    have : g z * cexp (-L z) * cexp (L 0) = g 0 := by
      rw [hc, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    rw [← this, mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  -- the logarithm moves by at most `8 δ |z|²` between `0` and `z`
  have hmove : ‖L 0 - L z‖ ≤ 8 * δ * ‖z‖ ^ 2 := by
    have h := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le (f := L) (f' := logDeriv g)
      (C := 8 * δ * ‖z‖) (x := z) (y := 0)
      (fun w hw => (hLd w (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans_lt hz))).hasDerivWithinAt)
      (fun w hw => by
        have hw' := mem_closedBall_zero_iff.mp hw
        exact (hL w (hw'.trans_lt hz)).trans (by gcongr))
      (by simp) (by simp)
    refine h.trans (le_of_eq ?_)
    rw [zero_sub, norm_neg]
    ring
  have hexp : ‖cexp (L 0 - L z) - 1‖ ≤ 2 * (8 * δ * ‖z‖ ^ 2) :=
    (Complex.norm_exp_sub_one_le (hmove.trans hsm)).trans (by linarith)
  have hid : F z - g 0 * P z = -(F z * (cexp (L 0 - L z) - 1)) := by
    rw [eq z, hg0z]; ring
  change ‖F z - g 0 * P z‖ ≤ _
  rw [hid, norm_neg, norm_mul]
  calc ‖F z‖ * ‖cexp (L 0 - L z) - 1‖ ≤ ‖F z‖ * (2 * (8 * δ * ‖z‖ ^ 2)) := by gcongr
    _ = 16 * δ * ‖z‖ ^ 2 * ‖F z‖ := by ring

/-! ## The limit -/

/-- **Zeros in a strip give the strip class, for even functions.** A real even entire function `F` with `F 0 ≠ 0`, growth
`‖F z‖ ≤ exp (C_ε + ε ‖z‖²)` for every `ε > 0`, and every zero in `|Im z| ≤ δ`, is a locally uniform limit of constants times
real polynomials with every root in `|Im z| ≤ δ`. -/
theorem stripApprox_of_even (hF : Entire F) (hs : SmallGrowth F) (h0 : F 0 ≠ 0) (heven : ∀ z, F (-z) = F z)
    (hreal : ∀ z, F ((starRingEnd ℂ) z) = (starRingEnd ℂ) (F z)) {δ : ℝ} (hstrip : ∀ z, F z = 0 → |z.im| ≤ δ) :
    StripApprox F δ := by
  choose g hg eq hn using fun n : ℕ => hF.factor_disk 0 (4 * (n : ℝ))
  have hg0 (n : ℕ) : g n 0 ≠ 0 := by
    intro h; exact h0 (by rw [eq n, h, mul_zero])
  refine ⟨fun n => zeroPoly hF (4 * (n : ℝ)), fun n => g n 0, fun n => ⟨zeroPoly_isReal hF hreal _,
    zeroPoly_ne_zero hF _, hg0 n, fun z hz => hstrip z (zeroPoly_root hF hz)⟩, ?_⟩
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨r₀, hr₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set r : ℝ := max r₀ 1 with hr
  have hr1 : 1 ≤ r := le_max_right _ _
  have hKr : K ⊆ closedBall (0 : ℂ) r := hr₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hF.diff.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self (by linarith)))
  have hrpos : 0 < r := by linarith
  set η : ℝ := min (1 / (8 * r ^ 2)) (ε / (32 * r ^ 2 * (M + 1))) with hη
  have hηpos : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : 8 * η * r ^ 2 ≤ 1 := by
    have h := min_le_left (1 / (8 * r ^ 2)) (ε / (32 * r ^ 2 * (M + 1)))
    rw [← hη, le_div_iff₀ (by positivity)] at h
    linarith
  have hη2 : 16 * η * r ^ 2 * (M + 1) ≤ ε / 2 := by
    have h := min_le_right (1 / (8 * r ^ 2)) (ε / (32 * r ^ 2 * (M + 1)))
    rw [← hη, le_div_iff₀ (by positivity)] at h
    linarith
  have hdisk := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually (hs.disk h0 hηpos)
  have hbig := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually (eventually_gt_atTop r)
  filter_upwards [hdisk, hbig] with n hnd hnr z hzK
  have hzr : ‖z‖ ≤ r := mem_closedBall_zero_iff.mp (hKr hzK)
  have hsq : ‖z‖ ^ 2 ≤ r ^ 2 := by gcongr
  have key := norm_sub_zeroPoly_le hF h0 heven (hrpos.trans hnr) hηpos hnd (hg n) (eq n) (hn n)
    (hzr.trans_lt hnr) (le_trans (by gcongr) hη1)
  rw [dist_eq_norm, eval_zeroPoly]
  calc _ ≤ 16 * η * ‖z‖ ^ 2 * ‖F z‖ := key
    _ ≤ 16 * η * r ^ 2 * (M + 1) := by
        gcongr
        exact (hM z (hKr hzK)).trans (by linarith)
    _ ≤ ε / 2 := hη2
    _ < ε := by linarith

end RH.DeBruijnStrip
