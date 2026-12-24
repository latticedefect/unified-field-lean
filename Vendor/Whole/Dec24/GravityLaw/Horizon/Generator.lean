import Vendor.Whole.Dec24.GravityLaw.Horizon.Basic

/-!
# The horizon generator and its surface gravity, from the Kerr metric

At a root `r₀ > 0` of `Δ` the field `χ = ∂_t + (a/(r₀² + a²)) ∂_φ` is null (`kerr_generator_null`), and `N = −g(χ, χ)` is
`(r − r₀) lapseF` near it (`lapse_eq`), so `g^{rr} (∂_r N)²/(4N)` tends to the square of `(r₀ − r₁)/(2 (r₀² + a²))`, `r₁` the other
root (`tendsto_surfaceGravity_root`). At `r₊` this is `RH.KerrComplexTime.kp`, at `r₋` it is `km`: the closed formulas of the record
are the surface gravities of the metric. `χ` is timelike just outside `r₊` at every latitude at once
(`eventually_generator_timelike`), and its angular velocity is the only one that is null at `r₊` (`omega_unique`).

On the proof path: the temperature `κ/2π` and the angular velocity in the record's entropy, first law and CFT temperatures are taken
from the metric here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Horizon

open Real Matrix Filter Topology RH.QueensKerr RH.KerrComplexTime

variable {M a r₀ : ℝ}

/-! ## The norm of `∂_t + w ∂_φ` -/

/-- **The norm of `∂_t + w ∂_φ`** as two squares: `(−Δ (1 − a w sin²θ)² + sin²θ ((r² + a²) w − a)²)/Σ`. -/
theorem kerr_tphi {r θ : ℝ} (hS : Sig a r θ ≠ 0) (w : ℝ) :
    kerr M a r θ 1 0 0 w =
      (-(Del M a r) * (1 - a * w * sin θ ^ 2) ^ 2 + sin θ ^ 2 * ((r ^ 2 + a ^ 2) * w - a) ^ 2) / Sig a r θ := by
  have hD : 2 * M * r = r ^ 2 + a ^ 2 - Del M a r := by unfold Del; ring
  have hX : a ^ 2 * sin θ ^ 2 = r ^ 2 + a ^ 2 - Sig a r θ := by
    unfold Sig; linear_combination a ^ 2 * sin_sq_add_cos_sq θ
  have e : r ^ 2 + a ^ 2 * cos θ ^ 2 = Sig a r θ := rfl
  unfold kerr
  rw [e]
  have h4 : 4 * M * r = 2 * (r ^ 2 + a ^ 2 - Del M a r) := by linarith
  rw [h4, hD]
  generalize Sig a r θ = S at *
  generalize Del M a r = Δ at *
  generalize sin θ = s at *
  field_simp
  linear_combination (-1 + (r ^ 2 + a ^ 2) * w ^ 2 * s ^ 2) * hX

/-- **The angular velocity `a/(r₀² + a²)` makes `∂_t + w ∂_φ` null at a root of `Δ`**, at every latitude. -/
theorem kerr_generator_null (hr : 0 < r₀) (h0 : r₀ ^ 2 + a ^ 2 = 2 * M * r₀) (θ : ℝ) :
    kerr M a r₀ θ 1 0 0 (a / (r₀ ^ 2 + a ^ 2)) = 0 := by
  have hD : Del M a r₀ = 0 := by unfold Del; linarith
  have hR : r₀ ^ 2 + a ^ 2 ≠ 0 := by positivity
  rw [kerr_tphi (Sig_pos hr a θ).ne', hD, mul_div_cancel₀ _ hR]
  simp

/-- **No other angular velocity is null there**, off the axis. -/
theorem kerr_null_unique (hr : 0 < r₀) (h0 : r₀ ^ 2 + a ^ 2 = 2 * M * r₀) {θ w : ℝ} (hs : sin θ ≠ 0)
    (hw : kerr M a r₀ θ 1 0 0 w = 0) : w = a / (r₀ ^ 2 + a ^ 2) := by
  have hD : Del M a r₀ = 0 := by unfold Del; linarith
  have hR : r₀ ^ 2 + a ^ 2 ≠ 0 := by positivity
  rw [kerr_tphi (Sig_pos hr a θ).ne', hD, div_eq_zero_iff] at hw
  rcases hw with hw | hw
  · have h1 : (r₀ ^ 2 + a ^ 2) * w - a = 0 := by simpa [hs] using hw
    rw [eq_div_iff hR]; linarith
  · exact absurd hw (Sig_pos hr a θ).ne'

/-! ## The square of the lapse of the generator, near a root of `Δ` -/

/-- The numerator of `lapseF`. -/
def lapseP (M a r₀ θ r : ℝ) : ℝ :=
  (r - (2 * M - r₀)) * Sig a r₀ θ ^ 2 - a ^ 2 * sin θ ^ 2 * (r - r₀) * (r + r₀) ^ 2

/-- The norm of the generator divided by `r₀ − r`. -/
def lapseF (M a r₀ θ r : ℝ) : ℝ := lapseP M a r₀ θ r / (Sig a r θ * (r₀ ^ 2 + a ^ 2) ^ 2)

/-- **`−g(χ, χ) = (r − r₀) lapseF`.** -/
theorem lapse_eq (hr : 0 < r₀) (h0 : r₀ ^ 2 + a ^ 2 = 2 * M * r₀) {r θ : ℝ} (hS : Sig a r θ ≠ 0) :
    -kerr M a r θ 1 0 0 (a / (r₀ ^ 2 + a ^ 2)) = (r - r₀) * lapseF M a r₀ θ r := by
  have hR : r₀ ^ 2 + a ^ 2 ≠ 0 := by positivity
  have hS0 : Sig a r₀ θ = r₀ ^ 2 + a ^ 2 - a ^ 2 * sin θ ^ 2 := by
    unfold Sig; linear_combination a ^ 2 * sin_sq_add_cos_sq θ
  rw [kerr_tphi hS, lapseF, lapseP, hS0]
  generalize Sig a r θ = S at *
  unfold Del
  field_simp
  linear_combination (r₀ ^ 2 + a ^ 2 - a ^ 2 * sin θ ^ 2) ^ 2 * h0

/-- `lapseF` at the root itself: `(r₀ − r₁) Σ₀/(r₀² + a²)²`. -/
theorem lapseF_self (hr : 0 < r₀) (θ : ℝ) :
    lapseF M a r₀ θ r₀ = (2 * r₀ - 2 * M) * Sig a r₀ θ / (r₀ ^ 2 + a ^ 2) ^ 2 := by
  have h1 := (Sig_pos hr a θ).ne'
  have hR : r₀ ^ 2 + a ^ 2 ≠ 0 := by positivity
  unfold lapseF lapseP
  field_simp
  ring

/-- The derivative of `lapseF` in `r`. -/
def lapseF' (M a r₀ θ r : ℝ) : ℝ :=
  ((Sig a r₀ θ ^ 2 - a ^ 2 * sin θ ^ 2 * ((r + r₀) ^ 2 + 2 * (r - r₀) * (r + r₀))) * (Sig a r θ * (r₀ ^ 2 + a ^ 2) ^ 2)
    - lapseP M a r₀ θ r * (2 * r * (r₀ ^ 2 + a ^ 2) ^ 2)) / (Sig a r θ * (r₀ ^ 2 + a ^ 2) ^ 2) ^ 2

theorem hasDerivAt_lapseF (hr : 0 < r₀) {r θ : ℝ} (hS : Sig a r θ ≠ 0) :
    HasDerivAt (lapseF M a r₀ θ) (lapseF' M a r₀ θ r) r := by
  have hR : r₀ ^ 2 + a ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (lapseP M a r₀ θ)
      (Sig a r₀ θ ^ 2 - a ^ 2 * sin θ ^ 2 * ((r + r₀) ^ 2 + 2 * (r - r₀) * (r + r₀))) r := by
    have e1 := ((hasDerivAt_id r).sub_const (2 * M - r₀)).mul_const (Sig a r₀ θ ^ 2)
    have e2 := (((hasDerivAt_id r).sub_const r₀).const_mul (a ^ 2 * sin θ ^ 2)).mul (((hasDerivAt_id r).add_const r₀).pow 2)
    exact (e1.sub e2).congr_deriv (by simp only [id, Pi.pow_apply]; push_cast; ring)
  have h2 : HasDerivAt (fun r => Sig a r θ * (r₀ ^ 2 + a ^ 2) ^ 2) (2 * r * (r₀ ^ 2 + a ^ 2) ^ 2) r :=
    ((((hasDerivAt_id r).pow 2).add_const (a ^ 2 * cos θ ^ 2)).mul_const _).congr_deriv (by simp only [id]; push_cast; ring)
  exact h1.div h2 (mul_ne_zero hS (pow_ne_zero 2 hR))

theorem continuousAt_Sig (a θ r : ℝ) : ContinuousAt (fun r => Sig a r θ) r := by unfold Sig; fun_prop

theorem continuousAt_lapseF' (hr : 0 < r₀) (θ : ℝ) : ContinuousAt (lapseF' M a r₀ θ) r₀ := by
  have hR : r₀ ^ 2 + a ^ 2 ≠ 0 := by positivity
  have hS := (Sig_pos hr a θ).ne'
  have h := continuousAt_Sig a θ r₀
  have h1 : ContinuousAt (lapseP M a r₀ θ) r₀ := by unfold lapseP; fun_prop
  unfold lapseF'
  refine ContinuousAt.div ?_ ?_ (pow_ne_zero 2 (mul_ne_zero hS (pow_ne_zero 2 hR)))
  · exact (ContinuousAt.mul (by fun_prop) (h.mul continuousAt_const)).sub (h1.mul (by fun_prop))
  · exact (h.mul continuousAt_const).pow 2

/-- The derivative of `−g(χ, χ)` in `r`. -/
theorem hasDerivAt_lapse (hr : 0 < r₀) (h0 : r₀ ^ 2 + a ^ 2 = 2 * M * r₀) {r θ : ℝ} (hr' : 0 < r) :
    HasDerivAt (fun x => -kerr M a x θ 1 0 0 (a / (r₀ ^ 2 + a ^ 2)))
      (lapseF M a r₀ θ r + (r - r₀) * lapseF' M a r₀ θ r) r := by
  have h1 := ((hasDerivAt_id r).sub_const r₀).mul (hasDerivAt_lapseF (M := M) hr (Sig_pos hr' a θ).ne')
  refine (h1.congr_deriv (by simp only [id]; ring)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hr'] with x hx
  exact lapse_eq hr h0 (Sig_pos hx a θ).ne'

/-! ## The surface gravity of a constant field -/

/-- `g^{rr} (∂_r N)²/(4N)` for `N = −g(χ, χ)`: its limit at a Killing horizon is the square of the surface gravity of `χ`. -/
def radialKappaSq (g : MetricField 4) (χ : Coord 4) (p : Coord 4) : ℝ :=
  inverseMetric g p 1 1 * coordPartial 1 (fun q => -quad g q χ) p ^ 2 / (4 * -quad g p χ)

theorem differentiableAt_quad_tphi {p : Coord 4} (hS : Sig a (p 1) (p 2) ≠ 0) (w : ℝ) :
    DifferentiableAt ℝ (fun q => -quad (kerrBL M a) q (tphi 1 w)) p := by
  have e : (fun q : Coord 4 => -quad (kerrBL M a) q (tphi 1 w)) = fun q =>
      -(-(1 - 2 * M * q 1 / (q 1 ^ 2 + a ^ 2 * cos (q 2) ^ 2))
        - 4 * M * q 1 * a * sin (q 2) ^ 2 / (q 1 ^ 2 + a ^ 2 * cos (q 2) ^ 2) * w
        + sin (q 2) ^ 2 * (q 1 ^ 2 + a ^ 2 + 2 * M * q 1 * a ^ 2 * sin (q 2) ^ 2 / (q 1 ^ 2 + a ^ 2 * cos (q 2) ^ 2))
          * w ^ 2) := by
    funext q; rw [quad_kerrBL]; simp [kerr, tphi]
  rw [e]
  unfold Sig at hS
  fun_prop (disch := assumption)

/-- **The surface gravity at a root `r₀` of `Δ`**, off the axis: the limit from both sides is the square of
`(r₀ − r₁)/(2 (r₀² + a²))`, `r₁ = 2M − r₀` the other root. -/
theorem tendsto_surfaceGravity_root (hr : 0 < r₀) (h0 : r₀ ^ 2 + a ^ 2 = 2 * M * r₀) (hne : r₀ ≠ M) (t φ : ℝ) {θ : ℝ}
    (hs : sin θ ≠ 0) :
    Tendsto (fun r => radialKappaSq (kerrBL M a) (tphi 1 (a / (r₀ ^ 2 + a ^ 2))) ![t, r, θ, φ]) (𝓝[≠] r₀)
      (𝓝 (((2 * r₀ - 2 * M) / (2 * (r₀ ^ 2 + a ^ 2))) ^ 2)) := by
  have hR : r₀ ^ 2 + a ^ 2 ≠ 0 := by positivity
  have hS := (Sig_pos hr a θ).ne'
  have hm : 2 * r₀ - 2 * M ≠ 0 := fun h => hne (by linarith)
  have hF : ContinuousAt (lapseF M a r₀ θ) r₀ := (hasDerivAt_lapseF hr hS).continuousAt
  have hF0 : lapseF M a r₀ θ r₀ ≠ 0 := by
    rw [lapseF_self hr]; exact div_ne_zero (mul_ne_zero hm hS) (pow_ne_zero 2 hR)
  have hF' := continuousAt_lapseF' (M := M) (a := a) hr θ
  have key : ContinuousAt (fun r => (r - (2 * M - r₀)) / Sig a r θ *
      (lapseF M a r₀ θ r + (r - r₀) * lapseF' M a r₀ θ r) ^ 2 / (4 * lapseF M a r₀ θ r)) r₀ := by
    refine ContinuousAt.div (ContinuousAt.mul (ContinuousAt.div (by fun_prop) (continuousAt_Sig a θ r₀) hS) ?_) ?_ ?_
    · exact (hF.add (ContinuousAt.mul (by fun_prop) hF')).pow 2
    · exact continuousAt_const.mul hF
    · exact mul_ne_zero four_ne_zero hF0
  have hv : (r₀ - (2 * M - r₀)) / Sig a r₀ θ *
      (lapseF M a r₀ θ r₀ + (r₀ - r₀) * lapseF' M a r₀ θ r₀) ^ 2 / (4 * lapseF M a r₀ θ r₀) =
      ((2 * r₀ - 2 * M) / (2 * (r₀ ^ 2 + a ^ 2))) ^ 2 := by
    rw [sub_self, zero_mul, add_zero, lapseF_self hr, show r₀ - (2 * M - r₀) = 2 * r₀ - 2 * M by ring]
    generalize 2 * r₀ - 2 * M = m at *
    field_simp
    ring
  have hlim := key.tendsto.mono_left (nhdsWithin_le_nhds (s := {r₀}ᶜ))
  rw [hv] at hlim
  refine hlim.congr' ?_
  have e1 : ∀ᶠ r in 𝓝[≠] r₀, 0 < r := nhdsWithin_le_nhds (lt_mem_nhds hr)
  have e2 : ∀ᶠ r in 𝓝[≠] r₀, r ≠ 2 * M - r₀ :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (fun h => hne (by linarith)))
  have e3 : ∀ᶠ r in 𝓝[≠] r₀, lapseF M a r₀ θ r ≠ 0 := nhdsWithin_le_nhds (hF.eventually_ne hF0)
  filter_upwards [e1, e2, e3, self_mem_nhdsWithin] with r h1 h2 h3 h4
  have h4' : r - r₀ ≠ 0 := sub_ne_zero.2 h4
  have h2' : r - (2 * M - r₀) ≠ 0 := sub_ne_zero.2 h2
  have hSr := (Sig_pos h1 a θ).ne'
  have hD : Del M a r = (r - r₀) * (r - (2 * M - r₀)) := by unfold Del; linear_combination h0
  have hdom : (![t, r, θ, φ] : Coord 4) ∈ kerrDomain M a :=
    ⟨hSr, by show Del M a r ≠ 0; rw [hD]; exact mul_ne_zero h4' h2', hs⟩
  have hd : coordPartial 1 (fun q => -quad (kerrBL M a) q (tphi 1 (a / (r₀ ^ 2 + a ^ 2)))) ![t, r, θ, φ] =
      lapseF M a r₀ θ r + (r - r₀) * lapseF' M a r₀ θ r := by
    rw [coordPartial_eq_deriv (differentiableAt_quad_tphi hSr _)]
    have : (fun s => -quad (kerrBL M a) (Function.update ![t, r, θ, φ] 1 s) (tphi 1 (a / (r₀ ^ 2 + a ^ 2)))) =
        fun s => -kerr M a s θ 1 0 0 (a / (r₀ ^ 2 + a ^ 2)) := by
      funext s; rw [quad_kerrBL]; simp [tphi]
    rw [this]
    exact (hasDerivAt_lapse hr h0 h1).deriv
  have hq : -quad (kerrBL M a) ![t, r, θ, φ] (tphi 1 (a / (r₀ ^ 2 + a ^ 2))) = (r - r₀) * lapseF M a r₀ θ r := by
    rw [← lapse_eq hr h0 hSr, quad_kerrBL]; simp [tphi]
  have hi : inverseMetric (kerrBL M a) ![t, r, θ, φ] 1 1 = (r - r₀) * (r - (2 * M - r₀)) / Sig a r θ := by
    rw [inverseMetric_kerrBL hdom, ← hD]; simp [kerrInv]
  rw [radialKappaSq, hd, hq, hi]
  field_simp

/-! ## The outer and the inner horizon -/

/-- The generator of the outer horizon, `∂_t + Ω₊ ∂_φ`, with the tree's `Ω₊ = a/(r₊² + a²)`. -/
def chi (M a : ℝ) : Coord 4 := tphi 1 (omp M a)

/-- The generator of the inner horizon, `∂_t + Ω₋ ∂_φ`. -/
def chiInner (M a : ℝ) : Coord 4 := tphi 1 (omm M a)

/-- **The generator is a Killing field.** -/
theorem isKilling_chi (M a : ℝ) : IsKilling (kerrBL M a) (fun _ => chi M a) (kerrDomain M a) := isKilling_kerrBL M a _ _

/-- **The generator is null at `r = r₊`**, at every latitude. -/
theorem quad_chi_horizon (ha : 0 ≤ a) (h : a < M) {p : Coord 4} (hp : p 1 = rp M a) : quad (kerrBL M a) p (chi M a) = 0 := by
  rw [quad_kerrBL, hp]
  exact kerr_generator_null (rp_pos' ha h) (rp_sq_add h.le ha) (p 2)

/-- **`Ω₊` is the only angular velocity that is null at `r₊`**: one latitude off the axis decides it. -/
theorem omega_unique (ha : 0 ≤ a) (h : a < M) {p : Coord 4} (hp : p 1 = rp M a) (hs : sin (p 2) ≠ 0) (w : ℝ) :
    quad (kerrBL M a) p (tphi 1 w) = 0 ↔ w = omp M a := by
  refine ⟨fun hw => ?_, fun hw => hw ▸ quad_chi_horizon ha h hp⟩
  rw [quad_kerrBL, hp] at hw
  exact kerr_null_unique (rp_pos' ha h) (rp_sq_add h.le ha) hs hw

/-- **The generator is timelike just outside the horizon**, on one interval of `r` for all `t, θ, φ`. -/
theorem eventually_generator_timelike (ha : 0 ≤ a) (h : a < M) :
    ∀ᶠ r in 𝓝[>] rp M a, ∀ t θ φ : ℝ, quad (kerrBL M a) ![t, r, θ, φ] (chi M a) < 0 := by
  have hr := rp_pos' ha h
  have hlt := rm_lt_rp ha h
  have hc : ContinuousAt (fun r => (r - rm M a) * rp M a ^ 4 - a ^ 2 * (r - rp M a) * (r + rp M a) ^ 2) (rp M a) := by
    fun_prop
  have h0 : 0 < (rp M a - rm M a) * rp M a ^ 4 - a ^ 2 * (rp M a - rp M a) * (rp M a + rp M a) ^ 2 := by
    have : 0 < rp M a - rm M a := by linarith
    rw [sub_self]; simp only [mul_zero, zero_mul, sub_zero]; positivity
  filter_upwards [nhdsWithin_le_nhds (hc.eventually (lt_mem_nhds h0)), self_mem_nhdsWithin] with r h1 h2 t θ φ
  have h2' : 0 < r - rp M a := sub_pos.2 h2
  have hrr : 0 < r := hr.trans h2
  have hS := Sig_pos hrr a θ
  have hq : quad (kerrBL M a) ![t, r, θ, φ] (chi M a) = kerr M a r θ 1 0 0 (a / (rp M a ^ 2 + a ^ 2)) := by
    rw [quad_kerrBL]; simp [chi, tphi, omp]
  have hl := lapse_eq (θ := θ) hr (rp_sq_add h.le ha) hS.ne'
  have hP : 0 < lapseP M a (rp M a) θ r := by
    have e : 2 * M - rp M a = rm M a := by linarith [rp_add_rm (M := M) (a := a)]
    have g1 : rp M a ^ 4 ≤ Sig a (rp M a) θ ^ 2 := by
      have : rp M a ^ 2 ≤ Sig a (rp M a) θ := by unfold Sig; nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg (cos θ))]
      calc rp M a ^ 4 = (rp M a ^ 2) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) this 2
    have g2 : (r - rm M a) * rp M a ^ 4 ≤ (r - rm M a) * Sig a (rp M a) θ ^ 2 :=
      mul_le_mul_of_nonneg_left g1 (by linarith)
    have g3 : a ^ 2 * sin θ ^ 2 * (r - rp M a) * (r + rp M a) ^ 2 ≤ a ^ 2 * (r - rp M a) * (r + rp M a) ^ 2 := by
      have : 0 ≤ a ^ 2 * (r - rp M a) * (r + rp M a) ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (sin_sq_le_one θ) this]
    unfold lapseP; rw [e]; linarith
  have hF : 0 < lapseF M a (rp M a) θ r := div_pos hP (by positivity)
  rw [hq]
  have := mul_pos h2' hF
  linarith

/-- **The tree's `κ₊` is the surface gravity of the generator**: `g^{rr} (∂_r N)²/(4N)`, `N = −g(χ, χ)`, tends to `κ₊²` as `r ↓ r₊`,
at every latitude off the axis. -/
theorem tendsto_surfaceGravity (ha : 0 ≤ a) (h : a < M) (t φ : ℝ) {θ : ℝ} (hs : sin θ ≠ 0) :
    Tendsto (fun r => radialKappaSq (kerrBL M a) (chi M a) ![t, r, θ, φ]) (𝓝[>] rp M a) (𝓝 (kp M a ^ 2)) := by
  have hne : rp M a ≠ M := by unfold rp; have := D_pos h ha; intro h'; linarith
  have h1 := tendsto_surfaceGravity_root (rp_pos' ha h) (rp_sq_add h.le ha) hne t φ hs
  have e : (2 * rp M a - 2 * M) / (2 * (rp M a ^ 2 + a ^ 2)) = kp M a := by unfold kp rm rp; congr 1; ring
  rw [e] at h1
  exact h1.mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx)

/-- **On the axis the same expression is `0`**: the coordinate matrix is singular where `sin θ = 0`, its `Matrix` inverse is `0`, and so
the condition `sin θ ≠ 0` in `tendsto_surfaceGravity` cannot be dropped. In ingoing coordinates `horizon_gradient` holds there too. -/
theorem radialKappaSq_axis (M a : ℝ) (χ : Coord 4) {p : Coord 4} (hs : sin (p 2) = 0) :
    radialKappaSq (kerrBL M a) χ p = 0 := by
  have hd : (kerrBL M a p).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero 3 fun j => by fin_cases j <;> simp [kerrBL, hs]
  have hi : inverseMetric (kerrBL M a) p = 0 :=
    Matrix.nonsing_inv_apply_not_isUnit _ (by rw [hd]; exact not_isUnit_zero)
  rw [radialKappaSq, hi]; simp

theorem kp_pos (ha : 0 ≤ a) (h : a < M) : 0 < kp M a := by
  have := rm_lt_rp ha h
  have := rp_pos' ha h
  unfold kp; exact div_pos (by linarith) (by positivity)

/-- The surface gravity itself, as the root of that limit. -/
theorem tendsto_sqrt_surfaceGravity (ha : 0 ≤ a) (h : a < M) (t φ : ℝ) {θ : ℝ} (hs : sin θ ≠ 0) :
    Tendsto (fun r => √(radialKappaSq (kerrBL M a) (chi M a) ![t, r, θ, φ])) (𝓝[>] rp M a) (𝓝 (kp M a)) := by
  have := (tendsto_surfaceGravity ha h t φ hs).sqrt
  rwa [Real.sqrt_sq (kp_pos ha h).le] at this

/-- **The tree's `κ₋` is the surface gravity of the inner generator**, from both sides of `r₋`, for `0 < a < M`. -/
theorem tendsto_surfaceGravity_inner (ha : 0 < a) (h : a < M) (t φ : ℝ) {θ : ℝ} (hs : sin θ ≠ 0) :
    Tendsto (fun r => radialKappaSq (kerrBL M a) (chiInner M a) ![t, r, θ, φ]) (𝓝[≠] rm M a) (𝓝 (km M a ^ 2)) := by
  have hne : rm M a ≠ M := by unfold rm; have := D_pos h ha.le; intro h'; linarith
  have h1 := tendsto_surfaceGravity_root (rm_pos h ha) (rm_sq_add h.le ha.le) hne t φ hs
  have e : ((2 * rm M a - 2 * M) / (2 * (rm M a ^ 2 + a ^ 2))) ^ 2 = km M a ^ 2 := by
    rw [show 2 * rm M a - 2 * M = -(rp M a - rm M a) by unfold rm rp; ring, neg_div, neg_sq]; rfl
  rwa [e] at h1

/-- The inner generator is null at `r₋`. -/
theorem quad_chiInner_horizon (ha : 0 < a) (h : a < M) {p : Coord 4} (hp : p 1 = rm M a) :
    quad (kerrBL M a) p (chiInner M a) = 0 := by
  rw [quad_kerrBL, hp]
  exact kerr_generator_null (rm_pos h ha) (rm_sq_add h.le ha.le) (p 2)

end RH.GravityLaw.Horizon
