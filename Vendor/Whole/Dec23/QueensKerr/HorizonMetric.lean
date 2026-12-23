import Vendor.Whole.Dec23.QueensKerr.ErgoMetric

/-!
# The horizon's curvature and its embedding bound from the Kerr metric

The metric that Kerr induces on the outer horizon at a constant time is `horE dθ² + horG dφ²` (`ErgoMetric.lean`).

* **Its Gauss curvature** (`gaussK_horizon`), taken from the Christoffel symbols, is
  `2M r₊ (r₊² − 3a² cos²θ)/(r₊² + a² cos²θ)³` between the poles; at the pole it tends to `horizonPoleCurvature`
  (`tendsto_gaussK_horizon`).
* **The embedding condition** (`EmbedsR3`): a surface of revolution `E dθ² + G dφ²` is one in Euclidean 3-space, with circles of
  radius `√G`, only if `(d√G/dθ)² ≤ E`. The horizon meets it at every latitude exactly when `a/M ≤ √3/2`
  (`horizon_embeds_iff`), so on the rung `D` exactly for `D ≥ 4` (`horizon_embeds_rung_iff`), and among the primes `2` alone fails
  (`horizon_embeds_prime_iff`).
* **The corner's bound** (`rh_iff_horizon_curvature`): RH says that every rung `D > 2` whose horizon's curvature tends to a
  nonpositive value at the pole is definite.

On the proof path: takes `RH.QueensKerr.horizonPoleCurvature` from the Kerr metric, and restates the bound of
`RH.KerrComplexTime.rh_iff_corner` by it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueensKerr

open Real Set Filter Topology RH.KerrComplexTime

variable {M a : ℝ}

/-! ## The curvature -/

/-- The radius of the horizon's circle of latitude, `2M r₊ sin θ/√(r₊² + a² cos² θ)`. -/
def horF (M a θ : ℝ) : ℝ := sin θ * (2 * M * rp M a / √(rp M a ^ 2 + a ^ 2 * cos θ ^ 2))

theorem horS_pos (hM : 0 < M) (a θ : ℝ) : 0 < rp M a ^ 2 + a ^ 2 * cos θ ^ 2 := by
  have := rp_pos hM a; positivity

theorem hasDerivAt_horF (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) (θ : ℝ) :
    HasDerivAt (horF M a) ((2 * M * rp M a) ^ 2 * cos θ
      / ((rp M a ^ 2 + a ^ 2 * cos θ ^ 2) * √(rp M a ^ 2 + a ^ 2 * cos θ ^ 2))) θ := by
  have e0 := rp_sq_add h ha
  have hS := horS_pos hM a θ
  have h1 : HasDerivAt (fun t => rp M a ^ 2 + a ^ 2 * cos t ^ 2) (2 * (-(a ^ 2 * cos θ * sin θ))) θ :=
    ((((hasDerivAt_cos θ).pow 2).const_mul (a ^ 2)).const_add (rp M a ^ 2)).congr_deriv (by push_cast; ring)
  have hq := Real.sqrt_pos.2 hS
  have hq2 := Real.sq_sqrt hS.le
  have h2 : HasDerivAt (horF M a) (cos θ * (2 * M * rp M a / √(rp M a ^ 2 + a ^ 2 * cos θ ^ 2))
      + sin θ * ((0 * √(rp M a ^ 2 + a ^ 2 * cos θ ^ 2)
        - 2 * M * rp M a * (2 * (-(a ^ 2 * cos θ * sin θ)) / (2 * √(rp M a ^ 2 + a ^ 2 * cos θ ^ 2))))
          / √(rp M a ^ 2 + a ^ 2 * cos θ ^ 2) ^ 2)) θ :=
    (hasDerivAt_sin θ).mul ((hasDerivAt_const θ (2 * M * rp M a)).div (h1.sqrt hS.ne') hq.ne')
  refine h2.congr_deriv ?_
  have hc := sin_sq_add_cos_sq θ
  generalize √(rp M a ^ 2 + a ^ 2 * cos θ ^ 2) = w at *
  rw [← hq2]
  field_simp
  linear_combination (2 * M * rp M a * cos θ) * (hq2 + a ^ 2 * hc + e0)

/-- **The Gauss curvature of the horizon** between the poles, from the Kerr metric:
`2M r₊ (r₊² − 3a² cos²θ)/(r₊² + a² cos²θ)³`. -/
theorem gaussK_horizon (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    gaussK (horE M a) (horG M a) θ =
      2 * M * rp M a * (rp M a ^ 2 - 3 * a ^ 2 * cos θ ^ 2) / (rp M a ^ 2 + a ^ 2 * cos θ ^ 2) ^ 3 := by
  have hr := rp_pos hM a
  have hs := sin_pos_of_mem_Ioo hθ
  have hS := horS_pos hM a
  have hq : ∀ t, 0 < √(rp M a ^ 2 + a ^ 2 * cos t ^ 2) := fun t => Real.sqrt_pos.2 (hS t)
  have hq2 : ∀ t, √(rp M a ^ 2 + a ^ 2 * cos t ^ 2) ^ 2 = rp M a ^ 2 + a ^ 2 * cos t ^ 2 := fun t => Real.sq_sqrt (hS t).le
  have sm : ContDiff ℝ 2 fun t => √(rp M a ^ 2 + a ^ 2 * cos t ^ 2) :=
    ContDiff.sqrt (contDiff_const.add (contDiff_const.mul (contDiff_cos.pow 2))) fun t => (hS t).ne'
  have key := gaussK_mul_area (E := horE M a) (G := horG M a) (F := horF M a)
    (P := fun t => (√(rp M a ^ 2 + a ^ 2 * cos t ^ 2))⁻¹) isOpen_univ
    (contDiff_sin.mul (contDiff_const.div sm fun t => (hq t).ne')).contDiffOn
    ((sm.of_le (by norm_num)).inv fun t => (hq t).ne').contDiffOn
    (fun t _ => horG_eq hM ha h t) (fun t _ => by rw [horE_eq, inv_pow, inv_inv, hq2]) (mem_univ θ)
    (by unfold horF; have := hq θ; positivity) (inv_pos.2 (hq θ))
  have e1 : (fun t => deriv (horF M a) t * (√(rp M a ^ 2 + a ^ 2 * cos t ^ 2))⁻¹)
      = fun t => (2 * M * rp M a) ^ 2 * cos t / (rp M a ^ 2 + a ^ 2 * cos t ^ 2) ^ 2 := by
    funext t
    rw [(hasDerivAt_horF hM ha h t).deriv]
    have h1 := hq t
    have h2 := hq2 t
    generalize √(rp M a ^ 2 + a ^ 2 * cos t ^ 2) = w at *
    rw [← h2]
    field_simp
  have h1 : HasDerivAt (fun t => rp M a ^ 2 + a ^ 2 * cos t ^ 2) (-(2 * a ^ 2 * cos θ * sin θ)) θ :=
    ((((hasDerivAt_cos θ).pow 2).const_mul (a ^ 2)).const_add (rp M a ^ 2)).congr_deriv (by push_cast; ring)
  have h2 : HasDerivAt (fun t => (2 * M * rp M a) ^ 2 * cos t / (rp M a ^ 2 + a ^ 2 * cos t ^ 2) ^ 2)
      (((2 * M * rp M a) ^ 2 * -sin θ * (rp M a ^ 2 + a ^ 2 * cos θ ^ 2) ^ 2
        - (2 * M * rp M a) ^ 2 * cos θ * (2 * (rp M a ^ 2 + a ^ 2 * cos θ ^ 2) * -(2 * a ^ 2 * cos θ * sin θ)))
          / ((rp M a ^ 2 + a ^ 2 * cos θ ^ 2) ^ 2) ^ 2) θ :=
    (((hasDerivAt_cos θ).const_mul ((2 * M * rp M a) ^ 2)).div (h1.pow 2) (pow_ne_zero 2 (hS θ).ne')).congr_deriv
      (by push_cast; simp)
  have e2 : √(horE M a θ * horG M a θ) = 2 * M * rp M a * sin θ := by
    have : horE M a θ * horG M a θ = (2 * M * rp M a * sin θ) ^ 2 := by
      rw [horE_eq, horG_eq hM ha h, mul_pow, div_pow, hq2]
      have := (hS θ).ne'
      field_simp
    rw [this, Real.sqrt_sq (by positivity)]
  rw [e1, h2.deriv, e2] at key
  have hS' := (hS θ).ne'
  have hA : 2 * M * rp M a * sin θ ≠ 0 := by positivity
  apply mul_right_cancel₀ hA
  rw [key]
  field_simp
  ring

/-- **At the pole the horizon's curvature tends to `horizonPoleCurvature`**, the closed form of Pelavas, Neary and Lake. -/
theorem tendsto_gaussK_horizon (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) :
    Tendsto (gaussK (horE M a) (horG M a)) (𝓝[>] 0) (𝓝 (horizonPoleCurvature M a)) := by
  have hc : ContinuousAt (fun θ => 2 * M * rp M a * (rp M a ^ 2 - 3 * a ^ 2 * cos θ ^ 2)
      / (rp M a ^ 2 + a ^ 2 * cos θ ^ 2) ^ 3) 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero 3 (horS_pos hM a 0).ne')
  have h0 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [cos_zero, one_pow, mul_one] at h0
  refine h0.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with θ hθ
  exact (gaussK_horizon hM ha h hθ).symm

/-! ## The embedding condition -/

/-- The condition for a surface of revolution in Euclidean 3-space (Pelavas, Neary, Lake, (43)): with circles of radius `√G`, the
radius grows no faster than the length along the meridian, `(d√G/dθ)² ≤ E`, at every latitude between the poles. -/
def EmbedsR3 (E G : ℝ → ℝ) : Prop := ∀ θ ∈ Ioo 0 π, deriv (fun t => √(G t)) θ ^ 2 ≤ E θ

/-- `3a² ≤ r₊²` is `a/M ≤ √3/2`. -/
theorem three_sq_le_iff (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) : 3 * a ^ 2 ≤ rp M a ^ 2 ↔ a / M ≤ √3 / 2 := by
  have hD0 : 0 ≤ D M a := Real.sqrt_nonneg _
  have hs := D_sq h ha
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have e := rp_sq_sub h ha
  have l : M ≤ 2 * D M a ↔ 4 * a ^ 2 ≤ 3 * M ^ 2 := by
    rw [← sq_le_sq₀ hM.le (by positivity)]
    constructor <;> intro h' <;> nlinarith
  have k : a * 2 ≤ √3 * M ↔ 4 * a ^ 2 ≤ 3 * M ^ 2 := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, h3]
    constructor <;> intro h' <;> linarith
  rw [div_le_div_iff₀ hM two_pos, k, ← l, ← sub_nonneg, e,
    mul_nonneg_iff_of_pos_left (mul_pos two_pos (rp_pos hM a)), sub_nonneg]

/-- At one latitude the condition is a polynomial inequality in `y = |cos θ|`. -/
theorem horizon_embeds_at (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    deriv (fun t => √(horG M a t)) θ ^ 2 ≤ horE M a θ ↔
      0 ≤ rp M a ^ 4 - (2 * rp M a ^ 2 * a ^ 2 + a ^ 4) * |cos θ| - a ^ 4 * |cos θ| ^ 2 - a ^ 4 * |cos θ| ^ 3 := by
  have hr := rp_pos hM a
  have hS := horS_pos hM a θ
  have e0 := rp_sq_add h ha
  have e : (fun t => √(horG M a t)) =ᶠ[𝓝 θ] horF M a := by
    filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
    have := sin_pos_of_mem_Ioo ht
    have := Real.sqrt_pos.2 (horS_pos hM a t)
    rw [horG_eq hM ha h, Real.sqrt_sq (by positivity), horF]
  have hy1 : |cos θ| < 1 := by
    have h1 := sin_sq_add_cos_sq θ
    have h2 := sin_pos_of_mem_Ioo hθ
    rw [← sq_lt_one_iff₀ (abs_nonneg _), sq_abs]; nlinarith
  have hy : cos θ ^ 2 = |cos θ| ^ 2 := (sq_abs _).symm
  rw [e.deriv_eq, (hasDerivAt_horF hM ha h θ).deriv, horE_eq, div_pow, mul_pow (rp M a ^ 2 + _), Real.sq_sqrt hS.le,
    div_le_iff₀ (by positivity), ← e0, mul_pow, hy]
  have hS2 : 0 < rp M a ^ 2 + a ^ 2 * |cos θ| ^ 2 := by rw [← hy]; exact hS
  have hy0 := abs_nonneg (cos θ)
  generalize |cos θ| = y at *
  have s1 : ((rp M a ^ 2 + a ^ 2) ^ 2) ^ 2 * y ^ 2
      ≤ (rp M a ^ 2 + a ^ 2 * y ^ 2) * ((rp M a ^ 2 + a ^ 2 * y ^ 2) ^ 2 * (rp M a ^ 2 + a ^ 2 * y ^ 2)) ↔
      (rp M a ^ 2 + a ^ 2) ^ 2 * y ≤ (rp M a ^ 2 + a ^ 2 * y ^ 2) ^ 2 := by
    rw [← sq_le_sq₀ (show 0 ≤ (rp M a ^ 2 + a ^ 2) ^ 2 * y by positivity)
      (show 0 ≤ (rp M a ^ 2 + a ^ 2 * y ^ 2) ^ 2 by positivity)]
    constructor <;> intro h' <;> linarith
  rw [s1, ← sub_nonneg, show (rp M a ^ 2 + a ^ 2 * y ^ 2) ^ 2 - (rp M a ^ 2 + a ^ 2) ^ 2 * y
      = (1 - y) * (rp M a ^ 4 - (2 * rp M a ^ 2 * a ^ 2 + a ^ 4) * y - a ^ 4 * y ^ 2 - a ^ 4 * y ^ 3) by ring,
    mul_nonneg_iff_of_pos_left (by linarith)]

/-- **The horizon meets the embedding condition exactly when `a/M ≤ √3/2`**, from the Kerr metric. -/
theorem horizon_embeds_iff (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) :
    EmbedsR3 (horE M a) (horG M a) ↔ a / M ≤ √3 / 2 := by
  have hr := rp_pos hM a
  rw [← three_sq_le_iff hM ha h]
  constructor
  · intro H
    have hlim : Tendsto (fun y : ℝ => rp M a ^ 4 - (2 * rp M a ^ 2 * a ^ 2 + a ^ 4) * y - a ^ 4 * y ^ 2 - a ^ 4 * y ^ 3)
        (𝓝[<] 1) (𝓝 (rp M a ^ 4 - (2 * rp M a ^ 2 * a ^ 2 + a ^ 4) * 1 - a ^ 4 * 1 ^ 2 - a ^ 4 * 1 ^ 3)) :=
      ((by fun_prop : Continuous fun y : ℝ => rp M a ^ 4 - (2 * rp M a ^ 2 * a ^ 2 + a ^ 4) * y - a ^ 4 * y ^ 2
        - a ^ 4 * y ^ 3).tendsto 1).mono_left nhdsWithin_le_nhds
    have h0 := ge_of_tendsto hlim (by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with y hy
      have hθ : arccos y ∈ Ioo 0 π :=
        ⟨arccos_pos.2 hy.2, lt_of_le_of_ne (arccos_le_pi y) fun e => by rw [arccos_eq_pi] at e; linarith [hy.1]⟩
      have := (horizon_embeds_at hM ha h hθ).1 (H _ hθ)
      rwa [cos_arccos (by linarith [hy.1]) hy.2.le, abs_of_pos hy.1] at this)
    have e : rp M a ^ 4 - (2 * rp M a ^ 2 * a ^ 2 + a ^ 4) * 1 - a ^ 4 * 1 ^ 2 - a ^ 4 * 1 ^ 3
        = (rp M a ^ 2 + a ^ 2) * (rp M a ^ 2 - 3 * a ^ 2) := by ring
    rw [e, mul_nonneg_iff_of_pos_left (by positivity)] at h0
    linarith
  · intro H θ hθ
    rw [horizon_embeds_at hM ha h hθ]
    have hy0 := abs_nonneg (cos θ)
    have hy1 := abs_cos_le_one θ
    have e : 0 ≤ (rp M a ^ 2 + a ^ 2) * (rp M a ^ 2 - 3 * a ^ 2) := mul_nonneg (by positivity) (by linarith)
    have b1 : (2 * rp M a ^ 2 * a ^ 2 + a ^ 4) * |cos θ| ≤ 2 * rp M a ^ 2 * a ^ 2 + a ^ 4 :=
      mul_le_of_le_one_right (by positivity) hy1
    have b2 : a ^ 4 * |cos θ| ^ 2 ≤ a ^ 4 := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hy0 hy1)
    have b3 : a ^ 4 * |cos θ| ^ 3 ≤ a ^ 4 := mul_le_of_le_one_right (by positivity) (pow_le_one₀ hy0 hy1)
    nlinarith

/-! ## The rungs -/

/-- On a rung the spin is below the mass. -/
theorem rung_spin_le {D : ℝ} (hD : 2 < D) : √(D - 1) / 2 ≤ D / 4 := by
  rw [← sq_le_sq₀ (by positivity) (by positivity), div_pow, Real.sq_sqrt (by linarith)]
  nlinarith [sq_nonneg (D - 2)]

/-- **On the rung `D` the horizon's curvature tends to `4(D − 4)/((D − 1)D²)` at the pole**, from the Kerr metric. -/
theorem tendsto_gaussK_horizon_rung {D : ℝ} (hD : 2 < D) :
    Tendsto (gaussK (horE (D / 4) (√(D - 1) / 2)) (horG (D / 4) (√(D - 1) / 2))) (𝓝[>] 0)
      (𝓝 (4 * (D - 4) / ((D - 1) * D ^ 2))) := by
  rw [← horizonPoleCurvature_rung hD]
  exact tendsto_gaussK_horizon (by linarith) (by positivity) (rung_spin_le hD)

/-- **The horizon of the rung `D` meets the embedding condition exactly from the photon rung on**, `D ≥ 4`. -/
theorem horizon_embeds_rung_iff {D : ℝ} (hD : 2 < D) :
    EmbedsR3 (horE (D / 4) (√(D - 1) / 2)) (horG (D / 4) (√(D - 1) / 2)) ↔ 4 ≤ D := by
  rw [horizon_embeds_iff (by linarith) (by positivity) (rung_spin_le hD), embeds_rung_iff hD]

/-- **Among the primes `2` alone fails**: the horizon of the photon's hole at `p` meets the embedding condition iff `p ≠ 2`. -/
theorem horizon_embeds_prime_iff {p : ℕ} (hp : p.Prime) :
    EmbedsR3 (horE (((p : ℝ) + 1) / 4) (√(p : ℝ) / 2)) (horG (((p : ℝ) + 1) / 4) (√(p : ℝ) / 2)) ↔ p ≠ 2 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h := rung_spin_le (D := (p : ℝ) + 1) (by linarith)
  rw [add_sub_cancel_right] at h
  rw [horizon_embeds_iff (by linarith) (by positivity) h, embeds_prime_iff hp]

/-- **The corner's bound read on the Kerr metric**: RH says that every rung `D > 2` whose horizon's Gauss curvature tends to a
nonpositive value at the pole is definite. `rh_iff_corner` with `D ≤ 4` rewritten. -/
theorem rh_iff_horizon_curvature : RiemannHypothesis ↔
    ∀ D : ℝ, 2 < D → ∀ K : ℝ,
      Tendsto (gaussK (horE (D / 4) (√(D - 1) / 2)) (horG (D / 4) (√(D - 1) / 2))) (𝓝[>] 0) (𝓝 K) → K ≤ 0 →
        RH.FoldOrbits.RungDefinite D := by
  rw [rh_iff_horizonPoleCurvature]
  refine forall_congr' fun D => forall_congr' fun hD => ?_
  have ht := tendsto_gaussK_horizon (M := D / 4) (a := √(D - 1) / 2) (by linarith) (by positivity) (rung_spin_le hD)
  exact ⟨fun H K hK h0 => H (tendsto_nhds_unique ht hK ▸ h0), fun H h0 => H _ ht h0⟩

end RH.QueensKerr
