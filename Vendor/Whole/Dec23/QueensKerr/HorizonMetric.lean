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

/-- **The Gauss curvature of the horizon** between the poles, from the Kerr metric:
`2M r₊ (r₊² − 3a² cos²θ)/(r₊² + a² cos²θ)³`. -/
theorem gaussK_horizon (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    gaussK (horE M a) (horG M a) θ =
      2 * M * rp M a * (rp M a ^ 2 - 3 * a ^ 2 * cos θ ^ 2) / (rp M a ^ 2 + a ^ 2 * cos θ ^ 2) ^ 3 := by
  rw [horE_eq, horG_eq hM ha h, gaussK_oblate (rp_pos hM a) a hθ, rp_sq_add h ha, oblE]

/-- **At the pole the horizon's curvature tends to `horizonPoleCurvature`**, the closed form of Pelavas, Neary and Lake. -/
theorem tendsto_gaussK_horizon (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) :
    Tendsto (gaussK (horE M a) (horG M a)) (𝓝[>] 0) (𝓝 (horizonPoleCurvature M a)) := by
  have hr := rp_pos hM a
  have e : horizonPoleCurvature M a = (rp M a ^ 2 - 3 * a ^ 2) / (rp M a ^ 2 + a ^ 2) ^ 2 := by
    have : rp M a ^ 2 + a ^ 2 ≠ 0 := by positivity
    rw [horizonPoleCurvature, ← rp_sq_add h ha]
    field_simp
  rw [horE_eq, horG_eq hM ha h, e]
  exact tendsto_gaussK_oblate hr a

/-! ## The embedding condition -/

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

/-- **The horizon meets the embedding condition exactly when `a/M ≤ √3/2`**, from the Kerr metric. -/
theorem horizon_embeds_iff (hM : 0 < M) (ha : 0 ≤ a) (h : a ≤ M) :
    EmbedsR3 (horE M a) (horG M a) ↔ a / M ≤ √3 / 2 := by
  rw [horE_eq, horG_eq hM ha h, oblate_embeds_iff (rp_pos hM a), three_sq_le_iff hM ha h]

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
