import Vendor.Whole.Dec24.GravityLaw.HoleTable
import Vendor.Whole.Dec24.GravityLaw.CoverClock
import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Walls
import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.ClassesTwo

/-!
# The hole on the billiard table: the path crosses the walls and closes up

Tom, 2026-12-24: "let the path cross the walls", and "frobius going to 1/2 is the swap and cycle". `HoleTable.lean` has the shape
`holeShape M a k (pt t Z₀)` of the hole running to the boundary point `−Ω₊` and leaving every copy of the table. Here the copies are
folded back: a wall crossing is a reflection of `W` (sign `−1`, a swap), and the path closes up under an element of `W` of sign `+1`
(the cycle). Throughout `0 < M`, `0 < k`, `k² = M² − a²`, `|Z₀| < k`, and `A, B, C, D` are integers with `AD − BC = 1`.

* **The cycle near its fixed point.** `cycle_sub_fixed`: if `x₀` is real and fixed, `γz − x₀ = (z − x₀)/((Cz + D)(Cx₀ + D))`.
  `abs_log_multiplier`: `|log (Cx₀ + D)^(−2)| = |2 log |Cx₀ + D|| = 2 arcosh(|A + D|/2)`. `rung_hyperbolic_multiplier`: for the matrix of
  `HoleTable.rung_hyperbolic` this is its displacement on the half circle.
* **The path closes up.** `path_cycle`: a path with `e^t Im z → c > 0` and `(Re z − x₀)/Im z → 0` has
  `dist (γ z(t)) (z(t + 2 log |Cx₀ + D|)) → 0`. **`hole_cycle`**: so has the path of the hole, for every integer matrix of determinant `1`
  that fixes `−Ω₊`; `hole_cycle_hyperbolic`: for a hyperbolic one the shift is not `0` and its size is `2 arcosh(|A + D|/2)`. The sign of
  the shift is that of `log |Cx₀ + D|`: `γ` and `γ⁻¹` shift the path in opposite directions.
* **Invariant functions.** `tendsto_of_compact_orbit`: a continuous function invariant under an isometry `g` is uniformly continuous
  along points that powers of `g` bring back to a compact set. `blow_cycle`: in the coordinate `−1/(z − x₀) − κ` the cycle is the
  dilation by `(Cx₀ + D)²`, and the path is brought back to `coneBox`. **`path_function`**, **`hole_function`**: every continuous `F` with
  `F(γz) = F(z)` has `F(z(t + ℓ)) − F(z(t)) → 0`.
* **Observables and waves.** `hole_obs` for the observables `Obs`, `hole_wave` for the odd Hecke waves and their squared norms,
  **`hole_smeared`**: the integral of an observable against a continuous function on `[x₁, x₂] ⊂ (−k, k)`.
* **The rung of a prime**, `M = (p + 1)/4`, `a = √p/2`, `k = (p − 1)/4`; `rungPath p Z₀ t` is its path. With `(x, y)` the fundamental
  solution of `x² − 4p(p + 1)² y² = 1`: `cycle hp` is `z ↦ (xz − 4y)/(−p(p + 1)² y z + x)` in `W`, `period hp = 2 log(x + 2(p + 1) y √p)`.
  `exp_half_period`, `period_eq_arcosh`: `e^(ℓ/2) = x + 2(p + 1) y √p` and `ℓ = 2 arcosh x`. `chi_cycle`, `cycle_ne_one`, `cycle_circle`:
  sign `1`, not the identity, and it moves the points of `|z| = Ω₊` by `ℓ`. **`rung_cycle`**, **`rung_closes_up`**, **`rung_function`**,
  **`rung_obs`**, **`rung_wave`**, **`rung_smeared`**: the statements above with the period `ℓ(p)`, the same for every `Z₀`, every observable
  and every wave.
* **The two clocks.** `pellUnit_pow_irrational`: no positive power of `x + 2(p + 1) y √p` is rational. `period_div_log_irrational`:
  `ℓ(p)/log m` is irrational for every natural `m ≥ 2`. **`two_clocks`**: the step `log p` of the cover of degree `p` (`CoverClock.rung_boost`)
  and the period `ℓ(p)` of the closed path, with irrational ratio.
* **Swap and cycle.** **`swaps`**: `z ↦ −z̄`, `z ↦ 1 − z̄`, `z ↦ 1/z̄` are elements of `W` of sign `−1`, and each fixes exactly the points of its
  wall. **`swap_of_fixed`**: every element of `W` of sign `−1` with a fixed point in `ℍ` is conjugate in `W` to the first or the second
  (`ClassicalLimit.cd_ref`); `swapUnit_conj`: the third is conjugate to the second; `swap_fixes_wall`: its fixed points are a `W`-translate of a wall.
  `cycle_no_fixed_point`: the cycle fixes no point of `ℍ`.

What is not here: the order in which the path crosses the walls, and the cycle written as a word in the three swaps; whether `cycle hp`
is a primitive element of `W`, and so whether `ℓ(p)` is the least period; that an observable's limit along the path is not constant; a
rate for the limits. The limits say that the difference over one period tends to `0`; they do not give a limiting periodic function.

On the proof path: it is the statement about the classical side for the hole whose path crosses the walls, where the hypothesis "the
points stay in one copy of the table" of `ClassicalLimit` fails (`HoleTable.rung_leaves_every_copy`).
-/

set_option autoImplicit false

-- as in `HoleTable.lean`: with these two global instances `simp` cannot decide an equation of indices.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.HoleBilliard

open Real Filter Set UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.Gowdy RH.GravityLaw.KerrInterior
  RH.GravityLaw.KerrVelocity RH.GravityLaw.HoleTable
open RH.KerrComplexTime (omp)
open RH.GravityLaw.ManyPoints (Obs)
open scoped Topology MatrixGroups Interval

variable {A B C D : ℤ} {x₀ : ℝ}

/-! ## 1. The cycle near its fixed point -/

theorem den_ne {A B C D : ℤ} (h : A * D - B * C = 1) (z : ℍ) : (C : ℂ) * z + D ≠ 0 := by
  intro h0
  have h1 := congrArg Complex.re h0
  have h2 := congrArg Complex.im h0
  simp at h1 h2
  rcases h2 with h2 | h2
  · rw [h2] at h1 h
    simp at h1
    rw [h1] at h
    simp at h
  · exact z.im_pos.ne' h2

/-- The action of the integer matrix in complex coordinates. -/
theorem cycle_coe (h : A * D - B * C = 1) (z : ℍ) : (rho (gl A B C D h) z : ℂ) = ((A : ℂ) * z + B) / ((C : ℂ) * z + D) := by
  have hs : (gl A B C D h).val.det = 1 := by rw [gl_val, Matrix.det_fin_two_of]; exact h
  rw [rho_of_det_one hs, coe_specialLinearGroup_apply]
  simp [toSL, gl_val]

theorem fixed_mul (h : A * D - B * C = 1) (hx : (A : ℝ) * x₀ + B = x₀ * (C * x₀ + D)) :
    ((A : ℝ) - C * x₀) * (C * x₀ + D) = 1 := by
  have hdet : (A : ℝ) * D - B * C = 1 := by exact_mod_cast h
  linear_combination hdet + (C : ℝ) * hx

theorem fixed_ne (h : A * D - B * C = 1) (hx : (A : ℝ) * x₀ + B = x₀ * (C * x₀ + D)) : (C : ℝ) * x₀ + D ≠ 0 :=
  right_ne_zero_of_mul_eq_one (fixed_mul h hx)

/-- **The cycle near its fixed point**: `γz − x₀ = (z − x₀)/((Cz + D)(Cx₀ + D))`. -/
theorem cycle_sub_fixed (h : A * D - B * C = 1) (hx : (A : ℝ) * x₀ + B = x₀ * (C * x₀ + D)) (z : ℍ) :
    (rho (gl A B C D h) z : ℂ) - x₀ = ((z : ℂ) - x₀) / (((C : ℂ) * z + D) * ((C : ℂ) * x₀ + D)) := by
  have h1 := den_ne h z
  have h2 : (C : ℂ) * x₀ + D ≠ 0 := by exact_mod_cast fixed_ne h hx
  have h3 : ((A : ℂ) - C * x₀) * (C * x₀ + D) = 1 := by exact_mod_cast fixed_mul h hx
  have h4 : (A : ℂ) * x₀ + B = x₀ * (C * x₀ + D) := by exact_mod_cast hx
  rw [cycle_coe h, div_sub' h1, div_eq_div_iff h1 (mul_ne_zero h1 h2)]
  linear_combination ((C : ℂ) * z + D) * (((z : ℂ) - x₀) * h3 + ((C : ℂ) * x₀ + D) * h4)

/-- **The multiplier and the displacement**: with `μ = (C x₀ + D)^(−2)`, `|log μ| = 2 arcosh(|A + D|/2)`. -/
theorem abs_log_multiplier (h : A * D - B * C = 1) (hx : (A : ℝ) * x₀ + B = x₀ * (C * x₀ + D)) :
    |log (((C : ℝ) * x₀ + D) ^ (-2 : ℤ))| = 2 * arcosh (|(A : ℝ) + D| / 2) ∧
      abs (2 * log |(C : ℝ) * x₀ + D|) = 2 * arcosh (|(A : ℝ) + D| / 2) := by
  have h1 := fixed_mul h hx
  have h2 := fixed_ne h hx
  obtain ⟨e, he⟩ : ∃ e, (C : ℝ) * x₀ + D = e := ⟨_, rfl⟩
  have hs : (A : ℝ) + D = e⁻¹ + e := by
    rw [he] at h1
    rw [← eq_inv_of_mul_eq_one_left h1, ← he]; ring
  rw [he] at h2 ⊢
  have key : abs (log |e|) = arcosh (|(A : ℝ) + D| / 2) := by
    rw [← arcosh_cosh (abs_nonneg (log |e|)), cosh_abs, cosh_log (abs_pos.2 h2), hs]
    congr 2
    rw [← abs_inv]
    rcases lt_or_gt_of_ne h2 with h0 | h0
    · have := inv_lt_zero.2 h0
      rw [abs_of_neg h0, abs_of_neg this, abs_of_neg (by linarith)]; ring
    · have := inv_pos.2 h0
      rw [abs_of_pos h0, abs_of_pos this, abs_of_pos (by linarith)]; ring
  constructor
  · rw [log_zpow, abs_mul, ← log_abs, key]; norm_num
  · rw [abs_mul, key]; norm_num

/-- For the matrix of `HoleTable.rung_hyperbolic` the displacement on the half circle is `|log μ|`, at both of its fixed points. -/
theorem rung_hyperbolic_multiplier {p : ℕ} (hp : p.Prime) : ∃ (A B C D : ℤ) (h : A * D - B * C = 1), C ≠ 0 ∧ 2 < A + D ∧
    ∀ x₀ : ℝ, x₀ = -omp (((p : ℝ) + 1) / 4) (√p / 2) ∨ x₀ = omp (((p : ℝ) + 1) / 4) (√p / 2) →
      (A : ℝ) * x₀ + B = x₀ * (C * x₀ + D) ∧
      |log (((C : ℝ) * x₀ + D) ^ (-2 : ℤ))| = 2 * arcosh (((A : ℝ) + D) / 2) ∧
      ∀ z ∈ horizonCircle (((p : ℝ) + 1) / 4) (√p / 2),
        dist z (rho (gl A B C D h) z) = |log (((C : ℝ) * x₀ + D) ^ (-2 : ℤ))| := by
  obtain ⟨A, B, C, D, h, hC, ht, hx, -, hd⟩ := rung_hyperbolic hp
  refine ⟨A, B, C, D, h, hC, ht, fun x₀ h0 => ?_⟩
  have e := (abs_log_multiplier h (hx x₀ h0)).1
  have ht' : (2 : ℝ) < A + D := by exact_mod_cast ht
  rw [abs_of_pos (by linarith : (0 : ℝ) < A + D)] at e
  exact ⟨hx x₀ h0, e, fun z hz => by rw [hd z hz, e]⟩

/-! ## 2. The path closes up -/

/-- Two families over the same boundary point, both asymptotically vertical and of asymptotically equal heights, approach. -/
theorem tendsto_dist_of_slope {ι : Type*} {l : Filter ι} {u v : ι → ℍ} {x : ℝ}
    (hu : Tendsto (fun i => ((u i).re - x) / (u i).im) l (𝓝 0)) (hv : Tendsto (fun i => ((v i).re - x) / (v i).im) l (𝓝 0))
    (hr : Tendsto (fun i => (u i).im / (v i).im) l (𝓝 1)) : Tendsto (fun i => dist (u i) (v i)) l (𝓝 0) := by
  apply tendsto_dist_of_cosh
  have h := (((((hu.mul hr).sub hv).pow 2).add (hr.pow 2)).add_const 1).div (hr.const_mul 2) (by norm_num)
  norm_num at h
  refine h.congr fun i => ?_
  have h1 := (u i).im_pos.ne'
  have h2 := (v i).im_pos.ne'
  rw [cosh_dist']
  simp only [Pi.div_apply]
  field_simp
  ring

/-- **A path that falls onto a fixed point of the cycle vertically, at unit speed, is moved along itself by the cycle.** -/
theorem path_cycle {z : ℝ → ℍ} {c : ℝ} (hc : 0 < c) (him : Tendsto (fun t => exp t * (z t).im) atTop (𝓝 c))
    (hs : Tendsto (fun t => ((z t).re - x₀) / (z t).im) atTop (𝓝 0))
    (h : A * D - B * C = 1) (hx : (A : ℝ) * x₀ + B = x₀ * (C * x₀ + D)) :
    Tendsto (fun t => dist (rho (gl A B C D h) (z t)) (z (t + 2 * log |(C : ℝ) * x₀ + D|))) atTop (𝓝 0) := by
  have he := fixed_ne h hx
  have him0 : Tendsto (fun t => (z t).im) atTop (𝓝 0) := by
    have h1 := tendsto_exp_neg_atTop_nhds_zero.mul him
    rw [zero_mul] at h1
    refine h1.congr fun t => ?_
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  have hre : Tendsto (fun t => (z t).re) atTop (𝓝 x₀) := by
    have h1 := (hs.mul him0).add_const x₀
    rw [zero_mul, zero_add] at h1
    refine h1.congr fun t => ?_
    rw [div_mul_cancel₀ _ (z t).im_pos.ne', sub_add_cancel]
  have hN : Tendsto (fun t => ((C : ℝ) * (z t).re + D) ^ 2 + ((C : ℝ) * (z t).im) ^ 2) atTop (𝓝 (((C : ℝ) * x₀ + D) ^ 2)) := by
    have := (((hre.const_mul (C : ℝ)).add_const (D : ℝ)).pow 2).add ((him0.const_mul (C : ℝ)).pow 2)
    simpa using this
  have hshift : Tendsto (fun t : ℝ => t + 2 * log |(C : ℝ) * x₀ + D|) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  refine tendsto_dist_of_slope (x := x₀) ?_ (hs.comp hshift) ?_
  · have h1 := ((hs.mul ((hre.const_mul (C : ℝ)).add_const (D : ℝ))).add (him0.const_mul (C : ℝ))).div_const ((C : ℝ) * x₀ + D)
    rw [zero_mul, mul_zero, add_zero, zero_div] at h1
    refine h1.congr fun t => ?_
    obtain ⟨hq, hi, hr, -⟩ := rho_gl h (z t)
    have hy := (z t).im_pos.ne'
    have hm := fixed_mul h hx
    have e1 : ((rho (gl A B C D h) (z t)).re - x₀) * (((C : ℝ) * (z t).re + D) ^ 2 + ((C : ℝ) * (z t).im) ^ 2) * (C * x₀ + D) =
        ((z t).re - x₀) * (C * (z t).re + D) + C * (z t).im ^ 2 := by
      linear_combination ((C : ℝ) * x₀ + D) * hr + (((C : ℝ) * (z t).re + D) * ((z t).re - x₀) + C * (z t).im ^ 2) * hm +
        ((C : ℝ) * (z t).re + D) * (C * x₀ + D) * hx
    have e2 : (((z t).re - x₀) / (z t).im * (C * (z t).re + D) + C * (z t).im) * (z t).im =
        ((z t).re - x₀) * (C * (z t).re + D) + C * (z t).im ^ 2 := by field_simp
    rw [← mul_div_mul_right ((rho (gl A B C D h) (z t)).re - x₀) _ hq.ne', hi, div_eq_div_iff he hy, e2, ← e1]
  · have h1 := (him.div (him.comp hshift) hc.ne').div hN (pow_ne_zero 2 he)
    have h2 := h1.mul_const (((C : ℝ) * x₀ + D) ^ 2)
    rw [div_self hc.ne', div_mul_cancel₀ _ (pow_ne_zero 2 he)] at h2
    refine h2.congr fun t => ?_
    obtain ⟨hq, hi, -, -⟩ := rho_gl h (z t)
    have hy := (z (t + 2 * log |(C : ℝ) * x₀ + D|)).im_pos.ne'
    have e2 : exp (t + 2 * log |(C : ℝ) * x₀ + D|) = exp t * ((C : ℝ) * x₀ + D) ^ 2 := by
      rw [exp_add, two_mul, exp_add, exp_log (abs_pos.2 he), abs_mul_abs_self]; ring
    simp only [Pi.div_apply, Function.comp]
    rw [e2, eq_div_iff hy]
    have h3 : (rho (gl A B C D h) (z t)).im = (z t).im / (((C : ℝ) * (z t).re + D) ^ 2 + ((C : ℝ) * (z t).im) ^ 2) := by
      rw [eq_div_iff hq.ne', hi]
    rw [h3]
    have := (exp_pos t).ne'
    field_simp


variable {M a k Z₀ : ℝ}

/-- **The path of the hole closes up on the table**, general form. -/
theorem hole_cycle (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) (h : A * D - B * C = 1)
    (hx : (A : ℝ) * -omp M a + B = -omp M a * (C * -omp M a + D)) :
    Tendsto (fun t => dist (rho (gl A B C D h) (holeShape M a k (pt t Z₀)))
      (holeShape M a k (pt (t + 2 * log |(C : ℝ) * -omp M a + D|) Z₀))) atTop (𝓝 0) :=
  path_cycle (one_div_pos.2 (gff_end_pos a hM hk hZ)) (holeShape_im_scaled a hM hk hZ)
    (by simpa only [sub_neg_eq_add] using holeShape_slope_tendsto hM hk hkM hZ) h hx

/-- The same for a hyperbolic element: the shift is not zero, and its size is the displacement `2 arcosh(|A + D|/2)`. -/
theorem hole_cycle_hyperbolic (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) (h : A * D - B * C = 1)
    (hx : (A : ℝ) * -omp M a + B = -omp M a * (C * -omp M a + D)) (ht : 2 < |(A : ℝ) + D|) :
    ∃ ℓ : ℝ, ℓ ≠ 0 ∧ |ℓ| = 2 * arcosh (|(A : ℝ) + D| / 2) ∧
      Tendsto (fun t => dist (rho (gl A B C D h) (holeShape M a k (pt t Z₀))) (holeShape M a k (pt (t + ℓ) Z₀))) atTop (𝓝 0) := by
  have h1 := (abs_log_multiplier h hx).2
  refine ⟨_, fun h0 => ?_, h1, hole_cycle hM hk hkM hZ h hx⟩
  rw [h0, abs_zero] at h1
  linarith [arcosh_pos (show 1 < |(A : ℝ) + D| / 2 by linarith)]

/-! ## 3. Functions invariant under the cycle -/

/-- **A continuous function invariant under `g` is uniformly continuous along a family whose points `g` brings back to a compact set.** -/
theorem tendsto_of_compact_orbit {ι X G E : Type*} {l : Filter ι} [PseudoMetricSpace X] [Group G] [MulAction G X]
    [IsIsometricSMul G X] [PseudoMetricSpace E] {F : X → E} (hF : Continuous F) {g : G} (hg : ∀ x, F (g • x) = F x)
    {K : Set X} (hK : IsCompact K) {u v : ι → X} (hu : ∀ᶠ i in l, ∃ n : ℤ, g ^ n • u i ∈ K)
    (hd : Tendsto (fun i => dist (u i) (v i)) l (𝓝 0)) : Tendsto (fun i => dist (F (u i)) (F (v i))) l (𝓝 0) := by
  have hinv : ∀ (n : ℤ) (x : X), F (g ^ n • x) = F x := by
    intro n
    induction n using Int.induction_on with
    | zero => intro x; rw [zpow_zero, one_smul]
    | succ n ih => intro x; rw [zpow_add_one, mul_smul, ih, hg]
    | pred n ih =>
      intro x
      rw [zpow_sub_one, mul_smul, ih, ← hg (g⁻¹ • x), smul_inv_smul]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hU := hK.uniformContinuousAt_of_continuousAt F (fun x _ => hF.continuousAt) (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hV⟩ := Metric.mem_uniformity_dist.1 hU
  filter_upwards [hu, (tendsto_order.1 hd).2 δ hδ] with i ⟨n, hn⟩ hi
  have h1 : dist (g ^ n • u i) (g ^ n • v i) < δ := by rwa [dist_smul]
  have h2 : dist (F (g ^ n • u i)) (F (g ^ n • v i)) < ε := hV h1 hn
  rw [hinv, hinv] at h2
  rwa [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg]

theorem exists_zpow_mem {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) :
    ∃ R : ℝ, ∀ y : ℝ, 0 < y → ∃ n : ℤ, 1 ≤ q ^ n * y ∧ q ^ n * y ≤ R := by
  have key : ∀ q : ℝ, 1 < q → ∀ y : ℝ, 0 < y → ∃ n : ℤ, 1 ≤ q ^ n * y ∧ q ^ n * y ≤ q := by
    intro q hq y hy
    have hq0 : 0 < q := by linarith
    obtain ⟨n, h1, h2⟩ := exists_mem_Ico_zpow hy hq
    have hp : 0 < q ^ n := zpow_pos hq0 n
    refine ⟨-n, ?_, ?_⟩
    · rw [zpow_neg, inv_mul_eq_div, one_le_div hp]; exact h1
    · rw [zpow_neg, inv_mul_eq_div, div_le_iff₀ hp]
      rw [zpow_add_one₀ hq0.ne'] at h2
      linarith
  rcases lt_or_gt_of_ne hq1 with h | h
  · refine ⟨q⁻¹, fun y hy => ?_⟩
    obtain ⟨n, h1⟩ := key q⁻¹ ((one_lt_inv₀ hq).2 h) y hy
    refine ⟨-n, ?_⟩
    rwa [zpow_neg, ← inv_zpow]
  · exact ⟨q, key q h⟩

/-- The part of a cone about the imaginary axis between two heights. -/
def coneBox (R : ℝ) : Set ℍ := {w | |w.re| ≤ w.im ∧ 1 ≤ w.im ∧ w.im ≤ R}

theorem isCompact_coneBox (R : ℝ) : IsCompact (coneBox R) := by
  let K : Set ℂ := {w | |w.re| ≤ w.im ∧ 1 ≤ w.im ∧ w.im ≤ R}
  have hc : IsClosed K := (isClosed_le Complex.continuous_re.abs Complex.continuous_im).inter
    ((isClosed_le continuous_const Complex.continuous_im).inter (isClosed_le Complex.continuous_im continuous_const))
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded hc ((Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R + R)).subset ?_)
    rintro w ⟨h1, h2, h3⟩
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ w.im)]
    linarith
  exact (isEmbedding_coe.isInducing.isCompact_preimage_iff fun z hz => ⟨⟨z, lt_of_lt_of_le one_pos hz.2.1⟩, rfl⟩).2 hK

/-- The map `z ↦ −1/(z − x₀) − κ`, which carries `x₀` to the cusp. -/
def blow (x₀ κ : ℝ) : SL(2, ℝ) := ⟨!![-κ, κ * x₀ - 1; 1, -x₀], by rw [Matrix.det_fin_two_of]; ring⟩

theorem blow_coe (x₀ κ : ℝ) (z : ℍ) : ((blow x₀ κ • z : ℍ) : ℂ) = -κ - 1 / ((z : ℂ) - x₀) := by
  have h : (z : ℂ) - x₀ ≠ 0 := fun h0 => z.im_pos.ne' (by simpa using congrArg Complex.im h0)
  rw [coe_specialLinearGroup_apply]
  simp only [blow, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Algebra.algebraMap_self, RingHom.id_apply]
  push_cast
  rw [one_mul, ← sub_eq_add_neg, eq_sub_iff_add_eq, ← add_div, div_eq_iff h]
  ring

/-- **After `blow` the cycle is the dilation by `(C x₀ + D)²`.** -/
theorem blow_cycle (h : A * D - B * C = 1) (hx : (A : ℝ) * x₀ + B = x₀ * (C * x₀ + D)) {κ : ℝ}
    (hκ : κ * (((C : ℝ) * x₀ + D) ^ 2 - 1) = ((C : ℝ) * x₀ + D) * C) (z : ℍ) :
    ((blow x₀ κ • rho (gl A B C D h) z : ℍ) : ℂ) = (((C : ℝ) * x₀ + D) ^ 2 : ℝ) * ((blow x₀ κ • z : ℍ) : ℂ) := by
  have h0 : (z : ℂ) - x₀ ≠ 0 := fun h0 => z.im_pos.ne' (by simpa using congrArg Complex.im h0)
  have h1 := den_ne h z
  have h2 : (C : ℂ) * x₀ + D ≠ 0 := by exact_mod_cast fixed_ne h hx
  have h3 : (κ : ℂ) * (((C : ℂ) * x₀ + D) ^ 2 - 1) = ((C : ℂ) * x₀ + D) * C := by exact_mod_cast hκ
  rw [blow_coe, blow_coe, cycle_sub_fixed h hx, one_div_div]
  push_cast
  field_simp
  linear_combination ((z : ℂ) - x₀) * h3

theorem blow_zpow (h : A * D - B * C = 1) (hx : (A : ℝ) * x₀ + B = x₀ * (C * x₀ + D)) {κ : ℝ}
    (hκ : κ * (((C : ℝ) * x₀ + D) ^ 2 - 1) = ((C : ℝ) * x₀ + D) * C) {g : W} (hg : (g : Equiv.Perm ℍ) = rho (gl A B C D h))
    (n : ℤ) : ∀ z : ℍ, ((blow x₀ κ • (g ^ n • z) : ℍ) : ℂ) = (((((C : ℝ) * x₀ + D) ^ 2) ^ n : ℝ) : ℂ) * ((blow x₀ κ • z : ℍ) : ℂ) := by
  have he : (((((C : ℝ) * x₀ + D) ^ 2 : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (fixed_ne h hx)
  have h1 : ∀ z : ℍ, ((blow x₀ κ • (g • z) : ℍ) : ℂ) = (((C : ℝ) * x₀ + D) ^ 2 : ℝ) * ((blow x₀ κ • z : ℍ) : ℂ) := fun z => by
    rw [W_smul, hg]; exact blow_cycle h hx hκ z
  generalize ((C : ℝ) * x₀ + D) ^ 2 = q at he h1
  have hq : q ≠ 0 := by exact_mod_cast he
  induction n using Int.induction_on with
  | zero => intro z; rw [zpow_zero, one_smul, zpow_zero, Complex.ofReal_one, one_mul]
  | succ n ih =>
    intro z
    rw [zpow_add_one, mul_smul, ih, h1, zpow_add_one₀ hq]
    push_cast
    ring
  | pred n ih =>
    intro z
    have h2 := h1 (g⁻¹ • z)
    rw [smul_inv_smul] at h2
    rw [zpow_sub_one, mul_smul, ih, h2, zpow_sub_one₀ hq]
    push_cast
    field_simp

/-- **Uniform continuity along the cycle.** -/
theorem path_function {E : Type*} [PseudoMetricSpace E] {F : ℍ → E} (hF : Continuous F) {z : ℝ → ℍ} {c : ℝ} (hc : 0 < c)
    (him : Tendsto (fun t => exp t * (z t).im) atTop (𝓝 c))
    (hs : Tendsto (fun t => ((z t).re - x₀) / (z t).im) atTop (𝓝 0))
    (h : A * D - B * C = 1) (hx : (A : ℝ) * x₀ + B = x₀ * (C * x₀ + D)) (hinv : ∀ w, F (rho (gl A B C D h) w) = F w) :
    Tendsto (fun t => dist (F (z (t + 2 * log |(C : ℝ) * x₀ + D|))) (F (z t))) atTop (𝓝 0) := by
  have he := fixed_ne h hx
  by_cases h1 : ((C : ℝ) * x₀ + D) ^ 2 = 1
  · have h2 : |(C : ℝ) * x₀ + D| = 1 := by
      rcases sq_eq_one_iff.1 h1 with h3 | h3 <;> rw [h3] <;> simp
    simp [h2]
  have him0 : Tendsto (fun t => (z t).im) atTop (𝓝 0) := by
    have h1 := tendsto_exp_neg_atTop_nhds_zero.mul him
    rw [zero_mul] at h1
    refine h1.congr fun t => ?_
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  let g : W := ⟨rho (gl A B C D h), _, rfl⟩
  have hg : ∀ w, F (g • w) = F w := hinv
  let κ : ℝ := ((C : ℝ) * x₀ + D) * C / (((C : ℝ) * x₀ + D) ^ 2 - 1)
  have hκ : κ * (((C : ℝ) * x₀ + D) ^ 2 - 1) = ((C : ℝ) * x₀ + D) * C := div_mul_cancel₀ _ (sub_ne_zero.2 h1)
  obtain ⟨R, hR⟩ := exists_zpow_mem (by positivity : 0 < ((C : ℝ) * x₀ + D) ^ 2) h1
  have hK : IsCompact ((fun w : ℍ => blow x₀ κ • w) ⁻¹' coneBox R) :=
    (Homeomorph.smul (blow x₀ κ)).isCompact_preimage.2 (isCompact_coneBox R)
  have hsmall : Tendsto (fun t => κ * ((((z t).re - x₀) / (z t).im) ^ 2 + 1) * (z t).im + ((z t).re - x₀) / (z t).im) atTop (𝓝 0) := by
    have := ((((hs.pow 2).add_const 1).const_mul κ).mul him0).add hs
    simpa using this
  have hu : ∀ᶠ t in atTop, ∃ n : ℤ, g ^ n • z t ∈ (fun w : ℍ => blow x₀ κ • w) ⁻¹' coneBox R := by
    filter_upwards [(tendsto_order.1 hsmall.abs).2 1 (by simp)] with t ht
    have hy := (z t).im_pos
    have hN : 0 < ((z t).re - x₀) ^ 2 + (z t).im ^ 2 := by positivity
    have hb := blow_coe x₀ κ (z t)
    have hbi : (blow x₀ κ • z t).im = (z t).im / (((z t).re - x₀) ^ 2 + (z t).im ^ 2) := by
      have := congrArg Complex.im hb
      rw [coe_im] at this
      rw [this]
      simp [Complex.normSq_apply]
      ring
    have hbr : (blow x₀ κ • z t).re = -(κ * (((z t).re - x₀) ^ 2 + (z t).im ^ 2) + ((z t).re - x₀)) / (((z t).re - x₀) ^ 2 + (z t).im ^ 2) := by
      have := congrArg Complex.re hb
      rw [coe_re] at this
      rw [this]
      simp [Complex.normSq_apply]
      field_simp
      ring
    have hcone : |(blow x₀ κ • z t).re| ≤ (blow x₀ κ • z t).im := by
      rw [hbi, hbr, abs_div, abs_of_pos hN, abs_neg]
      refine div_le_div_of_nonneg_right ?_ hN.le
      have e : κ * (((z t).re - x₀) ^ 2 + (z t).im ^ 2) + ((z t).re - x₀) =
          (κ * ((((z t).re - x₀) / (z t).im) ^ 2 + 1) * (z t).im + ((z t).re - x₀) / (z t).im) * (z t).im := by field_simp
      rw [e, abs_mul, abs_of_pos hy]
      nlinarith
    obtain ⟨n, hn1, hn2⟩ := hR _ (blow x₀ κ • z t).im_pos
    have hz := blow_zpow h hx hκ (g := g) rfl n (z t)
    have hzi : (blow x₀ κ • (g ^ n • z t)).im = (((C : ℝ) * x₀ + D) ^ 2) ^ n * (blow x₀ κ • z t).im := by
      have := congrArg Complex.im hz
      rwa [coe_im, Complex.im_ofReal_mul, coe_im] at this
    have hzr : (blow x₀ κ • (g ^ n • z t)).re = (((C : ℝ) * x₀ + D) ^ 2) ^ n * (blow x₀ κ • z t).re := by
      have := congrArg Complex.re hz
      rwa [coe_re, Complex.re_ofReal_mul, coe_re] at this
    refine ⟨n, ?_, by rw [hzi]; exact hn1, by rw [hzi]; exact hn2⟩
    have hp : 0 < (((C : ℝ) * x₀ + D) ^ 2) ^ n := by positivity
    rw [hzi, hzr, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left hcone hp.le
  have hd : Tendsto (fun t => dist (z t) (g⁻¹ • z (t + 2 * log |(C : ℝ) * x₀ + D|))) atTop (𝓝 0) := by
    refine (path_cycle hc him hs h hx).congr fun t => ?_
    rw [← dist_smul g (z t), smul_inv_smul]
    rfl
  refine (tendsto_of_compact_orbit hF hg hK hu hd).congr fun t => ?_
  rw [← hg (g⁻¹ • _), smul_inv_smul, dist_comm]

/-- **Every function invariant under a cycle through `−Ω₊` becomes periodic along the path of the hole.** -/
theorem hole_function {E : Type*} [SeminormedAddCommGroup E] {F : ℍ → E} (hF : Continuous F) (hM : 0 < M) (hk : 0 < k)
    (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) (h : A * D - B * C = 1)
    (hx : (A : ℝ) * -omp M a + B = -omp M a * (C * -omp M a + D)) (hinv : ∀ w, F (rho (gl A B C D h) w) = F w) :
    Tendsto (fun t => F (holeShape M a k (pt (t + 2 * log |(C : ℝ) * -omp M a + D|) Z₀)) - F (holeShape M a k (pt t Z₀)))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [← dist_eq_norm]
  exact path_function (x₀ := -omp M a) (z := fun t => holeShape M a k (pt t Z₀)) hF
    (one_div_pos.2 (gff_end_pos a hM hk hZ)) (holeShape_im_scaled a hM hk hZ)
    (by simpa only [sub_neg_eq_add] using holeShape_slope_tendsto hM hk hkM hZ) h hx hinv

/-! ## 4. Observables and waves -/

theorem hole_obs (f : Obs) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) (h : A * D - B * C = 1)
    (hx : (A : ℝ) * -omp M a + B = -omp M a * (C * -omp M a + D)) :
    Tendsto (fun t => f.1 (holeShape M a k (pt (t + 2 * log |(C : ℝ) * -omp M a + D|) Z₀)) - f.1 (holeShape M a k (pt t Z₀)))
      atTop (𝓝 0) :=
  hole_function f.1.continuous hM hk hkM hZ h hx fun w => f.2 ⟨rho (gl A B C D h), _, rfl⟩ w

theorem wave_inv {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hψ : HeckeWave ψ s lam) (h : A * D - B * C = 1) (w : ℍ) :
    ψ (rho (gl A B C D h) w : ℍ) = ψ w := by
  have hs : (gl A B C D h).val.det = 1 := by rw [gl_val, Matrix.det_fin_two_of]; exact h
  rw [rho_of_det_one hs]
  exact hψ.inv _ w

theorem hole_wave {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hψ : HeckeWave ψ s lam) (hM : 0 < M) (hk : 0 < k)
    (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) (h : A * D - B * C = 1)
    (hx : (A : ℝ) * -omp M a + B = -omp M a * (C * -omp M a + D)) :
    Tendsto (fun t => ψ (holeShape M a k (pt (t + 2 * log |(C : ℝ) * -omp M a + D|) Z₀)) - ψ (holeShape M a k (pt t Z₀)))
        atTop (𝓝 0) ∧
      Tendsto (fun t => ‖ψ (holeShape M a k (pt (t + 2 * log |(C : ℝ) * -omp M a + D|) Z₀))‖ ^ 2 -
        ‖ψ (holeShape M a k (pt t Z₀))‖ ^ 2) atTop (𝓝 0) :=
  ⟨hole_function (F := fun w : ℍ => ψ w) hψ.continuous_upper hM hk hkM hZ h hx (wave_inv hψ h),
    hole_function (F := fun w : ℍ => ‖ψ w‖ ^ 2) (hψ.continuous_upper.norm.pow 2) hM hk hkM hZ h hx
      fun w => by rw [wave_inv hψ h]⟩

/-! ## 5. The smeared observables -/

/-- On a closed interval inside `(−k, k)` the points `(τ, θ)` are in the wedge from one time on. -/
theorem eventually_wedge_Icc {x₁ x₂ : ℝ} (h1 : -k < x₁) (h2 : x₂ < k) : ∀ᶠ t in atTop, ∀ θ ∈ Icc x₁ x₂, pt t θ ∈ wedge k := by
  have h := (tendsto_order.1 tendsto_exp_neg_atTop_nhds_zero).2 (min (x₁ + k) (k - x₂)) (lt_min (by linarith) (by linarith))
  filter_upwards [h] with t ht θ hθ
  obtain ⟨h3, h4⟩ := lt_min_iff.1 ht
  constructor
  · show -k < θ - exp (-t)
    linarith [hθ.1]
  · show θ + exp (-t) < k
    linarith [hθ.2]

open MeasureTheory in
/-- **The smeared observable becomes periodic.** -/
theorem hole_smeared (f : Obs) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (h : A * D - B * C = 1)
    (hx : (A : ℝ) * -omp M a + B = -omp M a * (C * -omp M a + D)) {x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂) (h1 : -k < x₁) (h2 : x₂ < k)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc x₁ x₂)) :
    Tendsto (fun τ => ∫ θ in x₁..x₂, w θ * (f.1 (holeShape M a k (pt (τ + 2 * log |(C : ℝ) * -omp M a + D|) θ)) -
      f.1 (holeShape M a k (pt τ θ)))) atTop (𝓝 0) := by
  have hev := eventually_wedge_Icc (k := k) h1 h2
  have hshift : Tendsto (fun t : ℝ => t + 2 * log |(C : ℝ) * -omp M a + D|) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hcont : ∀ t : ℝ, (∀ θ ∈ Icc x₁ x₂, pt t θ ∈ wedge k) → ContinuousOn (fun θ => f.1 (holeShape M a k (pt t θ))) (Icc x₁ x₂) := by
    intro t ht θ hθ
    have hp : Continuous fun θ : ℝ => pt t θ := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_id
    exact ((f.1.continuous.continuousAt.comp (continuousAt_holeShape a hM hk (ht θ hθ))).comp
      (f := fun θ : ℝ => pt t θ) hp.continuousAt).continuousWithinAt
  have hsub : Ι x₁ x₂ ⊆ Icc x₁ x₂ := by rw [uIoc_of_le h12]; exact Ioc_subset_Icc_self
  have key := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume) (a := x₁) (b := x₂) (l := atTop)
    (F := fun τ θ => w θ * (f.1 (holeShape M a k (pt (τ + 2 * log |(C : ℝ) * -omp M a + D|) θ)) - f.1 (holeShape M a k (pt τ θ))))
    (f := fun _ => (0 : ℝ)) (fun θ => |w θ| * (‖f.1‖ + ‖f.1‖)) ?_ ?_ ?_ ?_
  · simpa using key
  · filter_upwards [hev, hshift.eventually hev] with τ e1 e2
    exact ((hw.mul ((hcont _ e2).sub (hcont _ e1))).mono hsub).aestronglyMeasurable measurableSet_uIoc
  · refine Eventually.of_forall fun τ => ae_of_all _ fun θ _ => ?_
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (f.1.norm_coe_le_norm _) (f.1.norm_coe_le_norm _)))
      (abs_nonneg _)
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h12]
    exact hw.abs.mul continuousOn_const
  · refine ae_of_all _ fun θ hθ => ?_
    have hθ' := hsub hθ
    have := (hole_obs f hM hk hkM (Z₀ := θ) (abs_lt.2 ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩) h hx).const_mul (w θ)
    rwa [mul_zero] at this


/-! ## 6. The rung of a prime -/

variable {p : ℕ}

theorem exists_pell (hp : p.Prime) : ∃ s : Pell.Solution₁ (4 * (p * (p + 1) ^ 2) : ℤ), Pell.IsFundamental s :=
  Pell.IsFundamental.exists_of_not_isSquare (by have := hp.pos; positivity) (not_isSquare_rung hp)

/-- The fundamental solution of `x² − 4p(p + 1)² y² = 1`. -/
def pellSol (hp : p.Prime) : Pell.Solution₁ (4 * (p * (p + 1) ^ 2) : ℤ) := (exists_pell hp).choose

theorem pellSol_fund (hp : p.Prime) : Pell.IsFundamental (pellSol hp) := (exists_pell hp).choose_spec

theorem pellSol_prop (hp : p.Prime) : 1 < (pellSol hp).x ∧ 0 < (pellSol hp).y ∧
    (pellSol hp).x ^ 2 - 4 * (p * (p + 1) ^ 2) * (pellSol hp).y ^ 2 = 1 :=
  ⟨(pellSol_fund hp).1, (pellSol_fund hp).2.1, (pellSol hp).prop⟩

/-- The unit `x + 2(p + 1) y √p` of the fundamental solution. -/
def pellUnit (hp : p.Prime) : ℝ := (pellSol hp).x + 2 * (p + 1) * (pellSol hp).y * √p

/-- **The period of the closed path of the hole of `p`**: `2 log (x + 2(p + 1) y √p)`. -/
def period (hp : p.Prime) : ℝ := 2 * log (pellUnit hp)

theorem one_lt_pellUnit (hp : p.Prime) : 1 < pellUnit hp := by
  obtain ⟨h1, h2, -⟩ := pellSol_prop hp
  have h1' : (1 : ℝ) < (pellSol hp).x := by exact_mod_cast h1
  have h2' : (0 : ℝ) < (pellSol hp).y := by exact_mod_cast h2
  unfold pellUnit
  have : 0 ≤ 2 * ((p : ℝ) + 1) * (pellSol hp).y * √p := by positivity
  linarith

theorem period_pos (hp : p.Prime) : 0 < period hp := mul_pos two_pos (log_pos (one_lt_pellUnit hp))

/-- **`e^(ℓ/2) = x + 2(p + 1) y √p`.** -/
theorem exp_half_period (hp : p.Prime) :
    exp (period hp / 2) = (pellSol hp).x + 2 * (p + 1) * (pellSol hp).y * √p := by
  rw [period, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), exp_log (by linarith [one_lt_pellUnit hp]), pellUnit]

theorem cycle_det (hp : p.Prime) : (pellSol hp).x * (pellSol hp).x -
    -(4 * (pellSol hp).y) * -(p * (p + 1) ^ 2 * (pellSol hp).y) = 1 := by
  linear_combination (pellSol_prop hp).2.2

theorem cycle_ratio (hp : p.Prime) : ((-(4 * (pellSol hp).y) : ℤ) : ℝ) =
    ((-(p * (p + 1) ^ 2 * (pellSol hp).y) : ℤ) : ℝ) * omp (((p : ℝ) + 1) / 4) (√p / 2) ^ 2 := by
  push_cast
  linear_combination ((pellSol hp).y : ℝ) * rung_omp_sq (p := (p : ℝ)) (by exact_mod_cast hp.one_lt)

theorem cycle_fixes (hp : p.Prime) :
    (((pellSol hp).x : ℤ) : ℝ) * -omp (((p : ℝ) + 1) / 4) (√p / 2) + ((-(4 * (pellSol hp).y) : ℤ) : ℝ) =
      -omp (((p : ℝ) + 1) / 4) (√p / 2) * (((-(p * (p + 1) ^ 2 * (pellSol hp).y) : ℤ) : ℝ) *
        -omp (((p : ℝ) + 1) / 4) (√p / 2) + (pellSol hp).x) := by
  rw [cycle_ratio hp]; ring

/-- At `−Ω₊` the denominator of the cycle is the unit. -/
theorem cycle_unit (hp : p.Prime) : ((-(p * (p + 1) ^ 2 * (pellSol hp).y) : ℤ) : ℝ) * -omp (((p : ℝ) + 1) / 4) (√p / 2) +
    (pellSol hp).x = pellUnit hp := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hs : √(p : ℝ) ^ 2 = p := sq_sqrt (by linarith)
  have hs0 : √(p : ℝ) ≠ 0 := (sqrt_pos.2 (by linarith)).ne'
  have h2 : (p : ℝ) + 1 ≠ 0 := by linarith
  rw [rung_omp h1, pellUnit]
  push_cast
  field_simp
  linear_combination -((p : ℝ) + 1) * (pellSol hp).y * 2 * hs

theorem two_log_unit (hp : p.Prime) : 2 * log |((-(p * (p + 1) ^ 2 * (pellSol hp).y) : ℤ) : ℝ) *
    -omp (((p : ℝ) + 1) / 4) (√p / 2) + (pellSol hp).x| = period hp := by
  rw [cycle_unit, log_abs, period]

/-- **`ℓ = 2 arcosh x`**, half the trace. -/
theorem period_eq_arcosh (hp : p.Prime) : period hp = 2 * arcosh (pellSol hp).x := by
  have h := (abs_log_multiplier (cycle_det hp) (cycle_fixes hp)).2
  have h1 : (1 : ℝ) < (pellSol hp).x := by exact_mod_cast (pellSol_prop hp).1
  rw [two_log_unit, abs_of_pos (period_pos hp), abs_of_pos (by linarith)] at h
  rw [h]; congr 2; ring

/-- **The cycle of the hole of `p`**: `z ↦ (x z − 4y)/(−p(p + 1)² y z + x)`, in the group `W` of the table. -/
def cycle (hp : p.Prime) : W := ⟨rho (gl _ _ _ _ (cycle_det hp)), _, rfl⟩

theorem cycle_smul (hp : p.Prime) (z : ℍ) : cycle hp • z = rho (gl _ _ _ _ (cycle_det hp)) z := rfl

theorem chi_cycle (hp : p.Prime) : chi (cycle hp) = 1 := by
  rw [chi_eq (g := cycle hp) rfl, gl_val, Matrix.det_fin_two_of, cycle_det]
  norm_num

/-- The cycle maps the half circle `|z| = Ω₊` to itself and moves each of its points by `ℓ`. -/
theorem cycle_circle (hp : p.Prime) :
    (fun z : ℍ => cycle hp • z) '' horizonCircle (((p : ℝ) + 1) / 4) (√p / 2) = horizonCircle (((p : ℝ) + 1) / 4) (√p / 2) ∧
      ∀ z ∈ horizonCircle (((p : ℝ) + 1) / 4) (√p / 2), dist z (cycle hp • z) = period hp := by
  obtain ⟨hc, hd⟩ := circle_translation (cycle_det hp) (cycle_ratio hp)
  refine ⟨hc, fun z hz => ?_⟩
  have h1 : (1 : ℝ) ≤ (pellSol hp).x := by exact_mod_cast (pellSol_prop hp).1.le
  refine cosh_strictMonoOn.injOn dist_nonneg (period_pos hp).le ?_
  show cosh _ = cosh _
  rw [cycle_smul, hd z hz, period_eq_arcosh, cosh_two_mul, sinh_sq, cosh_arcosh h1]
  ring

theorem cycle_ne_one (hp : p.Prime) : cycle hp ≠ 1 := by
  intro h0
  have ha : 0 < √(p : ℝ) / 2 := by have := hp.pos; positivity
  have h2 := (cycle_circle hp).2 _ (arcPt_normSq (omp_pos (M := ((p : ℝ) + 1) / 4) ha) one_pos)
  rw [h0, one_smul, dist_self] at h2
  exact (period_pos hp).ne h2

/-- The shape of the hole of `p` along the path at `Z₀`. -/
def rungPath (p : ℕ) (Z₀ t : ℝ) : ℍ := holeShape (((p : ℝ) + 1) / 4) (√p / 2) (((p : ℝ) - 1) / 4) (pt t Z₀)

theorem rung_hyp (hp : p.Prime) : 0 < ((p : ℝ) + 1) / 4 ∧ 0 < ((p : ℝ) - 1) / 4 ∧
    (((p : ℝ) - 1) / 4) ^ 2 = (((p : ℝ) + 1) / 4) ^ 2 - (√p / 2) ^ 2 := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact ⟨by linarith, by linarith, (rung_k h1).1⟩

/-- **The path of the hole of `p` closes up on the table.** -/
theorem rung_cycle (hp : p.Prime) (hZ : |Z₀| < ((p : ℝ) - 1) / 4) :
    Tendsto (fun t => dist (cycle hp • rungPath p Z₀ t) (rungPath p Z₀ (t + period hp))) atTop (𝓝 0) := by
  obtain ⟨hM, hk, hkM⟩ := rung_hyp hp
  have h := hole_cycle hM hk hkM hZ (cycle_det hp) (cycle_fixes hp)
  rw [two_log_unit] at h
  exact h

/-- The statement with `g` and `ℓ` quantified: both depend on `p` alone. -/
theorem rung_closes_up (hp : p.Prime) : ∃ (g : W) (ℓ : ℝ), chi g = 1 ∧ g ≠ 1 ∧ 0 < ℓ ∧ ∀ Z₀ : ℝ, |Z₀| < ((p : ℝ) - 1) / 4 →
    Tendsto (fun t => dist (g • rungPath p Z₀ t) (rungPath p Z₀ (t + ℓ))) atTop (𝓝 0) :=
  ⟨cycle hp, period hp, chi_cycle hp, cycle_ne_one hp, period_pos hp, fun _ hZ => rung_cycle hp hZ⟩

/-- Every continuous function invariant under the cycle of `p` becomes periodic of period `ℓ(p)` along the path. -/
theorem rung_function {E : Type*} [SeminormedAddCommGroup E] {F : ℍ → E} (hF : Continuous F) (hp : p.Prime)
    (hZ : |Z₀| < ((p : ℝ) - 1) / 4) (hinv : ∀ z, F (cycle hp • z) = F z) :
    Tendsto (fun t => F (rungPath p Z₀ (t + period hp)) - F (rungPath p Z₀ t)) atTop (𝓝 0) := by
  obtain ⟨hM, hk, hkM⟩ := rung_hyp hp
  have h := hole_function hF hM hk hkM hZ (cycle_det hp) (cycle_fixes hp) hinv
  rw [two_log_unit] at h
  exact h

/-- **Every observable becomes periodic of period `ℓ(p)`.** -/
theorem rung_obs (hp : p.Prime) (f : Obs) (hZ : |Z₀| < ((p : ℝ) - 1) / 4) :
    Tendsto (fun t => f.1 (rungPath p Z₀ (t + period hp)) - f.1 (rungPath p Z₀ t)) atTop (𝓝 0) :=
  rung_function f.1.continuous hp hZ (f.2 _)

/-- **Every odd Hecke wave, and its square, becomes periodic of period `ℓ(p)`.** -/
theorem rung_wave (hp : p.Prime) {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hψ : HeckeWave ψ s lam) (hZ : |Z₀| < ((p : ℝ) - 1) / 4) :
    Tendsto (fun t => ψ (rungPath p Z₀ (t + period hp)) - ψ (rungPath p Z₀ t)) atTop (𝓝 0) ∧
      Tendsto (fun t => ‖ψ (rungPath p Z₀ (t + period hp))‖ ^ 2 - ‖ψ (rungPath p Z₀ t)‖ ^ 2) atTop (𝓝 0) :=
  ⟨rung_function (F := fun w : ℍ => ψ w) hψ.continuous_upper hp hZ (wave_inv hψ (cycle_det hp)),
    rung_function (F := fun w : ℍ => ‖ψ w‖ ^ 2) (hψ.continuous_upper.norm.pow 2) hp hZ
      fun w => by rw [cycle_smul, wave_inv hψ (cycle_det hp)]⟩

/-- **The classical side of the limit becomes periodic of period `ℓ(p)`.** -/
theorem rung_smeared (hp : p.Prime) (f : Obs) {x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂) (h1 : -(((p : ℝ) - 1) / 4) < x₁)
    (h2 : x₂ < ((p : ℝ) - 1) / 4) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc x₁ x₂)) :
    Tendsto (fun τ => ∫ θ in x₁..x₂, w θ * (f.1 (rungPath p θ (τ + period hp)) - f.1 (rungPath p θ τ))) atTop (𝓝 0) := by
  obtain ⟨hM, hk, hkM⟩ := rung_hyp hp
  have h := hole_smeared f hM hk hkM (cycle_det hp) (cycle_fixes hp) h12 h1 h2 hw
  rw [two_log_unit] at h
  exact h

/-! ## 7. The two clocks -/

theorem sqrt_pow_split (p : ℕ) (x y : ℤ) (n : ℕ) : ∃ X Y : ℤ, ((x : ℝ) + y * √p) ^ n = X + Y * √p ∧
    ((x : ℝ) - y * √p) ^ n = X - Y * √p := by
  have hs : √(p : ℝ) ^ 2 = p := sq_sqrt (Nat.cast_nonneg p)
  induction n with
  | zero => exact ⟨1, 0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨X, Y, h1, h2⟩ := ih
    refine ⟨X * x + Y * y * p, X * y + Y * x, ?_, ?_⟩
    · rw [pow_succ, h1]; push_cast; linear_combination (Y : ℝ) * y * hs
    · rw [pow_succ, h2]; push_cast; linear_combination (Y : ℝ) * y * hs

/-- **No positive power of the unit is rational.** -/
theorem pellUnit_pow_irrational (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) : Irrational (pellUnit hp ^ n) := by
  rintro ⟨r, hr⟩
  have hs : √(p : ℝ) ^ 2 = p := sq_sqrt (Nat.cast_nonneg p)
  obtain ⟨X, Y, h1, h2⟩ := sqrt_pow_split p (pellSol hp).x (2 * (p + 1) * (pellSol hp).y) n
  have e : ((pellSol hp).x : ℝ) + ((2 * (p + 1) * (pellSol hp).y : ℤ) : ℝ) * √p = pellUnit hp := by
    rw [pellUnit]; push_cast; ring
  have hprop : ((pellSol hp).x : ℝ) ^ 2 - 4 * (p * (p + 1) ^ 2) * (pellSol hp).y ^ 2 = 1 := by exact_mod_cast (pellSol_prop hp).2.2
  have e' : (((pellSol hp).x : ℝ) - ((2 * (p + 1) * (pellSol hp).y : ℤ) : ℝ) * √p) * pellUnit hp = 1 := by
    rw [pellUnit]; push_cast; linear_combination hprop - 4 * ((p : ℝ) + 1) ^ 2 * (pellSol hp).y ^ 2 * hs
  rw [e] at h1
  have hY : Y = 0 := by
    by_contra hY
    have hY' : (Y : ℝ) ≠ 0 := by exact_mod_cast hY
    refine hp.irrational_sqrt ⟨(r - X) / Y, ?_⟩
    push_cast
    rw [hr, h1]
    field_simp
    ring
  rw [hY] at h1 h2
  have h3 : pellUnit hp ^ n * pellUnit hp ^ n = 1 := by
    have := congrArg (· ^ n) e'
    simp only [mul_pow, one_pow] at this
    rw [h2] at this
    simp only [Int.cast_zero, zero_mul, add_zero, sub_zero] at h1 this
    linear_combination this + pellUnit hp ^ n * h1
  have h4 := one_lt_pow₀ (one_lt_pellUnit hp) hn
  nlinarith

/-- **`ℓ(p)/log m` is irrational** for every natural number `m ≥ 2`. -/
theorem period_div_log_irrational (hp : p.Prime) {m : ℕ} (hm : 2 ≤ m) : Irrational (period hp / log m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hl : 0 < log m := log_pos (by exact_mod_cast (by omega : 1 < m))
  have hu : 0 < pellUnit hp := by linarith [one_lt_pellUnit hp]
  rintro ⟨q, hq⟩
  have hq0 : 0 < q := by exact_mod_cast hq ▸ div_pos (period_pos hp) hl
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.2 hq0).le
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have e : (q : ℝ) = n / q.den := by
    conv_lhs => rw [← Rat.num_div_den q, hn]
    push_cast; rfl
  rw [e, div_eq_div_iff hd.ne' hl.ne', period] at hq
  have h1 : log (pellUnit hp ^ (2 * q.den)) = log ((m : ℝ) ^ n) := by
    rw [log_pow, log_pow]; push_cast; linarith
  have h2 := log_injOn_pos (mem_Ioi.2 (pow_pos hu _)) (mem_Ioi.2 (pow_pos hm0 _)) h1
  exact pellUnit_pow_irrational hp (mul_ne_zero two_ne_zero q.den_ne_zero) ⟨(m : ℚ) ^ n, by rw [h2]; push_cast; rfl⟩

/-- **The two clocks of the hole of `p`**: the boost between its horizons multiplies by `p`, and `log p = 2 touch(p + 1)` is the
step of the cover of degree `p`; the closed path has the period `ℓ(p) = 2 log (x + 2(p + 1) y √p) = 2 arcosh x`, with `(x, y)` the
fundamental solution of `x² − 4p(p + 1)² y² = 1`; the ratio of the two is irrational. -/
theorem two_clocks (hp : p.Prime) :
    (RH.KerrComplexTime.rp (((p : ℝ) + 1) / 4) (√p / 2) / RH.KerrComplexTime.rm (((p : ℝ) + 1) / 4) (√p / 2) = p ∧
      log p = 2 * RH.TouchStep.touch ((p : ℝ) + 1)) ∧
    (Pell.IsFundamental (pellSol hp) ∧ period hp = 2 * log ((pellSol hp).x + 2 * (p + 1) * (pellSol hp).y * √p) ∧
      period hp = 2 * arcosh (pellSol hp).x) ∧
    Irrational (period hp / log p) :=
  ⟨RH.GravityLaw.CoverClock.rung_boost (by exact_mod_cast hp.one_lt), ⟨pellSol_fund hp, rfl, period_eq_arcosh hp⟩,
    period_div_log_irrational hp hp.two_le⟩

/-! ## 8. Swap and cycle -/

open RH.GravityLaw.BianchiNine in
/-- The reflection `z ↦ −z̄` in the wall `Re z = 0`. -/
def swapZero : W := ⟨zeroRefl, _, rfl⟩

open RH.GravityLaw.BianchiNine in
/-- The reflection `z ↦ 1 − z̄` in the wall `Re z = 1/2`. -/
def swapHalf : W := ⟨halfRefl, _, rfl⟩

open RH.GravityLaw.BianchiNine in
/-- The reflection `z ↦ 1/z̄` in the wall `|z| = 1`. -/
def swapUnit : W := ⟨unitRefl, _, rfl⟩

theorem swapZero_coe (z : ℍ) : ((swapZero • z : ℍ) : ℂ) = -(starRingEnd ℂ) z := by
  rw [W_smul]; exact (congrArg _ (BianchiNine.zeroRefl_apply z)).trans (coe_J_smul z)

theorem swapHalf_coe (z : ℍ) : ((swapHalf • z : ℍ) : ℂ) = 1 - (starRingEnd ℂ) z := by
  rw [W_smul]
  apply Complex.ext
  · exact (BianchiNine.halfRefl_re z).trans (by simp)
  · exact (BianchiNine.halfRefl_im z).trans (by simp)

theorem swapUnit_coe (z : ℍ) : ((swapUnit • z : ℍ) : ℂ) = 1 / (starRingEnd ℂ) z := by
  rw [W_smul, one_div]; exact BianchiNine.unitRefl_coe z

/-- **The swaps**: the reflections in the three walls of the table have sign `−1`, and each fixes exactly the points of its wall. -/
theorem swaps : (chi swapZero = -1 ∧ ∀ z : ℍ, swapZero • z = z ↔ z.re = 0) ∧
    (chi swapHalf = -1 ∧ ∀ z : ℍ, swapHalf • z = z ↔ z.re = 1 / 2) ∧
    (chi swapUnit = -1 ∧ ∀ z : ℍ, swapUnit • z = z ↔ Complex.normSq z = 1) := by
  have hJ : JZ.val.det = -1 := (Matrix.det_fin_two_of _ _ _ _).trans (by norm_num)
  have hd : ∀ s : SL(2, ℤ), (BianchiNine.glZ s * JZ).val.det = -1 := fun s => by
    rw [Units.val_mul, Matrix.det_mul, hJ]
    have : (BianchiNine.glZ s).val.det = 1 := s.2
    rw [this]; norm_num
  refine ⟨⟨?_, fun z => ?_⟩, ⟨?_, fun z => ?_⟩, ⟨?_, fun z => ?_⟩⟩
  · rw [chi_eq (g := swapZero) (A := JZ) rfl, hJ]; norm_num
  · rw [UpperHalfPlane.ext_iff, swapZero_coe]
    constructor
    · intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    · intro h
      apply Complex.ext <;> simp [h]
  · rw [chi_eq (g := swapHalf) (A := BianchiNine.glZ ModularGroup.T * JZ) rfl, hd]; norm_num
  · rw [UpperHalfPlane.ext_iff, swapHalf_coe]
    constructor
    · intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    · intro h
      apply Complex.ext
      · simp [h]; norm_num
      · simp
  · rw [chi_eq (g := swapUnit) (A := BianchiNine.glZ ModularGroup.S * JZ) rfl, hd]; norm_num
  · have h0 : (starRingEnd ℂ) (z : ℂ) ≠ 0 := by simpa using z.ne_zero
    rw [UpperHalfPlane.ext_iff, swapUnit_coe, div_eq_iff h0, Complex.mul_conj]
    constructor
    · intro h; exact_mod_cast h.symm
    · intro h; rw [h]; simp

/-- **An element of `W` of sign `−1` that fixes a point is a swap**: it is conjugate in `W` to the reflection in `Re z = 0` or to
the reflection in `Re z = 1/2` (`cd_ref`). -/
theorem swap_of_fixed {g : W} (hg : chi g = -1) {z : ℍ} (hz : g • z = z) :
    ∃ h : W, g = h * swapZero * h⁻¹ ∨ g = h * swapHalf * h⁻¹ := by
  obtain ⟨A, rfl⟩ := ClassicalLimit.wr_surj g
  have hdet : A.val.det = -1 := by rw [ClassicalLimit.chi_wr] at hg; exact_mod_cast hg
  obtain ⟨hN, him, hre⟩ := ClassicalLimit.wr_coord A z
  rw [hz] at him hre
  have hN1 : ClassicalLimit.Nq A z = 1 := by
    rw [eq_div_iff hN.ne'] at him
    exact mul_left_cancel₀ z.im_pos.ne' (by rw [him, mul_one])
  rw [hN1, div_one] at hre
  unfold ClassicalLimit.Nq at hN1
  have hdR : (A.val 0 0 : ℝ) * A.val 1 1 - A.val 0 1 * A.val 1 0 = -1 := by
    rw [Matrix.det_fin_two] at hdet; exact_mod_cast hdet
  have ht : A.val.trace = 0 := by
    have : (A.val 0 0 : ℝ) + A.val 1 1 = 0 := by
      linear_combination -(A.val 1 0 : ℝ) * hre - (A.val 0 0 : ℝ) * hN1 + ((A.val 1 0 : ℝ) * z.re + A.val 1 1) * hdR
    rw [Matrix.trace_fin_two]; exact_mod_cast this
  have h1 : ClassicalLimit.wr A ≠ 1 := fun h0 => by rw [h0, chi_one] at hg; norm_num at hg
  obtain ⟨i, h, hi⟩ := ClassicalLimit.cd_ref.cov ⟨ClassicalLimit.wr A, A, rfl, ⟨ht, hdet⟩, h1⟩
  have hv := (congrArg ClassicalLimit.Cls.val hi).symm
  cases i
  · exact ⟨h, Or.inl hv⟩
  · refine ⟨h, Or.inr ?_⟩
    have e : ClassicalLimit.wr ClassicalLimit.J1 = swapHalf := by
      refine Subtype.ext (congrArg rho (Units.ext ?_))
      show (!![-1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] * !![-1, 0; 0, 1]
      rw [Matrix.mul_fin_two]
      norm_num
    rw [← e]; exact hv

/-- The reflection in the circle `|z| = 1` is conjugate in `W` to the reflection in `Re z = 1/2`, by `z ↦ z/(z + 1)`. -/
theorem swapUnit_conj : ∃ h : W, chi h = 1 ∧ swapUnit = h⁻¹ * swapHalf * h := by
  refine ⟨ClassicalLimit.wr ClassicalLimit.L1, ?_, ?_⟩
  · have hd : ClassicalLimit.L1.val.det = 1 := (Matrix.det_fin_two_of _ _ _ _).trans (by norm_num)
    rw [ClassicalLimit.chi_wr, hd]; norm_num
  · rw [mul_assoc, eq_inv_mul_iff_mul_eq]
    refine Subtype.ext ?_
    show rho ClassicalLimit.L1 * rho (BianchiNine.glZ ModularGroup.S * JZ) =
      rho (BianchiNine.glZ ModularGroup.T * JZ) * rho ClassicalLimit.L1
    rw [← map_mul, ← map_mul, ← rho_neg]
    refine congrArg rho (Units.ext ?_)
    show -((!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) * (!![0, -1; 1, 0] * !![-1, 0; 0, 1])) =
      !![1, 1; 0, 1] * !![-1, 0; 0, 1] * !![1, 0; 1, 1]
    simp only [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- So its fixed points are a `W`-translate of a wall. -/
theorem swap_fixes_wall {g : W} (hg : chi g = -1) {z : ℍ} (hz : g • z = z) :
    ∃ h : W, {w : ℍ | g • w = w} = (fun w : ℍ => h • w) '' {w | w.re = 0} ∨
      {w : ℍ | g • w = w} = (fun w : ℍ => h • w) '' {w | w.re = 1 / 2} := by
  have key : ∀ (h r : W) (L : Set ℍ), (∀ w : ℍ, r • w = w ↔ w ∈ L) → {w : ℍ | (h * r * h⁻¹) • w = w} = (fun w : ℍ => h • w) '' L := by
    intro h r L hr
    ext w
    constructor
    · intro hw
      refine ⟨h⁻¹ • w, (hr _).1 ?_, smul_inv_smul h w⟩
      have : (h * r * h⁻¹) • w = w := hw
      rw [mul_smul, mul_smul] at this
      exact eq_inv_smul_iff.2 this
    · rintro ⟨w, hw, rfl⟩
      show (h * r * h⁻¹) • h • w = h • w
      rw [mul_smul, inv_smul_smul, mul_smul, (hr w).2 hw]
  obtain ⟨h, rfl | rfl⟩ := swap_of_fixed hg hz
  · exact ⟨h, Or.inl (key h _ _ swaps.1.2)⟩
  · exact ⟨h, Or.inr (key h _ _ swaps.2.1.2)⟩

/-- The cycle of the hole of `p` fixes no point of `ℍ`. -/
theorem cycle_no_fixed_point (hp : p.Prime) (z : ℍ) : cycle hp • z ≠ z := by
  intro hz
  obtain ⟨hq, hi, hr, -⟩ := rho_gl (cycle_det hp) z
  have h1 : (1 : ℝ) < (pellSol hp).x := by exact_mod_cast (pellSol_prop hp).1
  have hy := z.im_pos
  rw [← cycle_smul, hz] at hi
  have hN := mul_left_cancel₀ hy.ne' (hi.trans (mul_one _).symm)
  have hd : ((pellSol hp).x : ℝ) * (pellSol hp).x - ((-(4 * (pellSol hp).y) : ℤ) : ℝ) *
      ((-(p * (p + 1) ^ 2 * (pellSol hp).y) : ℤ) : ℝ) = 1 := by exact_mod_cast cycle_det hp
  rw [← cycle_smul, hz, hN, mul_one] at hr
  generalize ((-(p * (p + 1) ^ 2 * (pellSol hp).y) : ℤ) : ℝ) = c at *
  generalize ((-(4 * (pellSol hp).y) : ℤ) : ℝ) = b at *
  generalize ((pellSol hp).x : ℝ) = x at *
  have h2 : c * z.re = 0 := by
    linear_combination (c * hr + x * hN - (c * z.re + x) * hd) / 2
  rw [h2] at hN
  nlinarith [sq_nonneg (c * z.im)]

end RH.GravityLaw.HoleBilliard
