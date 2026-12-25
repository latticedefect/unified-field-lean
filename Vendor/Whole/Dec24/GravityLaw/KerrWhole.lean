import Vendor.Whole.Dec24.GravityLaw.GowdyArea
import Vendor.Whole.Dec24.GravityLaw.KerrMirror

/-!
# The whole interior of the rotating hole in one chart

Tom, 2026-12-24: "holographic with a bulk time direction that makes them chiral". `KerrInterior.lean` and `KerrMirror.lean` give the
hole between its horizons as a Gowdy space-time on the two wedges where the area of the symmetry torus is a time. Here is the whole
interior in one chart. With `k = √(M² − a²)` and `r = M + k cos u` it is the open square `0 < u < π`, `0 < θ < π`, and its metric is
`Σ(−du² + dθ²) + R(e^P (dφ + Q dt)² + e^(−P) dt²)` with area `R = k sin u sin θ`. The bulk time is `u`: it runs from the outer
horizon `u = 0` to the inner horizon `u = π`, and its two null coordinates are `θ − u` and `θ + u`.

* `square`, `holeR`, `holeP`, `holeQ`, `holeW`: the square, the area, the two fields and the conformal factor `Σ = r² + a² cos² θ`.
* `wholeMetric`, `quad_wholeMetric`: the metric in the coordinates `(t, u, θ, φ)` and its line element. **`pullback_eq_whole`**: it is
  Kerr's metric pulled back through `wholeChart`, `(t, u, θ, φ) ↦ (t, M + k cos u, cos θ, φ)`; `wholeChart_isLocalChange`: that
  chart is a smooth change of coordinates with nonzero Jacobian.
* **`kerr_whole_isVacuum`**: that metric solves Einstein's vacuum equations on the whole interior.
* **`kerr_whole_fieldEquations`**: `holeP`, `holeQ` solve the two field equations with area `holeR` (`AreaFieldEquations` of
  `GowdyArea.lean`) on the whole square, for `0 < M`, `0 < k`, `k² = M² − a²`. `kerr_whole_equations`: with them the wave equation of
  the area and the equations for `Σ`. They are read off the vacuum equations by `area_isVacuum_iff_all`.
* `holeR_null`, `holeR_wave`, **`holeR_gradient`**: the area is `(k/2)(cos(θ − u) − cos(θ + u))`, it solves the wave equation, and
  `R_u² − R_θ² = k² sin(θ − u) sin(θ + u)`. `holeR_gradient_norm`: the norm of `dR` in the hole's metric is `−1/Σ` times that.
  **`gradient_timelike_iff`**, **`gradient_spacelike_iff`**: `dR` is time-like exactly on the two wedges and space-like exactly on
  the two regions at the axis.
* **`hole_outer`**, **`hole_inner`**: on the two wedges the fields are `kerrP`, `kerrQ` of `KerrInterior.lean` and `kerrPin`,
  `kerrQin` of `KerrMirror.lean`, and the area is `e^(−τ)`.
* `u_is_time`, `r_between`, `r_strictAnti`, `tendsto_outer`, `tendsto_inner`: `u` is a time on the whole interior, `r` decreases in it
  strictly between the horizons, and tends to `rp M a` as `u → 0` and to `rm M a` as `u → π`.
* **`hole_reversal`**, **`hole_time_reversal`**, `hole_reflection`: `u ↦ π − u`, with or without `θ ↦ π − θ`, sends the fields at
  mass `M` to those at mass `−M`, with `r ↦ −r` (`r_reversal`); `θ ↦ π − θ` alone leaves them unchanged.
* **`chirality_reversal`**: `u ↦ π − u` alone exchanges `θ − u` and `θ + u` up to a shift by `π`, and so does `θ ↦ π − θ` alone up to
  a sign and that shift. Both together do not exchange them: they send `θ − u` to `−(θ − u)` and `θ + u` to `2π − (θ + u)`.

What is not here: the metric at the horizons `u = 0`, `u = π` and at the axis `θ = 0`, `θ = π`, where this chart ends; the extremal
hole `k = 0`; and a boundary theory at the two horizons.

On the proof path: the two wedges, the regions at the axis and the lines between them are one solution of one pair of field
equations, with the bulk time `u` on all of it.
-/

set_option autoImplicit false

-- As in `KerrInterior.lean`: a port in the import chain makes these global instances.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.KerrWhole

open Real RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Covariance RH.GravityLaw.Gowdy RH.GravityLaw.KerrVacuum
open RH.GravityLaw.KerrInterior RH.GravityLaw.KerrMirror
open RH.GravityLaw.GowdyArea (areaMetric AreaFieldEquations AreaWave ConformalEquations ConformalWave)
open scoped Matrix Topology

variable {M a k : ℝ} {q : Coord 2}

/-! ## 1. The square and the fields -/

/-- The whole interior: `0 < u < π`, `0 < θ < π`. -/
def square : Set (Coord 2) := {q | 0 < q 0 ∧ q 0 < π ∧ 0 < q 1 ∧ q 1 < π}

/-- The area of the torus, `k sin u sin θ`. -/
def holeR (k : ℝ) (q : Coord 2) : ℝ := k * sin (q 0) * sin (q 1)

/-- The field `P` of the hole: `R e^P = g_φφ`. -/
def holeP (M a k : ℝ) (q : Coord 2) : ℝ := log (gff M a (M + k * cos (q 0)) (cos (q 1)) / holeR k q)

/-- The field `Q` of the hole: `g_tφ / g_φφ`. -/
def holeQ (M a k : ℝ) (q : Coord 2) : ℝ :=
  gtf M a (M + k * cos (q 0)) (cos (q 1)) / gff M a (M + k * cos (q 0)) (cos (q 1))

/-- The conformal factor `Σ = r² + a² cos² θ`. -/
def holeW (M a k : ℝ) (q : Coord 2) : ℝ := (M + k * cos (q 0)) ^ 2 + a ^ 2 * cos (q 1) ^ 2

theorem isOpen_square : IsOpen square := by
  have c0 : Continuous fun q : Coord 2 => q 0 := continuous_apply (0 : Fin 2)
  have c1 : Continuous fun q : Coord 2 => q 1 := continuous_apply (1 : Fin 2)
  exact (isOpen_lt continuous_const c0).inter ((isOpen_lt c0 continuous_const).inter
    ((isOpen_lt continuous_const c1).inter (isOpen_lt c1 continuous_const)))

theorem sin_pos_square (hq : q ∈ square) : 0 < sin (q 0) ∧ 0 < sin (q 1) :=
  ⟨sin_pos_of_pos_of_lt_pi hq.1 hq.2.1, sin_pos_of_pos_of_lt_pi hq.2.2.1 hq.2.2.2⟩

theorem holeR_pos (hk : 0 < k) (hq : q ∈ square) : 0 < holeR k q :=
  mul_pos (mul_pos hk (sin_pos_square hq).1) (sin_pos_square hq).2

/-- `r = M + k cos u` is positive on the square: `r > M − k ≥ 0`. -/
theorem r_pos (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ square) : 0 < M + k * cos (q 0) := by
  have h1 : k ≤ M := by nlinarith [sq_nonneg a]
  have hs := (sin_pos_square hq).1
  have h2 : -1 < cos (q 0) := by nlinarith [sin_sq_add_cos_sq (q 0), mul_pos hs hs]
  nlinarith

theorem holeW_pos (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ square) : 0 < holeW M a k q := by
  have hr := r_pos hM hk hkM hq
  unfold holeW
  positivity

theorem one_sub_cos_sq (x : ℝ) : 1 - cos x ^ 2 = sin x ^ 2 := by linear_combination -sin_sq_add_cos_sq x

theorem delta_eq (hkM : k ^ 2 = M ^ 2 - a ^ 2) (u : ℝ) :
    (M + k * cos u) ^ 2 + a ^ 2 - 2 * M * (M + k * cos u) = -(k ^ 2 * sin u ^ 2) := by
  linear_combination k ^ 2 * sin_sq_add_cos_sq u + hkM

theorem hole_gff_pos (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ square) :
    0 < gff M a (M + k * cos (q 0)) (cos (q 1)) := by
  have hr := r_pos hM hk hkM hq
  have hS : 0 < (M + k * cos (q 0)) ^ 2 + a ^ 2 * cos (q 1) ^ 2 := holeW_pos hM hk hkM hq
  have hs := (sin_pos_square hq).2
  unfold gff
  rw [one_sub_cos_sq]
  have h1 : 0 ≤ a ^ 2 * (2 * M * (M + k * cos (q 0))) * sin (q 1) ^ 2 /
      ((M + k * cos (q 0)) ^ 2 + a ^ 2 * cos (q 1) ^ 2) := div_nonneg (by positivity) hS.le
  have h2 : 0 < (M + k * cos (q 0)) ^ 2 + a ^ 2 := by positivity
  exact mul_pos (pow_pos hs 2) (by linarith)

/-- **The symmetry block**: `R e^P = g_φφ`, `R e^P Q = g_tφ`, `R(e^P Q² + e^(−P)) = g_tt`. -/
theorem hole_killing (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ square) :
    holeR k q * exp (holeP M a k q) = gff M a (M + k * cos (q 0)) (cos (q 1)) ∧
      holeR k q * (exp (holeP M a k q) * holeQ M a k q) = gtf M a (M + k * cos (q 0)) (cos (q 1)) ∧
      holeR k q * (exp (holeP M a k q) * holeQ M a k q ^ 2 + exp (-holeP M a k q)) =
        gtt M a (M + k * cos (q 0)) (cos (q 1)) := by
  have hF := hole_gff_pos hM hk hkM hq
  have hR := holeR_pos hk hq
  have hdet : gtt M a (M + k * cos (q 0)) (cos (q 1)) * gff M a (M + k * cos (q 0)) (cos (q 1)) -
      gtf M a (M + k * cos (q 0)) (cos (q 1)) ^ 2 = holeR k q ^ 2 := by
    rw [killing_algebra M a _ _ (holeW_pos hM hk hkM hq).ne', delta_eq hkM, one_sub_cos_sq]
    unfold holeR
    ring
  have hP : exp (holeP M a k q) = gff M a (M + k * cos (q 0)) (cos (q 1)) * (holeR k q)⁻¹ := by
    unfold holeP
    rw [exp_log (div_pos hF hR), div_eq_mul_inv]
  have hPn : exp (-holeP M a k q) = holeR k q / gff M a (M + k * cos (q 0)) (cos (q 1)) := by
    unfold holeP
    rw [exp_neg, exp_log (div_pos hF hR), inv_div]
  rw [hPn, hP]
  exact killing_entries (mul_inv_cancel₀ hR.ne') hF hdet

/-- **The `(u, θ)` block is conformal to `−du² + dθ²`**: `g_rr (dr/du)² = −Σ`, `g_cc (dc/dθ)² = Σ`. -/
theorem hole_conformal (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ square) :
    grr M a (M + k * cos (q 0)) (cos (q 1)) * (-(k * sin (q 0))) ^ 2 = -holeW M a k q ∧
      gcc a (M + k * cos (q 0)) (cos (q 1)) * (-sin (q 1)) ^ 2 = holeW M a k q := by
  obtain ⟨h0, h1⟩ := sin_pos_square hq
  have h0' := h0.ne'
  have h1' := h1.ne'
  have hk0 := hk.ne'
  unfold grr gcc holeW
  rw [delta_eq hkM, one_sub_cos_sq]
  constructor <;> field_simp

/-! ## 2. The whole interior in the chart `(t, u, θ, φ)` -/

/-- The pair `(u, θ)` of a point `(t, u, θ, φ)`. -/
def mid (p : Coord 4) : Coord 2 := ![p 1, p 2]

/-- The interior in the coordinates `(t, u, θ, φ)`. -/
def interior : Set (Coord 4) := mid ⁻¹' square

/-- The chart `(t, u, θ, φ) ↦ (t, M + k cos u, cos θ, φ)`. -/
def wholeChart (M k : ℝ) : Coord 4 → Coord 4 := fun p => ![p 0, M + k * cos (p 1), cos (p 2), p 3]

/-- The metric `Σ(−du² + dθ²) + R(e^P (dφ + Q dt)² + e^(−P) dt²)` in the coordinates `(t, u, θ, φ)`. -/
def wholeMetric (M a k : ℝ) : MetricField 4 := fun p =>
  !![holeR k (mid p) * (exp (holeP M a k (mid p)) * holeQ M a k (mid p) ^ 2 + exp (-holeP M a k (mid p))), 0, 0,
      holeR k (mid p) * (exp (holeP M a k (mid p)) * holeQ M a k (mid p));
    0, -holeW M a k (mid p), 0, 0;
    0, 0, holeW M a k (mid p), 0;
    holeR k (mid p) * (exp (holeP M a k (mid p)) * holeQ M a k (mid p)), 0, 0,
      holeR k (mid p) * exp (holeP M a k (mid p))]

/-- **The line element of the whole interior**: `Σ(−du² + dθ²) + R(e^P (dφ + Q dt)² + e^(−P) dt²)`. -/
theorem quad_wholeMetric (M a k : ℝ) (p v : Coord 4) :
    quad (wholeMetric M a k) p v = holeW M a k (mid p) * (-v 1 ^ 2 + v 2 ^ 2) +
      holeR k (mid p) * (exp (holeP M a k (mid p)) * (v 3 + holeQ M a k (mid p) * v 0) ^ 2 +
        exp (-holeP M a k (mid p)) * v 0 ^ 2) := by
  simp [quad, wholeMetric, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

theorem partial_r (M k : ℝ) (i j : Fin 4) (p : Coord 4) :
    coordPartial i (fun q : Coord 4 => M + k * cos (q j)) p = if i = j then -(k * sin (p j)) else 0 := by
  rw [coordPartial_coord_fun (fun s : ℝ => M + k * cos s) i j p]
  simp

theorem partial_c (i j : Fin 4) (p : Coord 4) :
    coordPartial i (fun q : Coord 4 => cos (q j)) p = if i = j then -sin (p j) else 0 := by
  rw [coordPartial_coord_fun (fun s : ℝ => cos s) i j p]
  simp

theorem jacobian_wholeChart (M k : ℝ) (p : Coord 4) :
    jacobian (wholeChart M k) p = Matrix.diagonal ![1, -(k * sin (p 1)), -sin (p 2), 1] := by
  ext b i
  revert b
  refine all4 ?_ ?_ ?_ ?_
  · refine (coordPartial_coord i 0 p).trans ?_; fin_cases i <;> simp [Matrix.diagonal]
  · refine (partial_r M k i 1 p).trans ?_; fin_cases i <;> simp [Matrix.diagonal]
  · refine (partial_c i 2 p).trans ?_; fin_cases i <;> simp [Matrix.diagonal]
  · refine (coordPartial_coord i 3 p).trans ?_; fin_cases i <;> simp [Matrix.diagonal]

/-- **Kerr's metric pulled back through the chart of the whole interior.** -/
theorem pullback_eq_whole (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) {p : Coord 4} (hp : p ∈ interior) :
    wholeMetric M a k p = pullback (wholeChart M k) (kerrCos M a) p := by
  have hq : mid p ∈ square := hp
  obtain ⟨k1, k2, k3⟩ := hole_killing hM hk hkM hq
  obtain ⟨c1, c2⟩ := hole_conformal hk hkM hq
  have hK : kerrCos M a (wholeChart M k p) =
      !![gtt M a (M + k * cos (p 1)) (cos (p 2)), 0, 0, gtf M a (M + k * cos (p 1)) (cos (p 2));
         0, grr M a (M + k * cos (p 1)) (cos (p 2)), 0, 0;
         0, 0, gcc a (M + k * cos (p 1)) (cos (p 2)), 0;
         gtf M a (M + k * cos (p 1)) (cos (p 2)), 0, 0, gff M a (M + k * cos (p 1)) (cos (p 2))] := rfl
  show _ = (jacobian (wholeChart M k) p)ᵀ * kerrCos M a (wholeChart M k p) * jacobian (wholeChart M k) p
  unfold wholeMetric
  rw [k1, k2, k3, ← c1, ← c2, hK, jacobian_wholeChart, Matrix.diagonal_transpose]
  have m0 : mid p 0 = p 1 := rfl
  have m1 : mid p 1 = p 2 := rfl
  rw [m0, m1]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem mem_ansatzDomain (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ square) (x : Coord 4)
    (h1 : x 1 = M + k * cos (q 0)) (h2 : x 2 = cos (q 1)) : x ∈ ansatzDomain a (kerrH M) := by
  obtain ⟨hu, ht⟩ := sin_pos_square hq
  have h3 : cos (q 1) ^ 2 < 1 := by nlinarith [sin_sq_add_cos_sq (q 1), mul_pos ht ht]
  have h4 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h3)
  refine ⟨?_, ?_, by rw [h2]; exact h4.1, by rw [h2]; exact h4.2⟩
  · unfold Sg
    rw [h1, h2]
    exact (holeW_pos hM hk hkM hq).ne'
  · unfold Dl kerrH
    rw [h1, delta_eq hkM]
    exact neg_ne_zero.2 (mul_pos (pow_pos hk 2) (pow_pos hu 2)).ne'

theorem continuous_mid : Continuous mid :=
  continuous_pi fun i => by fin_cases i <;> [exact continuous_apply 1; exact continuous_apply 2]

theorem isOpen_interior : IsOpen interior := isOpen_square.preimage continuous_mid

/-- **The chart is a smooth change of coordinates of the whole interior**, into the domain of the `cos θ` chart. -/
theorem wholeChart_isLocalChange (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) :
    IsLocalChange (wholeChart M k) interior (ansatzDomain a (kerrH M)) where
  isOpen_source := isOpen_interior
  isOpen_target := isOpen_ansatzDomain (continuous_kerrH M) a
  mapsTo p hp := mem_ansatzDomain (q := mid p) hM hk hkM hp _ rfl rfl
  smooth p _ := by
    refine contDiffAt_pi.2 (all4 ?_ ?_ ?_ ?_)
    · exact contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (0 : Fin 4) p
    · exact contDiffAt_const.add (contDiffAt_const.mul
        (contDiff_cos.contDiffAt.comp p (contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (1 : Fin 4) p)))
    · exact contDiff_cos.contDiffAt.comp p (contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (2 : Fin 4) p)
    · exact contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (3 : Fin 4) p
  det_ne p hp := by
    obtain ⟨h0, h1⟩ := sin_pos_square (q := mid p) hp
    have h0' : sin (p 1) ≠ 0 := h0.ne'
    have h1' : sin (p 2) ≠ 0 := h1.ne'
    rw [jacobian_wholeChart, Matrix.det_diagonal, Fin.prod_univ_four]
    simp [h0', h1', hk.ne']

theorem kerrCos_isMetricOn (M a : ℝ) : IsMetricOn (kerrCos M a) (ansatzDomain a (kerrH M)) :=
  kerrAnsatz_isMetricOn (contDiff_const.mul contDiff_id) a

/-- **The whole interior of the rotating hole, in its own chart, solves Einstein's vacuum equations.** -/
theorem kerr_whole_isVacuum (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) :
    IsVacuum (wholeMetric M a k) interior := by
  have hφ := wholeChart_isLocalChange (a := a) hM hk hkM
  rw [isVacuum_congr hφ.isOpen_source fun p hp => pullback_eq_whole hM hk hkM hp,
    isVacuum_pullback_iff hφ (kerrCos_isMetricOn M a)]
  rintro _ ⟨p, hp, rfl⟩
  exact kerr_isVacuum M a _ (hφ.mapsTo hp)

/-! ## 3. The field equations on the whole interior -/

/-- The same chart with the coordinates in the order `(u, θ, σ, δ) = (u, θ, φ, t)` of `areaMetric`. -/
def areaChart (M k : ℝ) : Coord 4 → Coord 4 := fun p => ![p 3, M + k * cos (p 0), cos (p 1), p 2]

theorem jacobian_areaChart (M k : ℝ) (p : Coord 4) :
    jacobian (areaChart M k) p = jac (-(k * sin (p 0))) 0 0 (-sin (p 1)) := by
  ext b i
  revert b
  refine all4 ?_ ?_ ?_ ?_
  · refine (coordPartial_coord i 3 p).trans ?_; fin_cases i <;> simp [jac]
  · refine (partial_r M k i 0 p).trans ?_; fin_cases i <;> simp [jac]
  · refine (partial_c i 1 p).trans ?_; fin_cases i <;> simp [jac]
  · refine (coordPartial_coord i 2 p).trans ?_; fin_cases i <;> simp [jac]

/-- **Kerr's metric on the whole interior is the metric of `GowdyArea.lean`** with area `holeR` and fields `holeP`, `holeQ`,
`holeW`. -/
theorem pullback_eq_area (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) {p : Coord 4} (hp : base p ∈ square) :
    areaMetric (holeR k) (holeP M a k) (holeQ M a k) (holeW M a k) p = pullback (areaChart M k) (kerrCos M a) p := by
  obtain ⟨k1, k2, k3⟩ := hole_killing hM hk hkM hp
  obtain ⟨c1, c2⟩ := hole_conformal hk hkM hp
  have hK : kerrCos M a (areaChart M k p) =
      !![gtt M a (M + k * cos (p 0)) (cos (p 1)), 0, 0, gtf M a (M + k * cos (p 0)) (cos (p 1));
         0, grr M a (M + k * cos (p 0)) (cos (p 1)), 0, 0;
         0, 0, gcc a (M + k * cos (p 0)) (cos (p 1)), 0;
         gtf M a (M + k * cos (p 0)) (cos (p 1)), 0, 0, gff M a (M + k * cos (p 0)) (cos (p 1))] := rfl
  have m0 : base p 0 = p 0 := rfl
  have m1 : base p 1 = p 1 := rfl
  show _ = (jacobian (areaChart M k) p)ᵀ * kerrCos M a (areaChart M k p) * jacobian (areaChart M k) p
  unfold areaMetric
  rw [k1, k2, k3, jacobian_areaChart, hK, block_pullback]
  rw [m0, m1] at c1 c2 ⊢
  rw [c1, c2]
  simp

theorem areaChart_isLocalChange (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) :
    IsLocalChange (areaChart M k) (base ⁻¹' square) (ansatzDomain a (kerrH M)) where
  isOpen_source := isOpen_square.preimage continuous_base
  isOpen_target := isOpen_ansatzDomain (continuous_kerrH M) a
  mapsTo p hp := mem_ansatzDomain (q := base p) hM hk hkM hp _ rfl rfl
  smooth p _ := by
    refine contDiffAt_pi.2 (all4 ?_ ?_ ?_ ?_)
    · exact contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (3 : Fin 4) p
    · exact contDiffAt_const.add (contDiffAt_const.mul
        (contDiff_cos.contDiffAt.comp p (contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (0 : Fin 4) p)))
    · exact contDiff_cos.contDiffAt.comp p (contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (1 : Fin 4) p)
    · exact contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (2 : Fin 4) p
  det_ne p hp := by
    obtain ⟨h0, h1⟩ := sin_pos_square (q := base p) hp
    have h0' : 0 < sin (p 0) := h0
    have h1' : 0 < sin (p 1) := h1
    rw [jacobian_areaChart]
    refine jac_det_ne ?_
    have : -(k * sin (p 0)) * -sin (p 1) - 0 * 0 = k * sin (p 0) * sin (p 1) := by ring
    rw [this]
    positivity

theorem kerr_area_isVacuum (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) :
    IsVacuum (areaMetric (holeR k) (holeP M a k) (holeQ M a k) (holeW M a k)) (base ⁻¹' square) := by
  have hφ := areaChart_isLocalChange (a := a) hM hk hkM
  rw [isVacuum_congr hφ.isOpen_source fun p hp => pullback_eq_area hM hk hkM hp,
    isVacuum_pullback_iff hφ (kerrCos_isMetricOn M a)]
  rintro _ ⟨p, hp, rfl⟩
  exact kerr_isVacuum M a _ (hφ.mapsTo hp)

section Smooth

variable {m : WithTop ℕ∞}

theorem contDiffAt_r (M k : ℝ) (q : Coord 2) : ContDiffAt ℝ m (fun x : Coord 2 => M + k * cos (x 0)) q :=
  contDiffAt_const.add (contDiffAt_const.mul (contDiff_cos.contDiffAt.comp q (contDiffAt_c0 q)))

theorem contDiffAt_c (q : Coord 2) : ContDiffAt ℝ m (fun x : Coord 2 => cos (x 1)) q :=
  contDiff_cos.contDiffAt.comp q (contDiffAt_c1 q)

theorem contDiffAt_holeR (k : ℝ) (q : Coord 2) : ContDiffAt ℝ m (holeR k) q :=
  (contDiffAt_const.mul (contDiff_sin.contDiffAt.comp q (contDiffAt_c0 q))).mul
    (contDiff_sin.contDiffAt.comp q (contDiffAt_c1 q))

theorem contDiffAt_holeW (M a k : ℝ) (q : Coord 2) : ContDiffAt ℝ m (holeW M a k) q :=
  ((contDiffAt_r M k q).pow 2).add (contDiffAt_const.mul ((contDiffAt_c q).pow 2))

theorem contDiffAt_hole_gff (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ square) :
    ContDiffAt ℝ m (fun x : Coord 2 => gff M a (M + k * cos (x 0)) (cos (x 1))) q := by
  have hr := contDiffAt_r (m := m) M k q
  have hv : ContDiffAt ℝ m (fun x : Coord 2 => 1 - cos (x 1) ^ 2) q := contDiffAt_const.sub ((contDiffAt_c q).pow 2)
  exact hv.mul (((hr.pow 2).add contDiffAt_const).add
    (((contDiffAt_const.mul (contDiffAt_const.mul hr)).mul hv).div (contDiffAt_holeW M a k q)
      (holeW_pos hM hk hkM hq).ne'))

theorem contDiffAt_hole_gtf (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ square) :
    ContDiffAt ℝ m (fun x : Coord 2 => gtf M a (M + k * cos (x 0)) (cos (x 1))) q := by
  have hr := contDiffAt_r (m := m) M k q
  have hv : ContDiffAt ℝ m (fun x : Coord 2 => 1 - cos (x 1) ^ 2) q := contDiffAt_const.sub ((contDiffAt_c q).pow 2)
  exact (((contDiffAt_const.mul (contDiffAt_const.mul hr)).mul hv).neg).div (contDiffAt_holeW M a k q)
    (holeW_pos hM hk hkM hq).ne'

theorem contDiffAt_holeP (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ square) :
    ContDiffAt ℝ m (holeP M a k) q :=
  ((contDiffAt_hole_gff hM hk hkM hq).div (contDiffAt_holeR k q) (holeR_pos hk hq).ne').log
    (div_pos (hole_gff_pos hM hk hkM hq) (holeR_pos hk hq)).ne'

theorem contDiffAt_holeQ (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ square) :
    ContDiffAt ℝ m (holeQ M a k) q :=
  (contDiffAt_hole_gtf hM hk hkM hq).div (contDiffAt_hole_gff hM hk hkM hq) (hole_gff_pos hM hk hkM hq).ne'

end Smooth

/-- **All the vacuum equations of the whole interior**: the two field equations, the wave equation of the area, and the
first-order and second-order equations for the conformal factor `Σ`. -/
theorem kerr_whole_equations (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) :
    AreaFieldEquations (holeR k) (holeP M a k) (holeQ M a k) square ∧ AreaWave (holeR k) square ∧
      ConformalEquations (holeR k) (holeP M a k) (holeQ M a k) (holeW M a k) square ∧
      ConformalWave (holeR k) (holeP M a k) (holeQ M a k) (holeW M a k) square :=
  (GowdyArea.area_isVacuum_iff_all (fun r _ => contDiffAt_holeR k r) (fun _ hq => contDiffAt_holeP hM hk hkM hq)
    (fun _ hq => contDiffAt_holeQ hM hk hkM hq) (fun r _ => contDiffAt_holeW M a k r) (fun _ hq => (holeR_pos hk hq).ne')
    (fun _ hq => (holeW_pos hM hk hkM hq).ne')).1 (kerr_area_isVacuum hM hk hkM)

/-- **The rotating hole solves the two field equations on its whole interior.** -/
theorem kerr_whole_fieldEquations (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) :
    AreaFieldEquations (holeR k) (holeP M a k) (holeQ M a k) square :=
  (kerr_whole_equations hM hk hkM).1

/-! ## 4. The area and the two chiralities -/

/-- **The area is the difference of a function of each null coordinate**, on the whole plane. -/
theorem holeR_null (k : ℝ) (q : Coord 2) : holeR k q = k / 2 * (cos (q 1 - q 0) - cos (q 1 + q 0)) := by
  unfold holeR
  rw [cos_sub, cos_add]
  ring

theorem partial_holeR (k : ℝ) :
    coordPartial 0 (holeR k) = (fun q => k * cos (q 0) * sin (q 1)) ∧
      coordPartial 1 (holeR k) = fun q => k * sin (q 0) * cos (q 1) := by
  have d0 : ∀ q : Coord 2, DifferentiableAt ℝ (fun x : Coord 2 => k * sin (x 0)) q := fun q => by fun_prop
  have d1 : ∀ q : Coord 2, DifferentiableAt ℝ (fun x : Coord 2 => sin (x 1)) q := fun q => by fun_prop
  have e0 : ∀ (i : Fin 2) (q : Coord 2), coordPartial i (fun x : Coord 2 => sin (x 0)) q = if i = 0 then cos (q 0) else 0 :=
    fun i q => by rw [coordPartial_coord_fun (fun s : ℝ => sin s) i 0 q]; simp
  have e1 : ∀ (i : Fin 2) (q : Coord 2), coordPartial i (fun x : Coord 2 => sin (x 1)) q = if i = 1 then cos (q 1) else 0 :=
    fun i q => by rw [coordPartial_coord_fun (fun s : ℝ => sin s) i 1 q]; simp
  constructor <;> funext q <;> unfold holeR <;>
    rw [coordPartial_mul (d0 q) (d1 q), coordPartial_const_mul, e0, e1] <;> simp

/-- **The area solves the wave equation** `R_uu = R_θθ` on the whole plane; both sides are `−R`. -/
theorem holeR_wave (k : ℝ) (q : Coord 2) :
    coordPartial 0 (coordPartial 0 (holeR k)) q = -holeR k q ∧
      coordPartial 0 (coordPartial 0 (holeR k)) q = coordPartial 1 (coordPartial 1 (holeR k)) q := by
  have e0 : ∀ (i : Fin 2) (q : Coord 2), coordPartial i (fun x : Coord 2 => cos (x 0)) q = if i = 0 then -sin (q 0) else 0 :=
    fun i q => by rw [coordPartial_coord_fun (fun s : ℝ => cos s) i 0 q]; simp
  have e1 : ∀ (i : Fin 2) (q : Coord 2), coordPartial i (fun x : Coord 2 => cos (x 1)) q = if i = 1 then -sin (q 1) else 0 :=
    fun i q => by rw [coordPartial_coord_fun (fun s : ℝ => cos s) i 1 q]; simp
  have s0 : ∀ (i : Fin 2) (q : Coord 2), coordPartial i (fun x : Coord 2 => sin (x 0)) q = if i = 0 then cos (q 0) else 0 :=
    fun i q => by rw [coordPartial_coord_fun (fun s : ℝ => sin s) i 0 q]; simp
  have s1 : ∀ (i : Fin 2) (q : Coord 2), coordPartial i (fun x : Coord 2 => sin (x 1)) q = if i = 1 then cos (q 1) else 0 :=
    fun i q => by rw [coordPartial_coord_fun (fun s : ℝ => sin s) i 1 q]; simp
  have h0 : coordPartial 0 (coordPartial 0 (holeR k)) q = -holeR k q := by
    rw [(partial_holeR k).1, coordPartial_mul (f := fun x : Coord 2 => k * cos (x 0)) (h := fun x : Coord 2 => sin (x 1))
      (by fun_prop) (by fun_prop), coordPartial_const_mul, e0, s1]
    simp [holeR]
  have h1 : coordPartial 1 (coordPartial 1 (holeR k)) q = -holeR k q := by
    rw [(partial_holeR k).2, coordPartial_mul (f := fun x : Coord 2 => k * sin (x 0)) (h := fun x : Coord 2 => cos (x 1))
      (by fun_prop) (by fun_prop), coordPartial_const_mul, s0, e1]
    simp [holeR]
  exact ⟨h0, h0.trans h1.symm⟩

/-- **The gradient of the area is the product of the two chiralities**: `R_u² − R_θ² = k² sin(θ − u) sin(θ + u)`. -/
theorem holeR_gradient (k : ℝ) (q : Coord 2) :
    coordPartial 0 (holeR k) q ^ 2 - coordPartial 1 (holeR k) q ^ 2 = k ^ 2 * (sin (q 1 - q 0) * sin (q 1 + q 0)) := by
  rw [(partial_holeR k).1, (partial_holeR k).2, sin_sub, sin_add]
  ring

/-- **The norm of the gradient of the area in the hole's metric** is `−k² sin(θ − u) sin(θ + u)/Σ`. -/
theorem holeR_gradient_norm (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) {p : Coord 4} (hp : base p ∈ square) :
    ∑ i, ∑ j, inverseMetric (areaMetric (holeR k) (holeP M a k) (holeQ M a k) (holeW M a k)) p i j *
        (coordPartial i (fun x => holeR k (base x)) p * coordPartial j (fun x => holeR k (base x)) p) =
      -(k ^ 2 * (sin (p 1 - p 0) * sin (p 1 + p 0))) / holeW M a k (base p) := by
  have h := hasPD_base (F := holeR k) (p := p) ((contDiffAt_holeR k _ (m := 1)).differentiableAt one_ne_zero)
  have hg := holeR_gradient k (base p)
  have m0 : base p 0 = p 0 := rfl
  have m1 : base p 1 = p 1 := rfl
  rw [m0, m1] at hg
  rw [GowdyArea.inverseMetric_area (holeR_pos hk hp).ne' (holeW_pos hM hk hkM hp).ne', ← hg]
  simp only [h.part]
  simp [Fin.sum_univ_four, GowdyArea.gmInv, GowdyArea.jt]
  ring

theorem sin_signs {x : ℝ} (h1 : -π < x) (h2 : x < π) : (0 < sin x ↔ 0 < x) ∧ (sin x < 0 ↔ x < 0) := by
  rcases lt_trichotomy x 0 with h | h | h
  · have := sin_neg_of_neg_of_neg_pi_lt h h1
    exact ⟨⟨fun h' => absurd h' (by linarith), fun h' => absurd h' (by linarith)⟩, ⟨fun _ => h, fun _ => this⟩⟩
  · subst h
    simp
  · have := sin_pos_of_pos_of_lt_pi h h2
    exact ⟨⟨fun _ => h, fun _ => this⟩, ⟨fun h' => absurd h' (by linarith), fun h' => absurd h' (by linarith)⟩⟩

/-- **The gradient of the area is time-like exactly on the two wedges** `u < θ < π − u` and `π − u < θ < u`. -/
theorem gradient_timelike_iff (hk : 0 < k) (hq : q ∈ square) :
    0 < coordPartial 0 (holeR k) q ^ 2 - coordPartial 1 (holeR k) q ^ 2 ↔
      (q 0 < q 1 ∧ q 1 < π - q 0) ∨ (π - q 0 < q 1 ∧ q 1 < q 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  obtain ⟨a1, a2⟩ := sin_signs (x := q 1 - q 0) (by linarith) (by linarith)
  obtain ⟨b1, b2⟩ := sin_signs (x := q 1 + q 0 - π) (by linarith) (by linarith)
  rw [sin_sub_pi] at b1 b2
  rw [holeR_gradient, mul_pos_iff_of_pos_left (pow_pos hk 2), mul_pos_iff, a1, a2, ← neg_neg_iff_pos (a := sin (q 1 + q 0)), b2,
    ← neg_pos (a := sin (q 1 + q 0)), b1]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

/-- **The gradient of the area is space-like exactly on the two regions at the axis** `θ < min(u, π − u)` and
`θ > max(u, π − u)`. -/
theorem gradient_spacelike_iff (hk : 0 < k) (hq : q ∈ square) :
    coordPartial 0 (holeR k) q ^ 2 - coordPartial 1 (holeR k) q ^ 2 < 0 ↔
      (q 1 < q 0 ∧ q 1 < π - q 0) ∨ (q 0 < q 1 ∧ π - q 0 < q 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  obtain ⟨a1, a2⟩ := sin_signs (x := q 1 - q 0) (by linarith) (by linarith)
  obtain ⟨b1, b2⟩ := sin_signs (x := q 1 + q 0 - π) (by linarith) (by linarith)
  rw [sin_sub_pi] at b1 b2
  rw [holeR_gradient, ← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left (pow_pos hk 2), neg_pos, mul_neg_iff, a1, a2, ← neg_neg_iff_pos (a := sin (q 1 + q 0)), b2,
    ← neg_pos (a := sin (q 1 + q 0)), b1]
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩

/-! ## 5. The two wedges -/

/-- The outer wedge lies in the square. -/
theorem outer_mem_square (hk : 0 < k) (hq : q ∈ wedge k) : (![uK k q, thK k q] : Coord 2) ∈ square := by
  obtain ⟨h0, h1, h2⟩ := angles hk hq
  have hπ := pi_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 0 < (be k q - al k q) / 2; linarith
  · show (be k q - al k q) / 2 < π; linarith
  · show 0 < (al k q + be k q) / 2; linarith
  · show (al k q + be k q) / 2 < π; linarith

/-- The inner wedge lies in the square. -/
theorem inner_mem_square (hk : 0 < k) (hq : q ∈ wedge k) : (![π - uK k q, π - thK k q] : Coord 2) ∈ square := by
  obtain ⟨h1, h2, h3, h4⟩ := outer_mem_square hk hq
  have h1' : 0 < uK k q := h1
  have h2' : uK k q < π := h2
  have h3' : 0 < thK k q := h3
  have h4' : thK k q < π := h4
  exact ⟨show 0 < π - uK k q by linarith, show π - uK k q < π by linarith, show 0 < π - thK k q by linarith,
    show π - thK k q < π by linarith⟩

/-- **On the outer wedge the fields of the whole interior are those of `KerrInterior.lean`.** -/
theorem hole_outer (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hq : q ∈ wedge k) :
    holeR k ![uK k q, thK k q] = exp (-q 0) ∧ holeP M a k ![uK k q, thK k q] = kerrP M a k q ∧
      holeQ M a k ![uK k q, thK k q] = kerrQ M a k q := by
  have hR : holeR k ![uK k q, thK k q] = exp (-q 0) := (trig hk hq).2.2.2.2.2.1.symm
  refine ⟨hR, ?_, rfl⟩
  unfold holeP
  rw [hR]
  show log (gff M a (rK M k q) (cK k q) / exp (-q 0)) = log (gff M a (rK M k q) (cK k q)) + q 0
  rw [log_div (gff_pos a hM hk hq).ne' (exp_ne_zero _), log_exp, sub_neg_eq_add]

/-- **On the inner wedge the fields of the whole interior are those of `KerrMirror.lean`.** -/
theorem hole_inner (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ wedge k) :
    holeR k ![π - uK k q, π - thK k q] = exp (-q 0) ∧ holeP M a k ![π - uK k q, π - thK k q] = kerrPin M a k q ∧
      holeQ M a k ![π - uK k q, π - thK k q] = kerrQin M a k q := by
  have hR : holeR k ![π - uK k q, π - thK k q] = exp (-q 0) := by
    show k * sin (π - uK k q) * sin (π - thK k q) = _
    rw [sin_pi_sub, sin_pi_sub]
    exact (trig hk hq).2.2.2.2.2.1.symm
  have er : M + k * cos (π - uK k q) = rIn M k q := by rw [rIn_eq, cos_pi_sub]; ring
  have ec : cos (π - thK k q) = cIn k q := by rw [cos_pi_sub]; rfl
  have hF : gff M a (rIn M k q) (cIn k q) ≠ 0 := by
    have h := (gff_pos_neg (a := a) hM hk hkM hq).ne'
    rwa [← gff_neg, ← rIn_eq_neg] at h
  refine ⟨hR, ?_, ?_⟩
  · unfold holeP
    rw [hR]
    show log (gff M a (M + k * cos (π - uK k q)) (cos (π - thK k q)) / exp (-q 0)) = _
    rw [er, ec, log_div hF (exp_ne_zero _), log_exp, sub_neg_eq_add]
    rfl
  · show gtf M a (M + k * cos (π - uK k q)) (cos (π - thK k q)) / gff M a (M + k * cos (π - uK k q)) (cos (π - thK k q)) = _
    rw [er, ec]
    rfl

/-! ## 6. The two boundaries and the time reversal -/

/-- **`u` is a time on the whole interior**: the metric is negative on `∂_u`, and positive on `∂_θ`. -/
theorem u_is_time (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) {p : Coord 4} (hp : p ∈ interior) :
    quad (wholeMetric M a k) p (Pi.single 1 1) < 0 ∧ 0 < quad (wholeMetric M a k) p (Pi.single 2 1) := by
  have h := holeW_pos (q := mid p) hM hk hkM hp
  rw [quad_wholeMetric, quad_wholeMetric]
  constructor <;> simp [h]

/-- **On the interior `r` lies strictly between the two horizons.** -/
theorem r_between (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ square) :
    RH.KerrComplexTime.rm M a < M + k * cos (q 0) ∧ M + k * cos (q 0) < RH.KerrComplexTime.rp M a := by
  rw [← inner_end_eq_rm hk hkM, ← outer_end_eq_rp hk hkM]
  have hs := (sin_pos_square hq).1
  have h1 : -1 < cos (q 0) := by nlinarith [sin_sq_add_cos_sq (q 0), mul_pos hs hs]
  have h2 : cos (q 0) < 1 := by nlinarith [sin_sq_add_cos_sq (q 0), mul_pos hs hs]
  constructor <;> nlinarith

/-- `r` decreases in the bulk time `u`, from the outer horizon to the inner one. -/
theorem r_strictAnti (M : ℝ) (hk : 0 < k) : StrictAntiOn (fun u : ℝ => M + k * cos u) (Set.Icc 0 π) := fun _ hx _ hy hxy => by
  have := mul_lt_mul_of_pos_left (strictAntiOn_cos hx hy hxy) hk
  show M + k * cos _ < M + k * cos _
  linarith

/-- **The boundary `u → 0` is the outer horizon.** -/
theorem tendsto_outer (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) :
    Filter.Tendsto (fun u : ℝ => M + k * cos u) (𝓝[>] 0) (𝓝 (RH.KerrComplexTime.rp M a)) := by
  have hc : Continuous fun u : ℝ => M + k * cos u := by fun_prop
  have h := hc.tendsto 0
  rw [cos_zero, mul_one, outer_end_eq_rp hk hkM] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- **The boundary `u → π` is the inner horizon.** -/
theorem tendsto_inner (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) :
    Filter.Tendsto (fun u : ℝ => M + k * cos u) (𝓝[<] π) (𝓝 (RH.KerrComplexTime.rm M a)) := by
  have hc : Continuous fun u : ℝ => M + k * cos u := by fun_prop
  have h := hc.tendsto π
  have e : M + k * cos π = RH.KerrComplexTime.rm M a := by rw [← inner_end_eq_rm hk hkM, cos_pi]; ring
  rw [e] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- The reflections `u ↦ π − u`, `θ ↦ π − θ`, and both, preserve the square. -/
theorem reversal_mem_square (hq : q ∈ square) :
    (![π - q 0, π - q 1] : Coord 2) ∈ square ∧ (![π - q 0, q 1] : Coord 2) ∈ square ∧
      (![q 0, π - q 1] : Coord 2) ∈ square := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have a1 : 0 < π - q 0 := by linarith
  have a2 : π - q 0 < π := by linarith
  have a3 : 0 < π - q 1 := by linarith
  have a4 : π - q 1 < π := by linarith
  exact ⟨⟨a1, a2, a3, a4⟩, ⟨a1, a2, h3, h4⟩, ⟨h1, h2, a3, a4⟩⟩

/-- Under the time reversal `r` at mass `M` is `−r` at mass `−M` (`rIn_eq_neg` of `KerrMirror.lean` on the whole interior). -/
theorem r_reversal (M k u : ℝ) : M + k * cos (π - u) = -(-M + k * cos u) := by
  rw [cos_pi_sub]
  ring

/-- **The reversal `u ↦ π − u`, `θ ↦ π − θ` sends the fields at mass `M` to those at mass `−M`**, for every `M`, `a`, `k`, `q`. -/
theorem hole_reversal (M a k : ℝ) (q : Coord 2) :
    holeR k ![π - q 0, π - q 1] = holeR k q ∧ holeP M a k ![π - q 0, π - q 1] = holeP (-M) a k q ∧
      holeQ M a k ![π - q 0, π - q 1] = holeQ (-M) a k q := by
  have hR : holeR k ![π - q 0, π - q 1] = holeR k q := by
    show k * sin (π - q 0) * sin (π - q 1) = _
    rw [sin_pi_sub, sin_pi_sub]
    rfl
  refine ⟨hR, ?_, ?_⟩
  · unfold holeP
    rw [hR]
    show log (gff M a (M + k * cos (π - q 0)) (cos (π - q 1)) / _) = _
    rw [r_reversal, cos_pi_sub, gff_neg]
  · show gtf M a (M + k * cos (π - q 0)) (cos (π - q 1)) / gff M a (M + k * cos (π - q 0)) (cos (π - q 1)) = _
    rw [r_reversal, cos_pi_sub, gff_neg, gtf_neg]
    rfl

/-- The fields are unchanged under `θ ↦ π − θ`. -/
theorem hole_reflection (M a k : ℝ) (q : Coord 2) :
    holeR k ![q 0, π - q 1] = holeR k q ∧ holeP M a k ![q 0, π - q 1] = holeP M a k q ∧
      holeQ M a k ![q 0, π - q 1] = holeQ M a k q := by
  have hR : holeR k ![q 0, π - q 1] = holeR k q := by
    show k * sin (q 0) * sin (π - q 1) = _
    rw [sin_pi_sub]
    rfl
  have eF : gff M a (M + k * cos (q 0)) (cos (π - q 1)) = gff M a (M + k * cos (q 0)) (cos (q 1)) := by
    rw [cos_pi_sub]; simp only [gff, neg_sq]
  have eT : gtf M a (M + k * cos (q 0)) (cos (π - q 1)) = gtf M a (M + k * cos (q 0)) (cos (q 1)) := by
    rw [cos_pi_sub]; simp only [gtf, neg_sq]
  refine ⟨hR, ?_, ?_⟩
  · unfold holeP
    rw [hR]
    show log (gff M a (M + k * cos (q 0)) (cos (π - q 1)) / _) = _
    rw [eF]
  · show gtf M a (M + k * cos (q 0)) (cos (π - q 1)) / gff M a (M + k * cos (q 0)) (cos (π - q 1)) = _
    rw [eF, eT]
    rfl

/-- **The time reversal `u ↦ π − u` alone sends the fields at mass `M` to those at mass `−M`.** -/
theorem hole_time_reversal (M a k : ℝ) (q : Coord 2) :
    holeR k ![π - q 0, q 1] = holeR k q ∧ holeP M a k ![π - q 0, q 1] = holeP (-M) a k q ∧
      holeQ M a k ![π - q 0, q 1] = holeQ (-M) a k q := by
  obtain ⟨h1, h2, h3⟩ := hole_reflection M a k ![π - q 0, q 1]
  obtain ⟨g1, g2, g3⟩ := hole_reversal M a k q
  exact ⟨h1.symm.trans g1, h2.symm.trans g2, h3.symm.trans g3⟩

/-- **The time reversal exchanges the two chiralities**: with `v₋ = θ − u`, `v₊ = θ + u`, `u ↦ π − u` sends `v₋` to `v₊ − π` and
`v₊` to `v₋ + π`; `θ ↦ π − θ` sends `v₋` to `π − v₊` and `v₊` to `π − v₋`; both together send `v₋` to `−v₋` and `v₊` to
`2π − v₊`, so they keep each chirality and reverse it. -/
theorem chirality_reversal (q : Coord 2) :
    (q 1 - (π - q 0) = (q 1 + q 0) - π ∧ q 1 + (π - q 0) = (q 1 - q 0) + π) ∧
      ((π - q 1) - q 0 = π - (q 1 + q 0) ∧ (π - q 1) + q 0 = π - (q 1 - q 0)) ∧
      ((π - q 1) - (π - q 0) = -(q 1 - q 0) ∧ (π - q 1) + (π - q 0) = 2 * π - (q 1 + q 0)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ring

end RH.GravityLaw.KerrWhole
