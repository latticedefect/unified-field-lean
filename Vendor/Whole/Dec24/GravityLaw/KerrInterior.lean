import Vendor.Whole.Dec24.GravityLaw.KerrTorus
import Vendor.Whole.Dec24.GravityLaw.HoleCover
import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.BoyerLindquist
import Vendor.Whole.Dec24.GravityLaw.Gowdy.Ricci

/-!
# The interior of the rotating hole solves the Gowdy field equations

Between its horizons the Kerr hole has two commuting space-like symmetries, `∂_t` and `∂_φ`; their orbits are tori of area
`√(−Δ) sin θ` (`KerrTorus.lean`). Where that area is a time, the hole is a Gowdy space-time in the area-time chart.

With `k = √(M² − a²)`, `r − M = k cos u`, the area is `k sin u sin θ` and its conjugate is `Z = k cos u cos θ`. The chart is
`τ = −log(k sin u sin θ)`, `Z = k cos u cos θ`, on `wedge k = {|Z| + e^(−τ) < k}`; it is inverted by
`θ − u = arccos((Z + e^(−τ))/k)`, `θ + u = arccos((Z − e^(−τ))/k)` (`al`, `be`, `uK`, `thK`, `rK`, `cK`).

* `chart M k`: `(τ, Z, σ, δ) ↦ (t, r, c, φ) = (δ, rK, cK, σ)`, into the `cos θ` chart of `KerrVacuum`.
* `jacobian_chart`, `partials`: its Jacobian.
* **`pullback_eq_gowdy`**: Kerr's metric pulled back through the chart is the Gowdy metric of `kerrP`, `kerrQ`, `kerrLam`.
* `chart_isLocalChange`: the chart is a smooth change of coordinates with nonzero Jacobian.
* **`kerr_interior_isVacuum`**: that Gowdy metric solves Einstein's vacuum equations, from `kerr_isVacuum` and
  `isVacuum_pullback_iff`.
* **`kerr_interior_fieldEquations`**: `kerrP`, `kerrQ` solve the two Gowdy field equations on `wedge k`, and `kerrLam` the two
  equations for `λ` (`gowdy_isVacuum_iff`).
* `kerr_chart_area`, `kerrQ_eq_torusX`, `kerrP_eq_torusY`: `e^(−τ)` is the area of the torus, `Q` and `e^(−P)` are the shape
  `torusX`, `torusY` of `KerrTorus.lean`.
* `chart_covers`: the chart covers the part `M < r < r₊`, `|cos θ| < (r − M)/k` of the interior.
* **`kerr_cover_fieldEquations`**: every cover of the hole's fields (`coverP`, `coverQ` of `HoleCover.lean`) solves the two
  field equations, on the stretched wedge.

What is not here: the rest of the interior. Where `|cos θ| > |r − M|/k` the area of the torus is a space coordinate, not a time,
and the area-time chart does not reach; the side `r₋ < r < M` of the inner horizon is the mirror image `u ↦ π − u` and is not
written out.

On the proof path: the covers of `HoleCover.lean`, `CoverGowdy.lean`, `CoverCompose.lean` act on solutions of these two
equations, so they act on the hole.
-/

set_option autoImplicit false

-- `Ports/GrhCompact/Lib/General/LinearAlgebra/Base.lean` makes these two global instances; with them `simp` cannot decide
-- an equation of indices in `Fin 4`.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.KerrInterior

open Real RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Covariance RH.GravityLaw.Gowdy RH.GravityLaw.KerrVacuum
open scoped Matrix Topology

/-! ## 1. The chart -/

/-- `(Z + e^(−τ))/k`. -/
def Af (k : ℝ) (q : Coord 2) : ℝ := (q 1 + exp (-q 0)) / k

/-- `(Z − e^(−τ))/k`. -/
def Bf (k : ℝ) (q : Coord 2) : ℝ := (q 1 - exp (-q 0)) / k

/-- `θ − u`. -/
def al (k : ℝ) (q : Coord 2) : ℝ := arccos (Af k q)

/-- `θ + u`. -/
def be (k : ℝ) (q : Coord 2) : ℝ := arccos (Bf k q)

/-- `u`, with `r − M = k cos u`. -/
def uK (k : ℝ) (q : Coord 2) : ℝ := (be k q - al k q) / 2

/-- `θ`. -/
def thK (k : ℝ) (q : Coord 2) : ℝ := (al k q + be k q) / 2

/-- `r` as a function of `(τ, Z)`. -/
def rK (M k : ℝ) (q : Coord 2) : ℝ := M + k * cos (uK k q)

/-- `cos θ` as a function of `(τ, Z)`. -/
def cK (k : ℝ) (q : Coord 2) : ℝ := cos (thK k q)

/-- The domain of the area-time chart: `|Z| + e^(−τ) < k`. -/
def wedge (k : ℝ) : Set (Coord 2) := {q | -k < q 1 - exp (-q 0) ∧ q 1 + exp (-q 0) < k}

variable {M a k : ℝ} {q : Coord 2}

theorem isOpen_wedge (k : ℝ) : IsOpen (wedge k) := by
  have c1 : Continuous fun q : Coord 2 => q 1 := continuous_apply (1 : Fin 2)
  have c0 : Continuous fun q : Coord 2 => exp (-q 0) :=
    Real.continuous_exp.comp (continuous_apply (0 : Fin 2)).neg
  exact (isOpen_lt continuous_const (c1.sub c0)).inter (isOpen_lt (c1.add c0) continuous_const)

theorem wedge_bounds (hk : 0 < k) (hq : q ∈ wedge k) : -1 < Bf k q ∧ Bf k q < Af k q ∧ Af k q < 1 := by
  obtain ⟨h1, h2⟩ := hq
  have hR : 0 < exp (-q 0) := exp_pos _
  unfold Af Bf
  refine ⟨?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hk]
    linarith
  · simp only [div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right (by linarith) (inv_pos.2 hk)
  · rw [div_lt_one hk]
    exact h2

theorem angles (hk : 0 < k) (hq : q ∈ wedge k) : 0 < al k q ∧ al k q < be k q ∧ be k q < π := by
  obtain ⟨hB, hBA, hA⟩ := wedge_bounds hk hq
  exact ⟨arccos_pos.2 hA, strictAntiOn_arccos ⟨hB.le, by linarith⟩ ⟨by linarith, hA.le⟩ hBA, arccos_lt_pi.2 hB⟩

/-- The trigonometry of the chart: `e^(−τ) = k sin u sin θ`, `Z = k cos u cos θ`, with `0 < u < π/2`, `0 < θ < π`. -/
theorem trig (hk : 0 < k) (hq : q ∈ wedge k) :
    0 < sin (al k q) ∧ 0 < sin (be k q) ∧ 0 < sin (uK k q) ∧ 0 < cos (uK k q) ∧ 0 < sin (thK k q) ∧
      exp (-q 0) = k * sin (uK k q) * sin (thK k q) ∧ q 1 = k * cos (uK k q) * cos (thK k q) := by
  obtain ⟨hB, hBA, hA⟩ := wedge_bounds hk hq
  obtain ⟨h0, hab, hπ⟩ := angles hk hq
  have hu0 : 0 < uK k q := by unfold uK; linarith
  have hu1 : uK k q < π / 2 := by unfold uK; linarith
  have ht0 : 0 < thK k q := by unfold thK; linarith
  have ht1 : thK k q < π := by unfold thK; linarith
  have e1 : al k q = thK k q - uK k q := by unfold thK uK; ring
  have e2 : be k q = thK k q + uK k q := by unfold thK uK; ring
  have hcA : cos (al k q) = Af k q := cos_arccos (by linarith) hA.le
  have hcB : cos (be k q) = Bf k q := cos_arccos hB.le (by linarith)
  rw [e1, cos_sub] at hcA
  rw [e2, cos_add] at hcB
  have hA' := (eq_div_iff hk.ne').1 hcA
  have hB' := (eq_div_iff hk.ne').1 hcB
  refine ⟨sin_pos_of_pos_of_lt_pi h0 (by linarith), sin_pos_of_pos_of_lt_pi (by linarith) hπ,
    sin_pos_of_pos_of_lt_pi hu0 (by linarith [pi_pos]), cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hu1⟩,
    sin_pos_of_pos_of_lt_pi ht0 ht1, ?_, ?_⟩
  · linear_combination (-(1 : ℝ) / 2) * hA' + (1 / 2) * hB'
  · linear_combination (-(1 : ℝ) / 2) * hA' - (1 / 2) * hB'

/-! ## 2. Smoothness -/

theorem contDiffAt_c0 (q : Coord 2) {m : WithTop ℕ∞} : ContDiffAt ℝ m (fun x : Coord 2 => x 0) q :=
  contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (0 : Fin 2) q

theorem contDiffAt_c1 (q : Coord 2) {m : WithTop ℕ∞} : ContDiffAt ℝ m (fun x : Coord 2 => x 1) q :=
  contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (1 : Fin 2) q

theorem contDiffAt_R (q : Coord 2) {m : WithTop ℕ∞} : ContDiffAt ℝ m (fun x : Coord 2 => exp (-x 0)) q :=
  Real.contDiff_exp.contDiffAt.comp q (contDiffAt_c0 q).neg

theorem contDiffAt_Af (k : ℝ) (q : Coord 2) {m : WithTop ℕ∞} : ContDiffAt ℝ m (Af k) q :=
  ((contDiffAt_c1 q).add (contDiffAt_R q)).div_const k

theorem contDiffAt_Bf (k : ℝ) (q : Coord 2) {m : WithTop ℕ∞} : ContDiffAt ℝ m (Bf k) q :=
  ((contDiffAt_c1 q).sub (contDiffAt_R q)).div_const k

theorem contDiffAt_al (hk : 0 < k) (hq : q ∈ wedge k) {m : WithTop ℕ∞} : ContDiffAt ℝ m (al k) q := by
  obtain ⟨hB, hBA, hA⟩ := wedge_bounds hk hq
  exact (contDiffAt_arccos (by linarith : (-1 : ℝ) < Af k q).ne' hA.ne).comp q (contDiffAt_Af k q)

theorem contDiffAt_be (hk : 0 < k) (hq : q ∈ wedge k) {m : WithTop ℕ∞} : ContDiffAt ℝ m (be k) q := by
  obtain ⟨hB, hBA, hA⟩ := wedge_bounds hk hq
  exact (contDiffAt_arccos hB.ne' (by linarith : Bf k q < 1).ne).comp q (contDiffAt_Bf k q)

theorem contDiffAt_uK (hk : 0 < k) (hq : q ∈ wedge k) {m : WithTop ℕ∞} : ContDiffAt ℝ m (uK k) q :=
  ((contDiffAt_be hk hq).sub (contDiffAt_al hk hq)).div_const 2

theorem contDiffAt_thK (hk : 0 < k) (hq : q ∈ wedge k) {m : WithTop ℕ∞} : ContDiffAt ℝ m (thK k) q :=
  ((contDiffAt_al hk hq).add (contDiffAt_be hk hq)).div_const 2

theorem contDiffAt_rK (M : ℝ) (hk : 0 < k) (hq : q ∈ wedge k) {m : WithTop ℕ∞} : ContDiffAt ℝ m (rK M k) q :=
  contDiffAt_const.add (contDiffAt_const.mul (Real.contDiff_cos.contDiffAt.comp q (contDiffAt_uK hk hq)))

theorem contDiffAt_cK (hk : 0 < k) (hq : q ∈ wedge k) {m : WithTop ℕ∞} : ContDiffAt ℝ m (cK k) q :=
  Real.contDiff_cos.contDiffAt.comp q (contDiffAt_thK hk hq)

/-! ## 3. The partial derivatives -/

theorem deriv_exp_neg (x : ℝ) : deriv (fun s : ℝ => exp (-s)) x = -exp (-x) := by
  have h : HasDerivAt (fun s : ℝ => exp (-s)) (exp (-x) * -1) x := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  rw [h.deriv, mul_neg_one]

theorem coordPartial_const2 (c : ℝ) (i : Fin 2) (q : Coord 2) : coordPartial i (fun _ : Coord 2 => c) q = 0 := by
  simp [coordPartial]

theorem partial_R (q : Coord 2) (i : Fin 2) :
    coordPartial i (fun x : Coord 2 => exp (-x 0)) q = (![-exp (-q 0), 0] : Fin 2 → ℝ) i := by
  rw [coordPartial_coord_fun (fun s : ℝ => exp (-s)) i 0 q, deriv_exp_neg]
  fin_cases i <;> simp

theorem partial_Af (k : ℝ) (q : Coord 2) (i : Fin 2) :
    coordPartial i (Af k) q = (![-exp (-q 0), 1] : Fin 2 → ℝ) i / k := by
  have d1 : DifferentiableAt ℝ (fun x : Coord 2 => x 1) q := (contDiffAt_c1 q (m := 1)).differentiableAt one_ne_zero
  have d2 : DifferentiableAt ℝ (fun x : Coord 2 => exp (-x 0)) q :=
    (contDiffAt_R q (m := 1)).differentiableAt one_ne_zero
  show coordPartial i (fun x : Coord 2 => (x 1 + exp (-x 0)) / k) q = _
  rw [coordPartial_div_const, coordPartial_add d1 d2, coordPartial_coord, partial_R]
  fin_cases i <;> simp

theorem partial_Bf (k : ℝ) (q : Coord 2) (i : Fin 2) :
    coordPartial i (Bf k) q = (![exp (-q 0), 1] : Fin 2 → ℝ) i / k := by
  have d1 : DifferentiableAt ℝ (fun x : Coord 2 => x 1) q := (contDiffAt_c1 q (m := 1)).differentiableAt one_ne_zero
  have d2 : DifferentiableAt ℝ (fun x : Coord 2 => exp (-x 0)) q :=
    (contDiffAt_R q (m := 1)).differentiableAt one_ne_zero
  show coordPartial i (fun x : Coord 2 => (x 1 - exp (-x 0)) / k) q = _
  rw [coordPartial_div_const, coordPartial_sub d1 d2, coordPartial_coord, partial_R]
  fin_cases i <;> simp

theorem partial_al (hk : 0 < k) (hq : q ∈ wedge k) (i : Fin 2) :
    coordPartial i (al k) q = -(1 / sin (al k q)) * ((![-exp (-q 0), 1] : Fin 2 → ℝ) i / k) := by
  obtain ⟨hB, hBA, hA⟩ := wedge_bounds hk hq
  have hd : DifferentiableAt ℝ arccos (Af k q) :=
    (contDiffAt_arccos (by linarith : (-1 : ℝ) < Af k q).ne' hA.ne (n := 1)).differentiableAt one_ne_zero
  have hf : DifferentiableAt ℝ (Af k) q := (contDiffAt_Af k q (m := 1)).differentiableAt one_ne_zero
  have hs : sin (al k q) = √(1 - Af k q ^ 2) := sin_arccos _
  show coordPartial i (fun x : Coord 2 => arccos (Af k x)) q = _
  rw [coordPartial_real_comp hd hf, partial_Af, hs, deriv_arccos]

theorem partial_be (hk : 0 < k) (hq : q ∈ wedge k) (i : Fin 2) :
    coordPartial i (be k) q = -(1 / sin (be k q)) * ((![exp (-q 0), 1] : Fin 2 → ℝ) i / k) := by
  obtain ⟨hB, hBA, hA⟩ := wedge_bounds hk hq
  have hd : DifferentiableAt ℝ arccos (Bf k q) :=
    (contDiffAt_arccos hB.ne' (by linarith : Bf k q < 1).ne (n := 1)).differentiableAt one_ne_zero
  have hf : DifferentiableAt ℝ (Bf k) q := (contDiffAt_Bf k q (m := 1)).differentiableAt one_ne_zero
  have hs : sin (be k q) = √(1 - Bf k q ^ 2) := sin_arccos _
  show coordPartial i (fun x : Coord 2 => arccos (Bf k x)) q = _
  rw [coordPartial_real_comp hd hf, partial_Bf, hs, deriv_arccos]

theorem partial_uK (hk : 0 < k) (hq : q ∈ wedge k) (i : Fin 2) :
    coordPartial i (uK k) q = (coordPartial i (be k) q - coordPartial i (al k) q) / 2 := by
  have da : DifferentiableAt ℝ (al k) q := (contDiffAt_al hk hq (m := 1)).differentiableAt one_ne_zero
  have db : DifferentiableAt ℝ (be k) q := (contDiffAt_be hk hq (m := 1)).differentiableAt one_ne_zero
  show coordPartial i (fun x : Coord 2 => (be k x - al k x) / 2) q = _
  rw [coordPartial_div_const, coordPartial_sub db da]

theorem partial_thK (hk : 0 < k) (hq : q ∈ wedge k) (i : Fin 2) :
    coordPartial i (thK k) q = (coordPartial i (al k) q + coordPartial i (be k) q) / 2 := by
  have da : DifferentiableAt ℝ (al k) q := (contDiffAt_al hk hq (m := 1)).differentiableAt one_ne_zero
  have db : DifferentiableAt ℝ (be k) q := (contDiffAt_be hk hq (m := 1)).differentiableAt one_ne_zero
  show coordPartial i (fun x : Coord 2 => (al k x + be k x) / 2) q = _
  rw [coordPartial_div_const, coordPartial_add da db]

theorem partial_rK (M : ℝ) (hk : 0 < k) (hq : q ∈ wedge k) (i : Fin 2) :
    coordPartial i (rK M k) q = k * (-sin (uK k q) * coordPartial i (uK k) q) := by
  have du : DifferentiableAt ℝ (uK k) q := (contDiffAt_uK hk hq (m := 1)).differentiableAt one_ne_zero
  have dc : DifferentiableAt ℝ (fun x : Coord 2 => k * cos (uK k x)) q :=
    ((contDiffAt_const (c := k)).mul (Real.contDiff_cos.contDiffAt.comp q (contDiffAt_uK hk hq (m := 1)))).differentiableAt
      one_ne_zero
  show coordPartial i (fun x : Coord 2 => M + k * cos (uK k x)) q = _
  rw [coordPartial_add (differentiableAt_const M) dc, coordPartial_const2, zero_add, coordPartial_const_mul,
    coordPartial_cos du]

theorem partial_cK (hk : 0 < k) (hq : q ∈ wedge k) (i : Fin 2) :
    coordPartial i (cK k) q = -sin (thK k q) * coordPartial i (thK k) q := by
  have dt : DifferentiableAt ℝ (thK k) q := (contDiffAt_thK hk hq (m := 1)).differentiableAt one_ne_zero
  show coordPartial i (fun x : Coord 2 => cos (thK k x)) q = _
  rw [coordPartial_cos dt]

/-- **The four partial derivatives of the chart.** -/
theorem partials (M : ℝ) (hk : 0 < k) (hq : q ∈ wedge k) :
    coordPartial 0 (rK M k) q = exp (-q 0) * sin (uK k q) / 2 * (1 / sin (al k q) + 1 / sin (be k q)) ∧
      coordPartial 1 (rK M k) q = -(sin (uK k q) / 2) * (1 / sin (al k q) - 1 / sin (be k q)) ∧
      coordPartial 0 (cK k) q = -(exp (-q 0) * sin (thK k q) / (2 * k)) * (1 / sin (al k q) - 1 / sin (be k q)) ∧
      coordPartial 1 (cK k) q = sin (thK k q) / (2 * k) * (1 / sin (al k q) + 1 / sin (be k q)) := by
  obtain ⟨hsa, hsb, -, -, -, -, -⟩ := trig hk hq
  have hk0 := hk.ne'
  have ha0 := hsa.ne'
  have hb0 := hsb.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [partial_rK M hk hq, partial_uK hk hq, partial_be hk hq, partial_al hk hq]
    simp only [Matrix.cons_val_zero]
    field_simp
    ring
  · rw [partial_rK M hk hq, partial_uK hk hq, partial_be hk hq, partial_al hk hq]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring
  · rw [partial_cK hk hq, partial_thK hk hq, partial_be hk hq, partial_al hk hq]
    simp only [Matrix.cons_val_zero]
    field_simp
    ring
  · rw [partial_cK hk hq, partial_thK hk hq, partial_be hk hq, partial_al hk hq]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    ring

/-! ## 4. The metric of the hole in the `cos θ` chart, and the fields -/

/-- `g_tt`. -/
def gtt (M a r c : ℝ) : ℝ := -1 + 2 * M * r / (r ^ 2 + a ^ 2 * c ^ 2)

/-- `g_tφ`. -/
def gtf (M a r c : ℝ) : ℝ := -(a * (2 * M * r) * (1 - c ^ 2)) / (r ^ 2 + a ^ 2 * c ^ 2)

/-- `g_φφ`. -/
def gff (M a r c : ℝ) : ℝ := (1 - c ^ 2) * (r ^ 2 + a ^ 2 + a ^ 2 * (2 * M * r) * (1 - c ^ 2) / (r ^ 2 + a ^ 2 * c ^ 2))

/-- `g_rr`. -/
def grr (M a r c : ℝ) : ℝ := (r ^ 2 + a ^ 2 * c ^ 2) / (r ^ 2 + a ^ 2 - 2 * M * r)

/-- `g_cc`, `c = cos θ`. -/
def gcc (a r c : ℝ) : ℝ := (r ^ 2 + a ^ 2 * c ^ 2) / (1 - c ^ 2)

/-- The field `P` of the hole: `e^(−τ) e^P = g_φφ`. -/
def kerrP (M a k : ℝ) (q : Coord 2) : ℝ := log (gff M a (rK M k q) (cK k q)) + q 0

/-- The field `Q` of the hole: `g_tφ / g_φφ`. -/
def kerrQ (M a k : ℝ) (q : Coord 2) : ℝ := gtf M a (rK M k q) (cK k q) / gff M a (rK M k q) (cK k q)

/-- The conformal factor `e^((τ−λ)/2) = Σ/(k² sin(θ−u) sin(θ+u))`. -/
def kerrW (M a k : ℝ) (q : Coord 2) : ℝ :=
  (rK M k q ^ 2 + a ^ 2 * cK k q ^ 2) / (k ^ 2 * sin (al k q) * sin (be k q))

/-- The field `λ` of the hole. -/
def kerrLam (M a k : ℝ) (q : Coord 2) : ℝ := q 0 - 2 * log (kerrW M a k q)

theorem hDelta (hkM : k ^ 2 = M ^ 2 - a ^ 2) (q : Coord 2) :
    rK M k q ^ 2 + a ^ 2 - 2 * M * rK M k q = -(k ^ 2 * sin (uK k q) ^ 2) := by
  unfold rK
  linear_combination k ^ 2 * sin_sq_add_cos_sq (uK k q) + hkM

theorem hV (k : ℝ) (q : Coord 2) : 1 - cK k q ^ 2 = sin (thK k q) ^ 2 := by
  unfold cK
  linear_combination -sin_sq_add_cos_sq (thK k q)

theorem rK_pos (hM : 0 < M) (hk : 0 < k) (hq : q ∈ wedge k) : 0 < rK M k q := by
  obtain ⟨-, -, -, hcu, -, -, -⟩ := trig hk hq
  unfold rK
  positivity

theorem sig_pos (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hq : q ∈ wedge k) : 0 < rK M k q ^ 2 + a ^ 2 * cK k q ^ 2 := by
  have hr := rK_pos hM hk hq
  positivity

theorem gff_pos (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hq : q ∈ wedge k) : 0 < gff M a (rK M k q) (cK k q) := by
  obtain ⟨-, -, -, -, hst, -, -⟩ := trig hk hq
  have hr := rK_pos hM hk hq
  have hS := sig_pos a hM hk hq
  unfold gff
  rw [hV]
  have h1 : 0 ≤ a ^ 2 * (2 * M * rK M k q) * sin (thK k q) ^ 2 / (rK M k q ^ 2 + a ^ 2 * cK k q ^ 2) :=
    div_nonneg (by positivity) hS.le
  have h2 : 0 < rK M k q ^ 2 + a ^ 2 := by positivity
  exact mul_pos (pow_pos hst 2) (by linarith)

theorem kerrW_pos (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hq : q ∈ wedge k) : 0 < kerrW M a k q := by
  obtain ⟨hsa, hsb, -, -, -, -, -⟩ := trig hk hq
  exact div_pos (sig_pos a hM hk hq) (mul_pos (mul_pos (pow_pos hk 2) hsa) hsb)

theorem killing_algebra (M a r c : ℝ) (hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0) :
    gtt M a r c * gff M a r c - gtf M a r c ^ 2 = -((r ^ 2 + a ^ 2 - 2 * M * r) * (1 - c ^ 2)) := by
  unfold gtt gff gtf
  field_simp
  ring

/-- The determinant of the symmetry block is the square of the area: `g_tt g_φφ − g_tφ² = e^(−2τ)`. -/
theorem killing_det (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ wedge k) :
    gtt M a (rK M k q) (cK k q) * gff M a (rK M k q) (cK k q) - gtf M a (rK M k q) (cK k q) ^ 2 = exp (-q 0) ^ 2 := by
  obtain ⟨-, -, -, -, -, hR, -⟩ := trig hk hq
  rw [killing_algebra M a _ _ (sig_pos a hM hk hq).ne', hDelta hkM q, hV, hR]
  ring

/-- **The `(τ, Z)` block is conformal to `−e^(−2τ) dτ² + dZ²`.** -/
theorem conformal_block (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ wedge k) :
    grr M a (rK M k q) (cK k q) * coordPartial 0 (rK M k) q ^ 2 +
          gcc a (rK M k q) (cK k q) * coordPartial 0 (cK k) q ^ 2 = -(kerrW M a k q * exp (-q 0) ^ 2) ∧
      grr M a (rK M k q) (cK k q) * coordPartial 0 (rK M k) q * coordPartial 1 (rK M k) q +
          gcc a (rK M k q) (cK k q) * coordPartial 0 (cK k) q * coordPartial 1 (cK k) q = 0 ∧
      grr M a (rK M k q) (cK k q) * coordPartial 1 (rK M k) q ^ 2 +
          gcc a (rK M k q) (cK k q) * coordPartial 1 (cK k) q ^ 2 = kerrW M a k q := by
  obtain ⟨hsa, hsb, hsu, -, hst, -, -⟩ := trig hk hq
  obtain ⟨p1, p2, p3, p4⟩ := partials M hk hq
  have hk0 := hk.ne'
  have ha0 := hsa.ne'
  have hb0 := hsb.ne'
  have hu0 := hsu.ne'
  have ht0 := hst.ne'
  rw [p1, p2, p3, p4]
  unfold grr gcc kerrW
  rw [hDelta hkM q, hV]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring
  · field_simp
    ring

/-! ## 5. The chart on space-time and its Jacobian -/

/-- The area-time chart of the hole's interior: `(τ, Z, σ, δ) ↦ (t, r, c, φ) = (δ, r, cos θ, σ)`. -/
def chart (M k : ℝ) : Coord 4 → Coord 4 := fun p => ![p 3, rK M k (base p), cK k (base p), p 2]

/-- The Jacobian of the chart, with the four partial derivatives of `r` and `cos θ`. -/
def jac (rτ rZ cτ cZ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 1; rτ, rZ, 0, 0; cτ, cZ, 0, 0; 0, 0, 1, 0]

theorem jacobian_chart (M : ℝ) (hk : 0 < k) {p : Coord 4} (hp : base p ∈ wedge k) :
    jacobian (chart M k) p = jac (coordPartial 0 (rK M k) (base p)) (coordPartial 1 (rK M k) (base p))
      (coordPartial 0 (cK k) (base p)) (coordPartial 1 (cK k) (base p)) := by
  ext b i
  have hr := (hasPD_base (F := rK M k) (p := p)
    ((contDiffAt_rK M hk hp (m := 1)).differentiableAt one_ne_zero)).part i
  have hc := (hasPD_base (F := cK k) (p := p)
    ((contDiffAt_cK hk hp (m := 1)).differentiableAt one_ne_zero)).part i
  revert b
  refine all4 ?_ ?_ ?_ ?_
  · refine (coordPartial_coord i 3 p).trans ?_
    fin_cases i <;> simp [jac]
  · refine hr.trans ?_
    fin_cases i <;> simp [jac]
  · refine hc.trans ?_
    fin_cases i <;> simp [jac]
  · refine (coordPartial_coord i 2 p).trans ?_
    fin_cases i <;> simp [jac]

theorem block_pullback (gtt gtf grr gcc gff rτ rZ cτ cZ : ℝ) :
    (jac rτ rZ cτ cZ)ᵀ * !![gtt, 0, 0, gtf; 0, grr, 0, 0; 0, 0, gcc, 0; gtf, 0, 0, gff] * jac rτ rZ cτ cZ =
      !![grr * rτ ^ 2 + gcc * cτ ^ 2, grr * rτ * rZ + gcc * cτ * cZ, 0, 0;
         grr * rτ * rZ + gcc * cτ * cZ, grr * rZ ^ 2 + gcc * cZ ^ 2, 0, 0;
         0, 0, gff, gtf;
         0, 0, gtf, gtt] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jac, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem kerrCos_chart (M a k : ℝ) (p : Coord 4) :
    kerrCos M a (chart M k p) =
      !![gtt M a (rK M k (base p)) (cK k (base p)), 0, 0, gtf M a (rK M k (base p)) (cK k (base p));
         0, grr M a (rK M k (base p)) (cK k (base p)), 0, 0;
         0, 0, gcc a (rK M k (base p)) (cK k (base p)), 0;
         gtf M a (rK M k (base p)) (cK k (base p)), 0, 0, gff M a (rK M k (base p)) (cK k (base p))] := rfl

theorem gowdy_apply (P Q lam : Coord 2 → ℝ) (p : Coord 4) :
    gowdy P Q lam p =
      !![-(exp ((p 0 - lam (base p)) / 2) * exp (-2 * p 0)), 0, 0, 0;
         0, exp ((p 0 - lam (base p)) / 2), 0, 0;
         0, 0, exp (-p 0) * exp (P (base p)), exp (-p 0) * (exp (P (base p)) * Q (base p));
         0, 0, exp (-p 0) * (exp (P (base p)) * Q (base p)),
           exp (-p 0) * (exp (P (base p)) * Q (base p) ^ 2 + exp (-P (base p)))] := rfl

theorem killing_entries {E X F T G : ℝ} (hEX : E * X = 1) (hF : 0 < F) (hdet : G * F - T ^ 2 = E ^ 2) :
    E * (F * X) = F ∧ E * (F * X * (T / F)) = T ∧ E * (F * X * (T / F) ^ 2 + E / F) = G := by
  have hF0 := hF.ne'
  refine ⟨by linear_combination F * hEX, ?_, ?_⟩
  · have e : E * (F * X * (T / F)) = E * X * T := by
      field_simp
    rw [e, hEX, one_mul]
  · have e : E * (F * X * (T / F) ^ 2 + E / F) = (E * X * T ^ 2 + E ^ 2) / F := by
      field_simp
    rw [e, hEX, one_mul, div_eq_iff hF0]
    linear_combination -hdet

/-- **Kerr's metric in the area-time chart is a Gowdy metric.** -/
theorem pullback_eq_gowdy (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) {p : Coord 4}
    (hp : base p ∈ wedge k) :
    gowdy (kerrP M a k) (kerrQ M a k) (kerrLam M a k) p = pullback (chart M k) (kerrCos M a) p := by
  obtain ⟨c1, c2, c3⟩ := conformal_block (M := M) (a := a) hk hkM hp
  have hF := gff_pos a hM hk hp
  have hdet := killing_det a hM hk hkM hp
  have hW := kerrW_pos a hM hk hp
  have hEX : exp (-p 0) * exp (p 0) = 1 := by
    rw [← exp_add]
    simp
  have hP : exp (kerrP M a k (base p)) = gff M a (rK M k (base p)) (cK k (base p)) * exp (p 0) := by
    show exp (log (gff M a (rK M k (base p)) (cK k (base p))) + p 0) = _
    rw [exp_add, exp_log hF]
  have hPn : exp (-kerrP M a k (base p)) = exp (-p 0) / gff M a (rK M k (base p)) (cK k (base p)) := by
    rw [exp_neg, hP, mul_inv, ← exp_neg]
    ring
  obtain ⟨k1, k2, k3⟩ := killing_entries hEX hF hdet
  have e11 : exp ((p 0 - kerrLam M a k (base p)) / 2) = kerrW M a k (base p) := by
    show exp ((p 0 - (p 0 - 2 * log (kerrW M a k (base p)))) / 2) = _
    rw [show (p 0 - (p 0 - 2 * log (kerrW M a k (base p)))) / 2 = log (kerrW M a k (base p)) by ring, exp_log hW]
  have E00 : -(exp ((p 0 - kerrLam M a k (base p)) / 2) * exp (-2 * p 0)) =
      grr M a (rK M k (base p)) (cK k (base p)) * coordPartial 0 (rK M k) (base p) ^ 2 +
        gcc a (rK M k (base p)) (cK k (base p)) * coordPartial 0 (cK k) (base p) ^ 2 := by
    rw [e11, Gowdy.exp_neg_two]
    exact c1.symm
  have E11 : exp ((p 0 - kerrLam M a k (base p)) / 2) =
      grr M a (rK M k (base p)) (cK k (base p)) * coordPartial 1 (rK M k) (base p) ^ 2 +
        gcc a (rK M k (base p)) (cK k (base p)) * coordPartial 1 (cK k) (base p) ^ 2 := by
    rw [e11]
    exact c3.symm
  have E22 : exp (-p 0) * exp (kerrP M a k (base p)) = gff M a (rK M k (base p)) (cK k (base p)) := by
    rw [hP]
    exact k1
  have E23 : exp (-p 0) * (exp (kerrP M a k (base p)) * kerrQ M a k (base p)) =
      gtf M a (rK M k (base p)) (cK k (base p)) := by
    rw [hP]
    exact k2
  have E33 : exp (-p 0) * (exp (kerrP M a k (base p)) * kerrQ M a k (base p) ^ 2 + exp (-kerrP M a k (base p))) =
      gtt M a (rK M k (base p)) (cK k (base p)) := by
    rw [hP, hPn]
    exact k3
  show _ = (jacobian (chart M k) p)ᵀ * kerrCos M a (chart M k p) * jacobian (chart M k) p
  rw [gowdy_apply, jacobian_chart M hk hp, kerrCos_chart, block_pullback, E00, E11, E22, E23, E33, c2]

/-! ## 6. The chart is a change of coordinates -/

theorem contDiffAt_base (p : Coord 4) {m : WithTop ℕ∞} : ContDiffAt ℝ m base p := by
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (0 : Fin 4) p
  · exact contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (1 : Fin 4) p

theorem chart_mapsTo (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) :
    Set.MapsTo (chart M k) (base ⁻¹' wedge k) (ansatzDomain a (kerrH M)) := by
  intro p hp
  have hq : base p ∈ wedge k := hp
  obtain ⟨-, -, hsu, -, hst, -, -⟩ := trig hk hq
  have h1 : cos (thK k (base p)) ^ 2 < 1 := by
    nlinarith [sin_sq_add_cos_sq (thK k (base p)), mul_pos hst hst]
  have h2 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 h1)
  refine ⟨?_, ?_, h2.1, h2.2⟩
  · exact (sig_pos a hM hk hq).ne'
  · show rK M k (base p) ^ 2 + a ^ 2 - 2 * M * rK M k (base p) ≠ 0
    rw [hDelta hkM]
    exact neg_ne_zero.2 (mul_pos (pow_pos hk 2) (pow_pos hsu 2)).ne'

theorem jac_mul_inv {rτ rZ cτ cZ D : ℝ} (hD : D ≠ 0) (hdef : rτ * cZ - rZ * cτ = D) :
    jac rτ rZ cτ cZ * !![0, cZ / D, -rZ / D, 0; 0, -cτ / D, rτ / D, 0; 0, 0, 0, 1; 1, 0, 0, 0] =
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  ext i j
  revert i j
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> simp only [jac, Matrix.mul_apply] <;> entries <;>
    first
      | rfl
      | ring1
      | (field_simp; linear_combination hdef)

theorem one_fin_four : (1 : Matrix (Fin 4) (Fin 4) ℝ) = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem jac_det_ne {rτ rZ cτ cZ : ℝ} (h : rτ * cZ - rZ * cτ ≠ 0) : (jac rτ rZ cτ cZ).det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse
    (B := !![0, cZ / (rτ * cZ - rZ * cτ), -rZ / (rτ * cZ - rZ * cτ), 0;
             0, -cτ / (rτ * cZ - rZ * cτ), rτ / (rτ * cZ - rZ * cτ), 0;
             0, 0, 0, 1;
             1, 0, 0, 0]) ((jac_mul_inv h rfl).trans one_fin_four.symm)

theorem contDiffAt_chart (M : ℝ) (hk : 0 < k) {p : Coord 4} (hq : base p ∈ wedge k) : ContDiffAt ℝ 3 (chart M k) p := by
  have h0 : ContDiffAt ℝ 3 (fun x : Coord 4 => x 3) p := contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (3 : Fin 4) p
  have h1 : ContDiffAt ℝ 3 (fun x : Coord 4 => rK M k (base x)) p := (contDiffAt_rK M hk hq).comp p (contDiffAt_base p)
  have h2 : ContDiffAt ℝ 3 (fun x : Coord 4 => cK k (base x)) p := (contDiffAt_cK hk hq).comp p (contDiffAt_base p)
  have h3 : ContDiffAt ℝ 3 (fun x : Coord 4 => x 2) p := contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (2 : Fin 4) p
  exact contDiffAt_pi.2 (all4 h0 h1 h2 h3)

theorem chart_det_ne (M : ℝ) (hk : 0 < k) {p : Coord 4} (hq : base p ∈ wedge k) : (jacobian (chart M k) p).det ≠ 0 := by
  obtain ⟨hsa, hsb, hsu, -, hst, -, -⟩ := trig hk hq
  obtain ⟨p1, p2, p3, p4⟩ := partials M hk hq
  have hk0 := hk.ne'
  have ha0 := hsa.ne'
  have hb0 := hsb.ne'
  have e : coordPartial 0 (rK M k) (base p) * coordPartial 1 (cK k) (base p) -
      coordPartial 1 (rK M k) (base p) * coordPartial 0 (cK k) (base p) =
      exp (-(base p) 0) * sin (uK k (base p)) * sin (thK k (base p)) /
        (k * sin (al k (base p)) * sin (be k (base p))) := by
    rw [p1, p2, p3, p4]
    field_simp
    ring
  have hne : coordPartial 0 (rK M k) (base p) * coordPartial 1 (cK k) (base p) -
      coordPartial 1 (rK M k) (base p) * coordPartial 0 (cK k) (base p) ≠ 0 := by
    rw [e]
    exact (div_pos (mul_pos (mul_pos (exp_pos _) hsu) hst) (mul_pos (mul_pos hk hsa) hsb)).ne'
  rw [jacobian_chart M hk hq]
  exact jac_det_ne hne

/-- **The area-time chart is a smooth change of coordinates with nonzero Jacobian.** -/
theorem chart_isLocalChange (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) :
    IsLocalChange (chart M k) (base ⁻¹' wedge k) (ansatzDomain a (kerrH M)) where
  isOpen_source := (isOpen_wedge k).preimage continuous_base
  isOpen_target := isOpen_ansatzDomain (continuous_kerrH M) a
  mapsTo := chart_mapsTo a hM hk hkM
  smooth _ hp := contDiffAt_chart M hk hp
  det_ne _ hp := chart_det_ne M hk hp

/-! ## 7. The field equations -/

theorem contDiffAt_gff (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hq : q ∈ wedge k) {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (fun x : Coord 2 => gff M a (rK M k x) (cK k x)) q := by
  have hr : ContDiffAt ℝ m (rK M k) q := contDiffAt_rK M hk hq
  have hc : ContDiffAt ℝ m (cK k) q := contDiffAt_cK hk hq
  have hS : ContDiffAt ℝ m (fun x : Coord 2 => rK M k x ^ 2 + a ^ 2 * cK k x ^ 2) q :=
    (hr.pow 2).add (contDiffAt_const.mul (hc.pow 2))
  have hv : ContDiffAt ℝ m (fun x : Coord 2 => 1 - cK k x ^ 2) q := contDiffAt_const.sub (hc.pow 2)
  exact hv.mul (((hr.pow 2).add contDiffAt_const).add
    (((contDiffAt_const.mul (contDiffAt_const.mul hr)).mul hv).div hS (sig_pos a hM hk hq).ne'))

theorem contDiffAt_gtf (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hq : q ∈ wedge k) {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (fun x : Coord 2 => gtf M a (rK M k x) (cK k x)) q := by
  have hr : ContDiffAt ℝ m (rK M k) q := contDiffAt_rK M hk hq
  have hc : ContDiffAt ℝ m (cK k) q := contDiffAt_cK hk hq
  have hS : ContDiffAt ℝ m (fun x : Coord 2 => rK M k x ^ 2 + a ^ 2 * cK k x ^ 2) q :=
    (hr.pow 2).add (contDiffAt_const.mul (hc.pow 2))
  have hv : ContDiffAt ℝ m (fun x : Coord 2 => 1 - cK k x ^ 2) q := contDiffAt_const.sub (hc.pow 2)
  exact (((contDiffAt_const.mul (contDiffAt_const.mul hr)).mul hv).neg).div hS (sig_pos a hM hk hq).ne'

theorem contDiffAt_kerrP (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hq : q ∈ wedge k) {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (kerrP M a k) q :=
  ((contDiffAt_gff a hM hk hq).log (gff_pos a hM hk hq).ne').add (contDiffAt_c0 q)

theorem contDiffAt_kerrQ (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hq : q ∈ wedge k) {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (kerrQ M a k) q :=
  (contDiffAt_gtf a hM hk hq).div (contDiffAt_gff a hM hk hq) (gff_pos a hM hk hq).ne'

theorem contDiffAt_kerrW (M a : ℝ) (hk : 0 < k) (hq : q ∈ wedge k) {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (kerrW M a k) q := by
  obtain ⟨hsa, hsb, -, -, -, -, -⟩ := trig hk hq
  have hr : ContDiffAt ℝ m (rK M k) q := contDiffAt_rK M hk hq
  have hc : ContDiffAt ℝ m (cK k) q := contDiffAt_cK hk hq
  have hS : ContDiffAt ℝ m (fun x : Coord 2 => rK M k x ^ 2 + a ^ 2 * cK k x ^ 2) q :=
    (hr.pow 2).add (contDiffAt_const.mul (hc.pow 2))
  have hsA : ContDiffAt ℝ m (fun x : Coord 2 => sin (al k x)) q :=
    Real.contDiff_sin.contDiffAt.comp q (contDiffAt_al hk hq)
  have hsB : ContDiffAt ℝ m (fun x : Coord 2 => sin (be k x)) q :=
    Real.contDiff_sin.contDiffAt.comp q (contDiffAt_be hk hq)
  exact hS.div ((contDiffAt_const.mul hsA).mul hsB) (mul_pos (mul_pos (pow_pos hk 2) hsa) hsb).ne'

theorem contDiffAt_kerrLam (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hq : q ∈ wedge k) {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (kerrLam M a k) q :=
  (contDiffAt_c0 q).sub (contDiffAt_const.mul ((contDiffAt_kerrW M a hk hq).log (kerrW_pos a hM hk hq).ne'))

/-- **The hole's interior in the area-time chart solves Einstein's vacuum equations**, as the Gowdy metric of `kerrP`, `kerrQ`,
`kerrLam`. -/
theorem kerr_interior_isVacuum (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) :
    IsVacuum (gowdy (kerrP M a k) (kerrQ M a k) (kerrLam M a k)) (base ⁻¹' wedge k) := by
  have hφ := chart_isLocalChange a hM hk hkM
  have hg : IsMetricOn (kerrCos M a) (ansatzDomain a (kerrH M)) :=
    kerrAnsatz_isMetricOn (contDiff_const.mul contDiff_id) a
  rw [isVacuum_congr hφ.isOpen_source fun p hp => pullback_eq_gowdy hM hk hkM hp, isVacuum_pullback_iff hφ hg]
  rintro _ ⟨p, hp, rfl⟩
  exact kerr_isVacuum M a _ (hφ.mapsTo hp)

/-- **The interior of the rotating hole solves the two Gowdy field equations**, and `kerrLam` the two equations for `λ`, on
`wedge k`. -/
theorem kerr_interior_fieldEquations (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) :
    FieldEquations (kerrP M a k) (kerrQ M a k) (wedge k) ∧
      LambdaEquations (kerrP M a k) (kerrQ M a k) (kerrLam M a k) (wedge k) :=
  (gowdy_isVacuum_iff (isOpen_wedge k) (fun _ hq => contDiffAt_kerrP a hM hk hq)
    (fun _ hq => contDiffAt_kerrQ a hM hk hq) (fun _ hq => contDiffAt_kerrLam a hM hk hq)).1
    (kerr_interior_isVacuum hM hk hkM)

/-! ## 8. The chart and the torus of `KerrTorus.lean` -/

open RH.GravityLaw.KerrTorus RH.HeckeHoles in
/-- **`e^(−τ)` is the area of the symmetry torus.** -/
theorem kerr_chart_area (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ wedge k) :
    torusArea M a (rK M k q) (thK k q) = exp (-q 0) := by
  obtain ⟨-, -, hsu, -, -, hR, -⟩ := trig hk hq
  have hD : -kerrDelta M a (rK M k q) = (k * sin (uK k q)) ^ 2 := by
    unfold kerrDelta
    linear_combination -hDelta hkM q
  unfold torusArea
  rw [hD, Real.sqrt_sq (mul_pos hk hsu).le, hR]

open RH.GravityLaw.KerrTorus in
theorem bigA_pos (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hq : q ∈ wedge k) : 0 < bigA M a (rK M k q) (thK k q) := by
  have hr := rK_pos hM hk hq
  unfold bigA sig
  positivity

open RH.GravityLaw.KerrTorus in
theorem gff_mul_sig (M a r θ : ℝ) (hS : r ^ 2 + a ^ 2 * cos θ ^ 2 ≠ 0) :
    gff M a r (cos θ) * (r ^ 2 + a ^ 2 * cos θ ^ 2) = (1 - cos θ ^ 2) * bigA M a r θ := by
  have h : a ^ 2 * (2 * M * r) * (1 - cos θ ^ 2) / (r ^ 2 + a ^ 2 * cos θ ^ 2) * (r ^ 2 + a ^ 2 * cos θ ^ 2) =
      a ^ 2 * (2 * M * r) * (1 - cos θ ^ 2) := div_mul_cancel₀ _ hS
  unfold gff bigA sig
  rw [Real.sin_sq]
  linear_combination (1 - cos θ ^ 2) * h

open RH.GravityLaw.KerrTorus in
/-- **`Q` is the first coordinate of the shape of the torus.** -/
theorem kerrQ_eq_torusX (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hq : q ∈ wedge k) :
    kerrQ M a k q = torusX M a (rK M k q) (thK k q) := by
  have hS := (sig_pos a hM hk hq).ne'
  have hA := (bigA_pos a hM hk hq).ne'
  have hF := (gff_pos a hM hk hq).ne'
  have hg := gff_mul_sig M a (rK M k q) (thK k q) hS
  have hc : cK k q = cos (thK k q) := rfl
  rw [hc] at hS hF
  unfold kerrQ torusX drag
  rw [hc, div_eq_iff hF, eq_comm, neg_mul, neg_eq_iff_eq_neg, div_mul_eq_mul_div, div_eq_iff hA]
  unfold gtf
  rw [neg_div, neg_neg, div_mul_eq_mul_div, eq_div_iff hS]
  linear_combination (2 * M * rK M k q * a) * hg

open RH.GravityLaw.KerrTorus RH.HeckeHoles in
/-- **`e^(−P)` is the second coordinate of the shape of the torus.** -/
theorem kerrP_eq_torusY (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ wedge k) :
    kerrP M a k q = -log (torusY M a (rK M k q) (thK k q)) := by
  obtain ⟨-, -, hsu, -, hst, hR, -⟩ := trig hk hq
  have hS := sig_pos a hM hk hq
  have hA := bigA_pos a hM hk hq
  have hF := gff_pos a hM hk hq
  have hg := gff_mul_sig M a (rK M k q) (thK k q) hS.ne'
  have hc : cK k q = cos (thK k q) := rfl
  have hD : -kerrDelta M a (rK M k q) = (k * sin (uK k q)) ^ 2 := by
    unfold kerrDelta
    linear_combination -hDelta hkM q
  have hY : torusY M a (rK M k q) (thK k q) = exp (-q 0) / gff M a (rK M k q) (cK k q) := by
    unfold torusY sig
    rw [hD, Real.sqrt_sq (mul_pos hk hsu).le, hR, hc, div_eq_div_iff (mul_pos hA hst).ne' (hc ▸ hF).ne']
    have h1 : 1 - cos (thK k q) ^ 2 = sin (thK k q) ^ 2 := by linear_combination -sin_sq_add_cos_sq (thK k q)
    rw [h1] at hg
    linear_combination (k * sin (uK k q)) * hg
  unfold kerrP
  rw [hY, Real.log_div (exp_pos _).ne' hF.ne', Real.log_exp]
  ring

/-- **The chart covers the part of the interior where the area of the torus is a time**: every `(u, θ)` with
`0 < u < θ < π − u`, that is `r = M + k cos u` in `(M, M + k)` and `|cos θ| < (r − M)/k`. -/
theorem chart_covers (M : ℝ) (hk : 0 < k) {u θ : ℝ} (hu : 0 < u) (huθ : u < θ) (hθ : θ < π - u) :
    ∃ q ∈ wedge k, uK k q = u ∧ thK k q = θ ∧ rK M k q = M + k * cos u ∧ cK k q = cos θ ∧
      exp (-q 0) = k * sin u * sin θ := by
  have hsu : 0 < sin u := sin_pos_of_pos_of_lt_pi hu (by linarith)
  have hst : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hR : 0 < k * sin u * sin θ := mul_pos (mul_pos hk hsu) hst
  let q : Coord 2 := ![-log (k * sin u * sin θ), k * cos u * cos θ]
  have hexp : exp (-q 0) = k * sin u * sin θ := by
    show exp (-(-log (k * sin u * sin θ))) = _
    rw [neg_neg, exp_log hR]
  have e1 : q 1 + exp (-q 0) = k * cos (θ - u) := by
    rw [hexp, cos_sub]
    show k * cos u * cos θ + k * sin u * sin θ = _
    ring
  have e2 : q 1 - exp (-q 0) = k * cos (θ + u) := by
    rw [hexp, cos_add]
    show k * cos u * cos θ - k * sin u * sin θ = _
    ring
  have c1 : cos (θ - u) < 1 := by
    have := cos_lt_cos_of_nonneg_of_le_pi (le_refl (0 : ℝ)) (by linarith : θ - u ≤ π) (by linarith : (0 : ℝ) < θ - u)
    rwa [cos_zero] at this
  have c2 : -1 < cos (θ + u) := by
    have := cos_lt_cos_of_nonneg_of_le_pi (by linarith : (0 : ℝ) ≤ θ + u) (le_refl π) (by linarith : θ + u < π)
    rwa [cos_pi] at this
  have hA : Af k q = cos (θ - u) := by
    unfold Af
    rw [e1, mul_div_cancel_left₀ _ hk.ne']
  have hB : Bf k q = cos (θ + u) := by
    unfold Bf
    rw [e2, mul_div_cancel_left₀ _ hk.ne']
  have hal : al k q = θ - u := by
    unfold al
    rw [hA, arccos_cos (by linarith) (by linarith)]
  have hbe : be k q = θ + u := by
    unfold be
    rw [hB, arccos_cos (by linarith) (by linarith)]
  have hu' : uK k q = u := by
    unfold uK
    rw [hal, hbe]
    ring
  have ht' : thK k q = θ := by
    unfold thK
    rw [hal, hbe]
    ring
  refine ⟨q, ⟨?_, ?_⟩, hu', ht', ?_, ?_, hexp⟩
  · rw [e2]
    nlinarith
  · rw [e1]
    nlinarith
  · unfold rK
    rw [hu']
  · unfold cK
    rw [ht']

/-! ## 9. The covers act on the hole -/

open RH.GravityLaw.HoleLattice in
/-- **Every cover of the hole solves the field equations.** For any shift `α` of `P`, translation `β` of `Q` and shift `c` of
the area time, the cover `coverP`, `coverQ` of the hole's fields solves the two Gowdy field equations on the stretched wedge. -/
theorem kerr_cover_fieldEquations (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (α β c : ℝ) :
    FieldEquations (coverP (kerrP M a k) α c) (coverQ (kerrQ M a k) α β c) (zoom c ⁻¹' wedge k) := by
  intro r hr
  have hq : zoom c r ∈ wedge k := hr
  obtain ⟨h1, h2⟩ := (kerr_interior_fieldEquations (a := a) hM hk hkM).1 _ hq
  have hP : ContDiffAt ℝ 2 (kerrP M a k) (zoom c r) := contDiffAt_kerrP a hM hk hq
  have hQ : ContDiffAt ℝ 2 (kerrQ M a k) (zoom c r) := contDiffAt_kerrQ a hM hk hq
  exact ⟨by rw [waveP_cover α β hP hQ, h1], by rw [waveQ_cover α β hP hQ, h2, mul_zero]⟩

end RH.GravityLaw.KerrInterior
