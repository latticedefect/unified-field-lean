import Vendor.Whole.Dec24.GravityLaw.CoverSum
import Vendor.Whole.Dec23.QueensKerr.ErgoMetric
import Vendor.Whole.Nov07.KerrComplexTime
import Vendor.Whole.Nov16.TouchStep

/-!
# The symmetry torus of the Kerr hole: between its horizons the hole is a universe, and its end is a cover of its beginning

The Kerr metric has two commuting symmetries, `∂_t` and `∂_φ`; their orbits are the hole's symmetry torus. With
`Σ = r² + a² cos² θ`, `Δ = r² − 2Mr + a²`, `A = Σ(r² + a²) + 2Mra² sin² θ` and the frame dragging `ω = 2Mra/A`:

* **`kerr_killing_form`**: on the symmetry torus the Kerr metric is `(A sin² θ/Σ)(dφ − ω dt)² − (ΣΔ/A) dt²`, from the metric of
  `RH.QueensKerr.kerr`.
* **`kerr_interior_torus`**: between the horizons (`Δ < 0`) the torus is spacelike, and the metric on it is
  `(area/y)((dφ + x dt)² + y² dt²)` with area `√(−Δ) sin θ`, `x = −ω` and `y = Σ√(−Δ)/(A sin θ) > 0`: the form of a torus of shape
  `x + i y` in the half-plane.
* **`kerr_interior_quad_gowdy`**: that is the torus part of the Gowdy metric of `RH.GravityLaw.Gowdy` with clock `e^(−τ) = area`,
  `P = −log y`, `Q = x`: between its horizons the hole's symmetry torus is the symmetry torus of a Gowdy universe, with the same
  shape (`kerrShape_eq_gowdyPt`).
* **`drag_at_horizon`**, `drag_rp`, `drag_rm`, `torusY_at_horizon`: at a horizon the area and `y` vanish and `x` is the same at every
  latitude: `−Ω₊` at the outer horizon, `−Ω₋` at the inner (`RH.KerrComplexTime.omp`, `omm`). The torus degenerates to a point of
  the boundary of the half-plane.
* **`omm_eq_ratio_mul_omp`**: `Ω₋ = (r₊/r₋) Ω₊`. **`inner_horizon_cover_rung`**, **`inner_horizon_cover`**: for the hole of rung `D`
  the factor is `D − 1 = e^(2·touch D)`, and for the hole of the prime `p` it is `p`: the boundary point of the inner horizon is `p`
  times that of the outer, the image under the cover `z ↦ p z` of `RH.GravityLaw.HoleLattice.cover_hecke`, two touches away.

On the proof path: the Hecke cover and the touch of the lattice of holes are read on the hole's own metric. What is not here: the
field equations of the hole's interior in the Gowdy module's form (its `(r, θ)` part is not in that module's chart), so the theorems
about covers of Gowdy solutions are not applied to the hole as a solution.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrTorus

open Real RH.QueensKerr RH.HeckeHoles RH.KerrComplexTime RH.TouchStep RH.GravityLaw RH.GravityLaw.Gowdy RH.GravityLaw.Root
  UpperHalfPlane

/-! ## 1. The metric on the symmetry torus -/

/-- `Σ = r² + a² cos² θ`. -/
def sig (a r θ : ℝ) : ℝ := r ^ 2 + a ^ 2 * cos θ ^ 2

/-- `A = Σ (r² + a²) + 2 M r a² sin² θ`. -/
def bigA (M a r θ : ℝ) : ℝ := sig a r θ * (r ^ 2 + a ^ 2) + 2 * M * r * a ^ 2 * sin θ ^ 2

/-- The frame dragging `ω = 2 M r a / A`. -/
def drag (M a r θ : ℝ) : ℝ := 2 * M * r * a / bigA M a r θ

theorem bigA_eq (M a r θ : ℝ) : bigA M a r θ = (r ^ 2 + a ^ 2) ^ 2 - kerrDelta M a r * a ^ 2 * sin θ ^ 2 := by
  unfold bigA sig kerrDelta
  rw [Real.cos_sq' θ]
  ring

/-- **The Kerr metric on the symmetry torus**: `(A sin² θ/Σ)(dφ − ω dt)² − (ΣΔ/A) dt²`. -/
theorem kerr_killing_form {M a r θ : ℝ} (hS : sig a r θ ≠ 0) (hA : bigA M a r θ ≠ 0) (dt dφ : ℝ) :
    kerr M a r θ dt 0 0 dφ =
      bigA M a r θ * sin θ ^ 2 / sig a r θ * (dφ - drag M a r θ * dt) ^ 2 -
        sig a r θ * kerrDelta M a r / bigA M a r θ * dt ^ 2 := by
  have hS' : r ^ 2 + a ^ 2 * cos θ ^ 2 ≠ 0 := hS
  have hA' : (r ^ 2 + a ^ 2 * cos θ ^ 2) * (r ^ 2 + a ^ 2) + 2 * M * r * a ^ 2 * sin θ ^ 2 ≠ 0 := hA
  have hc : cos θ ^ 2 = 1 - sin θ ^ 2 := Real.cos_sq' θ
  unfold kerr drag bigA sig kerrDelta
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
  field_simp
  rw [hc]
  ring

/-! ## 2. Between the horizons -/

/-- The area of the symmetry torus between the horizons, `√(−Δ) sin θ`. -/
def torusArea (M a r θ : ℝ) : ℝ := √(-kerrDelta M a r) * sin θ

/-- The real part of the shape of the symmetry torus, `−ω`. -/
def torusX (M a r θ : ℝ) : ℝ := -drag M a r θ

/-- The imaginary part of the shape of the symmetry torus between the horizons, `Σ√(−Δ)/(A sin θ)`. -/
def torusY (M a r θ : ℝ) : ℝ := sig a r θ * √(-kerrDelta M a r) / (bigA M a r θ * sin θ)

variable {M a r θ : ℝ}

theorem torusArea_pos (hΔ : kerrDelta M a r < 0) (hs : 0 < sin θ) : 0 < torusArea M a r θ :=
  mul_pos (Real.sqrt_pos.2 (by linarith)) hs

theorem torusY_pos (hΔ : kerrDelta M a r < 0) (hs : 0 < sin θ) (hS : 0 < sig a r θ) (hA : 0 < bigA M a r θ) :
    0 < torusY M a r θ :=
  div_pos (mul_pos hS (Real.sqrt_pos.2 (by linarith))) (mul_pos hA hs)

/-- **Between the horizons the symmetry torus is spacelike, of shape `x + i y`**: the Kerr metric on it is
`(area/y)((dφ + x dt)² + y² dt²)`. -/
theorem kerr_interior_torus (hΔ : kerrDelta M a r < 0) (hs : 0 < sin θ) (hS : 0 < sig a r θ) (hA : 0 < bigA M a r θ)
    (dt dφ : ℝ) :
    kerr M a r θ dt 0 0 dφ =
      torusArea M a r θ / torusY M a r θ * ((dφ + torusX M a r θ * dt) ^ 2 + torusY M a r θ ^ 2 * dt ^ 2) := by
  have hq : √(-kerrDelta M a r) ^ 2 = -kerrDelta M a r := Real.sq_sqrt (by linarith)
  have hq0 : 0 < √(-kerrDelta M a r) := Real.sqrt_pos.2 (by linarith)
  have hY := (torusY_pos hΔ hs hS hA).ne'
  have e1 : torusArea M a r θ / torusY M a r θ = bigA M a r θ * sin θ ^ 2 / sig a r θ := by
    unfold torusArea torusY
    field_simp
  have e2 : torusArea M a r θ * torusY M a r θ = sig a r θ * √(-kerrDelta M a r) ^ 2 / bigA M a r θ := by
    unfold torusArea torusY
    field_simp
  have expand : torusArea M a r θ / torusY M a r θ * ((dφ + torusX M a r θ * dt) ^ 2 + torusY M a r θ ^ 2 * dt ^ 2) =
      torusArea M a r θ / torusY M a r θ * (dφ + torusX M a r θ * dt) ^ 2 +
        torusArea M a r θ * torusY M a r θ * dt ^ 2 := by
    field_simp
  rw [kerr_killing_form hS.ne' hA.ne', expand, e1, e2, hq]
  unfold torusX
  ring

/-- The same, in the Gowdy metric's letters: clock `e^(−τ) = area`, `P = −log y`, `Q = x`. -/
theorem kerr_interior_gowdy_form (hΔ : kerrDelta M a r < 0) (hs : 0 < sin θ) (hS : 0 < sig a r θ) (hA : 0 < bigA M a r θ)
    (dt dφ : ℝ) :
    kerr M a r θ dt 0 0 dφ =
      Real.exp (-(-Real.log (torusArea M a r θ))) *
        (Real.exp (-Real.log (torusY M a r θ)) * (dφ + torusX M a r θ * dt) ^ 2 +
          Real.exp (-(-Real.log (torusY M a r θ))) * dt ^ 2) := by
  have hY := torusY_pos hΔ hs hS hA
  rw [kerr_interior_torus hΔ hs hS hA, neg_neg, neg_neg, Real.exp_log (torusArea_pos hΔ hs), Real.exp_neg, Real.exp_log hY]
  field_simp

/-- **Between its horizons the hole's symmetry torus is the symmetry torus of a Gowdy universe**: the Gowdy metric with clock
`e^(−τ)` the torus's area and the constant fields `P = −log y`, `Q = x`, on the torus directions `(φ, t)`, is the Kerr metric on
`(dt, dφ)`. -/
theorem kerr_interior_quad_gowdy (hΔ : kerrDelta M a r < 0) (hs : 0 < sin θ) (hS : 0 < sig a r θ) (hA : 0 < bigA M a r θ)
    (lam : Coord 2 → ℝ) (p : Coord 4) (hp : p 0 = -Real.log (torusArea M a r θ)) (dt dφ : ℝ) :
    quad (gowdy (fun _ => -Real.log (torusY M a r θ)) (fun _ => torusX M a r θ) lam) p ![0, 0, dφ, dt] =
      kerr M a r θ dt 0 0 dφ := by
  rw [quad_gowdy, kerr_interior_gowdy_form hΔ hs hS hA, hp]
  simp only [show (![0, 0, dφ, dt] : Coord 4) 0 = 0 from rfl, show (![0, 0, dφ, dt] : Coord 4) 1 = 0 from rfl,
    show (![0, 0, dφ, dt] : Coord 4) 2 = dφ from rfl, show (![0, 0, dφ, dt] : Coord 4) 3 = dt from rfl]
  ring

/-- The shape of the hole's symmetry torus between the horizons is the Gowdy point of those fields. -/
theorem kerrShape_eq_gowdyPt (hΔ : kerrDelta M a r < 0) (hs : 0 < sin θ) (hS : 0 < sig a r θ) (hA : 0 < bigA M a r θ)
    (q : Coord 2) :
    ((gowdyPt (fun _ => -Real.log (torusY M a r θ)) (fun _ => torusX M a r θ) q : ℍ) : ℂ) =
      ⟨torusX M a r θ, torusY M a r θ⟩ := by
  apply Complex.ext
  · rfl
  · show Real.exp (-(-Real.log (torusY M a r θ))) = torusY M a r θ
    rw [neg_neg, Real.exp_log (torusY_pos hΔ hs hS hA)]

/-! ## 3. At the horizons -/

/-- **At a horizon the frame dragging is the same at every latitude**: `ω = a/(r² + a²)`. -/
theorem drag_at_horizon (h : kerrDelta M a r = 0) (hr : r ^ 2 + a ^ 2 ≠ 0) (θ : ℝ) : drag M a r θ = a / (r ^ 2 + a ^ 2) := by
  have e : 2 * M * r = r ^ 2 + a ^ 2 := by
    unfold kerrDelta at h
    linarith
  rw [drag, bigA_eq, h, e, zero_mul, zero_mul, sub_zero]
  field_simp

/-- At a horizon the imaginary part of the shape vanishes: the torus degenerates. -/
theorem torusY_at_horizon (h : kerrDelta M a r = 0) (θ : ℝ) : torusY M a r θ = 0 := by
  simp [torusY, h]

/-- At a horizon the area of the torus vanishes. -/
theorem torusArea_at_horizon (h : kerrDelta M a r = 0) (θ : ℝ) : torusArea M a r θ = 0 := by
  simp [torusArea, h]

theorem kerrDelta_rp (h : a ≤ M) (ha : 0 ≤ a) : kerrDelta M a (rp M a) = 0 := by
  unfold kerrDelta
  linarith [rp_sq_add h ha]

theorem kerrDelta_rm (h : a ≤ M) (ha : 0 ≤ a) : kerrDelta M a (rm M a) = 0 := by
  unfold kerrDelta
  linarith [rm_sq_add h ha]

/-- At the outer horizon the frame dragging is `Ω₊`. -/
theorem drag_rp (h : a < M) (ha : 0 < a) (θ : ℝ) : drag M a (rp M a) θ = omp M a :=
  drag_at_horizon (kerrDelta_rp h.le ha.le) (by positivity) θ

/-- At the inner horizon the frame dragging is `Ω₋`. -/
theorem drag_rm (h : a < M) (ha : 0 < a) (θ : ℝ) : drag M a (rm M a) θ = omm M a :=
  drag_at_horizon (kerrDelta_rm h.le ha.le) (by positivity) θ

/-! ## 4. The inner horizon is a cover of the outer -/

/-- **`Ω₋ = (r₊/r₋) Ω₊`.** -/
theorem omm_eq_ratio_mul_omp (h : a < M) (ha : 0 < a) : omm M a = rp M a / rm M a * omp M a := by
  have hM : 0 < M := lt_trans ha h
  have hrm := rm_pos h ha
  have hrp : 0 < rp M a := lt_trans hrm (rp_gt_rm h ha)
  unfold omm omp
  rw [rp_sq_add h.le ha.le, rm_sq_add h.le ha.le]
  field_simp

theorem rung_lt {D : ℝ} (hD : 2 < D) : √(D - 1) / 2 < D / 4 := by
  have hs : √(D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  nlinarith [sq_nonneg (√(D - 1) - 2), Real.sqrt_nonneg (D - 1)]

/-- For the hole of rung `D` the ratio of the horizons is `D − 1`. -/
theorem rung_ratio {D : ℝ} (hD : 2 < D) : rp (D / 4) (√(D - 1) / 2) / rm (D / 4) (√(D - 1) / 2) = D - 1 := by
  have hs : √(D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  have ha : 0 < √(D - 1) / 2 := by
    have := Real.sqrt_pos.2 (show (0 : ℝ) < D - 1 by linarith)
    linarith
  have hm := (foldKerr_horizons hD).2
  have hprod := rp_mul_rm (rung_lt hD).le ha.le
  rw [hm] at hprod ⊢
  have hrp : rp (D / 4) (√(D - 1) / 2) = (D - 1) / 2 := by
    have : rp (D / 4) (√(D - 1) / 2) * (1 / 2) = (D - 1) / 4 := by rw [hprod, div_pow, hs]; norm_num
    linarith
  rw [hrp]
  field_simp

/-- **The inner horizon of the hole of rung `D` is `D − 1` times the outer**, in the boundary point of the torus's shape:
`Ω₋ = (D − 1) Ω₊ = e^(2·touch D) Ω₊`. -/
theorem inner_horizon_cover_rung {D : ℝ} (hD : 2 < D) :
    omm (D / 4) (√(D - 1) / 2) = (D - 1) * omp (D / 4) (√(D - 1) / 2) ∧
      omm (D / 4) (√(D - 1) / 2) = Real.exp (2 * touch D) * omp (D / 4) (√(D - 1) / 2) := by
  have ha : 0 < √(D - 1) / 2 := by
    have := Real.sqrt_pos.2 (show (0 : ℝ) < D - 1 by linarith)
    linarith
  have h1 : omm (D / 4) (√(D - 1) / 2) = (D - 1) * omp (D / 4) (√(D - 1) / 2) := by
    rw [omm_eq_ratio_mul_omp (rung_lt hD) ha, rung_ratio hD]
  refine ⟨h1, ?_⟩
  rw [h1, touch_eq hD, show 2 * (Real.log (D - 1) / 2) = Real.log (D - 1) by ring, Real.exp_log (by linarith)]

/-- **The inner horizon of the hole of the prime `p` is the cover `z ↦ p z` of the outer**: the boundary point `−Ω₋` of the torus's
shape at the inner horizon is `p` times the boundary point `−Ω₊` at the outer. -/
theorem inner_horizon_cover {p : ℝ} (hp : 1 < p) :
    -omm ((p + 1) / 4) (√p / 2) = p * -omp ((p + 1) / 4) (√p / 2) := by
  have h := (inner_horizon_cover_rung (D := p + 1) (by linarith)).1
  rw [add_sub_cancel_right] at h
  rw [h]
  ring

end RH.GravityLaw.KerrTorus
