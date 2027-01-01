import Vendor.Whole.Jan01.TurningLambda.Hole
import Vendor.Whole.Dec24.GravityLaw.Horizon.Generator

/-!
# How fast a horizon turns, how warm it is, and how large

**In plain words.** Three things read off the metric at a horizon `r₀`, a zero of `Q`. The same for the hole's horizons and for the edge of the universe.

* **`omega_unique`**: the one turning field `∂_t + w ∂_φ` without length there has `w = a/(r₀² + a²)`.
* **`surface_gravity`**: its surface gravity is `Q′(r₀)/(2(r₀² + a²))`, the same at every angle. The quantity is the tree's `RH.GravityLaw.Horizon.radialKappaSq`; the limit is from both sides. Over `2π` it is the temperature.
* **`no_tip`**: the sphere closes at the pole without a tip only if `φ` comes back after `2π/(1 + k a²)`, not `2π`. **`area_eq`**: with that period the area of a horizon is `4π(r₀² + a²)/(1 + k a²)`, four times `quarterArea`.

**What it teaches.** The place where spin and `Λ` meet is the axis: the angle is short or long by `1 + k a²`. Every factor of that kind in the laws of the hole comes from there.

**Triviality check.** One small limit, `cone_limit`, is used twice: a horizon in the radius and the axis in the angle are the same kind of place. No field is quantised.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TurningLambda

open RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.KerrVacuum RH.GravityLaw.Horizon Matrix Filter
open scoped Topology

/-- **Two functions with a zero in the same place**: `p f′²/(4 s f) → p′ f′/(4 s)`. -/
theorem cone_limit {f p s : ℝ → ℝ} {x f' p' : ℝ} (hf : HasDerivAt f f' x) (hp : HasDerivAt p p' x) (f0 : f x = 0) (p0 : p x = 0) (h0 : f' ≠ 0) (cf : ContinuousAt (deriv f) x) (cs : ContinuousAt s x) (s0 : s x ≠ 0) :
    Tendsto (fun y => p y / s y * deriv f y ^ 2 / (4 * f y)) (𝓝[≠] x) (𝓝 (p' * f' / (4 * s x))) := by
  have h1 := (hp.tendsto_slope.div hf.tendsto_slope h0).mul (((cf.tendsto.mono_left nhdsWithin_le_nhds).pow 2).div ((cs.tendsto.mono_left nhdsWithin_le_nhds).const_mul 4) (mul_ne_zero four_ne_zero s0))
  rw [hf.deriv] at h1
  have e : p' / f' * (f' ^ 2 / (4 * s x)) = p' * f' / (4 * s x) := by field_simp
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy : y - x ≠ 0 := sub_ne_zero.2 hy
  simp only [Pi.div_apply, slope_def_field, f0, p0, sub_zero]
  rw [div_div_div_cancel_right₀ hy]
  rw [div_mul_div_comm, div_mul_eq_mul_div, div_div]
  congr 1; ring

variable {a : ℝ} {Q P : ℝ → ℝ} {q : Coord 4}

/-- The inverse of the turning metric. -/
def turnInv (a : ℝ) (Q P : ℝ → ℝ) (q : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(a ^ 2 * (1 - q 2 ^ 2) ^ 2 / P (q 2) - (q 1 ^ 2 + a ^ 2) ^ 2 / Q (q 1)) / Sg a q, 0, 0, a * ((1 - q 2 ^ 2) / P (q 2) - (q 1 ^ 2 + a ^ 2) / Q (q 1)) / Sg a q;
     0, Q (q 1) / Sg a q, 0, 0;
     0, 0, P (q 2) / Sg a q, 0;
     a * ((1 - q 2 ^ 2) / P (q 2) - (q 1 ^ 2 + a ^ 2) / Q (q 1)) / Sg a q, 0, 0, (1 / P (q 2) - a ^ 2 / Q (q 1)) / Sg a q]

theorem inverse_turn (hq : q ∈ turnDomain a Q P) : inverseMetric (turn a Q P) q = turnInv a Q P q := by
  refine inverseMetric_of_mul_eq_one ?_
  have R := rel hq
  ext x y
  revert x y
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> rw [Matrix.mul_apply] <;> simp only [turn, turnInv] <;> entries <;>
    simp only [Matrix.one_apply_eq, ne_eq, Fin.reduceEq, not_false_eq_true, Matrix.one_apply_ne] <;> lfin R

/-- The length of a turning field. -/
theorem quad_turn (a : ℝ) (Q P : ℝ → ℝ) (q : Coord 4) (w : ℝ) :
    quad (turn a Q P) q (tphi 1 w) = (P (q 2) * (a - (q 1 ^ 2 + a ^ 2) * w) ^ 2 - Q (q 1) * (1 - a * (1 - q 2 ^ 2) * w) ^ 2) / Sg a q := by
  simp only [quad, dotProduct, Matrix.mulVec, turn, tphi]
  entries
  ring

/-- **How fast a horizon turns.** -/
theorem omega_unique (h0 : Q (q 1) = 0) (hS : Sg a q ≠ 0) (hP : P (q 2) ≠ 0) (hX : q 1 ^ 2 + a ^ 2 ≠ 0) (w : ℝ) : quad (turn a Q P) q (tphi 1 w) = 0 ↔ w = a / (q 1 ^ 2 + a ^ 2) := by
  rw [quad_turn, h0, zero_mul, sub_zero, div_eq_zero_iff, mul_eq_zero, pow_eq_zero_iff two_ne_zero, eq_div_iff hX]
  simp only [hP, hS, false_or, or_false]
  constructor <;> intro h <;> linarith

theorem diff_quot {N D : Coord 4 → ℝ} {p : Coord 4} (h1 : DifferentiableAt ℝ N p) (h2 : DifferentiableAt ℝ D p) (h0 : D p ≠ 0) : DifferentiableAt ℝ (fun x => -(N x / D x)) p := by
  simpa only [div_eq_mul_inv] using (h1.fun_mul (h2.fun_inv h0)).fun_neg

/-- **The surface gravity of any horizon**, from the metric and from both sides: `Q′/(2(r₀² + a²))`. -/
theorem surface_gravity {r₀ c : ℝ} (hQ : ContDiffAt ℝ 2 Q r₀) (h0 : Q r₀ = 0) (h1 : deriv Q r₀ ≠ 0) (hr : r₀ ≠ 0) (hP : P c ≠ 0) (dP : DifferentiableAt ℝ P c) (t φ : ℝ) :
    Tendsto (fun r => radialKappaSq (turn a Q P) (tphi 1 (a / (r₀ ^ 2 + a ^ 2))) ![t, r, c, φ]) (𝓝[≠] r₀) (𝓝 ((deriv Q r₀ / (2 * (r₀ ^ 2 + a ^ 2))) ^ 2)) := by
  have hX : r₀ ^ 2 + a ^ 2 ≠ 0 := by positivity
  have hS : r₀ ^ 2 + a ^ 2 * c ^ 2 ≠ 0 := by positivity
  set w := a / (r₀ ^ 2 + a ^ 2) with hw
  have u0 : 1 - a * (1 - c ^ 2) * w = (r₀ ^ 2 + a ^ 2 * c ^ 2) / (r₀ ^ 2 + a ^ 2) := by rw [hw]; field_simp; ring
  have z0 : a - (r₀ ^ 2 + a ^ 2) * w = 0 := by rw [hw]; field_simp; ring
  let f : ℝ → ℝ := fun r => -((P c * (a - (r ^ 2 + a ^ 2) * w) ^ 2 - Q r * (1 - a * (1 - c ^ 2) * w) ^ 2) / (r ^ 2 + a ^ 2 * c ^ 2))
  have cf2 : ContDiffAt ℝ 2 f r₀ := ((((contDiffAt_const).mul ((contDiffAt_const.sub (((contDiffAt_id.pow 2).add contDiffAt_const).mul contDiffAt_const)).pow 2)).sub (hQ.mul contDiffAt_const)).div ((contDiffAt_id.pow 2).add contDiffAt_const) hS).neg
  have dQ := (second hQ).1
  have df : HasDerivAt f (deriv Q r₀ * (r₀ ^ 2 + a ^ 2 * c ^ 2) / (r₀ ^ 2 + a ^ 2) ^ 2) r₀ := by
    have h := ((((((((hasDerivAt_pow 2 r₀).add_const (a ^ 2)).mul_const w).const_sub a).fun_pow 2).const_mul (P c)).fun_sub (dQ.mul_const ((1 - a * (1 - c ^ 2) * w) ^ 2))).fun_div ((hasDerivAt_pow 2 r₀).add_const (a ^ 2 * c ^ 2)) hS).fun_neg
    refine h.congr_deriv ?_
    rw [h0, z0, u0]; field_simp; ring
  have f0 : f r₀ = 0 := by simp only [f]; rw [h0, z0]; simp
  have L := cone_limit (s := fun r => r ^ 2 + a ^ 2 * c ^ 2) df dQ f0 h0 (div_ne_zero (mul_ne_zero h1 hS) (pow_ne_zero 2 hX)) ((second cf2).2.continuousAt) (by fun_prop) hS
  have e : deriv Q r₀ * (deriv Q r₀ * (r₀ ^ 2 + a ^ 2 * c ^ 2) / (r₀ ^ 2 + a ^ 2) ^ 2) / (4 * (r₀ ^ 2 + a ^ 2 * c ^ 2)) = (deriv Q r₀ / (2 * (r₀ ^ 2 + a ^ 2))) ^ 2 := by field_simp; ring
  rw [e] at L
  refine L.congr' ?_
  have n1 : ∀ᶠ r in 𝓝[≠] r₀, Q r ≠ 0 := by simpa [h0] using dQ.eventually_ne h1 (c := 0)
  have n2 : ∀ᶠ r in 𝓝[≠] r₀, ContDiffAt ℝ 2 Q r := nhdsWithin_le_nhds (hQ.eventually (by simp))
  have n3 : ∀ᶠ r in 𝓝[≠] r₀, r ≠ 0 := nhdsWithin_le_nhds (isOpen_ne.mem_nhds hr)
  filter_upwards [n1, n2, n3] with r m1 m2 m3
  have hSr : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0 := by positivity
  have hdom : (![t, r, c, φ] : Coord 4) ∈ turnDomain a Q P := ⟨hSr, m1, hP⟩
  have hi : inverseMetric (turn a Q P) ![t, r, c, φ] 1 1 = Q r / (r ^ 2 + a ^ 2 * c ^ 2) := by rw [inverse_turn hdom]; rfl
  have hn : ∀ x : Coord 4, -quad (turn a Q P) x (tphi 1 w) = -((P (x 2) * (a - (x 1 ^ 2 + a ^ 2) * w) ^ 2 - Q (x 1) * (1 - a * (1 - x 2 ^ 2) * w) ^ 2) / (x 1 ^ 2 + a ^ 2 * x 2 ^ 2)) := fun x => by rw [quad_turn]; rfl
  have hd : DifferentiableAt ℝ (fun x : Coord 4 => -quad (turn a Q P) x (tphi 1 w)) ![t, r, c, φ] := by
    simp only [hn]
    have d1 : DifferentiableAt ℝ (fun x : Coord 4 => x 1) ![t, r, c, φ] := differentiableAt_apply 1 _
    have d2 : DifferentiableAt ℝ (fun x : Coord 4 => x 2) ![t, r, c, φ] := differentiableAt_apply 2 _
    have dq : DifferentiableAt ℝ (fun x : Coord 4 => Q (x 1)) ![t, r, c, φ] := DifferentiableAt.comp (g := Q) (f := fun x : Coord 4 => x 1) _ (m2.differentiableAt (by norm_num)) d1
    have dp : DifferentiableAt ℝ (fun x : Coord 4 => P (x 2)) ![t, r, c, φ] := DifferentiableAt.comp (g := P) (f := fun x : Coord 4 => x 2) _ dP d2
    have dd : DifferentiableAt ℝ (fun x : Coord 4 => x 1 ^ 2 + a ^ 2 * x 2 ^ 2) ![t, r, c, φ] := by fun_prop
    have du : DifferentiableAt ℝ (fun x : Coord 4 => (a - (x 1 ^ 2 + a ^ 2) * w) ^ 2) ![t, r, c, φ] := by fun_prop
    have dv : DifferentiableAt ℝ (fun x : Coord 4 => (1 - a * (1 - x 2 ^ 2) * w) ^ 2) ![t, r, c, φ] := by fun_prop
    have hSr' : (fun x : Coord 4 => x 1 ^ 2 + a ^ 2 * x 2 ^ 2) ![t, r, c, φ] ≠ 0 := hSr
    exact diff_quot (N := fun x : Coord 4 => P (x 2) * (a - (x 1 ^ 2 + a ^ 2) * w) ^ 2 - Q (x 1) * (1 - a * (1 - x 2 ^ 2) * w) ^ 2) (D := fun x : Coord 4 => x 1 ^ 2 + a ^ 2 * x 2 ^ 2) ((dp.fun_mul du).fun_sub (dq.fun_mul dv)) dd hSr'
  have hp : coordPartial 1 (fun x : Coord 4 => -quad (turn a Q P) x (tphi 1 w)) ![t, r, c, φ] = deriv f r := by
    rw [coordPartial_eq_deriv hd]
    have : (fun s => -quad (turn a Q P) (Function.update ![t, r, c, φ] 1 s) (tphi 1 w)) = f := by funext s; rw [hn]; simp [f]
    rw [this]; rfl
  rw [radialKappaSq, hp, hi, hn]
  rfl

/-- The surface gravity of a horizon of the turning hole with `Λ`. -/
theorem surface_gravity_hole {M k r₀ c : ℝ} (hk : 0 < 1 + k * a ^ 2) (h0 : QL M a k r₀ = 0) (h1 : deriv (QL M a k) r₀ ≠ 0) (hr : r₀ ≠ 0) (c1 : -1 < c) (c2 : c < 1) (t φ : ℝ) :
    Tendsto (fun r => radialKappaSq (turning M a k) (tphi 1 (a / (r₀ ^ 2 + a ^ 2))) ![t, r, c, φ]) (𝓝[≠] r₀) (𝓝 ((deriv (QL M a k) r₀ / (2 * (r₀ ^ 2 + a ^ 2))) ^ 2)) :=
  surface_gravity (smooth_QL M a k).contDiffAt h0 h1 hr (PL_pos hk c1 c2).ne' (hasDerivAt_PL a k c).differentiableAt t φ

/-! ## The axis and the area -/

/-- **The pole closes without a tip only if `φ` has the period `2π/(1 + k a²)`**: near the axis the circle of `φ` grows `1 + k a²` times as fast as the way to it. -/
theorem no_tip {M k r : ℝ} (hk : 1 + k * a ^ 2 ≠ 0) (hr : r ≠ 0) (hQ : QL M a k r ≠ 0) (t φ : ℝ) :
    Tendsto (fun c => inverseMetric (turning M a k) ![t, r, c, φ] 2 2 * deriv (fun s => turning M a k ![t, r, s, φ] 3 3) c ^ 2 / (4 * turning M a k ![t, r, c, φ] 3 3)) (𝓝[≠] 1) (𝓝 ((1 + k * a ^ 2) ^ 2)) := by
  have hX : r ^ 2 + a ^ 2 ≠ 0 := by positivity
  let f : ℝ → ℝ := fun c => ((r ^ 2 + a ^ 2) ^ 2 * PL a k c - a ^ 2 * (1 - c ^ 2) ^ 2 * QL M a k r) / (r ^ 2 + a ^ 2 * c ^ 2)
  have hS1 : r ^ 2 + a ^ 2 * (1 : ℝ) ^ 2 ≠ 0 := by simpa using hX
  have dP : HasDerivAt (PL a k) (-(2 * (1 + k * a ^ 2))) 1 := (hasDerivAt_PL a k 1).congr_deriv (by ring)
  have P1 : PL a k 1 = 0 := by simp [PL]
  have df : HasDerivAt f (-(2 * (1 + k * a ^ 2)) * (r ^ 2 + a ^ 2)) 1 := by
    have h := (((dP.const_mul ((r ^ 2 + a ^ 2) ^ 2)).fun_sub ((((hasDerivAt_pow 2 (1 : ℝ)).const_sub 1).fun_pow 2).const_mul (a ^ 2) |>.mul_const (QL M a k r))).fun_div (((hasDerivAt_pow 2 (1 : ℝ)).const_mul (a ^ 2)).const_add (r ^ 2)) hS1)
    refine h.congr_deriv ?_
    rw [P1]
    simp only [one_pow, mul_one, sub_self] at hS1 ⊢
    field_simp; ring
  have f0 : f 1 = 0 := by simp [f, P1]
  have cf2 : ContDiffAt ℝ 2 f 1 := by
    refine ContDiffAt.div ?_ (by fun_prop) hS1
    have := (smooth_PL a k (n := 2)).contDiffAt (x := 1)
    fun_prop
  have L := cone_limit (s := fun c => r ^ 2 + a ^ 2 * c ^ 2) df dP f0 P1 (mul_ne_zero (neg_ne_zero.2 (mul_ne_zero two_ne_zero hk)) hX) ((second cf2).2.continuousAt) (by fun_prop) hS1
  have e : -(2 * (1 + k * a ^ 2)) * (-(2 * (1 + k * a ^ 2)) * (r ^ 2 + a ^ 2)) / (4 * (r ^ 2 + a ^ 2 * (1 : ℝ) ^ 2)) = (1 + k * a ^ 2) ^ 2 := by rw [one_pow, mul_one]; field_simp; ring
  rw [e] at L
  refine L.congr' ?_
  have n1 : ∀ᶠ c in 𝓝[≠] (1 : ℝ), PL a k c ≠ 0 := by simpa [P1] using dP.eventually_ne (c := 0) (neg_ne_zero.2 (mul_ne_zero two_ne_zero hk))
  filter_upwards [n1] with c m1
  have hdom : (![t, r, c, φ] : Coord 4) ∈ holeDomain M a k := ⟨by show r ^ 2 + a ^ 2 * c ^ 2 ≠ 0; positivity, hQ, m1⟩
  have hi : inverseMetric (turning M a k) ![t, r, c, φ] 2 2 = PL a k c / (r ^ 2 + a ^ 2 * c ^ 2) := by rw [turning, inverse_turn hdom]; rfl
  rw [hi]; rfl

/-- On a horizon the element of area is the same at every angle. -/
theorem area_element {M k : ℝ} (h0 : QL M a k (q 1) = 0) (hS : Sg a q ≠ 0) (hP : PL a k (q 2) ≠ 0) : turning M a k q 2 2 * turning M a k q 3 3 = (q 1 ^ 2 + a ^ 2) ^ 2 := by
  show Sg a q / PL a k (q 2) * (((q 1 ^ 2 + a ^ 2) ^ 2 * PL a k (q 2) - a ^ 2 * (1 - q 2 ^ 2) ^ 2 * QL M a k (q 1)) / Sg a q) = _
  rw [h0]; field_simp; ring

/-- **The area of a horizon** is `4π(r₀² + a²)/(1 + k a²)`, with the period of `no_tip`. -/
theorem area_eq {M k r₀ : ℝ} (hk : 0 < 1 + k * a ^ 2) (h0 : QL M a k r₀ = 0) (hr : r₀ ≠ 0) (t : ℝ) :
    ∫ φ in (0 : ℝ)..2 * Real.pi / (1 + k * a ^ 2), ∫ c in (-1 : ℝ)..1, √(turning M a k ![t, r₀, c, φ] 2 2 * turning M a k ![t, r₀, c, φ] 3 3) = 4 * (Real.pi * (r₀ ^ 2 + a ^ 2) / (1 + k * a ^ 2)) := by
  have inner : ∀ φ : ℝ, ∫ c in (-1 : ℝ)..1, √(turning M a k ![t, r₀, c, φ] 2 2 * turning M a k ![t, r₀, c, φ] 3 3) = 2 * (r₀ ^ 2 + a ^ 2) := fun φ => by
    have e : ∫ c in (-1 : ℝ)..1, √(turning M a k ![t, r₀, c, φ] 2 2 * turning M a k ![t, r₀, c, φ] 3 3) = ∫ _c in (-1 : ℝ)..1, (r₀ ^ 2 + a ^ 2) := by
      refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun c hc => ?_
      have hq : Sg a ![t, r₀, c, φ] ≠ 0 := by show r₀ ^ 2 + a ^ 2 * c ^ 2 ≠ 0; positivity
      show √(_) = _
      rw [area_element (q := ![t, r₀, c, φ]) h0 hq (PL_pos hk hc.1 hc.2).ne']
      exact Real.sqrt_sq (by positivity)
    rw [e, intervalIntegral.integral_const, smul_eq_mul]; ring
  simp only [inner]
  rw [intervalIntegral.integral_const, smul_eq_mul]; ring

end RH.TurningLambda
