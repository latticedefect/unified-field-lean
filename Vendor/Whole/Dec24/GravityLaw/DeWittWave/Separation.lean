import Vendor.Whole.Dec24.GravityLaw.DeWittWave.Polar
import Vendor.Whole.Dec18.TurokCmHartnollMp.SelbergHalf
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Separation of the Wheeler–DeWitt equation

* `wdw_product`: on `F(β(s, x, y)) = R(s) ψ(x + iy)` the operator is `−½ s⁻² ((s²R′)′ ψ + R · hypLap ψ)`.
* `separation`: such an `F` solves `wdwOp F = 0` on the nappe exactly when `hypLap ψ = μψ` and `(s²R′)′ = −μR` for one `μ`.
* `radial_solutions`, `radial_solutions_half`: for `μ = s₀(1 − s₀)` the radial solutions are the combinations of `s^(−s₀)` and
  `s^(s₀−1)`, and at `s₀ = ½`, where the two powers coincide, of `s^(−½)` and `s^(−½) log s`.
* `separated_solutions`: every separated solution is one of these.

On the proof path: it carries the Laplace eigenvalue of the table's waves to the exponent of the time variable.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.DeWittWave

open RH.GravityLaw Filter Set
open scoped Topology
open RH.WallLattice (betaVec)
open RH.Paths.Scattering (hypLap)
open RH.BilliardBound (upper isOpen_upper mem_upper)

/-- The radial equation `(s² R′)′ = −μ R` on `s > 0`. -/
def RadialEq (μ : ℂ) (R : ℝ → ℂ) : Prop :=
  ∀ s : ℝ, 0 < s → deriv (fun u : ℝ => (u : ℂ) ^ 2 * deriv R u) s = -μ * R s

/-! ## 1. The operator on a product -/

theorem hypLap_const_mul {G ψ : ℂ → ℂ} {c : ℂ} (h : ∀ z ∈ upper, G z = c * ψ z) {z : ℂ} (hz : z ∈ upper) :
    hypLap G z = c * hypLap ψ z := by
  have hz' : 0 < z.im := hz
  have ex : (fun x : ℝ => deriv (fun x' : ℝ => G (x' + z.im * Complex.I)) x) =
      fun x : ℝ => c * deriv (fun x' : ℝ => ψ (x' + z.im * Complex.I)) x := by
    funext x
    have : (fun x' : ℝ => G (x' + z.im * Complex.I)) = fun x' : ℝ => c * ψ (x' + z.im * Complex.I) :=
      funext fun x' => h _ (mem_upper hz')
    rw [this, deriv_const_mul_field]
  have ey : (fun y : ℝ => deriv (fun y' : ℝ => G (z.re + y' * Complex.I)) y) =ᶠ[𝓝 z.im]
      fun y : ℝ => c * deriv (fun y' : ℝ => ψ (z.re + y' * Complex.I)) y := by
    filter_upwards [lt_mem_nhds hz'] with y hy
    have : (fun y' : ℝ => G (z.re + y' * Complex.I)) =ᶠ[𝓝 y] fun y' : ℝ => c * ψ (z.re + y' * Complex.I) := by
      filter_upwards [lt_mem_nhds hy] with y' hy'
      exact h _ (mem_upper hy')
    rw [this.deriv_eq, deriv_const_mul_field]
  unfold hypLap
  rw [ex, ey.deriv_eq, deriv_const_mul_field, deriv_const_mul_field]
  ring

variable {F : Coord 3 → ℂ} {R : ℝ → ℂ} {ψ : ℂ → ℂ}

/-- **The Wheeler–DeWitt operator on a product** `R(s) ψ(x + iy)`. -/
theorem wdw_product (hF : ContDiffOn ℝ 2 F nappe)
    (h : ∀ s x y : ℝ, 0 < s → 0 < y → F (betaVec s x y) = R s * ψ (x + y * Complex.I)) {s x y : ℝ} (hs : 0 < s)
    (hy : 0 < y) :
    wdwOp F (betaVec s x y) = -(1 / 2) * ((s : ℂ) ^ 2)⁻¹ *
      (deriv (fun u : ℝ => (u : ℂ) ^ 2 * deriv R u) s * ψ (x + y * Complex.I) +
        R s * hypLap ψ (x + y * Complex.I)) := by
  rw [polar_form_hypLap hF hs hy]
  have e1 : (fun u : ℝ => (u : ℂ) ^ 2 * deriv (fun w : ℝ => F (betaVec w x y)) u) =ᶠ[𝓝 s]
      fun u : ℝ => ((u : ℂ) ^ 2 * deriv R u) * ψ (x + y * Complex.I) := by
    filter_upwards [lt_mem_nhds hs] with u hu
    have : (fun w : ℝ => F (betaVec w x y)) =ᶠ[𝓝 u] fun w : ℝ => R w * ψ (x + y * Complex.I) := by
      filter_upwards [lt_mem_nhds hu] with w hw
      exact h w x y hw hy
    rw [this.deriv_eq, deriv_mul_const_field, mul_assoc]
  have e2 : hypLap (fun z => F (betaVec s z.re z.im)) (x + y * Complex.I) = R s * hypLap ψ (x + y * Complex.I) := by
    refine hypLap_const_mul (fun z hz => ?_) (mem_upper hy)
    rw [h s z.re z.im hs hz, Complex.re_add_im]
  rw [e1.deriv_eq, e2, deriv_mul_const_field]

/-- **Separation.** For `F(β(s, x, y)) = R(s) ψ(x + iy)` with `R` and `ψ` not identically zero, `wdwOp F = 0` on the nappe
exactly when there is `μ` with `hypLap ψ = μ ψ` on the upper half plane and `(s² R′)′ = −μ R` on `s > 0`. -/
theorem separation (hF : ContDiffOn ℝ 2 F nappe)
    (h : ∀ s x y : ℝ, 0 < s → 0 < y → F (betaVec s x y) = R s * ψ (x + y * Complex.I))
    (hR : ∃ s : ℝ, 0 < s ∧ R s ≠ 0) (hψ : ∃ z ∈ upper, ψ z ≠ 0) :
    (∀ v ∈ nappe, wdwOp F v = 0) ↔ ∃ μ : ℂ, (∀ z ∈ upper, hypLap ψ z = μ * ψ z) ∧ RadialEq μ R := by
  constructor
  · intro h0
    have key : ∀ s : ℝ, 0 < s → ∀ z ∈ upper,
        deriv (fun u : ℝ => (u : ℂ) ^ 2 * deriv R u) s * ψ z + R s * hypLap ψ z = 0 := by
      intro s hs z hz
      have h1 := h0 _ (betaVec_mem (x := z.re) hs hz)
      rw [wdw_product hF h hs hz, Complex.re_add_im] at h1
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
      refine (mul_eq_zero.1 h1).resolve_left ?_
      exact mul_ne_zero (by norm_num) (inv_ne_zero (pow_ne_zero 2 hsC))
    obtain ⟨s₁, hs₁, hR₁⟩ := hR
    obtain ⟨z₁, hz₁, hψ₁⟩ := hψ
    refine ⟨-(deriv (fun u : ℝ => (u : ℂ) ^ 2 * deriv R u) s₁) / R s₁, ?_, ?_⟩
    · intro z hz
      have := key s₁ hs₁ z hz
      field_simp
      linear_combination this
    · intro s hs
      have h1 := key s₁ hs₁ z₁ hz₁
      have h2 := key s hs z₁ hz₁
      have : ψ z₁ * (deriv (fun u : ℝ => (u : ℂ) ^ 2 * deriv R u) s * R s₁ -
          deriv (fun u : ℝ => (u : ℂ) ^ 2 * deriv R u) s₁ * R s) = 0 := by
        linear_combination R s₁ * h2 - R s * h1
      have h3 := (mul_eq_zero.1 this).resolve_left hψ₁
      field_simp
      linear_combination h3
  · rintro ⟨μ, h1, h2⟩ v hv
    rw [← betaVec_unpolar hv, wdw_product hF h (sOf_pos hv) (yOf_pos hv), h1 _ (mem_upper (yOf_pos hv)),
      h2 _ (sOf_pos hv)]
    ring

/-! ## 2. The radial equation -/

/-- The derivative of a complex power on `s > 0`. -/
theorem hasDerivAt_pow (c : ℂ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u : ℝ => (u : ℂ) ^ c) (c * (s : ℂ) ^ c / s) s := by
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have h := ((hasDerivAt_id (s : ℂ)).cpow_const (c := c) (Complex.ofReal_mem_slitPlane.2 hs)).comp_ofReal
  refine h.congr_deriv ?_
  simp only [id, mul_one]
  rw [Complex.cpow_sub _ _ hsC, Complex.cpow_one]
  ring

theorem hasDerivAt_ofReal' (s : ℝ) : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 s := by
  simpa using (hasDerivAt_id' s).ofReal_comp

/-- The radial equation in expanded form. -/
theorem radialEq_iff {μ : ℂ} {R R₁ R₂ : ℝ → ℂ} (h1 : ∀ s : ℝ, 0 < s → HasDerivAt R (R₁ s) s)
    (h2 : ∀ s : ℝ, 0 < s → HasDerivAt R₁ (R₂ s) s) :
    RadialEq μ R ↔ ∀ s : ℝ, 0 < s → (s : ℂ) ^ 2 * R₂ s + 2 * s * R₁ s + μ * R s = 0 := by
  refine forall₂_congr fun s hs => ?_
  have e : (fun u : ℝ => (u : ℂ) ^ 2 * deriv R u) =ᶠ[𝓝 s] fun u : ℝ => (u : ℂ) ^ 2 * R₁ u := by
    filter_upwards [lt_mem_nhds hs] with u hu
    rw [(h1 u hu).deriv]
  have h3 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ 2 * R₁ u) (2 * (s : ℂ) * R₁ s + (s : ℂ) ^ 2 * R₂ s) s := by
    have := ((hasDerivAt_ofReal' s).fun_pow 2).mul (h2 s hs)
    refine this.congr_deriv ?_
    simp
  rw [e.deriv_eq, h3.deriv]
  constructor <;> intro h <;> linear_combination h

/-- A function on `s > 0` with zero derivative is constant. -/
theorem const_of_deriv {W : ℝ → ℂ} (h : ∀ s : ℝ, 0 < s → HasDerivAt W 0 s) : ∃ c, ∀ s : ℝ, 0 < s → W s = c := by
  obtain ⟨c, hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero (s := Ioi (0 : ℝ)) isPreconnected_Ioi
    (fun s hs => (h s hs).differentiableAt.differentiableWithinAt) (fun s hs => (h s hs).deriv)
  exact ⟨c, fun s hs => hc s hs⟩

theorem cpow_mul_neg (c : ℂ) {s : ℝ} (hs : 0 < s) : (s : ℂ) ^ c * (s : ℂ) ^ (-c) = 1 := by
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  rw [← Complex.cpow_add _ _ hsC, add_neg_cancel, Complex.cpow_zero]

/-- One factor of the radial operator: `s R′ + (1 − s₀) R` is a multiple of `s^(−s₀)`. -/
theorem first_factor {s₀ : ℂ} {R R₁ R₂ : ℝ → ℂ} (h1 : ∀ s : ℝ, 0 < s → HasDerivAt R (R₁ s) s)
    (h2 : ∀ s : ℝ, 0 < s → HasDerivAt R₁ (R₂ s) s)
    (h : ∀ s : ℝ, 0 < s → (s : ℂ) ^ 2 * R₂ s + 2 * s * R₁ s + s₀ * (1 - s₀) * R s = 0) :
    ∃ c, ∀ s : ℝ, 0 < s → s * R₁ s + (1 - s₀) * R s = c * (s : ℂ) ^ (-s₀) := by
  obtain ⟨c, hc⟩ := const_of_deriv (W := fun s : ℝ => (s : ℂ) ^ s₀ * (s * R₁ s + (1 - s₀) * R s)) (by
    intro s hs
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    refine ((hasDerivAt_pow s₀ hs).mul
      (((hasDerivAt_ofReal' s).mul (h2 s hs)).add ((h1 s hs).const_mul (1 - s₀)))).congr_deriv ?_
    have := h s hs
    simp only [Pi.add_apply, Pi.mul_apply]
    field_simp
    linear_combination (s : ℂ) ^ s₀ * this)
  refine ⟨c, fun s hs => ?_⟩
  rw [← hc s hs]
  linear_combination (-(s * R₁ s + (1 - s₀) * R s)) * cpow_mul_neg s₀ hs

/-- The combinations of `s^c` have the expected first and second derivatives. -/
theorem hasDerivAt_pow2 (c : ℂ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u : ℝ => c * (u : ℂ) ^ c / u) (c * (c - 1) * (s : ℂ) ^ c / s ^ 2) s := by
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  refine (((hasDerivAt_pow c hs).const_mul c).div (hasDerivAt_ofReal' s) hsC).congr_deriv ?_
  field_simp

/-- **The radial solutions.** For `s₀ ≠ ½` a twice differentiable `R` solves `(s²R′)′ = −s₀(1 − s₀) R` exactly when it is
`a s^(−s₀) + b s^(s₀−1)`. -/
theorem radial_solutions {s₀ : ℂ} (hs₀ : s₀ ≠ 1 / 2) {R : ℝ → ℂ} (hR : DifferentiableOn ℝ R (Ioi 0))
    (hR' : DifferentiableOn ℝ (deriv R) (Ioi 0)) :
    RadialEq (s₀ * (1 - s₀)) R ↔
      ∃ a b : ℂ, ∀ s : ℝ, 0 < s → R s = a * (s : ℂ) ^ (-s₀) + b * (s : ℂ) ^ (s₀ - 1) := by
  constructor
  · intro h
    have h1 : ∀ s : ℝ, 0 < s → HasDerivAt R (deriv R s) s := fun s hs =>
      (hR.differentiableAt (Ioi_mem_nhds hs)).hasDerivAt
    have h2 : ∀ s : ℝ, 0 < s → HasDerivAt (deriv R) (deriv (deriv R) s) s := fun s hs =>
      (hR'.differentiableAt (Ioi_mem_nhds hs)).hasDerivAt
    have hE := (radialEq_iff h1 h2).1 h
    obtain ⟨c, hc⟩ := first_factor h1 h2 hE
    obtain ⟨d, hd⟩ := first_factor (s₀ := 1 - s₀) h1 h2 (fun s hs => by linear_combination hE s hs)
    have hne : 1 - 2 * s₀ ≠ 0 := fun h0 => hs₀ (by linear_combination (-(1 / 2 : ℂ)) * h0)
    refine ⟨c / (1 - 2 * s₀), -d / (1 - 2 * s₀), fun s hs => ?_⟩
    have e : -(1 - s₀) = s₀ - 1 := by ring
    have h3 := hc s hs
    have h4 := hd s hs
    rw [e] at h4
    field_simp
    linear_combination h3 - h4
  · rintro ⟨a, b, h⟩
    have hd1 : ∀ s : ℝ, 0 < s → HasDerivAt R
        (a * (-s₀ * (s : ℂ) ^ (-s₀) / s) + b * ((s₀ - 1) * (s : ℂ) ^ (s₀ - 1) / s)) s := by
      intro s hs
      refine (((hasDerivAt_pow (-s₀) hs).const_mul a).add
        ((hasDerivAt_pow (s₀ - 1) hs).const_mul b)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hs] with u hu
      exact h u hu
    have hd2 : ∀ s : ℝ, 0 < s → HasDerivAt
        (fun s : ℝ => a * (-s₀ * (s : ℂ) ^ (-s₀) / s) + b * ((s₀ - 1) * (s : ℂ) ^ (s₀ - 1) / s))
        (a * (-s₀ * (-s₀ - 1) * (s : ℂ) ^ (-s₀) / s ^ 2) +
          b * ((s₀ - 1) * (s₀ - 1 - 1) * (s : ℂ) ^ (s₀ - 1) / s ^ 2)) s := fun s hs =>
      ((hasDerivAt_pow2 (-s₀) hs).const_mul a).add ((hasDerivAt_pow2 (s₀ - 1) hs).const_mul b)
    refine (radialEq_iff hd1 hd2).2 fun s hs => ?_
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    rw [h s hs]
    field_simp
    ring

/-- **The radial solutions at `s₀ = ½`**, where the two powers coincide: `(a + b log s) s^(−½)`. -/
theorem radial_solutions_half {R : ℝ → ℂ} (hR : DifferentiableOn ℝ R (Ioi 0))
    (hR' : DifferentiableOn ℝ (deriv R) (Ioi 0)) :
    RadialEq (1 / 4) R ↔
      ∃ a b : ℂ, ∀ s : ℝ, 0 < s → R s = (a + b * (Real.log s : ℂ)) * (s : ℂ) ^ (-(1 / 2) : ℂ) := by
  have hlog : ∀ s : ℝ, 0 < s → HasDerivAt (fun u : ℝ => (Real.log u : ℂ)) (1 / s : ℂ) s := fun s hs => by
    simpa using (Real.hasDerivAt_log hs.ne').ofReal_comp
  constructor
  · intro h
    have h1 : ∀ s : ℝ, 0 < s → HasDerivAt R (deriv R s) s := fun s hs =>
      (hR.differentiableAt (Ioi_mem_nhds hs)).hasDerivAt
    have h2 : ∀ s : ℝ, 0 < s → HasDerivAt (deriv R) (deriv (deriv R) s) s := fun s hs =>
      (hR'.differentiableAt (Ioi_mem_nhds hs)).hasDerivAt
    have hE := (radialEq_iff h1 h2).1 h
    obtain ⟨c, hc⟩ := first_factor (s₀ := 1 / 2) h1 h2 (fun s hs => by linear_combination hE s hs)
    obtain ⟨a, ha⟩ := const_of_deriv (W := fun s : ℝ => (s : ℂ) ^ (1 / 2 : ℂ) * R s - c * (Real.log s : ℂ)) (by
      intro s hs
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
      refine (((hasDerivAt_pow (1 / 2) hs).mul (h1 s hs)).sub ((hlog s hs).const_mul c)).congr_deriv ?_
      have h3 := hc s hs
      have h4 := cpow_mul_neg (1 / 2) hs
      field_simp
      linear_combination 2 * (s : ℂ) ^ (1 / 2 : ℂ) * h3 + 2 * c * h4)
    refine ⟨a, c, fun s hs => ?_⟩
    rw [← ha s hs]
    linear_combination (-R s) * cpow_mul_neg (1 / 2) hs
  · rintro ⟨a, b, h⟩
    have hd1 : ∀ s : ℝ, 0 < s → HasDerivAt R
        ((b - a / 2 - b / 2 * (Real.log s : ℂ)) * ((s : ℂ) ^ (-(1 / 2) : ℂ) / s)) s := by
      intro s hs
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
      refine ((((hlog s hs).const_mul b).const_add a).mul (hasDerivAt_pow (-(1 / 2)) hs)).congr_deriv ?_
        |>.congr_of_eventuallyEq ?_
      · field_simp
        ring
      · filter_upwards [lt_mem_nhds hs] with u hu
        exact h u hu
    have hd2 : ∀ s : ℝ, 0 < s → HasDerivAt
        (fun s : ℝ => (b - a / 2 - b / 2 * (Real.log s : ℂ)) * ((s : ℂ) ^ (-(1 / 2) : ℂ) / s))
        ((-(b / 2) - 3 / 2 * (b - a / 2 - b / 2 * (Real.log s : ℂ))) * (s : ℂ) ^ (-(1 / 2) : ℂ) / s ^ 2) s := by
      intro s hs
      have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
      refine ((((hlog s hs).const_mul (b / 2)).const_sub (b - a / 2)).mul
        ((hasDerivAt_pow (-(1 / 2)) hs).fun_div (hasDerivAt_ofReal' s) hsC)).congr_deriv ?_
      field_simp
      ring
    refine (radialEq_iff hd1 hd2).2 fun s hs => ?_
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    rw [h s hs]
    field_simp
    ring

/-- `s^(−s₀)` and `s^(s₀−1)` solve the radial equation for `μ = s₀(1 − s₀)`, for every `s₀`. -/
theorem radialEq_pow (s₀ : ℂ) :
    RadialEq (s₀ * (1 - s₀)) (fun s : ℝ => (s : ℂ) ^ (-s₀)) ∧
      RadialEq (s₀ * (1 - s₀)) (fun s : ℝ => (s : ℂ) ^ (s₀ - 1)) := by
  constructor
  · refine (radialEq_iff (fun s hs => hasDerivAt_pow (-s₀) hs) (fun s hs => hasDerivAt_pow2 (-s₀) hs)).2 fun s hs => ?_
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    field_simp
    ring
  · refine (radialEq_iff (fun s hs => hasDerivAt_pow (s₀ - 1) hs)
      (fun s hs => hasDerivAt_pow2 (s₀ - 1) hs)).2 fun s hs => ?_
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    field_simp
    ring

/-- Every `μ` is `s₀(1 − s₀)`. -/
theorem exists_spectral (μ : ℂ) : ∃ s₀ : ℂ, μ = s₀ * (1 - s₀) := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 4 - μ) (n := 2) (by norm_num)
  exact ⟨1 / 2 + w, by linear_combination hw⟩

/-- **Every separated solution of the Wheeler–DeWitt equation** is `R(s) ψ(x + iy)` with `hypLap ψ = s₀(1 − s₀) ψ` (the
record's `RH.SelbergHalf.lap 2 s₀`) and `R` a combination of `s^(−s₀)` and `s^(s₀−1)`, or, at `s₀ = ½`, of `s^(−½)` and
`s^(−½) log s`. -/
theorem separated_solutions (hF : ContDiffOn ℝ 2 F nappe)
    (h : ∀ s x y : ℝ, 0 < s → 0 < y → F (betaVec s x y) = R s * ψ (x + y * Complex.I))
    (hR : ∃ s : ℝ, 0 < s ∧ R s ≠ 0) (hψ : ∃ z ∈ upper, ψ z ≠ 0) :
    (∀ v ∈ nappe, wdwOp F v = 0) ↔ ∃ s₀ : ℂ, (∀ z ∈ upper, hypLap ψ z = RH.SelbergHalf.lap 2 s₀ * ψ z) ∧
      ((s₀ ≠ 1 / 2 ∧ ∃ a b : ℂ, ∀ s : ℝ, 0 < s → R s = a * (s : ℂ) ^ (-s₀) + b * (s : ℂ) ^ (s₀ - 1)) ∨
        (s₀ = 1 / 2 ∧ ∃ a b : ℂ, ∀ s : ℝ, 0 < s →
          R s = (a + b * (Real.log s : ℂ)) * (s : ℂ) ^ (-(1 / 2) : ℂ))) := by
  have hlap : ∀ s₀ : ℂ, RH.SelbergHalf.lap 2 s₀ = s₀ * (1 - s₀) := fun s₀ => by
    unfold RH.SelbergHalf.lap
    norm_num
  obtain ⟨z₁, hz₁, hψ₁⟩ := id hψ
  have hRs : ContDiffOn ℝ 2 R (Ioi 0) := by
    have h1 : ContDiffOn ℝ 2 (fun s : ℝ => F (betaVec s z₁.re z₁.im)) (Ioi 0) := by
      refine hF.comp (t := nappe) (ContDiff.contDiffOn ?_) fun s hs => betaVec_mem hs hz₁
      rw [contDiff_pi]
      intro i
      fin_cases i
      · show ContDiff ℝ 2 fun s : ℝ => s * z₁.re / z₁.im
        fun_prop
      · show ContDiff ℝ 2 fun s : ℝ => s * (1 - z₁.re) / z₁.im
        fun_prop
      · show ContDiff ℝ 2 fun s : ℝ => s * (z₁.re * (z₁.re - 1) + z₁.im ^ 2) / z₁.im
        fun_prop
    refine (h1.mul contDiffOn_const (g := fun _ => (ψ z₁)⁻¹)).congr fun s hs => ?_
    rw [h s z₁.re z₁.im hs hz₁, Complex.re_add_im]
    field_simp
  have hd : DifferentiableOn ℝ R (Ioi 0) := hRs.differentiableOn two_ne_zero
  have hd' : DifferentiableOn ℝ (deriv R) (Ioi 0) :=
    (hRs.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num)).differentiableOn one_ne_zero
  rw [separation hF h hR hψ]
  constructor
  · rintro ⟨μ, h1, h2⟩
    obtain ⟨s₀, rfl⟩ := exists_spectral μ
    refine ⟨s₀, fun z hz => by rw [hlap]; exact h1 z hz, ?_⟩
    by_cases hh : s₀ = 1 / 2
    · refine Or.inr ⟨hh, (radial_solutions_half hd hd').1 ?_⟩
      rw [hh] at h2
      convert h2 using 1
      norm_num
    · exact Or.inl ⟨hh, (radial_solutions hh hd hd').1 h2⟩
  · rintro ⟨s₀, h1, h2⟩
    refine ⟨s₀ * (1 - s₀), fun z hz => by rw [← hlap]; exact h1 z hz, ?_⟩
    rcases h2 with ⟨hh, h2⟩ | ⟨hh, h2⟩
    · exact (radial_solutions hh hd hd').2 h2
    · have := (radial_solutions_half hd hd').2 h2
      rw [hh]
      convert this using 1
      norm_num

end RH.GravityLaw.DeWittWave
