import Vendor.Whole.Dec24.GravityLaw.Greybody.Potential
import Vendor.Whole.Dec24.GravityLaw.Greybody.Wronskian
import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.Kerr

/-!
# The kernel of Whiting's transformation

For the Kerr hole with `0 ≤ a < M` and real `ω`, `m`, `lam`; `r± = rp M a, rm M a`, `d = r₊ − r₋`, `K(r) = (r² + a²) ω − a m`,
`K± = K(r±)`, `Δ = (r − r₊)(r − r₋)`.

**The radial system.** `rOf_hasDerivAt`: the inverse of the tortoise coordinate has the derivative `Δ/(r² + a²)`. `radial_system`: if
`u″ + Qx u = 0` on the line, then `R = u/√(r² + a²)` and `P = Δ R′` satisfy `R′ = P/Δ`, `P′ = −((K² − lam Δ)/Δ) R` on `r > r₊`.
`radial_system_converse`: from `R`, `P` back to `u`, `u′`.

**The kernel** is `kern(x, r) = e^{(2iω/d)(x − r₋)(r − r₋)} (r − r₋)^η (r − r₊)^ξ e^{−iωr}`, `ξ = −iK₊/d`, `η = iK₋/d`, for real `x` and
complex `r`, the powers taken with the principal logarithm. `kern_hasDerivAt`, `kern_hasDerivAt_x`: its derivatives in `r` and in `x`.
`kern_radial`: the radial operator `L_r = ∂_r Δ ∂_r + K²/Δ − lam` multiplies `kern` by `rhoL(x, r)`, a polynomial of degree two in `r`:
the poles at `r±` cancel. The derivatives in `r` are at points where `r − r₊` and `r − r₋` are in the slit plane.

**The kernel identity.** With `pref(x) = √(x² + a²) (x − r₊)^{−2iMω} e^{−iωx}` and `𝒟 = (Δ(x)/(x² + a²)) d/dx`, the operator
`F ↦ pref⁻¹ (𝒟² + PhiW)(pref F)` is `A₂ F″ + A₁ F′ + A₀ F` (`liouville`). On the kernel `d/dx` is multiplication by
`κ = (2iω/d)(r − r₋)`, and `A₂ κ² + A₁ κ + A₀ = c(x) rhoL(x, r)`, `c = Δ(x)/(x² + a²)²` (`kernel_identity`, for `x > r₊` and every complex
`r`). So the operator in `x` on `pref · kern` is `c · pref · L_r kern` (`kern_transformed`). The function `PhiW` is real:
`PhiW = K̃²/(x² + a²)² − pot M a lam x`, `K̃² = ω² (x² − r₋²)² + (4ωK₋/d)(x − r₋)² (x − r₊)`. The transformed equation is therefore the
tree's radial equation (`Greybody.Qr`) with `K²` replaced by `K̃²`. At the horizon `K̃² = (2Mωd)²` (`KtSq_horizon`), so there
`PhiW = (dω/r₊)²` (`PhiW_horizon`): the horizon frequency `dω/r₊` has the sign of `ω` for every sign of `ω − mΩ₊`
(`horizon_freq_mul_pos`), which is why the superradiant band disappears. At infinity `PhiW → ω²` (`PhiW_tendsto_atTop`).

`solves_of_transformed`: if `A₂ G″ + A₁ G′ + A₀ G = 0` on `x > r₊`, then `pref · G`, in the tortoise coordinate, solves `ũ″ + PhiW ũ = 0`
on the line.

Not in this file: the integral of `kern` against a mode, the continuation of the mode from the real ray to the contour, and the
behaviour of the transform at the two ends. No theorem here says that a mode vanishes.

On the proof path: `Whiting/Transform.lean` integrates `kern` against the mode on the contour `r₊ + i t`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Greybody.Whiting

open Filter Topology Set Complex RH.GravityLaw.Bogoliubov RH.GravityLaw.Greybody
open RH.GravityLaw.Horizon (Del Del_eq rm_lt_rp rp_pos')
open RH.GravityLaw.KerrGeodesic (hasDerivAt_Del)
open RH.KerrComplexTime (rp rm rp_add_rm rp_mul_rm rp_sq_add omp)

/-! ## A. The radial system on the real ray -/

/-- **`rOf` is differentiable, with derivative `Δ/(r² + a²)` at `r = rOf x`**, for `0 ≤ a < M`. -/
theorem rOf_hasDerivAt {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (x : ℝ) :
    HasDerivAt (rOf M a) (Del M a (rOf M a x) / (rOf M a x ^ 2 + a ^ 2)) x := by
  have hr := rp_lt_rOf ha h x
  have h0 : 0 < rOf M a x := (rp_pos' ha h).trans hr
  have hD := Del_pos ha h hr
  have := HasDerivAt.of_local_left_inverse (rOf_continuous ha h).continuousAt (tort_hasDerivAt ha h hr) (by positivity)
    (Eventually.of_forall (tort_rOf ha h))
  rwa [inv_div] at this

/-- The radial function `R = u(r*)/√(r² + a²)`. -/
def Rr (M a : ℝ) (u : ℝ → ℂ) (r : ℝ) : ℂ := (((√(r ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ) * u (tort M a r)

/-- `P = Δ dR/dr = √(r² + a²) u′(r*) − (r Δ/(r² + a²)^{3/2}) u(r*)`. -/
def Pr (M a : ℝ) (u u' : ℝ → ℂ) (r : ℝ) : ℂ :=
  ((√(r ^ 2 + a ^ 2) : ℝ) : ℂ) * u' (tort M a r) -
    ((r * Del M a r * ((√(r ^ 2 + a ^ 2))⁻¹ / (r ^ 2 + a ^ 2)) : ℝ) : ℂ) * u (tort M a r)

theorem rho_hasDerivAt (a r : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2 + a ^ 2) (2 * r) r := by
  simpa using (hasDerivAt_pow 2 r).add_const (a ^ 2)

theorem sqrt_rho_hasDerivAt (a : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => √(s ^ 2 + a ^ 2)) (r * (√(r ^ 2 + a ^ 2))⁻¹) r := by
  have h0 : 0 < r ^ 2 + a ^ 2 := by positivity
  refine ((rho_hasDerivAt a r).sqrt h0.ne').congr_deriv ?_
  have := (Real.sqrt_pos.2 h0).ne'
  field_simp

theorem inv_sqrt_rho_hasDerivAt (a : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => (√(s ^ 2 + a ^ 2))⁻¹) (-(r * ((√(r ^ 2 + a ^ 2))⁻¹ / (r ^ 2 + a ^ 2)))) r := by
  have h0 : 0 < r ^ 2 + a ^ 2 := by positivity
  have hq0 := (Real.sqrt_pos.2 h0).ne'
  refine ((sqrt_rho_hasDerivAt a hr).inv hq0).congr_deriv ?_
  rw [Real.sq_sqrt h0.le]; field_simp

/-- The derivative of the coefficient `r Δ/(r² + a²)^{3/2}`. -/
theorem coef_hasDerivAt (M a : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => s * Del M a s * ((√(s ^ 2 + a ^ 2))⁻¹ / (s ^ 2 + a ^ 2)))
      ((√(r ^ 2 + a ^ 2))⁻¹ * ((Del M a r + 2 * r * (r - M)) / (r ^ 2 + a ^ 2) - 3 * r ^ 2 * Del M a r / (r ^ 2 + a ^ 2) ^ 2)) r := by
  have h0 : 0 < r ^ 2 + a ^ 2 := by positivity
  have hq0 := (Real.sqrt_pos.2 h0).ne'
  have h1 := h0.ne'
  refine (((hasDerivAt_id' r).fun_mul (hasDerivAt_Del M a r)).fun_mul
    ((inv_sqrt_rho_hasDerivAt a hr).fun_div (rho_hasDerivAt a r) h1)).congr_deriv ?_
  generalize Del M a r = D
  field_simp
  ring

/-- The scalar identity behind the radial system: `(r² + a²)² Q/Δ + (Δ + 2r(r − M))/(r² + a²) − 3r²Δ/(r² + a²)² = (K² − lam Δ)/Δ`. -/
theorem radial_scalar {M a r : ℝ} (hr : 0 < r) (hD : Del M a r ≠ 0) (om m lam : ℝ) :
    (r ^ 2 + a ^ 2) ^ 2 / Del M a r * Qr M a om m lam r +
        ((Del M a r + 2 * r * (r - M)) / (r ^ 2 + a ^ 2) - 3 * r ^ 2 * Del M a r / (r ^ 2 + a ^ 2) ^ 2) =
      (((r ^ 2 + a ^ 2) * om - a * m) ^ 2 - lam * Del M a r) / Del M a r := by
  have h1 : r ^ 2 + a ^ 2 ≠ 0 := by positivity
  unfold Qr pot
  generalize Del M a r = D at *
  field_simp
  ring

/-- **The radial equation as a first-order system in `r`**, for `0 ≤ a < M` and real `ω`, `m`, `lam`: if `u″ + Qx u = 0` on the line,
then on `r > r₊` the functions `R = u(r*)/√(r² + a²)` and `P` have the derivatives `P/Δ` and
`−(((r² + a²) ω − a m)² − lam Δ)/Δ · R`. -/
theorem radial_system {M a : ℝ} (ha : 0 ≤ a) (h : a < M) {om m lam : ℝ} {u u' : ℝ → ℂ} (hu : Solves (Qx M a om m lam) u u')
    {r : ℝ} (hr : rp M a < r) :
    HasDerivAt (Rr M a u) (Pr M a u u' r / (Del M a r : ℂ)) r ∧
      HasDerivAt (Pr M a u u')
        (-((((((r ^ 2 + a ^ 2) * om - a * m) ^ 2 - lam * Del M a r) / Del M a r : ℝ) : ℂ) * Rr M a u r)) r := by
  have hr0 : 0 < r := (rp_pos' ha h).trans hr
  have h0 : 0 < r ^ 2 + a ^ 2 := by positivity
  have hD := (Del_pos ha h hr).ne'
  have hq0 := (Real.sqrt_pos.2 h0).ne'
  have hs := Real.sq_sqrt h0.le
  have ht := tort_hasDerivAt ha h hr
  have d0 := (hu (tort M a r)).1.scomp r ht
  have d1 := (hu (tort M a r)).2.scomp r ht
  rw [Qx_tort ha h om m lam hr] at d1
  have sc := radial_scalar hr0 hD om m lam
  constructor
  · refine ((inv_sqrt_rho_hasDerivAt a hr0).ofReal_comp.fun_mul d0).congr_deriv ?_
    have e1 : (√(r ^ 2 + a ^ 2))⁻¹ * ((r ^ 2 + a ^ 2) / Del M a r) = √(r ^ 2 + a ^ 2) / Del M a r := by
      field_simp; rw [hs]
    have e2 : r * Del M a r * ((√(r ^ 2 + a ^ 2))⁻¹ / (r ^ 2 + a ^ 2)) / Del M a r =
        r * ((√(r ^ 2 + a ^ 2))⁻¹ / (r ^ 2 + a ^ 2)) := by field_simp
    have e1' := congrArg (fun x : ℝ => (x : ℂ)) e1
    have e2' := congrArg (fun x : ℝ => (x : ℂ)) e2
    simp only [Pr, Complex.real_smul, Function.comp_apply]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg] at e1' e2' ⊢
    linear_combination (u' (tort M a r)) * e1' + (u (tort M a r)) * e2'
  · refine (((sqrt_rho_hasDerivAt a hr0).ofReal_comp.fun_mul d1).fun_sub
      ((coef_hasDerivAt M a hr0).ofReal_comp.fun_mul d0)).congr_deriv ?_
    have e1 : r * Del M a r * ((√(r ^ 2 + a ^ 2))⁻¹ / (r ^ 2 + a ^ 2)) * ((r ^ 2 + a ^ 2) / Del M a r) =
        r * (√(r ^ 2 + a ^ 2))⁻¹ := by field_simp
    have e2 : √(r ^ 2 + a ^ 2) * ((r ^ 2 + a ^ 2) / Del M a r) =
        (r ^ 2 + a ^ 2) ^ 2 / Del M a r * (√(r ^ 2 + a ^ 2))⁻¹ := by
      field_simp; rw [hs]
    have e1' := congrArg (fun x : ℝ => (x : ℂ)) e1
    have e2' := congrArg (fun x : ℝ => (x : ℂ)) e2
    simp only [Rr, Complex.real_smul, Function.comp_apply]
    rw [← sc]
    generalize (Del M a r + 2 * r * (r - M)) / (r ^ 2 + a ^ 2) - 3 * r ^ 2 * Del M a r / (r ^ 2 + a ^ 2) ^ 2 = C
    simp only [Complex.ofReal_mul, Complex.ofReal_add] at e1' e2' ⊢
    linear_combination (-(u' (tort M a r))) * e1' - ((Qr M a om m lam r : ℂ) * u (tort M a r)) * e2'

/-- **From the system in `r` back to the equation on the line**, for `0 ≤ a < M`: if `R′ = P/Δ` and
`P′ = −((K² − lam Δ)/Δ) R` on `r > r₊`, then `u = √(r² + a²) R` and `u′ = (P + (r Δ/(r² + a²)) R)/√(r² + a²)`, at `r = rOf y`, satisfy
`u″ + Qx u = 0`. -/
theorem radial_system_converse {M a : ℝ} (ha : 0 ≤ a) (h : a < M) {om m lam : ℝ} {R P : ℝ → ℂ}
    (hR : ∀ r, rp M a < r → HasDerivAt R (P r / (Del M a r : ℂ)) r)
    (hP : ∀ r, rp M a < r → HasDerivAt P
      (-((((((r ^ 2 + a ^ 2) * om - a * m) ^ 2 - lam * Del M a r) / Del M a r : ℝ) : ℂ) * R r)) r) :
    Solves (Qx M a om m lam) (fun y => ((√(rOf M a y ^ 2 + a ^ 2) : ℝ) : ℂ) * R (rOf M a y))
      (fun y => (((√(rOf M a y ^ 2 + a ^ 2))⁻¹ : ℝ) : ℂ) * P (rOf M a y) +
        ((rOf M a y * Del M a (rOf M a y) * ((√(rOf M a y ^ 2 + a ^ 2))⁻¹ / (rOf M a y ^ 2 + a ^ 2)) : ℝ) : ℂ) * R (rOf M a y)) := by
  intro y
  have hr := rp_lt_rOf ha h y
  have hy := rOf_hasDerivAt ha h y
  unfold Qx
  generalize hρ : rOf M a y = r at *
  have hr0 : 0 < r := (rp_pos' ha h).trans hr
  have h0 : 0 < r ^ 2 + a ^ 2 := by positivity
  have hD := (Del_pos ha h hr).ne'
  have hq0 := (Real.sqrt_pos.2 h0).ne'
  have hs := Real.sq_sqrt h0.le
  have sc := radial_scalar hr0 hD om m lam
  have d0 := (sqrt_rho_hasDerivAt a hr0).ofReal_comp.fun_mul (hR r hr)
  have d1 := ((inv_sqrt_rho_hasDerivAt a hr0).ofReal_comp.fun_mul (hP r hr)).fun_add
    ((coef_hasDerivAt M a hr0).ofReal_comp.fun_mul (hR r hr))
  rw [← hρ] at d0 d1
  have c0 := d0.scomp y hy
  have c1 := d1.scomp y hy
  rw [hρ] at c0 c1
  have e0 : Del M a r / (r ^ 2 + a ^ 2) * √(r ^ 2 + a ^ 2) / Del M a r = (√(r ^ 2 + a ^ 2))⁻¹ := by
    field_simp; rw [hs]
  have e0' := congrArg (fun x : ℝ => (x : ℂ)) e0
  constructor
  · refine c0.congr_deriv ?_
    simp only [Complex.real_smul, hρ]
    simp only [Complex.ofReal_mul, Complex.ofReal_div] at e0' ⊢
    linear_combination (P r) * e0'
  · refine c1.congr_deriv ?_
    have e1 : Del M a r / (r ^ 2 + a ^ 2) * (r * Del M a r * ((√(r ^ 2 + a ^ 2))⁻¹ / (r ^ 2 + a ^ 2))) / Del M a r =
        Del M a r / (r ^ 2 + a ^ 2) * (r * ((√(r ^ 2 + a ^ 2))⁻¹ / (r ^ 2 + a ^ 2))) := by field_simp
    have e2 : Del M a r / (r ^ 2 + a ^ 2) * (√(r ^ 2 + a ^ 2))⁻¹ * ((r ^ 2 + a ^ 2) ^ 2 / Del M a r) = √(r ^ 2 + a ^ 2) := by
      field_simp; rw [hs]
    have e1' := congrArg (fun x : ℝ => (x : ℂ)) e1
    have e2' := congrArg (fun x : ℝ => (x : ℂ)) e2
    simp only [Complex.real_smul, hρ]
    rw [← sc]
    generalize (Del M a r + 2 * r * (r - M)) / (r ^ 2 + a ^ 2) - 3 * r ^ 2 * Del M a r / (r ^ 2 + a ^ 2) ^ 2 = C
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_neg] at e1' e2' ⊢
    linear_combination (P r) * e1' - ((Qr M a om m lam r : ℂ) * R r) * e2'

/-! ## B. The kernel -/

/-- `d = r₊ − r₋`. -/
def gap (M a : ℝ) : ℝ := rp M a - rm M a

theorem gap_pos {M a : ℝ} (ha : 0 ≤ a) (h : a < M) : 0 < gap M a := sub_pos.2 (rm_lt_rp ha h)

/-- `K₊ = (r₊² + a²) ω − a m`. -/
def Kp (M a om m : ℝ) : ℝ := (rp M a ^ 2 + a ^ 2) * om - a * m

/-- `K₋ = (r₋² + a²) ω − a m`. -/
def Km (M a om m : ℝ) : ℝ := (rm M a ^ 2 + a ^ 2) * om - a * m

/-- `K₊ − K₋ = 2Mωd`. -/
theorem Kp_eq (M a om m : ℝ) : Kp M a om m = Km M a om m + 2 * M * om * gap M a := by
  unfold Kp Km gap; rw [← rp_add_rm (M := M) (a := a)]; ring

/-- `K₊ = (r₊² + a²)(ω − mΩ₊)`, `Ω₊` the tree's `omp`. -/
theorem Kp_eq_omp {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om m : ℝ) :
    Kp M a om m = (rp M a ^ 2 + a ^ 2) * (om - m * omp M a) := by
  have := rp_pos' ha h
  have h1 : rp M a ^ 2 + a ^ 2 ≠ 0 := by positivity
  unfold Kp RH.KerrComplexTime.omp; field_simp

/-- `ξ = −iK₊/d`, the exponent at `r₊`. -/
def xiW (M a om m : ℝ) : ℂ := -(I * Kp M a om m / gap M a)

/-- `η = iK₋/d`, the exponent at `r₋`. -/
def etaW (M a om m : ℝ) : ℂ := I * Km M a om m / gap M a

/-- **Whiting's kernel** `e^{(2iω/d)(x − r₋)(r − r₋)} (r − r₋)^η (r − r₊)^ξ e^{−iωr}`. -/
def kern (M a om m x : ℝ) (r : ℂ) : ℂ :=
  cexp ((2 * I * om / gap M a) * (x - rm M a) * (r - rm M a)) * cexp (etaW M a om m * Complex.log (r - rm M a)) *
    cexp (xiW M a om m * Complex.log (r - rp M a)) * cexp (-(I * om * r))

/-- The logarithmic derivative of `kern` in `r`. -/
def logD (M a om m x : ℝ) (r : ℂ) : ℂ :=
  (2 * I * om / gap M a) * (x - rm M a) - I * om + etaW M a om m / (r - rm M a) + xiW M a om m / (r - rp M a)

/-- `Δ` at complex `r`. -/
def DelC (M a : ℝ) (r : ℂ) : ℂ := (r - rp M a) * (r - rm M a)

/-- `K(r) = (r² + a²) ω − a m` at complex `r`. -/
def Kc (a om m : ℝ) (r : ℂ) : ℂ := (r ^ 2 + a ^ 2) * om - a * m

theorem DelC_ofReal {M a : ℝ} (ha : 0 ≤ a) (h : a ≤ M) (r : ℝ) : DelC M a r = (Del M a r : ℂ) := by
  rw [Del_eq ha h, DelC]; push_cast; ring

/-- The factor by which the radial operator multiplies `kern`: a polynomial of degree two in `r`. -/
def rhoL (M a om m lam x : ℝ) (r : ℂ) : ℂ :=
  -(4 * om ^ 2 / gap M a ^ 2) * Del M a x * (r - rm M a) ^ 2 +
    (2 * I * om / gap M a) * (2 * (x - M) - 4 * I * M * om * (x - rm M a) - 2 * I * om * Del M a x) * (r - rm M a) +
    (4 * om * Km M a om m * (x - rm M a) / gap M a - lam - 2 * I * om * x)

/-- **The derivative of the kernel in `r`**, at `r` with `r − r₊` and `r − r₋` in the slit plane. -/
theorem kern_hasDerivAt (M a om m x : ℝ) {r : ℂ} (hp : r - rp M a ∈ slitPlane) (hm : r - rm M a ∈ slitPlane) :
    HasDerivAt (fun r => kern M a om m x r) (kern M a om m x r * logD M a om m x r) r := by
  have i := hasDerivAt_id' r
  have h1 := ((i.sub_const (rm M a : ℂ)).const_mul ((2 * I * om / gap M a) * (x - rm M a))).cexp
  have h2 := (((i.sub_const (rm M a : ℂ)).clog hm).const_mul (etaW M a om m)).cexp
  have h3 := (((i.sub_const (rp M a : ℂ)).clog hp).const_mul (xiW M a om m)).cexp
  have h4 := (i.const_mul (I * om)).fun_neg.cexp
  refine (((h1.fun_mul h2).fun_mul h3).fun_mul h4).congr_deriv ?_
  unfold kern logD
  ring

/-- **The derivative of the kernel in `x`**, for every real `x` and complex `r`. -/
theorem kern_hasDerivAt_x (M a om m x : ℝ) (r : ℂ) :
    HasDerivAt (fun x : ℝ => kern M a om m x r) (kern M a om m x r * ((2 * I * om / gap M a) * (r - rm M a))) x := by
  have i : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have h1 := (((i.sub_const (rm M a : ℂ)).const_mul (2 * I * om / gap M a)).mul_const (r - rm M a)).cexp
  refine (((h1.mul_const _).mul_const _).mul_const _).congr_deriv ?_
  unfold kern
  ring

/-- `Δ · logD` without its poles: `i (β Δ − K₋ − 2Mω (r − r₋))`, `β = ω (2(x − r₋) − d)/d`. -/
def bdry (M a om m x : ℝ) (r : ℂ) : ℂ :=
  I * (om * (2 * (x - rm M a) - gap M a) / gap M a * DelC M a r - Km M a om m - 2 * M * om * (r - rm M a))

theorem DelC_mul_logD {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om m x : ℝ) {r : ℂ} (hp : r - rp M a ≠ 0) (hm : r - rm M a ≠ 0) :
    DelC M a r * logD M a om m x r = bdry M a om m x r := by
  have hg : (gap M a : ℂ) ≠ 0 := by exact_mod_cast (gap_pos ha h).ne'
  have hd : (r - rp M a) = (r - rm M a) - gap M a := by unfold gap; push_cast; ring
  unfold DelC logD bdry DelC xiW etaW
  rw [Kp_eq]
  push_cast
  rw [hd] at hp ⊢
  generalize r - (rm M a : ℂ) = q at *
  field_simp
  ring

theorem bdry_hasDerivAt (M a om m x : ℝ) (r : ℂ) :
    HasDerivAt (bdry M a om m x)
      (I * (om * (2 * (x - rm M a) - gap M a) / gap M a * (2 * r - 2 * M) - 2 * M * om)) r := by
  have i := hasDerivAt_id' r
  have h1 := ((i.sub_const (rp M a : ℂ)).fun_mul (i.sub_const (rm M a : ℂ))).const_mul
    ((om : ℂ) * (2 * (x - rm M a) - gap M a) / gap M a)
  have h2 := ((h1.sub_const (Km M a om m : ℂ)).fun_sub ((i.sub_const (rm M a : ℂ)).const_mul (2 * M * om : ℂ))).const_mul I
  refine h2.congr_deriv ?_
  have : (2 * M : ℂ) = rp M a + rm M a := by exact_mod_cast (rp_add_rm (M := M) (a := a)).symm
  rw [this]; ring

/-- `K = ωΔ + K₋ + 2Mω(r − r₋)`. -/
theorem Kc_eq (M a om m : ℝ) (r : ℂ) :
    Kc a om m r = om * DelC M a r + Km M a om m + 2 * M * om * (r - rm M a) := by
  have : (2 * M : ℂ) = rp M a + rm M a := by exact_mod_cast (rp_add_rm (M := M) (a := a)).symm
  unfold Kc DelC Km; rw [this]; push_cast; ring

/-- The poles cancel: `Δ (rhoL + lam − bdry′) = K² + bdry²`. -/
theorem rhoL_poly {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om m lam x : ℝ) (r : ℂ) :
    DelC M a r * (rhoL M a om m lam x r + lam -
        I * (om * (2 * (x - rm M a) - gap M a) / gap M a * (2 * r - 2 * M) - 2 * M * om)) =
      Kc a om m r ^ 2 + bdry M a om m x r ^ 2 := by
  have hg : (gap M a : ℂ) ≠ 0 := by exact_mod_cast (gap_pos ha h).ne'
  have hp : (rp M a : ℂ) = rm M a + gap M a := by unfold gap; push_cast; ring
  have hM : (M : ℂ) = rm M a + gap M a / 2 := by
    have : (2 * M : ℂ) = rp M a + rm M a := by exact_mod_cast (rp_add_rm (M := M) (a := a)).symm
    linear_combination (1 / 2 : ℂ) * this + (1 / 2 : ℂ) * hp
  have hDx : (Del M a x : ℂ) = (x - rm M a) * (x - rm M a - gap M a) := by
    rw [Del_eq ha h.le]; push_cast; rw [hp]; ring
  have key : rhoL M a om m lam x r + lam - I * (om * (2 * (x - rm M a) - gap M a) / gap M a * (2 * r - 2 * M) - 2 * M * om) =
      2 * om * (x - rm M a) / gap M a *
        ((om - om * (2 * (x - rm M a) - gap M a) / gap M a) * DelC M a r + 2 * (Km M a om m + 2 * M * om * (r - rm M a))) := by
    unfold rhoL DelC
    rw [hDx, hp, hM]
    generalize (gap M a : ℂ) = g at *
    generalize (rm M a : ℂ) = s at *
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  rw [key, Kc_eq M]
  unfold bdry
  rw [mul_pow, I_sq]
  field_simp
  ring

/-- **The radial operator on the kernel**, for `0 ≤ a < M`, at `r` with `r − r₊` and `r − r₋` in the slit plane:
`∂_r (Δ ∂_r kern) = kern (rhoL − (K²/Δ − lam))`, that is `L_r kern = rhoL · kern` for `L_r = ∂_r Δ ∂_r + K²/Δ − lam`. -/
theorem kern_radial {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om m lam x : ℝ) {r : ℂ} (hp : r - rp M a ∈ slitPlane)
    (hm : r - rm M a ∈ slitPlane) :
    HasDerivAt (fun r => DelC M a r * (kern M a om m x r * logD M a om m x r))
      (kern M a om m x r * (rhoL M a om m lam x r - (Kc a om m r ^ 2 / DelC M a r - lam))) r := by
  have p0 := slitPlane_ne_zero hp
  have m0 := slitPlane_ne_zero hm
  have hD : DelC M a r ≠ 0 := mul_ne_zero p0 m0
  have ev : (fun r => DelC M a r * (kern M a om m x r * logD M a om m x r)) =ᶠ[𝓝 r]
      fun r => kern M a om m x r * bdry M a om m x r := by
    have c : ∀ c : ℂ, ContinuousAt (fun r : ℂ => r - c) r := fun c => by fun_prop
    filter_upwards [(c _).eventually_ne p0, (c _).eventually_ne m0] with s h1 h2
    rw [← DelC_mul_logD ha h om m x h1 h2]; ring
  refine (((kern_hasDerivAt M a om m x hp hm).fun_mul (bdry_hasDerivAt M a om m x r)).congr_of_eventuallyEq ev).congr_deriv ?_
  have e1 := DelC_mul_logD ha h om m x p0 m0
  have e2 := rhoL_poly ha h om m lam x r
  have e3 : logD M a om m x r = bdry M a om m x r / DelC M a r := by rw [← e1]; field_simp
  rw [e3]
  generalize I * (om * (2 * (x - rm M a) - gap M a) / gap M a * (2 * r - 2 * M) - 2 * M * om) = B at *
  field_simp
  linear_combination (-(kern M a om m x r)) * e2

/-! ## C. The coefficient of the transformed equation -/

/-- `K̃(x)² = ω² (x² − r₋²)² + (4ωK₋/d)(x − r₋)² (x − r₊)`: it takes the place of `K²`. -/
def KtSq (M a om m x : ℝ) : ℝ :=
  om ^ 2 * (x ^ 2 - rm M a ^ 2) ^ 2 + 4 * om * Km M a om m / gap M a * (x - rm M a) ^ 2 * (x - rp M a)

/-- **The coefficient of the transformed equation**, `K̃²/(x² + a²)² − pot M a lam x`. It is real. -/
def PhiW (M a om m lam x : ℝ) : ℝ :=
  (om ^ 2 * (x ^ 2 - rm M a ^ 2) ^ 2 + 4 * om * Km M a om m / gap M a * (x - rm M a) ^ 2 * (x - rp M a)) / (x ^ 2 + a ^ 2) ^ 2 -
    pot M a lam x

theorem PhiW_eq (M a om m lam x : ℝ) : PhiW M a om m lam x = KtSq M a om m x / (x ^ 2 + a ^ 2) ^ 2 - pot M a lam x := rfl

/-- The tree's coefficient `Qr` in the same form, with `K² = ((x² + a²) ω − a m)²` in the place of `K̃²`. -/
theorem Qr_eq_K (M : ℝ) {a x : ℝ} (hx : 0 < x) (om m lam : ℝ) :
    Qr M a om m lam x = ((x ^ 2 + a ^ 2) * om - a * m) ^ 2 / (x ^ 2 + a ^ 2) ^ 2 - pot M a lam x := by
  have h1 : x ^ 2 + a ^ 2 ≠ 0 := by positivity
  unfold Qr; congr 1; field_simp

/-- **`K̃² = (2Mωd)²` at the horizon**, for every `m`. -/
theorem KtSq_horizon (M a om m : ℝ) : KtSq M a om m (rp M a) = (2 * M * om * gap M a) ^ 2 := by
  unfold KtSq gap; rw [← rp_add_rm (M := M) (a := a)]; ring

/-- **The value of the transformed coefficient at the horizon is `(dω/r₊)²`**, for `0 ≤ a < M`. -/
theorem PhiW_horizon {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om m lam : ℝ) :
    PhiW M a om m lam (rp M a) = (gap M a * om / rp M a) ^ 2 := by
  have hM : M ≠ 0 := (ha.trans_lt h).ne'
  have hp := (rp_pos' ha h).ne'
  have h0 : pot M a lam (rp M a) = 0 := by unfold pot; rw [Del_horizon ha h]; simp
  rw [PhiW_eq, KtSq_horizon, h0, rp_sq_add h.le ha]
  field_simp
  ring

/-- **The horizon frequency `dω/r₊` of the transformed equation has the sign of `ω`**, whatever `m` is. -/
theorem horizon_freq_mul_pos {M a om : ℝ} (ha : 0 ≤ a) (h : a < M) (hom : om ≠ 0) : 0 < om * (gap M a * om / rp M a) := by
  have h1 := gap_pos ha h
  have h2 := rp_pos' ha h
  have h3 : 0 < om ^ 2 := by positivity
  rw [show om * (gap M a * om / rp M a) = gap M a * om ^ 2 / rp M a by ring]
  positivity

theorem PhiW_continuousAt (M a om m lam : ℝ) {x : ℝ} (hx : 0 < x) : ContinuousAt (PhiW M a om m lam) x := by
  have h1 : x ^ 2 + a ^ 2 ≠ 0 := by positivity
  have h2 : (x ^ 2 + a ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 h1
  unfold PhiW pot Del
  fun_prop (disch := assumption)

/-- The same value as a limit from outside the horizon. -/
theorem PhiW_tendsto_horizon {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om m lam : ℝ) :
    Tendsto (PhiW M a om m lam) (𝓝[>] rp M a) (𝓝 ((gap M a * om / rp M a) ^ 2)) := by
  have := (PhiW_continuousAt M a om m lam (rp_pos' ha h)).tendsto
  rw [PhiW_horizon ha h] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- The potential tends to `0` at infinity (from `Greybody.Qx_tendsto_atTop` at `ω = m = 0`). -/
theorem pot_tendsto_atTop {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (lam : ℝ) : Tendsto (pot M a lam) atTop (𝓝 0) := by
  have t := ((Qx_tendsto_atTop ha h 0 0 lam).comp (tort_atTop ha h)).neg
  rw [show -((0 : ℝ) ^ 2) = 0 by norm_num] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop (rp M a)] with r hr
  simp only [Function.comp_apply]
  rw [Qx_tort ha h 0 0 lam hr, Qr]; ring

/-- **`PhiW → ω²` at infinity**, for `0 ≤ a < M`. -/
theorem PhiW_tendsto_atTop {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om m lam : ℝ) :
    Tendsto (PhiW M a om m lam) atTop (𝓝 (om ^ 2)) := by
  set f : ℝ → ℝ := fun t => (om ^ 2 * (1 - rm M a ^ 2 * t ^ 2) ^ 2 +
    4 * om * Km M a om m / gap M a * (t * (1 - rm M a * t) ^ 2 * (1 - rp M a * t))) / (1 + a ^ 2 * t ^ 2) ^ 2 with hf
  have hc : Continuous f := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
    positivity
  have t0 := (hc.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have e0 : f 0 = om ^ 2 := by simp [hf]
  rw [e0] at t0
  have t1 := t0.sub (pot_tendsto_atTop ha h lam)
  rw [sub_zero] at t1
  refine t1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h1 : x ^ 2 + a ^ 2 ≠ 0 := by positivity
  have h2 : 1 + a ^ 2 * x⁻¹ ^ 2 ≠ 0 := by positivity
  have e : (1 + a ^ 2 * x⁻¹ ^ 2) = (x ^ 2 + a ^ 2) / x ^ 2 := by field_simp
  simp only [hf, Function.comp_apply, PhiW, e]
  generalize 4 * om * Km M a om m / gap M a = k
  congr 1
  field_simp

/-! ## The weight and the coefficients of the transformed operator -/

/-- `c(x) = Δ(x)/(x² + a²)²`. -/
def cW (M a x : ℝ) : ℝ := Del M a x / (x ^ 2 + a ^ 2) ^ 2

/-- The weight `√(x² + a²) (x − r₊)^{−2iMω} e^{−iωx}`. -/
def pref (M a om x : ℝ) : ℂ :=
  ((√(x ^ 2 + a ^ 2) : ℝ) : ℂ) * cexp (-(2 * I * M * om) * Real.log (x - rp M a)) * cexp (-(I * om * x))

/-- `p = Δ/(x² + a²) = dx/dx*`. -/
def pW (M a x : ℝ) : ℝ := Del M a x / (x ^ 2 + a ^ 2)

/-- `p′`. -/
def pW' (M a x : ℝ) : ℝ := ((2 * x - 2 * M) * (x ^ 2 + a ^ 2) - Del M a x * (2 * x)) / (x ^ 2 + a ^ 2) ^ 2

/-- The logarithmic derivative of `pref`: `x/(x² + a²) − i (2Mω/(x − r₊) + ω)`. -/
def Lp (M a om x : ℝ) : ℂ := ((x / (x ^ 2 + a ^ 2) : ℝ) : ℂ) - I * ((2 * M * om / (x - rp M a) + om : ℝ) : ℂ)

/-- The derivative of `Lp`. -/
def Lp' (M a om x : ℝ) : ℂ :=
  (((a ^ 2 - x ^ 2) / (x ^ 2 + a ^ 2) ^ 2 : ℝ) : ℂ) + I * ((2 * M * om / (x - rp M a) ^ 2 : ℝ) : ℂ)

/-- The coefficient of `F″` in `pref⁻¹ (𝒟² + PhiW)(pref F)`. -/
def A2 (M a x : ℝ) : ℂ := (pW M a x : ℂ) ^ 2

/-- The coefficient of `F′`. -/
def A1 (M a om x : ℝ) : ℂ := pW M a x * (2 * pW M a x * Lp M a om x + pW' M a x)

/-- The coefficient of `F`; it contains `PhiW`. -/
def A0 (M a om m lam x : ℝ) : ℂ :=
  pW M a x * (pW' M a x * Lp M a om x + pW M a x * Lp' M a om x + pW M a x * Lp M a om x ^ 2) + PhiW M a om m lam x

theorem pref_ne_zero {M a : ℝ} (om : ℝ) {x : ℝ} (hx : 0 < x) : pref M a om x ≠ 0 := by
  have : √(x ^ 2 + a ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  unfold pref
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast this) (Complex.exp_ne_zero _)) (Complex.exp_ne_zero _)

/-- `p ω (2M/(x − r₊) + 1) = ω (x² − r₋²)/(x² + a²)`. -/
theorem pW_mul_g {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om : ℝ) {x : ℝ} (hx : rp M a < x) :
    pW M a x * (2 * M * om / (x - rp M a) + om) = om * (x ^ 2 - rm M a ^ 2) / (x ^ 2 + a ^ 2) := by
  have h0 : 0 < x := (rp_pos' ha h).trans hx
  have h1 : x ^ 2 + a ^ 2 ≠ 0 := by positivity
  have h2 : x - rp M a ≠ 0 := (sub_pos.2 hx).ne'
  unfold pW
  rw [Del_eq ha h.le, ← rp_add_rm (M := M) (a := a)]
  field_simp
  ring

/-- `A₁ = c · (2(x − M) − 4iMω(x − r₋) − 2iωΔ)`. -/
theorem A1_eq {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om : ℝ) {x : ℝ} (hx : rp M a < x) :
    A1 M a om x = cW M a x * (2 * (x - M) - 4 * I * M * om * (x - rm M a) - 2 * I * om * Del M a x) := by
  have h0 : 0 < x := (rp_pos' ha h).trans hx
  have h1 : x ^ 2 + a ^ 2 ≠ 0 := by positivity
  have re : pW M a x * (2 * pW M a x * (x / (x ^ 2 + a ^ 2)) + pW' M a x) = cW M a x * (2 * (x - M)) := by
    unfold pW pW' cW; field_simp; ring
  have im : pW M a x * (2 * (pW M a x * (2 * M * om / (x - rp M a) + om))) =
      cW M a x * (4 * M * om * (x - rm M a) + 2 * om * Del M a x) := by
    have hD : om * (x ^ 2 - rm M a ^ 2) = 2 * M * om * (x - rm M a) + om * Del M a x := by
      rw [Del_eq ha h.le, ← rp_add_rm (M := M) (a := a)]; ring
    rw [pW_mul_g ha h om hx, hD]
    unfold pW cW; field_simp; ring
  have re' := congrArg (fun x : ℝ => (x : ℂ)) re
  have im' := congrArg (fun x : ℝ => (x : ℂ)) im
  unfold A1 Lp
  push_cast at re' im' ⊢
  linear_combination re' - I * im'

/-- The real part of `A₀`. -/
theorem A0_re {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om m lam : ℝ) {x : ℝ} (hx : rp M a < x) :
    pW M a x * (pW' M a x * (x / (x ^ 2 + a ^ 2)) + pW M a x * ((a ^ 2 - x ^ 2) / (x ^ 2 + a ^ 2) ^ 2) +
        pW M a x * (x / (x ^ 2 + a ^ 2)) ^ 2) - (pW M a x * (2 * M * om / (x - rp M a) + om)) ^ 2 + PhiW M a om m lam x =
      cW M a x * (4 * om * Km M a om m * (x - rm M a) / gap M a - lam) := by
  have h0 : 0 < x := (rp_pos' ha h).trans hx
  have h1 : x ^ 2 + a ^ 2 ≠ 0 := by positivity
  have hg := (gap_pos ha h).ne'
  have e1 : pW M a x * (pW' M a x * (x / (x ^ 2 + a ^ 2)) + pW M a x * ((a ^ 2 - x ^ 2) / (x ^ 2 + a ^ 2) ^ 2) +
      pW M a x * (x / (x ^ 2 + a ^ 2)) ^ 2) = pot M a lam x - cW M a x * lam := by
    unfold pW pW' pot cW
    generalize Del M a x = D
    field_simp
    ring
  have e2 : 4 * om * Km M a om m / gap M a * (x - rm M a) ^ 2 * (x - rp M a) / (x ^ 2 + a ^ 2) ^ 2 =
      cW M a x * (4 * om * Km M a om m * (x - rm M a) / gap M a) := by
    unfold cW; rw [Del_eq ha h.le]; ring
  rw [e1, pW_mul_g ha h om hx, PhiW, add_div, div_pow, mul_pow]
  linear_combination e2

/-- The imaginary part of `A₀`. -/
theorem A0_im {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om : ℝ) {x : ℝ} (hx : rp M a < x) :
    pW M a x * (pW' M a x * (2 * M * om / (x - rp M a) + om) - pW M a x * (2 * M * om / (x - rp M a) ^ 2) +
        2 * pW M a x * (x / (x ^ 2 + a ^ 2)) * (2 * M * om / (x - rp M a) + om)) = cW M a x * (2 * om * x) := by
  have h0 : 0 < x := (rp_pos' ha h).trans hx
  have h1 : x ^ 2 + a ^ 2 ≠ 0 := by positivity
  have h2 : x - rp M a ≠ 0 := (sub_pos.2 hx).ne'
  have hs := rp_add_rm (M := M) (a := a)
  have hq := rp_mul_rm h.le ha
  unfold pW pW' cW
  rw [Del_eq ha h.le, ← hs]
  have hρ : x ^ 2 + a ^ 2 = x ^ 2 + rp M a * rm M a := by rw [hq]
  generalize x ^ 2 + a ^ 2 = ρ at *
  generalize rp M a = P at *
  generalize rm M a = S at *
  field_simp
  rw [hρ]
  ring

/-- `A₀ = c · (4ωK₋(x − r₋)/d − lam − 2iωx)`. -/
theorem A0_eq {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om m lam : ℝ) {x : ℝ} (hx : rp M a < x) :
    A0 M a om m lam x = cW M a x * (4 * om * Km M a om m * (x - rm M a) / gap M a - lam - 2 * I * om * x) := by
  have re' := congrArg (fun x : ℝ => (x : ℂ)) (A0_re ha h om m lam hx)
  have im' := congrArg (fun x : ℝ => (x : ℂ)) (A0_im ha h om hx)
  unfold A0 Lp Lp'
  push_cast at re' im' ⊢
  linear_combination re' - I * im' + ((pW M a x : ℂ) * (2 * M * om / (x - rp M a) + om)) ^ 2 * I_sq

/-- **The kernel identity**, for `0 ≤ a < M`, real `x > r₊` and every complex `r`: with `κ = (2iω/d)(r − r₋)`, the factor of `d/dx` on
the kernel, `A₂ κ² + A₁ κ + A₀ = c(x) · rhoL(x, r)`. -/
theorem kernel_identity {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om m lam : ℝ) {x : ℝ} (hx : rp M a < x) (r : ℂ) :
    A2 M a x * ((2 * I * om / gap M a) * (r - rm M a)) ^ 2 + A1 M a om x * ((2 * I * om / gap M a) * (r - rm M a)) +
      A0 M a om m lam x = cW M a x * rhoL M a om m lam x r := by
  have h2 : pW M a x ^ 2 = cW M a x * Del M a x := by unfold pW cW; rw [div_pow]; ring
  have h2' : (pW M a x : ℂ) ^ 2 = cW M a x * Del M a x := by exact_mod_cast h2
  rw [A1_eq ha h om hx, A0_eq ha h om m lam hx, A2, h2', rhoL]
  linear_combination ((cW M a x : ℂ) * Del M a x * (4 * om ^ 2 / gap M a ^ 2) * (r - rm M a) ^ 2) * I_sq

/-! ## The Liouville transformation -/

theorem pW_hasDerivAt (M a : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (pW M a) (pW' M a x) x :=
  (hasDerivAt_Del M a x).fun_div (rho_hasDerivAt a x) (by positivity)

/-- `pref′ = pref · Lp` on `x > r₊`. -/
theorem pref_hasDerivAt {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om : ℝ) {x : ℝ} (hx : rp M a < x) :
    HasDerivAt (pref M a om) (pref M a om x * Lp M a om x) x := by
  have h0 : 0 < x := (rp_pos' ha h).trans hx
  have hq : 0 < x ^ 2 + a ^ 2 := by positivity
  have h2 : x - rp M a ≠ 0 := (sub_pos.2 hx).ne'
  have i : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have d1 := (sqrt_rho_hasDerivAt a h0).ofReal_comp
  have d2 := ((((hasDerivAt_id' x).sub_const (rp M a)).log h2).ofReal_comp.const_mul (-(2 * I * M * om))).cexp
  have d3 := (i.const_mul (I * om)).fun_neg.cexp
  refine ((d1.fun_mul d2).fun_mul d3).congr_deriv ?_
  have e : x * (√(x ^ 2 + a ^ 2))⁻¹ = √(x ^ 2 + a ^ 2) * (x / (x ^ 2 + a ^ 2)) := by
    have := (Real.sqrt_pos.2 hq).ne'
    have hs := Real.sq_sqrt hq.le
    field_simp; rw [hs]
  rw [e]
  unfold pref Lp
  push_cast
  ring

theorem Lp_hasDerivAt {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om : ℝ) {x : ℝ} (hx : rp M a < x) :
    HasDerivAt (Lp M a om) (Lp' M a om x) x := by
  have h0 : 0 < x := (rp_pos' ha h).trans hx
  have h1 : x ^ 2 + a ^ 2 ≠ 0 := by positivity
  have h2 : x - rp M a ≠ 0 := (sub_pos.2 hx).ne'
  have d1 : HasDerivAt (fun x : ℝ => x / (x ^ 2 + a ^ 2)) ((a ^ 2 - x ^ 2) / (x ^ 2 + a ^ 2) ^ 2) x :=
    ((hasDerivAt_id' x).fun_div (rho_hasDerivAt a x) h1).congr_deriv (by ring)
  have d2 : HasDerivAt (fun x : ℝ => 2 * M * om / (x - rp M a) + om) (-(2 * M * om / (x - rp M a) ^ 2)) x :=
    (((hasDerivAt_const x (2 * M * om)).fun_div ((hasDerivAt_id' x).sub_const (rp M a)) h2).add_const om).congr_deriv (by ring)
  refine (d1.ofReal_comp.fun_sub (d2.ofReal_comp.const_mul I)).congr_deriv ?_
  unfold Lp'; push_cast; ring

/-- The transformed function on the line, `ũ(y) = pref(x) G(x)` at `x = rOf y`. -/
def ut (M a om : ℝ) (G : ℝ → ℂ) (y : ℝ) : ℂ := pref M a om (rOf M a y) * G (rOf M a y)

/-- Its derivative, `pref · p · (Lp G + G′)` at `x = rOf y`. -/
def ut' (M a om : ℝ) (G G' : ℝ → ℂ) (y : ℝ) : ℂ :=
  pref M a om (rOf M a y) * pW M a (rOf M a y) * (Lp M a om (rOf M a y) * G (rOf M a y) + G' (rOf M a y))

/-- **The Liouville transformation**, for `0 ≤ a < M`: if `G` has the derivatives `G′`, `G″` on `x > r₊`, then `ũ = pref · G` in the
tortoise coordinate has the derivative `ut'`, and that has the derivative
`−PhiW ũ + pref (A₂ G″ + A₁ G′ + A₀ G)` at `x = rOf y`. -/
theorem liouville {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om m lam : ℝ) {G G' G'' : ℝ → ℂ}
    (hG : ∀ x, rp M a < x → HasDerivAt G (G' x) x) (hG' : ∀ x, rp M a < x → HasDerivAt G' (G'' x) x) (y : ℝ) :
    HasDerivAt (ut M a om G) (ut' M a om G G' y) y ∧
      HasDerivAt (ut' M a om G G')
        (-((PhiW M a om m lam (rOf M a y) : ℂ) * ut M a om G y) + pref M a om (rOf M a y) *
          (A2 M a (rOf M a y) * G'' (rOf M a y) + A1 M a om (rOf M a y) * G' (rOf M a y) +
            A0 M a om m lam (rOf M a y) * G (rOf M a y))) y := by
  have hx := rp_lt_rOf ha h y
  have h0 : 0 < rOf M a y := (rp_pos' ha h).trans hx
  have hy : HasDerivAt (rOf M a) (pW M a (rOf M a y)) y := rOf_hasDerivAt ha h y
  have dw := pref_hasDerivAt ha h om hx
  have dp := (pW_hasDerivAt M a h0).ofReal_comp
  have dL := Lp_hasDerivAt ha h om hx
  have g0 := hG _ hx
  have g1 := hG' _ hx
  constructor
  · refine ((dw.fun_mul g0).scomp y hy).congr_deriv ?_
    simp only [ut', Complex.real_smul]; ring
  · refine (((dw.fun_mul dp).fun_mul ((dL.fun_mul g0).fun_add g1)).scomp y hy).congr_deriv ?_
    simp only [ut, A2, A1, A0, Complex.real_smul]; ring

/-- **A solution of the transformed equation on `x > r₊` gives a solution on the line**, for `0 ≤ a < M`: if `G` has the derivatives
`G′`, `G″` and `A₂ G″ + A₁ G′ + A₀ G = 0` on `x > r₊`, then `ũ = pref · G` satisfies `ũ″ + PhiW(rOf y) ũ = 0`. -/
theorem solves_of_transformed {M a : ℝ} (ha : 0 ≤ a) (h : a < M) {om m lam : ℝ} {G G' G'' : ℝ → ℂ}
    (hG : ∀ x, rp M a < x → HasDerivAt G (G' x) x) (hG' : ∀ x, rp M a < x → HasDerivAt G' (G'' x) x)
    (hE : ∀ x, rp M a < x → A2 M a x * G'' x + A1 M a om x * G' x + A0 M a om m lam x * G x = 0) :
    Solves (fun y => PhiW M a om m lam (rOf M a y)) (ut M a om G) (ut' M a om G G') := fun y => by
  obtain ⟨d0, d1⟩ := liouville ha h om m lam hG hG' y
  refine ⟨d0, d1.congr_deriv ?_⟩
  rw [hE _ (rp_lt_rOf ha h y), mul_zero, add_zero]

/-- **The operator in `x` on the kernel is the radial operator in `r`**, for `0 ≤ a < M` and every complex `r`: `ũ = pref · kern(·, r)` in
the tortoise coordinate satisfies `ũ″ + PhiW ũ = c · pref · (rhoL · kern)` at `x = rOf y`, and `rhoL · kern = L_r kern` by
`kern_radial`. -/
theorem kern_transformed {M a : ℝ} (ha : 0 ≤ a) (h : a < M) (om m lam : ℝ) (r : ℂ) (y : ℝ) :
    let κ : ℂ := (2 * I * om / gap M a) * (r - rm M a)
    let G : ℝ → ℂ := fun x => kern M a om m x r
    HasDerivAt (ut M a om G) (ut' M a om G (fun x => G x * κ) y) y ∧
      HasDerivAt (ut' M a om G (fun x => G x * κ))
        (-((PhiW M a om m lam (rOf M a y) : ℂ) * ut M a om G y) + pref M a om (rOf M a y) *
          (cW M a (rOf M a y) * (rhoL M a om m lam (rOf M a y) r * G (rOf M a y)))) y := by
  intro κ G
  have d : ∀ x, HasDerivAt G (G x * κ) x := fun x => kern_hasDerivAt_x M a om m x r
  obtain ⟨d0, d1⟩ := liouville ha h om m lam (G'' := fun x => G x * κ * κ) (fun x _ => d x) (fun x _ => (d x).mul_const κ) y
  refine ⟨d0, d1.congr_deriv ?_⟩
  linear_combination (pref M a om (rOf M a y) * G (rOf M a y)) * kernel_identity ha h om m lam (rp_lt_rOf ha h y) r

end RH.GravityLaw.Greybody.Whiting
