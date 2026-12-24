import Vendor.Whole.Dec24.GravityLaw.Horizon.Generator
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Ingoing Kerr coordinates and the surface gravity on the horizon itself

`kerrIn M a` is the Kerr metric in ingoing coordinates `(v, r, θ, φ̃)`. Its components are smooth wherever `r² + a² cos²θ ≠ 0`
(`contDiffAt_kerrIn`) and it is nondegenerate there off the axis (`det_kerrIn_ne_zero`), so at `r = r₊` as well. The change of
coordinates `v = t + r*(r)`, `φ̃ = φ + r♯(r)`, with the tree's tortoise coordinate `r*`, pulls it back to `kerrBL`
(`pullback_kerrIn`). On the horizon, at every latitude, `∂_μ g(χ, χ) = −2 κ₊ χ_μ` (`horizon_gradient`), and `κ₊` is the only number
with that property (`kappa_unique`).

On the proof path: the surface gravity of the record is the one of the Killing horizon, with no limit taken.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Horizon

open Real Matrix Filter Topology RH.QueensKerr RH.KerrComplexTime
open scoped ContDiff

variable {M a r₀ : ℝ}

/-! ## The metric -/

/-- The Kerr metric in ingoing coordinates `(v, r, θ, φ̃)`. -/
def kerrIn (M a : ℝ) : MetricField 4 := fun p =>
  !![-(1 - 2 * M * p 1 / Sig a (p 1) (p 2)), 1, 0, -(2 * M * p 1 * a * sin (p 2) ^ 2 / Sig a (p 1) (p 2));
     1, 0, 0, -(a * sin (p 2) ^ 2);
     0, 0, Sig a (p 1) (p 2), 0;
     -(2 * M * p 1 * a * sin (p 2) ^ 2 / Sig a (p 1) (p 2)), -(a * sin (p 2) ^ 2), 0,
       sin (p 2) ^ 2 * (p 1 ^ 2 + a ^ 2 + 2 * M * p 1 * a ^ 2 * sin (p 2) ^ 2 / Sig a (p 1) (p 2))]

theorem kerrIn_isSymm (M a : ℝ) (p : Coord 4) : (kerrIn M a p).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [kerrIn]

/-- **The components are smooth off the ring**, at the horizons too. -/
theorem contDiffAt_kerrIn {p : Coord 4} (hS : Sig a (p 1) (p 2) ≠ 0) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun q => kerrIn M a q i j) p := by
  have h1 : ContDiffAt ℝ ∞ (fun q : Coord 4 => q 1) p := by fun_prop
  have h2 : ContDiffAt ℝ ∞ (fun q : Coord 4 => q 2) p := by fun_prop
  have hs : ContDiffAt ℝ ∞ (fun q : Coord 4 => sin (q 2) ^ 2) p := h2.sin.pow 2
  have hSig : ContDiffAt ℝ ∞ (fun q : Coord 4 => Sig a (q 1) (q 2)) p :=
    (h1.pow 2).add (contDiffAt_const.mul (h2.cos.pow 2))
  have h00 : ContDiffAt ℝ ∞ (fun q : Coord 4 => -(1 - 2 * M * q 1 / Sig a (q 1) (q 2))) p :=
    (contDiffAt_const.sub ((contDiffAt_const.mul h1).div hSig hS)).neg
  have h03 : ContDiffAt ℝ ∞ (fun q : Coord 4 => -(2 * M * q 1 * a * sin (q 2) ^ 2 / Sig a (q 1) (q 2))) p :=
    ((((contDiffAt_const.mul h1).mul contDiffAt_const).mul hs).div hSig hS).neg
  have h13 : ContDiffAt ℝ ∞ (fun q : Coord 4 => -(a * sin (q 2) ^ 2)) p := (contDiffAt_const.mul hs).neg
  have h33 : ContDiffAt ℝ ∞ (fun q : Coord 4 => sin (q 2) ^ 2 *
      (q 1 ^ 2 + a ^ 2 + 2 * M * q 1 * a ^ 2 * sin (q 2) ^ 2 / Sig a (q 1) (q 2))) p :=
    hs.mul (((h1.pow 2).add contDiffAt_const).add
      ((((contDiffAt_const.mul h1).mul contDiffAt_const).mul hs).div hSig hS))
  fin_cases i <;> fin_cases j
  exacts [h00, contDiffAt_const, contDiffAt_const, h03, contDiffAt_const, contDiffAt_const, contDiffAt_const, h13,
    contDiffAt_const, contDiffAt_const, hSig, contDiffAt_const, h03, h13, contDiffAt_const, h33]

/-- The inverse metric in ingoing coordinates; `g^{rr} = Δ/Σ`. -/
def kerrInInv (M a : ℝ) (p : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a ^ 2 * sin (p 2) ^ 2 / Sig a (p 1) (p 2), (p 1 ^ 2 + a ^ 2) / Sig a (p 1) (p 2), 0, a / Sig a (p 1) (p 2);
     (p 1 ^ 2 + a ^ 2) / Sig a (p 1) (p 2), Del M a (p 1) / Sig a (p 1) (p 2), 0, a / Sig a (p 1) (p 2);
     0, 0, 1 / Sig a (p 1) (p 2), 0;
     a / Sig a (p 1) (p 2), a / Sig a (p 1) (p 2), 0, 1 / (Sig a (p 1) (p 2) * sin (p 2) ^ 2)]

theorem Sig_eq (a r θ : ℝ) : Sig a r θ = r ^ 2 + a ^ 2 - a ^ 2 * sin θ ^ 2 := by
  unfold Sig; linear_combination a ^ 2 * sin_sq_add_cos_sq θ

theorem kerrIn_mul_inv {p : Coord 4} (hS : Sig a (p 1) (p 2) ≠ 0) (hs : sin (p 2) ≠ 0) :
    kerrIn M a p * kerrInInv M a p = 1 := by
  have e := Sig_eq a (p 1) (p 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kerrIn, kerrInInv, Matrix.mul_apply, Fin.sum_univ_four, Del] <;>
    generalize Sig a (p 1) (p 2) = S at * <;>
    generalize sin (p 2) = s at * <;> generalize p 1 = r at * <;>
    field_simp <;> subst e <;> ring

/-- The inverse metric. -/
theorem inverseMetric_kerrIn {p : Coord 4} (hS : Sig a (p 1) (p 2) ≠ 0) (hs : sin (p 2) ≠ 0) :
    inverseMetric (kerrIn M a) p = kerrInInv M a p := Matrix.inv_eq_right_inv (kerrIn_mul_inv hS hs)

/-- **The metric is nondegenerate off the ring and the axis**, at the horizons too. -/
theorem det_kerrIn_ne_zero {p : Coord 4} (hS : Sig a (p 1) (p 2) ≠ 0) (hs : sin (p 2) ≠ 0) :
    (kerrIn M a p).det ≠ 0 := by
  intro h
  have := congrArg Matrix.det (kerrIn_mul_inv (M := M) hS hs)
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

/-! ## The change of coordinates -/

/-- The tortoise coordinate of the record, `r* = r + log|r − r₊|/(2κ₊) − log|r − r₋|/(2κ₋)`. -/
def rstar (M a r : ℝ) : ℝ := r + (1 / (2 * kp M a)) * Real.log (r - rp M a) - (1 / (2 * km M a)) * Real.log (r - rm M a)

/-- The angle `r♯ = a/(r₊ − r₋) · (log|r − r₊| − log|r − r₋|)`. -/
def rsharp (M a r : ℝ) : ℝ := a / (rp M a - rm M a) * (Real.log (r - rp M a) - Real.log (r - rm M a))

theorem hasDerivAt_rstar (ha : 0 ≤ a) (h : a < M) {r : ℝ} (h1 : r ≠ rp M a) (h2 : r ≠ rm M a) :
    HasDerivAt (rstar M a) ((r ^ 2 + a ^ 2) / Del M a r) r := by
  rw [Del_eq ha h.le]
  rcases ha.eq_or_lt with rfl | ha0
  · have hrm : rm M 0 = 0 := by
      unfold rm D; rw [show M ^ 2 - 0 ^ 2 = M ^ 2 by ring, Real.sqrt_sq h.le, sub_self]
    have hrp := rp_pos' le_rfl h
    have hk : km M 0 = 0 := by unfold km; simp [hrm]
    have hk' : 1 / (2 * kp M 0) = rp M 0 := by
      have := hrp.ne'
      unfold kp; rw [hrm]
      generalize rp M 0 = R at *
      simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      field_simp
    have e1 : r - rp M 0 ≠ 0 := sub_ne_zero.mpr h1
    rw [hrm] at h2 ⊢
    have d1 := ((hasDerivAt_id r).sub_const (rp M 0)).log e1
    have := ((hasDerivAt_id r).add (d1.const_mul (rp M 0))).sub_const 0
    have e : rstar M 0 = fun x => x + rp M 0 * Real.log (x - rp M 0) - 0 := by funext x; simp only [rstar, hk, hk']; simp
    rw [e]
    refine this.congr_deriv ?_
    simp only [id]
    have h2' : r - 0 ≠ 0 := by simpa using h2
    field_simp
    ring
  · exact tortoise_hasDerivAt h ha0 h1 h2

theorem hasDerivAt_rsharp (ha : 0 ≤ a) (h : a < M) {r : ℝ} (h1 : r ≠ rp M a) (h2 : r ≠ rm M a) :
    HasDerivAt (rsharp M a) (a / Del M a r) r := by
  rw [Del_eq ha h.le]
  have e1 : r - rp M a ≠ 0 := sub_ne_zero.mpr h1
  have e2 : r - rm M a ≠ 0 := sub_ne_zero.mpr h2
  have e3 : rp M a - rm M a ≠ 0 := by have := rm_lt_rp ha h; exact (by linarith : 0 < rp M a - rm M a).ne'
  have d1 := ((hasDerivAt_id r).sub_const (rp M a)).log e1
  have d2 := ((hasDerivAt_id r).sub_const (rm M a)).log e2
  refine ((d1.sub d2).const_mul (a / (rp M a - rm M a))).congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- From Boyer–Lindquist to ingoing coordinates: `v = t + r*(r)`, `φ̃ = φ + r♯(r)`. -/
def toIngoing (M a : ℝ) (p : Coord 4) : Coord 4 := ![p 0 + rstar M a (p 1), p 1, p 2, p 3 + rsharp M a (p 1)]

/-- And back. -/
def fromIngoing (M a : ℝ) (p : Coord 4) : Coord 4 := ![p 0 - rstar M a (p 1), p 1, p 2, p 3 - rsharp M a (p 1)]

/-- The two maps are inverse to each other, so ingoing coordinates are coordinates on the exterior. -/
theorem ingoing_inverse (M a : ℝ) (p : Coord 4) :
    fromIngoing M a (toIngoing M a p) = p ∧ toIngoing M a (fromIngoing M a p) = p := by
  constructor <;> ext i <;> fin_cases i <;> simp [toIngoing, fromIngoing]

theorem coordPartial_shift {f : ℝ → ℝ} {f' : ℝ} {p : Coord 4} (hf : HasDerivAt f f' (p 1)) (i k : Fin 4) :
    coordPartial i (fun q => q k + f (q 1)) p = (Pi.single i 1 : Coord 4) k + f' * (Pi.single i 1 : Coord 4) 1 := by
  have h1 : HasFDerivAt (fun q : Coord 4 => q 1) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) p :=
    hasFDerivAt_apply 1 p
  have hk : HasFDerivAt (fun q : Coord 4 => q k) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k) p :=
    hasFDerivAt_apply k p
  have h2 := hk.add (hf.comp_hasFDerivAt p h1)
  have h3 : fderiv ℝ (fun q : Coord 4 => q k + f (q 1)) p = _ := h2.fderiv
  rw [coordPartial, h3]
  simp

theorem coordPartial_apply (p : Coord 4) (i k : Fin 4) :
    coordPartial i (fun q => q k) p = (Pi.single i 1 : Coord 4) k := by
  have hk : HasFDerivAt (fun q : Coord 4 => q k) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k) p :=
    hasFDerivAt_apply k p
  rw [coordPartial, hk.fderiv]; simp

/-- The Jacobian of the change of coordinates. -/
theorem jacobian_toIngoing (ha : 0 ≤ a) (h : a < M) {p : Coord 4} (h1 : p 1 ≠ rp M a) (h2 : p 1 ≠ rm M a) :
    jacobian (toIngoing M a) p =
      !![1, (p 1 ^ 2 + a ^ 2) / Del M a (p 1), 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, a / Del M a (p 1), 0, 1] := by
  have r0 : ∀ i, jacobian (toIngoing M a) p 0 i =
      (Pi.single i 1 : Coord 4) 0 + (p 1 ^ 2 + a ^ 2) / Del M a (p 1) * (Pi.single i 1 : Coord 4) 1 :=
    fun i => coordPartial_shift (hasDerivAt_rstar ha h h1 h2) i 0
  have r1 : ∀ i, jacobian (toIngoing M a) p 1 i = (Pi.single i 1 : Coord 4) 1 := fun i => coordPartial_apply p i 1
  have r2 : ∀ i, jacobian (toIngoing M a) p 2 i = (Pi.single i 1 : Coord 4) 2 := fun i => coordPartial_apply p i 2
  have r3 : ∀ i, jacobian (toIngoing M a) p 3 i =
      (Pi.single i 1 : Coord 4) 3 + a / Del M a (p 1) * (Pi.single i 1 : Coord 4) 1 :=
    fun i => coordPartial_shift (hasDerivAt_rsharp ha h h1 h2) i 3
  ext k i
  fin_cases k
  · refine (r0 i).trans ?_; fin_cases i <;> simp
  · refine (r1 i).trans ?_; fin_cases i <;> simp
  · refine (r2 i).trans ?_; fin_cases i <;> simp
  · refine (r3 i).trans ?_; fin_cases i <;> simp

/-- **The ingoing metric pulls back to the Boyer–Lindquist one**, off the ring and off the two horizons. -/
theorem pullback_kerrIn (ha : 0 ≤ a) (h : a < M) {p : Coord 4} (hS : Sig a (p 1) (p 2) ≠ 0) (h1 : p 1 ≠ rp M a)
    (h2 : p 1 ≠ rm M a) : pullback (toIngoing M a) (kerrIn M a) p = kerrBL M a p := by
  have hD : Del M a (p 1) ≠ 0 := by
    rw [Del_eq ha h.le]; exact mul_ne_zero (sub_ne_zero.2 h2) (sub_ne_zero.2 h1)
  have e := Sig_eq a (p 1) (p 2)
  have e1 : toIngoing M a p 1 = p 1 := rfl
  have e2 : toIngoing M a p 2 = p 2 := rfl
  have hM : 2 * M * p 1 = p 1 ^ 2 + a ^ 2 - Del M a (p 1) := by unfold Del; ring
  rw [pullback, jacobian_toIngoing ha h h1 h2]
  simp only [kerrIn, kerrBL, e1, e2, hM]
  generalize Sig a (p 1) (p 2) = S at *
  generalize Del M a (p 1) = Δ at *
  generalize sin (p 2) = s at *
  generalize p 1 = r at *
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp <;> subst e <;> ring

/-- On the exterior, which is not empty (`exterior_nonempty`). -/
theorem pullback_kerrIn_exterior (ha : 0 ≤ a) (h : a < M) {p : Coord 4} (hp : p ∈ kerrExterior M a) :
    pullback (toIngoing M a) (kerrIn M a) p = kerrBL M a p :=
  pullback_kerrIn ha h (exterior_subset ha h hp).1 (ne_of_gt hp.1) (ne_of_gt ((rm_lt_rp ha h).trans hp.1))

/-- The change of coordinates carries `α ∂_t + β ∂_φ` to `α ∂_v + β ∂_φ̃`. -/
theorem jacobian_mulVec_tphi (ha : 0 ≤ a) (h : a < M) {p : Coord 4} (h1 : p 1 ≠ rp M a) (h2 : p 1 ≠ rm M a) (α β : ℝ) :
    jacobian (toIngoing M a) p *ᵥ tphi α β = tphi α β := by
  rw [jacobian_toIngoing ha h h1 h2]
  ext i; fin_cases i <;> simp [tphi, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-! ## The Killing horizon -/

/-- `α ∂_v + β ∂_φ̃` is a Killing field off the ring, the horizons included. -/
theorem isKilling_kerrIn (M a α β : ℝ) :
    IsKilling (kerrIn M a) (fun _ => tphi α β) {p | Sig a (p 1) (p 2) ≠ 0} := by
  refine isKilling_const _ fun k hk i j q s => ?_
  have h1 : k ≠ 1 := by rintro rfl; simp [tphi] at hk
  have h2 : k ≠ 2 := by rintro rfl; simp [tphi] at hk
  simp only [kerrIn, Function.update_of_ne h1.symm, Function.update_of_ne h2.symm]

theorem quad_kerrIn_tphi (M a : ℝ) (p : Coord 4) (w : ℝ) :
    quad (kerrIn M a) p (tphi 1 w) = kerr M a (p 1) (p 2) 1 0 0 w := by
  simp [quad, kerrIn, kerr, Sig, tphi, dotProduct, mulVec, Fin.sum_univ_four]
  ring

/-- **The generator with its index lowered, at a root of `Δ`**: `χ_μ = (0, Σ₀/(r₀² + a²), 0, 0)`, a multiple of `∂_μ r`: the
horizon's null normal is the generator. -/
theorem lower_generator (hr : 0 < r₀) (h0 : r₀ ^ 2 + a ^ 2 = 2 * M * r₀) {p : Coord 4} (hp : p 1 = r₀) :
    kerrIn M a p *ᵥ tphi 1 (a / (r₀ ^ 2 + a ^ 2)) = ![0, Sig a r₀ (p 2) / (r₀ ^ 2 + a ^ 2), 0, 0] := by
  have hS := (Sig_pos hr a (p 2)).ne'
  have hR : r₀ ^ 2 + a ^ 2 ≠ 0 := by positivity
  have e := Sig_eq a r₀ (p 2)
  simp only [kerrIn, hp, ← h0]
  generalize Sig a r₀ (p 2) = S at *
  generalize sin (p 2) = s at *
  ext i
  fin_cases i <;> simp [tphi, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · field_simp; subst e; ring
  · field_simp; subst e; ring
  · field_simp; subst e; ring

theorem differentiableAt_quad_kerrIn {p : Coord 4} (hS : Sig a (p 1) (p 2) ≠ 0) (w : ℝ) :
    DifferentiableAt ℝ (fun q => quad (kerrIn M a) q (tphi 1 w)) p := by
  have e : (fun q => quad (kerrIn M a) q (tphi 1 w)) = fun q => -(-quad (kerrBL M a) q (tphi 1 w)) := by
    funext q; rw [quad_kerrIn_tphi, quad_kerrBL]; simp [tphi]
  rw [e]; exact (differentiableAt_quad_tphi hS w).neg

/-- **The gradient of the generator's norm at a root `r₀` of `Δ`**: `∂_μ g(χ, χ) = −2 κ χ_μ`, `κ = (r₀ − r₁)/(2(r₀² + a²))`. -/
theorem gradient_root (hr : 0 < r₀) (h0 : r₀ ^ 2 + a ^ 2 = 2 * M * r₀) {p : Coord 4} (hp : p 1 = r₀) (μ : Fin 4) :
    coordPartial μ (fun q => quad (kerrIn M a) q (tphi 1 (a / (r₀ ^ 2 + a ^ 2)))) p =
      -2 * ((2 * r₀ - 2 * M) / (2 * (r₀ ^ 2 + a ^ 2))) * (kerrIn M a p *ᵥ tphi 1 (a / (r₀ ^ 2 + a ^ 2))) μ := by
  have hS : Sig a (p 1) (p 2) ≠ 0 := by rw [hp]; exact (Sig_pos hr a _).ne'
  have hR : r₀ ^ 2 + a ^ 2 ≠ 0 := by positivity
  have hd := differentiableAt_quad_kerrIn (M := M) hS (a / (r₀ ^ 2 + a ^ 2))
  rw [lower_generator hr h0 hp]
  fin_cases μ
  · have : coordPartial 0 (fun q => quad (kerrIn M a) q (tphi 1 (a / (r₀ ^ 2 + a ^ 2)))) p = 0 :=
      coordPartial_eq_zero (fun q s => by simp only [quad_kerrIn_tphi]; simp) p
    simpa using this
  · have h1 : coordPartial 1 (fun q => quad (kerrIn M a) q (tphi 1 (a / (r₀ ^ 2 + a ^ 2)))) p =
        -lapseF M a r₀ (p 2) r₀ := by
      rw [coordPartial_eq_deriv hd]
      have e : (fun s => quad (kerrIn M a) (Function.update p 1 s) (tphi 1 (a / (r₀ ^ 2 + a ^ 2)))) =
          fun s => -(-kerr M a s (p 2) 1 0 0 (a / (r₀ ^ 2 + a ^ 2))) := by
        funext s; rw [quad_kerrIn_tphi]; simp
      rw [e, hp]
      have h2 : HasDerivAt (fun s => -(-kerr M a s (p 2) 1 0 0 (a / (r₀ ^ 2 + a ^ 2)))) _ r₀ :=
        (hasDerivAt_lapse (θ := p 2) hr h0 hr).neg
      rw [h2.deriv]; simp
    refine h1.trans ?_
    rw [lapseF_self hr]
    simp
    field_simp
  · have : coordPartial 2 (fun q => quad (kerrIn M a) q (tphi 1 (a / (r₀ ^ 2 + a ^ 2)))) p = 0 := by
      rw [coordPartial_eq_deriv hd]
      have e : (fun s => quad (kerrIn M a) (Function.update p 2 s) (tphi 1 (a / (r₀ ^ 2 + a ^ 2)))) = fun _ => 0 := by
        funext s; rw [quad_kerrIn_tphi]; simp [hp, kerr_generator_null hr h0]
      rw [e]; simp
    simpa using this
  · have : coordPartial 3 (fun q => quad (kerrIn M a) q (tphi 1 (a / (r₀ ^ 2 + a ^ 2)))) p = 0 :=
      coordPartial_eq_zero (fun q s => by simp only [quad_kerrIn_tphi]; simp) p
    simpa using this

/-- **The surface gravity of the Killing horizon**: at `r = r₊`, at every latitude, `∂_μ g(χ, χ) = −2 κ₊ χ_μ`, with the tree's `κ₊`. -/
theorem horizon_gradient (ha : 0 ≤ a) (h : a < M) {p : Coord 4} (hp : p 1 = rp M a) (μ : Fin 4) :
    coordPartial μ (fun q => quad (kerrIn M a) q (chi M a)) p = -2 * kp M a * (kerrIn M a p *ᵥ chi M a) μ := by
  have e : (2 * rp M a - 2 * M) / (2 * (rp M a ^ 2 + a ^ 2)) = kp M a := by unfold kp rm rp; congr 1; ring
  have := gradient_root (rp_pos' ha h) (rp_sq_add h.le ha) hp μ
  rwa [e] at this

/-- At the inner horizon the sign is the other one: `∂_μ g(χ₋, χ₋) = 2 κ₋ χ₋_μ`. -/
theorem inner_horizon_gradient (ha : 0 < a) (h : a < M) {p : Coord 4} (hp : p 1 = rm M a) (μ : Fin 4) :
    coordPartial μ (fun q => quad (kerrIn M a) q (chiInner M a)) p =
      2 * km M a * (kerrIn M a p *ᵥ chiInner M a) μ := by
  have e : (2 * rm M a - 2 * M) / (2 * (rm M a ^ 2 + a ^ 2)) = -km M a := by
    rw [show 2 * rm M a - 2 * M = -(rp M a - rm M a) by unfold rm rp; ring, neg_div]; rfl
  have := gradient_root (rm_pos h ha) (rm_sq_add h.le ha.le) hp μ
  rw [e] at this
  exact this.trans (by unfold chiInner omm; ring)

/-- **`κ₊` is the only number with that property**, at any one point of the horizon. -/
theorem kappa_unique (ha : 0 ≤ a) (h : a < M) {p : Coord 4} (hp : p 1 = rp M a) {k : ℝ}
    (hk : ∀ μ, coordPartial μ (fun q => quad (kerrIn M a) q (chi M a)) p = -2 * k * (kerrIn M a p *ᵥ chi M a) μ) :
    k = kp M a := by
  have h1 := (hk 1).symm.trans (horizon_gradient ha h hp 1)
  have h2 : (kerrIn M a p *ᵥ chi M a) 1 = Sig a (rp M a) (p 2) / (rp M a ^ 2 + a ^ 2) := by
    have := congrFun (lower_generator (rp_pos' ha h) (rp_sq_add h.le ha) hp) 1
    exact this
  have h3 : (kerrIn M a p *ᵥ chi M a) 1 ≠ 0 := by
    rw [h2]
    have := rp_pos' ha h
    exact div_ne_zero (Sig_pos this a _).ne' (by positivity)
  have := mul_right_cancel₀ h3 h1
  linarith

/-- The generator is null on the horizon in ingoing coordinates, where the metric is regular. -/
theorem quad_kerrIn_chi (ha : 0 ≤ a) (h : a < M) {p : Coord 4} (hp : p 1 = rp M a) : quad (kerrIn M a) p (chi M a) = 0 := by
  rw [chi, quad_kerrIn_tphi, hp]
  exact kerr_generator_null (rp_pos' ha h) (rp_sq_add h.le ha) (p 2)

end RH.GravityLaw.Horizon
