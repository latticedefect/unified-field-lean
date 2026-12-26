import Vendor.Whole.Dec26.DiracTwistor.DiracKerr
import Vendor.Whole.Dec24.GravityLaw.KerrWave.Separation

/-!
# Dirac's equation around a spinning hole, separated by the twistor

Tom, 2026-12-26: "Set up Dirac's equation in curved Kerr and separate it using Z".

`dirac` (`DiracCurved.lean`) is Dirac's operator of any metric in any frame with constant inner products, from the tree's Christoffel symbols. Here the metric is the tree's `kerrBL M a`, for every mass and spin.

**What the twistor gives.** `Z = ρ (A + i B)`, `ρ = r − i a cos θ` (`twistor2`, the two-index twistor of `WalkerPenrose.lean`), gives the two things a separation needs.
* The frame: its eigenvectors are the four null directions `l, n, m, m̄` of `kerrFrame` (`twistor_eigen`), and `spinOmega_kerr` is the turning of that frame.
* The scale: its eigenvalues are `±ρ`. The spinor is `e^{−iwt} e^{ikφ} (R₋S₋/ρ, R₊S₊, R₊S₋, −R₋S₊/ρ̄)` (`kerrSpinor`): products, over the eigenvalue and its conjugate.

* **`dirac_kerrSpinor`**: on it each component of Dirac's operator is a sum of a function of `r` times one of `θ`, over `ρ`, `ρ̄` or `ρ ρ̄ = Σ`.
* **`dirac_separation`**: Dirac's equation with the rest mass `μ` holds for `r ∈ I`, `θ ∈ J` exactly when there is one constant `ℓ` with
  `𝒟₀ R₋ = (μ r + i ℓ) R₊`, `𝒟₁ R₊ = (μ r − i ℓ) R₋` (`rad0`, `rad1`) and `ℒ₋ S₊ = −i (ℓ + μ a cos θ) S₋`, `ℒ₊ S₋ = −i (ℓ − μ a cos θ) S₊` (`angM`, `angP`).
* `kerr_gamma_parallel`: the derivative of spinors used here leaves the gamma matrices where they are, so this is Dirac's operator of the metric.

**What it teaches.** The rest mass separates because `μ ρ = μ r − i μ a cos θ` is a function of `r` plus one of `θ`. That is a property of the eigenvalue of the twistor. The hole's mass `M` is only in the
radial equations, through `Δ`: the angular ones, and `ℓ`, know the spin and not the mass, as the twistor does not.

**Triviality check.** `spinOmega_kerr` is all 64 components of the connection of the actual metric. `dirac_separation` goes both ways; the constant is found, not assumed. The separation is Chandrasekhar's
(1976), new in the tree.

The operator whose eigenvalue `ℓ` is, and the tie of `ℓ` to Carter's constant, are in `YanoKerr.lean`, `YanoCommute.lean` and `YanoCarter.lean`.

Which `ℓ` occur is in `AngularValues.lean`; solutions near the path of any body are in `ShortWaves.lean`.

What is not here: solutions of the radial pair out to the horizon or far away; that a solution is a finite sum of such spinors; the horizon and the axis, where these coordinates and this frame stop; the charged hole.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.DiracTwistor

open Matrix Filter Topology RH.GravityLaw RH.GravityLaw.Horizon RH.GravityLaw.KerrGeodesic RH.GravityLaw.KerrWave

/-! ## It is Dirac's operator: the gamma matrices stand still -/

theorem spinOmega_kerr_antisymm {M a : ℝ} {q : Coord 4} (hq : q ∈ kerrDomain M a) (A B C : Fin 4) :
    spinOmega (kerrBL M a) (kerrFrame M a) A B C q = -spinOmega (kerrBL M a) (kerrFrame M a) A C B q := by
  have h := spinOmega_koszul (regular_BL hq) (diff_kerrFrame hq) (η := etaC)
    (fun A B => Filter.mem_of_superset ((isOpen_domain M a).mem_nhds hq) fun x hx => kerrFrame_ip hx A B)
  rw [h, h]
  ring

/-- In Kerr's metric and the twistor's frame the derivative of spinors leaves the gamma matrices where they are. -/
theorem kerr_gamma_parallel {M a : ℝ} {q : Coord 4} (hq : q ∈ kerrDomain M a) (A B : Fin 4) :
    spinConn (kerrBL M a) (kerrFrame M a) gam4 A q * gam4l B - gam4l B * spinConn (kerrBL M a) (kerrFrame M a) gam4 A q =
      ∑ C, spinOmega (kerrBL M a) (kerrFrame M a) A B C q • gam4 C :=
  gamma_parallel gam4_clifford (spinOmega_kerr_antisymm hq A) B

/-! ## The four equations as algebra -/

section Rows

variable {M a r s c S D R Q i w k μ u u' v v' x x' y y' : ℂ}
variable (hS0 : S ≠ 0) (hD0 : D ≠ 0) (hs0 : s ≠ 0) (hR0 : R ≠ 0) (hQ0 : Q ≠ 0) (hi : i ^ 2 = -1) (hR : R = r - i * a * c) (hQ : Q = r + i * a * c)
    (hS : S = R * Q) (hS' : S = r ^ 2 + a ^ 2 - a ^ 2 * s ^ 2) (hD : D = r ^ 2 - 2 * M * r + a ^ 2) (hc : c ^ 2 = 1 - s ^ 2)
include hS0 hD0 hs0 hR0 hQ0 hi hR hQ hS hS' hD hc

theorem row2 : ((r ^ 2 + a ^ 2) / D * (-i * w) + a / D * (i * k)) * (u * x) / R + (u' * x) / R - u * x / R ^ 2 +
    ((-(i * a * s / R) * (-i * w) + -(i / (s * R)) * (i * k)) * (v * y) + 1 / R * (v * y')) + 1 / R * (u * x / R) + c / (2 * s * R) * (v * y) =
    1 / R * ((u' - i * ((r ^ 2 + a ^ 2) * w - a * k) / D * u) * x + v * (y' + (-(a * w * s) + k / s + c / (2 * s)) * y)) := by
  field_simp
  ring_nf
  simp only [hi]
  ring1

theorem row1 : -(((r ^ 2 + a ^ 2) / D * (-i * w) + a / D * (i * k)) * -(u * y) / Q + -(u' * y) / Q - -(u * y) / Q ^ 2) +
    ((i * a * s / Q * (-i * w) + i / (s * Q) * (i * k)) * (v * x) + 1 / Q * (v * x')) + c / (2 * s * Q) * (v * x) + -(1 / Q) * (-(u * y) / Q) =
    1 / Q * ((u' - i * ((r ^ 2 + a ^ 2) * w - a * k) / D * u) * y + v * (x' + (a * w * s - k / s + c / (2 * s)) * x)) := by
  field_simp
  ring_nf
  simp only [hi]
  ring1

theorem row0 : -(((r ^ 2 + a ^ 2) / S * (-i * w) + a / S * (i * k)) * (v * x) + -(D / S) * (v' * x)) +
    ((-(i * a * s / R) * (-i * w) + -(i / (s * R)) * (i * k)) * -(u * y) / Q + 1 / R * (-(u * y') / Q - -(u * y) / Q ^ 2 * -(i * a * s))) +
      (r - M) / S * (v * x) + i * (3 * c ^ 2 * a - i * r * c - 2 * a) / (2 * s * S) * (-(u * y) / Q) =
    1 / S * ((D * (v' + i * ((r ^ 2 + a ^ 2) * w - a * k) / D * v) + (r - M) * v) * x - u * (y' + (-(a * w * s) + k / s + c / (2 * s)) * y)) := by
  rw [hS]
  field_simp
  red

theorem row3 : ((r ^ 2 + a ^ 2) / S * (-i * w) + a / S * (i * k)) * (v * y) + -(D / S) * (v' * y) +
    ((i * a * s / Q * (-i * w) + i / (s * Q) * (i * k)) * (u * x) / R + 1 / Q * (u * x' / R - u * x / R ^ 2 * (i * a * s))) +
      -(i * (3 * c ^ 2 * a + i * r * c - 2 * a) / (2 * s * S)) * (u * x / R) + -((r - M) / S) * (v * y) =
    1 / S * (-((D * (v' + i * ((r ^ 2 + a ^ 2) * w - a * k) / D * v) + (r - M) * v) * y) + u * (x' + (a * w * s - k / s + c / (2 * s)) * x)) := by
  rw [hS]
  field_simp
  red

end Rows

/-! ## The separated spinor -/

variable {M a : ℝ} {w k μ : ℂ} {Rm Rp Sm Sp : ℝ → ℂ}

/-- The radial operator on `R₋`. -/
def rad0 (M a : ℝ) (w k : ℂ) (R : ℝ → ℂ) (r : ℝ) : ℂ := deriv R r - Complex.I * (((r : ℂ) ^ 2 + (a : ℂ) ^ 2) * w - a * k) / (Del M a r : ℝ) * R r
/-- The radial operator on `R₊`. -/
def rad1 (M a : ℝ) (w k : ℂ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  (Del M a r : ℝ) * (deriv R r + Complex.I * (((r : ℂ) ^ 2 + (a : ℂ) ^ 2) * w - a * k) / (Del M a r : ℝ) * R r) + (r - M) * R r
/-- The angular operator on `S₊`. -/
def angM (a : ℝ) (w k : ℂ) (S : ℝ → ℂ) (θ : ℝ) : ℂ :=
  deriv S θ + (-(a * w * (Real.sin θ : ℝ)) + k / (Real.sin θ : ℝ) + (Real.cos θ : ℝ) / (2 * (Real.sin θ : ℝ))) * S θ
/-- The angular operator on `S₋`. -/
def angP (a : ℝ) (w k : ℂ) (S : ℝ → ℂ) (θ : ℝ) : ℂ :=
  deriv S θ + (a * w * (Real.sin θ : ℝ) - k / (Real.sin θ : ℝ) + (Real.cos θ : ℝ) / (2 * (Real.sin θ : ℝ))) * S θ

/-- The spinor `e^{−iwt} e^{ikφ} (R₋S₋/ρ, R₊S₊, R₊S₋, −R₋S₊/ρ̄)`: products, over the eigenvalues of the twistor. -/
def kerrSpinor (a : ℝ) (w k : ℂ) (Rm Rp Sm Sp : ℝ → ℂ) (q : Coord 4) : Fin 4 → ℂ :=
  ![mode w k Rm Sm q / rhoC a q, mode w k Rp Sp q, mode w k Rp Sm q, -mode w k Rm Sp q / rhoB a q]

/-- The phase `e^{−iwt} e^{ikφ}`. -/
def phase (w k : ℂ) (q : Coord 4) : ℂ := Complex.exp (-Complex.I * w * q 0) * Complex.exp (Complex.I * k * q 3)

theorem phase_ne (w k : ℂ) (q : Coord 4) : phase w k q ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

theorem frameD_mode {R S : ℝ → ℂ} {q : Coord 4} (hR : DifferentiableAt ℝ R (q 1)) (hS : DifferentiableAt ℝ S (q 2)) (A : Fin 4) : frameD M a A (mode w k R S) q =
    phase w k q * ((kerrFrame M a A q 0 * (-Complex.I * w) + kerrFrame M a A q 3 * (Complex.I * k)) * (R (q 1) * S (q 2)) + kerrFrame M a A q 1 * (deriv R (q 1) * S (q 2)) +
      kerrFrame M a A q 2 * (R (q 1) * deriv S (q 2))) := by
  obtain ⟨h0, h1, h2, h3⟩ := coordPartial_mode (w := w) (m := k) hR hS
  rw [frameD, Fin.sum_univ_four, h0, h1, h2, h3]
  simp only [mode, phase]
  ring

theorem frameD_div {f h : Coord 4 → ℂ} {q : Coord 4} (hf : DifferentiableAt ℝ f q) (hh : DifferentiableAt ℝ h q) (h0 : h q ≠ 0) (A : Fin 4) :
    frameD M a A (fun x => f x / h x) q = frameD M a A f q / h q - f q / h q ^ 2 * frameD M a A h q := by
  have e : ∀ m, coordPartial m (fun x => f x / h x) q = coordPartial m f q / h q - f q / h q ^ 2 * coordPartial m h q := fun m => by
    have hg := diffC_div hf hh h0
    have h1 := coordPartial_mulC' hg hh m
    have h2 : coordPartial m (fun x => f x / h x * h x) q = coordPartial m f q := by
      have : (fun x => f x / h x * h x) =ᶠ[𝓝 q] f := (hh.continuousAt.eventually_ne h0).mono fun x hx => div_mul_cancel₀ _ hx
      unfold coordPartial; rw [this.fderiv_eq]
    rw [h2] at h1
    rw [h1]
    field_simp
    ring
  simp only [frameD, e, Fin.sum_univ_four]
  ring

theorem frameD_neg (f : Coord 4 → ℂ) (q : Coord 4) (A : Fin 4) : frameD M a A (fun x => -f x) q = -frameD M a A f q := by
  have e : ∀ m, coordPartial m (fun x => -f x) q = -coordPartial m f q := fun m => by unfold coordPartial; rw [fderiv_fun_neg]; rfl
  simp only [frameD, e, Fin.sum_univ_four]
  ring

theorem diff_rho (a : ℝ) (q : Coord 4) : DifferentiableAt ℝ (rhoC a) q ∧ DifferentiableAt ℝ (rhoB a) q := by
  have d1 : DifferentiableAt ℝ (fun x : Coord 4 => ((x 1 : ℝ) : ℂ)) q := (hasFDerivAt_ofReal (f := fun x : Coord 4 => x 1) (by fun_prop) 0).1
  have dc : DifferentiableAt ℝ (fun x : Coord 4 => ((Real.cos (x 2) : ℝ) : ℂ)) q := (hasFDerivAt_ofReal (f := fun x : Coord 4 => Real.cos (x 2)) (by fun_prop) 0).1
  exact ⟨d1.fun_sub (dc.const_mul (Complex.I * a)), d1.fun_add (dc.const_mul (Complex.I * a))⟩

theorem frameD_rho (q : Coord 4) (A : Fin 4) : frameD M a A (rhoC a) q = kerrFrame M a A q 1 + kerrFrame M a A q 2 * (Complex.I * a * (Real.sin (q 2) : ℝ)) ∧
    frameD M a A (rhoB a) q = kerrFrame M a A q 1 + kerrFrame M a A q 2 * -(Complex.I * a * (Real.sin (q 2) : ℝ)) := by
  have hx : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 (q 1) := by simpa using (hasDerivAt_id' (q 1)).ofReal_comp
  have hc : HasDerivAt (fun x : ℝ => ((Real.cos x : ℝ) : ℂ)) (-Real.sin (q 2)) (q 2) := by simpa using (Real.hasDerivAt_cos (q 2)).ofReal_comp
  have h1 := coordPartial_rθC (F := fun r θ => (r - Complex.I * a * (Real.cos θ : ℝ) : ℂ)) (diff_rho a q).1 (hx.sub_const _)
    (((hc.const_mul (Complex.I * a)).const_sub ((q 1 : ℝ) : ℂ)).congr_deriv (by ring : _ = Complex.I * a * (Real.sin (q 2) : ℝ)))
  have h2 := coordPartial_rθC (F := fun r θ => (r + Complex.I * a * (Real.cos θ : ℝ) : ℂ)) (diff_rho a q).2 (hx.add_const _)
    (((hc.const_mul (Complex.I * a)).const_add ((q 1 : ℝ) : ℂ)).congr_deriv (by ring : _ = -(Complex.I * a * (Real.sin (q 2) : ℝ))))
  constructor
  · rw [frameD, Fin.sum_univ_four]
    erw [h1 0, h1 1, h1 2, h1 3]
    simp
  · rw [frameD, Fin.sum_univ_four]
    erw [h2 0, h2 1, h2 2, h2 3]
    simp

/-- **Dirac's operator on the separated spinor**: each component is a sum of a function of `r` times one of `θ`, over an eigenvalue of the twistor. -/
theorem dirac_kerrSpinor {q : Coord 4} (hq : q ∈ kerrDomain M a) (h1 : DifferentiableAt ℝ Rm (q 1)) (h2 : DifferentiableAt ℝ Rp (q 1)) (h3 : DifferentiableAt ℝ Sm (q 2))
    (h4 : DifferentiableAt ℝ Sp (q 2)) :
    dirac (kerrBL M a) (kerrFrame M a) gam4 (kerrSpinor a w k Rm Rp Sm Sp) q = fun s => phase w k q *
      ![1 / (Sig a (q 1) (q 2) : ℝ) * (rad1 M a w k Rp (q 1) * Sm (q 2) - Rm (q 1) * angM a w k Sp (q 2)),
        1 / rhoB a q * (rad0 M a w k Rm (q 1) * Sp (q 2) + Rp (q 1) * angP a w k Sm (q 2)),
        1 / rhoC a q * (rad0 M a w k Rm (q 1) * Sm (q 2) + Rp (q 1) * angM a w k Sp (q 2)),
        1 / (Sig a (q 1) (q 2) : ℝ) * (-(rad1 M a w k Rp (q 1) * Sp (q 2)) + Rm (q 1) * angP a w k Sm (q 2))] s := by
  have L := letters hq
  obtain ⟨dR, dQ⟩ := diff_rho a q
  have m1 : mode w k Rm Sm q = phase w k q * (Rm (q 1) * Sm (q 2)) := rfl
  have m2 : mode w k Rp Sp q = phase w k q * (Rp (q 1) * Sp (q 2)) := rfl
  have m3 : mode w k Rp Sm q = phase w k q * (Rp (q 1) * Sm (q 2)) := rfl
  have m4 : mode w k Rm Sp q = phase w k q * (Rm (q 1) * Sp (q 2)) := rfl
  have f0 : ∀ A, frameD M a A (fun x => kerrSpinor a w k Rm Rp Sm Sp x 0) q = _ := fun A => frameD_div (differentiableAt_mode h1 h3) dR L.R0 A
  have f1 : ∀ A, frameD M a A (fun x => kerrSpinor a w k Rm Rp Sm Sp x 1) q = _ := fun A => frameD_mode h2 h4 A
  have f2 : ∀ A, frameD M a A (fun x => kerrSpinor a w k Rm Rp Sm Sp x 2) q = _ := fun A => frameD_mode h2 h3 A
  have f3 : ∀ A, frameD M a A (fun x => kerrSpinor a w k Rm Rp Sm Sp x 3) q = _ := fun A =>
    frameD_div (f := fun x => -mode w k Rm Sp x) (differentiableAt_mode h1 h4).fun_neg dQ L.Q0 A
  have v0 : kerrSpinor a w k Rm Rp Sm Sp q 0 = mode w k Rm Sm q / rhoC a q := rfl
  have v1 : kerrSpinor a w k Rm Rp Sm Sp q 1 = mode w k Rp Sp q := rfl
  have v2 : kerrSpinor a w k Rm Rp Sm Sp q 2 = mode w k Rp Sm q := rfl
  have v3 : kerrSpinor a w k Rm Rp Sm Sp q 3 = -mode w k Rm Sp q / rhoB a q := rfl
  funext x
  rw [dirac_kerr hq]
  revert x
  refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [gam4, tC, Fin.sum_univ_four, of_apply, cons_val', cons_val, cons_val_zero, cons_val_one, cons_val_fin_one, empty_val', zero_mul, add_zero, zero_add, one_mul,
      neg_mul, f0, f1, f2, f3, v0, v1, v2, v3, m1, m2, m3, m4, frameD_neg, frameD_mode h1 h3, frameD_mode h1 h4, (frameD_rho q _).1, (frameD_rho q _).2, kerrFrame, eC, rad0, rad1, angM, angP, mul_zero]
  · have := row0 (w := w) (k := k) (u := Rm (q 1)) (v := Rp (q 1)) (v' := deriv Rp (q 1)) (x := Sm (q 2)) (y := Sp (q 2)) (y' := deriv Sp (q 2))
      L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c
    rw [← this]; ring
  · have := row1 (w := w) (k := k) (u := Rm (q 1)) (u' := deriv Rm (q 1)) (v := Rp (q 1)) (x := Sm (q 2)) (x' := deriv Sm (q 2)) (y := Sp (q 2))
      L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c
    rw [← this]; ring
  · have := row2 (w := w) (k := k) (u := Rm (q 1)) (u' := deriv Rm (q 1)) (v := Rp (q 1)) (x := Sm (q 2)) (y := Sp (q 2)) (y' := deriv Sp (q 2))
      L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c
    rw [← this]; ring
  · have := row3 (w := w) (k := k) (u := Rm (q 1)) (v := Rp (q 1)) (v' := deriv Rp (q 1)) (x := Sm (q 2)) (x' := deriv Sm (q 2)) (y := Sp (q 2))
      L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c
    rw [← this]; ring

/-! ## The separation -/

/-- Dirac's equation with the rest mass `μ` at a point, on the separated spinor, is four equations between products. -/
theorem dirac_eq_iff {q : Coord 4} (hq : q ∈ kerrDomain M a) (h1 : DifferentiableAt ℝ Rm (q 1)) (h2 : DifferentiableAt ℝ Rp (q 1)) (h3 : DifferentiableAt ℝ Sm (q 2))
    (h4 : DifferentiableAt ℝ Sp (q 2)) : dirac (kerrBL M a) (kerrFrame M a) gam4 (kerrSpinor a w k Rm Rp Sm Sp) q = μ • kerrSpinor a w k Rm Rp Sm Sp q ↔
      rad1 M a w k Rp (q 1) * Sm (q 2) - Rm (q 1) * angM a w k Sp (q 2) = μ * rhoB a q * (Rm (q 1) * Sm (q 2)) ∧
      rad0 M a w k Rm (q 1) * Sp (q 2) + Rp (q 1) * angP a w k Sm (q 2) = μ * rhoB a q * (Rp (q 1) * Sp (q 2)) ∧
      rad0 M a w k Rm (q 1) * Sm (q 2) + Rp (q 1) * angM a w k Sp (q 2) = μ * rhoC a q * (Rp (q 1) * Sm (q 2)) ∧
      -(rad1 M a w k Rp (q 1) * Sp (q 2)) + Rm (q 1) * angP a w k Sm (q 2) = -(μ * rhoC a q * (Rm (q 1) * Sp (q 2))) := by
  have L := letters hq
  have hp := phase_ne w k q
  have hR := L.R0
  have hQ := L.Q0
  rw [dirac_kerrSpinor hq h1 h2 h3 h4, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one, rho_mul a q]
  have m1 : mode w k Rm Sm q = phase w k q * (Rm (q 1) * Sm (q 2)) := rfl
  have m2 : mode w k Rp Sp q = phase w k q * (Rp (q 1) * Sp (q 2)) := rfl
  have m3 : mode w k Rp Sm q = phase w k q * (Rp (q 1) * Sm (q 2)) := rfl
  have m4 : mode w k Rm Sp q = phase w k q * (Rm (q 1) * Sp (q 2)) := rfl
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · show phase w k q * (1 / (rhoC a q * rhoB a q) * _) = μ * (mode w k Rm Sm q / rhoC a q) ↔ _
    rw [m1]
    constructor
    · intro h; field_simp at h; linear_combination h
    · intro h; rw [h]; field_simp
  · show phase w k q * (1 / rhoB a q * _) = μ * mode w k Rp Sp q ↔ _
    rw [m2]
    constructor
    · intro h; field_simp at h; linear_combination h
    · intro h; rw [h]; field_simp
  · show phase w k q * (1 / rhoC a q * _) = μ * mode w k Rp Sm q ↔ _
    rw [m3]
    constructor
    · intro h; field_simp at h; linear_combination h
    · intro h; rw [h]; field_simp
  · show phase w k q * (1 / (rhoC a q * rhoB a q) * _) = μ * (-mode w k Rm Sp q / rhoB a q) ↔ _
    rw [m4]
    constructor
    · intro h; field_simp at h; linear_combination h
    · intro h; rw [h]; field_simp

/-- **Dirac's equation around a spinning hole separates.** For `r ∈ I`, `θ ∈ J` the spinor `e^{−iwt} e^{ikφ} (R₋S₋/ρ, R₊S₊, R₊S₋, −R₋S₊/ρ̄)` solves Dirac's equation with the rest mass `μ` in the tree's Kerr
metric exactly when there is one constant `ℓ` with two ordinary equations in `r` and two in `θ`. -/
theorem dirac_separation {I J : Set ℝ} (hdom : ∀ q : Coord 4, q 1 ∈ I → q 2 ∈ J → q ∈ kerrDomain M a) (h1 : ∀ r ∈ I, DifferentiableAt ℝ Rm r)
    (h2 : ∀ r ∈ I, DifferentiableAt ℝ Rp r) (h3 : ∀ θ ∈ J, DifferentiableAt ℝ Sm θ) (h4 : ∀ θ ∈ J, DifferentiableAt ℝ Sp θ) {r₀ θ₀ : ℝ} (hr : r₀ ∈ I) (hθ : θ₀ ∈ J)
    (hr0 : Rp r₀ ≠ 0) (hθ0 : Sm θ₀ ≠ 0) :
    (∀ q : Coord 4, q 1 ∈ I → q 2 ∈ J → dirac (kerrBL M a) (kerrFrame M a) gam4 (kerrSpinor a w k Rm Rp Sm Sp) q = μ • kerrSpinor a w k Rm Rp Sm Sp q) ↔
      ∃ l : ℂ, (∀ r ∈ I, rad0 M a w k Rm r = (μ * r + Complex.I * l) * Rp r ∧ rad1 M a w k Rp r = (μ * r - Complex.I * l) * Rm r) ∧
        ∀ θ ∈ J, angM a w k Sp θ = -Complex.I * (l + μ * a * (Real.cos θ : ℝ)) * Sm θ ∧ angP a w k Sm θ = -Complex.I * (l - μ * a * (Real.cos θ : ℝ)) * Sp θ := by
  constructor
  · intro H
    have eqs : ∀ r ∈ I, ∀ θ ∈ J,
        rad1 M a w k Rp r * Sm θ - Rm r * angM a w k Sp θ = μ * (r + Complex.I * a * (Real.cos θ : ℝ)) * (Rm r * Sm θ) ∧
        rad0 M a w k Rm r * Sp θ + Rp r * angP a w k Sm θ = μ * (r + Complex.I * a * (Real.cos θ : ℝ)) * (Rp r * Sp θ) ∧
        rad0 M a w k Rm r * Sm θ + Rp r * angM a w k Sp θ = μ * (r - Complex.I * a * (Real.cos θ : ℝ)) * (Rp r * Sm θ) := fun r hr' θ hθ' => by
      have h := (dirac_eq_iff (q := ![0, r, θ, 0]) (hdom _ hr' hθ') (h1 r hr') (h2 r hr') (h3 θ hθ') (h4 θ hθ')).1 (H _ hr' hθ')
      exact ⟨h.1, h.2.1, h.2.2.1⟩
    set l : ℂ := -Complex.I * (rad0 M a w k Rm r₀ / Rp r₀ - μ * r₀) with hl
    have l0 : rad0 M a w k Rm r₀ = (μ * r₀ + Complex.I * l) * Rp r₀ := by
      rw [hl]; field_simp; linear_combination (rad0 M a w k Rm r₀ - Rp r₀ * μ * r₀) * Complex.I_sq
    have a1 : ∀ θ ∈ J, angM a w k Sp θ = -Complex.I * (l + μ * a * (Real.cos θ : ℝ)) * Sm θ := fun θ hθ' => by
      have h := (eqs r₀ hr θ hθ').2.2
      rw [l0] at h
      apply mul_left_cancel₀ hr0
      linear_combination h
    have b1 : ∀ r ∈ I, rad0 M a w k Rm r = (μ * r + Complex.I * l) * Rp r := fun r hr' => by
      have h := (eqs r hr' θ₀ hθ).2.2
      rw [a1 θ₀ hθ] at h
      apply mul_right_cancel₀ hθ0
      linear_combination h
    refine ⟨l, fun r hr' => ⟨b1 r hr', ?_⟩, fun θ hθ' => ⟨a1 θ hθ', ?_⟩⟩
    · have h := (eqs r hr' θ₀ hθ).1
      rw [a1 θ₀ hθ] at h
      apply mul_right_cancel₀ hθ0
      linear_combination h
    · have h := (eqs r₀ hr θ hθ').2.1
      rw [l0] at h
      apply mul_left_cancel₀ hr0
      linear_combination h
  · rintro ⟨l, hrad, hang⟩ q hq1 hq2
    obtain ⟨r1, r2⟩ := hrad _ hq1
    obtain ⟨t1, t2⟩ := hang _ hq2
    refine (dirac_eq_iff (hdom q hq1 hq2) (h1 _ hq1) (h2 _ hq1) (h3 _ hq2) (h4 _ hq2)).2 ?_
    rw [r1, r2, t1, t2, rhoB, rhoC]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end RH.DiracTwistor
