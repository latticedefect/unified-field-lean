import Vendor.Whole.Dec26.DiracTwistor.BoundPainleve

/-!
# Where the fine-structure constant enters

Tom, 2026-12-26: "that should tell you exactly about alpha", on the bound electron.

Give the hole a charge that attracts the electron, `α` the product of the two charges: `√α` from the electron and `√α` from what holds it. The potential is `−α r/Σ (dt − a sin²θ dφ)`, Coulomb's law seen from the complex place `(0, 0, ia)`
(`holeCharge`; its field without gravity is `hole_photon`). The charge's own pull on the metric is left out.

* **`diracCharged_kerrSpinor`**: the charge changes the two radial operators, `𝒟 ∓ i α r/Δ`, and does not touch the two angular ones. So the electron's constant `ℓ` does not know `α`, at any spin.
* **`charged_separation`**: two equations in `r` that know `α` and two in `θ` that do not give Dirac's equation with the charge.
* **`electron_bound`**: with the charge alone, no mass and no spin of the hole, for every half-integer `k` and every `0 < α < ℓ = |k| + ½` there is a state of finite size with the energy `μ √(1 − α²/ℓ²)` (`boundEnergy`): Sommerfeld's lowest level for that `ℓ`.
* **`alpha_of_bound`**: so there `α = ℓ √(1 − ω²/μ²)`.
* **`alpha_is_time`**: and Painlevé's time of `bound_painleve` at that energy is `c z = aμ · α/ℓ`.

**What it teaches.** The electron's constant and `α` are the two halves of one right-angled triangle: `ℓ² = α² + γ²`, with `ω/μ = γ/ℓ` and the rate of dying away over the rest mass `α/ℓ`. The constant says how `α` enters, and the formula ends where `α = ℓ`.
It does not say what `α` is: there is a state for every `α` in the range (`electron_bound`), so nothing in these equations picks `1/137`. And the variable of the bound electron's Painlevé equation, whose meaning was open, is `α`: the
distance from being free.

**Triviality check.** `electron_bound` is about the tree's own Dirac operator with the potential added, for a wave with the tree's own angular solutions (`allValue_iff`), and its size is an integral that is proved finite. `alpha_of_bound` and `alpha_is_time` are
algebra from `boundEnergy`. The formula is Sommerfeld's of 1916 and Dirac's and Darwin's and Gordon's of 1928; new here is the Lean, and the tie to Painlevé's variable. `alpha_is_time` puts the energy without spin into the plane `(aω, aμ)`:
to lowest order in the spin, since the spin moves the levels too.

What is not here: the other levels, `α ω/√(μ² − ω²) = n + √(ℓ² − α²)`; that there are no more; the charge together with a spin and no horizon (Kiessling and Tahvildar-Zadeh, arXiv:1505.05552); the value of `α`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.DiracTwistor

open Matrix Set Filter Topology MeasureTheory RH.GravityLaw RH.GravityLaw.Horizon RH.GravityLaw.KerrGeodesic RH.GravityLaw.KerrWave

/-! ## Dirac's operator with a charge -/

variable {M a α : ℝ} {w k μ l : ℂ} {Rm Rp Sm Sp : ℝ → ℂ}

/-- The electron's charge times the potential of the hole's charge, times `i`: `−i α r/Σ (dt − a sin²θ dφ)`, `α` the product of the two charges, attracting for `α > 0`. -/
def holeCharge (a α : ℝ) (q : Coord 4) : Fin 4 → ℂ :=
  ![-(Complex.I * α * (q 1 : ℝ) / (Sig a (q 1) (q 2) : ℝ)), 0, 0, Complex.I * α * (q 1 : ℝ) / (Sig a (q 1) (q 2) : ℝ) * (a * (Real.sin (q 2) : ℝ) ^ 2)]

/-- The potential along the four directions of the frame. -/
def frameCharge (M a α : ℝ) (A : Fin 4) (q : Coord 4) : ℂ := ∑ m, kerrFrame M a A q m * holeCharge a α q m

/-- Dirac's operator with the charge: every derivative gets the potential added. -/
def diracCharged (M a α : ℝ) (Ψ : Coord 4 → Fin 4 → ℂ) (q : Coord 4) : Fin 4 → ℂ :=
  dirac (kerrBL M a) (kerrFrame M a) gam4 Ψ q + ∑ A, gam4 A *ᵥ (frameCharge M a α A q • Ψ q)

/-- The potential is seen only along the two directions of light, and there it is a function of `r` over `Δ` or `Σ`. -/
theorem frameCharge_eq {q : Coord 4} (hq : q ∈ kerrDomain M a) :
    frameCharge M a α 0 q = -(Complex.I * α * (q 1 : ℝ) / (Del M a (q 1) : ℝ)) ∧ frameCharge M a α 1 q = -(Complex.I * α * (q 1 : ℝ) / (Sig a (q 1) (q 2) : ℝ)) ∧
      frameCharge M a α 2 q = 0 ∧ frameCharge M a α 3 q = 0 := by
  have L := letters hq
  have hS := L.S0
  have hD := L.D0
  have hs := L.s0
  have hR := L.R0
  have hQ := L.Q0
  have hS' := L.S'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [frameCharge, Fin.sum_univ_four] <;>
    simp only [kerrFrame, eC, holeCharge, of_apply, cons_val', cons_val, cons_val_zero, cons_val_one, cons_val_fin_one, empty_val', mul_zero, add_zero]
  · field_simp
    rw [hS']; ring
  · field_simp
    rw [hS']; ring
  · field_simp
    ring
  · field_simp
    ring

/-- The radial operators with the charge. -/
def radC0 (M a α : ℝ) (w k : ℂ) (R : ℝ → ℂ) (r : ℝ) : ℂ := rad0 M a w k R r - Complex.I * α * r / (Del M a r : ℝ) * R r
def radC1 (M a α : ℝ) (w k : ℂ) (R : ℝ → ℂ) (r : ℝ) : ℂ := rad1 M a w k R r + Complex.I * α * r * R r

/-- **The charge is only in the radial equations.** On the separated spinor Dirac's operator with the charge is the one without, with the two radial operators changed and the two angular ones not. -/
theorem diracCharged_kerrSpinor {q : Coord 4} (hq : q ∈ kerrDomain M a) (h1 : DifferentiableAt ℝ Rm (q 1)) (h2 : DifferentiableAt ℝ Rp (q 1)) (h3 : DifferentiableAt ℝ Sm (q 2))
    (h4 : DifferentiableAt ℝ Sp (q 2)) :
    diracCharged M a α (kerrSpinor a w k Rm Rp Sm Sp) q = fun s => phase w k q *
      ![1 / (Sig a (q 1) (q 2) : ℝ) * (radC1 M a α w k Rp (q 1) * Sm (q 2) - Rm (q 1) * angM a w k Sp (q 2)),
        1 / rhoB a q * (radC0 M a α w k Rm (q 1) * Sp (q 2) + Rp (q 1) * angP a w k Sm (q 2)),
        1 / rhoC a q * (radC0 M a α w k Rm (q 1) * Sm (q 2) + Rp (q 1) * angM a w k Sp (q 2)),
        1 / (Sig a (q 1) (q 2) : ℝ) * (-(radC1 M a α w k Rp (q 1) * Sp (q 2)) + Rm (q 1) * angP a w k Sm (q 2))] s := by
  have L := letters hq
  have hS := L.S0
  have hD := L.D0
  have hR := L.R0
  have hQ := L.Q0
  obtain ⟨c0, c1, c2, c3⟩ := frameCharge_eq (α := α) hq
  have v0 : kerrSpinor a w k Rm Rp Sm Sp q 0 = phase w k q * (Rm (q 1) * Sm (q 2)) / rhoC a q := rfl
  have v1 : kerrSpinor a w k Rm Rp Sm Sp q 1 = phase w k q * (Rp (q 1) * Sp (q 2)) := rfl
  have v2 : kerrSpinor a w k Rm Rp Sm Sp q 2 = phase w k q * (Rp (q 1) * Sm (q 2)) := rfl
  have v3 : kerrSpinor a w k Rm Rp Sm Sp q 3 = -(phase w k q * (Rm (q 1) * Sp (q 2))) / rhoB a q := rfl
  have E : (∑ A, gam4 A *ᵥ (frameCharge M a α A q • kerrSpinor a w k Rm Rp Sm Sp q)) =
      ![Complex.I * α * (q 1 : ℝ) / (Sig a (q 1) (q 2) : ℝ) * kerrSpinor a w k Rm Rp Sm Sp q 2, Complex.I * α * (q 1 : ℝ) / (Del M a (q 1) : ℝ) * kerrSpinor a w k Rm Rp Sm Sp q 3,
        -(Complex.I * α * (q 1 : ℝ) / (Del M a (q 1) : ℝ) * kerrSpinor a w k Rm Rp Sm Sp q 0), -(Complex.I * α * (q 1 : ℝ) / (Sig a (q 1) (q 2) : ℝ) * kerrSpinor a w k Rm Rp Sm Sp q 1)] := by
    rw [Fin.sum_univ_four, c0, c1, c2, c3]
    funext x
    revert x
    refine all4 ?_ ?_ ?_ ?_ <;> simp [gam4, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [diracCharged, E, dirac_kerrSpinor hq h1 h2 h3 h4]
  funext x
  revert x
  refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [Pi.add_apply, cons_val', cons_val, cons_val_zero, cons_val_one, cons_val_fin_one, v0, v1, v2, v3, radC0, radC1] <;> field_simp <;> ring

/-- **Dirac's equation with the charge**, from two equations in `r` that know the charge and two in `θ` that do not. -/
theorem charged_separation {q : Coord 4} (hq : q ∈ kerrDomain M a) (h1 : DifferentiableAt ℝ Rm (q 1)) (h2 : DifferentiableAt ℝ Rp (q 1)) (h3 : DifferentiableAt ℝ Sm (q 2))
    (h4 : DifferentiableAt ℝ Sp (q 2)) (r1 : radC0 M a α w k Rm (q 1) = (μ * (q 1 : ℝ) + Complex.I * l) * Rp (q 1))
    (r2 : radC1 M a α w k Rp (q 1) = (μ * (q 1 : ℝ) - Complex.I * l) * Rm (q 1)) (t1 : angM a w k Sp (q 2) = -Complex.I * (l + μ * a * (Real.cos (q 2) : ℝ)) * Sm (q 2))
    (t2 : angP a w k Sm (q 2) = -Complex.I * (l - μ * a * (Real.cos (q 2) : ℝ)) * Sp (q 2)) :
    diracCharged M a α (kerrSpinor a w k Rm Rp Sm Sp) q = μ • kerrSpinor a w k Rm Rp Sm Sp q := by
  have L := letters hq
  have hR := L.R0
  have hQ := L.Q0
  rw [diracCharged_kerrSpinor hq h1 h2 h3 h4, r1, r2, t1, t2, rho_mul]
  have v0 : kerrSpinor a w k Rm Rp Sm Sp q 0 = phase w k q * (Rm (q 1) * Sm (q 2)) / rhoC a q := rfl
  have v1 : kerrSpinor a w k Rm Rp Sm Sp q 1 = phase w k q * (Rp (q 1) * Sp (q 2)) := rfl
  have v2 : kerrSpinor a w k Rm Rp Sm Sp q 2 = phase w k q * (Rp (q 1) * Sm (q 2)) := rfl
  have v3 : kerrSpinor a w k Rm Rp Sm Sp q 3 = -(phase w k q * (Rm (q 1) * Sp (q 2))) / rhoB a q := rfl
  have eB : rhoB a q = (q 1 : ℝ) + Complex.I * a * (Real.cos (q 2) : ℝ) := rfl
  have eC' : rhoC a q = (q 1 : ℝ) - Complex.I * a * (Real.cos (q 2) : ℝ) := rfl
  funext x
  revert x
  refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [Pi.smul_apply, smul_eq_mul, cons_val', cons_val, cons_val_zero, cons_val_one, cons_val_fin_one, v0, v1, v2, v3]
  · rw [show (μ * (q 1 : ℝ) - Complex.I * l) * Rm (q 1) * Sm (q 2) - Rm (q 1) * (-Complex.I * (l + μ * a * (Real.cos (q 2) : ℝ)) * Sm (q 2)) = μ * rhoB a q * (Rm (q 1) * Sm (q 2)) by rw [eB]; ring]
    field_simp
  · rw [show (μ * (q 1 : ℝ) + Complex.I * l) * Rp (q 1) * Sp (q 2) + Rp (q 1) * (-Complex.I * (l - μ * a * (Real.cos (q 2) : ℝ)) * Sp (q 2)) = μ * rhoB a q * (Rp (q 1) * Sp (q 2)) by rw [eB]; ring]
    field_simp
  · rw [show (μ * (q 1 : ℝ) + Complex.I * l) * Rp (q 1) * Sm (q 2) + Rp (q 1) * (-Complex.I * (l + μ * a * (Real.cos (q 2) : ℝ)) * Sm (q 2)) = μ * rhoC a q * (Rp (q 1) * Sm (q 2)) by rw [eC']; ring]
    field_simp
  · rw [show -((μ * (q 1 : ℝ) - Complex.I * l) * Rm (q 1) * Sp (q 2)) + Rm (q 1) * (-Complex.I * (l - μ * a * (Real.cos (q 2) : ℝ)) * Sp (q 2)) = -(μ * rhoC a q * (Rm (q 1) * Sp (q 2))) by rw [eC']; ring]
    field_simp

/-! ## The electron bound to a charge without a horizon -/

/-- `r^γ e^{−λr}`. -/
def shell (γ lam r : ℝ) : ℝ := r ^ γ * Real.exp (-lam * r)

theorem shell_deriv (γ lam : ℝ) {r : ℝ} (hr : 0 < r) : HasDerivAt (shell γ lam) ((γ / r - lam) * shell γ lam r) r := by
  have h1 := Real.hasDerivAt_rpow_const (p := γ) (Or.inl hr.ne')
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-lam * x)) (Real.exp (-lam * r) * (-lam * 1)) r := ((hasDerivAt_id' r).const_mul (-lam)).exp
  refine (h1.mul h2).congr_deriv ?_
  rw [Real.rpow_sub_one hr.ne', shell]
  field_simp
  ring

/-- The two radial waves of the lowest bound state. -/
def groundM (γ lam : ℝ) (r : ℝ) : ℂ := (shell γ lam r : ℝ)
def groundP (γ lam ω μ : ℝ) (r : ℝ) : ℂ := -((lam + Complex.I * ω) / μ) * ((shell γ lam r / r : ℝ) : ℂ)

theorem groundP_diff (γ lam ω μ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (groundP γ lam ω μ) (-((lam + Complex.I * ω) / μ) * ((((γ / r - lam) * shell γ lam r * r - shell γ lam r) / r ^ 2 : ℝ) : ℂ)) r := by
  have h := ((shell_deriv γ lam hr).div (hasDerivAt_id' r) hr.ne').ofReal_comp.const_mul (-(((lam : ℂ) + Complex.I * ω) / μ))
  refine h.congr_deriv ?_
  rw [mul_one]

/-- **The radial pair with the charge has an exact solution** when `αμ = λℓ`, `γμ = ωℓ` and `λ² + ω² = μ²`. -/
theorem ground_radial {γ lam ω μ α ℓ : ℝ} (k : ℂ) (hμ : μ ≠ 0) (h1 : α * μ = lam * ℓ) (h2 : γ * μ = ω * ℓ) (h3 : lam ^ 2 + ω ^ 2 = μ ^ 2) {r : ℝ} (hr : 0 < r) :
    radC0 0 0 α ω k (groundM γ lam) r = (μ * (r : ℝ) + Complex.I * (ℓ : ℝ)) * groundP γ lam ω μ r ∧
      radC1 0 0 α ω k (groundP γ lam ω μ) r = (μ * (r : ℝ) - Complex.I * (ℓ : ℝ)) * groundM γ lam r := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hμ' : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ
  have e1 : (α : ℂ) * μ = lam * ℓ := by exact_mod_cast h1
  have e2 : (γ : ℂ) * μ = ω * ℓ := by exact_mod_cast h2
  have e3 : (lam : ℂ) ^ 2 + (ω : ℂ) ^ 2 = (μ : ℂ) ^ 2 := by exact_mod_cast h3
  have e4 : (lam : ℂ) * γ = ω * α := by
    apply mul_right_cancel₀ hμ'
    linear_combination (lam : ℂ) * e2 - (ω : ℂ) * e1
  have e5 : (lam : ℂ) * α + ω * γ = μ * ℓ := by
    apply mul_right_cancel₀ hμ'
    linear_combination (lam : ℂ) * e1 + (ω : ℂ) * e2 + (ℓ : ℂ) * e3
  have hD : ((Del 0 0 r : ℝ) : ℂ) = (r : ℂ) ^ 2 := by unfold Del; push_cast; ring
  have d0 : deriv (groundM γ lam) r = (((γ / r - lam) * shell γ lam r : ℝ) : ℂ) := (shell_deriv γ lam hr).ofReal_comp.deriv
  have d1 := (groundP_diff γ lam ω μ hr).deriv
  constructor
  · rw [radC0, rad0, d0, hD, groundM, groundP]
    push_cast
    field_simp
    linear_combination (r : ℂ) * (shell γ lam r : ℂ) * (e2 - Complex.I * e1) + (r : ℂ) * (shell γ lam r : ℂ) * ω * ℓ * Complex.I_sq
  · rw [radC1, rad1, d1, hD, groundM, groundP]
    push_cast
    field_simp
    linear_combination -((r : ℂ) * (shell γ lam r : ℂ)) * e4 - Complex.I * (r : ℂ) * (shell γ lam r : ℂ) * e5 + (r : ℂ) ^ 2 * (shell γ lam r : ℂ) * e3 -
      ((r : ℂ) * (shell γ lam r : ℂ) * ω * α + (r : ℂ) ^ 2 * (shell γ lam r : ℂ) * ω ^ 2) * Complex.I_sq

/-- The waves have a finite size: the electron stays. -/
theorem ground_finite {γ lam ω μ : ℝ} (hγ : 0 ≤ γ) (hl : 0 < lam) (hμ : 0 < μ) (h3 : lam ^ 2 + ω ^ 2 = μ ^ 2) :
    IntegrableOn (fun r => ‖groundM γ lam r‖ ^ 2 + r ^ 2 * ‖groundP γ lam ω μ r‖ ^ 2) (Ioi 0) := by
  have h := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2 * γ) (b := 2 * lam) (by linarith) one_pos (by linarith)).const_mul 2
  refine IntegrableOn.congr_fun h (fun r hr => ?_) measurableSet_Ioi
  have hr : 0 < r := hr
  have hn : ‖((lam : ℂ) + Complex.I * ω)‖ ^ 2 = μ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; linarith
  have e1 : ‖groundP γ lam ω μ r‖ ^ 2 = (shell γ lam r / r) ^ 2 := by
    rw [groundP, norm_mul, norm_neg, norm_div, mul_pow, div_pow, hn, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    field_simp
  have e2 : shell γ lam r ^ 2 = r ^ (2 * γ) * Real.exp (-(2 * lam) * r ^ (1 : ℝ)) := by
    rw [shell, mul_pow, ← Real.rpow_mul_natCast hr.le, ← Real.exp_nat_mul, Real.rpow_one]
    congr 2 <;> push_cast <;> ring
  show 2 * (r ^ (2 * γ) * Real.exp (-(2 * lam) * r ^ (1 : ℝ))) = ‖groundM γ lam r‖ ^ 2 + r ^ 2 * ‖groundP γ lam ω μ r‖ ^ 2
  rw [e1, groundM, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← e2]
  field_simp
  ring

/-- The energy of the lowest state bound by the charge `α` when the electron's constant is `ℓ`. -/
def boundEnergy (μ α ℓ : ℝ) : ℝ := μ * √(1 - (α / ℓ) ^ 2)

/-- **An electron bound to a charge.** Around a charge with no hole, for every half-integer `k` and every `α` between `0` and the constant `|k| + ½`, there is a wave that solves Dirac's equation with the charge everywhere off the axis,
with the energy `μ √(1 − α²/(|k| + ½)²)`, and has a finite size. -/
theorem electron_bound {k μ α : ℝ} {m : ℕ} (hk : |k| = m + 1 / 2) (hμ : 0 < μ) (h0 : 0 < α) (h1 : α < |k| + 1 / 2) :
    ∃ Rm Rp Sm Sp : ℝ → ℂ, AngSol 0 (boundEnergy μ α (|k| + 1 / 2) : ℝ) k μ ((|k| + 1 / 2 : ℝ) : ℂ) Sm Sp ∧ (∀ r, 0 < r → Rm r ≠ 0) ∧
      IntegrableOn (fun r => ‖Rm r‖ ^ 2 + r ^ 2 * ‖Rp r‖ ^ 2) (Ioi 0) ∧
      ∀ q : Coord 4, 0 < q 1 → q 2 ∈ Ioo 0 Real.pi →
        diracCharged 0 0 α (kerrSpinor 0 (boundEnergy μ α (|k| + 1 / 2) : ℝ) k Rm Rp Sm Sp) q = (μ : ℂ) • kerrSpinor 0 (boundEnergy μ α (|k| + 1 / 2) : ℝ) k Rm Rp Sm Sp q := by
  set ℓ : ℝ := |k| + 1 / 2 with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  set ω : ℝ := boundEnergy μ α ℓ with hω
  set lam : ℝ := μ * (α / ℓ) with hlam
  set γ : ℝ := ℓ * √(1 - (α / ℓ) ^ 2) with hγ
  have hq : α / ℓ < 1 := (div_lt_one hℓ0).2 h1
  have hq0 : 0 < α / ℓ := div_pos h0 hℓ0
  have hs : √(1 - (α / ℓ) ^ 2) ^ 2 = 1 - (α / ℓ) ^ 2 := Real.sq_sqrt (by nlinarith)
  have r1 : α * μ = lam * ℓ := by rw [hlam]; field_simp
  have r2 : γ * μ = ω * ℓ := by rw [hγ, hω, boundEnergy]; ring
  have r3 : lam ^ 2 + ω ^ 2 = μ ^ 2 := by rw [hlam, hω, boundEnergy, mul_pow, mul_pow, hs]; ring
  have hval : ((ℓ : ℝ) : ℂ) = allValue k 0 (0 * ω, 0 * μ) := by
    rw [zero_mul, zero_mul, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, allValue_zero hk, whole, if_pos le_rfl, hℓ]; push_cast; ring
  obtain ⟨Sm, Sp, hA⟩ := (allValue_iff hk 0 ω μ (ℓ : ℂ)).2 ⟨0, hval⟩
  refine ⟨groundM γ lam, groundP γ lam ω μ, Sm, Sp, hA, fun r hr => ?_, ground_finite (by positivity) (by positivity) hμ r3, fun q hr hθ => ?_⟩
  · have : 0 < shell γ lam r := mul_pos (Real.rpow_pos_of_pos hr _) (Real.exp_pos _)
    exact Complex.ofReal_ne_zero.2 this.ne'
  · have hS : Sig 0 (q 1) (q 2) ≠ 0 := by unfold Sig; positivity
    have hDel : Del 0 0 (q 1) ≠ 0 := by
      have h2 : Del 0 0 (q 1) = q 1 ^ 2 := by unfold Del; ring
      rw [h2]; positivity
    have hdom : q ∈ kerrDomain 0 0 := ⟨hS, hDel, (Real.sin_pos_of_mem_Ioo hθ).ne'⟩
    obtain ⟨p1, p2⟩ := ground_radial (k : ℂ) hμ.ne' r1 r2 r3 hr
    exact charged_separation hdom (shell_deriv γ lam hr).ofReal_comp.differentiableAt (groundP_diff γ lam ω μ hr).differentiableAt (hA.diffm _ hθ) (hA.diffp _ hθ)
      p1 p2 (hA.eqm _ hθ) (hA.eqp _ hθ)

/-- **What the constant says about `α`**: in that state `α` is the constant times `√(1 − ω²/μ²)`. -/
theorem alpha_of_bound {μ α ℓ : ℝ} (hμ : 0 < μ) (h0 : 0 ≤ α) (h1 : α ≤ ℓ) (hℓ : 0 < ℓ) : α = ℓ * √(1 - (boundEnergy μ α ℓ / μ) ^ 2) := by
  have hq : α / ℓ ≤ 1 := (div_le_one hℓ).2 h1
  have hq0 : 0 ≤ α / ℓ := div_nonneg h0 hℓ.le
  rw [boundEnergy, mul_div_cancel_left₀ _ hμ.ne', Real.sq_sqrt (by nlinarith), sub_sub_cancel, Real.sqrt_sq hq0]
  field_simp

/-- **`α` is the time in Painlevé's equation.** At the energy of that state the point `(aω, aμ)` has `c z = aμ · α/ℓ`: the time of `bound_painleve` is `α`, over the constant, times the spin times the rest mass. -/
theorem alpha_is_time {a μ α ℓ c z w : ℝ} (ha : 0 < a) (hμ : 0 < μ) (h0 : 0 ≤ α) (h1 : α ≤ ℓ) (hℓ : 0 < ℓ) (hc : 0 < c) (hz : 0 < z) (hw : w ≠ 0)
    (h : boundPt c z w = (a * boundEnergy μ α ℓ, a * μ)) : c * z = a * μ * (α / ℓ) := by
  have hq : α / ℓ ≤ 1 := (div_le_one hℓ).2 h1
  have hq0 : 0 ≤ α / ℓ := div_nonneg h0 hℓ.le
  have h2 := boundPt_sq c z hw
  rw [h, boundEnergy] at h2
  have hs : √(1 - (α / ℓ) ^ 2) ^ 2 = 1 - (α / ℓ) ^ 2 := Real.sq_sqrt (by nlinarith)
  have h3 : (c * z) ^ 2 = (a * μ * (α / ℓ)) ^ 2 := by
    have : (a * μ) ^ 2 - (a * (μ * √(1 - (α / ℓ) ^ 2))) ^ 2 = c ^ 2 * z ^ 2 := h2
    linear_combination -this - a ^ 2 * μ ^ 2 * hs
  exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h3

end RH.DiracTwistor
