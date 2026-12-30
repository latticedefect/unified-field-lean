import Vendor.Whole.Dec30.ThesisDirac.CurvatureGap

/-!
# The gap with Wilson's term switched on, in every field of light and colour

Tom, 2026-12-30: "Prove the gap with Wilson's term on, correct the page, and cite your notes". Thirteenth file of the folder.

**Where it was.** Tom's notes on chapter 10 have Wilson's term on this lattice (`review_checks_2026-09-26/sequential_sol/fcc_wilson_completion.py`), and with unitary links (`review_checks_2026-10-02/projected_fcc_gauge_vertex_audit.md`), on a finite piece of the lattice in four dimensions with a diagonal that follows the neighbours a site has (`elser_window_wilson_dirac_ward_audit.md`), and on the
whole of that lattice (`review_checks_2026-10-04/D4_WILSON_MASS_COUNTERTERM.md`). In Lean: `wil`, `step`, `linkHop` in this folder, and on the hypercubic lattice `RH.QuarkPair.dirac_invertible`: with `m > 0` and `r ≥ 0` Wilson's operator can be inverted in every field. What is here is the same mechanism for the energy, on the face-centred lattice, with the mass that the network's curvature makes.

* `excess`: what a field has more than its neighbours, `Σ w(φ(x) − φ(x + v))`. **`wilson_is_hop`**: Wilson's term is `r/8a` times it. **`excess_square`**, `excess_nonneg`: twice its mean is `Σ w|φ(x) − φ(x + v)|²`. `linkExcess`, **`linkExcess_nonneg`**: the same with links, `Σ|ψ(x) − Uψ(x + v)|²`.
* **`gap_with_wilson`**, **`curvature_gap_wilson`**: the electron of `CurvatureGap.lean`, with all 15 cells in every site and any weights `≥ 0` on the bonds, keeps its gap on the golden plane with Wilson's term on, if the term has the sign of the mass, `r ≤ 0`.
* **`wrong_sign_closes`**, **`curvature_gap_lost`**: with the other sign it need not. At the spacing `2√5/(5 + h)` the strength `r = 4h/(3(5 + h))` closes the gap exactly.
* **`site_chain`**: the step of the golden plane on Dirac's four components is a number, a `γ⁵` and `(γ − α)/√5` of `γ⁰`.
* **`gap_in_every_field`**, **`curvature_gap_in_every_field`**: with `r ≤ 0` and the links of any `U(n)` on the bonds, so with light, with colour, with both: after one step `h` of the network's Ricci flow no energy is nearer to `−½ + h/6` than `2h/(3√5)`, at any spacing.

**What it teaches.** Wilson's term counts how much a field differs from what its neighbours send, so it has one sign in every field. Taken between `γ⁰ψ` and `ψ` the motion has no real part, and what is left is the mass and Wilson's term. If the two have one sign, neither light nor colour nor the lattice can use up the mass that the curvature made. If they have not, the lattice alone can.

**Triviality check.** The argument is a standard one for Wilson's operator, and the number `2h/(3√5)` is that of `CurvatureMass.lean`. The bound is reached without links and without Wilson's term (`curvature_gap_reached`); with them it need not be.
**Put in:** what `CurvatureGap.lean` lists, but for Wilson's term, and the sign of `r`: nothing here says which one the world has. The notes take `r > 0`, and `OneWilson.lean` has `r = 3` with a bare mass that is not positive; there it is a window that keeps the mass, and not the sign. In the statements with links only the golden plane is there, not the other 13 waves, and the links are given: they have no
energy of their own.
**Tested outside Lean**: 32 sites with the 15 cells in each and random weights; 32 sites with random links of `U(1)` and `U(3)`, and with links near 1. For `r ≤ 0` the bound holds in every run. With random links it holds for both signs, far from the bound; with links near 1 the sign shows: at the spacing and the strength of `curvature_gap_lost`, `h = 0.6`, the least distance is `0.001` for `U(3)` links within about `0.05` of 1, and `0.355` with the sign of the mass,
against the bound `0.179`. On the infinite lattice with the links 1 and `r = +1` the gap is closed for the spacings from `0.2221` to `0.2236`, and comes back to `2h/(3√5)` as the cells get small.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix RH.MeasurementFrobenius RH.Connect.BrandtGolden RH.ChemicalPotential RH.RicciMirror RH.DiracTwistor
open Thermo47 (cuboct)
attribute [-instance] Classical.decEq Classical.propDecidable

variable {X : Type*} [AddCommGroup X]

/-! ## Wilson's term, as the difference between a site and its neighbours -/

/-- `Σ_v w(x, v)(φ(x) − φ(x + v))`: what a field has more than its neighbours, each bond with its weight. Wilson's term is this times `r/8A`. -/
def excess (d : ℤ × ℤ × ℤ → X) (w : X → ℤ × ℤ × ℤ → ℝ) (φ : X → Matrix (Fin 2) (Fin 2) ℂ) (x : X) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ v ∈ cuboct, (w x v : ℂ) • (φ x - φ (x + d v))

/-- The electron of `CurvatureGap.lean` with Wilson's term of the strength `r`. -/
def wholeWilson (d : ℤ × ℤ × ℤ → X) (a r : ℝ) (w : X → ℤ × ℤ × ℤ → ℝ) (T : Matrix (Fin 15) (Fin 15) ℝ) (ψ : X → Matrix (Fin 15) (Fin 2) ℂ) (x : X) : Matrix (Fin 15) (Fin 2) ℂ :=
  whole d a w T ψ x + ((r / (8 * a) : ℝ) : ℂ) • ∑ v ∈ cuboct, (w x v : ℂ) • (((1 / 2 : ℂ) • (planeC * toC gX * planeCᵀ)) * (ψ x - ψ (x + d v)))

/-- With all weights 1 this is the hop of `FccLinks.lean` with its Wilson term, in the frame of the golden plane. -/
theorem wilson_is_hop (d : ℤ × ℤ × ℤ → X) (a r : ℝ) (φ : X → Matrix (Fin 2) (Fin 2) ℂ) (x : X) :
    linkHop d a r 0 (fun _ _ => (1 : Matrix Unit Unit ℂ)) (fun y => clock4 tilt * four (φ y)) x =
      clock4 tilt * four (motion d a (fun _ _ => 1) φ x + ((r / (8 * a) : ℝ) : ℂ) • (toC gX * excess d (fun _ _ => 1) φ x)) := by
  have h1 : clock4 tilt * clock4 (-tilt) = 1 := clock4_mul_neg tilt
  have g0 : gam 0 * clock4 tilt = clock4 tilt * tens (toC gX) 1 := by
    have : clock4 tilt * gold 0 = gam 0 * clock4 tilt := by
      rw [← gold_eq 0]; simp only [← Matrix.mul_assoc]; rw [h1, Matrix.one_mul]
    exact this.symm
  have hs : ∀ v, step a r v = step a 0 v - ((r / (8 * a) : ℝ) : ℂ) • gam 0 := fun v => by
    simp only [step, Complex.ofReal_zero, zero_div, zero_smul, sub_zero]; push_cast; rfl
  have fa : ∀ M N : Matrix (Fin 2) (Fin 2) ℂ, four (M + N) = four M + four N := fun M N => by ext i u; simp [four]
  have fs : ∀ (s : Finset (ℤ × ℤ × ℤ)) (f : ℤ × ℤ × ℤ → Matrix (Fin 2) (Fin 2) ℂ), four (∑ v ∈ s, f v) = ∑ v ∈ s, four (f v) := fun s f => by
    ext i u; simp [four, Matrix.sum_apply]
  have fm : ∀ (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ), four (c • M) = c • four M := fun c M => by ext i u; simp [four]
  have fd : ∀ M N : Matrix (Fin 2) (Fin 2) ℂ, four (M - N) = four M - four N := fun M N => by ext i u; simp [four]
  have hm := motion_is_hop d a (fun _ _ => (1 : ℝ)) φ x
  have card : (cuboct.card : ℂ) = 12 := by have : cuboct.card = 12 := by decide
                                           rw [this]; norm_num
  have t1 : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, gam 0 * (clock4 tilt * four M) = clock4 tilt * four (toC gX * M) := fun M => by
    rw [← Matrix.mul_assoc, g0, Matrix.mul_assoc, tens_four, Matrix.transpose_one, Matrix.mul_one]
  rw [fa, Matrix.mul_add, ← hm, fm, excess, Matrix.mul_sum, fs]
  simp only [linkHop, hs, Matrix.sub_mul, Finset.sum_sub_distrib, Complex.ofReal_one, one_smul, Matrix.transpose_one, Matrix.mul_one, Matrix.smul_mul, t1, Matrix.mul_sub, fd,
    Finset.sum_const, zero_div, mul_zero, add_zero, Complex.ofReal_zero, zero_smul, zero_add, Matrix.mul_smul, Matrix.mul_sum, smul_sub, ← Finset.smul_sum]
  rw [← Nat.cast_smul_eq_nsmul ℂ, card]
  push_cast
  module

theorem wilson_plane {T : Matrix (Fin 15) (Fin 15) ℝ} {C : Matrix (Fin 2) (Fin 2) ℝ} (hT : T * plane = plane * C) (d : ℤ × ℤ × ℤ → X) (a r : ℝ) (w : X → ℤ × ℤ × ℤ → ℝ) (φ : X → Matrix (Fin 2) (Fin 2) ℂ) (x : X) :
    wholeWilson d a r w T (fun y => planeC * φ y) x = planeC * (motion d a w φ x + toC C * φ x + ((r / (8 * a) : ℝ) : ℂ) • (toC gX * excess d w φ x)) := by
  have e : ∀ v, ((1 / 2 : ℂ) • (planeC * toC gX * planeCᵀ)) * (planeC * φ x - planeC * φ (x + d v)) = planeC * (toC gX * (φ x - φ (x + d v))) := fun v => by
    rw [← Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_assoc (planeC * toC gX) planeCᵀ, ← Matrix.mul_assoc planeCᵀ planeC, planeC_gram, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    norm_num
  rw [wholeWilson, whole_plane hT, Matrix.mul_add planeC (motion d a w φ x + _), Matrix.mul_smul, excess]
  congr 2
  simp only [Matrix.mul_sum, Matrix.mul_smul]
  exact Finset.sum_congr rfl fun v _ => by rw [e]

theorem planeC_inj {M N : Matrix (Fin 2) (Fin 2) ℂ} (h : planeC * M = planeC * N) : M = N := by
  have h' := congrArg (planeCᵀ * ·) h
  beta_reduce at h'
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, planeC_gram, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at h'
  exact smul_right_injective _ (two_ne_zero (α := ℂ)) h'

/-! ## The excess is never negative -/

variable [Fintype X]

theorem pair2_conj (φ χ : X → Matrix (Fin 2) (Fin 2) ℂ) : pair2 χ φ = star (pair2 φ χ) := by
  simp only [pair2, star_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- **`2⟨φ, excess φ⟩` is the sum over the bonds of the weight times the square of the difference.** -/
theorem excess_square {d : ℤ × ℤ × ℤ → X} (hd : ∀ v, d (-v) = -d v) {w : X → ℤ × ℤ × ℤ → ℝ} (hw : ∀ x, ∀ v ∈ cuboct, w (x + d v) (-v) = w x v) (φ : X → Matrix (Fin 2) (Fin 2) ℂ) :
    2 * pair2 φ (excess d w φ) = ((∑ x, ∑ v ∈ cuboct, w x v * ∑ i, ∑ j, ‖(φ x - φ (x + d v)) j i‖ ^ 2 : ℝ) : ℂ) := by
  have hneg : ∀ v ∈ cuboct, -v ∈ cuboct := by decide +kernel
  have one : pair2 φ (excess d w φ) = ∑ x, ∑ v ∈ cuboct, (w x v : ℂ) * ((φ x)ᴴ * (φ x - φ (x + d v))).trace := by
    simp only [pair2, excess, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have two : pair2 φ (excess d w φ) = ∑ x, ∑ v ∈ cuboct, (w x v : ℂ) * ((φ (x + d v))ᴴ * (φ (x + d v) - φ x)).trace := by
    rw [one, Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := cuboct)]
    refine Finset.sum_nbij' (fun v => -v) (fun v => -v) hneg hneg (by simp) (by simp) fun v hv => ?_
    refine Fintype.sum_equiv (Equiv.addRight (d v)) _ _ fun x => ?_
    simp only [Equiv.coe_addRight, hw x v hv, hd, add_neg_cancel_right]
  rw [two_mul]
  nth_rw 1 [one]
  rw [two, ← Finset.sum_add_distrib]
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  have t := trace_self (φ x - φ (x + d v))
  push_cast at t
  rw [← t, ← mul_add, ← Matrix.trace_add]
  congr 2
  rw [Matrix.conjTranspose_sub, Matrix.sub_mul, ← neg_sub (φ x) (φ (x + d v)), Matrix.mul_neg]; abel

theorem excess_nonneg {d : ℤ × ℤ × ℤ → X} (hd : ∀ v, d (-v) = -d v) {w : X → ℤ × ℤ × ℤ → ℝ} (hw : ∀ x, ∀ v ∈ cuboct, w (x + d v) (-v) = w x v) (h0 : ∀ x, ∀ v ∈ cuboct, 0 ≤ w x v)
    (φ : X → Matrix (Fin 2) (Fin 2) ℂ) : ∃ s : ℝ, 0 ≤ s ∧ pair2 φ (excess d w φ) = (s : ℂ) := by
  refine ⟨(∑ x, ∑ v ∈ cuboct, w x v * ∑ i, ∑ j, ‖(φ x - φ (x + d v)) j i‖ ^ 2) / 2, ?_, ?_⟩
  · exact div_nonneg (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun v hv => mul_nonneg (h0 x v hv) (by positivity)) (by norm_num)
  · have := excess_square hd hw φ
    rw [Complex.ofReal_div, ← this]; push_cast; ring

/-! ## The gap with Wilson's term -/

/-- The last step of both proofs: if the mean `q` of an energy `e` is a mass and something of the same sign, and `q` is at most one, the energy is at least the mass. -/
theorem mean_bound {n s m ρ e q : ℝ} (hn : 0 < n) (hs : 0 ≤ s) (hmρ : 0 ≤ m * ρ) (main : e * q = m * n + ρ * s) (small : |q| ≤ n) : |m| ≤ |e| := by
  have one : |m| * n ≤ |m * n + ρ * s| := by
    rw [show |m| * n = |m * n| by rw [abs_mul, abs_of_pos hn]]
    refine sq_le_sq.1 ?_
    nlinarith [mul_nonneg hn.le (mul_nonneg hmρ hs), sq_nonneg (ρ * s)]
  have key : |m| * n ≤ |e| * n := by
    calc |m| * n ≤ |m * n + ρ * s| := one
      _ = |e| * |q| := by rw [← main, abs_mul]
      _ ≤ |e| * n := mul_le_mul_of_nonneg_left small (abs_nonneg _)
  exact le_of_mul_le_mul_right key hn

/-- **The gap stays when Wilson's term is there**, if the term has the sign of the mass: on every finite lattice, for all weights between the sites that are not negative and the same both ways, at every spacing. Every energy of the electron on the golden plane is at least `|γ − α|/√5` away from `−γ/2`. -/
theorem gap_with_wilson {T : Matrix (Fin 15) (Fin 15) ℝ} {α γ : ℝ} (hT : T * plane = plane * chain α γ) {d : ℤ × ℤ × ℤ → X} (hd : ∀ v, d (-v) = -d v) {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r * (γ - α))
    {w : X → ℤ × ℤ × ℤ → ℝ} (hw : ∀ x, ∀ v ∈ cuboct, w (x + d v) (-v) = w x v) (hw0 : ∀ x, ∀ v ∈ cuboct, 0 ≤ w x v) {φ : X → Matrix (Fin 2) (Fin 2) ℂ} (hφ : φ ≠ 0) {E : ℝ}
    (hE : ∀ x, wholeWilson d a r w T (fun y => planeC * φ y) x = (E : ℂ) • (planeC * φ x)) : |γ - α| / Real.sqrt 5 ≤ |E + γ / 2| := by
  set b : ℝ := (4 * α + γ) / 2 * (Real.sqrt 5)⁻¹
  set m : ℝ := (γ - α) * (Real.sqrt 5)⁻¹ with hm
  set e : ℝ := E + γ / 2 with he
  set ρ : ℝ := r / (8 * a) with hρ
  have h5 : 0 < (Real.sqrt 5)⁻¹ := by positivity
  have hc : toC (chain α γ) = ((-(γ / 2) : ℝ) : ℂ) • 1 + (b : ℂ) • toC gZ + (m : ℂ) • toC gX := by
    rw [chain_split]; ext i j; fin_cases i <;> fin_cases j <;> simp [b, m]
  have hZs : (toC gZ)ᴴ = toC gZ := real_herm (by rw [gZ_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp)
  have hXs : (toC gX)ᴴ = toC gX := real_herm gX_transpose
  have hXX : toC gX * toC gX = 1 := by rw [← toC_mul, X_sq, toC_one]
  have hXZ : toC gX * toC gZ = -(toC gZ * toC gX) := by
    have : gX * gZ = -(gZ * gX) := by rw [gX_eq, gZ_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    rw [← toC_mul, this, ← toC_mul]; ext i j; simp only [Matrix.map_apply, Matrix.neg_apply, map_neg]
  have h1 : ∀ x, motion d a w φ x + toC (chain α γ) * φ x + (ρ : ℂ) • (toC gX * excess d w φ x) = (E : ℂ) • φ x := fun x => by
    have h := hE x
    rw [wilson_plane hT, ← Matrix.mul_smul planeC] at h
    exact planeC_inj h
  set A : X → Matrix (Fin 2) (Fin 2) ℂ := fun x => motion d a w φ x + (b : ℂ) • (toC gZ * φ x) with hA
  set u : X → Matrix (Fin 2) (Fin 2) ℂ := fun x => toC gX * φ x with hu
  have h2 : ∀ x, (e : ℂ) • φ x = A x + (m : ℂ) • u x + (ρ : ℂ) • (toC gX * excess d w φ x) := fun x => by
    have h := h1 x
    rw [hc, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul] at h
    simp only [hA, hu, he]; push_cast
    rw [add_smul, ← h]; push_cast; module
  have sZ : ∀ χ ξ : X → Matrix (Fin 2) (Fin 2) ℂ, pair2 χ (fun x => toC gZ * ξ x) = pair2 (fun x => toC gZ * χ x) ξ := fun χ ξ => by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.conjTranspose_mul, hZs, Matrix.mul_assoc]
  have sX : ∀ χ ξ : X → Matrix (Fin 2) (Fin 2) ℂ, pair2 (fun x => toC gX * χ x) ξ = pair2 χ (fun x => toC gX * ξ x) := fun χ ξ => by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.conjTranspose_mul, hXs, Matrix.mul_assoc]
  have add_r : ∀ χ ξ η : X → Matrix (Fin 2) (Fin 2) ℂ, pair2 χ (fun x => ξ x + η x) = pair2 χ ξ + pair2 χ η := fun χ ξ η => by
    simp only [pair2, Matrix.mul_add, Matrix.trace_add, Finset.sum_add_distrib]
  have mul_r : ∀ (t : ℝ) (χ ξ : X → Matrix (Fin 2) (Fin 2) ℂ), pair2 χ (fun x => (t : ℂ) • ξ x) = t * pair2 χ ξ := fun t χ ξ => by
    simp only [pair2, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
  have add_l : ∀ χ ξ η : X → Matrix (Fin 2) (Fin 2) ℂ, pair2 (fun x => χ x + ξ x) η = pair2 χ η + pair2 ξ η := fun χ ξ η => by
    simp only [pair2, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Finset.sum_add_distrib]
  have mul_l : ∀ (t : ℝ) (χ ξ : X → Matrix (Fin 2) (Fin 2) ℂ), pair2 (fun x => (t : ℂ) • χ x) ξ = t * pair2 χ ξ := fun t χ ξ => by
    simp only [pair2, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
  have hXA : ∀ x, toC gX * A x = -(motion d a w u x + (b : ℂ) • (toC gZ * u x)) := fun x => by
    simp only [hA, hu, motion, Matrix.mul_add, Matrix.mul_sum, Matrix.mul_smul, neg_add, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [← smul_neg]; congr 1
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hXZ]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, hXZ, Matrix.neg_mul, smul_neg, Matrix.mul_assoc]
  -- the hop has no mean between the two hands' exchange and the field
  have cross : (pair2 u A).re = 0 := by
    have e1 : pair2 u A = pair2 φ (fun x => toC gX * A x) := sX φ A
    have e2 : pair2 φ (fun x => toC gX * A x) = -(pair2 φ (motion d a w u) + b * pair2 φ (fun x => toC gZ * u x)) := by
      rw [show (fun x => toC gX * A x) = fun x => ((-1 : ℝ) : ℂ) • (motion d a w u x + (b : ℂ) • (toC gZ * u x)) from funext fun x => by rw [hXA]; push_cast; module, mul_r, add_r, mul_r]
      push_cast; ring
    have e3 : pair2 A u = pair2 (motion d a w φ) u + b * pair2 (fun x => toC gZ * φ x) u := by rw [hA, add_l, mul_l]
    have e4 : pair2 u A = -pair2 A u := by rw [e1, e2, e3, motion_symm hd a hw, sZ]
    have e5 := pair2_conj u A
    have := congrArg Complex.re (e4.trans (congrArg Neg.neg e5))
    simp at this; linarith
  obtain ⟨s, hs0, hs⟩ := excess_nonneg hd hw hw0 φ
  have huu : pair2 u u = (size2 φ : ℂ) := by
    rw [← pair2_self, hu, sX]
    refine Finset.sum_congr rfl fun x _ => ?_
    show ((φ x)ᴴ * (toC gX * (toC gX * φ x))).trace = _
    rw [← Matrix.mul_assoc (toC gX), hXX, Matrix.one_mul]
  have hue : pair2 u (fun x => toC gX * excess d w φ x) = (s : ℂ) := by
    rw [← hs, hu, sX]
    refine Finset.sum_congr rfl fun x _ => ?_
    show ((φ x)ᴴ * (toC gX * (toC gX * excess d w φ x))).trace = _
    rw [← Matrix.mul_assoc (toC gX), hXX, Matrix.one_mul]
  -- the equation, between the exchanged field and the field
  have main : e * (pair2 u φ).re = m * size2 φ + ρ * s := by
    have l : pair2 u (fun x => (e : ℂ) • φ x) = e * pair2 u φ := mul_r e u φ
    rw [show (fun x => (e : ℂ) • φ x) = fun x => (A x + (m : ℂ) • u x) + (ρ : ℂ) • (toC gX * excess d w φ x) from funext h2, add_r (χ := u) (ξ := fun x => A x + (m : ℂ) • u x), add_r u A, mul_r, mul_r ρ u, huu, hue] at l
    have := congrArg Complex.re l
    simp [cross] at this
    linarith
  -- the mean is at most one
  have small : |(pair2 u φ).re| ≤ size2 φ := by
    have q : ∀ t : ℝ, t * t = 1 → 0 ≤ 2 * size2 φ + 2 * t * (pair2 u φ).re := fun t ht => by
      have n := size2_nonneg fun x => u x + (t : ℂ) • φ x
      have ex : (size2 (fun x => u x + (t : ℂ) • φ x) : ℂ) = pair2 u u + t * pair2 u φ + t * star (pair2 u φ) + t * t * pair2 φ φ := by
        rw [← pair2_self, add_l u (fun x => (t : ℂ) • φ x), add_r u u (fun x => (t : ℂ) • φ x), add_r (fun x => (t : ℂ) • φ x) u (fun x => (t : ℂ) • φ x), mul_r t u φ, mul_l t φ u, mul_l t φ (fun x => (t : ℂ) • φ x), mul_r t φ φ,
          pair2_conj u φ]; ring
      have := congrArg Complex.re ex
      rw [huu, pair2_self] at this
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, mul_zero, Complex.mul_im, add_zero] at this
      have h9 : t * t * size2 φ = size2 φ := by rw [ht, one_mul]
      linarith
    have q1 := q 1 (by norm_num); have q2 := q (-1) (by norm_num)
    rw [abs_le]; constructor <;> linarith
  have hmρ : 0 ≤ m * ρ := by
    rw [hm, hρ, show (γ - α) * (Real.sqrt 5)⁻¹ * (r / (8 * a)) = r * (γ - α) * ((Real.sqrt 5)⁻¹ / (8 * a)) by ring]
    exact mul_nonneg hr (by positivity)
  have := mean_bound (size2_pos hφ) hs0 hmρ main small
  rwa [hm, abs_mul, abs_of_pos h5, ← div_eq_mul_inv] at this

/-- **The sign matters.** On the lattice of four sites round, with all weights 1 and the spacing `2√5/(4α + γ)`, Wilson's term of the strength `2(α − γ)/(4α + γ)`, which has the sign against the mass, uses the mass up: there is a wave with the energy `−γ/2` exactly. -/
theorem wrong_sign_closes {T : Matrix (Fin 15) (Fin 15) ℝ} {α γ : ℝ} (hT : T * plane = plane * chain α γ) (hb : 4 * α + γ ≠ 0) :
    ∃ φ : ZMod 4 × ZMod 4 × ZMod 4 → Matrix (Fin 2) (Fin 2) ℂ, φ ≠ 0 ∧ ∀ x, wholeWilson torus (2 * Real.sqrt 5 / (4 * α + γ)) (2 * (α - γ) / (4 * α + γ)) (fun _ _ => 1) T (fun y => planeC * φ y) x =
      ((-(γ / 2) : ℝ) : ℂ) • (planeC * φ x) := by
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  have h5c : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h5
  have hbc : ((4 * α + γ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hb
  set P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 0] with hP
  have hPS : P * (sig 0)ᵀ = P := by ext i j; fin_cases i <;> fin_cases j <;> simp [hP, sig, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨fun x => quarter x.1 • P, fun h0 => ?_, fun x => ?_⟩
  · have h := congrFun (congrFun (congrFun h0 (0, 0, 0)) 0) 0
    simp [quarter, hP] at h
  have hm : motion torus (2 * Real.sqrt 5 / (4 * α + γ)) (fun _ _ => 1) (fun x => quarter x.1 • P) x = (-(((4 * α + γ) / 2 * (Real.sqrt 5)⁻¹ : ℝ) : ℂ)) • (toC gZ * (quarter x.1 • P)) := by
    have e : ∀ v ∈ cuboct, (((1 : ℝ) : ℂ) * (Complex.I / (8 * ((2 * Real.sqrt 5 / (4 * α + γ) : ℝ) : ℂ)))) • (toC gZ * (quarter (x + torus v).1 • P) * (spin (toward v))ᵀ) =
        (Complex.I / (8 * ((2 * Real.sqrt 5 / (4 * α + γ) : ℝ) : ℂ))) • (toC gZ * P * (quarter (x.1 + (v.1 : ZMod 4)) • (spin (toward v))ᵀ)) := fun v _ => by
      show _ • (toC gZ * (quarter (x.1 + (v.1 : ZMod 4)) • P) * _) = _
      rw [Complex.ofReal_one, one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
    rw [motion, Finset.sum_congr rfl e, ← Finset.smul_sum, ← Matrix.mul_sum, wave_sum, Matrix.mul_smul, Matrix.mul_assoc, hPS, smul_smul, Matrix.mul_smul, smul_smul]
    congr 1
    have key : Complex.I / (8 * ((2 * Real.sqrt 5 / (4 * α + γ) : ℝ) : ℂ)) = Complex.I * ((4 * α + γ : ℝ) : ℂ) / (16 * (Real.sqrt 5 : ℝ)) := by
      push_cast at hbc ⊢; field_simp; ring
    rw [key]
    push_cast
    field_simp
    linear_combination (16 * quarter x.1 * (4 * (α : ℂ) + γ)) * Complex.I_sq
  -- of the twelve neighbours four send the wave back as it is, and the other eight cancel
  have hx : excess torus (fun _ _ => 1) (fun x => quarter x.1 • P) x = (8 : ℂ) • (quarter x.1 • P) := by
    have q1 := site_next x.1; have q2 := site_back x.1
    have e : ∀ v ∈ cuboct, (((1 : ℝ) : ℂ)) • (quarter x.1 • P - quarter (x + torus v).1 • P) = (quarter x.1 - quarter (x.1 + (v.1 : ZMod 4))) • P := fun v _ => by
      show _ • (quarter x.1 • P - quarter (x.1 + (v.1 : ZMod 4)) • P) = _
      rw [Complex.ofReal_one, one_smul, sub_smul]
    rw [excess, Finset.sum_congr rfl e, ← Finset.sum_smul, smul_smul]
    congr 1
    rw [cuboct]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]
    simp only [Int.cast_one, Int.cast_neg, Int.cast_zero, add_zero, q1, q2]
    ring
  have hc : toC (chain α γ) = ((-(γ / 2) : ℝ) : ℂ) • 1 + (((4 * α + γ) / 2 * (Real.sqrt 5)⁻¹ : ℝ) : ℂ) • toC gZ + (((γ - α) * (Real.sqrt 5)⁻¹ : ℝ) : ℂ) • toC gX := by
    rw [chain_split]; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [wilson_plane hT, hm, hc, hx]
  beta_reduce
  rw [← Matrix.mul_smul planeC]
  congr 1
  have k : (((γ - α) * (Real.sqrt 5)⁻¹ : ℝ) : ℂ) = -(((2 * (α - γ) / (4 * α + γ) / (8 * (2 * Real.sqrt 5 / (4 * α + γ))) : ℝ) : ℂ) * 8) := by
    have : (γ - α) * (Real.sqrt 5)⁻¹ = -(2 * (α - γ) / (4 * α + γ) / (8 * (2 * Real.sqrt 5 / (4 * α + γ))) * 8) := by
      rw [show 8 * (2 * Real.sqrt 5 / (4 * α + γ)) = 16 * Real.sqrt 5 / (4 * α + γ) by ring, div_div_div_cancel_right₀ hb, div_eq_mul_inv, mul_inv]; ring
    exact_mod_cast this
  generalize quarter x.1 • P = Y
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul (toC gX) (8 : ℂ), k]
  module

/-! ## With light and colour on the links -/

variable {c : Type*} [Fintype c] [DecidableEq c]

/-- The step of the golden plane in the frame of Dirac's matrices. -/
def site (C : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℂ := clock4 tilt * tens (toC C) 1 * clock4 (-tilt)

/-- **On the four components the chain is a number, `γ⁵` and `γ⁰`**, and what stands before `γ⁰` is the difference of its bonds over `√5`. -/
theorem site_chain (α γ : ℝ) : site (chain α γ) = ((-(γ / 2) : ℝ) : ℂ) • 1 + (((4 * α + γ) / 2 * (Real.sqrt 5)⁻¹ : ℝ) : ℂ) • g5 + (((γ - α) * (Real.sqrt 5)⁻¹ : ℝ) : ℂ) • gam 0 := by
  have h1 : clock4 tilt * clock4 (-tilt) = 1 := clock4_mul_neg tilt
  have back : ∀ A B : Matrix (Fin 4) (Fin 4) ℂ, clock4 (-tilt) * A * clock4 tilt = B → clock4 tilt * B * clock4 (-tilt) = A := fun A B h => by
    rw [← h]; simp only [← Matrix.mul_assoc]; rw [h1, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
  have hx : clock4 tilt * tens (toC gX) 1 * clock4 (-tilt) = gam 0 := back _ _ (gold_eq 0)
  have hz : clock4 tilt * tens (toC gZ) 1 * clock4 (-tilt) = g5 := back _ _ gold5_eq
  have hc : toC (chain α γ) = ((-(γ / 2) : ℝ) : ℂ) • 1 + (((4 * α + γ) / 2 * (Real.sqrt 5)⁻¹ : ℝ) : ℂ) • toC gZ + (((γ - α) * (Real.sqrt 5)⁻¹ : ℝ) : ℂ) • toC gX := by
    rw [chain_split]; ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [site, hc, tens_add, tens_add, tens_smul, tens_smul, tens_smul, tens_one, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1, hx, hz]

/-- What a field has more than its neighbours, each carried here by its link. -/
def linkExcess (d : ℤ × ℤ × ℤ → X) (U : X → ℤ × ℤ × ℤ → Matrix c c ℂ) (ψ : X → Matrix (Fin 4) c ℂ) (x : X) : Matrix (Fin 4) c ℂ := ∑ v ∈ cuboct, (ψ x - ψ (x + d v) * (U x v)ᵀ)

omit [Fintype X] in
/-- The hop of `FccLinks.lean` is the motion, the mass and Wilson's term, which is `r/8a` times the excess. -/
theorem linkHop_split (d : ℤ × ℤ × ℤ → X) (a r m : ℝ) (U : X → ℤ × ℤ × ℤ → Matrix c c ℂ) (ψ : X → Matrix (Fin 4) c ℂ) (x : X) :
    linkHop d a r m U ψ x = linkHop d a 0 0 U ψ x + (m : ℂ) • (gam 0 * ψ x) + ((r / (8 * a) : ℝ) : ℂ) • (gam 0 * linkExcess d U ψ x) := by
  have hs : ∀ v, step a r v = step a 0 v - ((r / (8 * a) : ℝ) : ℂ) • gam 0 := fun v => by
    simp only [step, Complex.ofReal_zero, zero_div, zero_smul, sub_zero]; push_cast; rfl
  have card : (cuboct.card : ℂ) = 12 := by have : cuboct.card = 12 := by decide
                                           rw [this]; norm_num
  simp only [linkHop, linkExcess, hs, Matrix.sub_mul, Finset.sum_sub_distrib, zero_div, mul_zero, add_zero, Complex.ofReal_zero, zero_smul, Matrix.smul_mul, Matrix.mul_sub, Finset.sum_const, ← Finset.smul_sum, Matrix.mul_sum, Matrix.mul_assoc]
  rw [← Nat.cast_smul_eq_nsmul ℂ, card, Matrix.mul_smul]
  push_cast
  module

theorem ip_conj (φ ψ : X → Matrix (Fin 4) c ℂ) : ip ψ φ = star (ip φ ψ) := by
  simp only [ip, star_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- The square of the size of a field with links. -/
def size4 (ψ : X → Matrix (Fin 4) c ℂ) : ℝ := ∑ x, ∑ i, ∑ j, ‖ψ x j i‖ ^ 2

theorem trace_size (A : Matrix (Fin 4) c ℂ) : (Aᴴ * A).trace = ((∑ i, ∑ j, ‖A j i‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; rfl

theorem ip_self (ψ : X → Matrix (Fin 4) c ℂ) : ip ψ ψ = (size4 ψ : ℂ) := by
  rw [ip, size4]; push_cast
  exact Finset.sum_congr rfl fun x _ => by rw [trace_size]; push_cast; rfl

theorem size4_nonneg (ψ : X → Matrix (Fin 4) c ℂ) : 0 ≤ size4 ψ := by unfold size4; positivity

theorem size4_pos {ψ : X → Matrix (Fin 4) c ℂ} (h : ψ ≠ 0) : 0 < size4 ψ := by
  refine lt_of_le_of_ne (size4_nonneg ψ) fun h0 => h ?_
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => by positivity).1 h0.symm
  funext x; ext j i
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1 (h1 x (Finset.mem_univ x)) i (Finset.mem_univ i)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).1 h2 j (Finset.mem_univ j)
  simpa using h3

/-- **Wilson's term is never negative, whatever the links**: twice `⟨ψ, excess ψ⟩` is the sum over the bonds of `|ψ(x) − U ψ(x + v)|²`. -/
theorem linkExcess_nonneg {d : ℤ × ℤ × ℤ → X} (hd : ∀ v, d (-v) = -d v) {U : X → ℤ × ℤ × ℤ → Matrix c c ℂ} (hb : ∀ x, ∀ v ∈ cuboct, U (x + d v) (-v) = (U x v)ᴴ)
    (hU : ∀ x, ∀ v ∈ cuboct, (U x v)ᴴ * U x v = 1) (ψ : X → Matrix (Fin 4) c ℂ) : ∃ s : ℝ, 0 ≤ s ∧ ip ψ (linkExcess d U ψ) = (s : ℂ) := by
  have hneg : ∀ v ∈ cuboct, -v ∈ cuboct := by decide +kernel
  set A : X → ℤ × ℤ × ℤ → Matrix (Fin 4) c ℂ := fun x v => ψ (x + d v) * (U x v)ᵀ with hA
  have one : ip ψ (linkExcess d U ψ) = ∑ x, ∑ v ∈ cuboct, (((ψ x)ᴴ * ψ x).trace - ((ψ x)ᴴ * A x v).trace) := by
    simp only [ip, linkExcess, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_sub, Matrix.trace_sub, hA]
  have uT : ∀ x, ∀ v ∈ cuboct, (U x v)ᵀ * ((U x v)ᵀ)ᴴ = 1 := fun x v hv => by
    have := congrArg Matrix.transpose (hU x v hv)
    rw [Matrix.transpose_mul, Matrix.transpose_one] at this
    exact this
  have sizeA : ∑ x, ∑ v ∈ cuboct, ((A x v)ᴴ * A x v).trace = ∑ x, ∑ v ∈ cuboct, ((ψ x)ᴴ * ψ x).trace := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := cuboct)]
    refine Finset.sum_congr rfl fun v hv => ?_
    refine Fintype.sum_equiv (Equiv.addRight (d v)) _ _ fun x => ?_
    rw [Equiv.coe_addRight]
    simp only [hA]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, uT x v hv, Matrix.mul_one]
  have flip : ∑ x, ∑ v ∈ cuboct, ((A x v)ᴴ * ψ x).trace = ∑ x, ∑ v ∈ cuboct, ((ψ x)ᴴ * A x v).trace := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := cuboct)]
    refine Finset.sum_nbij' (fun v => -v) (fun v => -v) hneg hneg (by simp) (by simp) fun v hv => ?_
    refine Fintype.sum_equiv (Equiv.addRight (d v)) _ _ fun x => ?_
    simp only [Equiv.coe_addRight, hA, hb x v hv, hd, add_neg_cancel_right, Matrix.conjTranspose_mul]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]; rfl
  refine ⟨(∑ x, ∑ v ∈ cuboct, ∑ i, ∑ j, ‖(ψ x - A x v) j i‖ ^ 2) / 2, by positivity, ?_⟩
  have sq : ((∑ x, ∑ v ∈ cuboct, ∑ i, ∑ j, ‖(ψ x - A x v) j i‖ ^ 2 : ℝ) : ℂ) = 2 * ip ψ (linkExcess d U ψ) := by
    rw [Complex.ofReal_sum, one]
    have e : ∀ x v, ((∑ i, ∑ j, ‖(ψ x - A x v) j i‖ ^ 2 : ℝ) : ℂ) = ((ψ x)ᴴ * ψ x).trace - ((ψ x)ᴴ * A x v).trace - ((A x v)ᴴ * ψ x).trace + ((A x v)ᴴ * A x v).trace := fun x v => by
      rw [← trace_size, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]; ring
    simp only [Complex.ofReal_sum (s := cuboct), e, Finset.sum_add_distrib, Finset.sum_sub_distrib, sizeA, flip]; ring
  rw [Complex.ofReal_div, sq]; push_cast; ring

/-- `γ⁰` changes the sign of the motion, whatever the links. -/
theorem time_motion (d : ℤ × ℤ × ℤ → X) (a : ℝ) (U : X → ℤ × ℤ × ℤ → Matrix c c ℂ) (ψ : X → Matrix (Fin 4) c ℂ) (x : X) :
    gam 0 * linkHop d a 0 0 U ψ x = -linkHop d a 0 0 U (fun y => gam 0 * ψ y) x := by
  have sq : gam 0 * gam 0 = 1 := by
    have : toC sx * toC sx = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sx, Matrix.mul_apply, Fin.sum_univ_two]
    rw [gam_zero, tens_mul, this, one_mul, tens_one]
  have an : ∀ k : Fin 3, gam 0 * (gam 0 * gam k.succ) = -(gam 0 * gam k.succ * gam 0) := fun k => by
    have h : toC sx * toC sz = (-1 : ℂ) • (toC sz * toC sx) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [sx, sz, Matrix.mul_apply, Fin.sum_univ_two]
    rw [alpha_eq, gam_zero, mul_neg, neg_mul, tens_mul, tens_mul, h, tens_smul, one_mul, mul_one, neg_one_smul]
  have h0 := an 0; have h1 := an 1; have h2 := an 2
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl] at h0 h1 h2
  have hs : ∀ v, gam 0 * step a 0 v = -(step a 0 v * gam 0) := fun v => by
    simp only [step, Complex.ofReal_zero, zero_div, zero_smul, sub_zero, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h0, h1, h2]; module
  simp only [linkHop, zero_div, mul_zero, add_zero, Complex.ofReal_zero, zero_smul, Matrix.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hs]; simp only [Matrix.neg_mul, Matrix.mul_assoc]

/-- **The gap in every field of light and colour.** Dirac's four components hop on a finite face-centred lattice by links of any `U(n)`, with Wilson's term, and in every site the network makes a step that is the chain on the golden plane. If Wilson's term has the sign of the mass, every energy is at least `|γ − α|/√5` away from `−γ/2`: at every spacing, and whatever the links. -/
theorem gap_in_every_field {d : ℤ × ℤ × ℤ → X} (hd : ∀ v, d (-v) = -d v) {a r α γ : ℝ} (ha : 0 < a) (hr : 0 ≤ r * (γ - α)) {U : X → ℤ × ℤ × ℤ → Matrix c c ℂ}
    (hb : ∀ x, ∀ v ∈ cuboct, U (x + d v) (-v) = (U x v)ᴴ) (hU : ∀ x, ∀ v ∈ cuboct, (U x v)ᴴ * U x v = 1) {ψ : X → Matrix (Fin 4) c ℂ} (hψ : ψ ≠ 0) {E : ℝ}
    (hE : ∀ x, linkHop d a r 0 U ψ x + site (chain α γ) * ψ x = (E : ℂ) • ψ x) : |γ - α| / Real.sqrt 5 ≤ |E + γ / 2| := by
  set b : ℝ := (4 * α + γ) / 2 * (Real.sqrt 5)⁻¹ with hbb
  set m : ℝ := (γ - α) * (Real.sqrt 5)⁻¹ with hm
  set e : ℝ := E + γ / 2 with he
  set ρ : ℝ := r / (8 * a) with hρ
  have h5 : 0 < (Real.sqrt 5)⁻¹ := by positivity
  have sq : gam 0 * gam 0 = 1 := by
    have : toC sx * toC sx = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sx, Matrix.mul_apply, Fin.sum_univ_two]
    rw [gam_zero, tens_mul, this, one_mul, tens_one]
  have g5h : g5ᴴ = g5 := by rw [g5, Matrix.conjTranspose_neg, RH.QuarkPair.hand_herm]
  set u : X → Matrix (Fin 4) c ℂ := fun x => gam 0 * ψ x with hu
  set A : X → Matrix (Fin 4) c ℂ := fun x => linkHop d a 0 0 U ψ x + (b : ℂ) • (g5 * ψ x) with hA
  have h2 : ∀ x, (e : ℂ) • ψ x = A x + (m : ℂ) • u x + (ρ : ℂ) • (gam 0 * linkExcess d U ψ x) := fun x => by
    have h := hE x
    rw [linkHop_split, site_chain, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Complex.ofReal_zero, zero_smul, add_zero, ← hρ, ← hbb, ← hm] at h
    simp only [hA, hu, he]; push_cast
    rw [add_smul, ← h]; push_cast; module
  have add_r : ∀ χ ξ η : X → Matrix (Fin 4) c ℂ, ip χ (fun x => ξ x + η x) = ip χ ξ + ip χ η := fun χ ξ η => by
    simp only [ip, Matrix.mul_add, Matrix.trace_add, Finset.sum_add_distrib]
  have mul_r : ∀ (t : ℝ) (χ ξ : X → Matrix (Fin 4) c ℂ), ip χ (fun x => (t : ℂ) • ξ x) = t * ip χ ξ := fun t χ ξ => by
    simp only [ip, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
  have add_l : ∀ χ ξ η : X → Matrix (Fin 4) c ℂ, ip (fun x => χ x + ξ x) η = ip χ η + ip ξ η := fun χ ξ η => by
    simp only [ip, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Finset.sum_add_distrib]
  have mul_l : ∀ (t : ℝ) (χ ξ : X → Matrix (Fin 4) c ℂ), ip (fun x => (t : ℂ) • χ x) ξ = t * ip χ ξ := fun t χ ξ => by
    simp only [ip, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
  have move : ∀ (G : Matrix (Fin 4) (Fin 4) ℂ), Gᴴ = G → ∀ χ ξ : X → Matrix (Fin 4) c ℂ, ip (fun x => G * χ x) ξ = ip χ (fun x => G * ξ x) := fun G hG χ ξ => by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.conjTranspose_mul, hG, Matrix.mul_assoc]
  have hXA : ∀ x, gam 0 * A x = -(linkHop d a 0 0 U u x + (b : ℂ) • (g5 * u x)) := fun x => by
    have g : gam 0 * (g5 * ψ x) = -(g5 * (gam 0 * ψ x)) := by
      rw [← Matrix.mul_assoc, show gam 0 * g5 = -(g5 * gam 0) by rw [g5_time, neg_neg], Matrix.neg_mul, Matrix.mul_assoc]
    show gam 0 * (linkHop d a 0 0 U ψ x + (b : ℂ) • (g5 * ψ x)) = -(linkHop d a 0 0 U (fun y => gam 0 * ψ y) x + (b : ℂ) • (g5 * (gam 0 * ψ x)))
    rw [Matrix.mul_add, Matrix.mul_smul, time_motion, g, smul_neg, neg_add]
  have cross : (ip u A).re = 0 := by
    have e1 : ip u A = ip ψ (fun x => gam 0 * A x) := move _ gam_time_herm ψ A
    have e2 : ip ψ (fun x => gam 0 * A x) = -(ip ψ (linkHop d a 0 0 U u) + b * ip ψ (fun x => g5 * u x)) := by
      rw [show (fun x => gam 0 * A x) = fun x => ((-1 : ℝ) : ℂ) • (linkHop d a 0 0 U u x + (b : ℂ) • (g5 * u x)) from funext fun x => by rw [hXA]; push_cast; module, mul_r, add_r, mul_r]
      push_cast; ring
    have e3 : ip A u = ip (linkHop d a 0 0 U ψ) u + b * ip (fun x => g5 * ψ x) u := by rw [hA, add_l, mul_l]
    have e4 : ip u A = -ip A u := by rw [e1, e2, e3, linkHop_symm hd a 0 0 hb, move g5 g5h]
    have e5 := ip_conj u A
    have := congrArg Complex.re (e4.trans (congrArg Neg.neg e5))
    simp at this; linarith
  obtain ⟨s, hs0, hs⟩ := linkExcess_nonneg hd hb hU ψ
  have back : ∀ ξ : X → Matrix (Fin 4) c ℂ, ip u (fun x => gam 0 * ξ x) = ip ψ ξ := fun ξ => by
    rw [hu, move _ gam_time_herm]
    refine Finset.sum_congr rfl fun x _ => ?_
    show ((ψ x)ᴴ * (gam 0 * (gam 0 * ξ x))).trace = _
    rw [← Matrix.mul_assoc (gam 0), sq, Matrix.one_mul]
  have huu : ip u u = (size4 ψ : ℂ) := (back ψ).trans (ip_self ψ)
  have main : e * (ip u ψ).re = m * size4 ψ + ρ * s := by
    have l : ip u (fun x => (e : ℂ) • ψ x) = e * ip u ψ := mul_r e u ψ
    rw [show (fun x => (e : ℂ) • ψ x) = fun x => (A x + (m : ℂ) • u x) + (ρ : ℂ) • (gam 0 * linkExcess d U ψ x) from funext h2, add_r (χ := u) (ξ := fun x => A x + (m : ℂ) • u x), add_r u A, mul_r, mul_r ρ u, huu, back, hs] at l
    have := congrArg Complex.re l
    simp [cross] at this
    linarith
  have small : |(ip u ψ).re| ≤ size4 ψ := by
    have q : ∀ t : ℝ, t * t = 1 → 0 ≤ 2 * size4 ψ + 2 * t * (ip u ψ).re := fun t ht => by
      have n := size4_nonneg fun x => u x + (t : ℂ) • ψ x
      have ex : (size4 (fun x => u x + (t : ℂ) • ψ x) : ℂ) = ip u u + t * ip u ψ + t * star (ip u ψ) + t * t * ip ψ ψ := by
        rw [← ip_self, add_l u (fun x => (t : ℂ) • ψ x), add_r u u (fun x => (t : ℂ) • ψ x), add_r (fun x => (t : ℂ) • ψ x) u (fun x => (t : ℂ) • ψ x), mul_r t u ψ, mul_l t ψ u, mul_l t ψ (fun x => (t : ℂ) • ψ x), mul_r t ψ ψ,
          ip_conj u ψ]; ring
      have := congrArg Complex.re ex
      rw [huu, ip_self] at this
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, zero_mul, sub_zero, mul_zero, Complex.mul_im, add_zero] at this
      have h9 : t * t * size4 ψ = size4 ψ := by rw [ht, one_mul]
      linarith
    have q1 := q 1 (by norm_num); have q2 := q (-1) (by norm_num)
    rw [abs_le]; constructor <;> linarith
  have hmρ : 0 ≤ m * ρ := by
    rw [hm, hρ, show (γ - α) * (Real.sqrt 5)⁻¹ * (r / (8 * a)) = r * (γ - α) * ((Real.sqrt 5)⁻¹ / (8 * a)) by ring]
    exact mul_nonneg hr (by positivity)
  have := mean_bound (size4_pos hψ) hs0 hmρ main small
  rwa [hm, abs_mul, abs_of_pos h5, ← div_eq_mul_inv] at this

variable {h : ℝ} (h0 : 0 < h) (h1 : h < 1)

/-- **From the curvature of the network to the gap, with Wilson's term switched on.** With `r ≤ 0`, the sign of the mass that the flow makes, no energy on the golden plane is nearer to `−½ + h/6` than `2h/(3√5)`, at any spacing and for any weights between the sites that are not negative and the same both ways. -/
theorem curvature_gap_wilson {d : ℤ × ℤ × ℤ → X} (hd : ∀ v, d (-v) = -d v) {a r : ℝ} (ha : 0 < a) (hr : r ≤ 0) {w : X → ℤ × ℤ × ℤ → ℝ} (hw : ∀ x, ∀ v ∈ cuboct, w (x + d v) (-v) = w x v)
    (hw0 : ∀ x, ∀ v ∈ cuboct, 0 ≤ w x v) {φ : X → Matrix (Fin 2) (Fin 2) ℂ} (hφ : φ ≠ 0) {E : ℝ}
    (hE : ∀ x, wholeWilson d a r w (flowed h0 h1 1) (fun y => planeC * φ y) x = (E : ℂ) • (planeC * φ x)) : 2 * h / (3 * Real.sqrt 5) ≤ |E - (-(1 / 2) + h / 6)| := by
  have hT := (flow_mass h0 h1 1).2.1
  rw [(first_step h0 h1).1, (first_step h0 h1).2] at hT
  have g := gap_with_wilson hT hd ha (r := r) (by nlinarith) hw hw0 hφ hE
  have e1 : |1 - h / 3 - (1 + h / 3)| / Real.sqrt 5 = 2 * h / (3 * Real.sqrt 5) := by
    rw [show 1 - h / 3 - (1 + h / 3) = -(2 * h / 3) by ring, abs_neg, abs_of_pos (by positivity)]; field_simp
  rw [e1, show E + (1 - h / 3) / 2 = E - (-(1 / 2) + h / 6) by ring] at g
  exact g

/-- **And with the other sign it need not stay**: after one step `h`, at the spacing `2√5/(5 + h)`, Wilson's term of the strength `r = +4h/(3(5 + h))` closes the gap that the curvature made. -/
theorem curvature_gap_lost : ∃ φ : ZMod 4 × ZMod 4 × ZMod 4 → Matrix (Fin 2) (Fin 2) ℂ, φ ≠ 0 ∧
    ∀ x, wholeWilson torus (2 * Real.sqrt 5 / (5 + h)) (4 * h / (3 * (5 + h))) (fun _ _ => 1) (flowed h0 h1 1) (fun y => planeC * φ y) x = ((-(1 / 2) + h / 6 : ℝ) : ℂ) • (planeC * φ x) := by
  have hT := (flow_mass h0 h1 1).2.1
  rw [(first_step h0 h1).1, (first_step h0 h1).2] at hT
  have p : (0 : ℝ) < 5 + h := by linarith
  have e1 : 4 * (1 + h / 3) + (1 - h / 3) = 5 + h := by ring
  obtain ⟨φ, hφ, hE⟩ := wrong_sign_closes hT (by rw [e1]; exact p.ne')
  refine ⟨φ, hφ, fun x => ?_⟩
  have e2 : 2 * (1 + h / 3 - (1 - h / 3)) / (5 + h) = 4 * h / (3 * (5 + h)) := by field_simp; ring
  have e3 : -((1 - h / 3) / 2) = -(1 / 2) + h / 6 := by ring
  have := hE x
  rwa [e1, e2, e3] at this

/-- **From the curvature of the network to the gap, in every field of light and colour.** Put the network at 167 in every site of a finite face-centred lattice and let each make one step `h` of its own Ricci flow; `C` is what that step is on the golden plane. Let Dirac's four components hop between the sites with links of any `U(n)` on the bonds, and with Wilson's term `r ≤ 0`, the sign of the mass that the flow makes. No energy is nearer to `−½ + h/6` than `2h/(3√5)`: at every spacing, and whatever the links. -/
theorem curvature_gap_in_every_field {d : ℤ × ℤ × ℤ → X} (hd : ∀ v, d (-v) = -d v) {a r : ℝ} (ha : 0 < a) (hr : r ≤ 0) {U : X → ℤ × ℤ × ℤ → Matrix c c ℂ}
    (hb : ∀ x, ∀ v ∈ cuboct, U (x + d v) (-v) = (U x v)ᴴ) (hU : ∀ x, ∀ v ∈ cuboct, (U x v)ᴴ * U x v = 1) {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : flowed h0 h1 1 * plane = plane * C)
    {ψ : X → Matrix (Fin 4) c ℂ} (hψ : ψ ≠ 0) {E : ℝ} (hE : ∀ x, linkHop d a r 0 U ψ x + site C * ψ x = (E : ℂ) • ψ x) : 2 * h / (3 * Real.sqrt 5) ≤ |E - (-(1 / 2) + h / 6)| := by
  have hT := (flow_mass h0 h1 1).2.1
  rw [(first_step h0 h1).1, (first_step h0 h1).2, hC] at hT
  have eC : C = chain (1 + h / 3) (1 - h / 3) := by
    have := congrArg (planeᵀ * ·) hT
    simp only [← Matrix.mul_assoc, plane_gram, Matrix.smul_mul, Matrix.one_mul] at this
    exact smul_right_injective _ (two_ne_zero (α := ℝ)) this
  subst eC
  have g := gap_in_every_field hd ha (r := r) (by nlinarith) hb hU hψ hE
  have e1 : |1 - h / 3 - (1 + h / 3)| / Real.sqrt 5 = 2 * h / (3 * Real.sqrt 5) := by
    rw [show 1 - h / 3 - (1 + h / 3) = -(2 * h / 3) by ring, abs_neg, abs_of_pos (by positivity)]; field_simp
  rw [e1, show E + (1 - h / 3) / 2 = E - (-(1 / 2) + h / 6) by ring] at g
  exact g

end RH.ThesisDirac
