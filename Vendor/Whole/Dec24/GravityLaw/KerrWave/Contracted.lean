import Vendor.Whole.Dec24.GravityLaw.Calculus
import Vendor.Whole.Dec24.GravityLaw.Horizon.Basic

/-!
# The wave operator of the Kerr metric written out

`contracted_kerr`: on the domain of Boyer–Lindquist coordinates the contracted Christoffel symbols `g^{ij} Γ^k_{ij}` of `kerrBL` are
`(0, −Δ'/Σ, −cot θ/Σ, 0)`, computed from the Christoffel symbols of the metric.

`sig_mul_waveOpC`: `Σ □Φ` for a complex function `Φ` that is `C²` at the point.

On the proof path: the separation of the wave equation and its hidden conformal symmetry both start from this expression.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrWave

open Real Matrix RH.GravityLaw.Calculus RH.GravityLaw.Horizon
open scoped Topology

variable {M a : ℝ} {p : Coord 4}

/-- The contracted Christoffel symbol `g^{ij} Γ^k_{ij}`. -/
def contracted {n : ℕ} (g : MetricField n) (k : Fin n) (p : Coord n) : ℝ :=
  ∑ i, ∑ j, inverseMetric g p i j * christoffel g k i j p

/-- `□Φ = g^{ij} ∂_i ∂_j Φ − (g^{ij} Γ^k_{ij}) ∂_k Φ`. -/
theorem waveOpC_eq_contracted {n : ℕ} (g : MetricField n) (Φ : Coord n → ℂ) (p : Coord n) :
    waveOpC g Φ p = ∑ i, ∑ j, (inverseMetric g p i j : ℂ) * coordPartial i (coordPartial j Φ) p -
      ∑ k, (contracted g k p : ℂ) * coordPartial k Φ p := by
  have h : ∑ k, (contracted g k p : ℂ) * coordPartial k Φ p =
      ∑ i, ∑ j, ∑ k, (inverseMetric g p i j : ℂ) * ((christoffel g k i j p : ℂ) * coordPartial k Φ p) := by
    simp only [contracted, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [h]
  simp only [waveOpC, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]

/-! ## The partial derivatives of the components -/

theorem partial_zero (M a : ℝ) (i j : Fin 4) (p : Coord 4) : coordPartial 0 (fun q => kerrBL M a q i j) p = 0 :=
  Horizon.coordPartial_eq_zero (fun q s => by simp [kerrBL]) p

theorem partial_three (M a : ℝ) (i j : Fin 4) (p : Coord 4) : coordPartial 3 (fun q => kerrBL M a q i j) p = 0 :=
  Horizon.coordPartial_eq_zero (fun q s => by simp [kerrBL]) p

theorem partial_Sig_one (a : ℝ) (p : Coord 4) : coordPartial 1 (fun q : Coord 4 => Sig a (q 1) (q 2)) p = 2 * p 1 := by
  have hd : DifferentiableAt ℝ (fun q : Coord 4 => Sig a (q 1) (q 2)) p := by unfold Sig; fun_prop
  rw [coordPartial_eq_deriv_update hd]
  have : HasDerivAt (fun t : ℝ => t ^ 2 + a ^ 2 * cos (p 2) ^ 2) (2 * p 1) (p 1) := by
    simpa using (hasDerivAt_pow 2 (p 1)).add_const (a ^ 2 * cos (p 2) ^ 2)
  simp [Sig]

theorem partial_Sig_two (a : ℝ) (p : Coord 4) :
    coordPartial 2 (fun q : Coord 4 => Sig a (q 1) (q 2)) p = -(2 * a ^ 2 * cos (p 2) * sin (p 2)) := by
  have hd : DifferentiableAt ℝ (fun q : Coord 4 => Sig a (q 1) (q 2)) p := by unfold Sig; fun_prop
  rw [coordPartial_eq_deriv_update hd]
  have : HasDerivAt (fun t : ℝ => p 1 ^ 2 + a ^ 2 * cos t ^ 2) (-(2 * a ^ 2 * cos (p 2) * sin (p 2))) (p 2) := by
    have h := (((hasDerivAt_cos (p 2)).pow 2).const_mul (a ^ 2)).const_add (p 1 ^ 2)
    refine h.congr_deriv ?_
    push_cast; ring
  simpa [Sig] using this.deriv

/-- The partials of a function `F(r, Σ, sin θ)` built by the rules: here for `N(r) u(θ) / Σ`. -/
theorem partial_quot (N u : ℝ → ℝ) (hN : Differentiable ℝ N) (hu : Differentiable ℝ u) (hS : Sig a (p 1) (p 2) ≠ 0) :
    coordPartial 1 (fun q : Coord 4 => N (q 1) * u (q 2) / Sig a (q 1) (q 2)) p =
        (deriv N (p 1) * u (p 2) * Sig a (p 1) (p 2) - N (p 1) * u (p 2) * (2 * p 1)) / Sig a (p 1) (p 2) ^ 2 ∧
      coordPartial 2 (fun q : Coord 4 => N (q 1) * u (q 2) / Sig a (q 1) (q 2)) p =
        (N (p 1) * deriv u (p 2) * Sig a (p 1) (p 2) + N (p 1) * u (p 2) * (2 * a ^ 2 * cos (p 2) * sin (p 2))) /
          Sig a (p 1) (p 2) ^ 2 := by
  have hdS : DifferentiableAt ℝ (fun q : Coord 4 => Sig a (q 1) (q 2)) p := by unfold Sig; fun_prop
  have hdN : DifferentiableAt ℝ (fun q : Coord 4 => N (q 1)) p := by fun_prop
  have hdu : DifferentiableAt ℝ (fun q : Coord 4 => u (q 2)) p := by fun_prop
  constructor
  · rw [coordPartial_div (hdN.fun_mul hdu) hdS hS, coordPartial_mul hdN hdu, partial_Sig_one, coordPartial_coord_fun,
      coordPartial_coord_fun]
    simp
  · rw [coordPartial_div (hdN.fun_mul hdu) hdS hS, coordPartial_mul hdN hdu, partial_Sig_two, coordPartial_coord_fun,
      coordPartial_coord_fun]
    simp

theorem deriv_sin_sq (θ : ℝ) : deriv (fun x => sin x ^ 2) θ = 2 * sin θ * cos θ := by
  simp

theorem deriv_sin_four (θ : ℝ) : deriv (fun x => sin x ^ 4) θ = 4 * sin θ ^ 3 * cos θ := by
  simp

theorem deriv_lin (c r : ℝ) : deriv (fun x => c * x) r = c := by
  simp

/-- `∂_r` and `∂_θ` of `g_tt`. -/
theorem partial_tt (hS : Sig a (p 1) (p 2) ≠ 0) :
    coordPartial 1 (fun q => kerrBL M a q 0 0) p =
        (2 * M * Sig a (p 1) (p 2) - 2 * M * p 1 * (2 * p 1)) / Sig a (p 1) (p 2) ^ 2 ∧
      coordPartial 2 (fun q => kerrBL M a q 0 0) p =
        2 * M * p 1 * (2 * a ^ 2 * cos (p 2) * sin (p 2)) / Sig a (p 1) (p 2) ^ 2 := by
  have h := partial_quot (a := a) (p := p) (fun r => 2 * M * r) (fun _ => 1) (by fun_prop) (by fun_prop) hS
  have e : (fun q => kerrBL M a q 0 0) = fun q : Coord 4 => 2 * M * q 1 * 1 / Sig a (q 1) (q 2) - 1 := by
    funext q; simp [kerrBL]
  have hd : DifferentiableAt ℝ (fun q : Coord 4 => 2 * M * q 1 * 1 / Sig a (q 1) (q 2)) p := by
    unfold Sig at hS ⊢; fun_prop (disch := assumption)
  rw [e, coordPartial_sub hd (by fun_prop), coordPartial_sub hd (by fun_prop), h.1, h.2, deriv_lin]
  simp

/-- `∂_r` and `∂_θ` of `g_tφ`. -/
theorem partial_tp (hS : Sig a (p 1) (p 2) ≠ 0) :
    coordPartial 1 (fun q => kerrBL M a q 0 3) p =
        -((2 * M * a * sin (p 2) ^ 2 * Sig a (p 1) (p 2) - 2 * M * a * p 1 * sin (p 2) ^ 2 * (2 * p 1)) /
          Sig a (p 1) (p 2) ^ 2) ∧
      coordPartial 2 (fun q => kerrBL M a q 0 3) p =
        -((2 * M * a * p 1 * (2 * sin (p 2) * cos (p 2)) * Sig a (p 1) (p 2) +
          2 * M * a * p 1 * sin (p 2) ^ 2 * (2 * a ^ 2 * cos (p 2) * sin (p 2))) / Sig a (p 1) (p 2) ^ 2) := by
  have h := partial_quot (a := a) (p := p) (fun r => 2 * M * a * r) (fun θ => sin θ ^ 2) (by fun_prop) (by fun_prop) hS
  have e : (fun q => kerrBL M a q 0 3) = fun q : Coord 4 => -(2 * M * a * q 1 * sin (q 2) ^ 2 / Sig a (q 1) (q 2)) := by
    funext q; simp [kerrBL]; ring
  rw [e, coordPartial_neg, coordPartial_neg, h.1, h.2, deriv_lin, deriv_sin_sq]
  exact ⟨rfl, rfl⟩

theorem partial_pt (i : Fin 4) : coordPartial i (fun q => kerrBL M a q 3 0) p = coordPartial i (fun q => kerrBL M a q 0 3) p := by
  congr 1

/-- `∂_r` and `∂_θ` of `g_φφ`. -/
theorem partial_pp (hS : Sig a (p 1) (p 2) ≠ 0) :
    coordPartial 1 (fun q => kerrBL M a q 3 3) p =
        2 * p 1 * sin (p 2) ^ 2 +
          (2 * M * a ^ 2 * sin (p 2) ^ 4 * Sig a (p 1) (p 2) - 2 * M * a ^ 2 * p 1 * sin (p 2) ^ 4 * (2 * p 1)) /
            Sig a (p 1) (p 2) ^ 2 ∧
      coordPartial 2 (fun q => kerrBL M a q 3 3) p =
        (p 1 ^ 2 + a ^ 2) * (2 * sin (p 2) * cos (p 2)) +
          (2 * M * a ^ 2 * p 1 * (4 * sin (p 2) ^ 3 * cos (p 2)) * Sig a (p 1) (p 2) +
            2 * M * a ^ 2 * p 1 * sin (p 2) ^ 4 * (2 * a ^ 2 * cos (p 2) * sin (p 2))) / Sig a (p 1) (p 2) ^ 2 := by
  have h := partial_quot (a := a) (p := p) (fun r => 2 * M * a ^ 2 * r) (fun θ => sin θ ^ 4) (by fun_prop) (by fun_prop) hS
  have e : (fun q => kerrBL M a q 3 3) = fun q : Coord 4 => (q 1 ^ 2 + a ^ 2) * sin (q 2) ^ 2 +
      2 * M * a ^ 2 * q 1 * sin (q 2) ^ 4 / Sig a (q 1) (q 2) := by
    funext q; simp [kerrBL]; ring
  have hd : DifferentiableAt ℝ (fun q : Coord 4 => 2 * M * a ^ 2 * q 1 * sin (q 2) ^ 4 / Sig a (q 1) (q 2)) p := by
    unfold Sig at hS ⊢; fun_prop (disch := assumption)
  have h1 : DifferentiableAt ℝ (fun q : Coord 4 => q 1 ^ 2 + a ^ 2) p := by fun_prop
  have h2 : DifferentiableAt ℝ (fun q : Coord 4 => sin (q 2) ^ 2) p := by fun_prop
  have h3 : ∀ i, coordPartial i (fun q : Coord 4 => q 1 ^ 2 + a ^ 2) p = if i = 1 then 2 * p 1 else 0 := by
    intro i
    rw [coordPartial_coord_fun (fun x : ℝ => x ^ 2 + a ^ 2) i 1 p]
    have := ((hasDerivAt_pow 2 (p 1)).add_const (a ^ 2)).deriv
    rw [this]; simp
  have h4 : ∀ i, coordPartial i (fun q : Coord 4 => sin (q 2) ^ 2) p = if i = 2 then 2 * sin (p 2) * cos (p 2) else 0 := by
    intro i
    rw [coordPartial_coord_fun (fun x : ℝ => sin x ^ 2) i 2 p, deriv_sin_sq]
  rw [e, coordPartial_add (h1.fun_mul h2) hd, coordPartial_add (h1.fun_mul h2) hd, coordPartial_mul h1 h2, coordPartial_mul h1 h2,
    h.1, h.2, h3, h4, h3, h4, deriv_lin, deriv_sin_four]
  simp

/-- `∂_r` and `∂_θ` of `g_rr`. -/
theorem partial_rr (hD : Del M a (p 1) ≠ 0) :
    coordPartial 1 (fun q => kerrBL M a q 1 1) p =
        (2 * p 1 * Del M a (p 1) - Sig a (p 1) (p 2) * (2 * p 1 - 2 * M)) / Del M a (p 1) ^ 2 ∧
      coordPartial 2 (fun q => kerrBL M a q 1 1) p = -(2 * a ^ 2 * cos (p 2) * sin (p 2)) / Del M a (p 1) := by
  have hdS : DifferentiableAt ℝ (fun q : Coord 4 => Sig a (q 1) (q 2)) p := by unfold Sig; fun_prop
  have hdD : DifferentiableAt ℝ (fun q : Coord 4 => Del M a (q 1)) p := by unfold Del; fun_prop
  have h3 : ∀ i, coordPartial i (fun q : Coord 4 => Del M a (q 1)) p = if i = 1 then 2 * p 1 - 2 * M else 0 := by
    intro i
    rw [coordPartial_coord_fun (fun x : ℝ => Del M a x) i 1 p]
    have : HasDerivAt (fun x : ℝ => Del M a x) (2 * p 1 - 2 * M) (p 1) := by
      have := ((hasDerivAt_pow 2 (p 1)).sub ((hasDerivAt_id (p 1)).const_mul (2 * M))).add_const (a ^ 2)
      refine this.congr_deriv ?_
      simp
    rw [this.deriv]
  have e : (fun q => kerrBL M a q 1 1) = fun q : Coord 4 => Sig a (q 1) (q 2) / Del M a (q 1) := by
    funext q; simp [kerrBL]
  rw [e, coordPartial_div hdS hdD hD, coordPartial_div hdS hdD hD, h3, h3, partial_Sig_one, partial_Sig_two]
  constructor
  · simp
  · simp; field_simp

/-- `∂_r` and `∂_θ` of `g_θθ`. -/
theorem partial_hh : coordPartial 1 (fun q => kerrBL M a q 2 2) p = 2 * p 1 ∧
      coordPartial 2 (fun q => kerrBL M a q 2 2) p = -(2 * a ^ 2 * cos (p 2) * sin (p 2)) := by
  have e : (fun q => kerrBL M a q 2 2) = fun q : Coord 4 => Sig a (q 1) (q 2) := by
    funext q; simp [kerrBL]
  rw [e, partial_Sig_one, partial_Sig_two]
  exact ⟨rfl, rfl⟩

/-- The components off the block pattern are constant. -/
theorem partial_off {i j : Fin 4} (h : ∀ q, kerrBL M a q i j = 0) (l : Fin 4) :
    coordPartial l (fun q => kerrBL M a q i j) p = 0 := by
  simp [h]

/-- **The contracted Christoffel symbols of the Kerr metric**: `g^{ij} Γ^k_{ij} = (0, −Δ'/Σ, −cot θ/Σ, 0)`. -/
theorem contracted_kerr (hp : p ∈ kerrDomain M a) :
    contracted (kerrBL M a) 0 p = 0 ∧
      contracted (kerrBL M a) 1 p = -((2 * p 1 - 2 * M) / Sig a (p 1) (p 2)) ∧
      contracted (kerrBL M a) 2 p = -(cos (p 2) / sin (p 2) / Sig a (p 1) (p 2)) ∧
      contracted (kerrBL M a) 3 p = 0 := by
  obtain ⟨hS, hD, hs⟩ := id hp
  have o01 : ∀ l, coordPartial l (fun q => kerrBL M a q 0 1) p = 0 := partial_off fun q => by simp [kerrBL]
  have o02 : ∀ l, coordPartial l (fun q => kerrBL M a q 0 2) p = 0 := partial_off fun q => by simp [kerrBL]
  have o10 : ∀ l, coordPartial l (fun q => kerrBL M a q 1 0) p = 0 := partial_off fun q => by simp [kerrBL]
  have o12 : ∀ l, coordPartial l (fun q => kerrBL M a q 1 2) p = 0 := partial_off fun q => by simp [kerrBL]
  have o13 : ∀ l, coordPartial l (fun q => kerrBL M a q 1 3) p = 0 := partial_off fun q => by simp [kerrBL]
  have o20 : ∀ l, coordPartial l (fun q => kerrBL M a q 2 0) p = 0 := partial_off fun q => by simp [kerrBL]
  have o21 : ∀ l, coordPartial l (fun q => kerrBL M a q 2 1) p = 0 := partial_off fun q => by simp [kerrBL]
  have o23 : ∀ l, coordPartial l (fun q => kerrBL M a q 2 3) p = 0 := partial_off fun q => by simp [kerrBL]
  have o31 : ∀ l, coordPartial l (fun q => kerrBL M a q 3 1) p = 0 := partial_off fun q => by simp [kerrBL]
  have o32 : ∀ l, coordPartial l (fun q => kerrBL M a q 3 2) p = 0 := partial_off fun q => by simp [kerrBL]
  have i01 : kerrInv M a p 0 1 = 0 := by simp [kerrInv]
  have i02 : kerrInv M a p 0 2 = 0 := by simp [kerrInv]
  have i10 : kerrInv M a p 1 0 = 0 := by simp [kerrInv]
  have i12 : kerrInv M a p 1 2 = 0 := by simp [kerrInv]
  have i13 : kerrInv M a p 1 3 = 0 := by simp [kerrInv]
  have i20 : kerrInv M a p 2 0 = 0 := by simp [kerrInv]
  have i21 : kerrInv M a p 2 1 = 0 := by simp [kerrInv]
  have i23 : kerrInv M a p 2 3 = 0 := by simp [kerrInv]
  have i31 : kerrInv M a p 3 1 = 0 := by simp [kerrInv]
  have i32 : kerrInv M a p 3 2 = 0 := by simp [kerrInv]
  have i00 : kerrInv M a p 0 0 = -(((p 1 ^ 2 + a ^ 2) ^ 2 - Del M a (p 1) * a ^ 2 * sin (p 2) ^ 2) /
      (Sig a (p 1) (p 2) * Del M a (p 1))) := by simp [kerrInv]
  have i03 : kerrInv M a p 0 3 = -(2 * M * a * p 1 / (Sig a (p 1) (p 2) * Del M a (p 1))) := by simp [kerrInv]
  have i30 : kerrInv M a p 3 0 = -(2 * M * a * p 1 / (Sig a (p 1) (p 2) * Del M a (p 1))) := by simp [kerrInv]
  have i11 : kerrInv M a p 1 1 = Del M a (p 1) / Sig a (p 1) (p 2) := by simp [kerrInv]
  have i22 : kerrInv M a p 2 2 = 1 / Sig a (p 1) (p 2) := by simp [kerrInv]
  have i33 : kerrInv M a p 3 3 = (Del M a (p 1) - a ^ 2 * sin (p 2) ^ 2) /
      (Sig a (p 1) (p 2) * Del M a (p 1) * sin (p 2) ^ 2) := by simp [kerrInv]
  have hc : cos (p 2) ^ 2 = 1 - sin (p 2) ^ 2 := by linear_combination sin_sq_add_cos_sq (p 2)
  have eS : Sig a (p 1) (p 2) = p 1 ^ 2 + a ^ 2 * (1 - sin (p 2) ^ 2) := by rw [← hc]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [contracted, christoffel, inverseMetric_kerrBL hp, Fin.sum_univ_four, partial_zero, partial_three,
      o01, o02, o10, o12, o13, o20, o21, o23, o31, o32, i01, i02, i10, i12, i13, i20, i21, i23, i31, i32, partial_pt,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, sub_self]
  · rw [(partial_tt hS).1, (partial_tp hS).1, (partial_rr hD).1, partial_hh.1, (partial_pp hS).1, i00, i03, i30, i11, i22, i33]
    have eD : Del M a (p 1) = p 1 ^ 2 - 2 * M * p 1 + a ^ 2 := rfl
    generalize Sig a (p 1) (p 2) = S at *
    generalize Del M a (p 1) = Δ at *
    generalize sin (p 2) = s at *
    generalize p 1 = r at *
    field_simp
    rw [eS, eD]
    ring
  · rw [(partial_tt hS).2, (partial_tp hS).2, (partial_rr hD).2, partial_hh.2, (partial_pp hS).2, i00, i03, i30, i11, i22, i33]
    have eD : Del M a (p 1) = p 1 ^ 2 - 2 * M * p 1 + a ^ 2 := rfl
    generalize Sig a (p 1) (p 2) = S at *
    generalize Del M a (p 1) = Δ at *
    generalize sin (p 2) = s at *
    generalize cos (p 2) = c at *
    generalize p 1 = r at *
    field_simp
    rw [eS, eD]
    ring

/-- **The wave operator of the Kerr metric**, on a function that is `C²` at a point of the domain. -/
theorem sig_mul_waveOpC (hp : p ∈ kerrDomain M a) {Φ : Coord 4 → ℂ} (hΦ : ContDiffAt ℝ 2 Φ p) :
    (Sig a (p 1) (p 2) : ℂ) * waveOpC (kerrBL M a) Φ p =
      -(((p 1 ^ 2 + a ^ 2) ^ 2 / Del M a (p 1) - a ^ 2 * sin (p 2) ^ 2 : ℝ) : ℂ) * coordPartial 0 (coordPartial 0 Φ) p
      - ((4 * M * a * p 1 / Del M a (p 1) : ℝ) : ℂ) * coordPartial 0 (coordPartial 3 Φ) p
      + ((1 / sin (p 2) ^ 2 - a ^ 2 / Del M a (p 1) : ℝ) : ℂ) * coordPartial 3 (coordPartial 3 Φ) p
      + ((Del M a (p 1) : ℂ) * coordPartial 1 (coordPartial 1 Φ) p + ((2 * p 1 - 2 * M : ℝ) : ℂ) * coordPartial 1 Φ p)
      + (coordPartial 2 (coordPartial 2 Φ) p + ((cos (p 2) / sin (p 2) : ℝ) : ℂ) * coordPartial 2 Φ p) := by
  obtain ⟨hS, hD, hs⟩ := id hp
  obtain ⟨c0, c1, c2, c3⟩ := contracted_kerr hp
  have hS' : (Sig a (p 1) (p 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hS
  have hD' : (Del M a (p 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD
  have hs' : (sin (p 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  rw [waveOpC_eq_contracted, inverseMetric_kerrBL hp]
  simp only [Fin.sum_univ_four, c0, c1, c2, c3]
  rw [coordPartial_comm hΦ 3 0]
  simp only [kerrInv, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val, cons_val_fin_one]
  push_cast at *
  generalize (Sig a (p 1) (p 2) : ℂ) = S at *
  generalize (Del M a (p 1) : ℂ) = Δ at *
  field_simp
  ring

end RH.GravityLaw.KerrWave
