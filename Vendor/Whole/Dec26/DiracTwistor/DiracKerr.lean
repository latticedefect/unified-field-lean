import Vendor.Whole.Dec26.DiracTwistor.DiracCurved
import Vendor.Whole.Dec26.DiracTwistor.DiracTableA
import Vendor.Whole.Dec26.DiracTwistor.DiracTableB
import Vendor.Whole.Dec26.DiracTwistor.DiracTableC
import Vendor.Whole.Dec26.DiracTwistor.DiracGamma
import Vendor.Whole.Dec26.DiracTwistor.WalkerPenrose

/-!
# Dirac's operator of Kerr's hole in the frame of the twistor

Tom, 2026-12-26: "Set up Dirac's equation in curved Kerr and separate it using Z".

* `kerrFrame`, `kerrFrame_ip`: the null frame, in the tree's metric `kerrBL M a`. **`twistor_eigen`**: its vectors are the eigenvectors of the two-index twistor, with the eigenvalues `∓ρ`.
* **`spinOmega_kerr`**: the turning of the frame, from the metric's own Christoffel symbols, for every mass and spin.
* **`dirac_kerr`**: Dirac's operator on any spinor field, component by component.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Matrix Filter Topology RH.GravityLaw RH.GravityLaw.Horizon RH.GravityLaw.KerrGeodesic

variable {M a : ℝ} {p : Coord 4}

/-! ## The frame of the twistor -/

/-- `ρ = r − i a cos θ`, the eigenvalue of the twistor. -/
def rhoC (a : ℝ) (q : Coord 4) : ℂ := q 1 - Complex.I * a * Real.cos (q 2)
/-- `ρ̄ = r + i a cos θ`. -/
def rhoB (a : ℝ) (q : Coord 4) : ℂ := q 1 + Complex.I * a * Real.cos (q 2)

/-- The null frame of Kerr's hole: the outgoing and the ingoing light, and the two circular directions across. -/
def kerrFrame (M a : ℝ) : Frame := fun A q => eC a (q 1) (Real.sin (q 2)) (Sig a (q 1) (q 2)) (Del M a (q 1)) (rhoC a q) (rhoB a q) Complex.I A

theorem rho_mul (a : ℝ) (q : Coord 4) : ((Sig a (q 1) (q 2) : ℝ) : ℂ) = rhoC a q * rhoB a q := by
  unfold Sig rhoC rhoB
  push_cast
  linear_combination ((a : ℂ) ^ 2 * Complex.cos (q 2) ^ 2) * Complex.I_sq

/-- The relations between the letters of the tables at a point of the domain. -/
structure Letters (M a : ℝ) (q : Coord 4) : Prop where
  S0 : ((Sig a (q 1) (q 2) : ℝ) : ℂ) ≠ 0
  D0 : ((Del M a (q 1) : ℝ) : ℂ) ≠ 0
  s0 : ((Real.sin (q 2) : ℝ) : ℂ) ≠ 0
  R0 : rhoC a q ≠ 0
  Q0 : rhoB a q ≠ 0
  S' : ((Sig a (q 1) (q 2) : ℝ) : ℂ) = (q 1 : ℂ) ^ 2 + (a : ℂ) ^ 2 - (a : ℂ) ^ 2 * ((Real.sin (q 2) : ℝ) : ℂ) ^ 2
  D : ((Del M a (q 1) : ℝ) : ℂ) = (q 1 : ℂ) ^ 2 - 2 * M * q 1 + (a : ℂ) ^ 2
  c : ((Real.cos (q 2) : ℝ) : ℂ) ^ 2 = 1 - ((Real.sin (q 2) : ℝ) : ℂ) ^ 2

theorem letters {q : Coord 4} (hq : q ∈ kerrDomain M a) : Letters M a q := by
  have hS : ((Sig a (q 1) (q 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq.1
  have h := hS
  rw [rho_mul] at h
  exact ⟨hS, by exact_mod_cast hq.2.1, by exact_mod_cast hq.2.2, left_ne_zero_of_mul h, right_ne_zero_of_mul h, by rw [Sig_sin]; push_cast; ring, by unfold Del; push_cast; ring,
    by exact_mod_cast Real.cos_sq' (q 2)⟩

theorem kerrBL_cast (M a : ℝ) (q : Coord 4) : ∀ k l, ((kerrBL M a q k l : ℝ) : ℂ) =
    gC M a (q 1) (Real.sin (q 2)) (Sig a (q 1) (q 2)) (Del M a (q 1)) k l := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [kerrBL, gC, of_apply, cons_val', cons_val, cons_val_zero, cons_val_one, cons_val_fin_one, empty_val'] <;> push_cast <;> rfl

theorem lower_kerrFrame {q : Coord 4} (hq : q ∈ kerrDomain M a) (A l : Fin 4) : lowerV (kerrBL M a) (kerrFrame M a A) q l =
    fC a (q 1) (Real.sin (q 2)) (Sig a (q 1) (q 2)) (Del M a (q 1)) (rhoC a q) (rhoB a q) Complex.I A l := by
  have L := letters hq
  simp only [lowerV, kerrBL_cast]
  exact alg_lower L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c A l

/-- **The frame is null**, with `l · n = −2`, `m · m̄ = 2`, in the tree's metric. -/
theorem kerrFrame_ip {q : Coord 4} (hq : q ∈ kerrDomain M a) (A B : Fin 4) : ∑ l, lowerV (kerrBL M a) (kerrFrame M a A) q l * kerrFrame M a B q l = etaC A B := by
  have L := letters hq
  simp only [lower_kerrFrame hq]
  exact alg_eta L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c A B

theorem twistor2_eq_zC (a : ℝ) (q : Coord 4) : ∀ k j, twistor2 a q k j = zC a (q 1) (Real.sin (q 2)) (rhoC a q) Complex.I k j := by
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [twistor2, yano, yanoDual, zC, rhoC, of_apply, cons_val', cons_val, cons_val_zero, cons_val_one, cons_val_fin_one, empty_val'] <;> push_cast <;>
    first | ring1 | linear_combination (a * Complex.sin (q 2) * a * Complex.cos (q 2) : ℂ) * Complex.I_sq |
      linear_combination (-(a * Complex.sin (q 2) * a * Complex.cos (q 2)) : ℂ) * Complex.I_sq |
      linear_combination (Complex.sin (q 2) * ((q 1 : ℂ) ^ 2 + a ^ 2) * a * Complex.cos (q 2)) * Complex.I_sq |
      linear_combination (-(Complex.sin (q 2) * ((q 1 : ℂ) ^ 2 + a ^ 2) * a * Complex.cos (q 2))) * Complex.I_sq

/-- **The frame is the twistor's**: its four vectors are the eigenvectors of `Z`, with the eigenvalues `−ρ, ρ, −ρ, ρ`. -/
theorem twistor_eigen {q : Coord 4} (hq : q ∈ kerrDomain M a) (A k : Fin 4) :
    ∑ j, twistor2 a q k j * kerrFrame M a A q j = sgnZ A * rhoC a q * lowerV (kerrBL M a) (kerrFrame M a A) q k := by
  have L := letters hq
  rw [lower_kerrFrame hq]
  simp only [twistor2_eq_zC]
  exact alg_eigen L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c A k

/-! ## The partials of the frame -/

theorem diffC_div {f h : Coord 4 → ℂ} {q : Coord 4} (hf : DifferentiableAt ℝ f q) (hh : DifferentiableAt ℝ h q) (h0 : h q ≠ 0) :
    DifferentiableAt ℝ (fun x => f x / h x) q := by
  simp only [div_eq_mul_inv]; exact hf.fun_mul (hh.fun_inv h0)

theorem diff_kerrFrame {q : Coord 4} (hq : q ∈ kerrDomain M a) (A k : Fin 4) : DifferentiableAt ℝ (fun x => kerrFrame M a A x k) q := by
  have L := letters hq
  have d1 : DifferentiableAt ℝ (fun x : Coord 4 => ((x 1 : ℝ) : ℂ)) q := (hasFDerivAt_ofReal (f := fun x : Coord 4 => x 1) (by fun_prop) 0).1
  have ds : DifferentiableAt ℝ (fun x : Coord 4 => ((Real.sin (x 2) : ℝ) : ℂ)) q := (hasFDerivAt_ofReal (f := fun x : Coord 4 => Real.sin (x 2)) (by fun_prop) 0).1
  have dc : DifferentiableAt ℝ (fun x : Coord 4 => ((Real.cos (x 2) : ℝ) : ℂ)) q := (hasFDerivAt_ofReal (f := fun x : Coord 4 => Real.cos (x 2)) (by fun_prop) 0).1
  have dS : DifferentiableAt ℝ (fun x : Coord 4 => ((Sig a (x 1) (x 2) : ℝ) : ℂ)) q := (hasFDerivAt_ofReal (differentiableAt_Sig a q) 0).1
  have dD : DifferentiableAt ℝ (fun x : Coord 4 => ((Del M a (x 1) : ℝ) : ℂ)) q := (hasFDerivAt_ofReal (differentiableAt_Del M a q) 0).1
  have dR : DifferentiableAt ℝ (fun x => rhoC a x) q := d1.fun_sub (dc.const_mul (Complex.I * a))
  have dQ : DifferentiableAt ℝ (fun x => rhoB a x) q := d1.fun_add (dc.const_mul (Complex.I * a))
  have dn : DifferentiableAt ℝ (fun x : Coord 4 => ((x 1 : ℝ) : ℂ) ^ 2 + (a : ℂ) ^ 2) q := (d1.fun_pow 2).add_const _
  have cst : ∀ z : ℂ, DifferentiableAt ℝ (fun _ : Coord 4 => z) q := fun z => differentiableAt_const z
  have e20 := diffC_div (ds.const_mul (Complex.I * a)) dQ L.Q0
  have e30 := diffC_div (ds.const_mul (Complex.I * a)) dR L.R0
  revert A k
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> simp only [kerrFrame, eC, cons_val, cons_val_zero, cons_val_one]
  · exact diffC_div dn dD L.D0
  · exact cst 1
  · exact cst 0
  · exact diffC_div (cst a) dD L.D0
  · exact diffC_div dn dS L.S0
  · exact (diffC_div dD dS L.S0).fun_neg
  · exact cst 0
  · exact diffC_div (cst a) dS L.S0
  · exact e20
  · exact cst 0
  · exact diffC_div (cst 1) dQ L.Q0
  · exact diffC_div (cst Complex.I) (ds.fun_mul dQ) (mul_ne_zero L.s0 L.Q0)
  · exact e30.fun_neg
  · exact cst 0
  · exact diffC_div (cst 1) dR L.R0
  · exact (diffC_div (cst Complex.I) (ds.fun_mul dR) (mul_ne_zero L.s0 L.R0)).fun_neg

/-- The lowered frame as a function of `r` and `θ`. -/
def lowF (M a : ℝ) (A l : Fin 4) (r θ : ℝ) : ℂ :=
  fC a r (Real.sin θ) (Sig a r θ) (Del M a r) (r - Complex.I * a * Real.cos θ) (r + Complex.I * a * Real.cos θ) Complex.I A l

theorem coordPartial_rθC {F : ℝ → ℝ → ℂ} {q : Coord 4} (hF : DifferentiableAt ℝ (fun x : Coord 4 => F (x 1) (x 2)) q) {x y : ℂ}
    (h1 : HasDerivAt (fun r => F r (q 2)) x (q 1)) (h2 : HasDerivAt (fun θ => F (q 1) θ) y (q 2)) (m : Fin 4) :
    coordPartial m (fun x : Coord 4 => F (x 1) (x 2)) q = ![0, x, y, 0] m := by
  have h := Calculus.coordPartial_eq_deriv_update hF
  revert m
  refine all4 ?_ ?_ ?_ ?_
  · refine (h 0).trans ?_
    simp
  · refine (h 1).trans ?_
    simpa using h1.deriv
  · refine (h 2).trans ?_
    simpa using h2.deriv
  · refine (h 3).trans ?_
    simp

theorem hasDerivAt_lowF_r {r θ : ℝ} (hS : ((Sig a r θ : ℝ) : ℂ) ≠ 0) (hD : ((Del M a r : ℝ) : ℂ) ≠ 0) (hR : (r - Complex.I * a * Real.cos θ : ℂ) ≠ 0)
    (hQ : (r + Complex.I * a * Real.cos θ : ℂ) ≠ 0) : ∀ A l, HasDerivAt (fun x => lowF M a A l x θ)
      (dfC M a r (Real.sin θ) (Real.cos θ) (Sig a r θ) (Del M a r) (r - Complex.I * a * Real.cos θ) (r + Complex.I * a * Real.cos θ) Complex.I 1 A l) r := by
  have hx : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 r := by simpa using (hasDerivAt_id' r).ofReal_comp
  have Sr : HasDerivAt (fun x : ℝ => ((Sig a x θ : ℝ) : ℂ)) (2 * r) r := by simpa using (hasDerivAt_Sig_r a r θ).ofReal_comp
  have Dr : HasDerivAt (fun x : ℝ => ((Del M a x : ℝ) : ℂ)) (2 * r - 2 * M) r := by simpa using (hasDerivAt_Del M a r).ofReal_comp
  have Rr : HasDerivAt (fun x : ℝ => (x - Complex.I * a * Real.cos θ : ℂ)) 1 r := hx.sub_const _
  have Qr : HasDerivAt (fun x : ℝ => (x + Complex.I * a * Real.cos θ : ℂ)) 1 r := hx.add_const _
  have nr : HasDerivAt (fun x : ℝ => ((x : ℂ) ^ 2 + (a : ℂ) ^ 2)) (2 * r) r := by simpa using (hx.fun_pow 2).add_const ((a : ℂ) ^ 2)
  have k : ∀ z : ℂ, HasDerivAt (fun _ : ℝ => z) 0 r := fun z => hasDerivAt_const r z
  have DS := Dr.fun_div Sr hS
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [lowF, fC, dfC, cons_val, cons_val_zero, cons_val_one]
  · exact k _
  · exact (Sr.fun_div Dr hD).congr_deriv (by field_simp)
  · exact k _
  · exact k _
  · exact DS.fun_neg.congr_deriv (by field_simp)
  · exact k _
  · exact k _
  · exact (((Dr.mul_const (a : ℂ)).mul_const ((Real.sin θ : ℂ) ^ 2)).fun_div Sr hS).congr_deriv (by field_simp)
  · exact (((k (Complex.I * a * Real.sin θ)).fun_div Qr hQ).fun_neg).congr_deriv (by field_simp; ring)
  · exact k _
  · exact Rr
  · exact ((nr.const_mul (Complex.I * Real.sin θ)).fun_div Qr hQ).congr_deriv (by field_simp)
  · exact ((k (Complex.I * a * Real.sin θ)).fun_div Rr hR).congr_deriv (by field_simp; ring)
  · exact k _
  · exact Qr
  · exact ((nr.const_mul (Complex.I * Real.sin θ)).fun_div Rr hR).fun_neg.congr_deriv (by field_simp)

theorem hasDerivAt_lowF_θ {r θ : ℝ} (hS : ((Sig a r θ : ℝ) : ℂ) ≠ 0) (hR : (r - Complex.I * a * Real.cos θ : ℂ) ≠ 0)
    (hQ : (r + Complex.I * a * Real.cos θ : ℂ) ≠ 0) : ∀ A l, HasDerivAt (fun x => lowF M a A l r x)
      (dfC M a r (Real.sin θ) (Real.cos θ) (Sig a r θ) (Del M a r) (r - Complex.I * a * Real.cos θ) (r + Complex.I * a * Real.cos θ) Complex.I 2 A l) θ := by
  have hs : HasDerivAt (fun x : ℝ => ((Real.sin x : ℝ) : ℂ)) (Real.cos θ) θ := (Real.hasDerivAt_sin θ).ofReal_comp
  have hc : HasDerivAt (fun x : ℝ => ((Real.cos x : ℝ) : ℂ)) (-Real.sin θ) θ := by simpa using (Real.hasDerivAt_cos θ).ofReal_comp
  have St : HasDerivAt (fun x : ℝ => ((Sig a r x : ℝ) : ℂ)) (-(2 * a ^ 2 * Real.cos θ * Real.sin θ)) θ := by simpa using (hasDerivAt_Sig_θ a r θ).ofReal_comp
  have Rt : HasDerivAt (fun x : ℝ => (r - Complex.I * a * Real.cos x : ℂ)) (Complex.I * a * Real.sin θ) θ :=
    ((hc.const_mul (Complex.I * a)).const_sub (r : ℂ)).congr_deriv (by ring)
  have Qt : HasDerivAt (fun x : ℝ => (r + Complex.I * a * Real.cos x : ℂ)) (-(Complex.I * a * Real.sin θ)) θ :=
    ((hc.const_mul (Complex.I * a)).const_add (r : ℂ)).congr_deriv (by ring)
  have k : ∀ z : ℂ, HasDerivAt (fun _ : ℝ => z) 0 θ := fun z => hasDerivAt_const θ z
  have s2 : HasDerivAt (fun x : ℝ => ((Real.sin x : ℝ) : ℂ) ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by simpa using hs.fun_pow 2
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;>
    simp only [lowF, fC, dfC, cons_val, cons_val_zero, cons_val_one]
  · exact k _
  · exact St.div_const _
  · exact k _
  · exact (s2.const_mul (a : ℂ)).congr_deriv (by ring)
  · exact ((k (Del M a r)).fun_div St hS).fun_neg.congr_deriv (by field_simp; ring)
  · exact k _
  · exact k _
  · exact ((s2.const_mul ((Del M a r : ℂ) * a)).fun_div St hS).congr_deriv (by field_simp; ring)
  · exact ((hs.const_mul (Complex.I * a)).fun_div Qt hQ).fun_neg.congr_deriv (by field_simp; ring)
  · exact k _
  · exact Rt
  · exact (((hs.const_mul Complex.I).mul_const ((r : ℂ) ^ 2 + (a : ℂ) ^ 2)).fun_div Qt hQ).congr_deriv (by field_simp; ring)
  · exact ((hs.const_mul (Complex.I * a)).fun_div Rt hR).congr_deriv (by field_simp)
  · exact k _
  · exact Qt
  · exact (((hs.const_mul Complex.I).mul_const ((r : ℂ) ^ 2 + (a : ℂ) ^ 2)).fun_div Rt hR).fun_neg.congr_deriv (by field_simp; ring)

theorem coordPartial_lower {q : Coord 4} (hq : q ∈ kerrDomain M a) (m A l : Fin 4) : coordPartial m (fun x => lowerV (kerrBL M a) (kerrFrame M a A) x l) q =
    dfC M a (q 1) (Real.sin (q 2)) (Real.cos (q 2)) (Sig a (q 1) (q 2)) (Del M a (q 1)) (rhoC a q) (rhoB a q) Complex.I m A l := by
  have L := letters hq
  have hev : (fun x => lowerV (kerrBL M a) (kerrFrame M a A) x l) =ᶠ[𝓝 q] fun x => lowF M a A l (x 1) (x 2) :=
    Filter.mem_of_superset ((isOpen_domain M a).mem_nhds hq) fun x hx => lower_kerrFrame hx A l
  have hd : DifferentiableAt ℝ (fun x => lowerV (kerrBL M a) (kerrFrame M a A) x l) q := by
    unfold lowerV
    exact DifferentiableAt.fun_sum fun k _ => (diff_kerrFrame hq A k).fun_mul (hasFDerivAt_ofReal ((regular_BL hq).diff k l) 0).1
  have e : coordPartial m (fun x => lowerV (kerrBL M a) (kerrFrame M a A) x l) q = coordPartial m (fun x => lowF M a A l (x 1) (x 2)) q := by
    unfold coordPartial; rw [hev.fderiv_eq]
  rw [e, coordPartial_rθC (F := lowF M a A l) (hev.differentiableAt_iff.1 hd) (hasDerivAt_lowF_r L.S0 L.D0 L.R0 L.Q0 A l) (hasDerivAt_lowF_θ L.S0 L.R0 L.Q0 A l) m]
  clear e
  revert m
  refine all4 ?_ ?_ ?_ ?_
  · simp [dfC]
  · rfl
  · rfl
  · simp [dfC]

/-- **The spin connection of Kerr's hole in the twistor's frame**, for every mass and spin. -/
theorem spinOmega_kerr {q : Coord 4} (hq : q ∈ kerrDomain M a) (A B C : Fin 4) : spinOmega (kerrBL M a) (kerrFrame M a) A B C q =
    wC M a (q 1) (Real.sin (q 2)) (Real.cos (q 2)) (Sig a (q 1) (q 2)) (Del M a (q 1)) (rhoC a q) (rhoB a q) Complex.I A B C := by
  have L := letters hq
  have hdw : ∀ X Y Z, dw (kerrBL M a) (kerrFrame M a) X Y Z q =
      dwC M a (q 1) (Real.sin (q 2)) (Real.cos (q 2)) (Sig a (q 1) (q 2)) (Del M a (q 1)) (rhoC a q) (rhoB a q) Complex.I X Y Z := fun X Y Z => by
    simp only [dw, dwC, coordPartial_lower hq, kerrFrame]
  rw [spinOmega_koszul (regular_BL hq) (diff_kerrFrame hq) (η := etaC)
    (fun A B => Filter.mem_of_superset ((isOpen_domain M a).mem_nhds hq) fun x hx => kerrFrame_ip hx A B)]
  simp only [hdw]
  change omC M a (q 1) (Real.sin (q 2)) (Real.cos (q 2)) (Sig a (q 1) (q 2)) (Del M a (q 1)) (rhoC a q) (rhoB a q) Complex.I A B C = _
  revert A
  refine all4 ?_ ?_ ?_ ?_
  · exact alg_w0 L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c B C
  · exact alg_w1 L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c B C
  · exact alg_w2 L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c B C
  · exact alg_w3 L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c B C

/-- The derivative of a function along a vector of the frame. -/
def frameD (M a : ℝ) (A : Fin 4) (f : Coord 4 → ℂ) (q : Coord 4) : ℂ := ∑ m, kerrFrame M a A q m * coordPartial m f q

theorem sum_swap (f : Fin 4 → Fin 4 → ℂ) (N : Fin 4 → Fin 4 → Fin 4 → ℂ) (v : Fin 4 → ℂ) :
    ∑ A, ∑ z, f A z * ∑ y, N A z y * v y = ∑ y, (∑ A, ∑ z, f A z * N A z y) * v y := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun y A => ∑ z, f A z * N A z y * v y)]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

/-- **Dirac's operator of Kerr's hole**, component by component. -/
theorem dirac_kerr {q : Coord 4} (hq : q ∈ kerrDomain M a) (Ψ : Coord 4 → Fin 4 → ℂ) (x : Fin 4) : dirac (kerrBL M a) (kerrFrame M a) gam4 Ψ q x =
    ∑ A, ∑ z, gam4 A x z * frameD M a A (fun q => Ψ q z) q +
      ∑ y, tC M a (q 1) (Real.sin (q 2)) (Real.cos (q 2)) (Sig a (q 1) (q 2)) (rhoC a q) (rhoB a q) Complex.I x y * Ψ q y := by
  have L := letters hq
  have h1 : ∀ A z y, spinConn (kerrBL M a) (kerrFrame M a) gam4 A q z y = -(1 / 4) * ∑ B, ∑ C,
      wC M a (q 1) (Real.sin (q 2)) (Real.cos (q 2)) (Sig a (q 1) (q 2)) (Del M a (q 1)) (rhoC a q) (rhoB a q) Complex.I A B C * ∑ w, gam4 B z w * gam4 C w y := fun A z y => by
    rw [spinConn, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, spinOmega_kerr hq, gam4_mul]
  have h2 : dirac (kerrBL M a) (kerrFrame M a) gam4 Ψ q x = ∑ A, ∑ z, gam4 A x z * (frameD M a A (fun q => Ψ q z) q + ∑ y, spinConn (kerrBL M a) (kerrFrame M a) gam4 A q z y * Ψ q y) := by
    simp only [dirac, Finset.sum_apply, mulVec, dotProduct, spinDer, Pi.add_apply, frameD]
  rw [h2]
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  simp only [← alg_T L.S0 L.D0 L.s0 L.R0 L.Q0 Complex.I_sq rfl rfl (rho_mul a q) L.S' L.D L.c x, h1]
  exact sum_swap _ _ _

end RH.DiracTwistor
