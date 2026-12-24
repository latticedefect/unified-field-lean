import Vendor.Whole.Dec24.GravityLaw.Calculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# The T³ Gowdy metric and its Christoffel symbols

* `gowdy P Q lam`: the metric `e^((τ−λ)/2)(−e^(−2τ) dτ² + dθ²) + e^(−τ)(e^P (dσ + Q dδ)² + e^(−P) dδ²)` on `(τ, θ, σ, δ)`,
  with `P`, `Q`, `λ` functions on the plane of `(τ, θ)`; `quad_gowdy` is that line element, `isLorentzianAt_gowdy` its
  signature.
* `christoffel_gowdy`: its Christoffel symbols are the explicit functions `gam` of the jet of `(P, Q, λ)`.

On the proof path: the vacuum equations of a circle of points are computed from these symbols.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Gowdy

open RH.GravityLaw RH.GravityLaw.Calculus
open scoped BigOperators Topology Matrix
open Filter

/-! ## 1. The metric -/

/-- The projection `(τ, θ, σ, δ) ↦ (τ, θ)`. -/
def base (p : Coord 4) : Coord 2 := ![p 0, p 1]

/-- The T³ Gowdy metric. -/
def gowdy (P Q lam : Coord 2 → ℝ) : MetricField 4 := fun p =>
  !![-(Real.exp ((p 0 - lam (base p)) / 2) * Real.exp (-2 * p 0)), 0, 0, 0;
    0, Real.exp ((p 0 - lam (base p)) / 2), 0, 0;
    0, 0, Real.exp (-p 0) * Real.exp (P (base p)), Real.exp (-p 0) * (Real.exp (P (base p)) * Q (base p));
    0, 0, Real.exp (-p 0) * (Real.exp (P (base p)) * Q (base p)),
      Real.exp (-p 0) * (Real.exp (P (base p)) * Q (base p) ^ 2 + Real.exp (-P (base p)))]

/-- **The line element**: `e^((τ−λ)/2)(−e^(−2τ) dτ² + dθ²) + e^(−τ)(e^P (dσ + Q dδ)² + e^(−P) dδ²)`. -/
theorem quad_gowdy (P Q lam : Coord 2 → ℝ) (p v : Coord 4) :
    quad (gowdy P Q lam) p v =
      Real.exp ((p 0 - lam (base p)) / 2) * (-Real.exp (-2 * p 0) * v 0 ^ 2 + v 1 ^ 2) +
        Real.exp (-p 0) * (Real.exp (P (base p)) * (v 2 + Q (base p) * v 3) ^ 2 +
          Real.exp (-P (base p)) * v 3 ^ 2) := by
  simp [quad, gowdy, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

/-- The values at a point of `P`, `Q`, `λ`, their first two derivatives (`0` for `τ`, `1` for `θ`), and
`E = e^P`, `S = e^(−τ)`, `W = e^((τ−λ)/2)`. -/
structure Jet where
  (Q P0 P1 Q0 Q1 L0 L1 P00 P01 P11 Q00 Q01 Q11 L00 L01 L11 E S W : ℝ)

/-- The jet of `(P, Q, λ)` at a point of space-time. -/
def jt (P Q lam : Coord 2 → ℝ) (p : Coord 4) : Jet where
  Q := Q (base p)
  P0 := coordPartial 0 P (base p)
  P1 := coordPartial 1 P (base p)
  Q0 := coordPartial 0 Q (base p)
  Q1 := coordPartial 1 Q (base p)
  L0 := coordPartial 0 lam (base p)
  L1 := coordPartial 1 lam (base p)
  P00 := coordPartial 0 (coordPartial 0 P) (base p)
  P01 := coordPartial 0 (coordPartial 1 P) (base p)
  P11 := coordPartial 1 (coordPartial 1 P) (base p)
  Q00 := coordPartial 0 (coordPartial 0 Q) (base p)
  Q01 := coordPartial 0 (coordPartial 1 Q) (base p)
  Q11 := coordPartial 1 (coordPartial 1 Q) (base p)
  L00 := coordPartial 0 (coordPartial 0 lam) (base p)
  L01 := coordPartial 0 (coordPartial 1 lam) (base p)
  L11 := coordPartial 1 (coordPartial 1 lam) (base p)
  E := Real.exp (P (base p))
  S := Real.exp (-p 0)
  W := Real.exp ((p 0 - lam (base p)) / 2)

theorem jt_E_ne (P Q lam : Coord 2 → ℝ) (p : Coord 4) : (jt P Q lam p).E ≠ 0 := Real.exp_ne_zero _
theorem jt_S_ne (P Q lam : Coord 2 → ℝ) (p : Coord 4) : (jt P Q lam p).S ≠ 0 := Real.exp_ne_zero _
theorem jt_W_ne (P Q lam : Coord 2 → ℝ) (p : Coord 4) : (jt P Q lam p).W ≠ 0 := Real.exp_ne_zero _

/-- The metric in the jet. -/
def gm (j : Jet) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-(j.W * j.S ^ 2), 0, 0, 0; 0, j.W, 0, 0; 0, 0, j.S * j.E, j.S * (j.E * j.Q);
    0, 0, j.S * (j.E * j.Q), j.S * (j.E * j.Q ^ 2 + j.E⁻¹)]

theorem gowdy_eq (P Q lam : Coord 2 → ℝ) (p : Coord 4) : gowdy P Q lam p = gm (jt P Q lam p) := by
  have h : Real.exp (-2 * p 0) = Real.exp (-p 0) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  simp only [gowdy, gm, jt, h, Real.exp_neg (P (base p))]

/-- The inverse metric. -/
def gmInv (j : Jet) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-(j.W⁻¹ * j.S⁻¹ ^ 2), 0, 0, 0; 0, j.W⁻¹, 0, 0;
    0, 0, j.S⁻¹ * (j.E * j.Q ^ 2 + j.E⁻¹), -(j.S⁻¹ * (j.E * j.Q)); 0, 0, -(j.S⁻¹ * (j.E * j.Q)), j.S⁻¹ * j.E]

theorem gm_mul_inv {j : Jet} (hE : j.E ≠ 0) (hS : j.S ≠ 0) (hW : j.W ≠ 0) : gm j * gmInv j = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [gm, gmInv, Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;> ring

theorem inverseMetric_gowdy (P Q lam : Coord 2 → ℝ) (p : Coord 4) :
    inverseMetric (gowdy P Q lam) p = gmInv (jt P Q lam p) :=
  inverseMetric_of_mul_eq_one (by
    rw [gowdy_eq]; exact gm_mul_inv (jt_E_ne _ _ _ _) (jt_S_ne _ _ _ _) (jt_W_ne _ _ _ _))

/-- **The Gowdy metric is Lorentzian at every point**, for all functions `P`, `Q`, `λ`. -/
theorem isLorentzianAt_gowdy (P Q lam : Coord 2 → ℝ) (p : Coord 4) : IsLorentzianAt (gowdy P Q lam) p := by
  set w := Real.exp (-(p 0 - lam (base p)) / 4) with hw
  set s := Real.exp (p 0) with hs
  set r := Real.exp (p 0 / 2) with hr
  set e := Real.exp (P (base p) / 2) with he
  have hw0 : w ≠ 0 := Real.exp_ne_zero _
  have hs0 : s ≠ 0 := Real.exp_ne_zero _
  have hr0 : r ≠ 0 := Real.exp_ne_zero _
  have he0 : e ≠ 0 := Real.exp_ne_zero _
  have e1 : Real.exp ((p 0 - lam (base p)) / 2) = (w ^ 2)⁻¹ := by
    rw [hw, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  have e2 : Real.exp (-2 * p 0) = (s ^ 2)⁻¹ := by
    rw [hs, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  have e3 : Real.exp (-p 0) = (r ^ 2)⁻¹ := by
    rw [hr, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  have e4 : Real.exp (P (base p)) = e ^ 2 := by
    rw [he, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e5 : Real.exp (-P (base p)) = (e ^ 2)⁻¹ := by rw [Real.exp_neg, e4]
  refine ⟨?_, !![w * s, 0, 0, 0; 0, w, 0, 0; 0, 0, r * e⁻¹, -(r * e * Q (base p)); 0, 0, 0, r * e], 0, ?_, ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;> simp [gowdy]
  · rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove, hw0, hs0, hr0, he0]
  · simp only [gowdy, e1, e2, e3, e4, e5]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;>
      first | ring1 | simp

/-! ## 2. Functions of `(τ, θ)` on space-time -/

/-- `f` is differentiable at `p` with partial derivatives `(a, b, 0, 0)`. -/
structure HasPD (f : Coord 4 → ℝ) (a b : ℝ) (p : Coord 4) : Prop where
  diff : DifferentiableAt ℝ f p
  part : ∀ l, coordPartial l f p = (![a, b, 0, 0] : Fin 4 → ℝ) l

namespace HasPD

variable {f g : Coord 4 → ℝ} {a b c d : ℝ} {p : Coord 4}

theorem congr (h : HasPD f a b p) (ha : a = c) (hb : b = d) : HasPD f c d p := by subst ha hb; exact h

theorem const (c : ℝ) : HasPD (fun _ => c) 0 0 p :=
  ⟨differentiableAt_const _, fun l => by rw [coordPartial_const]; fin_cases l <;> rfl⟩

theorem add (hf : HasPD f a b p) (hg : HasPD g c d p) : HasPD (fun q => f q + g q) (a + c) (b + d) p :=
  ⟨hf.diff.fun_add hg.diff, fun l => by
    rw [coordPartial_add hf.diff hg.diff, hf.part, hg.part]; fin_cases l <;> simp⟩

theorem sub (hf : HasPD f a b p) (hg : HasPD g c d p) : HasPD (fun q => f q - g q) (a - c) (b - d) p :=
  ⟨hf.diff.fun_sub hg.diff, fun l => by
    rw [coordPartial_sub hf.diff hg.diff, hf.part, hg.part]; fin_cases l <;> simp⟩

theorem neg (hf : HasPD f a b p) : HasPD (fun q => -f q) (-a) (-b) p :=
  ⟨hf.diff.fun_neg, fun l => by rw [coordPartial_neg, hf.part]; fin_cases l <;> simp⟩

theorem mul (hf : HasPD f a b p) (hg : HasPD g c d p) :
    HasPD (fun q => f q * g q) (a * g p + f p * c) (b * g p + f p * d) p :=
  ⟨hf.diff.fun_mul hg.diff, fun l => by
    rw [coordPartial_mul hf.diff hg.diff, hf.part, hg.part]; fin_cases l <;> simp⟩

theorem sq (hf : HasPD f a b p) : HasPD (fun q => f q ^ 2) (2 * f p * a) (2 * f p * b) p :=
  ⟨hf.diff.fun_pow 2, fun l => by
    rw [coordPartial_pow hf.diff, hf.part]; fin_cases l <;> simp⟩

theorem exp (hf : HasPD f a b p) :
    HasPD (fun q => Real.exp (f q)) (Real.exp (f p) * a) (Real.exp (f p) * b) p :=
  ⟨hf.diff.exp, fun l => by rw [coordPartial_exp hf.diff, hf.part]; fin_cases l <;> simp⟩

end HasPD

/-- A function of `(τ, θ)` read on space-time. -/
theorem hasPD_base {F : Coord 2 → ℝ} {p : Coord 4} (hF : DifferentiableAt ℝ F (base p)) :
    HasPD (fun q => F (base q)) (coordPartial 0 F (base p)) (coordPartial 1 F (base p)) p := by
  let L : Coord 4 →L[ℝ] Coord 2 :=
    ContinuousLinearMap.pi ![ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0,
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1]
  have hL : (base : Coord 4 → Coord 2) = L := by
    funext q; ext i; fin_cases i <;> rfl
  have hb : HasFDerivAt base L p := by rw [hL]; exact L.hasFDerivAt
  have h := hF.hasFDerivAt.comp p hb
  refine ⟨h.differentiableAt, fun l => ?_⟩
  have e : coordPartial l (fun q => F (base q)) p = fderiv ℝ F (base p) (L (Pi.single l 1)) :=
    congrArg (fun M : Coord 4 →L[ℝ] ℝ => M (Pi.single l 1)) h.fderiv
  rw [e]
  have k0 : L (Pi.single 0 1) = Pi.single 0 1 := by ext i; fin_cases i <;> simp [L]
  have k1 : L (Pi.single 1 1) = Pi.single 1 1 := by ext i; fin_cases i <;> simp [L]
  have k2 : L (Pi.single 2 1) = 0 := by ext i; fin_cases i <;> simp [L]
  have k3 : L (Pi.single 3 1) = 0 := by ext i; fin_cases i <;> simp [L]
  fin_cases l
  · exact congrArg _ k0
  · exact congrArg _ k1
  · exact (congrArg _ k2).trans (map_zero _)
  · exact (congrArg _ k3).trans (map_zero _)

theorem hasPD_tau (p : Coord 4) : HasPD (fun q => q 0) 1 0 p :=
  ⟨differentiableAt_apply 0 p, fun l => by rw [coordPartial_coord]; fin_cases l <;> simp⟩

/-- Derivatives of a combination of known functions, up to the final algebra. -/
macro "hpd" : tactic => `(tactic| repeat' first
  | assumption
  | exact HasPD.const _
  | apply HasPD.add
  | apply HasPD.sub
  | apply HasPD.neg
  | apply HasPD.sq
  | apply HasPD.mul)

section Atoms

variable {P Q lam : Coord 2 → ℝ} {p : Coord 4}

theorem hasPD_E (hP : DifferentiableAt ℝ P (base p)) :
    HasPD (fun q => (jt P Q lam q).E) ((jt P Q lam p).E * (jt P Q lam p).P0) ((jt P Q lam p).E * (jt P Q lam p).P1) p :=
  (hasPD_base hP).exp

theorem hasPD_Ei (hP : DifferentiableAt ℝ P (base p)) :
    HasPD (fun q => (jt P Q lam q).E⁻¹) (-((jt P Q lam p).E⁻¹ * (jt P Q lam p).P0))
      (-((jt P Q lam p).E⁻¹ * (jt P Q lam p).P1)) p := by
  have h := (hasPD_base hP).neg.exp
  simp only [Real.exp_neg] at h
  exact h.congr (by simp [jt]) (by simp [jt])

theorem hasPD_S : HasPD (fun q => (jt P Q lam q).S) (-(jt P Q lam p).S) 0 p :=
  (hasPD_tau p).neg.exp.congr (by simp [jt]) (by simp)

theorem hasPD_Si : HasPD (fun q => (jt P Q lam q).S⁻¹) ((jt P Q lam p).S⁻¹) 0 p := by
  have h := (hasPD_tau p).exp
  have e : (fun q => (jt P Q lam q).S⁻¹) = fun q : Coord 4 => Real.exp (q 0) := by
    funext q; simp [jt, Real.exp_neg]
  rw [e]
  exact h.congr (by simp [jt, Real.exp_neg]) (by simp)

theorem hasPD_W (hL : DifferentiableAt ℝ lam (base p)) :
    HasPD (fun q => (jt P Q lam q).W) ((jt P Q lam p).W * ((1 - (jt P Q lam p).L0) / 2))
      (-((jt P Q lam p).W * ((jt P Q lam p).L1 / 2))) p := by
  have h := (((hasPD_tau p).sub (hasPD_base hL)).mul (HasPD.const (1 / 2))).exp
  have e : (fun q => (jt P Q lam q).W) = fun q : Coord 4 => Real.exp ((q 0 - lam (base q)) * (1 / 2)) := by
    funext q; simp only [jt]; congr 1; ring
  have e' : (jt P Q lam p).W = Real.exp ((p 0 - lam (base p)) * (1 / 2)) := congrFun e p
  rw [e]
  refine h.congr ?_ ?_ <;> rw [e'] <;> simp only [jt] <;> ring

theorem hasPD_Wi (hL : DifferentiableAt ℝ lam (base p)) :
    HasPD (fun q => (jt P Q lam q).W⁻¹) (-((jt P Q lam p).W⁻¹ * ((1 - (jt P Q lam p).L0) / 2)))
      ((jt P Q lam p).W⁻¹ * ((jt P Q lam p).L1 / 2)) p := by
  have h := (((hasPD_tau p).sub (hasPD_base hL)).mul (HasPD.const (-(1 / 2)))).exp
  have e : (fun q => (jt P Q lam q).W⁻¹) = fun q : Coord 4 => Real.exp ((q 0 - lam (base q)) * (-(1 / 2))) := by
    funext q; simp only [jt, ← Real.exp_neg]; congr 1; ring
  have e' : (jt P Q lam p).W⁻¹ = Real.exp ((p 0 - lam (base p)) * (-(1 / 2))) := congrFun e p
  rw [e]
  refine h.congr ?_ ?_ <;> rw [e'] <;> simp only [jt] <;> ring

theorem hasPD_Q (hQ : DifferentiableAt ℝ Q (base p)) :
    HasPD (fun q => (jt P Q lam q).Q) (jt P Q lam p).Q0 (jt P Q lam p).Q1 p := hasPD_base hQ

end Atoms

/-! ## 3. The Christoffel symbols -/

/-- The derivatives of the metric: `gmT = ∂_τ g`, `gmX = ∂_θ g`. -/
def gmT (j : Jet) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![j.W * j.S ^ 2 * (2 - (1 - j.L0) / 2), 0, 0, 0; 0, j.W * ((1 - j.L0) / 2), 0, 0;
    0, 0, j.S * j.E * (j.P0 - 1), j.S * j.E * (j.Q * (j.P0 - 1) + j.Q0);
    0, 0, j.S * j.E * (j.Q * (j.P0 - 1) + j.Q0),
      j.S * (j.E * (j.Q ^ 2 * (j.P0 - 1) + 2 * j.Q * j.Q0) - j.E⁻¹ * (j.P0 + 1))]

@[inherit_doc gmT]
def gmX (j : Jet) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![j.W * j.S ^ 2 * (j.L1 / 2), 0, 0, 0; 0, -(j.W * (j.L1 / 2)), 0, 0;
    0, 0, j.S * j.E * j.P1, j.S * j.E * (j.Q * j.P1 + j.Q1);
    0, 0, j.S * j.E * (j.Q * j.P1 + j.Q1), j.S * (j.E * (j.Q ^ 2 * j.P1 + 2 * j.Q * j.Q1) - j.E⁻¹ * j.P1)]

theorem hasPD_gowdy {P Q lam : Coord 2 → ℝ} {p : Coord 4} (hP : DifferentiableAt ℝ P (base p))
    (hQ : DifferentiableAt ℝ Q (base p)) (hL : DifferentiableAt ℝ lam (base p)) (i j : Fin 4) :
    HasPD (fun q => gowdy P Q lam q i j) (gmT (jt P Q lam p) i j) (gmX (jt P Q lam p) i j) p := by
  simp only [gowdy_eq]
  have h1 := hasPD_E (Q := Q) (lam := lam) hP
  have h2 := hasPD_Ei (Q := Q) (lam := lam) hP
  have h3 := hasPD_S (P := P) (Q := Q) (lam := lam) (p := p)
  have h4 := hasPD_W (P := P) (Q := Q) hL
  have h5 := hasPD_Q (P := P) (lam := lam) hQ
  fin_cases i <;> fin_cases j <;>
    simp only [gm, gmT, gmX, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
    | exact HasPD.const 0
    | (apply HasPD.congr
       · hpd
       all_goals ring)

/-- The Christoffel symbols `gam j k i i' = Γ^k_{i i'}` in the jet. -/
def gam (j : Jet) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
  | 0 => !![-((1 / 4) * j.L0) - (3 / 4), -((1 / 4) * j.L1), 0, 0;
      -((1 / 4) * j.L1), -((1 / 4) * j.L0 * j.S⁻¹ ^ 2) + (1 / 4) * j.S⁻¹ ^ 2, 0, 0;
      0, 0, (1 / 2) * j.P0 * j.E * j.S⁻¹ * j.W⁻¹ - (1 / 2) * j.E * j.S⁻¹ * j.W⁻¹,
        (1 / 2) * j.Q * j.P0 * j.E * j.S⁻¹ * j.W⁻¹ - (1 / 2) * j.Q * j.E * j.S⁻¹ * j.W⁻¹ +
        (1 / 2) * j.Q0 * j.E * j.S⁻¹ * j.W⁻¹;
      0, 0, (1 / 2) * j.Q * j.P0 * j.E * j.S⁻¹ * j.W⁻¹ - (1 / 2) * j.Q * j.E * j.S⁻¹ * j.W⁻¹ +
        (1 / 2) * j.Q0 * j.E * j.S⁻¹ * j.W⁻¹, (1 / 2) * j.Q ^ 2 * j.P0 * j.E * j.S⁻¹ * j.W⁻¹ -
        (1 / 2) * j.Q ^ 2 * j.E * j.S⁻¹ * j.W⁻¹ + j.Q * j.Q0 * j.E * j.S⁻¹ * j.W⁻¹ -
        (1 / 2) * j.P0 * j.E⁻¹ * j.S⁻¹ * j.W⁻¹ - (1 / 2) * j.E⁻¹ * j.S⁻¹ * j.W⁻¹]
  | 1 => !![-((1 / 4) * j.L1 * j.S ^ 2), -((1 / 4) * j.L0) + (1 / 4), 0, 0;
      -((1 / 4) * j.L0) + (1 / 4), -((1 / 4) * j.L1), 0, 0;
      0, 0, -((1 / 2) * j.P1 * j.E * j.S * j.W⁻¹), -((1 / 2) * j.Q * j.P1 * j.E * j.S * j.W⁻¹) -
        (1 / 2) * j.Q1 * j.E * j.S * j.W⁻¹;
      0, 0, -((1 / 2) * j.Q * j.P1 * j.E * j.S * j.W⁻¹) - (1 / 2) * j.Q1 * j.E * j.S * j.W⁻¹,
        -((1 / 2) * j.Q ^ 2 * j.P1 * j.E * j.S * j.W⁻¹) - j.Q * j.Q1 * j.E * j.S * j.W⁻¹ +
        (1 / 2) * j.P1 * j.E⁻¹ * j.S * j.W⁻¹]
  | 2 => !![0, 0, -((1 / 2) * j.Q * j.Q0 * j.E ^ 2) + (1 / 2) * j.P0 - (1 / 2),
        -((1 / 2) * j.Q ^ 2 * j.Q0 * j.E ^ 2) + j.Q * j.P0 + (1 / 2) * j.Q0;
      0, 0, -((1 / 2) * j.Q * j.Q1 * j.E ^ 2) + (1 / 2) * j.P1, -((1 / 2) * j.Q ^ 2 * j.Q1 * j.E ^ 2) +
        j.Q * j.P1 + (1 / 2) * j.Q1;
      -((1 / 2) * j.Q * j.Q0 * j.E ^ 2) + (1 / 2) * j.P0 - (1 / 2), -((1 / 2) * j.Q * j.Q1 * j.E ^ 2) +
        (1 / 2) * j.P1, 0, 0;
      -((1 / 2) * j.Q ^ 2 * j.Q0 * j.E ^ 2) + j.Q * j.P0 + (1 / 2) * j.Q0, -((1 / 2) * j.Q ^ 2 * j.Q1 * j.E ^ 2) +
        j.Q * j.P1 + (1 / 2) * j.Q1, 0, 0]
  | 3 => !![0, 0, (1 / 2) * j.Q0 * j.E ^ 2, (1 / 2) * j.Q * j.Q0 * j.E ^ 2 - (1 / 2) * j.P0 - (1 / 2);
      0, 0, (1 / 2) * j.Q1 * j.E ^ 2, (1 / 2) * j.Q * j.Q1 * j.E ^ 2 - (1 / 2) * j.P1;
      (1 / 2) * j.Q0 * j.E ^ 2, (1 / 2) * j.Q1 * j.E ^ 2, 0, 0;
      (1 / 2) * j.Q * j.Q0 * j.E ^ 2 - (1 / 2) * j.P0 - (1 / 2), (1 / 2) * j.Q * j.Q1 * j.E ^ 2 - (1 / 2) * j.P1,
        0, 0]

/-- **The Christoffel symbols of the Gowdy metric.** -/
theorem christoffel_gowdy {P Q lam : Coord 2 → ℝ} {p : Coord 4} (hP : DifferentiableAt ℝ P (base p))
    (hQ : DifferentiableAt ℝ Q (base p)) (hL : DifferentiableAt ℝ lam (base p)) (k i j : Fin 4) :
    christoffel (gowdy P Q lam) k i j p = gam (jt P Q lam p) k i j := by
  have hd : ∀ l i j, coordPartial l (fun q => gowdy P Q lam q i j) p =
      (![gmT (jt P Q lam p) i j, gmX (jt P Q lam p) i j, 0, 0] : Fin 4 → ℝ) l :=
    fun l i j => (hasPD_gowdy hP hQ hL i j).part l
  simp only [christoffel, hd, inverseMetric_gowdy]
  have hE := jt_E_ne P Q lam p
  have hS := jt_S_ne P Q lam p
  have hW := jt_W_ne P Q lam p
  generalize jt P Q lam p = t at *
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [gam, gmInv, gmT, gmX, Fin.sum_univ_four] <;> field_simp <;> ring

end RH.GravityLaw.Gowdy
