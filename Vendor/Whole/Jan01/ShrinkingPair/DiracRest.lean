import Vendor.Whole.Dec26.DiracTwistor.DiracCurved
import Vendor.Whole.Jan01.ShrinkingPair.Throat

/-!
# Dirac's equation among bodies at rest, each with as much charge as mass

Tom, 2027-01-02: "Yes, go", to the electron at the charged hole. `RH.DiracTwistor.dirac` is Dirac's operator in any metric. Here it is worked out for the metric `−V⁻² dt² + V² (dx² + dy² + dz²)` of `Balanced.lean`, any number of bodies at rest, with their potential `1/V`.

* `still`: clocks and rods at rest. **`spin_still`**: how they turn: `ω_{ABC} = δ_{AC} w_B − δ_{AB} w_C`, `w` the slope of `log V`.
* **`dirac_still`**: so all that the curvature adds to Dirac's operator is half the slope of `log V`.
* `Charged`: Dirac's equation for a charge `q` and a mass `m`. **`dirac_rest_iff`**: for one frequency, and the wave divided by `√V`, it is `V (ω + q/V) χ = −i V⁻¹ Σ αₖ ∂ₖχ + m β χ` on flat space.

**What it teaches.** An electron among such bodies is a flat electron whose clock and rods are scaled by `V`. Nothing of its spin is turned by them, since the bodies hold still and the metric has one function in it.

**Triviality check.** The same scaling is in the books for static metrics. New in the tree, from the operator of `DiracCurved.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.DiracRest

open Complex Filter Topology Matrix RH.DiracTwistor RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.KerrGeodesic RH.GravityLaw.Linearised RH.ShrinkingPair.Weyl RH.ShrinkingPair.StaticLight RH.ShrinkingPair.Balanced RH.ShrinkingPair.SmallMoves RH.ShrinkingPair.Throat

local notation "pd" => coordPartial

/-! ## 1. Clocks and rods at rest -/

section frame
variable {V : Coord 3 → ℝ} {p : Coord 4}

/-- **Clocks and rods at rest**: each along its own direction, one unit long. -/
def still (V : Coord 3 → ℝ) : Frame := fun A q k => if k = A then ((Real.exp (-bal V A q) : ℝ) : ℂ) else 0

theorem still_size (h0 : 0 < V (space p)) : Real.exp (-bal V 0 p) = V (space p) ∧ ∀ i : Fin 3, Real.exp (-bal V i.succ p) = (V (space p))⁻¹ := by
  constructor
  · rw [bal_eq]
    show Real.exp (-(sig 0 * Real.log (V (space p)))) = _
    rw [show sig 0 = -1 from rfl, neg_one_mul, neg_neg, Real.exp_log h0]
  · intro i
    rw [bal_eq]
    show Real.exp (-(sig i.succ * Real.log (V (space p)))) = _
    rw [show sig i.succ = 1 from if_neg (Fin.succ_ne_zero i), one_mul, Real.exp_neg, Real.exp_log h0]

theorem lower_still (A : Fin 4) (q : Coord 4) (l : Fin 4) : lowerV (rest V) (still V A) q l = if l = A then ((sgn A * Real.exp (bal V A q) : ℝ) : ℂ) else 0 := by
  rw [lowerV, Finset.sum_eq_single A (fun k _ hk => by rw [still, if_neg hk, zero_mul]) (fun h => absurd (Finset.mem_univ _) h), still, if_pos rfl, rest, diagExp]
  by_cases h : l = A
  · subst h
    rw [if_pos rfl, Matrix.diagonal_apply_eq, ← ofReal_mul]
    congr 1
    have : Real.exp (2 * bal V l q) = Real.exp (bal V l q) * Real.exp (bal V l q) := by rw [← Real.exp_add]; congr 1; ring
    rw [this, Real.exp_neg]
    have := Real.exp_ne_zero (bal V l q)
    field_simp
  · rw [if_neg h, Matrix.diagonal_apply_ne' _ h, ofReal_zero, mul_zero]

theorem still_ip (A B : Fin 4) (q : Coord 4) : ∑ l, lowerV (rest V) (still V A) q l * still V B q l = if A = B then ((sgn A : ℝ) : ℂ) else 0 := by
  simp only [lower_still]
  rw [Finset.sum_eq_single A (fun k _ hk => by rw [if_neg hk, zero_mul]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, still]
  by_cases h : A = B
  · subst h
    rw [if_pos rfl, if_pos rfl, ← ofReal_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  · rw [if_neg h, if_neg h, mul_zero]

/-- The slope of `log V` along a clock or a rod. -/
def lean (V : Coord 3 → ℝ) (p : Coord 4) (A : Fin 4) : ℂ := ((Real.exp (-bal V A p) * D V p A : ℝ) : ℂ)

theorem lean_zero : lean V p 0 = 0 := by rw [lean, D_zero, mul_zero, ofReal_zero]

theorem sgn_sig (A : Fin 4) : sgn A * sig A = 1 := by
  refine Fin.cases ?_ (fun i => ?_) A
  · rw [show sgn 0 = -1 from rfl, show sig 0 = -1 from rfl]; norm_num
  · rw [sgn_succ, show sig i.succ = 1 from if_neg (Fin.succ_ne_zero i)]; norm_num

theorem dw_still (hV : ContDiffAt ℝ 2 V (space p)) (h0 : 0 < V (space p)) (X Y Z : Fin 4) : dw (rest V) (still V) X Y Z p = if Y = Z then lean V p X else 0 := by
  have db : DifferentiableAt ℝ (bal V Y) p := (smooth_bal hV h0 Y).differentiableAt (by norm_num)
  have e1 : ∀ l, coordPartial X (fun q => lowerV (rest V) (still V Y) q l) p = if l = Y then ((sgn Y * (Real.exp (bal V Y p) * (sig Y * D V p X)) : ℝ) : ℂ) else 0 := fun l => by
    by_cases h : l = Y
    · subst h
      have e : (fun q => lowerV (rest V) (still V l) q l) = fun q => ((sgn l * Real.exp (bal V l q) : ℝ) : ℂ) := funext fun q => by rw [lower_still, if_pos rfl]
      have d : DifferentiableAt ℝ (fun q => sgn l * Real.exp (bal V l q)) p := db.exp.const_mul _
      rw [e, if_pos rfl, (hasFDerivAt_ofReal d X).2, coordPartial_const_mul, coordPartial_real_comp Real.differentiableAt_exp db, Real.deriv_exp, pd_bal]
    · have e : (fun q => lowerV (rest V) (still V Y) q l) = fun _ => 0 := funext fun q => by rw [lower_still, if_neg h]
      rw [e, if_neg h, coordPartial]; simp
  rw [dw, Finset.sum_eq_single X (fun m _ hm => by rw [still, if_neg hm, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [e1]
  rw [Finset.sum_eq_single Y (fun l _ hl => by rw [if_neg hl, zero_mul]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, still, if_pos rfl, still]
  by_cases h : Y = Z
  · subst h
    rw [if_pos rfl, if_pos rfl, lean, ← ofReal_mul, ← ofReal_mul]
    congr 1
    have e2 : Real.exp (bal V Y p) * Real.exp (-bal V Y p) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have e3 := sgn_sig Y
    linear_combination (Real.exp (-bal V X p) * D V p X * sgn Y * sig Y) * e2 + (Real.exp (-bal V X p) * D V p X) * e3
  · rw [if_neg h, if_neg h, mul_zero, mul_zero]

/-- **How the clocks and rods turn.** -/
theorem spin_still (hV : ContDiffAt ℝ 2 V (space p)) (h0 : 0 < V (space p)) (A B C : Fin 4) : spinOmega (rest V) (still V) A B C p = (if A = C then lean V p B else 0) - if A = B then lean V p C else 0 := by
  have hE : ∀ A k, DifferentiableAt ℝ (fun q => still V A q k) p := fun A k => by
    have db : DifferentiableAt ℝ (bal V A) p := (smooth_bal hV h0 A).differentiableAt (by norm_num)
    by_cases h : k = A
    · simp only [still, if_pos h]
      exact (hasFDerivAt_ofReal db.neg.exp 0).1
    · simp only [still, if_neg h]; exact differentiableAt_const _
  rw [spinOmega_koszul (regular_rest hV h0) hE (η := fun A B => if A = B then ((sgn A : ℝ) : ℂ) else 0) (fun A B => Eventually.of_forall fun q => still_ip A B q)]
  simp only [dw_still hV h0]
  by_cases h1 : A = C <;> by_cases h2 : A = B <;> by_cases h3 : B = C <;> simp [h1, h2, h3, eq_comm] <;> first | done | ring | (exfalso; simp_all)

end frame

/-! ## 2. Dirac's operator -/

/-- Four matrices with Clifford's rules, for the signs `−, +, +, +`. -/
def Cliff (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) : Prop := ∀ A B, γ A * γ B + γ B * γ A = if A = B then ((2 * sgn A : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) else 0

section operator
variable {γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ}

theorem Cliff.sq (h : Cliff γ) (A : Fin 4) : γ A * γ A = ((sgn A : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h1 := h A A
  rw [if_pos rfl, ← two_smul ℂ, ofReal_mul, mul_smul] at h1
  exact smul_right_injective _ (two_ne_zero (α := ℂ)) (by simpa using h1)

theorem Cliff.sandwich (h : Cliff γ) (B : Fin 4) : ∑ A, γ A * (γ B * γ A) = ((2 * sgn B - 2 : ℝ) : ℂ) • γ B := by
  have e : ∀ A, γ A * (γ B * γ A) = -(((sgn A : ℝ) : ℂ) • γ B) + if A = B then ((2 * sgn A : ℝ) : ℂ) • γ A else 0 := fun A => by
    have h1 : γ A * γ B = -(γ B * γ A) + if A = B then ((2 * sgn A : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) else 0 := by rw [← h A B]; abel
    rw [← mul_assoc, h1, add_mul, neg_mul, mul_assoc, h.sq, mul_smul_comm, mul_one]
    congr 1
    split_ifs <;> simp
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_neg_distrib, ← Finset.sum_smul, ← neg_smul, ← add_smul]
  congr 1
  rw [Fin.sum_univ_four]
  simp only [sgn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast; ring

/-- What the turning of the clocks and rods comes to. -/
theorem Cliff.turning (h : Cliff γ) {w : Fin 4 → ℂ} (w0 : w 0 = 0) : ∑ A, γ A * ((-(1 / 4) : ℂ) • ∑ B, ∑ C, ((if A = C then w B else 0) - if A = B then w C else 0) • (γ B * γ C)) = (1 / 2 : ℂ) • ∑ C, w C • γ C := by
  have e1 : ∀ A, γ A * ((-(1 / 4) : ℂ) • ∑ B, ∑ C, ((if A = C then w B else 0) - if A = B then w C else 0) • (γ B * γ C)) = (-(1 / 4) : ℂ) • (∑ B, w B • (γ A * (γ B * γ A)) - ∑ C, w C • (γ A * (γ A * γ C))) := fun A => by
    rw [mul_smul_comm]
    congr 1
    have s1 : ∑ B, ∑ C, ((if A = C then w B else 0) - if A = B then w C else 0) • (γ B * γ C) = ∑ B, w B • (γ B * γ A) - ∑ C, w C • (γ A * γ C) := by
      simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [s1, mul_sub, Finset.mul_sum, Finset.mul_sum]
    simp only [mul_smul_comm]
  simp only [e1]
  rw [← Finset.smul_sum, Finset.sum_sub_distrib]
  have s2 : ∑ A, ∑ B, w B • (γ A * (γ B * γ A)) = 0 := by
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, h.sandwich]
    refine Finset.sum_eq_zero fun B _ => ?_
    refine Fin.cases ?_ (fun i => ?_) B
    · rw [w0, zero_smul]
    · rw [sgn_succ]; norm_num
  have s3 : ∑ A, ∑ C, w C • (γ A * (γ A * γ C)) = (2 : ℂ) • ∑ C, w C • γ C := by
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    have : ∀ A, γ A * (γ A * γ C) = ((sgn A : ℝ) : ℂ) • γ C := fun A => by rw [← mul_assoc, h.sq, smul_mul_assoc, one_mul]
    simp only [this]
    rw [← Finset.smul_sum, ← Finset.sum_smul, smul_comm (2 : ℂ)]
    congr 2
    rw [Fin.sum_univ_four]
    simp only [sgn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    push_cast; norm_num
  rw [s2, s3, zero_sub, smul_neg, ← neg_smul, smul_smul]
  norm_num

variable {V : Coord 3 → ℝ} {p : Coord 4}

/-- **All that the curvature adds is half the slope of `log V`.** -/
theorem dirac_still (h : Cliff γ) (hV : ContDiffAt ℝ 2 V (space p)) (h0 : 0 < V (space p)) (Ψ : Coord 4 → Fin 4 → ℂ) :
    dirac (rest V) (still V) γ Ψ p = ∑ B, ((Real.exp (-bal V B p) : ℝ) : ℂ) • (γ B *ᵥ fun s => pd B (fun q => Ψ q s) p + ((D V p B / 2 : ℝ) : ℂ) * Ψ p s) := by
  have e1 : ∀ A, (fun s => ∑ m, still V A p m * coordPartial m (fun q => Ψ q s) p) = ((Real.exp (-bal V A p) : ℝ) : ℂ) • fun s => pd A (fun q => Ψ q s) p := fun A => by
    funext s
    rw [Finset.sum_eq_single A (fun m _ hm => by rw [still, if_neg hm, zero_mul]) (fun h => absurd (Finset.mem_univ _) h), still, if_pos rfl]; rfl
  have e2 : ∑ A, γ A *ᵥ (spinConn (rest V) (still V) γ A p *ᵥ Ψ p) = (1 / 2 : ℂ) • ∑ C, lean V p C • (γ C *ᵥ Ψ p) := by
    simp only [mulVec_mulVec]
    rw [← Matrix.sum_mulVec]
    have : ∀ A, spinConn (rest V) (still V) γ A p = (-(1 / 4) : ℂ) • ∑ B, ∑ C, ((if A = C then lean V p B else 0) - if A = B then lean V p C else 0) • (γ B * γ C) := fun A => by
      rw [spinConn]; simp only [spin_still hV h0]
    simp only [this]
    rw [h.turning lean_zero, smul_mulVec, Matrix.sum_mulVec]
    simp only [smul_mulVec]
  have e3 : dirac (rest V) (still V) γ Ψ p = ∑ A, γ A *ᵥ (((Real.exp (-bal V A p) : ℝ) : ℂ) • fun s => pd A (fun q => Ψ q s) p) + ∑ A, γ A *ᵥ (spinConn (rest V) (still V) γ A p *ᵥ Ψ p) := by
    rw [dirac, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [spinDer, e1, mulVec_add]
  rw [e3, e2, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B _ => ?_
  have e4 : (fun s => pd B (fun q => Ψ q s) p + ((D V p B / 2 : ℝ) : ℂ) * Ψ p s) = (fun s => pd B (fun q => Ψ q s) p) + ((D V p B / 2 : ℝ) : ℂ) • Ψ p := rfl
  rw [e4, mulVec_add, smul_add, mulVec_smul, mulVec_smul, smul_smul, smul_smul, lean]
  congr 2
  push_cast; ring

/-- **Dirac's equation for a charge `q` and a mass `m`**, in the metric `g` with the potential `A` along the time, as in `Throat.ChargedWave`. -/
def Charged (g : MetricField 4) (E : Frame) (γ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) (A : Coord 4 → ℝ) (q m : ℝ) (Ψ : Coord 4 → Fin 4 → ℂ) (p : Coord 4) : Prop :=
  dirac g E γ Ψ p - ∑ B, (I * q * A p * E B p 0) • (γ B *ᵥ Ψ p) = (m : ℂ) • Ψ p

end operator

/-! ## 3. One frequency -/

/-- The matrices of `DiracCurved.lean`, from Dirac's `α` and `β`. -/
def gam (α : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ) (β : Matrix (Fin 4) (Fin 4) ℂ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ := Fin.cons (I • β) fun i => I • (β * α i)

theorem gam_cliff {α : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ} {β : Matrix (Fin 4) (Fin 4) ℂ} (Di : ElectronWave.IsDirac α β) : Cliff (gam α β) := by
  have ab : ∀ i, α i * β = -(β * α i) := Di.antiβ
  have g1 : ∀ i j, β * α i * (β * α j) = -(α i * α j) := fun i j => by
    rw [mul_assoc, ← mul_assoc (α i), ab, neg_mul, mul_neg, mul_assoc β (α i), ← mul_assoc β β, Di.sqβ, one_mul]
  have II : I * I = -1 := I_mul_I
  intro A B
  refine Fin.cases ?_ (fun i => ?_) A <;> refine Fin.cases ?_ (fun j => ?_) B
  · rw [gam, Fin.cons_zero, if_pos rfl, smul_mul_smul_comm, Di.sqβ, II, ← add_smul, show sgn 0 = -1 from rfl]
    congr 1; push_cast; ring
  · rw [gam, Fin.cons_zero, Fin.cons_succ, if_neg (Fin.succ_ne_zero j).symm, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add, mul_assoc β (α j), ab, mul_neg, add_neg_cancel, smul_zero]
  · rw [gam, Fin.cons_zero, Fin.cons_succ, if_neg (Fin.succ_ne_zero i), smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add, mul_assoc β (α i), ab, mul_neg, neg_add_cancel, smul_zero]
  · rw [gam, Fin.cons_succ, Fin.cons_succ, smul_mul_smul_comm, smul_mul_smul_comm, g1, g1, II]
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, Di.sqα, sgn_succ, neg_smul, one_smul, neg_neg, mul_one, ofReal_ofNat, two_smul]
    · rw [if_neg fun h' => h (Fin.succ_injective _ h'), Di.antiα i j h]; simp

section one
variable {V : Coord 3 → ℝ} {p : Coord 4} {α : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ} {β : Matrix (Fin 4) (Fin 4) ℂ}

/-- `1/√V`. -/
def dress (V : Coord 3 → ℝ) (p : Coord 4) : ℝ := Real.exp (-(1 / 2) * static (fun y => Real.log (V y)) p)

theorem dress_eq (h0 : 0 < V (space p)) : dress V p = (√(V (space p)))⁻¹ := by
  rw [dress, static, Real.sqrt_eq_rpow, ← Real.rpow_neg h0.le, Real.rpow_def_of_pos h0]; congr 1; ring

/-- The wave of one frequency, divided by `√V`. -/
def worn (V : Coord 3 → ℝ) (ω : ℝ) (χ : Coord 3 → Fin 4 → ℂ) (p : Coord 4) (s : Fin 4) : ℂ := ((dress V p : ℝ) : ℂ) * tone ω (fun y => χ y s) p

/-- The slopes of a wave with four parts. -/
def grad (i : Fin 3) (χ : Coord 3 → Fin 4 → ℂ) (y : Coord 3) : Fin 4 → ℂ := fun s => pd i (fun y => χ y s) y

theorem worn_slope (hV : ContDiffAt ℝ 2 V (space p)) (h0 : 0 < V (space p)) {ω : ℝ} {χ : Coord 3 → Fin 4 → ℂ} (hχ : ∀ s, DifferentiableAt ℝ (fun y => χ y s) (space p)) (B : Fin 4) (s : Fin 4) :
    pd B (fun q => worn V ω χ q s) p + ((D V p B / 2 : ℝ) : ℂ) * worn V ω χ p s = ((dress V p : ℝ) : ℂ) * pd B (tone ω fun y => χ y s) p := by
  have dl : DifferentiableAt ℝ (static fun y => Real.log (V y)) p := (contDiffAt_static (smooth_log hV h0)).differentiableAt (by norm_num)
  have dd : DifferentiableAt ℝ (dress V) p := (dl.const_mul _).exp
  have d1 : DifferentiableAt ℝ (fun q => ((dress V q : ℝ) : ℂ)) p := (hasFDerivAt_ofReal dd 0).1
  have d2 : DifferentiableAt ℝ (tone ω fun y => χ y s) p := by
    have e1 : DifferentiableAt ℝ (fun p : Coord 4 => cexp (-(I * ω * (p 0 : ℝ)))) p := by fun_prop
    exact e1.fun_mul ((hχ s).comp p space.differentiableAt)
  have e : pd B (dress V) p = -(D V p B / 2) * dress V p := by
    show pd B (fun q => Real.exp (-(1 / 2) * static (fun y => Real.log (V y)) q)) p = _
    rw [coordPartial_real_comp Real.differentiableAt_exp (dl.const_mul _), Real.deriv_exp, coordPartial_const_mul, dress, D]; ring
  show pd B (fun q => ((dress V q : ℝ) : ℂ) * tone ω (fun y => χ y s) q) p + _ = _
  rw [pd_mul d1 d2, (hasFDerivAt_ofReal dd B).2, e, worn]
  push_cast; ring

/-- **Dirac's equation among bodies at rest, for one frequency**, is an equation on flat space. -/
theorem dirac_rest_iff (Di : ElectronWave.IsDirac α β) (hV : ContDiffAt ℝ 2 V (space p)) (h0 : 0 < V (space p)) {q m ω : ℝ} {χ : Coord 3 → Fin 4 → ℂ} (hχ : ∀ s, DifferentiableAt ℝ (fun y => χ y s) (space p)) :
    Charged (rest V) (still V) (gam α β) (volt V) q m (worn V ω χ) p ↔
      ((V (space p) * (ω + q * (V (space p))⁻¹) : ℝ) : ℂ) • χ (space p) = (-(I * (V (space p) : ℂ)⁻¹)) • ∑ i, α i *ᵥ grad i χ (space p) + (m : ℂ) • (β *ᵥ χ (space p)) := by
  obtain ⟨s0, s1⟩ := still_size (V := V) (p := p) h0
  have hn : (V (space p) : ℂ) ≠ 0 := ofReal_ne_zero.2 h0.ne'
  set e : ℂ := ((dress V p : ℝ) : ℂ) * cexp (-(I * ω * (p 0 : ℝ))) with he
  have e0 : e ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 (Real.exp_ne_zero _)) (Complex.exp_ne_zero _)
  have w : worn V ω χ p = e • χ (space p) := funext fun s => by rw [worn, tone, he, Pi.smul_apply, smul_eq_mul]; ring
  have t0 : (fun s => pd 0 (fun q => worn V ω χ q s) p + ((D V p 0 / 2 : ℝ) : ℂ) * worn V ω χ p s) = (-(I * ω) * e) • χ (space p) := funext fun s => by
    rw [worn_slope hV h0 hχ, (pd_tone (hχ s)).1, tone, he, Pi.smul_apply, smul_eq_mul]; ring
  have t1 : ∀ i : Fin 3, (fun s => pd i.succ (fun q => worn V ω χ q s) p + ((D V p i.succ / 2 : ℝ) : ℂ) * worn V ω χ p s) = e • grad i χ (space p) := fun i => funext fun s => by
    rw [worn_slope hV h0 hχ, (pd_tone (hχ s)).2 i, tone, he, Pi.smul_apply, smul_eq_mul, grad]; ring
  have c0 : ∑ B, (I * q * (volt V p : ℂ) * still V B p 0) • (gam α β B *ᵥ worn V ω χ p) = (I * q * (volt V p : ℂ) * V (space p)) • (gam α β 0 *ᵥ worn V ω χ p) := by
    rw [Finset.sum_eq_single 0 (fun B _ hB => by rw [still, if_neg (Ne.symm hB), mul_zero, zero_smul]) (fun h => absurd (Finset.mem_univ _) h), still, if_pos rfl, s0]
  have key : dirac (rest V) (still V) (gam α β) (worn V ω χ) p - ∑ B, (I * q * (volt V p : ℂ) * still V B p 0) • (gam α β B *ᵥ worn V ω χ p) - (m : ℂ) • worn V ω χ p
      = e • (β *ᵥ (((V (space p) * (ω + q * (V (space p))⁻¹) : ℝ) : ℂ) • χ (space p) - ((-(I * (V (space p) : ℂ)⁻¹)) • ∑ i, α i *ᵥ grad i χ (space p) + (m : ℂ) • (β *ᵥ χ (space p))))) := by
    rw [dirac_still (gam_cliff Di) hV h0, Fin.sum_univ_succ, t0, c0, s0]
    simp only [t1, s1]
    rw [gam, Fin.cons_zero, w]
    simp only [Fin.cons_succ]
    have vv : (volt V p : ℂ) = (V (space p) : ℂ)⁻¹ := by rw [volt, static, ofReal_inv]
    have bb : β *ᵥ (β *ᵥ χ (space p)) = χ (space p) := by rw [mulVec_mulVec, Di.sqβ, one_mulVec]
    have sum : ∑ i, ((((V (space p))⁻¹ : ℝ)) : ℂ) • (I • (β * α i)) *ᵥ (e • grad i χ (space p)) = (((V (space p) : ℂ)⁻¹) * (I * e)) • (β *ᵥ ∑ i, α i *ᵥ grad i χ (space p)) := by
      rw [mulVec_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mulVec, mulVec_smul, mulVec_mulVec, smul_smul, smul_smul, ofReal_inv, mul_assoc]
    rw [sum, vv, mulVec_sub, mulVec_add, mulVec_smul β, mulVec_smul β, mulVec_smul β, bb]
    simp only [smul_mulVec, mulVec_smul, smul_smul, smul_sub, smul_add]
    have k1 : (V (space p) : ℂ) * (-(I * ω) * e * I) - I * q * (V (space p) : ℂ)⁻¹ * V (space p) * (I * e) = e * ((V (space p) * (ω + q * (V (space p))⁻¹) : ℝ) : ℂ) := by
      push_cast
      linear_combination (-(V (space p) * ω * e) - q * (V (space p) : ℂ)⁻¹ * V (space p) * e) * I_sq
    have k2 : (V (space p) : ℂ)⁻¹ * (I * e) = -(e * -(I * (V (space p) : ℂ)⁻¹)) := by ring
    rw [← k1, k2, sub_smul, neg_smul, mul_comm (m : ℂ) e]
    module
  rw [Charged, ← sub_eq_zero, key, smul_eq_zero, or_iff_right e0]
  constructor
  · intro h
    have h1 := congrArg (fun v => β *ᵥ v) h
    simp only [mulVec_mulVec, Di.sqβ, one_mulVec, mulVec_zero] at h1
    exact sub_eq_zero.1 h1
  · intro h
    rw [sub_eq_zero.2 h, mulVec_zero]

end one

end RH.ShrinkingPair.DiracRest

end

#print axioms RH.ShrinkingPair.DiracRest.spin_still
#print axioms RH.ShrinkingPair.DiracRest.Cliff.turning
#print axioms RH.ShrinkingPair.DiracRest.dirac_still
#print axioms RH.ShrinkingPair.DiracRest.gam_cliff
#print axioms RH.ShrinkingPair.DiracRest.dirac_rest_iff
