import Vendor.Whole.Jan01.TurningLambda.Jets
import Vendor.Whole.Dec26.DiracTwistor.TwoHandsForm

/-!
# A turning metric with two free functions: its curvature and its Ricci tensor

`turn a Q P` in the coordinates `(t, r, c, φ)`, `c = cos θ`, with `S = r² + a²c²`:

`−(Q/S)(dt − a(1 − c²)dφ)² + (S/Q)dr² + (S/P)dc² + (P/S)(a dt − (r² + a²)dφ)²`.

* **`curvature_turn`**: its Riemann tensor, for all `Q` and `P` with two derivatives: the four numbers of `Curvature.lean` in the frame.
* **`ricci_turn`**: its Ricci tensor is `α` times the metric along time and radius and `β` times the metric along the sphere, with `α = (rQ′ − a²cP′ − (Q − a²P) − SQ″/2)/S²` (`alpha`) and `β = (a²cP′ − rQ′ + (Q − a²P) − SP″/2)/S²` (`beta`).
* **`einstein_at_iff`**: `R_kj = Λ g_kj` at a point exactly when `α = β = Λ` there.
* `isLorentzianAt_turn`: one time and three directions of space where `P > 0`, between horizons as well as beyond them.
* `turn_kerrAnsatz`: with `P = 1 − c²` it is the tree's `kerrAnsatz a h`, `Q = r² + a² − h`.

**Triviality check.** The calculation is the content. The form of the metric is Carter's (1968).
-/

set_option autoImplicit false

noncomputable section

namespace RH.TurningLambda

open RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.BianchiNine RH.GravityLaw.KerrVacuum RH.GravityLaw.Covariance RH.DiracTwistor Matrix Filter
open scoped Topology

/-- **The turning metric with two free functions.** -/
def turn (a : ℝ) (Q P : ℝ → ℝ) : MetricField 4 := fun q =>
  !![(a ^ 2 * P (q 2) - Q (q 1)) / Sg a q, 0, 0, a * ((1 - q 2 ^ 2) * Q (q 1) - (q 1 ^ 2 + a ^ 2) * P (q 2)) / Sg a q;
     0, Sg a q / Q (q 1), 0, 0;
     0, 0, Sg a q / P (q 2), 0;
     a * ((1 - q 2 ^ 2) * Q (q 1) - (q 1 ^ 2 + a ^ 2) * P (q 2)) / Sg a q, 0, 0, ((q 1 ^ 2 + a ^ 2) ^ 2 * P (q 2) - a ^ 2 * (1 - q 2 ^ 2) ^ 2 * Q (q 1)) / Sg a q]

/-- Off the ring, the horizons and the axis. -/
def turnDomain (a : ℝ) (Q P : ℝ → ℝ) : Set (Coord 4) := {q | Sg a q ≠ 0 ∧ Q (q 1) ≠ 0 ∧ P (q 2) ≠ 0}

variable {a : ℝ} {Q P : ℝ → ℝ} {q : Coord 4}

theorem turn_symm (a : ℝ) (Q P : ℝ → ℝ) (q : Coord 4) : (turn a Q P q).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem rel (hq : q ∈ turnDomain a Q P) : Rel a (q 1) (q 2) (Sg a q) (Q (q 1)) (P (q 2)) := ⟨rfl, hq.1, hq.2.1, hq.2.2⟩

/-- The metric is the one of the frame. -/
theorem turn_frame (a : ℝ) (Q P : ℝ → ℝ) : turn a Q P = fun q => (tE a (q 1) (q 2))ᵀ * tD (Sg a q) (Q (q 1)) (P (q 2)) * tE a (q 1) (q 2) := by
  funext q
  ext x y
  revert x y
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> simp only [turn, tE, tD, Matrix.mul_apply, Matrix.transpose_apply] <;> entries <;> ring

/-- A function of `c` alone. -/
theorem jet_angular {h : ℝ → ℝ} {h' : ℝ} (hh : HasDerivAt h h' (q 2)) : Jet (fun q : Coord 4 => h (q 2)) q 0 h' where
  diff := hh.differentiableAt.comp q (differentiableAt_apply 2 q)
  part i := by rw [coordPartial_coord_fun h i 2 q, hh.deriv]; fin_cases i <;> simp

theorem second {h : ℝ → ℝ} {x : ℝ} (hh : ContDiffAt ℝ 2 h x) : HasDerivAt h (deriv h x) x ∧ HasDerivAt (deriv h) (deriv (deriv h) x) x := by
  refine ⟨(hh.differentiableAt (by norm_num)).hasDerivAt, ?_⟩
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ h) x := hh.fderiv_right (by norm_num)
  have h2 : DifferentiableAt ℝ (fun y => fderiv ℝ h y 1) x := (h1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const 1)
  exact (show DifferentiableAt ℝ (deriv h) x from h2).hasDerivAt

theorem jets (hq : q ∈ turnDomain a Q P) (hQ : ContDiffAt ℝ 2 Q (q 1)) (hP : ContDiffAt ℝ 2 P (q 2)) :
    Jets a (deriv (deriv Q) (q 1)) (deriv (deriv P) (q 2)) (Sg a) (fun q => Q (q 1)) (fun q => P (q 2)) (fun q => deriv Q (q 1)) (fun q => deriv P (q 2)) q where
  rel := rel hq
  S := ((Jet.r q).pow2.add ((Jet.const a q).pow2.mul (Jet.c q).pow2)).congr (by ring) (by ring)
  Q := Jet.radial (second hQ).1
  P := jet_angular (second hP).1
  Q1 := Jet.radial (second hQ).2
  P1 := jet_angular (second hP).2

/-- The connection as a function of the point. -/
def om (a : ℝ) (Q P : ℝ → ℝ) (i : Fin 4) (q : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ := tw a (q 1) (q 2) (Sg a q) (Q (q 1)) (P (q 2)) (deriv Q (q 1)) (deriv P (q 2)) i

theorem jet_om (hq : q ∈ turnDomain a Q P) (hQ : ContDiffAt ℝ 2 Q (q 1)) (hP : ContDiffAt ℝ 2 P (q 2)) (j x y : Fin 4) :
    Jet (fun q => om a Q P j q x y) q
      (tdw a (q 1) (q 2) (Sg a q) (Q (q 1)) (P (q 2)) (deriv Q (q 1)) (deriv P (q 2)) (deriv (deriv Q) (q 1)) (deriv (deriv P) (q 2)) 1 j x y)
      (tdw a (q 1) (q 2) (Sg a q) (Q (q 1)) (P (q 2)) (deriv Q (q 1)) (deriv P (q 2)) (deriv (deriv Q) (q 1)) (deriv (deriv P) (q 2)) 2 j x y) := by
  have J := jets hq hQ hP
  revert j
  exact all4 (jw0 J x y) (jw1 J x y) (jw2 J x y) (jw3 J x y)

theorem d_om (hq : q ∈ turnDomain a Q P) (hQ : ContDiffAt ℝ 2 Q (q 1)) (hP : ContDiffAt ℝ 2 P (q 2)) (i j : Fin 4) :
    mpartial i (om a Q P j) q = tdw a (q 1) (q 2) (Sg a q) (Q (q 1)) (P (q 2)) (deriv Q (q 1)) (deriv P (q 2)) (deriv (deriv Q) (q 1)) (deriv (deriv P) (q 2)) i j := by
  ext x y
  rw [mpartial_apply, (jet_om hq hQ hP j x y).part i]
  revert i
  exact all4 rfl rfl rfl rfl

theorem jet_E (a : ℝ) (q : Coord 4) (x y : Fin 4) : Jet (fun q => tE a (q 1) (q 2) x y) q (tdE a (q 1) (q 2) 1 x y) (tdE a (q 1) (q 2) 2 x y) := by
  have j1 : Jet (fun q : Coord 4 => -(q 1 ^ 2 + a ^ 2)) q (-(2 * q 1)) 0 := ((Jet.r q).pow2.add (Jet.const a q).pow2).neg.congr (by ring) (by ring)
  have j2 : Jet (fun q : Coord 4 => -(a * (1 - q 2 ^ 2))) q 0 (2 * a * q 2) := ((Jet.const a q).mul ((Jet.const 1 q).sub (Jet.c q).pow2)).neg.congr (by ring) (by ring)
  fin_cases x <;> fin_cases y
  exacts [Jet.const 0 q, Jet.const 1 q, Jet.const 0 q, Jet.const 0 q, Jet.const 0 q, Jet.const 0 q, Jet.const 1 q, Jet.const 0 q, Jet.const a q, Jet.const 0 q, Jet.const 0 q, j1, Jet.const 1 q, Jet.const 0 q, Jet.const 0 q, j2]

theorem jet_D (hq : q ∈ turnDomain a Q P) (hQ : ContDiffAt ℝ 2 Q (q 1)) (hP : ContDiffAt ℝ 2 P (q 2)) (x y : Fin 4) : Jet (fun q => tD (Sg a q) (Q (q 1)) (P (q 2)) x y) q
    (tdD a (q 1) (q 2) (Sg a q) (Q (q 1)) (P (q 2)) (deriv Q (q 1)) (deriv P (q 2)) 1 x y) (tdD a (q 1) (q 2) (Sg a q) (Q (q 1)) (P (q 2)) (deriv Q (q 1)) (deriv P (q 2)) 2 x y) := by
  have J := jets hq hQ hP
  have S0 := hq.1
  have Q0 := hq.2.1
  have P0 := hq.2.2
  have z := Jet.const 0 q
  have e0 : Jet (fun q : Coord 4 => Sg a q / Q (q 1)) q ((2 * q 1 * Q (q 1) - Sg a q * deriv Q (q 1)) / Q (q 1) ^ 2) (2 * a ^ 2 * q 2 / Q (q 1)) := (J.S.div J.Q Q0).congr rfl (by field_simp; ring)
  have e1 : Jet (fun q : Coord 4 => Sg a q / P (q 2)) q (2 * q 1 / P (q 2)) ((2 * a ^ 2 * q 2 * P (q 2) - Sg a q * deriv P (q 2)) / P (q 2) ^ 2) := (J.S.div J.P P0).congr (by field_simp; ring) rfl
  have e2 : Jet (fun q : Coord 4 => P (q 2) / Sg a q) q (-(P (q 2) * (2 * q 1)) / Sg a q ^ 2) ((deriv P (q 2) * Sg a q - P (q 2) * (2 * a ^ 2 * q 2)) / Sg a q ^ 2) := (J.P.div J.S S0).congr (by ring) rfl
  have e3 : Jet (fun q : Coord 4 => -Q (q 1) / Sg a q) q ((-deriv Q (q 1) * Sg a q - -Q (q 1) * (2 * q 1)) / Sg a q ^ 2) (Q (q 1) * (2 * a ^ 2 * q 2) / Sg a q ^ 2) := (J.Q.neg.div J.S S0).congr rfl (by ring)
  fin_cases x <;> fin_cases y
  exacts [e0, z, z, z, z, e1, z, z, z, z, e2, z, z, z, z, e3]

theorem tD_diag (S Q P : ℝ) : tD S Q P = Matrix.diagonal ![S / Q, S / P, P / S, -Q / S] := by
  ext x y; fin_cases x <;> fin_cases y <;> rfl

/-- **The frame and its connection**, without torsion and keeping the metric. -/
theorem turn_frameAt (hq : q ∈ turnDomain a Q P) (hQ : ContDiffAt ℝ 2 Q (q 1)) (hP : ContDiffAt ℝ 2 P (q 2)) :
    FrameAt (fun q => tE a (q 1) (q 2)) (fun q => tEi a (q 1) (q 2) (Sg a q)) (fun q => tD (Sg a q) (Q (q 1)) (P (q 2))) (om a Q P) q where
  inv := tE_inv (rel hq)
  smooth x y := by fin_cases x <;> fin_cases y <;> simp [tE] <;> fun_prop
  smoothInv x y := by
    have J := jets hq hQ hP
    have z := Jet.const 0 q
    have o := Jet.const 1 q
    have jv := ((Jet.const a q).mul ((Jet.const 1 q).sub (Jet.c q).pow2)).neg
    have jX := (Jet.r q).pow2.add (Jet.const a q).pow2
    fin_cases x <;> fin_cases y
    exacts [z.diff, z.diff, (jv.div J.S hq.1).diff, (jX.div J.S hq.1).diff, o.diff, z.diff, z.diff, z.diff, z.diff, o.diff, z.diff, z.diff, z.diff, z.diff, ((Jet.const (-1) q).div J.S hq.1).diff, ((Jet.const a q).div J.S hq.1).diff]
  diffD x y := (jet_D hq hQ hP x y).diff
  diffω j x y := (jet_om hq hQ hP j x y).diff
  symmD := by rw [tD_diag]; exact Matrix.isSymm_diagonal _
  detD := by
    have S0 := hq.1
    have Q0 := hq.2.1
    have P0 := hq.2.2
    have e : (tD (Sg a q) (Q (q 1)) (P (q 2))).det = -1 := by
      rw [tD_diag, Matrix.det_diagonal, Fin.prod_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp
    rw [e]; exact isUnit_one.neg
  torsion x i j := by
    have h : ∀ i, mpartial i (fun q : Coord 4 => tE a (q 1) (q 2)) q = tdE a (q 1) (q 2) i := fun i => by
      ext x y
      rw [mpartial_apply, (jet_E a q x y).part i]
      revert i
      exact all4 rfl rfl rfl rfl
    rw [h, h]; exact t_torsion (rel hq) _ _ x i j
  keeps i := by
    have h : mpartial i (fun q : Coord 4 => tD (Sg a q) (Q (q 1)) (P (q 2))) q = tdD a (q 1) (q 2) (Sg a q) (Q (q 1)) (P (q 2)) (deriv Q (q 1)) (deriv P (q 2)) i := by
      ext x y
      rw [mpartial_apply, (jet_D hq hQ hP x y).part i]
      revert i
      exact all4 rfl rfl rfl rfl
    rw [h]; exact t_keeps (rel hq) _ _ i

/-- The sum over the planes of the frame, for the planes of the coordinates. -/
theorem planes_sum (a r c : ℝ) (Φ : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (hΦ : ∀ x y, Φ y x = -Φ x y) :
    (∀ i, ∑ x, ∑ y, (tE a r c x i * tE a r c y i) • Φ x y = 0) ∧
    (∀ i j, ∑ x, ∑ y, (tE a r c x j * tE a r c y i) • Φ x y = -∑ x, ∑ y, (tE a r c x i * tE a r c y j) • Φ x y) ∧
    ∑ x, ∑ y, (tE a r c x 0 * tE a r c y 1) • Φ x y = a • Φ 2 0 + Φ 3 0 ∧
    ∑ x, ∑ y, (tE a r c x 0 * tE a r c y 2) • Φ x y = a • Φ 2 1 + Φ 3 1 ∧
    ∑ x, ∑ y, (tE a r c x 0 * tE a r c y 3) • Φ x y = (r ^ 2 + a ^ 2 * c ^ 2) • Φ 2 3 ∧
    ∑ x, ∑ y, (tE a r c x 1 * tE a r c y 2) • Φ x y = Φ 0 1 ∧
    ∑ x, ∑ y, (tE a r c x 1 * tE a r c y 3) • Φ x y = (-(r ^ 2 + a ^ 2)) • Φ 0 2 + (-(a * (1 - c ^ 2))) • Φ 0 3 ∧
    ∑ x, ∑ y, (tE a r c x 2 * tE a r c y 3) • Φ x y = (-(r ^ 2 + a ^ 2)) • Φ 1 2 + (-(a * (1 - c ^ 2))) • Φ 1 3 := by
  have swap : ∀ i j, ∑ x, ∑ y, (tE a r c x j * tE a r c y i) • Φ x y = -∑ x, ∑ y, (tE a r c x i * tE a r c y j) • Φ x y := fun i j => by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hΦ d c, smul_neg, mul_comm]
  have h2 : Φ 3 2 = -Φ 2 3 := hΦ 2 3
  have h22 : ∀ c, Φ c c = 0 := fun c => zero_of_neg (hΦ c c)
  refine ⟨fun i => zero_of_neg (swap i i), swap, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_four, tE]
  · simp [Fin.sum_univ_four, tE]
  · simp only [Fin.sum_univ_four, tE, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one, zero_mul, mul_zero, zero_smul, zero_add, add_zero, one_mul, h22, h2,
      smul_zero, smul_neg]
    module
  · simp [Fin.sum_univ_four, tE]
  · simp [Fin.sum_univ_four, tE]
  · simp [Fin.sum_univ_four, tE]

/-- The four numbers at a point, in the planes of the frame. -/
def turnC (a : ℝ) (Q P : ℝ → ℝ) (q : Coord 4) : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  phi a (q 1) (q 2) (Sg a q) (Q (q 1)) (P (q 2)) (deriv Q (q 1)) (deriv P (q 2)) (deriv (deriv Q) (q 1)) (deriv (deriv P) (q 2))

/-- **The curvature of the turning metric**, for any two functions. -/
theorem curvature_turn (hq : q ∈ turnDomain a Q P) (hQ : ContDiffAt ℝ 2 Q (q 1)) (hP : ContDiffAt ℝ 2 P (q 2)) (i j : Fin 4) :
    riemM (turn a Q P) i j q = tEi a (q 1) (q 2) (Sg a q) * (∑ x, ∑ y, (tE a (q 1) (q 2) x i * tE a (q 1) (q 2) y j) • turnC a Q P q x y) * tE a (q 1) (q 2) := by
  have c1 : Continuous fun q : Coord 4 => q 1 := continuous_apply 1
  have c2 : Continuous fun q : Coord 4 => q 2 := continuous_apply 2
  have cS : Continuous (Sg a) := by unfold Sg; fun_prop
  have near : ∀ᶠ x in 𝓝 q, FrameAt (fun q => tE a (q 1) (q 2)) (fun q => tEi a (q 1) (q 2) (Sg a q)) (fun q => tD (Sg a q) (Q (q 1)) (P (q 2))) (om a Q P) x := by
    filter_upwards [cS.continuousAt.eventually_ne hq.1, c1.continuousAt.eventually (hQ.eventually (by simp)), c2.continuousAt.eventually (hP.eventually (by simp)),
      (ContinuousAt.comp (f := fun q : Coord 4 => q 1) hQ.continuousAt c1.continuousAt).eventually_ne hq.2.1, (ContinuousAt.comp (f := fun q : Coord 4 => q 2) hP.continuousAt c2.continuousAt).eventually_ne hq.2.2] with x h1 h2 h3 h4 h5
    exact turn_frameAt ⟨h1, h4, h5⟩ h2 h3
  rw [turn_frame]
  refine (riemM_frame near i j).trans ?_
  congr 2
  rw [d_om hq hQ hP, d_om hq hQ hP]
  have R := rel hq
  obtain ⟨s0, sw, s01, s02, s03, s12, s13, s23⟩ := planes_sum a (q 1) (q 2) (turnC a Q P q) (curvF_anti _ _ _ _ _ _ _ _)
  have P01 := (plane01 R _ _ _ _).trans s01.symm
  have P02 := (plane02 R _ _ _ _).trans s02.symm
  have P03 := (plane03 R _ _ _ _).trans s03.symm
  have P12 := (plane12 R _ _ _ _).trans s12.symm
  have P13 := (plane13 R _ _ _ _).trans s13.symm
  have P23 := (plane23 R _ _ _ _).trans s23.symm
  have flip : ∀ {i j : Fin 4}, curvW a (q 1) (q 2) (Sg a q) (Q (q 1)) (P (q 2)) (deriv Q (q 1)) (deriv P (q 2)) (deriv (deriv Q) (q 1)) (deriv (deriv P) (q 2)) i j = ∑ x, ∑ y, (tE a (q 1) (q 2) x i * tE a (q 1) (q 2) y j) • turnC a Q P q x y →
      curvW a (q 1) (q 2) (Sg a q) (Q (q 1)) (P (q 2)) (deriv Q (q 1)) (deriv P (q 2)) (deriv (deriv Q) (q 1)) (deriv (deriv P) (q 2)) j i = ∑ x, ∑ y, (tE a (q 1) (q 2) x j * tE a (q 1) (q 2) y i) • turnC a Q P q x y := fun {i j} h => by
    rw [sw i j, ← h, curvW, curvW]; abel
  have diag : ∀ i, curvW a (q 1) (q 2) (Sg a q) (Q (q 1)) (P (q 2)) (deriv Q (q 1)) (deriv P (q 2)) (deriv (deriv Q) (q 1)) (deriv (deriv P) (q 2)) i i = ∑ x, ∑ y, (tE a (q 1) (q 2) x i * tE a (q 1) (q 2) y i) • turnC a Q P q x y := fun i => by
    rw [s0 i, curvW, sub_self, sub_self, add_zero]
  revert i j
  exact all4 (all4 (diag 0) P01 P02 P03) (all4 (flip P01) (diag 1) P12 P13) (all4 (flip P02) (flip P12) (diag 2) P23) (all4 (flip P03) (flip P13) (flip P23) (diag 3))

/-! ## The Ricci tensor -/

/-- What Ricci is along time and radius. -/
def alpha (a : ℝ) (Q P : ℝ → ℝ) (q : Coord 4) : ℝ := (q 1 * deriv Q (q 1) - a ^ 2 * q 2 * deriv P (q 2) - (Q (q 1) - a ^ 2 * P (q 2)) - Sg a q * deriv (deriv Q) (q 1) / 2) / Sg a q ^ 2
/-- What Ricci is along the sphere. -/
def beta (a : ℝ) (Q P : ℝ → ℝ) (q : Coord 4) : ℝ := (a ^ 2 * q 2 * deriv P (q 2) - q 1 * deriv Q (q 1) + (Q (q 1) - a ^ 2 * P (q 2)) - Sg a q * deriv (deriv P) (q 2) / 2) / Sg a q ^ 2

/-- **Ricci of the turning metric**: two numbers. The first stands at `(dr)²` and the turning time, the second at `(dc)²` and the turning angle. -/
theorem ricci_turn (hq : q ∈ turnDomain a Q P) (hQ : ContDiffAt ℝ 2 Q (q 1)) (hP : ContDiffAt ℝ 2 P (q 2)) (k j : Fin 4) :
    ricci (turn a Q P) k j q = ∑ b, ![alpha a Q P q, beta a Q P q, beta a Q P q, alpha a Q P q] b * (tE a (q 1) (q 2) b k * tE a (q 1) (q 2) b j * tD (Sg a q) (Q (q 1)) (P (q 2)) b b) := by
  have S0 := hq.1
  have hS : Sg a q = q 1 ^ 2 + a ^ 2 * q 2 ^ 2 := rfl
  rw [ricci_of_frame (tE_inv (rel hq)) (curvature_turn hq hQ hP) k j]
  have eA : nA a (q 1) (q 2) (Sg a q) (Q (q 1)) (P (q 2)) (deriv Q (q 1)) (deriv (deriv Q) (q 1)) + 2 * nC a (q 1) (q 2) (Sg a q) (Q (q 1)) (P (q 2)) (deriv Q (q 1)) (deriv P (q 2)) = alpha a Q P q := by
    rw [nA, nC, alpha]; field_simp; rw [hS]; ring
  have eB : nB a (q 1) (q 2) (Sg a q) (Q (q 1)) (P (q 2)) (deriv P (q 2)) (deriv (deriv P) (q 2)) + 2 * nC a (q 1) (q 2) (Sg a q) (Q (q 1)) (P (q 2)) (deriv Q (q 1)) (deriv P (q 2)) = beta a Q P q := by
    rw [nB, nC, beta]; field_simp; rw [hS]; ring
  have h : ∀ b d, ∑ x, turnC a Q P q x d x b = _ := fun b d => curvF_ricci _ _ _ _ _ _ _ _ b d
  rw [eA, eB] at h
  simp only [h]
  clear h eA eB
  suffices ∀ b : Fin 4, _ = _ from Finset.sum_congr rfl fun b _ => this b
  refine all4 ?_ ?_ ?_ ?_ <;> simp only [tD] <;> entries <;> ring

/-- The metric in the same form. -/
theorem turn_sum (k j : Fin 4) : turn a Q P q k j = ∑ b, tE a (q 1) (q 2) b k * tE a (q 1) (q 2) b j * tD (Sg a q) (Q (q 1)) (P (q 2)) b b := by
  have h : ∀ (e : Matrix (Fin 4) (Fin 4) ℝ) (d : Fin 4 → ℝ), (eᵀ * Matrix.diagonal d * e) k j = ∑ b, e b k * e b j * Matrix.diagonal d b b := fun e d => by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun b _ => by rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.diagonal_apply_eq]; ring
  have g : turn a Q P q = (tE a (q 1) (q 2))ᵀ * tD (Sg a q) (Q (q 1)) (P (q 2)) * tE a (q 1) (q 2) := by rw [turn_frame]
  rw [g, tD_diag]
  exact h _ _

/-- **Einstein's equation at a point is two equations**, `α = Λ` and `β = Λ`. -/
theorem einstein_at_iff (hq : q ∈ turnDomain a Q P) (hQ : ContDiffAt ℝ 2 Q (q 1)) (hP : ContDiffAt ℝ 2 P (q 2)) (Λ : ℝ) :
    (∀ k j, ricci (turn a Q P) k j q = Λ * turn a Q P q k j) ↔ alpha a Q P q = Λ ∧ beta a Q P q = Λ := by
  constructor
  · intro h
    have h1 := h 1 1
    have h2 := h 2 2
    rw [ricci_turn hq hQ hP, turn_sum] at h1 h2
    have e1 : ∀ v : Fin 4 → ℝ, ∑ b, v b * (tE a (q 1) (q 2) b 1 * tE a (q 1) (q 2) b 1 * tD (Sg a q) (Q (q 1)) (P (q 2)) b b) = v 0 * (Sg a q / Q (q 1)) := fun v => by
      simp only [tE, tD]; entries; ring
    have e2 : ∀ v : Fin 4 → ℝ, ∑ b, v b * (tE a (q 1) (q 2) b 2 * tE a (q 1) (q 2) b 2 * tD (Sg a q) (Q (q 1)) (P (q 2)) b b) = v 1 * (Sg a q / P (q 2)) := fun v => by
      simp only [tE, tD]; entries; ring
    rw [Finset.mul_sum, e1, e1 fun _ => Λ] at h1
    rw [Finset.mul_sum, e2, e2 fun _ => Λ] at h2
    exact ⟨mul_right_cancel₀ (div_ne_zero hq.1 hq.2.1) h1, mul_right_cancel₀ (div_ne_zero hq.1 hq.2.2) h2⟩
  · rintro ⟨h1, h2⟩ k j
    rw [ricci_turn hq hQ hP, turn_sum, h1, h2, Finset.mul_sum]
    have h : ∀ b : Fin 4, ![Λ, Λ, Λ, Λ] b = Λ := all4 rfl rfl rfl rfl
    exact Finset.sum_congr rfl fun b _ => by rw [h b]

/-! ## One time, three directions of space -/

/-- A metric that is diagonal in a frame, with one negative entry, is Lorentzian. -/
theorem lorentzian_of_frame {g : Matrix (Fin 4) (Fin 4) ℝ} {e ei : Matrix (Fin 4) (Fin 4) ℝ} {d : Fin 4 → ℝ} (hg : g = eᵀ * Matrix.diagonal d * e) (he : e * ei = 1) (i₀ : Fin 4) (h0 : d i₀ < 0) (h1 : ∀ i, i ≠ i₀ → 0 < d i) :
    g.IsSymm ∧ ∃ (p : Matrix (Fin 4) (Fin 4) ℝ) (i₀ : Fin 4), IsUnit p.det ∧ pᵀ * g * p = Matrix.diagonal fun i => if i = i₀ then (-1 : ℝ) else 1 := by
  have pos : ∀ i, 0 < |d i| := fun i => by
    by_cases h : i = i₀
    · rw [h]; exact abs_pos.2 h0.ne
    · exact abs_pos.2 (h1 i h).ne'
  refine ⟨?_, ei * Matrix.diagonal fun i => (√|d i|)⁻¹, i₀, ?_, ?_⟩
  · show gᵀ = g
    rw [hg, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  · rw [Matrix.det_mul, Matrix.det_diagonal]
    refine (Matrix.isUnit_det_of_left_inverse he).mul (isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (Real.sqrt_pos.2 (pos i)).ne'))
  · have het : eiᵀ * eᵀ = 1 := by rw [← Matrix.transpose_mul, he, Matrix.transpose_one]
    rw [hg, Matrix.transpose_mul, Matrix.diagonal_transpose]
    calc _ = Matrix.diagonal (fun i => (√|d i|)⁻¹) * (eiᵀ * eᵀ) * Matrix.diagonal d * (e * ei) * Matrix.diagonal (fun i => (√|d i|)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [het, he, Matrix.mul_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        have hs := Real.mul_self_sqrt (pos i).le
        have hp := (Real.sqrt_pos.2 (pos i)).ne'
        have e1 : (√|d i|)⁻¹ * d i * (√|d i|)⁻¹ = d i / |d i| := by
          have : ∀ s x : ℝ, s⁻¹ * x * s⁻¹ = x / (s * s) := fun s x => by rw [div_eq_mul_inv, mul_inv]; ring
          rw [this, hs]
        rw [e1]
        split_ifs with h
        · rw [h, abs_of_neg h0, div_neg, div_self h0.ne]
        · rw [abs_of_pos (h1 i h), div_self (h1 i h).ne']

/-- **One time and the rest space** wherever `P > 0`, on both sides of a horizon. Where `Q > 0` time is the time of the turning frame, where `Q < 0` it is the radius. -/
theorem isLorentzianAt_turn (hq : q ∈ turnDomain a Q P) (hP : 0 < P (q 2)) : IsLorentzianAt (turn a Q P) q := by
  have S0 : 0 < Sg a q := lt_of_le_of_ne (by unfold Sg; positivity) (Ne.symm hq.1)
  have hg : turn a Q P q = (tE a (q 1) (q 2))ᵀ * Matrix.diagonal ![Sg a q / Q (q 1), Sg a q / P (q 2), P (q 2) / Sg a q, -Q (q 1) / Sg a q] * tE a (q 1) (q 2) := by rw [← tD_diag, turn_frame]
  rcases lt_or_gt_of_ne hq.2.1 with h | h
  · refine lorentzian_of_frame hg (tE_inv (rel hq)) 0 (div_neg_of_pos_of_neg S0 h) (all4 (fun h => absurd rfl h) (fun _ => div_pos S0 hP) (fun _ => div_pos hP S0) fun _ => div_pos (neg_pos.2 h) S0)
  · refine lorentzian_of_frame hg (tE_inv (rel hq)) 3 (div_neg_of_neg_of_pos (neg_neg_of_pos h) S0) (all4 (fun _ => div_pos S0 h) (fun _ => div_pos S0 hP) (fun _ => div_pos hP S0) fun h => absurd rfl h)

/-- **The volume does not know the two functions**: the determinant is `−S²`. -/
theorem det_turn (hq : q ∈ turnDomain a Q P) : (turn a Q P q).det = -Sg a q ^ 2 := by
  have S0 := hq.1
  have Q0 := hq.2.1
  have P0 := hq.2.2
  have hS : Sg a q = q 1 ^ 2 + a ^ 2 * q 2 ^ 2 := rfl
  have e : (turn a Q P q).det = (Sg a q / Q (q 1)) * (Sg a q / P (q 2)) * (((a ^ 2 * P (q 2) - Q (q 1)) / Sg a q) * (((q 1 ^ 2 + a ^ 2) ^ 2 * P (q 2) - a ^ 2 * (1 - q 2 ^ 2) ^ 2 * Q (q 1)) / Sg a q) -
      (a * ((1 - q 2 ^ 2) * Q (q 1) - (q 1 ^ 2 + a ^ 2) * P (q 2)) / Sg a q) ^ 2) := by
    simp [turn, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  rw [e]; field_simp; rw [hS]; ring

/-- **With `P = 1 − c²` it is the tree's Kerr ansatz**, `Q = r² + a² − h`. -/
theorem turn_kerrAnsatz (a : ℝ) (h : ℝ → ℝ) (hS : Sg a q ≠ 0) : turn a (fun r => r ^ 2 + a ^ 2 - h r) (fun c => 1 - c ^ 2) q = kerrAnsatz a h q := by
  have e : Sg a q = q 1 ^ 2 + a ^ 2 * q 2 ^ 2 := rfl
  ext x y
  revert x y
  refine all4 ?_ ?_ ?_ ?_ <;> refine all4 ?_ ?_ ?_ ?_ <;> simp only [turn, kerrAnsatz, Dl, vv] <;> entries
  all_goals first
    | rfl
    | (field_simp; rw [e]; ring)
    | (field_simp; ring)

end RH.TurningLambda
