import Vendor.Whole.Dec26.DiracTwistor.TwoHandsAlgA
import Vendor.Whole.Dec26.DiracTwistor.TwoHandsAlgB
import Vendor.Whole.Dec26.DiracTwistor.TwoHandsAlgC
import Vendor.Whole.Dec26.DiracTwistor.TwoHandsForm
import Vendor.Whole.Dec26.DiracTwistor.SelfDualKerr

/-!
# A spinning hole has two hands, each with its own centre

Tom, 2026-12-26: "push it and chase". The second of the three open things: the hole whose mass and twist are not equal, where both hands of curvature are there.

`kerrNUT M N α` (`SelfDualKerr.lean`) is the spinning hole of mass `M`, twist `N` and spin `α` in imaginary time.

* **`kerrNUT_vacuum`**: it is a vacuum, for every mass, twist and spin.
* **`hands_curvature`**: in its frame the whole curvature is made of two numbers (`handF`), and their sum and difference are `−(M + N)/(r + N + α cos θ)³` and `−(M − N)/(r − N − α cos θ)³` (`hand_values`).
* **`kretschmann_kerrNUT`**: `R_{abcd} R^{abcd} = 24 ((M + N)²/(r + N + α cos θ)⁶ + (M − N)²/(r − N − α cos θ)⁶)`.
* `one_hand_iff`: one of the two is absent exactly when the mass is the twist or minus the twist.

**What it teaches.** A spinning hole is two holes laid over each other, one for each hand of its curvature. One has the mass `M + N`, the other `M − N`; the first is seen from a centre moved one way along the axis, the
second from a centre moved the other way, by the same `N + α cos θ`. The curvature invariant is the sum of the two, with no term between them. The spin is the distance between the two centres. When the masses are such that
one hand is empty there is one centre, and then the spin is a change of place (`spin_is_a_move`). For the hole in real time the two are `−M/(r ∓ i a cos θ)³`, complex conjugates (`RH.HoleComplexTime.weyl`), so neither can be
absent and neither centre is a real place.

**Triviality check.** The metric is written down and its curvature computed from it: the connection is proved to be the one without torsion that keeps the metric, and all six planes are compared entry by entry. For `N = 0`
the invariant is the tree's Kerr formula with the spin made imaginary. The metric is the known Kerr–Taub–NUT solution; new here are the proofs in Lean and the form with two hands.

What is not here: the general statement that every such metric is a sum of two hands; the axis, where for `N ≠ 0` the angle `t` has to be periodic; the centres themselves.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.BianchiNine RH.GravityLaw.Covariance RH.GravityLaw.KerrVacuum Matrix Filter
open scoped Topology

/-- The letters as functions of the point, `(t, r, x, φ)`, `x = cos θ`. -/
def lp (N α : ℝ) (q : Coord 4) : ℝ := N + α * q 2
def lS (N α : ℝ) (q : Coord 4) : ℝ := q 1 ^ 2 - lp N α q ^ 2
def lD (M N α : ℝ) (q : Coord 4) : ℝ := q 1 ^ 2 - 2 * M * q 1 + N ^ 2 - α ^ 2
def lv (q : Coord 4) : ℝ := 1 - q 2 ^ 2

def hE (M N α : ℝ) (q : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ := tE M N α (q 1) (q 2) (lS N α q) (lD M N α q) (lv q) (lp N α q)
def hEi (M N α : ℝ) (q : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ := tEi M N α (q 1) (q 2) (lS N α q) (lD M N α q) (lv q) (lp N α q)
def hDm (M N α : ℝ) (q : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ := tD M N α (q 1) (q 2) (lS N α q) (lD M N α q) (lv q) (lp N α q)
def hw (M N α : ℝ) (i : Fin 4) (q : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ := tw M N α (q 1) (q 2) (lS N α q) (lD M N α q) (lv q) (lp N α q) i

/-- The spinning hole with a twist in the coordinates `(t, r, x, φ)`, `x = cos θ`. -/
def twoHands (M N α : ℝ) : MetricField 4 := fun q => (hE M N α q)ᵀ * hDm M N α q * hE M N α q

/-- Off the centres, the horizons and the axis. -/
def handDomain (M N α : ℝ) : Set (Coord 4) := {q | lS N α q ≠ 0 ∧ lD M N α q ≠ 0 ∧ lv q ≠ 0}

variable {M N α : ℝ} {q : Coord 4}

theorem handDomain_open (M N α : ℝ) : IsOpen (handDomain M N α) := by
  refine (isOpen_ne_fun ?_ continuous_const).inter ((isOpen_ne_fun ?_ continuous_const).inter (isOpen_ne_fun ?_ continuous_const))
  · unfold lS lp; fun_prop
  · unfold lD; fun_prop
  · unfold lv; fun_prop

theorem trel (hq : q ∈ handDomain M N α) : TRel M N α (q 1) (q 2) (lS N α q) (lD M N α q) (lv q) (lp N α q) := ⟨rfl, rfl, rfl, rfl, hq.1, hq.2.1, hq.2.2⟩

theorem jlp (q : Coord 4) : Jet (lp N α) q 0 α := Jet.congr ((Jet.const N q).add ((Jet.const α q).mul (Jet.c q))) (by ring) (by ring)

theorem tjets (hq : q ∈ handDomain M N α) : TJets M N α (lS N α) (lD M N α) lv (lp N α) q where
  rel := trel hq
  S := Jet.congr ((Jet.r q).pow2.sub (jlp q).pow2) (by ring) (by ring)
  D := Jet.congr ((((Jet.r q).pow2.sub (((Jet.const 2 q).mul (Jet.const M q)).mul (Jet.r q))).add (Jet.const N q).pow2).sub (Jet.const α q).pow2) (by ring) (by ring)
  v := Jet.congr ((Jet.const 1 q).sub (Jet.c q).pow2) (by ring) (by ring)
  p := jlp q

/-! ## The frame -/

theorem jE (hq : q ∈ handDomain M N α) (a b : Fin 4) : Jet (fun q => hE M N α q a b) q (tdE M N α (q 1) (q 2) (lS N α q) (lD M N α q) (lv q) (lp N α q) 1 a b)
    (tdE M N α (q 1) (q 2) (lS N α q) (lD M N α q) (lv q) (lp N α q) 2 a b) := by
  have J := tjets hq
  have jA : Jet (fun q : Coord 4 => q 1 ^ 2 - α ^ 2 - N ^ 2) q (2 * q 1) 0 := Jet.congr (((Jet.r q).pow2.sub (Jet.const α q).pow2).sub (Jet.const N q).pow2) (by ring) (by ring)
  have jB : Jet (fun q : Coord 4 => 2 * N * q 2 - α * lv q) q 0 (2 * lp N α q) :=
    Jet.congr ((((Jet.const 2 q).mul (Jet.const N q)).mul (Jet.c q)).sub ((Jet.const α q).mul J.v)) (by ring) (by rw [lp]; ring)
  fin_cases a <;> fin_cases b
  exacts [Jet.const 0 q, Jet.const 1 q, Jet.const 0 q, Jet.const 0 q, Jet.const 0 q, Jet.const 0 q, Jet.const 1 q, Jet.const 0 q, Jet.const α q, Jet.const 0 q, Jet.const 0 q, jA, Jet.const 1 q, Jet.const 0 q, Jet.const 0 q, jB]

theorem d_E (hq : q ∈ handDomain M N α) (i : Fin 4) : mpartial i (hE M N α) q = tdE M N α (q 1) (q 2) (lS N α q) (lD M N α q) (lv q) (lp N α q) i := by
  ext a b
  rw [mpartial_apply, (jE hq a b).part i]
  revert i
  exact all4 rfl rfl rfl rfl

theorem d_D (hq : q ∈ handDomain M N α) (i : Fin 4) : mpartial i (hDm M N α) q = tdD M N α (q 1) (q 2) (lS N α q) (lD M N α q) (lv q) (lp N α q) i := by
  ext a b
  rw [mpartial_apply]
  refine ((jDm (tjets hq) a b).part i).trans ?_
  revert i
  exact all4 rfl rfl rfl rfl

theorem jw (hq : q ∈ handDomain M N α) (j a b : Fin 4) : Jet (fun q => hw M N α j q a b) q (tdw M N α (q 1) (q 2) (lS N α q) (lD M N α q) (lv q) (lp N α q) 1 j a b)
    (tdw M N α (q 1) (q 2) (lS N α q) (lD M N α q) (lv q) (lp N α q) 2 j a b) := by
  revert j
  exact all4 (jw0 (tjets hq) a b) (jw1 (tjets hq) a b) (jw2 (tjets hq) a b) (jw3 (tjets hq) a b)

theorem d_w (hq : q ∈ handDomain M N α) (i j : Fin 4) : mpartial i (hw M N α j) q = tdw M N α (q 1) (q 2) (lS N α q) (lD M N α q) (lv q) (lp N α q) i j := by
  ext a b
  rw [mpartial_apply, (jw hq j a b).part i]
  revert i
  exact all4 rfl rfl rfl rfl

theorem tD_diag {r x S D v p : ℝ} : tD M N α r x S D v p = Matrix.diagonal ![S / D, S / v, v / S, D / S] := by
  ext a b
  fin_cases a <;> fin_cases b <;> rfl

theorem hD_det (hq : q ∈ handDomain M N α) : (hDm M N α q).det = 1 := by
  have h1 := hq.1
  have h2 := hq.2.1
  have h3 := hq.2.2
  rw [hDm, tD_diag, Matrix.det_diagonal, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp

theorem hD_symm : (hDm M N α q).IsSymm := by rw [hDm, tD_diag]; exact Matrix.isSymm_diagonal _

/-- **The frame and its connection**: without torsion, keeping the metric. -/
theorem hand_frame (hq : q ∈ handDomain M N α) : FrameAt (hE M N α) (hEi M N α) (hDm M N α) (hw M N α) q where
  inv := tE_inv (trel hq)
  smooth a b := by
    fin_cases a <;> fin_cases b <;> simp [hE, tE, lv] <;> fun_prop
  smoothInv a b := by
    have J := tjets hq
    have jA : Jet (fun q : Coord 4 => q 1 ^ 2 - α ^ 2 - N ^ 2) q _ _ := ((Jet.r q).pow2.sub (Jet.const α q).pow2).sub (Jet.const N q).pow2
    have jB : Jet (fun q : Coord 4 => 2 * N * q 2 - α * lv q) q _ _ := (((Jet.const 2 q).mul (Jet.const N q)).mul (Jet.c q)).sub ((Jet.const α q).mul J.v)
    fin_cases a <;> fin_cases b
    exacts [(Jet.const 0 q).diff, (Jet.const 0 q).diff, (jB.div J.S J.S0).neg.diff, (jA.div J.S J.S0).diff, (Jet.const 1 q).diff, (Jet.const 0 q).diff, (Jet.const 0 q).diff, (Jet.const 0 q).diff, (Jet.const 0 q).diff,
      (Jet.const 1 q).diff, (Jet.const 0 q).diff, (Jet.const 0 q).diff, (Jet.const 0 q).diff, (Jet.const 0 q).diff, ((Jet.const 1 q).div J.S J.S0).diff, ((Jet.const α q).div J.S J.S0).neg.diff]
  diffD a b := (jDm (tjets hq) a b).diff
  diffω j a b := (jw hq j a b).diff
  symmD := hD_symm
  detD := by rw [hD_det hq]; exact isUnit_one
  torsion a i j := by rw [d_E hq, d_E hq]; exact t_torsion (trel hq) a i j
  keeps i := by rw [d_D hq]; exact t_keeps (trel hq) i

/-! ## The curvature -/

/-- The two numbers of the curvature at a point. -/
def handU (M N α : ℝ) (q : Coord 4) : ℝ := tU M N (q 1) (lp N α q) / lS N α q ^ 3
def handT (M N α : ℝ) (q : Coord 4) : ℝ := tT M N (q 1) (lp N α q) / lS N α q ^ 3

/-- The curvature in the planes of the frame. -/
def handC (M N α : ℝ) (q : Coord 4) : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  handF (lS N α q / lD M N α q) (lS N α q / lv q) (lv q / lS N α q) (lD M N α q / lS N α q) (handU M N α q) (handT M N α q)

theorem hands_sum {r x S D v p : ℝ} (R : TRel M N α r x S D v p) (Φ : Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) (hΦ : ∀ c d, Φ d c = -Φ c d) :
    (∀ i, ∑ c, ∑ d, (tE M N α r x S D v p c i * tE M N α r x S D v p d i) • Φ c d = 0) ∧
    (∀ i j, ∑ c, ∑ d, (tE M N α r x S D v p c j * tE M N α r x S D v p d i) • Φ c d = -∑ c, ∑ d, (tE M N α r x S D v p c i * tE M N α r x S D v p d j) • Φ c d) ∧
    ∑ c, ∑ d, (tE M N α r x S D v p c 0 * tE M N α r x S D v p d 1) • Φ c d = α • Φ 2 0 + Φ 3 0 ∧
    ∑ c, ∑ d, (tE M N α r x S D v p c 0 * tE M N α r x S D v p d 2) • Φ c d = α • Φ 2 1 + Φ 3 1 ∧
    ∑ c, ∑ d, (tE M N α r x S D v p c 0 * tE M N α r x S D v p d 3) • Φ c d = (-S) • Φ 2 3 ∧
    ∑ c, ∑ d, (tE M N α r x S D v p c 1 * tE M N α r x S D v p d 2) • Φ c d = Φ 0 1 ∧
    ∑ c, ∑ d, (tE M N α r x S D v p c 1 * tE M N α r x S D v p d 3) • Φ c d = (r ^ 2 - α ^ 2 - N ^ 2) • Φ 0 2 + (2 * N * x - α * v) • Φ 0 3 ∧
    ∑ c, ∑ d, (tE M N α r x S D v p c 2 * tE M N α r x S D v p d 3) • Φ c d = (r ^ 2 - α ^ 2 - N ^ 2) • Φ 1 2 + (2 * N * x - α * v) • Φ 1 3 := by
  have swap : ∀ i j, ∑ c, ∑ d, (tE M N α r x S D v p c j * tE M N α r x S D v p d i) • Φ c d = -∑ c, ∑ d, (tE M N α r x S D v p c i * tE M N α r x S D v p d j) • Φ c d := fun i j => by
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
  · have e : α * (2 * N * x - α * v) - (r ^ 2 - α ^ 2 - N ^ 2) = -S := by rw [R.hS, R.hp, R.hv]; ring
    rw [← e]
    simp only [Fin.sum_univ_four, tE, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one, zero_mul, mul_zero, zero_smul, zero_add, add_zero, one_mul, h22, h2,
      smul_zero, smul_neg]
    module
  · simp [Fin.sum_univ_four, tE]
  · simp [Fin.sum_univ_four, tE]
  · simp [Fin.sum_univ_four, tE]

/-- **The curvature of the hole**: in the frame it is `handC`, two numbers and nothing else. -/
theorem hands_curvature (hq : q ∈ handDomain M N α) (i j : Fin 4) :
    riemM (twoHands M N α) i j q = hEi M N α q * (∑ c, ∑ d, (hE M N α q c i * hE M N α q d j) • handC M N α q c d) * hE M N α q := by
  have h := riemM_frame (p := q) (Filter.mem_of_superset ((handDomain_open M N α).mem_nhds hq) fun x hx => hand_frame hx) i j
  refine h.trans ?_
  clear h
  congr 2
  rw [d_w hq, d_w hq]
  have R := trel hq
  obtain ⟨s0, sw, s01, s02, s03, s12, s13, s23⟩ := hands_sum R (handC M N α q) (handF_anti _ _ _ _ _ _)
  have P01 := (plane01 R).trans s01.symm
  have P02 := (plane02 R).trans s02.symm
  have P03 := (plane03 R).trans s03.symm
  have P12 := (plane12 R).trans s12.symm
  have P13 := (plane13 R).trans s13.symm
  have P23 := (plane23 R).trans s23.symm
  have flip : ∀ {i j : Fin 4} {A B C D' : Matrix (Fin 4) (Fin 4) ℝ}, A - B + (C - D') = ∑ c, ∑ d, (hE M N α q c i * hE M N α q d j) • handC M N α q c d →
      B - A + (D' - C) = ∑ c, ∑ d, (hE M N α q c j * hE M N α q d i) • handC M N α q c d := fun {i j A B C D'} h => by
    rw [show ∑ c, ∑ d, (hE M N α q c j * hE M N α q d i) • handC M N α q c d = _ from sw i j]
    rw [← show A - B + (C - D') = ∑ c, ∑ d, (tE M N α (q 1) (q 2) (lS N α q) (lD M N α q) (lv q) (lp N α q) c i * tE M N α (q 1) (q 2) (lS N α q) (lD M N α q) (lv q) (lp N α q) d j) • handC M N α q c d from h]
    abel
  have diag : ∀ i, tdw M N α (q 1) (q 2) (lS N α q) (lD M N α q) (lv q) (lp N α q) i i - tdw M N α (q 1) (q 2) (lS N α q) (lD M N α q) (lv q) (lp N α q) i i +
      (hw M N α i q * hw M N α i q - hw M N α i q * hw M N α i q) = ∑ c, ∑ d, (hE M N α q c i * hE M N α q d i) • handC M N α q c d := fun i => by
    rw [sub_self, sub_self, add_zero]; exact (s0 i).symm
  revert i j
  refine all4 (all4 (diag 0) P01 P02 P03) (all4 (flip P01) (diag 1) P12 P13) (all4 (flip P02) (flip P12) (diag 2) P23) (all4 (flip P03) (flip P13) (flip P23) (diag 3))

/-- **The values of the two hands.** -/
theorem hand_values (hq : q ∈ handDomain M N α) : handU M N α q + handT M N α q = -(M + N) / (q 1 + lp N α q) ^ 3 ∧ handU M N α q - handT M N α q = -(M - N) / (q 1 - lp N α q) ^ 3 := by
  have hS : lS N α q = (q 1 - lp N α q) * (q 1 + lp N α q) := by rw [lS]; ring
  have h0 := hq.1
  rw [hS] at h0
  have h1 := left_ne_zero_of_mul h0
  have h2 := right_ne_zero_of_mul h0
  constructor
  · rw [handU, handT, hS, tU, tT]; field_simp; ring
  · rw [handU, handT, hS, tU, tT]; field_simp; ring

/-- **The hole is a vacuum**, in the coordinate `cos θ`. -/
theorem twoHands_vacuum (M N α : ℝ) : IsVacuum (twoHands M N α) (handDomain M N α) := fun q hq k j => by
  rw [ricci_of_frame (hand_frame hq).inv (hands_curvature hq) k j]
  exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun d _ => by rw [handC, handF_ricci, mul_zero]

/-- **The invariant is the sum of two squares, one for each hand.** -/
theorem kretschmann_twoHands (hq : q ∈ handDomain M N α) : kretschmann (twoHands M N α) q = 24 * ((M + N) ^ 2 / (q 1 + lp N α q) ^ 6 + (M - N) ^ 2 / (q 1 - lp N α q) ^ 6) := by
  have h0 := hq.1
  have h1 := hq.2.1
  have h2 := hq.2.2
  have hD : hDm M N α q = Matrix.diagonal ![lS N α q / lD M N α q, lS N α q / lv q, lv q / lS N α q, lD M N α q / lS N α q] := tD_diag
  have e1 : lS N α q / lD M N α q * (lD M N α q / lS N α q) = 1 := by field_simp
  have e2 : lS N α q / lv q * (lv q / lS N α q) = 1 := by field_simp
  rw [kretschmann_of_frame (hand_frame hq).inv (show twoHands M N α q = (hE M N α q)ᵀ * hDm M N α q * hE M N α q from rfl) hD_symm (by rw [hD_det hq]; exact isUnit_one) (hands_curvature hq)
    (by rw [hD]; exact handF_skew _ _ e1 e2), hD]
  have hinv : (Matrix.diagonal ![lS N α q / lD M N α q, lS N α q / lv q, lv q / lS N α q, lD M N α q / lS N α q])⁻¹ =
      Matrix.diagonal fun i => (![lS N α q / lD M N α q, lS N α q / lv q, lv q / lS N α q, lD M N α q / lS N α q] i)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    refine mul_inv_cancel₀ ?_
    revert i
    exact all4 (div_ne_zero h0 h1) (div_ne_zero h0 h2) (div_ne_zero h2 h0) (div_ne_zero h1 h0)
  rw [hinv]
  have collapse : ∀ f : Fin 4 → ℝ, ∑ a, ∑ b, ∑ c, ∑ d, Matrix.diagonal f a c * Matrix.diagonal f b d * (handC M N α q a b * handC M N α q c d).trace =
      ∑ a, ∑ b, f a * f b * (handC M N α q a b * handC M N α q a b).trace := fun f => by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp [Matrix.diagonal_apply, ite_mul, mul_ite, Finset.sum_ite_eq]
  rw [collapse, handC, handF_square _ _ e1 e2, neg_neg]
  obtain ⟨p, m⟩ := hand_values hq
  have hs : handU M N α q ^ 2 + handT M N α q ^ 2 = ((handU M N α q + handT M N α q) ^ 2 + (handU M N α q - handT M N α q) ^ 2) / 2 := by ring
  rw [hs, p, m, div_pow, div_pow]
  ring

/-- **One hand is absent exactly when the mass is the twist, up to sign.** -/
theorem one_hand_iff (hq : q ∈ handDomain M N α) : (handU M N α q + handT M N α q = 0 ∨ handU M N α q - handT M N α q = 0) ↔ M = N ∨ M = -N := by
  have hS : lS N α q = (q 1 - lp N α q) * (q 1 + lp N α q) := by rw [lS]; ring
  have h0 := hq.1
  rw [hS] at h0
  have h1 := pow_ne_zero 3 (left_ne_zero_of_mul h0)
  have h2 := pow_ne_zero 3 (right_ne_zero_of_mul h0)
  rw [(hand_values hq).1, (hand_values hq).2, div_eq_zero_iff, div_eq_zero_iff]
  simp only [h1, h2, or_false, neg_eq_zero, sub_eq_zero]
  rw [add_eq_zero_iff_eq_neg, or_comm]

/-! ## In the angle -/

/-- Off the centres, the horizons and the axis, in the angle `θ`. -/
def nutOut (M N α : ℝ) : Set (Coord 4) := {q | nutXi N α (q 1) (q 2) ≠ 0 ∧ nutDel M N α (q 1) ≠ 0 ∧ Real.sin (q 2) ≠ 0}

theorem nutOut_open (M N α : ℝ) : IsOpen (nutOut M N α) := by
  refine (isOpen_ne_fun ?_ continuous_const).inter ((isOpen_ne_fun ?_ continuous_const).inter (isOpen_ne_fun ?_ continuous_const))
  · unfold nutXi; fun_prop
  · unfold nutDel; fun_prop
  · fun_prop

theorem cos_letters (q : Coord 4) : lS N α (cosChart q) = nutXi N α (q 1) (q 2) ∧ lD M N α (cosChart q) = nutDel M N α (q 1) ∧ lv (cosChart q) = Real.sin (q 2) ^ 2 :=
  ⟨rfl, rfl, by show 1 - Real.cos (q 2) ^ 2 = _; rw [Real.sin_sq]⟩

theorem cos_change (M N α : ℝ) : IsLocalChange cosChart (nutOut M N α) (handDomain M N α) where
  isOpen_source := nutOut_open M N α
  isOpen_target := handDomain_open M N α
  mapsTo q hq := by
    obtain ⟨e1, e2, e3⟩ := cos_letters (M := M) (N := N) (α := α) q
    exact ⟨by rw [e1]; exact hq.1, by rw [e2]; exact hq.2.1, by rw [e3]; exact pow_ne_zero 2 hq.2.2⟩
  smooth q _ := by
    refine contDiffAt_pi.2 (all4 ?_ ?_ ?_ ?_)
    · exact contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (0 : Fin 4) q
    · exact contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (1 : Fin 4) q
    · exact (Real.contDiff_cos.contDiffAt).comp q (contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (2 : Fin 4) q)
    · exact contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (3 : Fin 4) q
  det_ne q hq := by
    rw [jacobian_cosChart, Matrix.det_diagonal, Fin.prod_univ_four]
    simpa using hq.2.2

theorem twoHands_symm (M N α : ℝ) (q : Coord 4) : (twoHands M N α q).IsSymm := by
  show (_ * _ * _)ᵀ = _ * _ * _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hD_symm.eq, Matrix.mul_assoc]

/-- `kerrNUT` is this metric with `x = cos θ`. -/
theorem kerrNUT_pullback (hs : Real.sin (q 2) ≠ 0) : kerrNUT M N α q = pullback cosChart (twoHands M N α) q := by
  have hsym : (pullback cosChart (twoHands M N α) q).IsSymm := by
    show (_ * _ * _)ᵀ = _ * _ * _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, (twoHands_symm M N α _).eq, Matrix.mul_assoc]
  refine Horizon.eq_of_quad (kerrNUT_symm M N α q) hsym fun v => ?_
  show quad (kerrNUT M N α) q v = quad (pullback cosChart (twoHands M N α)) q v
  rw [quad_kerrNUT, quad_pullback, jacobian_cosChart, quad, twoHands, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  obtain ⟨e1, e2, e3⟩ := cos_letters (M := M) (N := N) (α := α) q
  have hf : hE M N α (cosChart q) *ᵥ (Matrix.diagonal ![1, 1, -Real.sin (q 2), 1] *ᵥ v) =
      ![v 1, -Real.sin (q 2) * v 2, α * v 0 + (q 1 ^ 2 - α ^ 2 - N ^ 2) * v 3, v 0 + (2 * N * Real.cos (q 2) - α * Real.sin (q 2) ^ 2) * v 3] := by
    rw [hE, e3]
    funext i
    fin_cases i <;> simp [tE, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.diagonal_apply, cosChart]
  rw [hf, hDm, tD_diag, e1, e2, e3]
  simp only [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp

theorem twoHands_metric (M N α : ℝ) : IsMetricOn (twoHands M N α) (handDomain M N α) where
  smooth q hq := by
    have h0 := hq.1
    have h1 := hq.2.1
    have h2 := hq.2.2
    have c1 : ContDiffAt ℝ 2 (fun x : Coord 4 => x 1) q := contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (1 : Fin 4) q
    have c2 : ContDiffAt ℝ 2 (fun x : Coord 4 => x 2) q := contDiffAt_apply (𝕜 := ℝ) (E := ℝ) (2 : Fin 4) q
    have cp : ContDiffAt ℝ 2 (lp N α) q := contDiffAt_const.add (contDiffAt_const.mul c2)
    have cS : ContDiffAt ℝ 2 (lS N α) q := (c1.pow 2).sub (cp.pow 2)
    have cD : ContDiffAt ℝ 2 (lD M N α) q := (((c1.pow 2).sub (contDiffAt_const.mul c1)).add contDiffAt_const).sub contDiffAt_const
    have cv : ContDiffAt ℝ 2 lv q := contDiffAt_const.sub (c2.pow 2)
    have sE : SmoothM 2 (hE M N α) q := (hand_frame hq).smooth
    refine (sE.transpose.mul (G := hDm M N α) fun a b => ?_).mul sE
    fin_cases a <;> fin_cases b
    exacts [cS.div cD h1, contDiffAt_const, contDiffAt_const, contDiffAt_const, contDiffAt_const, cS.div cv h2, contDiffAt_const, contDiffAt_const, contDiffAt_const, contDiffAt_const, cv.div cS h0, contDiffAt_const,
      contDiffAt_const, contDiffAt_const, contDiffAt_const, cD.div cS h0]
  symm q _ := twoHands_symm M N α q
  nondeg q hq := by
    have hu : IsUnit (hE M N α q).det := Matrix.isUnit_det_of_right_inverse (hand_frame hq).inv
    show ((hE M N α q)ᵀ * hDm M N α q * hE M N α q).det ≠ 0
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hD_det hq, mul_one]
    exact (hu.mul hu).ne_zero

/-- **The spinning hole with any mass, twist and spin is a vacuum.** -/
theorem kerrNUT_vacuum (M N α : ℝ) : IsVacuum (kerrNUT M N α) (nutOut M N α) := by
  rw [isVacuum_congr (nutOut_open M N α) fun q hq => kerrNUT_pullback hq.2.2, isVacuum_pullback_iff (cos_change M N α) (twoHands_metric M N α)]
  rintro _ ⟨q, hq, rfl⟩
  exact twoHands_vacuum M N α _ ((cos_change M N α).mapsTo hq)

/-- **The curvature of a spinning hole is the sum of two hands**, one of mass `M + N` at the distance `r + N + α cos θ`, one of mass `M − N` at the distance `r − N − α cos θ`. -/
theorem kretschmann_kerrNUT (hq : q ∈ nutOut M N α) :
    kretschmann (kerrNUT M N α) q = 24 * ((M + N) ^ 2 / (q 1 + (N + α * Real.cos (q 2))) ^ 6 + (M - N) ^ 2 / (q 1 - (N + α * Real.cos (q 2))) ^ 6) := by
  have e : kerrNUT M N α =ᶠ[𝓝 q] pullback cosChart (twoHands M N α) := eventually_of_mem ((nutOut_open M N α).mem_nhds hq) fun x hx => kerrNUT_pullback hx.2.2
  have hq' := (cos_change M N α).mapsTo hq
  have hh := hand_frame hq'
  rw [kretschmann_congr e, kretschmann_pullback (cos_change M N α) (twoHands_metric M N α) hq fun a b => ?_, kretschmann_twoHands hq']
  · rfl
  · have h := Identities.riemannLow_antisymm_left (handDomain_open M N α) (twoHands_metric M N α) hq'
    ext l k
    have h1 := h k l a b
    rw [Identities.riemannLow_eq, Identities.riemannLow_eq] at h1
    simpa [Matrix.transpose_apply, riemPlane, riemM] using h1

end RH.DiracTwistor
