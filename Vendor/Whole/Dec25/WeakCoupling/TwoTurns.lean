import Vendor.Whole.Dec25.WeakCoupling.TwoDefects

/-!
# Two turns of different colour leave the third
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SharedLink

open MeasureTheory ProbabilityTheory StatementsV3 YMCentre.Toy2D RH.ScaleSplit Filter Topology Finset
open YMCentre.StrongCoupling (updateLink updateLink_same updateLink_of_ne shiftBack otherDir otherDir_ne latticeShift_shiftBack shiftBack_latticeShift latticeShift_ne_self shiftBack_ne_self
  forwardStaple backwardStaple)
open YMIRBasin.ConcreteLink (Link)

/-! ### The colours -/

/-- **Two turns of different colour turn the flux of the third into `½tr P`**, for every plaquette `P`. -/
theorem two_turns_third (P : SUN 2) : cv 2 (unit 1 * P * unit 0) = c0 P ∧ cv 0 (unit 2 * P * unit 1) = c0 P ∧ cv 1 (unit 0 * P * unit 2) = c0 P := by
  refine ⟨?_, ?_, ?_⟩ <;> colours <;> ring

/-- Two turns of one colour, as in U(1), give back a flux. -/
theorem two_turns_same (P : SUN 2) : cv 0 (unit 0 * P * unit 0) = -cv 0 P ∧ cv 1 (unit 0 * P * unit 0) = cv 1 P ∧ cv 2 (unit 0 * P * unit 0) = cv 2 P := by
  refine ⟨?_, ?_, ?_⟩ <;> colours <;> ring

lemma r0 (P : SUN 2) : cv 0 (P * unit 0) = c0 P := by colours; ring
lemma r1 (P : SUN 2) : cv 1 (P * unit 1) = c0 P := by colours; ring
lemma r2 (P : SUN 2) : cv 2 (P * unit 0) = cv 1 P := by colours; ring
lemma l0 (P : SUN 2) : cv 0 (unit 1 * P) = -cv 2 P := by colours; ring
lemma l1 (P : SUN 2) : cv 1 (unit 1 * P) = c0 P := by colours; ring
lemma l2 (P : SUN 2) : cv 2 (unit 1 * P) = cv 0 P := by colours; ring
lemma l3 (P : SUN 2) : cv 1 (unit 0 * P⁻¹) = -cv 2 P := by colours; ring

lemma c0_right (P : SUN 2) (a : Fin 3) : HasDerivAt (fun s => c0 (P * rot (axis a) s)) (-cv a P) 0 := by
  have h := (hasDerivAt_cs (c0 P) (-cv a P)).congr_of_eventuallyEq (f := fun s => c0 (P * rot (axis a) s)) (Eventually.of_forall fun s => ?_)
  · exact h
  · show c0 (P * rot (axis a) s) = c0 P * Real.cos s + -cv a P * Real.sin s
    fin_cases a <;> simp only [axis, rot, cv, ax1, ax2, ax3, c0_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons,
      c0_su2, c1_su2, c2_su2, c3_su2] <;> ring

lemma c0_left_inv (P : SUN 2) (b : Fin 3) : HasDerivAt (fun s => c0 ((rot (axis b) s)⁻¹ * P)) (cv b P) 0 := by
  have h := c0_right P⁻¹ b
  have e : (fun s => c0 ((rot (axis b) s)⁻¹ * P)) = fun s => c0 (P⁻¹ * rot (axis b) s) := by
    funext s; rw [← c0_inv ((rot (axis b) s)⁻¹ * P)]; congr 1; group
  rw [e]; simpa [cv_inv] using h

lemma cv_right (P : SUN 2) (i a : Fin 3) : HasDerivAt (fun s => cv i (P * rot (axis a) s)) (cv i (P * unit a)) 0 := by simpa using deriv_mid i a P 1

lemma cv_left_inv (P : SUN 2) (i b : Fin 3) : HasDerivAt (fun s => cv i ((rot (axis b) s)⁻¹ * P)) (-cv i (unit b * P)) 0 := by simpa using deriv_mid_inv i b 1 P

section Lattice

variable {L : ℕ} [NeZero L] {β : ℝ} {d σ σ' : Fin 4} {m : MeasurableSpace (LatticeConfig 2 L)}

/-! ### The six plaquettes at a link -/

/-- The sum of `f` over the six plaquettes at the link `(z, d)`. -/
def six (f : SUN 2 → ℝ) (d : Fin 4) (z : LatticeSite L) (U : LatticeConfig 2 L) : ℝ := ∑ k, (f (pf d z k U) + f (pb d z k U))

lemma continuous_six {f : SUN 2 → ℝ} (hf : Continuous f) (z : LatticeSite L) : Continuous (six f d z) :=
  continuous_finsetSum _ fun k _ => (hf.comp (continuous_pf z k)).add (hf.comp (continuous_pb z k))

lemma six_le {f : SUN 2 → ℝ} (hf : ∀ P, |f P| ≤ 1) (z : LatticeSite L) (U : LatticeConfig 2 L) : |six f d z U| ≤ 6 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => (abs_add_le _ _).trans (add_le_add (hf _) (hf _))).trans ?_)
  simp; norm_num

/-- All six follow the link they share. -/
lemma six_self (hL : 2 ≤ L) {f f' : SUN 2 → ℝ} (a : Fin 3) (hf : ∀ P, HasDerivAt (fun s => f (P * rot (axis a) s)) (f' P) 0) (z : LatticeSite L) (U : LatticeConfig 2 L) :
    HasDerivAt (fun s => six f d z (turnR z d (axis a) s U)) (six f' d z U) 0 := by
  have e : (fun s => six f d z (turnR z d (axis a) s U)) = fun s => ∑ k, (f (pf d z k U * rot (axis a) s) + f (pb d z k U * rot (axis a) s)) := by
    funext s
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : otherDir d k ≠ d := otherDir_ne d k
    simp only [pf, pb, turnR, forward_update hL U z hk, backward_update hL U z hk, updateLink_same, one_mul, mul_assoc]
  rw [e]
  exact HasDerivAt.fun_sum fun k _ => (hf _).fun_add (hf _)

/-- The other link: it closes the plaquette behind `(x, d)` in the direction `otherDir d k`, and ends where `(x, d)` ends. -/
def mate (d : Fin 4) (x : LatticeSite L) (k : Fin 3) : LatticeSite L := latticeShift (shiftBack x (otherDir d k)) d

lemma shift_ne (hL : 2 ≤ L) (x : LatticeSite L) {μ ν : Fin 4} (h : μ ≠ ν) : latticeShift x μ ≠ latticeShift x ν := fun hc => by
  have : Fact (1 < L) := ⟨by omega⟩
  have := congrFun hc μ
  simp [latticeShift, Pi.single_eq_of_ne h] at this

/-- The shared plaquette, turned by the other link. -/
lemma pb_mate (hL : 2 ≤ L) (x : LatticeSite L) (k b : Fin 3) (s : ℝ) (U : LatticeConfig 2 L) :
    pb d x k (turnR (mate d x k) (otherDir d k) (axis b) s U) = (rot (axis b) s)⁻¹ * pb d x k U := by
  have hk : otherDir d k ≠ d := otherDir_ne d k
  simp only [pb, turnR, backwardStaple, mate]
  rw [updateLink_same, updateLink_of_ne U _ (fun hc => hk hc.2.symm), updateLink_of_ne U _ (fun hc => latticeShift_ne_self hL _ d hc.1.symm), updateLink_of_ne U _ (fun hc => hk hc.2.symm)]
  group

/-- Only the shared plaquette sees the other link. -/
lemma six_mate (hL : 2 ≤ L) {f : SUN 2 → ℝ} (x : LatticeSite L) (k b : Fin 3) (s : ℝ) (U : LatticeConfig 2 L) :
    six f d x (turnR (mate d x k) (otherDir d k) (axis b) s U) = six f d x U - f (pb d x k U) + f ((rot (axis b) s)⁻¹ * pb d x k U) := by
  have hk : otherDir d k ≠ d := otherDir_ne d k
  have h1 : ∀ j, pf d x j (turnR (mate d x k) (otherDir d k) (axis b) s U) = pf d x j U := fun j => by
    have n1 : latticeShift x d ≠ mate d x k := fun hc => by
      have h := congrArg (fun y => shiftBack y d) hc
      simp only [mate, shiftBack_latticeShift] at h
      exact shiftBack_ne_self hL x _ h.symm
    have n2 : x ≠ mate d x k := fun hc => by
      have h : latticeShift (shiftBack x (otherDir d k)) (otherDir d k) = latticeShift (shiftBack x (otherDir d k)) d := by rw [latticeShift_shiftBack]; exact hc
      exact shift_ne hL _ hk h
    simp only [pf, turnR, forwardStaple]
    rw [updateLink_of_ne U _ (fun hc => n1 hc.1), updateLink_of_ne U _ (fun hc => hk hc.2.symm), updateLink_of_ne U _ (fun hc => n2 hc.1), updateLink_of_ne U _ (fun hc => hk hc.2.symm)]
  have h2 : ∀ j, j ≠ k → pb d x j (turnR (mate d x k) (otherDir d k) (axis b) s U) = pb d x j U := fun j hj => by
    have hjk : otherDir d j ≠ otherDir d k := fun hc => hj (Fin.succAbove_right_injective (p := d) hc)
    simp only [pb, turnR, backwardStaple]
    rw [updateLink_of_ne U _ (fun hc => hjk hc.2), updateLink_of_ne U _ (fun hc => hk hc.2.symm), updateLink_of_ne U _ (fun hc => hjk hc.2), updateLink_of_ne U _ (fun hc => hk hc.2.symm)]
  simp only [six, h1]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.add_sum_erase _ (fun j => f (pb d x j (turnR (mate d x k) (otherDir d k) (axis b) s U))) (mem_univ k),
    ← Finset.add_sum_erase _ (fun j => f (pb d x j U)) (mem_univ k), pb_mate hL,
    Finset.sum_congr rfl fun j hj => by rw [h2 j (Finset.ne_of_mem_erase hj)]]
  ring

/-- Seen from the other link, the two change places, and the plaquette is read backwards. -/
lemma mate_mate (x : LatticeSite L) (k : Fin 3) {κ : Fin 3} (hκ : otherDir (otherDir d k) κ = d) : mate (otherDir d k) (mate d x k) κ = x := by
  simp only [mate, hκ, shiftBack_latticeShift, latticeShift_shiftBack]

lemma pb_inv (x : LatticeSite L) (k : Fin 3) {κ : Fin 3} (hκ : otherDir (otherDir d k) κ = d) (U : LatticeConfig 2 L) :
    pb (otherDir d k) (mate d x k) κ U = (pb d x k U)⁻¹ := by
  simp only [pb, backwardStaple, mate, hκ, shiftBack_latticeShift, latticeShift_shiftBack]
  group

lemma exists_back (d : Fin 4) (k : Fin 3) : ∃ κ, otherDir (otherDir d k) κ = d := by
  obtain ⟨κ, h⟩ := Fin.exists_succAbove_eq (otherDir_ne d k).symm
  exact ⟨κ, h⟩

lemma six_mate' (hL : 2 ≤ L) {f : SUN 2 → ℝ} (x : LatticeSite L) (k a : Fin 3) (s : ℝ) (U : LatticeConfig 2 L) :
    six f (otherDir d k) (mate d x k) (turnR x d (axis a) s U) = six f (otherDir d k) (mate d x k) U - f (pb d x k U)⁻¹ + f ((rot (axis a) s)⁻¹ * (pb d x k U)⁻¹) := by
  obtain ⟨κ, hκ⟩ := exists_back d k
  have h := six_mate (d := otherDir d k) hL (f := f) (mate d x k) κ a s U
  rwa [mate_mate x k hκ, hκ, pb_inv x k hκ] at h

lemma pb_self (hL : 2 ≤ L) (x : LatticeSite L) (k a : Fin 3) (s : ℝ) (U : LatticeConfig 2 L) : pb d x k (turnR x d (axis a) s U) = pb d x k U * rot (axis a) s := by
  simp only [pb, turnR, backward_update hL U x (otherDir_ne d k), updateLink_same, one_mul, mul_assoc]

/-! ### Two turns, by parts -/

/-- The test function of two turns: the two net fluxes multiplied, less the flux of the third colour through the plaquette they share. -/
def twoTurn (β : ℝ) (d : Fin 4) (x : LatticeSite L) (k : Fin 3) (U : LatticeConfig 2 L) : ℝ :=
  β ^ 2 * (six (cv 0) d x U * six (cv 1) (otherDir d k) (mate d x k) U) - β * cv 2 (pb d x k U)

lemma continuous_twoTurn (x : LatticeSite L) (k : Fin 3) : Continuous (twoTurn β d x k) :=
  (continuous_const.mul ((continuous_six (continuous_cv 0) x).mul (continuous_six (continuous_cv 1) _))).sub (continuous_const.mul ((continuous_cv 2).comp (continuous_pb x k)))

/-- **Against the test function a current is turned twice**: by colour 0 at the one link and by colour 1 at the other. -/
theorem mean_twoTurn (hL : 2 ≤ L) (hm : m ≤ MeasurableSpace.pi) {x : LatticeSite L} {k : Fin 3} (hb : Blind m x d) (hb' : Blind m (mate d x k) (otherDir d k))
    {h J J' J'' : LatticeConfig 2 L → ℝ} (hh : StronglyMeasurable[m] h) {C : ℝ} (hC : ∀ᵐ U ∂(wilsonLaw L β), |h U| ≤ C) (cJ : Continuous J) (cJ' : Continuous J') (cJ'' : Continuous J'')
    (h1 : ∀ U, HasDerivAt (fun s => J (turnR x d (axis 0) s U)) (J' U) 0) (h2 : ∀ U, HasDerivAt (fun s => J' (turnR (mate d x k) (otherDir d k) (axis 1) s U)) (J'' U) 0) :
    ∫ U, h U * (J U * twoTurn β d x k U) ∂(wilsonLaw L β) = ∫ U, h U * J'' U ∂(wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  set E1 := six (cv 0) d x with hE1
  set E2 := six (cv 1) (otherDir d k) (mate d x k) with hE2
  have c1 : Continuous E1 := continuous_six (continuous_cv 0) x
  have c2 : Continuous E2 := continuous_six (continuous_cv 1) _
  have cP : Continuous fun U : LatticeConfig 2 L => cv 2 (pb d x k U) := (continuous_cv 2).comp (continuous_pb x k)
  have hi : ∀ {G : LatticeConfig 2 L → ℝ}, Continuous G → Integrable (fun U => h U * G U) (wilsonLaw L β) := fun hG =>
    (ic hG).bdd_mul (hh.mono hm).aestronglyMeasurable hC
  have dE : ∀ U, HasDerivAt (fun s => E2 (turnR x d (axis 0) s U)) (cv 2 (pb d x k U)) 0 := fun U => by
    simp only [hE2, six_mate' hL]
    have h3 := (cv_left_inv (pb d x k U)⁻¹ 1 0).const_add (six (cv 1) (otherDir d k) (mate d x k) U - cv 1 (pb d x k U)⁻¹)
    rwa [l3, neg_neg] at h3
  have s1 := pull_stein (β := β) (σ := d) hL hm hb (axis 0) hh hC (F := fun U => J U * E2 U) (F' := fun U => J' U * E2 U + J U * cv 2 (pb d x k U)) (cJ.mul c2) ((cJ'.mul c2).add (cJ.mul cP))
    (fun U => by simpa [turnR_zero] using (h1 U).fun_mul (dE U))
  have s2 := pull_stein (β := β) (σ := d) hL hm hb' (axis 1) hh hC cJ' cJ'' h2
  simp only [En_eq] at s1 s2
  have e1 : ∫ U, h U * (J' U * E2 U + J U * cv 2 (pb d x k U)) ∂(wilsonLaw L β) = ∫ U, h U * (J' U * E2 U) ∂(wilsonLaw L β) + ∫ U, h U * (J U * cv 2 (pb d x k U)) ∂(wilsonLaw L β) := by
    rw [← integral_add (hi (cJ'.mul c2)) (hi (cJ.mul cP))]; congr 1; ext U; ring
  have e2 : ∫ U, h U * (J U * twoTurn β d x k U) ∂(wilsonLaw L β) =
      β ^ 2 * ∫ U, h U * (J U * E2 U * E1 U) ∂(wilsonLaw L β) - β * ∫ U, h U * (J U * cv 2 (pb d x k U)) ∂(wilsonLaw L β) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub ((hi ((cJ.mul c2).mul c1)).const_mul _) ((hi (cJ.mul cP)).const_mul _)]
    congr 1; ext U; simp only [twoTurn, hE1, hE2]; ring
  rw [e2]
  have s1' : β * ∫ U, h U * (J U * E2 U * E1 U) ∂(wilsonLaw L β) = _ := s1
  have s2' : β * ∫ U, h U * (J' U * E2 U) ∂(wilsonLaw L β) = _ := s2
  rw [e1] at s1'
  linear_combination β * s1' + s2'

end Lattice

end RH.SharedLink

end
