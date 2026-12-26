import Vendor.Whole.Dec25.WeakCoupling.TwoDefects

/-!
# Two turns of different colour leave the third, for one pair of links

Tom, 2026-12-25: "that's the defect"; "so figure out how to make it work".

**What was there before** (found on 2026-12-26, after this file was written and called a first step). The rotor argument (`RH.RotorGap`: turns about the axes A and B leave a turn about C, so a twist dies
at every coupling) was carried to the gauge lattice in ym_gap on 2026-11-17 and 18, for a general group and to the fourth order: `CommutatorForm.ward_wedge`, `FourthWard`, `TwoSidedWard`, `MixedWard`,
`PairTrade.family_response_min` (the bound for a family), `ModeGain.gain_of_family`. **It stops there, and why is on record** (`PLAN.md`, row R8; `scratch_onmodel/NOTES.md`, 2026-11-23): turning scalar functions
gains only in two dimensions; turning links gains in four, but only in frames that are smooth, and the noise of the lattice caps the gain near `0.09 log(1/g)`, where of the size `β` is needed. So it acts only
where the coupling is already strong, and does not carry the gap from weak to strong coupling. That lab put an independent jitter on every link; with the lattice's own jitter, decoded and
averaged, two turns take the same small amount at every side (`CleanAgain.lean`, computed).

What this file adds is small: the exact form for SU(2) and one pair of links, as a trial function.

* **`two_turns_third`**: for every plaquette `P`, two turns of colours 1 and 0 at its two sides turn its flux of colour 2 into `½tr P`, exactly. `two_turns_same`: two turns of one colour, all there is for
  light, give back a flux.
* `twoTurn`: the test function, `β² E₀ E₁ − β c(P)`: the net fluxes at two links that end at one site, less the third colour's flux through the plaquette `P` they share.
* **`mean_twoTurn`**: against it a current is turned twice. `twoTurn_centred`: it has mean zero given what is held, so it is a trial function in the sense of `ScaleSplit.trial_le_drop`.
* `flux_twoTurn`: the third colour's flux against it is minus the mean of `½tr P`. **`twoTurn_sq_le`**: its square has mean at most `49 β² + β`.
* **`two_turn_floor`**: so averaging the two links removes at least `(∫ ½tr P)²/(49 + 1/β)` of `β c(P)`, a size that does not fall as the coupling weakens. It is a statement about one pair of links and does not
  add up over the scales.

Checked on `6⁴`: the flux against the test function is −0.630, −0.920(13), −0.935(25) at `β = 2.4, 8, 32`, and the mean of `½tr` 0.631, 0.904, 0.976.
Computed on `16⁴` in the smoothest frames, the mean square of the first derivative, over `β`, for a smooth turn of a cell of side 4, 6, 8: 2.7, 5.0, 13 at `β = 4`; 2.8, 3.5, 7.1 at `β = 8`; 2.9, 3.0, 3.3 at
`β = 32`, against 3.0, 3.1, 3.1 with no jitter. Part of the rise is the lattice closing on itself: on `24⁴` it is 2.7, 4.2, 8.8 at `β = 4` and 2.7, 2.9, 3.5 at `β = 8`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SharedLink

open MeasureTheory ProbabilityTheory StatementsV3 YMCentre.Toy2D RH.ScaleSplit Filter Topology Finset
open YMCentre.StrongCoupling (updateLink shiftBack otherDir otherDir_ne latticeShift_shiftBack shiftBack_latticeShift shiftBack_ne_self forwardStaple backwardStaple)
open YMIRBasin.ConcreteLink (Link latticeShift_ne_self)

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
  refine (hasDerivAt_cs (c0 P) (-cv a P)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  fin_cases a
  · show c0 (P * rot ax1 s) = c0 P * Real.cos s + -c1 P * Real.sin s
    simp only [c0_mul, c0_rot, c1_rot, c2_rot, c3_rot, ax1]; ring
  · show c0 (P * rot ax2 s) = c0 P * Real.cos s + -c2 P * Real.sin s
    simp only [c0_mul, c0_rot, c1_rot, c2_rot, c3_rot, ax2]; ring
  · show c0 (P * rot ax3 s) = c0 P * Real.cos s + -c3 P * Real.sin s
    simp only [c0_mul, c0_rot, c1_rot, c2_rot, c3_rot, ax3]; ring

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
  have h3 : ∑ j ∈ univ.erase k, f (pb d x j (turnR (mate d x k) (otherDir d k) (axis b) s U)) = ∑ j ∈ univ.erase k, f (pb d x j U) :=
    Finset.sum_congr rfl fun j hj => by rw [h2 j (Finset.ne_of_mem_erase hj)]
  simp only [six, h1]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.add_sum_erase _ (fun j => f (pb d x j (turnR (mate d x k) (otherDir d k) (axis b) s U))) (mem_univ k),
    ← Finset.add_sum_erase _ (fun j => f (pb d x j U)) (mem_univ k), pb_mate hL, h3]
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
  have hi : ∀ G : LatticeConfig 2 L → ℝ, Continuous G → Integrable (fun U => h U * G U) (wilsonLaw L β) := fun G hG =>
    (ic hG).bdd_mul (hh.mono hm).aestronglyMeasurable hC
  have i1 := hi (fun U => J' U * E2 U) (cJ'.mul c2)
  have i2 := hi (fun U => J U * cv 2 (pb d x k U)) (cJ.mul cP)
  have i3 := hi (fun U => J U * E2 U * E1 U) ((cJ.mul c2).mul c1)
  have dE : ∀ U, HasDerivAt (fun s => E2 (turnR x d (axis 0) s U)) (cv 2 (pb d x k U)) 0 := fun U => by
    simp only [hE2, six_mate' hL]
    have h3 := (cv_left_inv (pb d x k U)⁻¹ 1 0).const_add (six (cv 1) (otherDir d k) (mate d x k) U - cv 1 (pb d x k U)⁻¹)
    rwa [l3, neg_neg] at h3
  have s1 := pull_stein (β := β) (σ := d) hL hm hb (axis 0) hh hC (F := fun U => J U * E2 U) (F' := fun U => J' U * E2 U + J U * cv 2 (pb d x k U)) (cJ.mul c2) ((cJ'.mul c2).add (cJ.mul cP))
    (fun U => by simpa [turnR_zero] using (h1 U).fun_mul (dE U))
  have s2 := pull_stein (β := β) (σ := d) hL hm hb' (axis 1) hh hC cJ' cJ'' h2
  simp only [En_eq] at s1 s2
  have e1 : ∫ U, h U * (J' U * E2 U + J U * cv 2 (pb d x k U)) ∂(wilsonLaw L β) = ∫ U, h U * (J' U * E2 U) ∂(wilsonLaw L β) + ∫ U, h U * (J U * cv 2 (pb d x k U)) ∂(wilsonLaw L β) := by
    rw [← integral_add i1 i2]; congr 1; ext U; ring
  have e2 : ∫ U, h U * (J U * twoTurn β d x k U) ∂(wilsonLaw L β) =
      β ^ 2 * ∫ U, h U * (J U * E2 U * E1 U) ∂(wilsonLaw L β) - β * ∫ U, h U * (J U * cv 2 (pb d x k U)) ∂(wilsonLaw L β) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (i3.const_mul _) (i2.const_mul _)]
    congr 1; ext U; simp only [twoTurn, hE1, hE2]; ring
  rw [e2]
  have s1' : β * ∫ U, h U * (J U * E2 U * E1 U) ∂(wilsonLaw L β) = _ := s1
  have s2' : β * ∫ U, h U * (J' U * E2 U) ∂(wilsonLaw L β) = _ := s2
  rw [e1] at s1'
  linear_combination β * s1' + s2'

/-! ### The share of the two turns -/

/-- The flux of the third colour, turned twice, is `-½tr` of the shared plaquette. -/
theorem flux_twoTurn (hL : 2 ≤ L) (hm : m ≤ MeasurableSpace.pi) {x : LatticeSite L} {k : Fin 3} (hb : Blind m x d) (hb' : Blind m (mate d x k) (otherDir d k))
    {h : LatticeConfig 2 L → ℝ} (hh : StronglyMeasurable[m] h) {C : ℝ} (hC : ∀ᵐ U ∂(wilsonLaw L β), |h U| ≤ C) :
    ∫ U, h U * (cv 2 (pb d x k U) * twoTurn β d x k U) ∂(wilsonLaw L β) = ∫ U, h U * -c0 (pb d x k U) ∂(wilsonLaw L β) := by
  have cP := continuous_pb (L := L) (d := d) x k
  refine mean_twoTurn hL hm hb hb' hh hC ((continuous_cv 2).comp cP) ((continuous_cv 1).comp cP) (continuous_c0.comp cP).neg (fun U => ?_) fun U => ?_
  · show HasDerivAt (fun s => cv 2 (pb d x k (turnR x d (axis 0) s U))) (cv 1 (pb d x k U)) 0
    simp only [pb_self hL]; rw [← r2]; exact cv_right (pb d x k U) 2 0
  · show HasDerivAt (fun s => cv 1 (pb d x k (turnR (mate d x k) (otherDir d k) (axis 1) s U))) (-c0 (pb d x k U)) 0
    simp only [pb_mate hL]; rw [← l1]; exact cv_left_inv (pb d x k U) 1 1

/-- Given what is held, the test function has mean zero. -/
theorem twoTurn_centred (hL : 2 ≤ L) (hm : m ≤ MeasurableSpace.pi) {x : LatticeSite L} {k : Fin 3} (hb : Blind m x d) (hb' : Blind m (mate d x k) (otherDir d k)) :
    (wilsonLaw L β)[twoTurn β d x k | m] =ᵐ[wilsonLaw L β] 0 := by
  refine cond_zero hm (continuous_twoTurn x k) fun s hs => ?_
  have hs1 : StronglyMeasurable[m] (s.indicator fun _ : LatticeConfig 2 L => (1 : ℝ)) := stronglyMeasurable_const.indicator hs
  have h := mean_twoTurn (β := β) (J := fun _ => 1) (J' := fun _ => 0) (J'' := fun _ => 0) hL hm hb hb' hs1 (C := 1)
    (Eventually.of_forall fun U => by by_cases hU : U ∈ s <;> simp [hU]) continuous_const continuous_const continuous_const (fun U => hasDerivAt_const _ _) fun U => hasDerivAt_const _ _
  simpa using h

/-- **The test function costs at most `49 β² + β`**, at every coupling. -/
theorem twoTurn_sq_le (hL : 2 ≤ L) (hβ : 0 ≤ β) (x : LatticeSite L) (k : Fin 3) : ∫ U, twoTurn β d x k U ^ 2 ∂(wilsonLaw L β) ≤ 49 * β ^ 2 + β := by
  have := wilsonLaw_prob (L := L) β
  have cP := continuous_pb (L := L) (d := d) x k
  set y := mate d x k with hy
  set e := otherDir d k with he
  set P := pb d x k with hP
  have c1 := continuous_six (d := d) (continuous_cv 0) x
  have c1' := continuous_six (d := d) continuous_c0 x
  have c2 := continuous_six (d := e) (continuous_cv 1) y
  have c2' := continuous_six (d := e) continuous_c0 y
  have v : ∀ i, Continuous fun U => cv i (P U) := fun i => (continuous_cv i).comp cP
  set T' : LatticeConfig 2 L → ℝ := fun U => β ^ 2 * (six c0 d x U * six (cv 1) e y U + six (cv 0) d x U * cv 2 (P U)) - β * cv 1 (P U) with hT'
  set T'' : LatticeConfig 2 L → ℝ := fun U => β ^ 2 * ((cv 1 (P U) * six (cv 1) e y U + six c0 d x U * six c0 e y U) + (cv 2 (P U) * cv 2 (P U) + six (cv 0) d x U * -cv 0 (P U))) - β * -c0 (P U) with hT''
  have hTc : Continuous T' := (continuous_const.mul ((c1'.mul c2).add (c1.mul (v 2)))).sub (continuous_const.mul (v 1))
  have hTc' : Continuous T'' := (continuous_const.mul ((((v 1).mul c2).add (c1'.mul c2')).add (((v 2).mul (v 2)).add (c1.mul (v 0).neg)))).sub (continuous_const.mul (continuous_c0.comp cP).neg)
  have d1 : ∀ U, HasDerivAt (fun s => twoTurn β d x k (turnR x d (axis 0) s U)) (T' U) 0 := fun U => by
    have a1 : HasDerivAt (fun s => six (cv 0) d x (turnR x d (axis 0) s U)) (six c0 d x U) 0 := six_self hL 0 (fun Q => by simpa [r0] using cv_right Q 0 0) x U
    have a2 : HasDerivAt (fun s => six (cv 1) e y (turnR x d (axis 0) s U)) (cv 2 (P U)) 0 := by
      simp only [he, hy, six_mate' hL]
      have h3 := (cv_left_inv (pb d x k U)⁻¹ 1 0).const_add (six (cv 1) (otherDir d k) (mate d x k) U - cv 1 (pb d x k U)⁻¹)
      rwa [l3, neg_neg] at h3
    have a3 : HasDerivAt (fun s => cv 2 (P (turnR x d (axis 0) s U))) (cv 1 (P U)) 0 := by
      simp only [hP, pb_self hL]; simpa [r2] using cv_right (pb d x k U) 2 0
    have := ((a1.fun_mul a2).const_mul (β ^ 2)).fun_sub (a3.const_mul β)
    simp only [turnR_zero] at this
    exact this
  have d2 : ∀ U, HasDerivAt (fun s => T' (turnR y e (axis 1) s U)) (T'' U) 0 := fun U => by
    have a1 : HasDerivAt (fun s => six c0 d x (turnR y e (axis 1) s U)) (cv 1 (P U)) 0 := by
      simp only [he, hy, six_mate hL]; exact (c0_left_inv (pb d x k U) 1).const_add _
    have a2 : HasDerivAt (fun s => six (cv 1) e y (turnR y e (axis 1) s U)) (six c0 e y U) 0 := six_self hL 1 (fun Q => by simpa [r1] using cv_right Q 1 1) y U
    have a3 : HasDerivAt (fun s => six (cv 0) d x (turnR y e (axis 1) s U)) (cv 2 (P U)) 0 := by
      simp only [he, hy, six_mate hL]
      have h3 := (cv_left_inv (pb d x k U) 0 1).const_add (six (cv 0) d x U - cv 0 (pb d x k U))
      rwa [l0, neg_neg] at h3
    have a4 : HasDerivAt (fun s => cv 2 (P (turnR y e (axis 1) s U))) (-cv 0 (P U)) 0 := by
      simp only [hP, he, hy, pb_mate hL]; simpa [l2] using cv_left_inv (pb d x k U) 2 1
    have a5 : HasDerivAt (fun s => cv 1 (P (turnR y e (axis 1) s U))) (-c0 (P U)) 0 := by
      simp only [hP, he, hy, pb_mate hL]; simpa [l1] using cv_left_inv (pb d x k U) 1 1
    have := (((a1.fun_mul a2).fun_add (a3.fun_mul a4)).const_mul (β ^ 2)).fun_sub (a5.const_mul β)
    simp only [turnR_zero] at this
    exact this
  have key := mean_twoTurn (β := β) (m := off ({(x, d), (y, e)} : Set (Link L))) hL (off_le _) (off_blind (by simp)) (off_blind (by simp [hy, he])) (h := fun _ => 1) stronglyMeasurable_const (C := 1)
    (Eventually.of_forall fun U => by simp) (continuous_twoTurn x k) hTc hTc' d1 d2
  simp only [one_mul] at key
  simp only [pow_two (twoTurn β d x k _)]
  rw [key]
  have hb : ∀ U, T'' U ≤ 49 * β ^ 2 + β := fun U => by
    have k0 : ∀ i, |cv i (P U)| ≤ 1 := fun i => cv_abs i _
    have b1 := six_le (d := e) (fun Q => cv_abs 1 Q) y U
    have b2 := six_le (d := d) abs_c0_le x U
    have b3 := six_le (d := e) abs_c0_le y U
    have b4 := six_le (d := d) (fun Q => cv_abs 0 Q) x U
    have p : ∀ {a b A B : ℝ}, |a| ≤ A → |b| ≤ B → a * b ≤ A * B := fun {a b A B} ha hb => (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))
    have q1 := p (k0 1) b1
    have q2 := p b2 b3
    have q3 := p (k0 2) (k0 2)
    have q4 := p b4 (by rw [abs_neg]; exact k0 0 : |-cv 0 (P U)| ≤ 1)
    have q5 := (abs_le.mp (abs_c0_le (P U))).2
    have s1 : (cv 1 (P U) * six (cv 1) e y U + six c0 d x U * six c0 e y U) + (cv 2 (P U) * cv 2 (P U) + six (cv 0) d x U * -cv 0 (P U)) ≤ 49 := by linarith
    have s2 := mul_le_mul_of_nonneg_left s1 (sq_nonneg β)
    have s3 := mul_le_mul_of_nonneg_left q5 hβ
    simp only [hT'']; linarith
  calc _ ≤ ∫ _U, (49 * β ^ 2 + β) ∂(wilsonLaw L β) := integral_mono (ic hTc') (integrable_const _) hb
    _ = _ := by simp

/-- **What the two turns take from the flux of the third colour**: averaging over any set of links that has the two removes at least `m²/(49 + 1/β)` of the current `β c(P)`, `m` the mean plaquette: a
size that does not fall as the coupling weakens. -/
theorem two_turn_floor (hL : 2 ≤ L) (hβ : 0 < β) (hm : m ≤ MeasurableSpace.pi) {x : LatticeSite L} {k : Fin 3} (hb : Blind m x d) (hb' : Blind m (mate d x k) (otherDir d k)) :
    (∫ U, c0 (pb d x k U) ∂(wilsonLaw L β)) ^ 2 / (49 + 1 / β) ≤ β ^ 2 * ∫ U, (Var[fun U => cv 2 (pb d x k U); wilsonLaw L β | m]) U ∂(wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  set μ := wilsonLaw L β with hμ
  set J : LatticeConfig 2 L → ℝ := fun U => cv 2 (pb d x k U) with hJ
  have cJ : Continuous J := (continuous_cv 2).comp (continuous_pb x k)
  have cT := continuous_twoTurn (β := β) (d := d) x k
  have h1 : ∫ U, J U * twoTurn β d x k U ∂μ = -∫ U, c0 (pb d x k U) ∂μ := by
    have h := flux_twoTurn (β := β) hL hm hb hb' (h := fun _ => 1) stronglyMeasurable_const (C := 1) (Eventually.of_forall fun U => by simp)
    simp only [one_mul] at h; rw [h, integral_neg]
  have lJ : MemLp J 2 μ := memLp_cfg cJ
  have lT : MemLp (twoTurn β d x k) 2 μ := memLp_cfg cT
  have h2 : ∫ U, (μ[J | m]) U * twoTurn β d x k U ∂μ = 0 := by
    obtain ⟨D, -, hD⟩ := cond_bdd (β := β) (m := m) cJ
    rw [pull hm stronglyMeasurable_condExp hD cT]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [twoTurn_centred (β := β) hL hm hb hb'] with U hU
    rw [hU]; simp
  have h3 : ∫ U, (J U - (μ[J | m]) U) * twoTurn β d x k U ∂μ = -∫ U, c0 (pb d x k U) ∂μ := by
    have i1 : Integrable (fun U => J U * twoTurn β d x k U) μ := lJ.integrable_mul lT
    have i2 : Integrable (fun U => (μ[J | m]) U * twoTurn β d x k U) μ := (lJ.condExp one_le_two).integrable_mul lT
    calc _ = ∫ U, (J U * twoTurn β d x k U - (μ[J | m]) U * twoTurn β d x k U) ∂μ := by congr 1; ext U; ring
      _ = _ := by rw [integral_sub i1 i2, h1, h2, sub_zero]
  have h4 := sq_integral_mul_le (lJ.sub (lJ.condExp one_le_two (m := m))) lT
  simp only [Pi.sub_apply] at h4
  rw [h3, neg_sq, ← integral_condVar_eq hm] at h4
  have h5 := twoTurn_sq_le (d := d) hL hβ.le x k
  have v0 : 0 ≤ ∫ U, (Var[J; μ | m]) U ∂μ := condVar_integral_nonneg _
  have h6 := h4.trans (mul_le_mul_of_nonneg_left h5 v0)
  rw [div_le_iff₀ (by positivity)]
  have e : β ^ 2 * (∫ U, (Var[J; μ | m]) U ∂μ) * (49 + 1 / β) = (∫ U, (Var[J; μ | m]) U ∂μ) * (49 * β ^ 2 + β) := by field_simp
  rw [e]; exact h6

end Lattice

end RH.SharedLink

end
