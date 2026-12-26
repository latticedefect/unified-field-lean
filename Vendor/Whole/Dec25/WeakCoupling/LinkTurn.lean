import Vendor.Whole.Dec25.WeakCoupling.LinkMove
import Vendor.Whole.Dec25.WeakCoupling.MeanPlaquette
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.StrongCoupling.FourDStapleSplit

/-!
# Turning one link of the four-dimensional SU(2) lattice

* `rot a s`: the turn by the angle `s` about an axis; `d0 … d3`: how the coordinates of plaquettes change when they are turned.
* `turnR`, `turnL`: the turn of one link of a configuration from the right or from the left, a flow that keeps Haar measure (`turn_preserving`).
* `read8`: the six plaquettes at the link `(x, ρ)`, and once more the two in the plane `ρ, σ`, all read at the end of the link.
* `action_link`: Wilson's action as a function of one link.

Used in `FullLink`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SharedLink

open MeasureTheory ProbabilityTheory StatementsV3 YMCentre.Toy2D RH.ScaleSplit Filter Topology Finset
open YMCentre.Compactified (halfReTr)
open YMCentre.StrongCoupling (updateLink staple forwardStaple backwardStaple shiftBack shiftBack_ne_self wilsonAction_updateLink_split otherDir otherDir_ne)
open YMIRBasin.ConcreteLink (linkUpdate linkUpdate_same linkUpdate_of_ne latticeShift_ne_self)

/-! ### Turning about an axis -/

lemma sun2_ext {A B : SUN 2} (h0 : c0 A = c0 B) (h1 : c1 A = c1 B) (h2 : c2 A = c2 B) (h3 : c3 A = c3 B) : A = B := by
  apply Subtype.ext
  rw [YMCentre.StrongCoupling.coe_sun2_eq_quatMat A, YMCentre.StrongCoupling.coe_sun2_eq_quatMat B]
  have e1 : A.1 0 0 = B.1 0 0 := Complex.ext h0 h1
  have e2 : A.1 1 0 = B.1 1 0 := Complex.ext h2 h3
  rw [e1, e2]

/-- A unit vector: the axis of a turn. -/
structure Axis3 where
  a1 : ℝ
  a2 : ℝ
  a3 : ℝ
  unit : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1

/-- The turn by the angle `s` about an axis. -/
def rot (a : Axis3) (s : ℝ) : SUN 2 := su2 (Real.cos s) (Real.sin s * a.a1) (Real.sin s * a.a2) (Real.sin s * a.a3) (by
  have h1 := Real.sin_sq_add_cos_sq s
  have h2 := a.unit
  linear_combination h1 + Real.sin s ^ 2 * h2)

lemma c0_rot (a : Axis3) (s : ℝ) : c0 (rot a s) = Real.cos s := rfl
lemma c1_rot (a : Axis3) (s : ℝ) : c1 (rot a s) = Real.sin s * a.a1 := rfl
lemma c2_rot (a : Axis3) (s : ℝ) : c2 (rot a s) = Real.sin s * a.a2 := rfl
lemma c3_rot (a : Axis3) (s : ℝ) : c3 (rot a s) = Real.sin s * a.a3 := rfl

lemma c_one : c0 (1 : SUN 2) = 1 ∧ c1 (1 : SUN 2) = 0 ∧ c2 (1 : SUN 2) = 0 ∧ c3 (1 : SUN 2) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [c0, c1, c2, c3]

lemma rot_zero (a : Axis3) : rot a 0 = 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := c_one
  refine sun2_ext ?_ ?_ ?_ ?_ <;> simp [c0_rot, c1_rot, c2_rot, c3_rot, h0, h1, h2, h3]

lemma rot_add (a : Axis3) (s t : ℝ) : rot a (s + t) = rot a s * rot a t := by
  have hu := a.unit
  refine sun2_ext ?_ ?_ ?_ ?_
  · rw [c0_mul]; simp only [c0_rot, c1_rot, c2_rot, c3_rot, Real.cos_add]; linear_combination (Real.sin s * Real.sin t) * hu
  · rw [c1_mul]; simp only [c0_rot, c1_rot, c2_rot, c3_rot, Real.sin_add]; ring
  · rw [c2_mul]; simp only [c0_rot, c1_rot, c2_rot, c3_rot, Real.sin_add]; ring
  · rw [c3_mul]; simp only [c0_rot, c1_rot, c2_rot, c3_rot, Real.sin_add]; ring

lemma continuous_rot (a : Axis3) : Continuous (rot a) := by
  have hmk : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g → Continuous fun s => (⟨f s, g s⟩ : ℂ) := fun hf hg =>
    Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
  have h1 : Continuous fun s => (⟨Real.cos s, Real.sin s * a.a1⟩ : ℂ) := hmk Real.continuous_cos (Real.continuous_sin.mul continuous_const)
  have h2 : Continuous fun s => (⟨Real.sin s * a.a2, Real.sin s * a.a3⟩ : ℂ) :=
    hmk (Real.continuous_sin.mul continuous_const) (Real.continuous_sin.mul continuous_const)
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j
  · exact h1
  · exact (continuous_star.comp h2).neg
  · exact h2
  · exact continuous_star.comp h1

lemma hasDerivAt_cs (A B : ℝ) : HasDerivAt (fun s => A * Real.cos s + B * Real.sin s) B 0 := by
  have h := ((Real.hasDerivAt_cos 0).const_mul A).add ((Real.hasDerivAt_sin 0).const_mul B)
  refine h.congr_deriv ?_
  simp

section Deriv

variable {k : ℕ} (a : Axis3) (w : Fin k → ℝ) (Q : Fin k → SUN 2)

lemma d0 : HasDerivAt (fun s => lf c0 w fun j => Q j * rot a s) (-(lf c1 w Q * a.a1 + lf c2 w Q * a.a2 + lf c3 w Q * a.a3)) 0 := by
  have h := hasDerivAt_cs (lf c0 w Q) (-(lf c1 w Q * a.a1 + lf c2 w Q * a.a2 + lf c3 w Q * a.a3))
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [lf, c0_mul, c0_rot, c1_rot, c2_rot, c3_rot, sum_mul, ← sum_add_distrib, ← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by ring

lemma d1 : HasDerivAt (fun s => lf c1 w fun j => Q j * rot a s) (lf c0 w Q * a.a1 - lf c2 w Q * a.a3 + lf c3 w Q * a.a2) 0 := by
  have h := hasDerivAt_cs (lf c1 w Q) (lf c0 w Q * a.a1 - lf c2 w Q * a.a3 + lf c3 w Q * a.a2)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [lf, c1_mul, c0_rot, c1_rot, c2_rot, c3_rot, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

lemma d2 : HasDerivAt (fun s => lf c2 w fun j => Q j * rot a s) (lf c0 w Q * a.a2 - lf c3 w Q * a.a1 + lf c1 w Q * a.a3) 0 := by
  have h := hasDerivAt_cs (lf c2 w Q) (lf c0 w Q * a.a2 - lf c3 w Q * a.a1 + lf c1 w Q * a.a3)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [lf, c2_mul, c0_rot, c1_rot, c2_rot, c3_rot, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

lemma d3 : HasDerivAt (fun s => lf c3 w fun j => Q j * rot a s) (lf c0 w Q * a.a3 - lf c1 w Q * a.a2 + lf c2 w Q * a.a1) 0 := by
  have h := hasDerivAt_cs (lf c3 w Q) (lf c0 w Q * a.a3 - lf c1 w Q * a.a2 + lf c2 w Q * a.a1)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [lf, c3_mul, c0_rot, c1_rot, c2_rot, c3_rot, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

end Deriv

def ax1 : Axis3 := ⟨1, 0, 0, by norm_num⟩
def ax2 : Axis3 := ⟨0, 1, 0, by norm_num⟩
def ax3 : Axis3 := ⟨0, 0, 1, by norm_num⟩

/-- Turning from the left. -/
lemma left_c0 (Q : SUN 2) : HasDerivAt (fun s => c0 (rot ax1 s * Q)) (-c1 Q) 0 := by
  refine (hasDerivAt_cs (c0 Q) (-c1 Q)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [c0_mul, c0_rot, c1_rot, c2_rot, c3_rot, ax1]; ring
lemma left_c1 (Q : SUN 2) : HasDerivAt (fun s => c1 (rot ax1 s * Q)) (c0 Q) 0 := by
  refine (hasDerivAt_cs (c1 Q) (c0 Q)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [c1_mul, c0_rot, c1_rot, c2_rot, c3_rot, ax1]; ring

/-! ### Turning one link of the lattice -/

section Lattice

variable {L : ℕ} [NeZero L]

lemma continuous_updateLink (x : LatticeSite L) (ρ : Fin 4) {Y : Type*} [TopologicalSpace Y] {f : Y → LatticeConfig 2 L} {g : Y → SUN 2}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun y => updateLink (f y) x ρ (g y) := by
  unfold updateLink linkUpdate
  exact hf.update x (((continuous_apply x).comp hf).update ρ hg)

lemma updateLink_self (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ : Fin 4) : updateLink U x ρ (U x ρ) = U := by
  unfold updateLink linkUpdate; simp

lemma updateLink_same (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ : Fin 4) (g : SUN 2) : updateLink U x ρ g x ρ = g := linkUpdate_same U x ρ g

lemma updateLink_twice (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ : Fin 4) (g h : SUN 2) : updateLink (updateLink U x ρ g) x ρ h = updateLink U x ρ h := by
  unfold updateLink linkUpdate; simp

lemma updateLink_of_ne (U : LatticeConfig 2 L) {x y : LatticeSite L} {ρ μ : Fin 4} (g : SUN 2) (h : ¬(y = x ∧ μ = ρ)) : updateLink U x ρ g y μ = U y μ := by
  unfold updateLink linkUpdate
  by_cases hy : y = x
  · subst hy
    have hm : μ ≠ ρ := fun hm => h ⟨rfl, hm⟩
    simp [hm]
  · simp [Function.update_of_ne hy]

/-- Turning a link from the right by `g`, or from the left, keeps Haar measure. -/
lemma turn_preserving (x : LatticeSite L) (ρ : Fin 4) (g h : SUN 2) :
    MeasurePreserving (fun U : LatticeConfig 2 L => updateLink U x ρ (h * U x ρ * g)) (latticeHaar 2 L) (latticeHaar 2 L) := by
  classical
  have hl : ∀ (y : LatticeSite L) (μ : Fin 4), MeasurePreserving (fun u : SUN 2 => if y = x ∧ μ = ρ then h * u * g else u) (sunHaar 2) (sunHaar 2) := fun y μ => by
    by_cases hc : y = x ∧ μ = ρ
    · simp only [hc, and_self, if_true]
      exact (measurePreserving_mul_right (sunHaar 2) g).comp (measurePreserving_mul_left (sunHaar 2) h)
    · simp only [hc, if_false]; exact MeasurePreserving.id _
  have hs : ∀ y : LatticeSite L, MeasurePreserving (fun v : Fin 4 → SUN 2 => fun μ => if y = x ∧ μ = ρ then h * v μ * g else v μ)
      (Measure.pi fun _ => sunHaar 2) (Measure.pi fun _ => sunHaar 2) := fun y => measurePreserving_pi (fun _ => sunHaar 2) (fun _ => sunHaar 2) (hl y)
  have hp := measurePreserving_pi (fun _ : LatticeSite L => Measure.pi fun _ : Fin 4 => sunHaar 2) (fun _ => Measure.pi fun _ => sunHaar 2) hs
  have e : (fun U : LatticeConfig 2 L => updateLink U x ρ (h * U x ρ * g)) =
      fun (U : LatticeSite L → Fin 4 → SUN 2) y μ => if y = x ∧ μ = ρ then h * U y μ * g else U y μ := by
    ext1 U; funext y μ
    by_cases hc : y = x ∧ μ = ρ
    · obtain ⟨rfl, rfl⟩ := hc; rw [updateLink_same]; simp
    · rw [updateLink_of_ne U _ hc, if_neg hc]
  rw [e]; exact hp

/-- The turn of the link `(x, ρ)` about an axis, from the right. -/
def turnR (x : LatticeSite L) (ρ : Fin 4) (a : Axis3) (s : ℝ) (U : LatticeConfig 2 L) : LatticeConfig 2 L := updateLink U x ρ (1 * U x ρ * rot a s)
/-- And from the left. -/
def turnL (x : LatticeSite L) (ρ : Fin 4) (a : Axis3) (s : ℝ) (U : LatticeConfig 2 L) : LatticeConfig 2 L := updateLink U x ρ (rot a s * U x ρ * 1)

lemma turnR_cont (x : LatticeSite L) (ρ : Fin 4) (a : Axis3) : Continuous fun p : ℝ × LatticeConfig 2 L => turnR x ρ a p.1 p.2 :=
  continuous_updateLink x ρ continuous_snd ((continuous_const.mul ((continuous_link x ρ).comp continuous_snd)).mul ((continuous_rot a).comp continuous_fst))
lemma turnL_cont (x : LatticeSite L) (ρ : Fin 4) (a : Axis3) : Continuous fun p : ℝ × LatticeConfig 2 L => turnL x ρ a p.1 p.2 :=
  continuous_updateLink x ρ continuous_snd ((((continuous_rot a).comp continuous_fst).mul ((continuous_link x ρ).comp continuous_snd)).mul continuous_const)
lemma turnR_zero (x : LatticeSite L) (ρ : Fin 4) (a : Axis3) (U : LatticeConfig 2 L) : turnR x ρ a 0 U = U := by
  rw [turnR, rot_zero, one_mul, mul_one, updateLink_self]
lemma turnL_zero (x : LatticeSite L) (ρ : Fin 4) (a : Axis3) (U : LatticeConfig 2 L) : turnL x ρ a 0 U = U := by
  rw [turnL, rot_zero, one_mul, mul_one, updateLink_self]
lemma turnR_add (x : LatticeSite L) (ρ : Fin 4) (a : Axis3) (s t : ℝ) (U : LatticeConfig 2 L) : turnR x ρ a (s + t) U = turnR x ρ a s (turnR x ρ a t U) := by
  simp only [turnR, updateLink_same, updateLink_twice]
  rw [add_comm, rot_add]; congr 1; group
lemma turnL_add (x : LatticeSite L) (ρ : Fin 4) (a : Axis3) (s t : ℝ) (U : LatticeConfig 2 L) : turnL x ρ a (s + t) U = turnL x ρ a s (turnL x ρ a t U) := by
  simp only [turnL, updateLink_same, updateLink_twice]
  rw [rot_add]; congr 1; group

/-! ### The six plaquettes at the link, and the two in the plane of the twist -/

lemma forward_update (hL : 2 ≤ L) (U : LatticeConfig 2 L) (x : LatticeSite L) {ρ σ : Fin 4} (h : σ ≠ ρ) (g : SUN 2) :
    forwardStaple (updateLink U x ρ g) x ρ σ = forwardStaple U x ρ σ := by
  unfold forwardStaple
  rw [updateLink_of_ne U g (fun hc => h hc.2), updateLink_of_ne U g (fun hc => latticeShift_ne_self hL x σ hc.1), updateLink_of_ne U g (fun hc => h hc.2)]

lemma backward_update (hL : 2 ≤ L) (U : LatticeConfig 2 L) (x : LatticeSite L) {ρ σ : Fin 4} (h : σ ≠ ρ) (g : SUN 2) :
    backwardStaple (updateLink U x ρ g) x ρ σ = backwardStaple U x ρ σ := by
  unfold backwardStaple
  rw [updateLink_of_ne U g (fun hc => h hc.2), updateLink_of_ne U g (fun hc => shiftBack_ne_self hL x σ hc.1), updateLink_of_ne U g (fun hc => h hc.2)]

lemma staple_update (hL : 2 ≤ L) (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ : Fin 4) (g : SUN 2) : staple (updateLink U x ρ g) x ρ = staple U x ρ := by
  unfold staple
  simp only [forward_update hL U x (otherDir_ne ρ _) g, backward_update hL U x (otherDir_ne ρ _) g]

lemma continuous_forward (x : LatticeSite L) (ρ σ : Fin 4) : Continuous fun U : LatticeConfig 2 L => forwardStaple U x ρ σ := by
  unfold forwardStaple
  exact ((continuous_link _ _).mul (continuous_link _ _).inv).mul (continuous_link _ _).inv
lemma continuous_backward (x : LatticeSite L) (ρ σ : Fin 4) : Continuous fun U : LatticeConfig 2 L => backwardStaple U x ρ σ := by
  unfold backwardStaple
  exact ((continuous_link _ _).inv.mul (continuous_link _ _).inv).mul (continuous_link _ _)
lemma continuous_staple (x : LatticeSite L) (ρ : Fin 4) (j : Fin 6) : Continuous fun U : LatticeConfig 2 L => staple U x ρ j := by
  unfold staple
  fin_cases j
  · exact continuous_forward x ρ _
  · exact continuous_forward x ρ _
  · exact continuous_forward x ρ _
  · exact continuous_backward x ρ _
  · exact continuous_backward x ρ _
  · exact continuous_backward x ρ _

/-- The other links of the six plaquettes at `(x, ρ)`, and once more of the two in the plane `ρ, σ`. -/
def rest8 (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ σ : Fin 4) : Fin 8 → SUN 2 :=
  ![staple U x ρ 0, staple U x ρ 1, staple U x ρ 2, staple U x ρ 3, staple U x ρ 4, staple U x ρ 5, forwardStaple U x ρ σ, backwardStaple U x ρ σ]

/-- The plaquettes, all read at the end of the link. -/
def read8 (x : LatticeSite L) (ρ σ : Fin 4) (U : LatticeConfig 2 L) : Fin 8 → SUN 2 := fun j => rest8 U x ρ σ j * U x ρ

/-- The six plaquettes at the link. -/
def wS : Fin 8 → ℝ := ![1, 1, 1, 1, 1, 1, 0, 0]
/-- The two in the plane of the twist, with opposite signs: read at the link, they run through it in opposite directions. -/
def wB : Fin 8 → ℝ := ![0, 0, 0, 0, 0, 0, 1, -1]

lemma lf_wS (f : SUN 2 → ℝ) (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ σ : Fin 4) (g : SUN 2) :
    lf f wS (fun j => rest8 U x ρ σ j * g) = ∑ j : Fin 6, f (staple U x ρ j * g) := by
  simp [lf, wS, rest8, Fin.sum_univ_eight, Fin.sum_univ_six]

lemma lf_wB (f : SUN 2 → ℝ) (x : LatticeSite L) (ρ σ : Fin 4) (U : LatticeConfig 2 L) :
    lf f wB (read8 x ρ σ U) = f (forwardStaple U x ρ σ * U x ρ) - f (backwardStaple U x ρ σ * U x ρ) := by
  simp [lf, wB, read8, rest8, Fin.sum_univ_eight]; ring

lemma continuous_read8 (x : LatticeSite L) (ρ σ : Fin 4) : Continuous (read8 (L := L) x ρ σ) := by
  refine continuous_pi fun j => ?_
  unfold read8 rest8
  refine Continuous.mul ?_ (continuous_link x ρ)
  fin_cases j
  · exact continuous_staple x ρ 0
  · exact continuous_staple x ρ 1
  · exact continuous_staple x ρ 2
  · exact continuous_staple x ρ 3
  · exact continuous_staple x ρ 4
  · exact continuous_staple x ρ 5
  · exact continuous_forward x ρ σ
  · exact continuous_backward x ρ σ

lemma continuous_lf8 {f : SUN 2 → ℝ} (hf : Continuous f) (w : Fin 8 → ℝ) (x : LatticeSite L) (ρ σ : Fin 4) :
    Continuous fun U : LatticeConfig 2 L => lf f w (read8 x ρ σ U) := (continuous_lf hf w).comp (continuous_read8 x ρ σ)

lemma read8_turnR (hL : 2 ≤ L) (x : LatticeSite L) {ρ σ : Fin 4} (h : σ ≠ ρ) (a : Axis3) (s : ℝ) (U : LatticeConfig 2 L) :
    read8 x ρ σ (turnR x ρ a s U) = fun j => read8 x ρ σ U j * rot a s := by
  funext j
  unfold read8 turnR
  rw [updateLink_same]
  have e : rest8 (updateLink U x ρ (1 * U x ρ * rot a s)) x ρ σ = rest8 U x ρ σ := by
    unfold rest8; rw [staple_update hL, forward_update hL U x h, backward_update hL U x h]
  rw [e]; group

lemma half_comm (A B : SUN 2) : c0 (A * B) = c0 (B * A) := by rw [c0_mul, c0_mul]; ring

/-- The action as a function of one link. -/
lemma action_link (hL : 2 ≤ L) (β : ℝ) (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ : Fin 4) :
    ∃ C : ℝ, ∀ g : SUN 2, -wilsonAction 2 L β (updateLink U x ρ g) = C + β * ∑ j : Fin 6, c0 (staple U x ρ j * g) := by
  refine ⟨-(YMCentre.StrongCoupling.linkRestAction L β U x ρ + 6 * β), fun g => ?_⟩
  rw [wilsonAction_updateLink_split hL β U x ρ g]
  have e : ∀ j : Fin 6, (Matrix.trace ((g : Matrix (Fin 2) (Fin 2) ℂ) * (staple U x ρ j : Matrix (Fin 2) (Fin 2) ℂ))).re = 2 * c0 (staple U x ρ j * g) := fun j => by
    rw [half_comm, ← halfReTr_eq, halfReTr]
    have : ((g * staple U x ρ j : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) = (g : Matrix (Fin 2) (Fin 2) ℂ) * (staple U x ρ j : Matrix (Fin 2) (Fin 2) ℂ) := rfl
    rw [this]; ring
  simp only [e, ← mul_sum]; ring

end Lattice

end RH.SharedLink

end
