import Vendor.Whole.Dec24.GravityLaw.MyersPerryVacuum.KerrSchild
import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.General
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Any number of bodies side by side at the speed of light, in Einstein's exact equations: empty space exactly where the force is holomorphic

Tom, 2027-01-01: "don't serach narrowly for a solution"; "the wave interfence we have that directed from the body and it holomoprhic holomony". The tree had several bodies under Newton's pull, and to first order in Einstein's (`RH.ShrinkingPair.others_vacuum`, `RH.PairWaves`). Here are several in the exact equations, by the tree's own route for one hole (`RH.GravityLaw.MyersPerryVacuum.ksMetric`): the field is the flat metric plus `H k k` along one direction of light, and then the equations are linear.

The bodies all move along the third axis with light. `w = (u, ζ)` is what such a mover keeps: `u = t − z`, and the place across, `ζ = x + iy`, one complex number (`see`).

* **`empty_iff_holomorphic`**: for a field `H = Φ(u, ζ)` the Ricci tensor vanishes exactly where the force `∂_x Φ − i ∂_y Φ` is a holomorphic function of `ζ`. Both directions, all of Einstein's equations, no approximation.
* **`bodies_empty`**: `N` bodies at `a_1, …, a_N` with energies `μ_j(u)` of any shape: the field is empty space everywhere off the bodies. **`bodies_force`**: its force is `−8 Σ μ_j/(ζ − a_j)`, one pole for each body, directed at it: the waves of the bodies add, exactly.
* **`push`**: everything that falls freely in the field is pushed across by half the force, times the square of its speed against the light (`clock_constant`: which never changes). **`push_zero_iff`**: so who goes with the light feels nothing.
* **`side_by_side`**: each of the bodies falls freely in the field of all the others while it keeps its place: none pulls another, for ever. Nobody collides and nobody flies off.

**What it teaches.** Under Newton's pull six bodies can throw each other to infinity. In Einstein's equations the same bodies, if they go side by side with light, do not act on each other at all, and what they do to the rest of the world is a holomorphic function with a pole at each.

**Triviality check.** One such beam is Bonnor's, and one such point is Aichelburg and Sexl's; that they add is known since the 1960s. The linearity is the tree's `ksMetric`; here the constant direction makes the Ricci tensor one term (`ricci_const`), which gives the "only if". New in the tree: any field of several bodies in the exact equations.

**Not here.** Bodies slower than light, or going different ways: for those the equations are not linear. Bodies at rest are in `TwoHoles.lean`; for two that move no exact field is known. That a given matter makes this field: `μ` is read off the force (`RH.ShrinkingPair.Holonomy`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.SideBySide

open Filter Topology RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.MyersPerryVacuum RH.GravityLaw.KerrGeodesic

local notation "pd" => coordPartial

/-! ## 1. One constant direction of light: the Ricci tensor is one term -/

section constant
variable {D : ℕ} {ε κ : Fin D → ℝ} {H : Coord D → ℝ} {V : Set (Coord D)}

theorem isKS_const (hV : IsOpen V) (hs : ∀ a, ε a * ε a = 1) (hH : ∀ q ∈ V, ContDiffAt ℝ 2 H q) (hn : ∑ a, ε a * (κ a * κ a) = 0) : IsKS ε H (fun a _ => κ a) V :=
  ⟨hV, hs, hH, fun _ _ _ => contDiffAt_const, fun _ _ => hn, fun _ _ _ => by simp⟩

/-- **The Ricci tensor of `η + H k k`, `k` a constant direction of light along which `H` does not change, is `−½ □H k k`**: nothing of second order is left. -/
theorem ricci_const (hV : IsOpen V) (hs : ∀ a, ε a * ε a = 1) (hH : ∀ q ∈ V, ContDiffAt ℝ 2 H q) (hn : ∑ a, ε a * (κ a * κ a) = 0) (hd : ∀ q ∈ V, ∑ a, ε a * (κ a * pd a H q) = 0)
    {p : Coord D} (hp : p ∈ V) (c j : Fin D) : ricci (ksMetric ε H fun a _ => κ a) c j p = -(1 / 2) * (∑ l, ε l * pd l (pd l H) p) * (κ c * κ j) := by
  have h := isKS_const hV hs hH hn
  have hG : ∀ q ∈ V, ∀ l i j, christoffel (ksMetric ε H fun a _ => κ a) l i j q = 1 / 2 * ε l * (pd i H q * (κ j * κ l) + pd j H q * (κ i * κ l) - pd l H q * (κ i * κ j)) := fun q hq l i j => by
    rw [christoffel_ks h hq]
    have hz : Hdot ε H (fun a _ => κ a) q = 0 := hd q hq
    unfold ksGamma
    rw [hz, h.pd_pert hq, h.pd_pert hq, h.pd_pert hq]
    simp only [coordPartial_const]; ring
  have dd : ∀ i, DifferentiableAt ℝ (pd i H) p := fun i => differentiableAt_coordPartial (hH p hp) i
  rw [ricci_of_isOpen hV hG hp]
  have t1 : ∀ l, pd l (fun q => 1 / 2 * ε l * (pd j H q * (κ c * κ l) + pd c H q * (κ j * κ l) - pd l H q * (κ j * κ c))) p =
      1 / 2 * κ c * (ε l * (κ l * pd j (pd l H) p)) + 1 / 2 * κ j * (ε l * (κ l * pd c (pd l H) p)) - 1 / 2 * (κ j * κ c) * (ε l * pd l (pd l H) p) := fun l => by
    rw [coordPartial_const_mul, coordPartial_sub (((dd j).mul_const _).fun_add ((dd c).mul_const _)) ((dd l).mul_const _), coordPartial_add ((dd j).mul_const _) ((dd c).mul_const _),
      coordPartial_mul_const, coordPartial_mul_const, coordPartial_mul_const, coordPartial_comm (hH p hp) l j, coordPartial_comm (hH p hp) l c]
    ring
  have s1 : ∀ i, ∑ l, ε l * (κ l * pd i (pd l H) p) = 0 := fun i => by
    have e : pd i (fun q => ∑ l, ε l * (κ l * pd l H q)) p = 0 := by
      rw [coordPartial_congr_of_isOpen hV (h := fun _ => 0) hd hp i, coordPartial_const]
    rw [coordPartial_sum _ fun l _ => ((dd l).const_mul _).const_mul _] at e
    simpa only [coordPartial_const_mul] using e
  have tr : ∀ q ∈ V, ∀ i, ∑ l, 1 / 2 * ε l * (pd l H q * (κ i * κ l) + pd i H q * (κ l * κ l) - pd l H q * (κ l * κ i)) = 0 := fun q hq i => by
    have e : ∀ l, 1 / 2 * ε l * (pd l H q * (κ i * κ l) + pd i H q * (κ l * κ l) - pd l H q * (κ l * κ i)) = 1 / 2 * pd i H q * (ε l * (κ l * κ l)) := fun l => by ring
    simp only [e, ← Finset.mul_sum, hn, mul_zero]
  have t2 : ∑ l, pd j (fun q => 1 / 2 * ε l * (pd l H q * (κ c * κ l) + pd c H q * (κ l * κ l) - pd l H q * (κ l * κ c))) p = 0 := by
    rw [← coordPartial_sum _ fun l _ => ((((dd l).mul_const _).fun_add ((dd c).mul_const _)).fun_sub ((dd l).mul_const _)).const_mul _,
      coordPartial_congr_of_isOpen hV (h := fun _ => 0) (fun q hq => tr q hq c) hp j, coordPartial_const]
  have t3 : ∑ l, ∑ m, 1 / 2 * ε m * (pd j H p * (κ c * κ m) + pd c H p * (κ j * κ m) - pd m H p * (κ j * κ c)) * (1 / 2 * ε l * (pd l H p * (κ m * κ l) + pd m H p * (κ l * κ l) - pd l H p * (κ l * κ m))) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [← Finset.mul_sum, tr p hp m, mul_zero]
  have hd0 := hd p hp
  have t4 : ∑ l, ∑ m, 1 / 2 * ε m * (pd l H p * (κ c * κ m) + pd c H p * (κ l * κ m) - pd m H p * (κ l * κ c)) * (1 / 2 * ε l * (pd j H p * (κ m * κ l) + pd m H p * (κ j * κ l) - pd l H p * (κ j * κ m))) = 0 := by
    have e : ∀ l m, 1 / 2 * ε m * (pd l H p * (κ c * κ m) + pd c H p * (κ l * κ m) - pd m H p * (κ l * κ c)) * (1 / 2 * ε l * (pd j H p * (κ m * κ l) + pd m H p * (κ j * κ l) - pd l H p * (κ j * κ m))) =
        1 / 4 * κ c * pd j H p * (ε l * (κ l * pd l H p)) * (ε m * (κ m * κ m)) + 1 / 4 * κ c * κ j * (ε l * (κ l * pd l H p)) * (ε m * (κ m * pd m H p))
        - 1 / 4 * κ c * κ j * (ε l * (pd l H p * pd l H p)) * (ε m * (κ m * κ m)) + 1 / 4 * pd c H p * pd j H p * (ε l * (κ l * κ l)) * (ε m * (κ m * κ m))
        + 1 / 4 * pd c H p * κ j * (ε l * (κ l * κ l)) * (ε m * (κ m * pd m H p)) - 1 / 4 * pd c H p * κ j * (ε l * (κ l * pd l H p)) * (ε m * (κ m * κ m))
        - 1 / 4 * κ c * pd j H p * (ε l * (κ l * κ l)) * (ε m * (κ m * pd m H p)) - 1 / 4 * κ c * κ j * (ε l * (κ l * κ l)) * (ε m * (pd m H p * pd m H p))
        + 1 / 4 * κ c * κ j * (ε l * (κ l * pd l H p)) * (ε m * (κ m * pd m H p)) := fun l m => by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hn, hd0, mul_zero, zero_mul, add_zero, sub_zero, Finset.sum_const_zero]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [t2, t3, t4]
  simp only [t1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, s1]
  ring

end constant

/-! ## 2. What a mover with the light keeps -/

/-- The signs of the flat metric. -/
def eps : Fin 4 → ℝ := ![-1, 1, 1, 1]

/-- The direction of the light: along the first axis of space. -/
def ray : Fin 4 → ℝ := ![1, -1, 0, 0]

theorem eps_sq (a : Fin 4) : eps a * eps a = 1 := by fin_cases a <;> norm_num [eps]

theorem ray_null : ∑ a, eps a * (ray a * ray a) = 0 := by simp [Fin.sum_univ_four, eps, ray]

/-- What one sees who goes with the light: when it passes, `t − z`, and the place across, a complex number. -/
def see : Coord 4 →L[ℝ] ℝ × ℂ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0 - ContinuousLinearMap.proj 1).prod
    (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).prod (ContinuousLinearMap.proj 3)))

theorem see_apply (q : Coord 4) : see q = (q 0 - q 1, ⟨q 2, q 3⟩) := rfl

theorem see_0 : see (Pi.single 0 1) = (1, 0) := by rw [see_apply]; simp [Complex.ext_iff]
theorem see_1 : see (Pi.single 1 1) = (-1, 0) := by rw [see_apply]; simp [Complex.ext_iff]
theorem see_2 : see (Pi.single 2 1) = (0, 1) := by rw [see_apply]; simp [Complex.ext_iff]
theorem see_3 : see (Pi.single 3 1) = (0, Complex.I) := by rw [see_apply]; simp [Complex.ext_iff]

/-- The metric of a field `Φ` of what one sees: `ds² = −dt² + dz² + dx² + dy² + Φ (dt − dz)²`. -/
def beam (Φ : ℝ × ℂ → ℝ) : MetricField 4 := ksMetric eps (fun q => Φ (see q)) fun a _ => ray a

/-- The force across, as one complex number: `∂_x Φ − i ∂_y Φ`. -/
def force (Φ : ℝ × ℂ → ℝ) (w : ℝ × ℂ) : ℂ := (fderiv ℝ Φ w (0, 1) : ℂ) - Complex.I * (fderiv ℝ Φ w (0, Complex.I) : ℂ)

section field
variable {Φ : ℝ × ℂ → ℝ} {W : Set (ℝ × ℂ)}

theorem pd_see {f : ℝ × ℂ → ℝ} {q : Coord 4} (h : DifferentiableAt ℝ f (see q)) (i : Fin 4) : pd i (fun q => f (see q)) q = fderiv ℝ f (see q) (see (Pi.single i 1)) := by
  have := (h.hasFDerivAt.comp q see.hasFDerivAt).fderiv
  show fderiv ℝ (f ∘ see) q _ = _
  rw [this]; rfl

theorem smooth_see (hΦ : ∀ w ∈ W, ContDiffAt ℝ 2 Φ w) : ∀ q ∈ see ⁻¹' W, ContDiffAt ℝ 2 (fun q => Φ (see q)) q := fun q hq => (hΦ _ hq).comp q see.contDiff.contDiffAt

theorem along_zero (hΦ : ∀ w ∈ W, ContDiffAt ℝ 2 Φ w) : ∀ q ∈ see ⁻¹' W, ∑ a, eps a * (ray a * pd a (fun q => Φ (see q)) q) = 0 := fun q hq => by
  have h := (hΦ _ hq).differentiableAt (by norm_num)
  have e : ((-1, 0) : ℝ × ℂ) = -(1, 0) := by simp
  simp only [Fin.sum_univ_four, pd_see h, see_0, see_1, e, map_neg]
  simp [eps, ray]

/-- The second derivative across, in two directions. -/
theorem second_see (hW : IsOpen W) (hΦ : ∀ w ∈ W, ContDiffAt ℝ 2 Φ w) {p : Coord 4} (hp : see p ∈ W) (i j : Fin 4) :
    pd i (pd j fun q => Φ (see q)) p = fderiv ℝ (fun w => fderiv ℝ Φ w (see (Pi.single j 1))) (see p) (see (Pi.single i 1)) := by
  rw [coordPartial_congr_of_isOpen (hW.preimage see.continuous) (h := fun q => (fun w => fderiv ℝ Φ w (see (Pi.single j 1))) (see q)) (fun q hq => pd_see ((hΦ _ hq).differentiableAt (by norm_num)) j) hp i]
  exact pd_see ((((hΦ _ hp).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)) i

/-- **The one equation that is left of Einstein's ten.** -/
theorem ricci_beam (hW : IsOpen W) (hΦ : ∀ w ∈ W, ContDiffAt ℝ 2 Φ w) {p : Coord 4} (hp : see p ∈ W) (c j : Fin 4) :
    ricci (beam Φ) c j p = -(1 / 2) * (fderiv ℝ (fun w => fderiv ℝ Φ w (0, 1)) (see p) (0, 1) + fderiv ℝ (fun w => fderiv ℝ Φ w (0, Complex.I)) (see p) (0, Complex.I)) * (ray c * ray j) := by
  rw [beam, ricci_const (hW.preimage see.continuous) eps_sq (smooth_see hΦ) ray_null (along_zero hΦ) hp c j]
  congr 2
  have e : ((-1, 0) : ℝ × ℂ) = -(1, 0) := by simp
  have e1 : pd 1 (pd 1 fun q => Φ (see q)) p = pd 0 (pd 0 fun q => Φ (see q)) p := by
    rw [second_see hW hΦ hp, second_see hW hΦ hp, see_0, see_1, e]
    have : (fun w => fderiv ℝ Φ w (-(1, 0))) = fun w => -fderiv ℝ Φ w (1, 0) := funext fun w => map_neg _ _
    rw [this, fderiv_fun_neg]; exact (congrArg Neg.neg (map_neg _ _)).trans (neg_neg _)
  simp only [Fin.sum_univ_four, e1]
  rw [second_see hW hΦ hp 2 2, second_see hW hΦ hp 3 3, see_2, see_3]
  simp only [eps, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **Empty space exactly where the force is holomorphic.** -/
theorem empty_iff_holomorphic (hW : IsOpen W) (hΦ : ∀ w ∈ W, ContDiffAt ℝ 2 Φ w) {p : Coord 4} (hp : see p ∈ W) :
    (∀ c j, ricci (beam Φ) c j p = 0) ↔ DifferentiableAt ℂ (fun ζ => force Φ ((see p).1, ζ)) (see p).2 := by
  set u := (see p).1
  set ζ := (see p).2
  have hw : see p = (u, ζ) := rfl
  have hA : ∀ d : ℝ × ℂ, DifferentiableAt ℝ (fun w => fderiv ℝ Φ w d) (u, ζ) := fun d => (((hΦ _ hp).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)
  have hi : HasFDerivAt (fun ζ : ℂ => (u, ζ)) (ContinuousLinearMap.inr ℝ ℝ ℂ) ζ := hasFDerivAt_prodMk_right u ζ
  have hc : ∀ d : ℝ × ℂ, HasFDerivAt (fun ζ : ℂ => ((fderiv ℝ Φ (u, ζ) d : ℝ) : ℂ)) (Complex.ofRealCLM.comp ((fderiv ℝ (fun w => fderiv ℝ Φ w d) (u, ζ)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))) ζ := fun d =>
    Complex.ofRealCLM.hasFDerivAt.comp ζ ((hA d).hasFDerivAt.comp ζ hi)
  have hf : HasFDerivAt (fun ζ => force Φ (u, ζ)) (Complex.ofRealCLM.comp ((fderiv ℝ (fun w => fderiv ℝ Φ w (0, 1)) (u, ζ)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) -
      Complex.I • Complex.ofRealCLM.comp ((fderiv ℝ (fun w => fderiv ℝ Φ w (0, Complex.I)) (u, ζ)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))) ζ := (hc (0, 1)).sub ((hc (0, Complex.I)).const_mul Complex.I)
  have hsym : fderiv ℝ (fun w => fderiv ℝ Φ w (0, 1)) (u, ζ) (0, Complex.I) = fderiv ℝ (fun w => fderiv ℝ Φ w (0, Complex.I)) (u, ζ) (0, 1) := by
    have h1 := coordPartial_comm (smooth_see hΦ p hp) 3 2
    rwa [second_see hW hΦ hp, second_see hW hΦ hp, see_2, see_3] at h1
  rw [differentiableAt_complex_iff_differentiableAt_real, and_iff_right hf.differentiableAt, hf.fderiv]
  simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, Complex.ofRealCLM_apply, smul_eq_mul, hsym]
  set A := fderiv ℝ (fun w => fderiv ℝ Φ w (0, 1)) (u, ζ) (0, 1)
  set B := fderiv ℝ (fun w => fderiv ℝ Φ w (0, Complex.I)) (u, ζ) (0, Complex.I)
  set C := fderiv ℝ (fun w => fderiv ℝ Φ w (0, Complex.I)) (u, ζ) (0, 1)
  have key : (∀ c j, ricci (beam Φ) c j p = 0) ↔ A + B = 0 := by
    constructor
    · intro h
      have h0 := h 0 0
      rw [ricci_beam hW hΦ hp] at h0
      have h1 : -(1 / 2) * (A + B) * (ray 0 * ray 0) = 0 := h0
      simp [ray] at h1
      exact h1
    · intro h c j
      rw [ricci_beam hW hΦ hp]
      have h1 : -(1 / 2) * (A + B) * (ray c * ray j) = 0 := by rw [h]; ring
      exact h1
  rw [key, Complex.ext_iff]
  simp
  constructor
  · intro h; linarith
  · intro h; linarith

/-! ## 3. What the field does to who falls in it -/

theorem beam_symm (q : Coord 4) : (beam Φ q).IsSymm := by
  ext i j
  simp only [beam, ksMetric, pert, Matrix.transpose_apply, Matrix.of_apply]
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]; ring

theorem regular_beam {q : Coord 4} (h : DifferentiableAt ℝ Φ (see q)) : RegularAt (beam Φ) q :=
  ⟨beam_symm, det_ks_ne_zero eps_sq ray_null, fun _ _ => ((h.comp q see.differentiableAt).mul_const _ |>.mul_const _).const_add _⟩

/-- How fast one goes against the light: `dt − dz`. -/
def against (v : Coord 4) : ℝ := v 0 - v 1

theorem quad_beam (q v : Coord 4) : quad (beam Φ) q v = (∑ a, eps a * v a ^ 2) + Φ (see q) * against v ^ 2 := by
  simp [quad, beam, ksMetric, pert, dotProduct, Matrix.mulVec, Fin.sum_univ_four, eps, ray, against]
  ring

theorem mom_beam (γ : ℝ → Coord 4) (t : ℝ) (l : Fin 4) : mom (beam Φ) γ t l = eps l * vel γ t l + Φ (see (γ t)) * ray l * against (vel γ t) := by
  simp only [mom, beam, ksMetric, pert, dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_four, against]
  fin_cases l <;> simp [eps, ray] <;> ring

theorem grad_beam {q : Coord 4} (h : DifferentiableAt ℝ Φ (see q)) (v : Coord 4) (l : Fin 4) : pd l (fun q => quad (beam Φ) q v) q = fderiv ℝ Φ (see q) (see (Pi.single l 1)) * against v ^ 2 := by
  have e : (fun q => quad (beam Φ) q v) = fun q => (∑ a, eps a * v a ^ 2) + Φ (see q) * against v ^ 2 := funext fun q => quad_beam q v
  have hd : DifferentiableAt ℝ (fun q => Φ (see q)) q := h.comp q see.differentiableAt
  rw [e, coordPartial_add (differentiableAt_const _) (hd.mul_const _), coordPartial_const, coordPartial_mul_const, pd_see h, zero_add]

section fall
variable {γ : ℝ → Coord 4} {t : ℝ}

theorem fall_iff (h : DifferentiableAt ℝ Φ (see (γ t))) (hγ : TwiceDiffAt γ t) :
    IsGeodesicAt (beam Φ) γ t ↔ ∀ l, HasDerivAt (fun s => eps l * vel γ s l + Φ (see (γ s)) * ray l * against (vel γ s)) (1 / 2 * (fderiv ℝ Φ (see (γ t)) (see (Pi.single l 1)) * against (vel γ t) ^ 2)) t := by
  rw [isGeodesicAt_iff_momentum (regular_beam h) hγ]
  refine forall_congr' fun l => ?_
  rw [grad_beam h]
  have : (fun u => mom (beam Φ) γ u l) = fun s => eps l * vel γ s l + Φ (see (γ s)) * ray l * against (vel γ s) := funext fun s => mom_beam γ s l
  rw [this]

/-- **In free fall the speed against the light never changes.** -/
theorem clock_constant (h : DifferentiableAt ℝ Φ (see (γ t))) (hγ : TwiceDiffAt γ t) (hg : IsGeodesicAt (beam Φ) γ t) : HasDerivAt (fun s => against (vel γ s)) 0 t := by
  have h1 := (fall_iff h hγ).1 hg
  have h2 := ((h1 0).add (h1 1)).neg
  have e : ((-1, 0) : ℝ × ℂ) = -(1, 0) := by simp
  rw [see_0, see_1, e, map_neg] at h2
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv (by ring)
  simp [eps, ray, against]; ring

/-- **The push**: in free fall the acceleration across is half the force times the square of the speed against the light. -/
theorem push (h : DifferentiableAt ℝ Φ (see (γ t))) (hγ : TwiceDiffAt γ t) (hg : IsGeodesicAt (beam Φ) γ t) :
    (acc γ t 2 : ℂ) - Complex.I * (acc γ t 3 : ℂ) = 1 / 2 * force Φ (see (γ t)) * ((against (vel γ t) ^ 2 : ℝ) : ℂ) := by
  have h1 := (fall_iff h hγ).1 hg
  have h2 := h1 2
  have h3 := h1 3
  have e2 : (fun s => eps 2 * vel γ s 2 + Φ (see (γ s)) * ray 2 * against (vel γ s)) = fun s => vel γ s 2 := funext fun s => by simp [eps, ray]
  have e3 : (fun s => eps 3 * vel γ s 3 + Φ (see (γ s)) * ray 3 * against (vel γ s)) = fun s => vel γ s 3 := funext fun s => by simp [eps, ray]
  rw [e2, see_2] at h2
  rw [e3, see_3] at h3
  have a2 : acc γ t 2 = _ := h2.deriv
  have a3 : acc γ t 3 = _ := h3.deriv
  rw [a2, a3, force]; push_cast; ring

/-- **Who goes with the light feels nothing; all others feel the force.** -/
theorem push_zero_iff (h : DifferentiableAt ℝ Φ (see (γ t))) (hγ : TwiceDiffAt γ t) (hg : IsGeodesicAt (beam Φ) γ t) :
    (acc γ t 2 = 0 ∧ acc γ t 3 = 0) ↔ against (vel γ t) = 0 ∨ force Φ (see (γ t)) = 0 := by
  have h1 := push h hγ hg
  have h2 : ((acc γ t 2 : ℂ) - Complex.I * (acc γ t 3 : ℂ) = 0) ↔ acc γ t 2 = 0 ∧ acc γ t 3 = 0 := by rw [Complex.ext_iff]; simp
  rw [← h2, h1]
  simp [or_comm]

end fall

/-- The line of one who goes with the light: it passes at `u` and keeps the place `b` across. -/
def companion (u : ℝ) (b : ℂ) (t : ℝ) : Coord 4 := ![t + u, t, b.re, b.im]

theorem see_companion (u : ℝ) (b : ℂ) (t : ℝ) : see (companion u b t) = (u, b) := by
  rw [see_apply]; simp [companion]

theorem vel_companion (u : ℝ) (b : ℂ) (t : ℝ) : vel (companion u b) t = ![1, 1, 0, 0] := by
  funext i
  have h : HasDerivAt (fun s : ℝ => s + u) 1 t := (hasDerivAt_id t).add_const u
  fin_cases i
  · exact h.deriv
  · exact (hasDerivAt_id t).deriv
  · exact (hasDerivAt_const t b.re).deriv
  · exact (hasDerivAt_const t b.im).deriv

theorem twice_companion (u : ℝ) (b : ℂ) (t : ℝ) : TwiceDiffAt (companion u b) t := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · fin_cases i
    · exact differentiableAt_id.add_const u
    · exact differentiableAt_id
    · exact differentiableAt_const _
    · exact differentiableAt_const _
  · simp only [vel_companion]; exact differentiableAt_const _

/-- **Who goes with the light falls freely and keeps its place for ever**, whatever the field. -/
theorem companion_falls {u : ℝ} {b : ℂ} (h : DifferentiableAt ℝ Φ (u, b)) : IsGeodesic (beam Φ) (companion u b) := fun t => by
  have h' : DifferentiableAt ℝ Φ (see (companion u b t)) := by rwa [see_companion]
  refine (fall_iff h' (twice_companion u b t)).2 fun l => ?_
  have z : against (![1, 1, 0, 0] : Coord 4) = 0 := by simp [against]
  simp only [see_companion, vel_companion, z]
  have e : 1 / 2 * (fderiv ℝ Φ (u, b) (see (Pi.single l 1)) * (0 : ℝ) ^ 2) = 0 := by ring
  rw [e]
  exact hasDerivAt_const t _

end field

/-! ## 4. Any number of bodies -/

/-- The rate of `log |ζ|` in the direction `d` is the real part of `d/ζ`. -/
theorem log_fderiv {z : ℂ} (hz : z ≠ 0) : DifferentiableAt ℝ (fun ζ : ℂ => Real.log ‖ζ‖) z ∧ ∀ d, fderiv ℝ (fun ζ : ℂ => Real.log ‖ζ‖) z d = (d / z).re := by
  have h1 : HasDerivAt (fun ζ : ℂ => Complex.log (ζ / z)) z⁻¹ z := by
    have h2 : HasDerivAt (fun ζ : ℂ => ζ / z) (1 / z) z := (hasDerivAt_id z).div_const z
    have h3 := h2.clog (by rw [div_self hz]; exact Complex.one_mem_slitPlane)
    rwa [div_self hz, div_one, one_div] at h3
  have h2 : HasFDerivAt (fun ζ : ℂ => (Complex.log (ζ / z)).re + Real.log ‖z‖) (Complex.reCLM.comp ((ContinuousLinearMap.toSpanSingleton ℂ z⁻¹).restrictScalars ℝ)) z :=
    (Complex.reCLM.hasFDerivAt.comp z (h1.hasFDerivAt.restrictScalars ℝ)).add_const _
  have h3 : (fun ζ : ℂ => Real.log ‖ζ‖) =ᶠ[𝓝 z] fun ζ : ℂ => (Complex.log (ζ / z)).re + Real.log ‖z‖ := by
    filter_upwards [isOpen_ne.mem_nhds hz] with ζ hζ
    rw [Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.2 hζ) (norm_ne_zero_iff.2 hz)]; ring
  have h4 := h2.congr_of_eventuallyEq h3
  refine ⟨h4.differentiableAt, fun d => ?_⟩
  rw [h4.fderiv]
  simp [div_eq_mul_inv]

section bodies
variable {ι : Type*} (s : Finset ι) (μ : ι → ℝ → ℝ) (a : ι → ℂ)

/-- The field of the bodies `s`: body `j` at the place `a j` across, with the energy `μ j u` for each unit of length. -/
def bodies (w : ℝ × ℂ) : ℝ := ∑ j ∈ s, -8 * μ j w.1 * Real.log ‖w.2 - a j‖

/-- Everywhere off the bodies. -/
def off : Set (ℝ × ℂ) := {w | ∀ j ∈ s, w.2 ≠ a j}

theorem isOpen_off : IsOpen (off s a) := by
  have e : off s a = ⋂ j ∈ s, {w : ℝ × ℂ | w.2 ≠ a j} := by ext w; simp [off]
  rw [e]
  exact isOpen_biInter_finset fun j _ => isOpen_ne_fun continuous_snd continuous_const

variable {s μ a}

theorem smooth_bodies (hμ : ∀ j ∈ s, ContDiff ℝ 2 (μ j)) : ∀ w ∈ off s a, ContDiffAt ℝ 2 (bodies s μ a) w := fun w hw =>
  ContDiffAt.sum fun j hj => by
    have h0 : w.2 - a j ≠ 0 := sub_ne_zero.2 (hw j hj)
    have h1 : ContDiffAt ℝ 2 (fun w : ℝ × ℂ => ‖w.2 - a j‖) w := (contDiffAt_norm ℝ h0).comp w (contDiffAt_snd.sub contDiffAt_const)
    exact (contDiffAt_const.mul ((hμ j hj).contDiffAt.comp w contDiffAt_fst)).mul (h1.log (norm_ne_zero_iff.2 h0))

/-- **The force of the bodies is the sum of one pole for each.** -/
theorem bodies_force (hμ : ∀ j ∈ s, ContDiff ℝ 2 (μ j)) {w : ℝ × ℂ} (hw : w ∈ off s a) : force (bodies s μ a) w = -8 * ∑ j ∈ s, (μ j w.1 : ℂ) / (w.2 - a j) := by
  have h : ∀ d : ℂ, fderiv ℝ (bodies s μ a) w (0, d) = ∑ j ∈ s, -8 * μ j w.1 * (d / (w.2 - a j)).re := fun d => by
    have hj : ∀ j ∈ s, HasFDerivAt (fun w : ℝ × ℂ => -8 * μ j w.1 * Real.log ‖w.2 - a j‖)
        ((-8 * μ j w.1) • (fderiv ℝ (fun ζ : ℂ => Real.log ‖ζ‖) (w.2 - a j)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ) + Real.log ‖w.2 - a j‖ • ((-8 : ℝ) • (fderiv ℝ (μ j) w.1).comp (ContinuousLinearMap.fst ℝ ℝ ℂ))) w := fun j hj => by
      have h1 : HasFDerivAt (fun w : ℝ × ℂ => μ j w.1) ((fderiv ℝ (μ j) w.1).comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) w := (((hμ j hj).differentiable (by norm_num)) w.1).hasFDerivAt.comp w hasFDerivAt_fst
      have h2 : HasFDerivAt (fun w : ℝ × ℂ => w.2 - a j) (ContinuousLinearMap.snd ℝ ℝ ℂ) w := hasFDerivAt_snd.sub_const _
      have h3 : HasFDerivAt (fun w : ℝ × ℂ => Real.log ‖w.2 - a j‖) ((fderiv ℝ (fun ζ : ℂ => Real.log ‖ζ‖) (w.2 - a j)).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) w :=
        HasFDerivAt.comp (g := fun ζ : ℂ => Real.log ‖ζ‖) w (log_fderiv (sub_ne_zero.2 (hw j hj))).1.hasFDerivAt h2
      exact (h1.const_mul (-8)).mul h3
    have h3 := HasFDerivAt.fun_sum hj
    have e : bodies s μ a = fun w => ∑ j ∈ s, -8 * μ j w.1 * Real.log ‖w.2 - a j‖ := rfl
    rw [e, h3.fderiv, _root_.sum_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [(log_fderiv (sub_ne_zero.2 (hw j hj))).2]
  rw [force, h, h, Finset.mul_sum]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ∀ z : ℂ, ((1 / z).re : ℂ) - Complex.I * ((Complex.I / z).re : ℂ) = 1 / z := fun z => by
    have : (Complex.I / z).re = -(1 / z).im := by rw [div_eq_mul_inv, one_div]; simp
    rw [this, Complex.ext_iff]; simp
  linear_combination (-8 * (μ j w.1 : ℂ)) * e (w.2 - a j)

/-- **Any number of bodies side by side with the light: empty space everywhere off them**, in Einstein's exact equations. -/
theorem bodies_empty (hμ : ∀ j ∈ s, ContDiff ℝ 2 (μ j)) : IsVacuum (beam (bodies s μ a)) (see ⁻¹' off s a) := fun p hp => by
  refine (empty_iff_holomorphic (isOpen_off s a) (smooth_bodies hμ) hp).2 ?_
  have e : (fun ζ => force (bodies s μ a) ((see p).1, ζ)) =ᶠ[𝓝 (see p).2] fun ζ => -8 * ∑ j ∈ s, (μ j (see p).1 : ℂ) / (ζ - a j) := by
    have ho : IsOpen {ζ : ℂ | ((see p).1, ζ) ∈ off s a} := (isOpen_off s a).preimage (Continuous.prodMk_right _)
    filter_upwards [ho.mem_nhds hp] with ζ hζ using bodies_force hμ hζ
  refine DifferentiableAt.congr_of_eventuallyEq ?_ e
  have hd : ∀ j, DifferentiableAt ℂ (fun ζ : ℂ => ζ - a j) (see p).2 := fun j => by fun_prop
  exact (DifferentiableAt.fun_sum fun j hj => (differentiableAt_const _).fun_div (hd j) (sub_ne_zero.2 (hp j hj))).const_mul _

/-- **None of them pulls another**: each falls freely in the field of all the others while it keeps its place beside them, for ever. -/
theorem side_by_side [DecidableEq ι] (hμ : ∀ j ∈ s, ContDiff ℝ 2 (μ j)) (ha : Set.InjOn a s) {i : ι} (hi : i ∈ s) (u : ℝ) : IsGeodesic (beam (bodies (s.erase i) μ a)) (companion u (a i)) :=
  companion_falls ((smooth_bodies (s := s.erase i) (a := a) (fun j hj => hμ j (Finset.mem_of_mem_erase hj)) (u, a i) fun j hj h => (Finset.ne_of_mem_erase hj) (ha (Finset.mem_of_mem_erase hj) hi h.symm)).differentiableAt (by norm_num))

end bodies

end RH.ShrinkingPair.SideBySide

end

#print axioms RH.ShrinkingPair.SideBySide.ricci_const
#print axioms RH.ShrinkingPair.SideBySide.empty_iff_holomorphic
#print axioms RH.ShrinkingPair.SideBySide.push
#print axioms RH.ShrinkingPair.SideBySide.push_zero_iff
#print axioms RH.ShrinkingPair.SideBySide.clock_constant
#print axioms RH.ShrinkingPair.SideBySide.bodies_force
#print axioms RH.ShrinkingPair.SideBySide.bodies_empty
#print axioms RH.ShrinkingPair.SideBySide.side_by_side
