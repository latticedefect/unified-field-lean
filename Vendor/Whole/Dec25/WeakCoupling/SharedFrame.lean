import Vendor.Whole.Dec25.WeakCoupling.DropSquare

/-!
# Many links turned together, in colour frames taken from what is seen

Tom, 2026-12-25: "Do the many-link move", "every site has own color frame but could compress a section to one color", "look at it like miller planes on a node".

On the full four-dimensional SU(2) lattice, turn all links of one direction `d` at once, each by its own colour vector `p z`. The vectors may depend on everything that is seen after the step
(`m`), so the colour frames of the sites may be taken from there, in any way.

* **`quad_form`**, `edgeCost`: the cost of the move is a sum over the plaquettes, and a plaquette with two turned links pays only for the mismatch `δ` of the two colours, one of them carried
  over the link that joins them: `c₀(P)|δ|² + 2 P·(p × q)`. **`edgeCost_aligned`**: neighbours in one frame cost nothing, whatever the field is. `edgeCost_le`: at most `|δ|² + 2|δ||p|`.
* **`many_links`**: for any current `X` with derivatives `X'`, `(E ∑ p · X')² ≤ β · E[cost] · E[Var(X | m)]`: what the step removes is at least the square of the turned current over the
  coupling times the cost.

`SharedColumn` is the case where the frames agree exactly. Computed, not proved: for a cube of links with the colour carried from the corner plane by plane, by the number `s₁ + s₂ + s₃` of the
plane, each site taking the mean of its neighbours on the plane before it, the mismatch stops growing with the distance (0.20, 0.048, 0.006 at `β = 8, 32, 256`), while with frames carried along
one axis it grows; the cost for each link of a `6³` cube is 1.16, 1.04, 1.00 at these couplings against 6 for a link alone and 1 for frames that agree.

What is not here: a bound on that mismatch, and a lower bound on the turned current for a section larger than a column.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SharedLink

open MeasureTheory ProbabilityTheory StatementsV3 YMCentre.Toy2D RH.ScaleSplit Filter Topology Finset

/-! ### Colours as vectors -/

/-- The three colour components. -/
def cv : Fin 3 → SUN 2 → ℝ := ![c1, c2, c3]

/-- The three colour units. -/
def unit : Fin 3 → SUN 2 := ![su2 0 1 0 0 (by norm_num), su2 0 0 1 0 (by norm_num), su2 0 0 0 1 (by norm_num)]

/-- A colour vector carried along a link `D`, from its end to its start. -/
def ad (D : SUN 2) (w : Fin 3 → ℝ) (j : Fin 3) : ℝ := ∑ a, w a * cv j (D * unit a * D⁻¹)

lemma continuous_cv (i : Fin 3) : Continuous (cv i) := by fin_cases i; exacts [continuous_c1, continuous_c2, continuous_c3]

/-- The coordinates used in every identity below. -/
macro "colours" : tactic => `(tactic| simp only [ad, cv, unit, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
  Matrix.tail_cons, c0_mul, c1_mul, c2_mul, c3_mul, c0_inv, c1_inv, c2_inv, c3_inv, c0_su2, c1_su2, c2_su2, c3_su2])

lemma cv_conj (D M : SUN 2) (w : Fin 3 → ℝ) : ∑ i, w i * cv i (D⁻¹ * M * D) = ∑ j, ad D w j * cv j M := by colours; ring

lemma cv_left (D P : SUN 2) (w : Fin 3 → ℝ) (i : Fin 3) : ∑ a, w a * cv i (D * unit a * D⁻¹ * P) = ∑ j, ad D w j * cv i (unit j * P) := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> colours <;> ring

lemma cv_self (B : SUN 2) (w : Fin 3 → ℝ) : ∑ i, ∑ a, w i * w a * cv i (B * unit a) = c0 B * ∑ i, w i ^ 2 := by colours; ring

lemma ad_norm (D : SUN 2) (w : Fin 3 → ℝ) : ∑ j, ad D w j ^ 2 = ∑ a, w a ^ 2 := by
  have h := sum_sq D
  colours
  linear_combination ((w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * (c0 D ^ 2 + c1 D ^ 2 + c2 D ^ 2 + c3 D ^ 2 + 1)) * h

/-- The energy that one plaquette `P` costs when the link at its reading point turns by `p` and the opposite link by `w`, `D` the link that joins them. -/
def edgeCost (P D : SUN 2) (p w : Fin 3 → ℝ) : ℝ :=
  c0 P * ∑ i, (p i - ad D w i) ^ 2 + 2 * (c1 P * (p 1 * ad D w 2 - p 2 * ad D w 1) + c2 P * (p 2 * ad D w 0 - p 0 * ad D w 2) + c3 P * (p 0 * ad D w 1 - p 1 * ad D w 0))

/-- **Neighbours in one frame cost nothing.** -/
theorem edgeCost_aligned (P D : SUN 2) (p w : Fin 3 → ℝ) (h : ∀ i, p i = ad D w i) : edgeCost P D p w = 0 := by
  simp only [edgeCost, Fin.sum_univ_three, h]; ring

/-- What the plaquette costs, collected from its two links. -/
lemma edgeCost_eq (P D : SUN 2) (p w : Fin 3 → ℝ) :
    (∑ i, ∑ a, p i * p a * cv i (P * unit a) - ∑ i, p i * ∑ a, w a * cv i (D * unit a * D⁻¹ * P)) +
      (∑ i, ∑ a, w i * w a * cv i (D⁻¹ * P⁻¹ * D * unit a) - ∑ a, p a * ∑ i, w i * cv i (D⁻¹ * unit a * D * (D⁻¹ * P⁻¹ * D))) = edgeCost P D p w := by
  have e1 : ∀ a, ∑ i, w i * cv i (D⁻¹ * unit a * D * (D⁻¹ * P⁻¹ * D)) = ∑ j, ad D w j * cv j (unit a * P⁻¹) := fun a => by
    rw [← cv_conj]; refine sum_congr rfl fun i _ => ?_; congr 2; group
  have e2 : c0 (D⁻¹ * P⁻¹ * D) = c0 P := by
    have h := sum_sq D
    simp only [c0_mul, c1_mul, c2_mul, c3_mul, c0_inv, c1_inv, c2_inv, c3_inv]
    linear_combination c0 P * h
  simp only [cv_self, e1, cv_left, e2]
  rw [← ad_norm D w, edgeCost]
  generalize ad D w = q
  colours; ring

/-- **The mismatch of the two frames bounds the cost**: `|δ|² + 2|δ||w|`, `δ` the difference of the two colours at one place. -/
theorem edgeCost_le (P D : SUN 2) (p w : Fin 3 → ℝ) :
    edgeCost P D p w ≤ ∑ i, (p i - ad D w i) ^ 2 + 2 * √((∑ i, (p i - ad D w i) ^ 2) * ∑ i, w i ^ 2) := by
  rw [← ad_norm D w, edgeCost]
  generalize ad D w = q
  have hP := sum_sq P
  have hc := c0_le_one P
  set t := c1 P * (p 1 * q 2 - p 2 * q 1) + c2 P * (p 2 * q 0 - p 0 * q 2) + c3 P * (p 0 * q 1 - p 1 * q 0) with ht
  have h1 : |t| ≤ √((∑ i, (p i - q i) ^ 2) * ∑ i, q i ^ 2) := by
    refine Real.abs_le_sqrt ?_
    simp only [Fin.sum_univ_three]
    set a := p 0 - q 0
    set b := p 1 - q 1
    set c := p 2 - q 2
    have e : t = c1 P * (b * q 2 - c * q 1) + c2 P * (c * q 0 - a * q 2) + c3 P * (a * q 1 - b * q 0) := by simp only [ht, a, b, c]; ring
    set u := b * q 2 - c * q 1
    set v := c * q 0 - a * q 2
    set z := a * q 1 - b * q 0
    have k1 : t ^ 2 ≤ (c1 P ^ 2 + c2 P ^ 2 + c3 P ^ 2) * (u ^ 2 + v ^ 2 + z ^ 2) := by
      rw [e]; nlinarith [sq_nonneg (c1 P * v - c2 P * u), sq_nonneg (c1 P * z - c3 P * u), sq_nonneg (c2 P * z - c3 P * v)]
    have k2 : u ^ 2 + v ^ 2 + z ^ 2 ≤ (a ^ 2 + b ^ 2 + c ^ 2) * (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2) := by
      simp only [u, v, z]; nlinarith [sq_nonneg (a * q 0 + b * q 1 + c * q 2)]
    have k3 : c1 P ^ 2 + c2 P ^ 2 + c3 P ^ 2 ≤ 1 := by nlinarith [sq_nonneg (c0 P)]
    nlinarith [mul_le_mul_of_nonneg_right k3 (show 0 ≤ u ^ 2 + v ^ 2 + z ^ 2 by positivity)]
  have h2 : 0 ≤ ∑ i, (p i - q i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right hc h2, le_abs_self t]

/-! ### The links of one direction, and their plaquettes -/

section Lattice

variable {L : ℕ} [NeZero L] {β : ℝ} {d σ : Fin 4} {m : MeasurableSpace (LatticeConfig 2 L)}

open YMCentre.StrongCoupling (updateLink staple forwardStaple backwardStaple shiftBack shiftBack_ne_self otherDir otherDir_ne latticeShift_shiftBack shiftBack_latticeShift)
open YMIRBasin.ConcreteLink (latticeShift_ne_self)

/-- The plaquette ahead of the link `(z, d)` in the `k`-th other direction, read at the end of the link. -/
def pf (d : Fin 4) (z : LatticeSite L) (k : Fin 3) (U : LatticeConfig 2 L) : SUN 2 := forwardStaple U z d (otherDir d k) * U z d
/-- The plaquette behind it. -/
def pb (d : Fin 4) (z : LatticeSite L) (k : Fin 3) (U : LatticeConfig 2 L) : SUN 2 := backwardStaple U z d (otherDir d k) * U z d
/-- The link that joins the end of `(z, d)` to the end of its neighbour. -/
def join (d : Fin 4) (z : LatticeSite L) (k : Fin 3) (U : LatticeConfig 2 L) : SUN 2 := U (latticeShift z d) (otherDir d k)

lemma pb_shift (z : LatticeSite L) (k : Fin 3) (U : LatticeConfig 2 L) :
    pb d (latticeShift z (otherDir d k)) k U = (join d z k U)⁻¹ * (pf d z k U)⁻¹ * join d z k U := by
  unfold pb pf join backwardStaple forwardStaple
  rw [shiftBack_latticeShift]; group

lemma En_eq (z : LatticeSite L) (i : Fin 3) (U : LatticeConfig 2 L) : En z d σ (axis i) U = ∑ k, (cv i (pf d z k U) + cv i (pb d z k U)) := by
  have h : ∀ f : SUN 2 → ℝ, lf f wS (read8 z d σ U) = ∑ k, (f (pf d z k U) + f (pb d z k U)) := fun f => by
    have := lf_wS f U z d σ (U z d)
    refine this.trans ?_
    simp only [staple, Fin.sum_univ_six, Fin.sum_univ_three, pf, pb]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  fin_cases i <;> simp [En, axis, ax1, ax2, ax3, h, cv]

lemma deriv_mid (i a : Fin 3) (M N : SUN 2) : HasDerivAt (fun s => cv i (M * rot (axis a) s * N)) (cv i (M * unit a * N)) 0 := by
  refine (hasDerivAt_cs (cv i (M * N)) (cv i (M * unit a * N))).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  fin_cases i <;> fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, axis, ax1, ax2, ax3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, c0_rot, c1_rot, c2_rot, c3_rot, cv, unit, c0_mul, c1_mul, c2_mul, c3_mul, c0_su2, c1_su2, c2_su2, c3_su2] <;> ring

lemma deriv_mid_inv (i a : Fin 3) (M N : SUN 2) : HasDerivAt (fun s => cv i (M * (rot (axis a) s)⁻¹ * N)) (-cv i (M * unit a * N)) 0 := by
  refine (hasDerivAt_cs (cv i (M * N)) (-cv i (M * unit a * N))).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  fin_cases i <;> fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, axis, ax1, ax2, ax3, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, c0_rot, c1_rot, c2_rot, c3_rot, cv, unit, c0_mul, c1_mul, c2_mul, c3_mul, c0_inv, c1_inv, c2_inv, c3_inv,
    c0_su2, c1_su2, c2_su2, c3_su2] <;> ring

/-- How a plaquette ahead changes when the link `(z', d)` turns: it holds the link `(z, d)` and, backwards, its neighbour. -/
lemma pf_turn (hL : 2 ≤ L) (z z' : LatticeSite L) (k i a : Fin 3) (U : LatticeConfig 2 L) :
    HasDerivAt (fun s => cv i (pf d z k (turnR z' d (axis a) s U)))
      ((if z' = z then cv i (pf d z k U * unit a) else 0) -
        if z' = latticeShift z (otherDir d k) then cv i (join d z k U * unit a * (join d z k U)⁻¹ * pf d z k U) else 0) 0 := by
  have hk : otherDir d k ≠ d := otherDir_ne d k
  have hn : latticeShift z (otherDir d k) ≠ z := latticeShift_ne_self hL z _
  by_cases h1 : z' = z
  · subst h1
    rw [if_pos rfl, if_neg hn.symm, sub_zero]
    refine (by simpa using deriv_mid i a (pf d z' k U) 1 : HasDerivAt (fun s => cv i (pf d z' k U * rot (axis a) s)) _ 0).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    simp only [pf, turnR]
    rw [forward_update hL U z' hk, updateLink_same]; congr 1; group
  · by_cases h2 : z' = latticeShift z (otherDir d k)
    · rw [if_neg h1, if_pos h2, zero_sub]
      refine (by simpa using deriv_mid_inv i a (join d z k U) ((join d z k U)⁻¹ * pf d z k U) :
        HasDerivAt (fun s => cv i (join d z k U * (rot (axis a) s)⁻¹ * ((join d z k U)⁻¹ * pf d z k U))) _ 0).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_) |>.congr_deriv ?_
      · simp only [pf, turnR, forwardStaple, join]
        rw [updateLink_of_ne U _ (fun hc => hk hc.2), updateLink_of_ne U _ (fun hc => hk hc.2), updateLink_of_ne U _ (fun hc => h1 hc.1.symm), h2, updateLink_same]
        congr 1; group
      · simp only [mul_assoc]
    · rw [if_neg h1, if_neg h2, sub_zero]
      refine (hasDerivAt_const (0 : ℝ) (cv i (pf d z k U))).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp only [pf, turnR, forwardStaple]
      rw [updateLink_of_ne U _ (fun hc => hk hc.2), updateLink_of_ne U _ (fun hc => hk hc.2), updateLink_of_ne U _ (fun hc => h1 hc.1.symm),
        updateLink_of_ne U _ (fun hc => h2 hc.1.symm)]

lemma pb_turn (hL : 2 ≤ L) (z z' : LatticeSite L) (k i a : Fin 3) (U : LatticeConfig 2 L) :
    HasDerivAt (fun s => cv i (pb d z k (turnR z' d (axis a) s U)))
      ((if z' = z then cv i (pb d z k U * unit a) else 0) -
        if z' = shiftBack z (otherDir d k) then cv i ((join d (shiftBack z (otherDir d k)) k U)⁻¹ * unit a * join d (shiftBack z (otherDir d k)) k U * pb d z k U) else 0) 0 := by
  have hk : otherDir d k ≠ d := otherDir_ne d k
  have hn : shiftBack z (otherDir d k) ≠ z := shiftBack_ne_self hL z _
  by_cases h1 : z' = z
  · subst h1
    rw [if_pos rfl, if_neg hn.symm, sub_zero]
    refine (by simpa using deriv_mid i a (pb d z' k U) 1 : HasDerivAt (fun s => cv i (pb d z' k U * rot (axis a) s)) _ 0).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    simp only [pb, turnR]
    rw [backward_update hL U z' hk, updateLink_same]; congr 1; group
  · by_cases h2 : z' = shiftBack z (otherDir d k)
    · rw [if_neg h1, if_pos h2, zero_sub]
      set D := join d (shiftBack z (otherDir d k)) k U with hD
      refine (by simpa using deriv_mid_inv i a D⁻¹ (D * pb d z k U) :
        HasDerivAt (fun s => cv i (D⁻¹ * (rot (axis a) s)⁻¹ * (D * pb d z k U))) _ 0).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_) |>.congr_deriv ?_
      · simp only [pb, turnR, backwardStaple, hD, join]
        rw [updateLink_of_ne U _ (fun hc => hk hc.2), updateLink_of_ne U _ (fun hc => hk hc.2), updateLink_of_ne U _ (fun hc => h1 hc.1.symm), h2, updateLink_same]
        congr 1; group
      · simp only [mul_assoc]
    · rw [if_neg h1, if_neg h2, sub_zero]
      refine (hasDerivAt_const (0 : ℝ) (cv i (pb d z k U))).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp only [pb, turnR, backwardStaple]
      rw [updateLink_of_ne U _ (fun hc => hk hc.2), updateLink_of_ne U _ (fun hc => hk hc.2), updateLink_of_ne U _ (fun hc => h1 hc.1.symm),
        updateLink_of_ne U _ (fun hc => h2 hc.1.symm)]

/-! ### The cost of turning a whole field of links -/

/-- The derivative of the energy's component `i` at the link `(z, d)` when the link `(z', d)` turns about the axis `a`. -/
def dEn (d : Fin 4) (z : LatticeSite L) (i : Fin 3) (z' : LatticeSite L) (a : Fin 3) (U : LatticeConfig 2 L) : ℝ :=
  ∑ k, (((if z' = z then cv i (pf d z k U * unit a) else 0) -
      if z' = latticeShift z (otherDir d k) then cv i (join d z k U * unit a * (join d z k U)⁻¹ * pf d z k U) else 0) +
    ((if z' = z then cv i (pb d z k U * unit a) else 0) -
      if z' = shiftBack z (otherDir d k) then cv i ((join d (shiftBack z (otherDir d k)) k U)⁻¹ * unit a * join d (shiftBack z (otherDir d k)) k U * pb d z k U) else 0))

lemma En_turn (hL : 2 ≤ L) (z z' : LatticeSite L) (i a : Fin 3) (U : LatticeConfig 2 L) :
    HasDerivAt (fun s => En z d σ (axis i) (turnR z' d (axis a) s U)) (dEn d z i z' a U) 0 := by
  simp only [En_eq]
  exact HasDerivAt.fun_sum fun k _ => (pf_turn hL z z' k i a U).fun_add (pb_turn hL z z' k i a U)

lemma continuous_dEn (z z' : LatticeSite L) (i a : Fin 3) : Continuous (dEn (L := L) d z i z' a) := by
  have hf : ∀ z k, Continuous (pf (L := L) d z k) := fun z k => (continuous_forward z d _).mul (continuous_link z d)
  have hb : ∀ z k, Continuous (pb (L := L) d z k) := fun z k => (continuous_backward z d _).mul (continuous_link z d)
  have hj : ∀ z k, Continuous (join (L := L) d z k) := fun z k => continuous_link _ _
  refine continuous_finsetSum _ fun k _ => ((Continuous.sub ?_ ?_).add (Continuous.sub ?_ ?_)) <;> split_ifs
  · exact (continuous_cv i).comp ((hf z k).mul continuous_const)
  · exact continuous_const
  · exact (continuous_cv i).comp ((((hj z k).mul continuous_const).mul (hj z k).inv).mul (hf z k))
  · exact continuous_const
  · exact (continuous_cv i).comp ((hb z k).mul continuous_const)
  · exact continuous_const
  · exact (continuous_cv i).comp ((((hj _ k).inv.mul continuous_const).mul (hj _ k)).mul (hb z k))
  · exact continuous_const

/-- **The cost of a field of turns is a sum over the plaquettes, each paying for the mismatch of its two links.** -/
theorem quad_form (v : LatticeSite L → Fin 3 → ℝ) (U : LatticeConfig 2 L) :
    ∑ z', ∑ a, ∑ z, ∑ i, v z' a * v z i * dEn d z i z' a U = ∑ z, ∑ k, edgeCost (pf d z k U) (join d z k U) (v z) (v (latticeShift z (otherDir d k))) := by
  have h1 : ∀ z i, ∑ z', ∑ a, v z' a * v z i * dEn d z i z' a U =
      ∑ k, ((∑ a, v z i * v z a * cv i (pf d z k U * unit a) -
          v z i * ∑ a, v (latticeShift z (otherDir d k)) a * cv i (join d z k U * unit a * (join d z k U)⁻¹ * pf d z k U)) +
        (∑ a, v z i * v z a * cv i (pb d z k U * unit a) - ∑ a, v (shiftBack z (otherDir d k)) a *
          (v z i * cv i ((join d (shiftBack z (otherDir d k)) k U)⁻¹ * unit a * join d (shiftBack z (otherDir d k)) k U * pb d z k U)))) := fun z i => by
    simp only [dEn, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun z' _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    simp only [mul_add, mul_sub, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun a _ => by ring
      · exact Finset.sum_congr rfl fun a _ => by ring
    · congr 1
      · exact Finset.sum_congr rfl fun a _ => by ring
      · exact Finset.sum_congr rfl fun a _ => by ring
  have h2 : ∑ z', ∑ a, ∑ z, ∑ i, v z' a * v z i * dEn d z i z' a U = ∑ z, ∑ i, ∑ z', ∑ a, v z' a * v z i * dEn d z i z' a U := by
    rw [Finset.sum_congr rfl fun z' _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_congr rfl fun z' _ => Finset.sum_comm, Finset.sum_comm]
  rw [h2]
  simp only [h1]
  rw [Finset.sum_congr rfl fun z _ => Finset.sum_comm, Finset.sum_comm]
  rw [Finset.sum_comm (s := univ) (t := univ) (f := fun z k => edgeCost (pf d z k U) (join d z k U) (v z) (v (latticeShift z (otherDir d k))))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.sum_add_distrib]
  have h3 := sum_shift (fun z => ∑ i, (∑ a, v z i * v z a * cv i (pb d z k U * unit a) - ∑ a, v (shiftBack z (otherDir d k)) a *
      (v z i * cv i ((join d (shiftBack z (otherDir d k)) k U)⁻¹ * unit a * join d (shiftBack z (otherDir d k)) k U * pb d z k U)))) (otherDir d k)
  rw [← h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [shiftBack_latticeShift, pb_shift, ← edgeCost_eq]
  congr 1
  · rw [Finset.sum_sub_distrib]
  · rw [Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm

/-! ### The inequality for many links -/

/-- **Many links turned together.** `p` says how far, and about which colour, each link of the direction `d` turns; it may depend on everything that is seen (`m`), so the colour frames may be
taken from there. The turned current is `∑ p · X'`. What the step removes is at least its mean, squared, over `β` times the cost of the move, and the cost is only what neighbours
disagree. -/
theorem many_links (hL : 2 ≤ L) (hβ : 0 < β) (hm : m ≤ MeasurableSpace.pi) {p : LatticeSite L → Fin 3 → LatticeConfig 2 L → ℝ} (hp : ∀ z i, StronglyMeasurable[m] (p z i)) {C : ℝ}
    (hC : ∀ z i, ∀ᵐ U ∂(wilsonLaw L β), |p z i U| ≤ C) {A : LatticeSite L → Prop} (hb : ∀ z, A z → Blind m z d) (h0 : ∀ z, ¬ A z → ∀ i U, p z i U = 0) {X : LatticeConfig 2 L → ℝ}
    {X' : LatticeSite L → Fin 3 → LatticeConfig 2 L → ℝ} (hX : Continuous X) (hX' : ∀ z a, Continuous (X' z a))
    (hd : ∀ z, A z → ∀ a U, HasDerivAt (fun s => X (turnR z d (axis a) s U)) (X' z a U) 0) :
    (∫ U, ∑ z, ∑ a, p z a U * X' z a U ∂(wilsonLaw L β)) ^ 2 ≤
      β * (∫ U, ∑ z, ∑ k, edgeCost (pf d z k U) (join d z k U) (fun i => p z i U) (fun i => p (latticeShift z (otherDir d k)) i U) ∂(wilsonLaw L β)) *
        ∫ U, (Var[X; wilsonLaw L β | m]) U ∂(wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin 4, σ ≠ d := exists_ne d
  set μ := wilsonLaw L β with hμ
  set M := μ[X | m] with hM
  have sM : StronglyMeasurable[m] M := stronglyMeasurable_condExp
  obtain ⟨D, hD0, hD⟩ := cond_bdd (β := β) (m := m) hX
  have hC0 : 0 ≤ C := by
    obtain ⟨U, hU⟩ := (hC 0 0).exists
    exact (abs_nonneg _).trans hU
  have hi : ∀ {g G : LatticeConfig 2 L → ℝ} {c : ℝ}, StronglyMeasurable[m] g → (∀ᵐ U ∂μ, |g U| ≤ c) → Continuous G → Integrable (fun U => g U * G U) μ :=
    fun hg hc hG => (ic hG).bdd_mul (hg.mono hm).aestronglyMeasurable hc
  set E : LatticeSite L → Fin 3 → LatticeConfig 2 L → ℝ := fun z a => En z d σ (axis a) with hE
  have cE : ∀ z a, Continuous (E z a) := fun z a => continuous_En _
  set Y : LatticeConfig 2 L → ℝ := fun U => ∑ z, ∑ a, p z a U * E z a U with hY
  have bMp : ∀ z a, ∀ᵐ U ∂μ, |M U * p z a U| ≤ D * C := fun z a => by
    filter_upwards [hD, hC z a] with U h1 h2
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) hD0
  have bpp : ∀ z a z' a', ∀ᵐ U ∂μ, |p z a U * p z' a' U| ≤ C * C := fun z a z' a' => by
    filter_upwards [hC z a, hC z' a'] with U h1 h2
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) hC0
  -- against the current
  have e1 : β * ∫ U, (X U - M U) * Y U ∂μ = ∫ U, ∑ z, ∑ a, p z a U * X' z a U ∂μ := by
    have e : ∀ U, (X U - M U) * Y U = ∑ z, ∑ a, (p z a U * (X U * E z a U) - M U * p z a U * E z a U) := fun U => by
      rw [hY]; simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun a _ => by ring
    have ia : ∀ z a, Integrable (fun U => p z a U * (X U * E z a U)) μ := fun z a => hi (hp z a) (hC z a) (hX.mul (cE z a))
    have ib : ∀ z a, Integrable (fun U => M U * p z a U * E z a U) μ := fun z a => hi (sM.mul (hp z a)) (bMp z a) (cE z a)
    have ic' : ∀ z a, Integrable (fun U => p z a U * (X U * E z a U) - M U * p z a U * E z a U) μ := fun z a => (ia z a).sub (ib z a)
    have id' : ∀ z a, Integrable (fun U => p z a U * X' z a U) μ := fun z a => hi (hp z a) (hC z a) (hX' z a)
    simp only [e]
    rw [integral_finsetSum _ fun z _ => integrable_finsetSum _ fun a _ => ic' z a, integral_finsetSum _ fun z _ => integrable_finsetSum _ fun a _ => id' z a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [integral_finsetSum _ fun a _ => ic' z a, integral_finsetSum _ fun a _ => id' z a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_sub (ia z a) (ib z a)]
    by_cases hA : A z
    · have hz := hb z hA
      have z' : ∫ U, M U * p z a U * E z a U ∂μ = 0 := mean_En (β := β) (σ := σ) hL hβ.ne' hm hz (axis a) (sM.mul (hp z a)) (bMp z a)
      rw [z', sub_zero]
      exact pull_stein (β := β) (σ := σ) hL hm hz (axis a) (hp z a) (hC z a) hX (hX' z a) (hd z hA a)
    · have hz := h0 z hA
      simp only [hz, zero_mul, mul_zero, integral_zero, sub_zero]
  -- its size
  have e2 : β * ∫ U, Y U ^ 2 ∂μ =
      ∫ U, ∑ z, ∑ k, edgeCost (pf d z k U) (join d z k U) (fun i => p z i U) (fun i => p (latticeShift z (otherDir d k)) i U) ∂μ := by
    have e : ∀ U, Y U ^ 2 = ∑ z', ∑ a, ∑ z, ∑ i, (p z' a U * p z i U) * (E z i U * E z' a U) := fun U => by
      rw [hY, sq]; simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => by ring
    have i1 : ∀ z' a z i, Integrable (fun U => (p z' a U * p z i U) * (E z i U * E z' a U)) μ := fun z' a z i =>
      hi ((hp z' a).mul (hp z i)) (bpp z' a z i) ((cE z i).mul (cE z' a))
    have i2 : ∀ z' a z i, Integrable (fun U => (p z' a U * p z i U) * dEn d z i z' a U) μ := fun z' a z i =>
      hi ((hp z' a).mul (hp z i)) (bpp z' a z i) (continuous_dEn z z' i a)
    have q : ∀ U, ∑ z, ∑ k, edgeCost (pf d z k U) (join d z k U) (fun i => p z i U) (fun i => p (latticeShift z (otherDir d k)) i U) =
        ∑ z', ∑ a, ∑ z, ∑ i, (p z' a U * p z i U) * dEn d z i z' a U := fun U => (quad_form (fun z i => p z i U) U).symm
    simp only [e, q]
    rw [integral_finsetSum _ fun z' _ => integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun z _ => integrable_finsetSum _ fun i _ => i1 z' a z i,
      integral_finsetSum _ fun z' _ => integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun z _ => integrable_finsetSum _ fun i _ => i2 z' a z i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun z _ => integrable_finsetSum _ fun i _ => i1 z' a z i,
      integral_finsetSum _ fun a _ => integrable_finsetSum _ fun z _ => integrable_finsetSum _ fun i _ => i2 z' a z i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun z _ => integrable_finsetSum _ fun i _ => i1 z' a z i, integral_finsetSum _ fun z _ => integrable_finsetSum _ fun i _ => i2 z' a z i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [integral_finsetSum _ fun i _ => i1 z' a z i, integral_finsetSum _ fun i _ => i2 z' a z i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hA : A z'
    · exact pull_stein (β := β) (σ := σ) hL hm (hb z' hA) (axis a) ((hp z' a).mul (hp z i)) (bpp z' a z i) (cE z i) (continuous_dEn z z' i a) (En_turn hL z z' i a)
    · simp only [h0 z' hA, zero_mul, integral_zero, mul_zero]
  -- Cauchy–Schwarz
  have mX : MemLp X 2 μ := memLp_cfg hX
  have mY : MemLp Y 2 μ := by
    refine memLp_finsetSum _ fun z _ => memLp_finsetSum _ fun a _ => ?_
    obtain ⟨K, hK⟩ := (isCompact_range (cE z a)).isBounded.exists_norm_le
    refine MemLp.of_bound (((hp z a).mono hm).aestronglyMeasurable.mul (cE z a).aestronglyMeasurable) (C * K) ?_
    filter_upwards [hC z a] with U h1
    rw [norm_mul]; exact mul_le_mul h1 (hK _ ⟨U, rfl⟩) (norm_nonneg _) hC0
  have cs := sq_integral_mul_le (mX.sub (mX.condExp (m := m) one_le_two)) mY
  have cs' : (∫ U, (X U - M U) * Y U ∂μ) ^ 2 ≤ (∫ U, (Var[X; μ | m]) U ∂μ) * ∫ U, Y U ^ 2 ∂μ := by
    rw [integral_condVar_eq hm]; exact cs
  rw [← e1, ← e2]
  calc (β * ∫ U, (X U - M U) * Y U ∂μ) ^ 2 = β ^ 2 * (∫ U, (X U - M U) * Y U ∂μ) ^ 2 := by ring
    _ ≤ β ^ 2 * ((∫ U, (Var[X; μ | m]) U ∂μ) * ∫ U, Y U ^ 2 ∂μ) := mul_le_mul_of_nonneg_left cs' (sq_nonneg β)
    _ = _ := by ring

end Lattice

end RH.SharedLink

end
