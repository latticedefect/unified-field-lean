import Vendor.Whole.Dec25.WeakCoupling.NextSpacing

/-!
# What one wall twist becomes after blocking: a flux through the block, less what turns out of its colour

Tom, 2026-12-25: "Follow the wall twist"; "also should be an angular, boost decay that lags and opens up".

Wilson's SU(2) state on `(ℤ/L)⁴`, every plaquette in the weight. The twist sits on a wall, the slice of height `0` along `τ`, on its links of direction `d`. Its current (without the factor `β`)
is the flux `flux a τ d κ 0` of colour `a` through the plaquettes that stand on the wall. `flux a τ d κ t` is the flux through the plaquettes of the same columns at the depth `t`, its colour
carried back to the wall along the columns.

* **`no_net_flux`**: Gauss's law. Given everything but one link, the six plaquettes at that link have no net flux, in any colour frame that is held.
* **`flux_passes`**: so with the links inside the block averaged, the mean of the wall's current is the mean of the flux at any depth `t < r`, and of the `leak` at the depths `1, …, t`.
* `grid_outside`, **`wall_after_blocking`**, `wall_through_depth`: the same seen from the coarse lattice of spacing `r` (straight lines of `r` links), at one depth and averaged over all depths.
* The leak is a commutator. `slip_commute`: nothing leaks where the colours commute, so the light of U(1) loses nothing this way. `slip_sq_le`, `loop_open`, **`slip_le`**: at the depth `t` it is a
  sideways plaquette against the opening of the loop beside it, and the loop opens by one plaquette at each depth (`loop_up`), so it is made of two plaquettes, never of one.
* **`shrink_eq_half_turn_sq`**: what a flux loses along its own colour is exactly half the square of what it turns. So the turn comes first and the shrink lags it.

Computed, not proved (a flat wall, the links outside the block's inside held, squares taken as products of two independent halves, so that sampling noise does not add to a size). The part of
the flux still along the wall's colour, at the depths 1, 2, 3, 4 of a block of side 8: 0.97, 0.95, 0.93, 0.92 (`β = 256`); 0.59, 0.29, 0.17, 0.13 (`β = 8`); 0.45, 0.16, 0.08, 0.08 (`β = 2.4`). The turn
starts at the first layer and builds up with the depth. The size falls less and later than that part: 0.86, 0.88, 0.94, 1.04 at `β = 8`, 0.74, 0.66, 0.71, 0.76 at `β = 2.4`. It rises again in the last layer
before the far side, whose links are held: at the depth 3 in a block of side 4 (1.18 at `β = 8`), at the depth 7 in a block of side 8 (1.46). So no depth is special but the edge.
The loop itself (`½tr` of `loopAt`, flat wall) falls by the same factor at every layer: 0.998, 0.93, 0.70 at `β = 256, 8, 2.4`.
Seen from the coarse lattice (`grid`), the share of the wall current's variance that is left at the spacing 2 is 0.14, 0.30, 0.29, 0.28 at `β = 2.4, 8, 32, 256`, and about 0.1 at the spacing 4 (few
walls, noisy). The coarse big plaquettes carry 0.64 to 0.97 of what is left at the spacing 2. The loss is the same at `β = 256`, where the colours almost commute: most of it is the thin lines, which
miss the flux between them, and not the strong force.

What is not here. A bound on the leak summed over the wall: `slip_le` also counts the wall's own links, which are small only where the wall is flat, and a wall in the state is not flat. The factor
between the flux and the coarse lattice's own twist current (`NextSpacing`). So this is not yet a drop of fixed size at every doubling, and no gap follows.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SharedLink

open MeasureTheory ProbabilityTheory StatementsV3 YMCentre.Toy2D RH.ScaleSplit Filter Topology Finset
open YMCentre.StrongCoupling (updateLink shiftBack otherDir otherDir_ne latticeShift_shiftBack shiftBack_latticeShift)
open YMIRBasin.ConcreteLink (Link)
open RH.WeakCoupling (lineHol continuous_lineHol along along_shift)

/-! ### Two elements that commute -/

lemma cv_sq (V : SUN 2) : ∑ a, cv a V ^ 2 = 1 - c0 V ^ 2 := by
  have h := sum_sq V
  simp only [Fin.sum_univ_three]
  show c1 V ^ 2 + c2 V ^ 2 + c3 V ^ 2 = _
  linarith

lemma cv_abs (a : Fin 3) (V : SUN 2) : |cv a V| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]
  have h1 := cv_sq V
  have h2 : cv a V ^ 2 ≤ ∑ a, cv a V ^ 2 := Finset.single_le_sum (f := fun a => cv a V ^ 2) (fun a _ => sq_nonneg _) (mem_univ a)
  nlinarith [sq_nonneg (c0 V)]

lemma cv_inv (a : Fin 3) (V : SUN 2) : cv a V⁻¹ = -cv a V := by
  fin_cases a; exacts [c1_inv V, c2_inv V, c3_inv V]

/-- The part of the flux `Q` that is lost when its colour is carried round the loop `H`. -/
def slip (a : Fin 3) (H Q : SUN 2) : ℝ := cv a Q - cv a (H * Q * H⁻¹)

/-- **Nothing slips when the two commute.** -/
theorem slip_commute (a : Fin 3) {H Q : SUN 2} (h : H * Q = Q * H) : slip a H Q = 0 := by rw [slip, h, mul_inv_cancel_right, sub_self]

/-- **What slips is a commutator**: over the three colours at most `2|H||Q|`, with the sizes of the parts of `H` and `Q` that are not a multiple of one. -/
theorem slip_sq_le (H Q : SUN 2) : ∑ a, slip a H Q ^ 2 ≤ 4 * (1 - c0 H ^ 2) * (1 - c0 Q ^ 2) := by
  have h := sum_sq H
  have q := sum_sq Q
  have e : ∑ a, slip a H Q ^ 2 = 4 * ((c2 H * c3 Q - c3 H * c2 Q) ^ 2 + (c3 H * c1 Q - c1 H * c3 Q) ^ 2 + (c1 H * c2 Q - c2 H * c1 Q) ^ 2) := by
    have k : ∀ a, slip a H Q = cv a (Q * H * H⁻¹) - cv a (H * Q * H⁻¹) := fun a => by rw [mul_inv_cancel_right, slip]
    simp only [k]
    colours
    linear_combination (4 * ((c2 H * c3 Q - c3 H * c2 Q) ^ 2 + (c3 H * c1 Q - c1 H * c3 Q) ^ 2 + (c1 H * c2 Q - c2 H * c1 Q) ^ 2)) * h
  rw [e]
  have h1 : 1 - c0 H ^ 2 = c1 H ^ 2 + c2 H ^ 2 + c3 H ^ 2 := by linarith
  have q1 : 1 - c0 Q ^ 2 = c1 Q ^ 2 + c2 Q ^ 2 + c3 Q ^ 2 := by linarith
  rw [h1, q1]
  nlinarith [sq_nonneg (c1 H * c1 Q + c2 H * c2 Q + c3 H * c3 Q)]

/-- **The shrink lags the turn**: what a flux loses along its own colour is exactly half the square of what it turns. -/
theorem shrink_eq_half_turn_sq (H Q : SUN 2) : ∑ a, cv a Q * slip a H Q = (∑ a, slip a H Q ^ 2) / 2 := by
  have h1 := cv_sq Q
  have h2 := cv_sq (H * Q * H⁻¹)
  rw [c0_conj] at h2
  simp only [slip, Fin.sum_univ_three] at h1 h2 ⊢
  linear_combination (h1 - h2) / 2

/-- A chain grows by one: `1 - ½tr` of a product, with the weights `t` and `1`. -/
lemma chain_step {t : ℝ} (A B : SUN 2) : t * (1 - c0 (A * B)) ≤ (t + 1) * (1 - c0 B) + t * (t + 1) * (1 - c0 A) := by
  have hA := sum_sq A
  have hB := sum_sq B
  have e : (t + 1) * (1 - c0 B) + t * (t + 1) * (1 - c0 A) - t * (1 - c0 (A * B)) =
      ((c0 B - 1 - t * (1 - c0 A)) ^ 2 + (c1 B - t * c1 A) ^ 2 + (c2 B - t * c2 A) ^ 2 + (c3 B - t * c3 A) ^ 2) / 2 := by
    rw [c0_mul]; linear_combination (-(t ^ 2) / 2) * hA - (1 / 2) * hB
  have : 0 ≤ ((c0 B - 1 - t * (1 - c0 A)) ^ 2 + (c1 B - t * c1 A) ^ 2 + (c2 B - t * c2 A) ^ 2 + (c3 B - t * c3 A) ^ 2) / 2 := by positivity
  linarith

section Lattice

variable {L : ℕ} [NeZero L] {β : ℝ} {d τ : Fin 4} {m : MeasurableSpace (LatticeConfig 2 L)}

/-! ### Gauss's law at an averaged link -/

/-- **Given what is held, the six plaquettes at an averaged link have no net flux**, in any colour frame that is held. -/
theorem no_net_flux (hL : 2 ≤ L) (hβ : β ≠ 0) (hm : m ≤ MeasurableSpace.pi) {z : LatticeSite L} (hb : Blind m z d) {W : LatticeConfig 2 L → SUN 2} (cW : Continuous W)
    (sW : Measurable[m] W) (a : Fin 3) :
    (wilsonLaw L β)[fun U => ∑ k, (cv a (W U * pf d z k U * (W U)⁻¹) + cv a (W U * pb d z k U * (W U)⁻¹)) | m] =ᵐ[wilsonLaw L β] 0 := by
  have := wilsonLaw_prob (L := L) β
  have cG : Continuous fun U : LatticeConfig 2 L => ∑ k, (cv a (W U * pf d z k U * (W U)⁻¹) + cv a (W U * pb d z k U * (W U)⁻¹)) :=
    continuous_finsetSum _ fun k _ => ((continuous_cv a).comp ((cW.mul (continuous_pf z k)).mul cW.inv)).add ((continuous_cv a).comp ((cW.mul (continuous_pb z k)).mul cW.inv))
  refine cond_zero hm cG fun s hs => ?_
  set R : Fin 3 → LatticeConfig 2 L → ℝ := fun b U => cv a (W U * unit b * (W U)⁻¹) with hR
  have sR : ∀ b, StronglyMeasurable[m] (R b) := fun b => by
    have hc : Measurable fun V : SUN 2 => cv a (V * unit b * V⁻¹) := ((continuous_cv a).comp ((continuous_id.mul continuous_const).mul continuous_inv)).measurable
    exact (hc.comp sW).stronglyMeasurable
  set χ : LatticeConfig 2 L → ℝ := s.indicator fun _ => 1 with hχ
  have sχ : StronglyMeasurable[m] χ := stronglyMeasurable_const.indicator hs
  have bχ : ∀ U, |χ U| ≤ 1 := fun U => by by_cases hU : U ∈ s <;> simp [hχ, hU]
  have b1 : ∀ b, ∀ᵐ U ∂(wilsonLaw L β), |χ U * R b U| ≤ 1 := fun b => Eventually.of_forall fun U => by
    rw [abs_mul]; exact mul_le_one₀ (bχ U) (abs_nonneg _) (cv_abs _ _)
  have e : ∀ U, χ U * ∑ k, (cv a (W U * pf d z k U * (W U)⁻¹) + cv a (W U * pb d z k U * (W U)⁻¹)) = ∑ b, χ U * R b U * En z d d (axis b) U := fun U => by
    have f : ∀ Q, cv a (W U * Q * (W U)⁻¹) = ∑ b, cv b Q * R b U := fun Q => cv_frame _ _ _
    simp only [f, En_eq, ← Finset.sum_add_distrib]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have ii : ∀ b, Integrable (fun U => χ U * R b U * En z d d (axis b) U) (wilsonLaw L β) := fun b =>
    (ic (continuous_En _)).bdd_mul ((sχ.mul (sR b)).mono hm).aestronglyMeasurable (b1 b)
  simp only [e]
  rw [integral_finsetSum _ fun b _ => ii b]
  exact Finset.sum_eq_zero fun b _ => mean_En (σ := d) hL hβ hm hb (axis b) (sχ.mul (sR b)) (b1 b)

/-! ### The flux of the wall and its leak -/

/-- The flux through the wall's columns at the depth `t`, in the colour `a`, carried back to the wall along the columns. The wall is the slice of height `0` along `τ`; at `t = 0` this is
the current of a uniform twist of the wall's links of direction `d`, without the factor `β`. -/
def flux (a : Fin 3) (τ d : Fin 4) (κ : Fin 3) (t : ℕ) (U : LatticeConfig 2 L) : ℝ :=
  ∑ y : LatticeSite L, if y τ = 0 then cv a (carry y τ t U * pf d (colSite y τ d t) κ U * (carry y τ t U)⁻¹) else 0

/-- The loop from the wall to the depth `t`, one step sideways and back: with a flat wall it is the plaquettes in between. -/
def loopAt (y : LatticeSite L) (τ d : Fin 4) (k : Fin 3) (t : ℕ) (U : LatticeConfig 2 L) : SUN 2 :=
  carry (latticeShift y (otherDir d k)) τ t U * (join d (colSite y τ d t) k U)⁻¹ * (carry y τ t U)⁻¹

/-- The flux that slips at the depth `t`: every sideways plaquette against the loop beside it. -/
def leak (a : Fin 3) (τ d : Fin 4) (κ : Fin 3) (t : ℕ) (U : LatticeConfig 2 L) : ℝ :=
  ∑ y : LatticeSite L, if y τ = 0 then ∑ k, (if k = κ then 0 else slip a (loopAt y τ d k t U) (carry y τ t U * pf d (colSite y τ d t) k U * (carry y τ t U)⁻¹)) else 0

/-- **The loop opens by one plaquette at each depth**, the one between the column and its neighbour. -/
lemma loop_up (y : LatticeSite L) (τ d : Fin 4) (k : Fin 3) (t : ℕ) (U : LatticeConfig 2 L) :
    loopAt y τ d k (t + 1) U = (carry (latticeShift y (otherDir d k)) τ t U * ((U (along y τ t) (otherDir d k))⁻¹ * plaquetteHolonomy U (along y τ t) (otherDir d k) τ * U (along y τ t) (otherDir d k)) *
      (carry (latticeShift y (otherDir d k)) τ t U)⁻¹) * loopAt y τ d k t U := by
  have e3 : ∀ x : LatticeSite L, carry x τ (t + 1) U = carry x τ t U * U (along x τ t) τ := fun x => by simp only [carry]; rw [lineHol_add]; simp [lineHol]
  have e4 : along (latticeShift y (otherDir d k)) τ t = latticeShift (along y τ t) (otherDir d k) := by
    funext i; simp only [along, latticeShift, Pi.add_apply, Function.update_apply]
    by_cases h : i = τ
    · subst h; simp; ring
    · simp [h]
  have e5 : along y τ (t + 1) = latticeShift (along y τ t) τ := by
    funext i; simp only [along, latticeShift, Pi.add_apply, Function.update_apply]
    by_cases h : i = τ
    · subst h; simp; ring
    · simp [h]
  simp only [loopAt, join, colSite_end, e3, e4, e5, plaquetteHolonomy]
  group

/-- **How far the loop has opened at the depth `t`**: the wall's own link, and the `t` plaquettes on the way down. -/
theorem loop_open (y : LatticeSite L) (τ d : Fin 4) (k : Fin 3) (t : ℕ) (U : LatticeConfig 2 L) :
    1 - c0 (loopAt y τ d k t U) ≤ (t + 1) * ((1 - c0 (U y (otherDir d k))) + ∑ s ∈ range t, (1 - c0 (plaquetteHolonomy U (along y τ s) (otherDir d k) τ))) := by
  induction t with
  | zero =>
    have e : loopAt y τ d k 0 U = (U y (otherDir d k))⁻¹ := by simp [loopAt, join, colSite_end, carry, lineHol, along]
    rw [e, c0_inv]; simp
  | succ t ih =>
    rw [loop_up, Finset.sum_range_succ]
    set P := carry (latticeShift y (otherDir d k)) τ t U * ((U (along y τ t) (otherDir d k))⁻¹ * plaquetteHolonomy U (along y τ t) (otherDir d k) τ * U (along y τ t) (otherDir d k)) *
      (carry (latticeShift y (otherDir d k)) τ t U)⁻¹ with hP
    have hc : c0 P = c0 (plaquetteHolonomy U (along y τ t) (otherDir d k) τ) := by
      have := c0_conj (U (along y τ t) (otherDir d k))⁻¹ (plaquetteHolonomy U (along y τ t) (otherDir d k) τ)
      rw [inv_inv] at this; rw [hP, c0_conj, this]
    rw [← hc]
    have h := chain_step (t := (t : ℝ) + 1) P (loopAt y τ d k t U)
    have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    refine le_of_mul_le_mul_left (h.trans ?_) ht
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1 + 1)]

/-- **What slips at the depth `t`**: a sideways plaquette against the opening of the loop beside it; two plaquettes, never one. -/
theorem slip_le (y : LatticeSite L) (τ d : Fin 4) (k : Fin 3) (t : ℕ) (U : LatticeConfig 2 L) (W Q : SUN 2) :
    ∑ a, slip a (loopAt y τ d k t U) (W * Q * W⁻¹) ^ 2 ≤
      16 * (t + 1) * ((1 - c0 (U y (otherDir d k))) + ∑ s ∈ range t, (1 - c0 (plaquetteHolonomy U (along y τ s) (otherDir d k) τ))) * (1 - c0 Q) := by
  have hs : ∀ V : SUN 2, 1 - c0 V ^ 2 ≤ 2 * (1 - c0 V) ∧ 0 ≤ 1 - c0 V ^ 2 := fun V => by
    have := abs_le.mp (abs_c0_le V); constructor <;> nlinarith
  have h1 := slip_sq_le (loopAt y τ d k t U) (W * Q * W⁻¹)
  rw [c0_conj] at h1
  have h2 := (hs (loopAt y τ d k t U)).1.trans (mul_le_mul_of_nonneg_left (loop_open y τ d k t U) zero_le_two)
  have h3 := mul_le_mul h2 (hs Q).1 (hs Q).2 ((hs (loopAt y τ d k t U)).2.trans h2)
  linarith

lemma continuous_carry (y : LatticeSite L) (t : ℕ) : Continuous (carry y τ t) := continuous_lineHol τ t y

lemma continuous_flux (a κ : Fin 3) (t : ℕ) : Continuous (flux (L := L) a τ d κ t) := by
  refine continuous_finsetSum _ fun y _ => ?_
  split_ifs
  · exact (continuous_cv a).comp (((continuous_carry y t).mul (continuous_pf _ κ)).mul (continuous_carry y t).inv)
  · exact continuous_const

lemma continuous_leak (a κ : Fin 3) (t : ℕ) : Continuous (leak (L := L) a τ d κ t) := by
  refine continuous_finsetSum _ fun y _ => ?_
  split_ifs
  · refine continuous_finsetSum _ fun k _ => ?_
    split_ifs
    · exact continuous_const
    · have cQ : Continuous fun U : LatticeConfig 2 L => carry y τ t U * pf d (colSite y τ d t) k U * (carry y τ t U)⁻¹ :=
        ((continuous_carry y t).mul (continuous_pf _ k)).mul (continuous_carry y t).inv
      have cH : Continuous (loopAt y τ d k t) := ((continuous_carry _ t).mul (continuous_link _ _).inv).mul (continuous_carry y t).inv
      exact ((continuous_cv a).comp cQ).sub ((continuous_cv a).comp ((cH.mul cQ).mul cH.inv))
  · exact continuous_const

/-- The plaquette behind a link of the column is the one ahead of the link below it. -/
lemma flux_back (hτ : τ ≠ d) {κ : Fin 3} (hκ : otherDir d κ = τ) (a : Fin 3) (y : LatticeSite L) (t : ℕ) (U : LatticeConfig 2 L) :
    cv a (carry y τ (t + 1) U * pb d (colSite y τ d (t + 1)) κ U * (carry y τ (t + 1) U)⁻¹) = -cv a (carry y τ t U * pf d (colSite y τ d t) κ U * (carry y τ t U)⁻¹) := by
  have e1 : colSite y τ d (t + 1) = latticeShift (colSite y τ d t) (otherDir d κ) := by rw [hκ, step_up _ hτ]
  have e2 : join d (colSite y τ d t) κ U = U (along y τ t) τ := by unfold join; rw [hκ, colSite_end]
  have e3 : carry y τ (t + 1) U = carry y τ t U * U (along y τ t) τ := by simp only [carry]; rw [lineHol_add]; simp [lineHol]
  rw [e1, pb_shift, e2, e3, ← cv_inv]
  congr 1; group

lemma colSite_side (hτ : τ ≠ d) {k : Fin 3} (hk : otherDir d k ≠ τ) (y : LatticeSite L) (t : ℕ) :
    colSite (latticeShift y (otherDir d k)) τ d t = latticeShift (colSite y τ d t) (otherDir d k) := by
  have hd := otherDir_ne d k
  funext i
  simp only [colSite, shiftBack, latticeShift, along, Pi.add_apply, Pi.sub_apply, Function.update_apply]
  by_cases h1 : i = τ
  · subst h1; simp [Pi.single_eq_of_ne hk.symm]
  · simp only [h1, if_false]; ring

/-- Sideways, the plaquettes ahead and behind cancel but for the slip. -/
lemma side_sum (hτ : τ ≠ d) {k : Fin 3} (hk : otherDir d k ≠ τ) (a : Fin 3) (t : ℕ) (U : LatticeConfig 2 L) :
    ∑ y : LatticeSite L, (if y τ = 0 then cv a (carry y τ t U * pb d (colSite y τ d t) k U * (carry y τ t U)⁻¹) else 0) =
      ∑ y : LatticeSite L, if y τ = 0 then
        -cv a (loopAt y τ d k t U * (carry y τ t U * pf d (colSite y τ d t) k U * (carry y τ t U)⁻¹) * (loopAt y τ d k t U)⁻¹) else 0 := by
  rw [← sum_shift _ (otherDir d k)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : latticeShift y (otherDir d k) τ = y τ := by simp [latticeShift, Pi.single_eq_of_ne hk.symm]
  rw [e]
  by_cases h : y τ = 0
  · rw [if_pos h, if_pos h, colSite_side hτ hk, pb_shift, ← cv_inv, loopAt]
    congr 1; group
  · rw [if_neg h, if_neg h]

/-- **The six plaquettes at all the links of one depth**: the flux going on, less the flux coming in, and the leak. -/
lemma slice_sum (hτ : τ ≠ d) {κ : Fin 3} (hκ : otherDir d κ = τ) (a : Fin 3) (t : ℕ) (U : LatticeConfig 2 L) :
    ∑ y : LatticeSite L, (if y τ = 0 then ∑ k, (cv a (carry y τ (t + 1) U * pf d (colSite y τ d (t + 1)) k U * (carry y τ (t + 1) U)⁻¹) +
        cv a (carry y τ (t + 1) U * pb d (colSite y τ d (t + 1)) k U * (carry y τ (t + 1) U)⁻¹)) else 0) =
      flux a τ d κ (t + 1) U - flux a τ d κ t U + leak a τ d κ (t + 1) U := by
  have inj : ∀ k, k ≠ κ → otherDir d k ≠ τ := fun k hk hc => hk (Fin.succAbove_right_injective (p := d) (hc.trans hκ.symm))
  have s1 : ∀ y : LatticeSite L, (if y τ = 0 then ∑ k, (cv a (carry y τ (t + 1) U * pf d (colSite y τ d (t + 1)) k U * (carry y τ (t + 1) U)⁻¹) +
        cv a (carry y τ (t + 1) U * pb d (colSite y τ d (t + 1)) k U * (carry y τ (t + 1) U)⁻¹)) else 0) =
      ∑ k, ((if y τ = 0 then cv a (carry y τ (t + 1) U * pf d (colSite y τ d (t + 1)) k U * (carry y τ (t + 1) U)⁻¹) else 0) +
        if y τ = 0 then cv a (carry y τ (t + 1) U * pb d (colSite y τ d (t + 1)) k U * (carry y τ (t + 1) U)⁻¹) else 0) := fun y => by
    by_cases h : y τ = 0 <;> simp [h]
  have s2 : leak a τ d κ (t + 1) U = ∑ k, ∑ y : LatticeSite L, if y τ = 0 then (if k = κ then 0 else
      slip a (loopAt y τ d k (t + 1) U) (carry y τ (t + 1) U * pf d (colSite y τ d (t + 1)) k U * (carry y τ (t + 1) U)⁻¹)) else 0 := by
    rw [leak, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : y τ = 0 <;> simp [h]
  simp only [s1]
  rw [Finset.sum_comm, s2, ← Finset.add_sum_erase _ _ (mem_univ κ), ← Finset.add_sum_erase (s := univ) (f := fun k => ∑ y : LatticeSite L, if y τ = 0 then (if k = κ then (0 : ℝ) else
      slip a (loopAt y τ d k (t + 1) U) (carry y τ (t + 1) U * pf d (colSite y τ d (t + 1)) k U * (carry y τ (t + 1) U)⁻¹)) else 0) (mem_univ κ)]
  have z : ∑ y : LatticeSite L, (if y τ = 0 then (if κ = κ then (0 : ℝ) else
      slip a (loopAt y τ d κ (t + 1) U) (carry y τ (t + 1) U * pf d (colSite y τ d (t + 1)) κ U * (carry y τ (t + 1) U)⁻¹)) else 0) = 0 := by simp
  rw [z, zero_add]
  congr 1
  · rw [Finset.sum_add_distrib, flux, flux, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : y τ = 0
    · rw [if_pos h, if_pos h, flux_back hτ hκ]
    · rw [if_neg h, if_neg h, neg_zero]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.ne_of_mem_erase hk
    rw [Finset.sum_add_distrib, side_sum hτ (inj k hk'), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : y τ = 0
    · simp only [if_pos h, if_neg hk', slip]; ring
    · simp only [if_neg h, add_zero]

/-! ### Through the block -/

/-- The links of direction `d` at the depths `1, …, r - 1`. -/
def inside (L : ℕ) [NeZero L] (τ d : Fin 4) (r : ℕ) : Set (Link L) := {l | l.2 = d ∧ 1 ≤ (l.1 τ).val ∧ (l.1 τ).val < r}

lemma carry_seen (hτ : τ ≠ d) (r t : ℕ) (y : LatticeSite L) : Measurable[off (inside L τ d r)] (carry y τ t) := by
  unfold carry
  induction t generalizing y with
  | zero => exact measurable_const
  | succ t ih => exact (off_link fun hc => hτ hc.1).mul (ih (latticeShift y τ))

/-- **One step deeper**: given the links outside the block's inside, the flux coming in is the flux going on, and the leak. -/
theorem flux_step (hL : 2 ≤ L) (hβ : β ≠ 0) (hτ : τ ≠ d) {κ : Fin 3} (hκ : otherDir d κ = τ) (a : Fin 3) {r t : ℕ} (hr : r ≤ L) (ht : t + 1 < r) :
    (wilsonLaw L β)[fun U => flux a τ d κ (t + 1) U - flux a τ d κ t U + leak a τ d κ (t + 1) U | off (inside L τ d r)] =ᵐ[wilsonLaw L β] 0 := by
  have := wilsonLaw_prob (L := L) β
  set G : LatticeSite L → LatticeConfig 2 L → ℝ := fun y U => if y τ = 0 then ∑ k, (cv a (carry y τ (t + 1) U * pf d (colSite y τ d (t + 1)) k U * (carry y τ (t + 1) U)⁻¹) +
    cv a (carry y τ (t + 1) U * pb d (colSite y τ d (t + 1)) k U * (carry y τ (t + 1) U)⁻¹)) else 0 with hG
  have cG : ∀ y, Continuous (G y) := fun y => by
    simp only [hG]; split_ifs
    · exact continuous_finsetSum _ fun k _ => ((continuous_cv a).comp (((continuous_carry y _).mul (continuous_pf _ k)).mul (continuous_carry y _).inv)).add
        ((continuous_cv a).comp (((continuous_carry y _).mul (continuous_pb _ k)).mul (continuous_carry y _).inv))
    · exact continuous_const
  have h0 : ∀ y, (wilsonLaw L β)[G y | off (inside L τ d r)] =ᵐ[wilsonLaw L β] 0 := fun y => by
    by_cases h : y τ = 0
    · have e : G y = fun U => ∑ k, (cv a (carry y τ (t + 1) U * pf d (colSite y τ d (t + 1)) k U * (carry y τ (t + 1) U)⁻¹) +
          cv a (carry y τ (t + 1) U * pb d (colSite y τ d (t + 1)) k U * (carry y τ (t + 1) U)⁻¹)) := by funext U; simp only [hG, if_pos h]
      rw [e]
      have hv : (colSite y τ d (t + 1) τ).val = t + 1 := by rw [colSite_tau hτ, h, zero_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hmem : ((colSite y τ d (t + 1), d) : Link L) ∈ inside L τ d r := ⟨rfl, by rw [hv]; omega, by rw [hv]; omega⟩
      exact no_net_flux hL hβ (off_le _) (off_blind hmem) (continuous_carry y _) (carry_seen hτ r _ y) a
    · have e : G y = 0 := by funext U; simp only [hG, if_neg h]; rfl
      rw [e, condExp_zero]
  have eS : (fun U => flux a τ d κ (t + 1) U - flux a τ d κ t U + leak a τ d κ (t + 1) U) = ∑ y, G y := by
    funext U; rw [Finset.sum_apply, ← slice_sum hτ hκ]
  rw [eS]
  filter_upwards [condExp_finsetSum (s := (univ : Finset (LatticeSite L))) (μ := wilsonLaw L β) (fun y _ => ic (cG y)) (off (inside L τ d r)), ae_all_iff.mpr h0] with U h1 h2
  rw [h1, Finset.sum_apply]
  exact Finset.sum_eq_zero fun y _ => h2 y

/-- **A wall twist passes through the block as flux**: with the links outside the inside of the block held, the mean of the wall's current is the mean of the flux at any depth `t < r`, and of
all that leaked on the way. -/
theorem flux_passes (hL : 2 ≤ L) (hβ : β ≠ 0) (hτ : τ ≠ d) {κ : Fin 3} (hκ : otherDir d κ = τ) (a : Fin 3) {r t : ℕ} (hr : r ≤ L) (ht : t < r) :
    (wilsonLaw L β)[flux a τ d κ 0 | off (inside L τ d r)] =ᵐ[wilsonLaw L β]
      (wilsonLaw L β)[fun U => flux a τ d κ t U + ∑ s ∈ range t, leak a τ d κ (s + 1) U | off (inside L τ d r)] := by
  have := wilsonLaw_prob (L := L) β
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 := ih (by omega)
    have h2 := flux_step (β := β) hL hβ hτ hκ a hr ht
    have cA : Continuous fun U : LatticeConfig 2 L => flux a τ d κ t U + ∑ s ∈ range t, leak a τ d κ (s + 1) U := (continuous_flux a κ t).add (continuous_finsetSum _ fun s _ => continuous_leak a κ _)
    have cB : Continuous fun U : LatticeConfig 2 L => flux a τ d κ (t + 1) U - flux a τ d κ t U + leak a τ d κ (t + 1) U := ((continuous_flux a κ _).sub (continuous_flux a κ _)).add (continuous_leak a κ _)
    have e : (fun U : LatticeConfig 2 L => flux a τ d κ (t + 1) U + ∑ s ∈ range (t + 1), leak a τ d κ (s + 1) U) =
        (fun U => flux a τ d κ t U + ∑ s ∈ range t, leak a τ d κ (s + 1) U) + fun U => flux a τ d κ (t + 1) U - flux a τ d κ t U + leak a τ d κ (t + 1) U := by
      funext U; simp only [Pi.add_apply, Finset.sum_range_succ]; ring
    rw [e]
    filter_upwards [h1, h2, condExp_add (ic cA) (ic cB) (off (inside L τ d r))] with U u1 u2 u3
    rw [u3, Pi.add_apply, u2, u1]; simp

/-! ### Seen from the coarse lattice -/

lemma line_outside {S : Set (Link L)} (ν : Fin 4) (k : ℕ) (x : LatticeSite L) (h : ∀ j < k, (along x ν j, ν) ∉ S) : Measurable[off S] fun U : LatticeConfig 2 L => lineHol U ν k x := by
  induction k generalizing x with
  | zero => exact measurable_const
  | succ k ih =>
    have h0 : (x, ν) ∉ S := by have := h 0 (Nat.succ_pos k); simpa [along] using this
    exact (off_link h0).mul (ih (latticeShift x ν) fun j hj => by rw [along_shift]; exact h (j + 1) (Nat.succ_lt_succ hj))

/-- The coarse lattice does not hold a link inside the block. -/
lemma grid_outside (hτ : τ ≠ d) (r : ℕ) : grid L r ≤ off (inside L τ d r) := by
  refine Measurable.comap_le (@measurable_pi_lambda _ _ _ (off (inside L τ d r)) _ _ fun l => line_outside l.2 r l.1.1 fun j _ hc => ?_)
  have h1 : l.2 = d := hc.1
  have h2 : 1 ≤ ((along l.1.1 l.2 j) τ).val ∧ ((along l.1.1 l.2 j) τ).val < r := hc.2
  rw [along_ne _ (h1 ▸ hτ)] at h2
  have h3 := Nat.le_of_dvd (by omega) (l.1.2 τ)
  omega

/-- **What one wall twist becomes after blocking**: seen from the coarse lattice of spacing `r`, the wall's current is the flux at any depth `t < r` inside the block, and what leaked. -/
theorem wall_after_blocking (hL : 2 ≤ L) (hβ : β ≠ 0) (hτ : τ ≠ d) {κ : Fin 3} (hκ : otherDir d κ = τ) (a : Fin 3) {r t : ℕ} (hr : r ≤ L) (ht : t < r) :
    (wilsonLaw L β)[flux a τ d κ 0 | grid L r] =ᵐ[wilsonLaw L β]
      (wilsonLaw L β)[fun U => flux a τ d κ t U + ∑ s ∈ range t, leak a τ d κ (s + 1) U | grid L r] := by
  have := wilsonLaw_prob (L := L) β
  have h := condExp_congr_ae (m := grid L r) (flux_passes (β := β) hL hβ hτ hκ a hr ht)
  exact ((condExp_condExp_of_le (grid_outside hτ r) (off_le _)).symm.trans h).trans (condExp_condExp_of_le (grid_outside hτ r) (off_le _))

/-- **The same, spread over the whole depth of the block**: the mean over the depths of the flux and of what leaked before them. -/
theorem wall_through_depth (hL : 2 ≤ L) (hβ : β ≠ 0) (hτ : τ ≠ d) {κ : Fin 3} (hκ : otherDir d κ = τ) (a : Fin 3) {r : ℕ} (h1 : 1 ≤ r) (hr : r ≤ L) :
    (wilsonLaw L β)[flux a τ d κ 0 | grid L r] =ᵐ[wilsonLaw L β]
      (wilsonLaw L β)[fun U => (∑ t ∈ range r, (flux a τ d κ t U + ∑ s ∈ range t, leak a τ d κ (s + 1) U)) / r | grid L r] := by
  have := wilsonLaw_prob (L := L) β
  set F : ℕ → LatticeConfig 2 L → ℝ := fun t U => flux a τ d κ t U + ∑ s ∈ range t, leak a τ d κ (s + 1) U with hF
  have cF : ∀ t, Continuous (F t) := fun t => (continuous_flux a κ t).add (continuous_finsetSum _ fun s _ => continuous_leak a κ _)
  have e : (fun U => (∑ t ∈ range r, F t U) / r) = (r : ℝ)⁻¹ • ∑ t ∈ range r, F t := by
    funext U; rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, div_eq_inv_mul]
  have hr0 : (r : ℝ) ≠ 0 := by positivity
  show _ =ᵐ[_] (wilsonLaw L β)[fun U => (∑ t ∈ range r, F t U) / r | grid L r]
  rw [e]
  have ha : ∀ᵐ U ∂(wilsonLaw L β), ∀ t ∈ range r, ((wilsonLaw L β)[flux a τ d κ 0 | grid L r]) U = ((wilsonLaw L β)[F t | grid L r]) U :=
    (ae_ball_iff (range r).countable_toSet).mpr fun t ht => wall_after_blocking hL hβ hτ hκ a hr (mem_range.mp ht)
  filter_upwards [ha, condExp_smul (μ := wilsonLaw L β) (r : ℝ)⁻¹ (∑ t ∈ range r, F t) (grid L r),
    condExp_finsetSum (s := range r) (μ := wilsonLaw L β) (fun t _ => ic (cF t)) (grid L r)] with U u1 u2 u3
  rw [u2, Pi.smul_apply, u3, Finset.sum_apply, ← Finset.sum_congr rfl u1, sum_const, card_range, nsmul_eq_mul, smul_eq_mul]
  field_simp

end Lattice

end RH.SharedLink

end
