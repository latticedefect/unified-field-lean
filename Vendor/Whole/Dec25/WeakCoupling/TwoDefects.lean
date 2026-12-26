import Vendor.Whole.Dec25.WeakCoupling.WallTwist
import Vendor.Whole.Dec25.ToricCode.SheetHole

/-!
# The loop that does not close, and the defect of the box

Tom, 2026-12-25, on the loop beside a column that opens by one plaquette at each depth (`WallTwist`): "that's the defect"; "only if you have phase closure you get to travel at the speed of the
lattice light".

The tree has two things called a defect. One is the loop that fails to close. The other is `RH.OneBox.boxDefect 2 β L₀`: how much a box still notices that it was doubled. The gap follows at a coupling
`β` as soon as one box has `boxDefect < 1/80` (`uniformGap_of_smallBox`). They run against each other: the box passes its test only when the loop in it no longer closes.

* **`loop_is_wilson`**: closed by the wall's own link, the loop of `WallTwist` is the Wilson loop of sides `1` and `t` that stands on the wall.
* **`loop_open_of_box`**: if the box at `L₀` has defect below `1/80`, the loop of side `L₀` on the side `2L₀` has mean `|½tr| ≤ 5/16`, at every coupling. Used by name: `ToricCode.wilson_le_boxDefect`.
* **`rect_open`**: a loop of sides `R`, `T` opens on the average by at most `(RT)²` times what one plaquette opens (`rect_grow`, `rect_row`).
* **`box_side_ge`**: so a box that passes has `β < 256 · L₀⁸`, and `β < 256 · L₀⁴` when its side is a power of two (`box_side_ge_two_pow`, on ym_gap's doubling of loops). The bound in the tree was
  `log β ≤ 1000 · L₀⁵` (`FixedBox.log_le_of_small`).

What is not here. The other direction: that the box passes once the loop has opened. It cannot come from the opening alone, which the light of U(1) also has: its loops open by their fluctuations and
nothing leaks from its flux (`slip_commute`). What has to be used is the part of the opening that does not commute. The side a box needs is expected to grow like an exponential of `β`; these bounds
are powers. No gap at weak coupling follows.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SharedLink

open MeasureTheory ProbabilityTheory StatementsV3 YMCentre.Toy2D RH.ScaleSplit Filter Topology Finset
open YMCentre.StrongCoupling (updateLink shiftBack otherDir otherDir_ne latticeShift_shiftBack shiftBack_latticeShift)
open YMCentre.Compactified (halfReTr)
open RH.WeakCoupling (lineHol continuous_lineHol along along_shift)
open RH.ToricCode (rowHol rectHol wilsonExpectation_rect re_rect_pubEquiv rectHol_one wilson_le_boxDefect)
open RH.OneBox (boxDefect SmallBox)
open YangMills (timeAxis Axis)
open YangMills.WilsonDoubling (coreHaar rect loopValue)
open RH.OpenaiLawBridge

/-! ### The loop is a Wilson loop -/

section Loop

variable {L : ℕ} [NeZero L] {β : ℝ}

lemma along_single (y : LatticeSite L) (ν : Fin 4) (k : ℕ) : y + Pi.single ν (k : ZMod L) = along y ν k := by
  funext i
  by_cases hi : i = ν
  · subst hi; rw [along_self]; simp
  · rw [along_ne _ hi]; simp [Pi.single_eq_of_ne hi]

/-- **The loop that opens is a Wilson loop**: closed by the wall's own link, the loop beside a column at the depth `t` is the rectangle of sides `1` and `t` that stands on the wall. -/
theorem loop_is_wilson (y : LatticeSite L) (τ d : Fin 4) (k : Fin 3) (t : ℕ) (U : LatticeConfig 2 L) :
    c0 (loopAt y τ d k t U * U y (otherDir d k)) = c0 (rectHol U y (otherDir d k) τ 1 t) := by
  have e : rectHol U y (otherDir d k) τ 1 t = U y (otherDir d k) * loopAt y τ d k t U := by
    have h0 : ∀ x : LatticeSite L, rowHol U x (otherDir d k) 1 = U x (otherDir d k) := fun x => by simp [rowHol]
    rw [rectHol, h0, h0, along_single y τ t, along_single y (otherDir d k) 1, rowHol_eq_line, rowHol_eq_line, loopAt, join, colSite_end]
    have h1 : along y (otherDir d k) 1 = latticeShift y (otherDir d k) := by rw [← along_single]; simp [latticeShift]
    rw [h1]; simp only [carry]; group
  rw [e, half_comm]

/-- Read the other way round, the rectangle is its inverse. -/
lemma rect_swap (U : LatticeConfig 2 L) (x : LatticeSite L) (μ ν : Fin 4) (R T : ℕ) : rectHol U x ν μ T R = (rectHol U x μ ν R T)⁻¹ := by
  simp only [rectHol]; group

/-- One more column: the rectangle grows by a rectangle of width one, carried along the bottom. -/
lemma rect_grow (U : LatticeConfig 2 L) (x : LatticeSite L) (μ ν : Fin 4) (R T : ℕ) :
    rectHol U x μ ν (R + 1) T = rowHol U x μ R * rectHol U (x + Pi.single μ (R : ZMod L)) μ ν 1 T * (rowHol U x μ R)⁻¹ * rectHol U x μ ν R T := by
  have e1 : x + Pi.single μ ((R + 1 : ℕ) : ZMod L) = x + Pi.single μ (R : ZMod L) + Pi.single μ ((1 : ℕ) : ZMod L) := by
    rw [add_assoc, ← Pi.single_add]; push_cast; rfl
  have e2 : x + Pi.single μ (R : ZMod L) + Pi.single ν (T : ZMod L) = x + Pi.single ν (T : ZMod L) + Pi.single μ (R : ZMod L) := add_right_comm _ _ _
  simp only [rectHol, e1, e2, rowHol, Nat.cast_zero, Pi.single_zero, add_zero, one_mul]
  group

/-- A row of rectangles of width one: `1 - ½tr` of the whole is at most `R` times the sum. -/
lemma rect_row (U : LatticeConfig 2 L) (x : LatticeSite L) (μ ν : Fin 4) (R T : ℕ) :
    1 - c0 (rectHol U x μ ν R T) ≤ R * ∑ i ∈ range R, (1 - c0 (rectHol U (x + Pi.single μ (i : ZMod L)) μ ν 1 T)) := by
  induction R with
  | zero =>
    have : rectHol U x μ ν 0 T = 1 := by simp [rectHol, rowHol]
    rw [this]; simp [c0]
  | succ R ih =>
    rw [rect_grow, Finset.sum_range_succ]
    set P := rowHol U x μ R * rectHol U (x + Pi.single μ (R : ZMod L)) μ ν 1 T * (rowHol U x μ R)⁻¹ with hP
    have hc : c0 P = c0 (rectHol U (x + Pi.single μ (R : ZMod L)) μ ν 1 T) := by rw [hP, c0_conj]
    rw [← hc]
    rcases Nat.eq_zero_or_pos R with h0 | h0
    · subst h0
      have : rectHol U x μ ν 0 T = 1 := by simp [rectHol, rowHol]
      rw [this]; simp
    · have hR : (0 : ℝ) < R := by exact_mod_cast h0
      have h := chain_step (t := (R : ℝ)) P (rectHol U x μ ν R T)
      refine le_of_mul_le_mul_left (h.trans ?_) hR
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left ih (by positivity : (0 : ℝ) ≤ (R : ℝ) + 1)]

lemma continuous_rowHol (x : LatticeSite L) (μ : Fin 4) (R : ℕ) : Continuous fun U : LatticeConfig 2 L => rowHol U x μ R := by
  simp only [rowHol_eq_line]; exact continuous_lineHol μ R x

lemma continuous_rectHol (x : LatticeSite L) (μ ν : Fin 4) (R T : ℕ) : Continuous fun U : LatticeConfig 2 L => rectHol U x μ ν R T :=
  (((continuous_rowHol _ _ _).mul (continuous_rowHol _ _ _)).mul (continuous_rowHol _ _ _).inv).mul (continuous_rowHol _ _ _).inv

/-- How far the rectangle has opened, on the average. -/
def opening (β : ℝ) (x : LatticeSite L) (μ ν : Fin 4) (R T : ℕ) : ℝ := ∫ U, (1 - c0 (rectHol U x μ ν R T)) ∂(wilsonLaw L β)

lemma opening_int (β : ℝ) (x : LatticeSite L) (μ ν : Fin 4) (R T : ℕ) : Integrable (fun U => 1 - c0 (rectHol U x μ ν R T)) (wilsonLaw L β) :=
  ic (continuous_const.sub (continuous_c0.comp (continuous_rectHol x μ ν R T)))

lemma opening_eq (β : ℝ) (x : LatticeSite L) (μ ν : Fin 4) (R T : ℕ) : opening β x μ ν R T = 1 - ∫ U, c0 (rectHol U x μ ν R T) ∂(wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  have h : Integrable (fun U => c0 (rectHol U x μ ν R T)) (wilsonLaw L β) := ic (continuous_c0.comp (continuous_rectHol x μ ν R T))
  rw [opening, integral_sub (integrable_const _) h]; simp

lemma opening_row (β : ℝ) (x : LatticeSite L) (μ ν : Fin 4) (R T : ℕ) {B : ℝ} (hB : ∀ i : ℕ, opening β (x + Pi.single μ (i : ZMod L)) μ ν 1 T ≤ B) :
    opening β x μ ν R T ≤ (R : ℝ) ^ 2 * B := by
  have h1 : opening β x μ ν R T ≤ ∫ U, (R : ℝ) * ∑ i ∈ range R, (1 - c0 (rectHol U (x + Pi.single μ (i : ZMod L)) μ ν 1 T)) ∂(wilsonLaw L β) :=
    integral_mono (opening_int β x μ ν R T) ((integrable_finsetSum _ fun i _ => opening_int β _ μ ν 1 T).const_mul _) fun U => rect_row U x μ ν R T
  rw [integral_const_mul, integral_finsetSum _ fun i _ => opening_int β _ μ ν 1 T] at h1
  have h2 : ∑ i ∈ range R, opening β (x + Pi.single μ (i : ZMod L)) μ ν 1 T ≤ R * B := by
    refine (Finset.sum_le_sum fun i _ => hB i).trans (le_of_eq ?_)
    rw [Finset.sum_const, card_range, nsmul_eq_mul]
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) R)
  calc _ ≤ _ := h1
    _ ≤ _ := h3
    _ = _ := by ring

lemma opening_swap (β : ℝ) (x : LatticeSite L) (μ ν : Fin 4) (R T : ℕ) : opening β x μ ν R T = opening β x ν μ T R := by
  unfold opening
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  show 1 - c0 (rectHol U x μ ν R T) = 1 - c0 (rectHol U x ν μ T R)
  rw [rect_swap U x μ ν R T, c0_inv]

/-- **How far a loop has opened, on the average**: at most the square of its area, in units of what one plaquette opens. -/
theorem rect_open (β : ℝ) (x : LatticeSite L) {μ ν : Fin 4} (h : μ ≠ ν) (R T : ℕ) :
    opening β x μ ν R T ≤ (R : ℝ) ^ 2 * ((T : ℝ) ^ 2 * (1 - meanFull L β 0 0 1)) := by
  refine opening_row β x μ ν R T fun i => ?_
  rw [opening_swap]
  refine opening_row β _ ν μ T 1 fun j => le_of_eq ?_
  rw [opening_eq, ← meanFull_eq (L := L) β (x + Pi.single μ (i : ZMod L) + Pi.single ν (j : ZMod L)) h.symm, meanFull]
  simp only [rectHol_one]

end Loop

/-! ### The box passes its test only when the loop in it has opened -/

section Box

variable {l : ℕ+} {β : ℝ}

/-- **The box's defect bounds the loop**: on the side `2L₀`, if the box at `L₀` has defect below `1/80` (the test that gives the gap), the loop of side `L₀` has opened: `|⟨½tr⟩| ≤ 5/16`, at every
coupling. -/
theorem loop_open_of_box {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (hl : l.val = 2 * L₀) (hβ : 0 ≤ β) (h : boxDefect 2 β L₀ < 1 / 80) (x : LatticeSite (l : ℕ)) {μ ν : Fin 4} (hμ : μ ≠ ν) :
    |∫ U, c0 (rectHol U x μ ν L₀ L₀) ∂(wilsonLaw (l : ℕ) β)| ≤ 5 / 16 := by
  have hw := wilson_le_boxDefect hL₀ hl hβ (i := 0) (by decide) 1 1 L₀ L₀ (by omega) (by omega) le_rfl
  have hD0 := RH.YmChainJoins.boxDefect_nonneg (N := 2) hβ hL₀
  rw [loop_mean x hμ L₀, loopValue]
  refine hw.trans ?_
  have hL : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  have e : ((L₀ : ℝ) * L₀) / (((l.val : ℕ) : ℝ) * ((l.val : ℕ) : ℝ)) = 1 / 4 := by rw [hl]; push_cast; field_simp; norm_num
  rw [e]
  set D := boxDefect 2 β L₀
  have hq : D ^ 2 / (1 - D) ≤ (1 / 8 : ℝ) ^ 4 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hq0 : 0 ≤ D ^ 2 / (1 - D) := div_nonneg (sq_nonneg _) (by linarith)
  have r4 : ∀ a : ℝ, 0 ≤ a → (a ^ 4) ^ (1 / 4 : ℝ) = a := fun a ha => by
    rw [← Real.rpow_natCast a 4, ← Real.rpow_mul ha]; norm_num
  have h1 : (D ^ 2 / (1 - D)) ^ (1 / 4 : ℝ) ≤ 1 / 8 := (Real.rpow_le_rpow hq0 hq (by norm_num)).trans_eq (r4 _ (by norm_num))
  have h2 : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ 3 / 2 := (Real.rpow_le_rpow (by norm_num) (by norm_num : (4 : ℝ) ≤ (3 / 2) ^ 4) (by norm_num)).trans_eq (r4 _ (by norm_num))
  have h3 : 0 ≤ (D ^ 2 / (1 - D)) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hq0 _
  nlinarith

/-- **The size of the box that can pass**: a box with defect below `1/80` has `β < 256 · L₀⁸`. -/
theorem box_side_ge {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (hβ : 0 < β) (h : boxDefect 2 β L₀ < 1 / 80) : β < 256 * (L₀ : ℝ) ^ 8 := by
  by_contra hc
  push Not at hc
  let l : ℕ+ := ⟨2 * L₀, by omega⟩
  have h1 := loop_open_of_box (l := l) hL₀ rfl hβ.le h 0 (show (0 : Fin 4) ≠ 1 by decide)
  have h2 := rect_open (L := (l : ℕ)) β 0 (show (0 : Fin 4) ≠ 1 by decide) L₀ L₀
  rw [opening_eq] at h2
  have hm := meanPlaquette_ge (L := (l : ℕ)) hβ 0 (show (0 : Fin 4) ≠ 1 by decide)
  have hL : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  have hs : 16 * (L₀ : ℝ) ^ 4 ≤ √β := Real.le_sqrt_of_sq_le (by nlinarith [hc])
  have h3 : (L₀ : ℝ) ^ 2 * ((L₀ : ℝ) ^ 2 * (8 / √β)) ≤ 1 / 2 := by
    rw [show (L₀ : ℝ) ^ 2 * ((L₀ : ℝ) ^ 2 * (8 / √β)) = 8 * (L₀ : ℝ) ^ 4 / √β by ring, div_le_iff₀ (by positivity)]; linarith
  have h4 : (L₀ : ℝ) ^ 2 * ((L₀ : ℝ) ^ 2 * (1 - meanFull (l : ℕ) β 0 0 1)) ≤ (L₀ : ℝ) ^ 2 * ((L₀ : ℝ) ^ 2 * (8 / √β)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)) (sq_nonneg _)
  have h5 := (abs_le.mp h1).2
  linarith

/-- **For a box whose side is a power of two**: `β < 256 · L₀⁴`. -/
theorem box_side_ge_two_pow {k : ℕ} (hk : 1 ≤ k) (hβ : 0 < β) (h : boxDefect 2 β (2 ^ k) < 1 / 80) : β < 256 * ((2 : ℝ) ^ k) ^ 4 := by
  by_contra hc
  push Not at hc
  have hL₀ : 2 ≤ 2 ^ k := by calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hk
  let l : ℕ+ := ⟨2 * 2 ^ k, by positivity⟩
  have h1 := loop_open_of_box (l := l) hL₀ rfl hβ.le h 0 (show (0 : Fin 4) ≠ 1 by decide)
  rw [loop_mean 0 (by decide) (2 ^ k)] at h1
  have h2 := loop_pow (l := l) (β := β) rfl k (by omega)
  have e1 : |meanFull (l : ℕ) β 0 0 1| = loopValue l (coreHaar (suGroup 1)) β 0 timeAxis 1 1 := by
    rw [← loop_mean (l := l) (β := β) 0 (show (0 : Fin 4) ≠ 1 by decide) 1, meanFull]
    simp only [rectHol_one]
  rw [← e1] at h2
  have hm := meanPlaquette_ge (L := (l : ℕ)) hβ 0 (show (0 : Fin 4) ≠ 1 by decide)
  set N : ℝ := (4 : ℝ) ^ k with hN
  have N1 : 1 ≤ N := one_le_pow₀ (by norm_num)
  have eN : ((2 : ℝ) ^ k) ^ 4 = N ^ 2 := by rw [hN, ← pow_mul, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
  have hs : 16 * N ≤ √β := Real.le_sqrt_of_sq_le (by rw [eN] at hc; nlinarith)
  have hq : 8 / √β ≤ 1 / (2 * N) := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  set m := meanFull (l : ℕ) β 0 0 1
  have hb := one_add_mul_le_pow (a := m - 1) (by have : 1 / (2 * N) ≤ 1 := by { rw [div_le_one (by linarith)]; linarith }
                                                 linarith) (4 ^ k)
  have e : ((4 ^ k : ℕ) : ℝ) = N := by push_cast; rfl
  rw [e, add_sub_cancel] at hb
  have h3 : N * (m - 1) ≥ -(1 / 2) := by
    have h4 := mul_le_mul_of_nonneg_left (by linarith : -(1 / (2 * N)) ≤ m - 1) (by linarith : (0 : ℝ) ≤ N)
    have h5 : N * -(1 / (2 * N)) = -(1 / 2) := by field_simp
    linarith
  have h6 : m ^ 4 ^ k ≤ |m| ^ 4 ^ k := by rw [← abs_pow]; exact le_abs_self _
  linarith

end Box

end RH.SharedLink

end
