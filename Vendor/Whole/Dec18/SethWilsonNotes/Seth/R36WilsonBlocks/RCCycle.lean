import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.RCCost
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.RCCharge

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped RealInnerProductSpace
noncomputable section
namespace R35.Block

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {n : ℕ} (K : Fin n → Submodule ℝ E)

def FarSquare : Prop := ∀ i j, Apart i j → ∀ x : E,
    ⟪lossMap K i x, lossMap K j x⟫ = ‖lossMap K j (lossMap K i x)‖ ^ 2

open Classical in
theorem cycle_compensated (hn : 8 ≤ n) {c d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/2)
    (hf : FarSquare K) (hx : Compensated K c) (x : E) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i)
    (hr : ∀ i j, i ≠ j → ¬ Apart i j → c * coeff (w i) (w j) ≤ d * (w i*w j)) :
    (1-2*d) * (∑ i, (w i * ‖lossMap K i x‖)^2) ≤
      ∑ i, ∑ j, coeff (w i) (w j) * ⟪lossMap K i x,lossMap K j x⟫ := by
  let u i := lossMap K i x
  let b i j := coeff (w i) (w j) * ⟪u i,u j⟫
  let p i j := 3/4 * (w i * ‖lossMap K (rescue i j) (u i)‖)^2
  have hfar (i j) (h : Apart i j) : 0 ≤ b i j := by
    unfold b u
    rw [hf i j h]
    exact mul_nonneg (coeff_pos _ _) (sq_nonneg _)
  refine charged_cycle hn _ b (fun i j => if i ≠ j ∧ ¬ Apart i j then p i j else 0)
    hd (fun _ => sq_nonneg _) ?_ hfar ?_ ?_ ?_ ?_
  · intro i
    unfold b u coeff
    rw [real_inner_self_eq_norm_sq]
    ring
  · intro i j
    split
    · unfold p
      positivity
    · exact le_rfl
  · intro i j hij
    apply if_neg
    exact fun h => hij.elim h.1 h.2
  · intro i
    refine rescue_sum hn i (p i) (b i) (hfar i) ?_
    intro j hij ha
    unfold p b u
    rw [hf i _ (rescue_apart hn hij ha), mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (coeff_floor _ _) (sq_nonneg _)
  · intro i j hij ha
    rw [if_pos (And.intro hij ha), if_pos (show j ≠ i ∧ ¬ Apart j i from
      ⟨Ne.symm hij, fun h => ha h.symm⟩)]
    exact edge_budget (hw i) (hw j) hd' (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
      (sq_nonneg _) (hr i j hij ha) (hx i j hij ha x _ _ (hw i) (hw j))

theorem signed_compensated (hn : 8 ≤ n) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1/2)
    (hf : FarSquare K) (hx : Compensated K c) :
    SignedBound K (1-2*c) := by
  intro x
  have he := cycle_compensated K hn hc hc' hf hx x (fun _ => 1) (fun _ => one_pos)
    (by intros; simp [coeff])
  simpa [coeff] using he

theorem weighted_compensated (hn : 8 ≤ n) {t : ℝ} (ht : 0 < t)
    (hf : FarSquare K) (hx : Compensated K (stepC (t^2)))
    (s m : ℕ) (x : E) :
    let w := tilt t s m (n := n)
    let u := fun i => lossMap K i x
    ‖∑ i, w i • u i‖ ^ 2 ≤ 2 * ⟪∑ i, u i, ∑ i, (w i)^2 • u i⟫ := by
  intro w u
  have hs := cycle_compensated K hn (by norm_num : (0:ℝ) ≤ 1/2) le_rfl hf hx x w
    (tilt_pos ht.le s m) (by
      intro i j _ h
      unfold coeff w
      linarith only [tilt_budget ht.le s m i j h])
  let b (i j : Fin n) := coeff (w i) (w j) * ⟪u i, u j⟫
  have hb : 0 ≤ ∑ i, ∑ j, b i j := by
    norm_num at hs
    exact hs
  have he : (∑ i, ∑ j, b i j) =
      ⟪∑ i, (w i)^2 • u i, ∑ i, u i⟫ + ⟪∑ i, u i, ∑ i, (w i)^2 • u i⟫ -
      ⟪∑ i, w i • u i, ∑ i, w i • u i⟫ := by
    simp only [sum_inner]
    simp only [inner_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [b, coeff, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [he, real_inner_comm (∑ i, u i) (∑ i, (w i)^2 • u i), ← two_mul,
    real_inner_self_eq_norm_sq] at hb
  exact sub_nonneg.mp hb

end R35.Block
