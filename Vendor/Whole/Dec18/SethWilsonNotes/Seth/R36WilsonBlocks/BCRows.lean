import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCStable
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.BCInterface

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
open StatementsV3 R35.Spokes

namespace R35.Block

private theorem family_signed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {n : ℕ} (K : Fin n → Submodule ℝ E) (hn : 8 ≤ n)
    {c : ℝ} (hc : 0 ≤ c) (hK : ∀ i, IsClosed (K i : Set E))
    (hE : ∀ i j, i ≠ j → ¬ Apart i j → Edge (K i) (K j) c)
    (hR : ∀ i j, Apart i j → Red (K i) (K j)) : SignedBound K (1 - 2 * c) := by
  intro x
  refine cycle_lower hn (fun i => ‖lossMap K i x‖ ^ 2)
    (fun i j => ⟪lossMap K i x, lossMap K j x⟫) hc (fun _ => sq_nonneg _)
    (fun _ => real_inner_self_eq_norm_sq _) (fun i j ha => (hR i j ha).nonneg x) ?_
  intro i j hij ha
  have hpair : -c * ‖lossMap K i x‖ * ‖lossMap K j x‖ ≤ ⟪lossMap K i x, lossMap K j x⟫ :=
    edge_product (hK i) (hK j) hc (hE i j hij ha) x
  linarith only [hpair, mul_nonneg hc (sq_nonneg (‖lossMap K i x‖ - ‖lossMap K j x‖))]

variable {n h : ℕ} [NeZero (n * h)] (d : Fin 4) (β : ℝ)
local notation "W" => Space (n * h)
local notation "T" => ZMod (n * h)

private theorem family_unit (K : Fin n → Submodule ℝ W) (hn : 8 ≤ n) (hh : 2 ≤ h)
    {ρ : ℝ} (hρ : 0 < ρ) (hsigned : SignedBound K ρ)
    (hb : ∀ i, exterior (n := n) (h := h) d β i ≤ K i)
    (hv : ∀ t, VacuumOn d β K t)
    (x : meanZero d β (0 : T)) (y : meanZero d β ((4 * h : ℕ) : T))
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |⟪(x.val.val : W), y.val.val⟫| ≤ 1 - 2 * ρ / 4 := by
  have hs : ((active hn).card : ℝ) ≤ 4 := by exact_mod_cast active_le hn
  have hx' (i : Fin n) (hm : ¬Hits h i 0) : x.val.val ∈ K i :=
    hb i (boundary_le_exterior d β hm x.val.property)
  have hy' (i : Fin n) (hm : ¬Hits h i ((4 * h : ℕ) : T)) : y.val.val ∈ K i :=
    hb i (boundary_le_exterior d β hm y.val.property)
  refine compare_abs K (x := x.val.val) (y := y.val.val) hx hy (active hn)
    (by norm_num : (0 : ℝ) < 4) hs ?_ ?_ hρ hsigned (hv _ x) (hv _ y)
  · intro i
    by_cases hi : Hits h i 0
    · exact Or.inr (hy' i (no_both hn hh hi))
    · exact Or.inl (hx' i hi)
  · intro i hi
    exact ⟨hx' i (outside hn hh hi).1, hy' i (outside hn hh hi).2⟩

/-- The row bound for a closed family containing the block exteriors and
whose common fixed vectors are orthogonal to centered row observables. -/
theorem family_norm (K : Fin n → Submodule ℝ W) (hn : 8 ≤ n) (hh : 2 ≤ h)
    {c : ℝ} (hc : 0 ≤ c) (hs : c < 1 / 2) (hK : ∀ i, IsClosed (K i : Set W))
    (hE : ∀ i j, i ≠ j → ¬ Apart i j → Edge (K i) (K j) c)
    (hR : ∀ i j, Apart i j → Red (K i) (K j))
    (hb : ∀ i, exterior (n := n) (h := h) d β i ≤ K i)
    (hv : ∀ t, VacuumOn d β K t) :
    ‖rowTransfer d β (0 : T) ((4 * h : ℕ) : T)‖ ≤ 1 / 2 + c := by
  have hnonneg : 0 ≤ 1 / 2 + c := by positivity
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hnonneg
  intro y hy
  let z := rowTransfer d β (0 : T) ((4 * h : ℕ) : T) y
  change ‖z‖ ≤ _
  by_cases hz : z = 0
  · simpa [hz] using hnonneg
  have hp := norm_pos_iff.mpr hz
  let x := ‖z‖⁻¹ • z
  have hx : ‖x‖ = 1 := by
    unfold x
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have hρ : 0 < 1 - 2 * c := by linarith only [hs]
  have ht := family_unit d β K hn hh hρ (family_signed K hn hc hK hE hR) hb hv x y hx hy
  rw [← transfer_pair d β _ _ x.val y.val] at ht
  change |⟪x, z⟫| ≤ _ at ht
  unfold x at ht
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hp.ne',
    abs_of_pos hp] at ht
  linarith only [ht]

end R35.Block
