import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutLocal
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterRows
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterCap

-- PORT: the project builds every module with maxSynthPendingDepth = 3 (leanOptions of its lakefile.toml)
set_option maxSynthPendingDepth 3
set_option autoImplicit false
set_option maxHeartbeats 240000

open StatementsV3 R35.Spokes YMIRBasin.ConcreteLink
open scoped RealInnerProductSpace

noncomputable section
namespace R35.Cut

variable {L : ℕ}

/-- A continuous extension of row data. Only the links in the given
spatial row are used to read the observed face. -/
private def liftRow (s : ZMod L) (W : Slice 0 s) : LatticeConfig 2 L := fun y i =>
  if hy : y 0 = s then if hi : i ≠ 0 then W ⟨y,hy⟩ ⟨i,hi⟩ else 1 else 1

private theorem continuous_lift (s : ZMod L) : Continuous (liftRow s) := by
  refine continuous_pi fun y => continuous_pi fun i => ?_
  unfold liftRow
  by_cases hy : y 0 = s
  · by_cases hi : i ≠ 0
    · simp only [dif_pos hy, dif_pos hi]
      exact (continuous_apply (⟨i,hi⟩ : {j : Fin 4 // j ≠ 0})).comp (continuous_apply (⟨y,hy⟩ : {z : LatticeSite L // z 0 = s}))
    · simp only [dif_pos hy, dif_neg hi]
      exact continuous_const
  · simp only [dif_neg hy]
    exact continuous_const

def rowFace (x : LatticeSite L) (a b : Fin 4) : C(Slice 0 (x 0), ℝ) :=
  ⟨fun W => contribution (liftRow (x 0) W) (x,a,b),
    (continuous_contribution (x,a,b)).comp (continuous_lift (x 0))⟩

private theorem face_row (x : LatticeSite L) {a b : Fin 4} (ha : 0 < a) (hab : a < b)
    (k : Link L) (hk : k ∈ plaqLinks x a b) : k.1 0 = x 0 ∧ k.2 ≠ 0 := by
  have hb := ha.trans hab
  simp only [plaqLinks, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp [latticeShift, ha.ne', hb.ne']

theorem probe_rowFace (x : LatticeSite L) {a b : Fin 4} (ha : 0 < a) (hab : a < b)
    (U : LatticeConfig 2 L) : probe (rowFace x a b) U = contribution U (x,a,b) := by
  apply contribution_congr (q := (x,a,b))
  intro k hk
  obtain ⟨hy,hi⟩ := face_row x ha hab k hk
  simp only [liftRow, dif_pos hy, dif_pos hi, restrictTime]

theorem rowFace_gauge (x : LatticeSite L) {a b : Fin 4} (ha : 0 < a) (hab : a < b)
    (g : LatticeSite L → SUN 2) (U : LatticeConfig 2 L) :
    probe (rowFace x a b) (gaugeTransform g U) = probe (rowFace x a b) U := by
  simp only [probe_rowFace x ha hab, contribution, hol, YMCentre.Compactified.halfReTr,
    trace_plaquette_gaugeTransform]

private theorem four_links (x : LatticeSite L) (a b : Fin 4) :
    (plaqLinks x a b).card ≤ 4 := by
  unfold plaqLinks
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (Finset.card_insert_le _ _).trans
  simp

variable [NeZero L]

/-- Matrix entries on the original Wilson row spaces, with both constant
parts projected out. Only the first row probe needs a bounded support. -/
theorem patch_entry (β : ℝ) {s t : ZMod L} {m : ℕ} (A : Finset (Link L)) (hm : A.card ≤ m)
    (ha : ∀ k ∈ A, k.1 0 = s) (F : C(Slice 0 s, ℝ)) (hF : Supports A (probe F))
    (J : C(Slice 0 t, ℝ)) :
    |⟪vector β F, centeredTransfer 0 β s t (vector β J)⟫| ≤
      localCap β m (lag s t) * ‖vector β (subtractMean β F)‖ * ‖vector β (subtractMean β J)‖ := by
  have hp : Supports A (probe (subtractMean β F)) := by
    intro U V h
    simpa only [probe, subtractMean, ContinuousMap.coe_mk, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, ContinuousMap.one_apply] using
      congrArg (· - rowMean β F • (1:ℝ)) (hF U V h)
  rw [centered_pair, vector_norm, vector_norm]
  exact patch_row β s t A hm ha (probe (subtractMean β F)).continuous hp
    (subtractMean β J) (subtract_zero β F) (subtract_zero β J)

theorem plaquette_entry (β : ℝ) (x : LatticeSite L) {a b : Fin 4} (ha : 0 < a)
    (hab : a < b) {t : ZMod L} (J : C(Slice 0 t, ℝ)) :
    |⟪vector β (rowFace x a b), centeredTransfer 0 β (x 0) t (vector β J)⟫| ≤
      localCap β 4 (lag (x 0) t) * ‖vector β (subtractMean β (rowFace x a b))‖ *
        ‖vector β (subtractMean β J)‖ := by
  refine patch_entry β _ (four_links x a b) (fun k hk => (face_row x ha hab k hk).1)
    (rowFace x a b) ?_ J
  intro U V h
  rw [probe_rowFace x ha hab, probe_rowFace x ha hab]
  exact contribution_congr (q := (x,a,b)) h

theorem plaquette_first (β : ℝ) {s t : ZMod L} (h : s ≠ t) :
    localCap β 4 (lag s t) ≤ Real.tanh (48 * |β|) := by
  apply (localCap_first β 4 (lag_pos h)).trans_eq
  congr 1
  push_cast
  ring

end R35.Cut
