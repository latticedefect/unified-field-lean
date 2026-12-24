import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutLag
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutOdd
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterDense
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutLoss
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterLoss
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutBase
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutOffsets
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterVacuum
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterCap
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutSupport
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutExchange
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutLayer
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterRows
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutCollar
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutBoundary
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutSlab
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterCriterion
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutVolume
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutProduct
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutSign
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutCovariance
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutAnti
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutWeighted
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutTriple
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutAffinity
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutEstimate
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterPair
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutLocal
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterFinite
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterProjection
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CutPlaquette
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterCycle
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterSigned
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterScale
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35CenteredWilson.CenterOverlap

set_option autoImplicit false
open StatementsV3 R35.Spokes R35.Cut Filter YMIRBasin.ConcreteLink
open scoped RealInnerProductSpace Topology

noncomputable section
namespace R35.CenterAudit

section
variable {L : ℕ} [NeZero L] (β : ℝ) (s t : ZMod L) (d : Fin 4)

-- Physical matrix entries, time direction, constant removal and dense criterion.
example (u : meanZero d β t) : (rowTransfer d β s t u).val =
    centeredTransfer d β s t u.val := row_apply d β s t u

example : centeredTransfer d β s t (unitRow d β t) = 0 :=
  centered_unit d β s t

example (F : C(Slice d s, ℝ)) (J : C(Slice d t, ℝ)) :
    ⟪vector β F, centeredTransfer d β s t (vector β J)⟫ =
      wilsonExpectation 2 L β (fun U => probe F U * probe J U) -
      wilsonExpectation 2 L β (probe F) * wilsonExpectation 2 L β (probe J) :=
  centered_entry d β F J

example : ‖rowTransfer d β s t‖ = ‖centeredTransfer d β s t‖ :=
  row_norm d β s t

example {c : ℝ} (hc : 0 ≤ c) : ‖rowTransfer d β s t‖ ≤ c ↔
    ∀ F : C(Slice d s, ℝ), ∀ J : C(Slice d t, ℝ), rowMean β F = 0 → rowMean β J = 0 →
      |wilsonExpectation 2 L β (fun U => probe F U * probe J U)| ≤ c *
      Real.sqrt (wilsonExpectation 2 L β (fun U => probe F U ^ 2)) *
      Real.sqrt (wilsonExpectation 2 L β (fun U => probe J U ^ 2)) :=
  row_criterion d β s t hc

-- Both time arcs and one shared Wilson law for the two marks.
example (i : Fin (lag s t)) : (Cut.boundary (slab s t i)).card = 6 * L ^ 3 :=
  slab_card_eq s t i

example (i j : Fin (lag s t)) (h : i ≠ j) :
    Disjoint (Cut.boundary (slab s t i)) (Cut.boundary (slab s t j)) :=
  slab_disjoint s t i j h

example (F : C(Slice 0 s, ℝ)) (J : C(Slice 0 t, ℝ)) :
    wilsonExpectation 2 L β (fun U => probe F U * probe J U) - rowMean β F * rowMean β J =
      average β (fun p => product β (slab s t) p * diff (probe F) p * diff (probe J) p) :=
  signed_product β (slab s t) (slab_disjoint s t) (probe F).continuous (probe J).continuous
    (fun i => slab_source s t i F) (fun i => slab_target s t i J)

example (F : C(Slice 0 s, ℝ)) (J : C(Slice 0 t, ℝ)) :
    wilsonExpectation 2 L β (fun U => probe F U * probe J U) - rowMean β F * rowMean β J =
      wilsonExpectation 2 L β (fun U => predictor β (slab s t) (probe F) U * probe J U) :=
  predictor_identity β (slab s t) (slab_disjoint s t) (probe F).continuous (probe J).continuous
    (fun i => slab_source s t i F) (fun i => slab_target s t i J)

example (F : C(Slice 0 s, ℝ)) :
    retained β (slab s t) (probe F) -
      triple β (fun q => cycleSum (signedMark β (slab s t) (probe F)) q ^ 2) / 3 =
      wilsonExpectation 2 L β (fun U => predictor β (slab s t) (probe F) U ^ 2) :=
  predictor_square β (slab s t) (probe F).continuous

example (F : C(Slice 0 s, ℝ)) :
    wilsonExpectation 2 L β (fun U => predictor β (slab s t) (probe F) U * probe F U) =
      retained β (slab s t) (probe F) :=
  predictor_self β (slab s t) (slab_disjoint s t) (probe F).continuous (fun i => slab_source s t i F)

example :
    2 * average β (fun p => (1 - product β (slab s t) p)^2) ≤
      ∑ i, affinity β (slab s t i) :=
  affinity_square_sharp β (slab s t) (slab_disjoint s t)

example {c : ℝ} (hc : 0 ≤ c) (h : SourceTest β s t c) (F : C(Slice 0 s, ℝ))
    (hz : rowMean β F = 0) {D : ℝ} (hd : ∀ U V, |F U - F V| ≤ D) :
    2 * (1 - c) * wilsonExpectation 2 L β (fun U => probe F U ^ 2) ≤
      D ^ 2 * ∑ i, affinity β (slab s t i) :=
  necessary_overlap β s t hc h F hz hd

-- Quantifiers and scope of the finite-volume estimates.
example {c : ℝ} (hc : 0 ≤ c) (h : SourceTest β s t c) :
    ‖rowTransfer 0 β s t‖ ≤ c := row_signed β s t hc h

example : ‖rowTransfer 0 β s t‖ ≤
    Real.tanh (2 * |β| * ((6 * L ^ 3 : ℕ) : ℝ)) ^ lag s t := row_finite β s t

example (hne : s ≠ t) : ‖rowTransfer 0 β s t‖ < 1 := row_strict β s t hne

example (hne : s ≠ t) : rowTransfer 0 0 s t = 0 := row_zero s t hne

example : arcCap β s s = 1 := arcCap_self β s

example {m : ℕ} (A : Finset (Link L)) (hm : A.card ≤ m) (ha : ∀ k ∈ A, k.1 0 = s)
    (F : C(Slice 0 s, ℝ)) (hF : Supports A (probe F)) (J : C(Slice 0 t, ℝ)) :
    |⟪vector β F, centeredTransfer 0 β s t (vector β J)⟫| ≤
      localCap β m (lag s t) * ‖vector β (subtractMean β F)‖ * ‖vector β (subtractMean β J)‖ :=
  patch_entry β A hm ha F hF J

example (x : LatticeSite L) {a b : Fin 4} (ha : 0 < a) (hab : a < b)
    (g : LatticeSite L → SUN 2) (U : LatticeConfig 2 L) :
    probe (rowFace x a b) (gaugeTransform g U) = probe (rowFace x a b) U :=
  rowFace_gauge x ha hab g U

example (x : LatticeSite L) {a b : Fin 4} (ha : 0 < a) (hab : a < b)
    (J : C(Slice 0 t, ℝ)) :
    |⟪vector β (rowFace x a b), centeredTransfer 0 β (x 0) t (vector β J)⟫| ≤
      localCap β 4 (lag (x 0) t) * ‖vector β (subtractMean β (rowFace x a b))‖ *
        ‖vector β (subtractMean β J)‖ := plaquette_entry β x ha hab J

example (hne : s ≠ t) : localCap β 4 (lag s t) ≤ Real.tanh (48 * |β|) :=
  plaquette_first β hne
end

-- A common strict constant is a hypothesis of the physical-scale implication.
section
variable {N : ℕ → ℕ → ℕ} [∀ k v, NeZero (N k v)] (b : ℕ → ℝ) (p : ℕ → ℕ)

example {a : ℕ → ℝ} {τ c : ℝ}
    (hτ : 0 < τ) (ha : Tendsto (fun k => a k * (p k : ℝ)) atTop (𝓝 τ))
    (hn : ∀ k, Tendsto (N k) atTop atTop) (hc : 0 ≤ c) (h₁ : c < 1)
    (h : ∀ᶠ k in atTop, ∀ᶠ v in atTop,
      SourceTest (b k) (0 : ZMod (N k v)) (p k : ZMod (N k v)) c) :
    limsup (fun k => limsup (fun v => rowNorm (N k v) (b k) (p k)) atTop) atTop ≤ c ∧ c < 1 ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ v in atTop,
        let l := lag (0 : ZMod (N k v)) (p k : ZMod (N k v))
        0 < l ∧ |a k * (l : ℝ) - τ| < ε ∧ rowNorm (N k v) (b k) (p k) ≤ c :=
  physical_stride b p hτ ha hn hc h₁ h

example {k : ℕ} (hn : Tendsto (N k) atTop atTop) (hb : b k ≠ 0) {c : ℝ} (hc : c < 1) :
    ∀ᶠ v in atTop, c < arcCap (b k) (0 : ZMod (N k v)) (p k : ZMod (N k v)) :=
  cap_obstruction (N := N) b p hn hb hc
end

end R35.CenterAudit

namespace R35.CenterAudit

-- The shortest nontrivial torus, signed coupling and the empty list of cuts.
example (i : Fin (lag (0 : ZMod 2) 1)) :
    (Cut.boundary (slab (0 : ZMod 2) 1 i)).card = 48 :=
  slab_card_eq _ _ i

example : ‖rowTransfer 0 (-1) (0 : ZMod 2) 1‖ < 1 :=
  row_strict _ _ _ zero_ne_one

example : arcCap 0 (0 : ZMod 1) 0 = 1 := arcCap_self _ _

section
variable {L : ℕ} [NeZero L] (β : ℝ) (s t : ZMod L)

example : 0 < wilsonPartitionFunction 2 L β := wilsonPartitionFunction_pos _ _ _

example (F : C(Slice 0 s, ℝ)) :
    MeasureTheory.Integrable (fun p => Real.exp (exponent β p) *
      signedMark β (slab s t) (probe F) p) (pairHaar L) :=
  average_integrable β (signed_cont β _ (probe F).continuous)

example (F : C(Slice 0 s, ℝ)) :
    triple β (fun q => cycleSum (signedMark β (slab s t) (probe F)) q ^ 2) =
      3 * loss β (signedMark β (slab s t) (probe F)) :=
  cycle_loss β (signed_cont β _ (probe F).continuous) (signed_swap β _ _)

example (F : C(Slice 0 s, ℝ)) (hz : rowMean β F = 0) :
    score β (slab s t) (probe F) ≤
      arcCap β s t ^ 2 * wilsonExpectation 2 L β (fun U => probe F U ^ 2) :=
  source_finite β s t F hz

example : (1 - arcCap β s t) * (24 * (|β| * (L : ℝ)^2)) ≤ 1 :=
  arcCap_deficit β s t
end

example {N : ℕ → ℕ} [∀ k, NeZero (N k)] (b : ℕ → ℝ) (s t : ∀ k, ZMod (N k))
    (hg : Tendsto (fun k => |b k| * (N k : ℝ)^2) atTop atTop) :
    Tendsto (fun k => arcCap (b k) (s k) (t k)) atTop (𝓝 1) :=
  arc_cap_limit b s t hg

end R35.CenterAudit

-- Public declarations
#print axioms R35.Cut.lag
#print axioms R35.Cut.circleCrossing
#print axioms R35.Cut.crossing_arcs
#print axioms R35.Cut.oddSuppression
#print axioms R35.Cut.odd_suppression
#print axioms R35.Spokes.densePairingBound
#print axioms R35.Spokes.norm_on_dense
#print axioms R35.Cut.overlapLoss
#print axioms R35.Cut.overlap_loss
#print axioms R35.Spokes.finiteLoss
#print axioms R35.Spokes.tanh_loss
#print axioms R35.Cut.Supports
#print axioms R35.Cut.boundary
#print axioms R35.Cut.cyclicOffsets
#print axioms R35.Cut.cyclic_offsets
#print axioms R35.Spokes.rowMap
#print axioms R35.Spokes.vector_dense
#print axioms R35.Spokes.unitRow
#print axioms R35.Spokes.unitRow_norm
#print axioms R35.Spokes.unitRow_same
#print axioms R35.Spokes.rowMean
#print axioms R35.Spokes.mean_inner
#print axioms R35.Spokes.subtractMean
#print axioms R35.Spokes.vector_subtract
#print axioms R35.Spokes.subtract_zero
#print axioms R35.Spokes.subtract_le
#print axioms R35.Spokes.constantPart
#print axioms R35.Spokes.centeredTransfer
#print axioms R35.Spokes.centered_entry
#print axioms R35.Spokes.arcCap
#print axioms R35.Spokes.lag_pos
#print axioms R35.Spokes.arcCap_nonneg
#print axioms R35.Spokes.arcCap_le
#print axioms R35.Spokes.arcCap_lt
#print axioms R35.Spokes.arcCap_zero
#print axioms R35.Spokes.arcCap_self
#print axioms R35.Spokes.arcCap_deficit
#print axioms R35.Spokes.arc_cap_limit
#print axioms R35.Spokes.fixed_cutoff_cap
#print axioms R35.Cut.boundary_card
#print axioms R35.Cut.boundary_compl
#print axioms R35.Cut.boundary_min
#print axioms R35.Cut.Pair
#print axioms R35.Cut.splice
#print axioms R35.Cut.exchange
#print axioms R35.Cut.exchange_inv
#print axioms R35.Cut.exchange_mul
#print axioms R35.Cut.exchange_comm
#print axioms R35.Cut.exchange_cont
#print axioms R35.Cut.pairHaar
#print axioms R35.Cut.exchange_integral
#print axioms R35.Cut.slab
#print axioms R35.Cut.mem_slab
#print axioms R35.Cut.slab_nested
#print axioms R35.Cut.slab_source
#print axioms R35.Cut.slab_target
#print axioms R35.Cut.radius_lt
#print axioms R35.Cut.slab_boundary
#print axioms R35.Cut.slab_disjoint
#print axioms R35.Spokes.transfer_pair
#print axioms R35.Spokes.transfer_unit
#print axioms R35.Spokes.transfer_mean
#print axioms R35.Spokes.centered_apply
#print axioms R35.Spokes.centered_unit
#print axioms R35.Spokes.centered_mean
#print axioms R35.Spokes.meanZero
#print axioms R35.Spokes.meanZero_complete
#print axioms R35.Spokes.rowTransfer
#print axioms R35.Spokes.row_apply
#print axioms R35.Spokes.removeConstant
#print axioms R35.Spokes.remove_le
#print axioms R35.Spokes.row_norm
#print axioms R35.Spokes.centered_pair
#print axioms R35.Cut.Near
#print axioms R35.Cut.instDecidableNear
#print axioms R35.Cut.collar
#print axioms R35.Cut.collar_zero
#print axioms R35.Cut.collar_pos
#print axioms R35.Cut.source_sub
#print axioms R35.Cut.seed_of_mem
#print axioms R35.Cut.collar_mono
#print axioms R35.Cut.face_thickening
#print axioms R35.Cut.collar_disjoint
#print axioms R35.Cut.localPair
#print axioms R35.Cut.contribution_congr
#print axioms R35.Cut.exchange_away
#print axioms R35.Cut.exponent
#print axioms R35.Cut.field
#print axioms R35.Cut.contrast
#print axioms R35.Cut.continuous_exponent
#print axioms R35.Cut.continuous_contrast
#print axioms R35.Cut.field_boundary
#print axioms R35.Cut.contrast_invariant
#print axioms R35.Cut.field_cap
#print axioms R35.Cut.slab_card_eq
#print axioms R35.Cut.slab_card
#print axioms R35.Spokes.RowBound
#print axioms R35.Spokes.row_criterion
#print axioms R35.Spokes.row_le_one
#print axioms R35.Cut.collar_card
#print axioms R35.Cut.collarCost
#print axioms R35.Cut.collar_boundary
#print axioms R35.Cut.collar_time
#print axioms R35.Cut.diff
#print axioms R35.Cut.diff_cont
#print axioms R35.Cut.diff_odd
#print axioms R35.Cut.diff_even
#print axioms R35.Cut.average
#print axioms R35.Cut.product
#print axioms R35.Cut.retained
#print axioms R35.Cut.continuous_product
#print axioms R35.Cut.exchange_factor
#print axioms R35.Cut.insert_factors
#print axioms R35.Cut.weighted_difference
#print axioms R35.Cut.contrast_odd
#print axioms R35.Cut.product_odd
#print axioms R35.Cut.self_overlap
#print axioms R35.Cut.average_integrable
#print axioms R35.Cut.average_add
#print axioms R35.Cut.average_sub
#print axioms R35.Cut.average_factor
#print axioms R35.Cut.replica_covariance
#print axioms R35.Cut.diff_square
#print axioms R35.Cut.signed_product
#print axioms R35.Cut.exponent_swap
#print axioms R35.Cut.product_swap
#print axioms R35.Cut.average_cs
#print axioms R35.Cut.retained_nonneg
#print axioms R35.Cut.weighted_centered
#print axioms R35.Cut.turn
#print axioms R35.Cut.continuous_turn
#print axioms R35.Cut.triple
#print axioms R35.Cut.triple_turn
#print axioms R35.Cut.triple_add
#print axioms R35.Cut.density
#print axioms R35.Cut.affinity
#print axioms R35.Cut.density_cont
#print axioms R35.Cut.twice_average
#print axioms R35.Cut.density_integral
#print axioms R35.Cut.affinity_integrand
#print axioms R35.Cut.affinity_product
#print axioms R35.Cut.affinity_single
#print axioms R35.Cut.affinity_square
#print axioms R35.Cut.affinity_square_sharp
#print axioms R35.Cut.tanh_nonneg
#print axioms R35.Cut.tanh_mono
#print axioms R35.Cut.contrast_cap
#print axioms R35.Cut.product_cap
#print axioms R35.Cut.retained_bound
#print axioms R35.Cut.retained_cap
#print axioms R35.Cut.centered_product
#print axioms R35.Cut.centered
#print axioms R35.Spokes.marginal
#print axioms R35.Spokes.expect_cont
#print axioms R35.Spokes.expect_const_mul
#print axioms R35.Spokes.expect_neg
#print axioms R35.Spokes.expect_sub
#print axioms R35.Spokes.expect_add
#print axioms R35.Spokes.average_iter
#print axioms R35.Spokes.average_swap
#print axioms R35.Spokes.signed_projection
#print axioms R35.Spokes.marginal_zero
#print axioms R35.Cut.localCap
#print axioms R35.Cut.localCap_nonneg
#print axioms R35.Cut.localCap_first
#print axioms R35.Cut.localCap_lt
#print axioms R35.Cut.enlarge
#print axioms R35.Cut.one_cut
#print axioms R35.Cut.collar_away
#print axioms R35.Cut.collar_signed
#print axioms R35.Cut.local_centered
#print axioms R35.Cut.patch_row
#print axioms R35.Spokes.retained_test
#print axioms R35.Spokes.row_finite
#print axioms R35.Spokes.row_strict
#print axioms R35.Spokes.row_zero
#print axioms R35.Spokes.remainder
#print axioms R35.Spokes.loss
#print axioms R35.Spokes.loss_nonneg
#print axioms R35.Spokes.remainder_cont
#print axioms R35.Spokes.remainder_orthogonal
#print axioms R35.Spokes.loss_cross
#print axioms R35.Spokes.projection_square
#print axioms R35.Spokes.projected_cs
#print axioms R35.Cut.rowFace
#print axioms R35.Cut.probe_rowFace
#print axioms R35.Cut.rowFace_gauge
#print axioms R35.Cut.patch_entry
#print axioms R35.Cut.plaquette_entry
#print axioms R35.Cut.plaquette_first
#print axioms R35.Spokes.cycleSum
#print axioms R35.Spokes.cycle_turn
#print axioms R35.Spokes.cycle_cont
#print axioms R35.Spokes.remainder_cycle
#print axioms R35.Spokes.cycle_loss
#print axioms R35.Spokes.signedMark
#print axioms R35.Spokes.predictor
#print axioms R35.Spokes.score
#print axioms R35.Spokes.signed_cont
#print axioms R35.Spokes.signed_swap
#print axioms R35.Spokes.predictor_mean
#print axioms R35.Spokes.predictor_square
#print axioms R35.Spokes.score_le_retained
#print axioms R35.Spokes.predictor_identity
#print axioms R35.Spokes.signed_covariance
#print axioms R35.Spokes.row_signed
#print axioms R35.Spokes.SourceTest
#print axioms R35.Spokes.source_finite
#print axioms R35.Spokes.lag_step
#print axioms R35.Spokes.rowNorm
#print axioms R35.Spokes.volumeFirst
#print axioms R35.Spokes.volume_bound
#print axioms R35.Spokes.physical_stride
#print axioms R35.Spokes.cap_obstruction
#print axioms R35.Spokes.predictor_self
#print axioms R35.Spokes.retained_lower_test
#print axioms R35.Spokes.score_requires
#print axioms R35.Spokes.variance_affinity
#print axioms R35.Spokes.necessary_overlap
