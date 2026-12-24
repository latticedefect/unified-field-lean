import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossAction
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossLabels
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossProfile
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossFactor
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossDraw
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossLeaf
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossPlacement
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossSigns
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossCoarse
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossFive
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossExpansion
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossZero
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossEdgeControl
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossThreshold
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossTriples
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossDispatch
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossProbe
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossHaar
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossMeans
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossCubic
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossPowers
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossWilson
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossRoot
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossLeafBound
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossQuartic
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossPath
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossSpecialize
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossEnvelope
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossTriangleSum
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossJoint
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossTriangleBound
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossRecombine
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossPathWilson
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossContraction
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossJointTransfer
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossReunite
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossAbsolute
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossSharp
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossFinal
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossSharpProfile

set_option autoImplicit false

open MeasureTheory StatementsV3

namespace R35.Cross

local notation "G" => SUN 2
local notation "H" => sunHaar 2

-- Placement, dispatch and signs.
example (T U : Finset V) (m : Fin 4) (ht : IsTriangle T) (hd : Disjoint T U)
    (hu : U.card = m.val) :
    ∃ (p : Equiv.Perm Axis) (flip : Axis → Bool), ∀ v : V,
      (v ∈ T ↔ move p flip v = tri m (p v.1)) ∧
      (v ∈ U ↔ side m (move p flip v)) ∧
      (v ∈ T ∪ U ↔ kept m (move p flip v)) := canonical_placement T U m ht hd hu

example (p : Equiv.Perm Axis) (flip : Axis → Bool) (u v : V) :
    (move p flip u).1 ≠ (move p flip v).1 ↔ u.1 ≠ v.1 := move_adjacency p flip u v

example (k₁ k₂ k₃ k₄ : ℕ) (hs : k₁+k₂+k₃+k₄ = 6) (ht : k₃+k₄ = 3) :
    ∃ m j : Fin 4, k₁ = 3 - m.val ∧ k₂ = m.val ∧ k₃ = 3 - j.val ∧ k₄ = j.val :=
  all_profiles k₁ k₂ k₃ k₄ hs ht

example (P : Pattern) (e : E) (he : e ∈ oct)
    (hl : left e ∈ core P.m) (hr : right e ∈ core P.m) :
    index (left P.chord) < index (left e) ∨
      left P.chord = left e ∧ index (right P.chord) ≤ index (right e) :=
  chord_first P e he hl hr

example (P : Pattern) (S : Finset E) :
    S ∈ P.masks ↔ ∀ e ∈ S, e ∈ P.edges ∧ side P.m (left e) ∧ side P.m (right e) ∧
      P.incoming (left e).1 ≠ P.incoming (right e).1 := P.mask_membership S

example (P : Pattern) :
    P.masks.card = if P.splitSides then 2 ^ (P.m.val - 1) else 1 := mask_count_dispatch P

example (P : Pattern) (hm : P.m = 2) (hs : P.splitSides) :
    (P.perm 0 = 3 → P.fiveLabels = (0,0,0,1,-1)) ∧
    (P.perm 1 = 3 → P.fiveLabels = (0,1,0,0,-1)) ∧
    (P.perm 2 = 3 → P.fiveLabels = (1,0,-1,0,0) ∨ P.fiveLabels = (-1,0,1,0,0)) ∧
    (P.perm 3 = 3 → P.fiveLabels = (0,0,0,0,0)) := P.split_five_labels hm hs

example : Fintype.card Draw = 384 := card_draw

example {ι : Type} [DecidableEq ι] (key : Draw → ι) (v : ι → ℝ) :
    let keys := Finset.univ.image key
    let count := fun i => (Finset.univ.filter (fun ω => key ω = i)).card
    (∑ i ∈ keys, count i) = 384 ∧
      weightedMean keys count v = drawMean (fun ω => v (key ω)) := count_draws key v

-- Tie the five-vertex placement to the earlier operator, with both masks.
example (β α : ℝ) (W I O : G) :
    kernel β α neutralFive ∅ (fiveTwists W I O) = Triangle.full β W I O - 1 :=
  five_kernel β α W I O

example (β α : ℝ) (W I O : G) :
    kernel β α neutralFive {(v0,v2)} (fiveTwists W I O) =
      ∫ x, ∫ y, ∫ u, ∫ v, seven β W I O x y u v * (Triangle.D β (u * v⁻¹) - 1) ∂H ∂H ∂H ∂H :=
  five_selected_kernel β α W I O

example (β α : ℝ) (W : G) (f : HaarKernel.L) :
    HaarKernel.pack (T H H β α neutralFive ∅ fiveSource W f) =
      Triangle.T β W (HaarKernel.pack f) := five_T β α W f

example (β α p : ℝ) (W : G) :
    mass H H β α p neutralFive fiveSource W =
      ‖Triangle.T β W‖ ^ p + ((Real.sqrt 2)⁻¹ *
        ‖T H H β α neutralFive {(v0,v2)} fiveSource W‖) ^ p := five_mass β α p W

-- Test the signed expansion, leaf cancellation and common absolute bound.
variable {β p : ℝ}

example (β α : ℝ) (P : Pattern) (z : E → G) {s : Finset E} {e : E} {a : V}
    (he : e ∈ s) (hl : left e ≠ right e) (ha : left e = a ∨ right e = a)
    (h : ∀ f ∈ s, f ≠ e → left f ≠ a ∧ right f ≠ a) :
    (∫ g, ∏ f ∈ s, edge β α P z g f ∂vertexHaar) = 0 := leaf_zero β α P z he hl ha h

example (P : Pattern) {S : Finset E} (hS : S ∈ P.masks) :
    terms P S = (P.edges.powerset.erase ∅).filter (fun s => s ∩ P.io = S) :=
  terms_fibre P hS

example (P : Pattern) (f : Finset E → ℝ) :
    (∑ S ∈ P.masks, ∑ s ∈ terms P S, f s) = ∑ s ∈ P.edges.powerset.erase ∅, f s :=
  mask_partition P f

example (β α : ℝ) (P : Pattern) (z : E → G) :
    (∑ S ∈ P.masks, kernel β α P S z) =
      (∫ g, ∏ e ∈ P.edges, (1 + edge β α P z g e) ∂vertexHaar) - 1 := recombine β α P z

example (hβ : 0 ≤ β) (h : β ≤ 3/50) (a : ℤ) (ha : a = -1 ∨ a = 0 ∨ a = 1) (g : G) :
    |(41/50 : ℝ) ^ a * (Triangle.D β g - 1)| ≤ 7/90 := edge_control50 hβ h a ha g

example (P : Pattern) :
    (∑ S ∈ P.masks, ∑ s ∈ terms P S,
      if 4 ≤ s.card ∨ (s.card = 3 ∧ s ∈ triangles) then (7/90 : ℝ)^s.card else 0) ≤ 1/40 :=
  joint_sum P

example (hβ : 0 ≤ β) (h : β ≤ 3/50) (P : Pattern) (S : Finset E)
    (hS : S ∈ P.masks) (z : E → G) :
    |kernel β (41/50) P S z| ≤ 1/40 := triangle_uniform hβ h P S hS z

example (d : ℕ) (hd : 6 ≤ d) :
    1/16 ≤ Real.sqrt ((d : ℝ) * (d + 1) / 6) * (39/500) *
      (1 - 39/500 : ℝ) ^ ((18 : ℝ) - 1 - (d : ℝ) / 2) := dst_lower hd

variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
  [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [CompactSpace Y] [BorelSpace Y]
  (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {Ω : Type} [TopologicalSpace Ω] {L : ℕ} [NeZero L]

-- Distinguish unit coefficients, arbitrary signs and the normalized path weights.
example (P : Pattern) (Z : C(Ω × X × Y, E → G)) (β α : ℝ)
    (w : Finset E → ℝ) (U : Ω) (f : Lp ℝ 2 ν) :
    ∀ᵐ x ∂μ, combine μ ν P Z β α w U f x =
      ∫ y, (∑ S ∈ P.masks, w S * kernel β α P S (Z (U,x,y))) * f y ∂ν :=
  combine_ae μ ν P Z β α w U f

example (P : Pattern) (Z : C(Ω × X × Y, E → G)) (β α : ℝ) (U : Ω) (f : Lp ℝ 2 ν) :
    ∀ᵐ x ∂μ, combine μ ν P Z β α (fun _ => 1) U f x =
      ∫ y, ((∫ g, ∏ e ∈ P.edges, (1 + edge β α P (Z (U,x,y)) g e) ∂vertexHaar) - 1) * f y ∂ν :=
  combine_full μ ν P Z β α U f

example (P : Pattern) (Z : C(Ω × X × Y, E → G)) (hβ : 0 ≤ β) (h : β ≤ 3/50) (U : Ω) :
    (∑ S ∈ P.masks, ‖T μ ν β (41/50) P S Z U‖) ≤ 1/40 := joint_norm μ ν P Z hβ h U

example (P : Pattern) (Z : C(Ω × X × Y, E → G)) (hβ : 0 ≤ β) (h : β ≤ 3/50)
    {w : Finset E → ℝ} (hw : ∀ S ∈ P.masks, |w S| ≤ 1) (U : Ω) :
    ‖combine μ ν P Z β (41/50) w U‖ ≤ 1/40 := combine_le μ ν P Z hβ h hw U

example (P : Pattern) (Z : C(Ω × X × Y, E → G)) (hβ : 0 ≤ β) (h : β ≤ 3/50)
    {d : ℕ} (hd : 6 ≤ d) (U : Ω) :
    (∑ S ∈ P.masks,
      ‖(fac S.card / dst d) • T μ ν β (41/50) P S Z U‖) ≤ 2/5 :=
  normalized_sum_le μ ν P Z hβ h hd U

example (hβ : 0 ≤ β) (h : β ≤ 3/50)
    (x : Fin 4 → Fin 4 → Pattern → E → LatticeSite L)
    (i j : Fin 4 → Fin 4 → Pattern → E → Fin 4)
    (a b : Fin 4 → Fin 4 → Pattern → C(X × Y, E → G)) :
    let Z := fun m n P => plaquettes (x m n P) (i m n P) (j m n P) (a m n P) (b m n P)
    (∀ U, maxRatio (fun m n P => atConfig μ ν β (exponent n) P (Z m n P) U) ≤ 16/25) ∧
      maxRatio (fun m n P => wilsonValue μ ν β (exponent n) P (Z m n P)) ≤ 16/25 ∧
      (16:ℝ)/25 < 1 := plaquette_contraction μ ν hβ h x i j a b

-- One state shared across an arbitrary number of steps.
example {n : ℕ} (P : Fin n → Pattern) (j : Fin n → Fin 4)
    (Z : Fin n → C(Ω × X × X, E → G)) (hβ : 0 ≤ β) (h : β ≤ 3/50) (U : Ω) :
    (∑ s ∈ choices P, ‖path μ P (depths P j) Z β (41/50) s U‖) ≤ ((2:ℝ)/5)^n :=
  pathTotal_le μ P j Z hβ h U

example {n : ℕ} (P : Fin n → Pattern) (j : Fin n → Fin 4)
    (Z : Fin n → C(LatticeConfig 2 L × X × X, E → G))
    (hβ : 0 ≤ β) (h : β ≤ 3/50) (hp : 1 ≤ p) :
    let F := pathMass μ P (depths P j) Z β (41/50) p
    Integrable (fun U => F U * Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) ∧
      (wilsonExpectation 2 L β F) ^ (1/p) ≤ ((2:ℝ)/5)^n :=
  wilson_paths μ P j Z hβ h hp

example {n : ℕ} (P : Fin n → Pattern) (j : Fin n → Fin 4)
    (Z : Fin n → C(LatticeConfig 2 L × X × X, E → G))
    (hβ : 0 ≤ β) (h : β ≤ 3/50) (hp : 0 < p)
    (w : (Fin n → Finset E) → C(LatticeConfig 2 L, ℝ))
    (hw : ∀ U, ∀ s ∈ choices P, |w s U| ≤ 1) :
    let F := fun U => ‖coherent μ P j Z β (41/50) w U‖ ^ p
    Integrable (fun U => F U * Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) ∧
      (wilsonExpectation 2 L β F) ^ (1/p) ≤ ((2:ℝ)/5)^n :=
  wilson_coherent μ P j Z hβ h hp w hw

-- Retain the actual Wilson numerator and the stronger 2/5 profile endpoints.
example (hβ : 0 ≤ β) (h : β ≤ 3/50) (hp : 1 ≤ p)
    (P : Pattern) (Z : C(LatticeConfig 2 L × X × Y, E → G)) :
    let f := mass μ ν β (41/50) p P Z
    Integrable (fun U => f U * Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) ∧
      (wilsonExpectation 2 L β f) ^ (1/p) ≤ 1/40 := joint_wilson μ ν hβ h hp P Z

example (hβ : 0 ≤ β) (h : β ≤ 3/50)
    (Z : Fin 4 → Fin 4 → Pattern → C(LatticeConfig 2 L × X × Y, E → G)) :
    (∀ U, maxRatio (fun m j P => atConfig μ ν β (exponent j) P (Z m j P) U) ≤ 2/5) ∧
      maxRatio (fun m j P => wilsonValue μ ν β (exponent j) P (Z m j P)) ≤ 2/5 :=
  joint_profiles μ ν hβ h Z

example (hβ : 0 ≤ β) (h : β ≤ 3/50)
    (x : Fin 4 → Fin 4 → Pattern → E → LatticeSite L)
    (i j : Fin 4 → Fin 4 → Pattern → E → Fin 4)
    (a b : Fin 4 → Fin 4 → Pattern → C(X × Y, E → G)) :
    let Z := fun m n P => plaquettes (x m n P) (i m n P) (j m n P) (a m n P) (b m n P)
    (∀ U, maxRatio (fun m n P => atConfig μ ν β (exponent n) P (Z m n P) U) ≤ 2/5) ∧
      maxRatio (fun m n P => wilsonValue μ ν β (exponent n) P (Z m n P)) ≤ 2/5 ∧
      (2:ℝ)/5 < 1 := joint_plaquette_contraction μ ν hβ h x i j a b

end R35.Cross

-- Public declarations, constructor, fields and decidability instance
#print axioms R35.Cross.embed
#print axioms R35.Cross.embed_bound
#print axioms R35.Cross.rows
#print axioms R35.Cross.rows_eq
#print axioms R35.Cross.rows_bound
#print axioms R35.Cross.act
#print axioms R35.Cross.act_le
#print axioms R35.Cross.operator
#print axioms R35.Cross.operator_ae
#print axioms R35.Cross.Axis
#print axioms R35.Cross.V
#print axioms R35.Cross.E
#print axioms R35.Cross.left
#print axioms R35.Cross.right
#print axioms R35.Cross.index
#print axioms R35.Cross.v0
#print axioms R35.Cross.v1
#print axioms R35.Cross.v2
#print axioms R35.Cross.v3
#print axioms R35.Cross.v4
#print axioms R35.Cross.v5
#print axioms R35.Cross.oct
#print axioms R35.Cross.tri
#print axioms R35.Cross.side
#print axioms R35.Cross.kept
#print axioms R35.Cross.induced
#print axioms R35.Cross.Pattern
#print axioms R35.Cross.Pattern.mk
#print axioms R35.Cross.Pattern.m
#print axioms R35.Cross.Pattern.perm
#print axioms R35.Cross.Pattern.neg
#print axioms R35.Cross.Pattern.tau
#print axioms R35.Cross.neutralFive
#print axioms R35.Cross.crossing
#print axioms R35.Cross.Pattern.chord
#print axioms R35.Cross.Pattern.root
#print axioms R35.Cross.Pattern.edges
#print axioms R35.Cross.Pattern.vertices
#print axioms R35.Cross.Pattern.wt
#print axioms R35.Cross.Pattern.dt
#print axioms R35.Cross.Pattern.incoming
#print axioms R35.Cross.Pattern.io
#print axioms R35.Cross.Pattern.ordinary
#print axioms R35.Cross.Pattern.masks
#print axioms R35.Cross.Pattern.active
#print axioms R35.Cross.Pattern.tilted
#print axioms R35.Cross.Pattern.tiltSign
#print axioms R35.Cross.Pattern.labels
#print axioms R35.Cross.Pattern.labels_range
#print axioms R35.Cross.Pattern.edges_le
#print axioms R35.Cross.Pattern.io_sub
#print axioms R35.Cross.Pattern.io_le
#print axioms R35.Cross.Pattern.card_mask_le
#print axioms R35.Cross.Pattern.ordinary_le
#print axioms R35.Cross.Pattern.active_sub
#print axioms R35.Cross.Pattern.ordinary_disjoint
#print axioms R35.Cross.Pattern.chord_mem
#print axioms R35.Cross.Pattern.chord_label
#print axioms R35.Cross.din
#print axioms R35.Cross.exponent
#print axioms R35.Cross.profile
#print axioms R35.Cross.all_profiles
#print axioms R35.Cross.exponent_cases
#print axioms R35.Cross.mem_oct
#print axioms R35.Cross.mem_induced
#print axioms R35.Cross.extras
#print axioms R35.Cross.sides
#print axioms R35.Cross.extras_size
#print axioms R35.Cross.Pattern.aIn
#print axioms R35.Cross.Pattern.aOut
#print axioms R35.Cross.Pattern.splitSides
#print axioms R35.Cross.Pattern.instDecidableSplitSides
#print axioms R35.Cross.Pattern.edges_size
#print axioms R35.Cross.Pattern.sides_size
#print axioms R35.Cross.Pattern.io_product
#print axioms R35.Cross.Pattern.io_size
#print axioms R35.Cross.Pattern.masks_size
#print axioms R35.Cross.Pattern.mask_membership
#print axioms R35.Cross.Pattern.ordinary_size
#print axioms R35.Cross.edge
#print axioms R35.Cross.product
#print axioms R35.Cross.EdgeControl
#print axioms R35.Cross.ceiling
#print axioms R35.Cross.fac
#print axioms R35.Cross.budget
#print axioms R35.Cross.vertexHaar
#print axioms R35.Cross.kernel
#print axioms R35.Cross.Bounded
#print axioms R35.Cross.continuous_edge
#print axioms R35.Cross.continuous_product
#print axioms R35.Cross.continuous_kernel
#print axioms R35.Cross.Draw
#print axioms R35.Cross.geometry
#print axioms R35.Cross.card_draw
#print axioms R35.Cross.six_le_din
#print axioms R35.Cross.din_le_twelve
#print axioms R35.Cross.all_draws
#print axioms R35.Cross.Pattern.edges_sub
#print axioms R35.Cross.distinct_ends
#print axioms R35.Cross.small_leaf
#print axioms R35.Cross.IsTriangle
#print axioms R35.Cross.isTriangle_iff
#print axioms R35.Cross.move
#print axioms R35.Cross.move_bijective
#print axioms R35.Cross.move_adjacency
#print axioms R35.Cross.canonical_placement
#print axioms R35.Cross.Pattern.heavy_axis
#print axioms R35.Cross.Pattern.triangle_label
#print axioms R35.Cross.Pattern.neutral
#print axioms R35.Cross.Pattern.split_five
#print axioms R35.Cross.Pattern.fiveLabels
#print axioms R35.Cross.Pattern.split_five_labels
#print axioms R35.Cross.centered_bound
#print axioms R35.Cross.prod_bound
#print axioms R35.Cross.coarse_bound
#print axioms R35.Cross.fiveTwists
#print axioms R35.Cross.five_edges
#print axioms R35.Cross.five_io
#print axioms R35.Cross.five_masks
#print axioms R35.Cross.five_labels
#print axioms R35.Cross.seven
#print axioms R35.Cross.five_product
#print axioms R35.Cross.five_selected_product
#print axioms R35.Cross.terms
#print axioms R35.Cross.mem_terms
#print axioms R35.Cross.expand_product
#print axioms R35.Cross.continuous_term
#print axioms R35.Cross.average_vertex
#print axioms R35.Cross.integrate_edge
#print axioms R35.Cross.leaf_zero
#print axioms R35.Cross.mean_trace
#print axioms R35.Cross.Z_bounds
#print axioms R35.Cross.density_error
#print axioms R35.Cross.label_error
#print axioms R35.Cross.edge_control32
#print axioms R35.Cross.edge_control1000
#print axioms R35.Cross.dst
#print axioms R35.Cross.dst_lower
#print axioms R35.Cross.dst_pos
#print axioms R35.Cross.cubic_threshold
#print axioms R35.Cross.coarse_threshold
#print axioms R35.Cross.fac_bounds
#print axioms R35.Cross.at_most_four
#print axioms R35.Cross.exponent_pos
#print axioms R35.Cross.budget_le
#print axioms R35.Cross.budget_root_le
#print axioms R35.Cross.ratio_le
#print axioms R35.Cross.triangleEdges
#print axioms R35.Cross.triangles
#print axioms R35.Cross.triangles_le
#print axioms R35.Cross.triple_leaf
#print axioms R35.Cross.occupied
#print axioms R35.Cross.extraSites
#print axioms R35.Cross.core
#print axioms R35.Cross.representatives
#print axioms R35.Cross.core_triangle
#print axioms R35.Cross.chord_first
#print axioms R35.Cross.mask_count_dispatch
#print axioms R35.Cross.slice
#print axioms R35.Cross.T
#print axioms R35.Cross.T_ae
#print axioms R35.Cross.T_continuous
#print axioms R35.Cross.mass
#print axioms R35.Cross.fac_nonneg
#print axioms R35.Cross.T_le
#print axioms R35.Cross.continuous_mass
#print axioms R35.Cross.mass_nonneg
#print axioms R35.Cross.mass_le
#print axioms R35.Cross.vertex_integral_five
#print axioms R35.Cross.edge_invariant
#print axioms R35.Cross.product_invariant
#print axioms R35.Cross.product_continuous
#print axioms R35.Cross.logFloor
#print axioms R35.Cross.weightedMean
#print axioms R35.Cross.weightedMean_le
#print axioms R35.Cross.drawMean
#print axioms R35.Cross.draw_le
#print axioms R35.Cross.count_draws
#print axioms R35.Cross.profileValue
#print axioms R35.Cross.profileValue_le
#print axioms R35.Cross.profile_ratio
#print axioms R35.Cross.oct_tail
#print axioms R35.Cross.cubic_sum
#print axioms R35.Cross.sum_powers_le
#print axioms R35.Cross.wilson_mass_le
#print axioms R35.Cross.wilson_mass_nonneg
#print axioms R35.Cross.wilson_moment_le
#print axioms R35.Cross.plaquettes
#print axioms R35.Cross.wilson_plaquettes_le
#print axioms R35.Cross.five_kernel
#print axioms R35.Cross.five_selected_kernel
#print axioms R35.Cross.kernel_expansion
#print axioms R35.Cross.kernel_cubic
#print axioms R35.Cross.cubic_bound
#print axioms R35.Cross.edge_control50
#print axioms R35.Cross.oct_four
#print axioms R35.Cross.eight_triples
#print axioms R35.Cross.choices
#print axioms R35.Cross.path
#print axioms R35.Cross.pathMass
#print axioms R35.Cross.continuous_path
#print axioms R35.Cross.choices_le
#print axioms R35.Cross.path_le
#print axioms R35.Cross.pathMass_le
#print axioms R35.Cross.fiveSource
#print axioms R35.Cross.five_T
#print axioms R35.Cross.five_norm
#print axioms R35.Cross.five_cross_ae
#print axioms R35.Cross.five_mass
#print axioms R35.Cross.uniform
#print axioms R35.Cross.coarse_uniform
#print axioms R35.Cross.cubic_uniform
#print axioms R35.Cross.atConfig
#print axioms R35.Cross.wilsonValue
#print axioms R35.Cross.config_le
#print axioms R35.Cross.wilson_le
#print axioms R35.Cross.response_pair
#print axioms R35.Cross.profile_pair
#print axioms R35.Cross.triangle_sum
#print axioms R35.Cross.terms_fibre
#print axioms R35.Cross.mask_partition
#print axioms R35.Cross.joint_sum
#print axioms R35.Cross.kernel_triangle
#print axioms R35.Cross.triangle_bound
#print axioms R35.Cross.recombine
#print axioms R35.Cross.depths
#print axioms R35.Cross.path_contraction
#print axioms R35.Cross.path_powers
#print axioms R35.Cross.paths_contraction
#print axioms R35.Cross.wilson_paths_contraction
#print axioms R35.Cross.triangle_uniform
#print axioms R35.Cross.maxRatio
#print axioms R35.Cross.maxRatio_le
#print axioms R35.Cross.uniform_response
#print axioms R35.Cross.uniform_profiles
#print axioms R35.Cross.plaquette_contraction
#print axioms R35.Cross.signed_le
#print axioms R35.Cross.joint_norm
#print axioms R35.Cross.combine
#print axioms R35.Cross.combine_le
#print axioms R35.Cross.combine_ae
#print axioms R35.Cross.normalized_sum_le
#print axioms R35.Cross.combine_full
#print axioms R35.Cross.pathTotal
#print axioms R35.Cross.pathTotal_le
#print axioms R35.Cross.coherent
#print axioms R35.Cross.coherent_le
#print axioms R35.Cross.continuous_coherent
#print axioms R35.Cross.joint_powers
#print axioms R35.Cross.joint_config
#print axioms R35.Cross.joint_wilson
#print axioms R35.Cross.joint_response
#print axioms R35.Cross.wilson_paths
#print axioms R35.Cross.wilson_coherent
#print axioms R35.Cross.draw_joint
#print axioms R35.Cross.profile_joint
#print axioms R35.Cross.joint_profiles
#print axioms R35.Cross.joint_plaquette_contraction
