import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.SLRow

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter R35.Block.Reflected StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
open YMCentre.Twist.ElectricRP R35.Twist R35.Twist.Short
noncomputable section

open scoped Topology

#print axioms Real.cos_arccos
#print axioms sq_sum_le_card_mul_sum_sq
#print axioms R35.Block.mean_rim
#print axioms R35.Block.coface_count
#print axioms R35.Twist.FrontBase.sub_cross
#print axioms R35.Twist.spread_mass
#print axioms R35.Twist.shear_refresh
#print axioms R35.Twist.Chunk.triangle
#print axioms R35.Twist.row_obstruction
#print axioms R35.Twist.row_cov
#print axioms R35.Twist.cut_link
#print axioms R35.Twist.Short.on_link
#print axioms R35.Twist.Short.off_link
#print axioms R35.Twist.Short.back
#print axioms R35.Twist.Short.D_pos
#print axioms R35.Twist.Short.coeff_bounds
#print axioms R35.Twist.Short.rotation
#print axioms R35.Twist.Short.min_weight
#print axioms R35.Twist.Short.turn_weight
#print axioms R35.Twist.Short.two_steps
#print axioms R35.Twist.Short.three
#print axioms R35.Twist.Short.point_nonneg
#print axioms R35.Twist.Short.forward
#print axioms R35.Twist.Short.stencil
#print axioms R35.Twist.Short.bare
#print axioms R35.Twist.Short.rotate_bare
#print axioms R35.Twist.Short.cost_pos
#print axioms R35.Twist.Short.single
#print axioms R35.Twist.Short.face_linear
#print axioms R35.Twist.Short.plaquette
#print axioms R35.Twist.Short.preserve
#print axioms R35.Twist.Short.remove_one
#print axioms R35.Twist.Short.marked
#print axioms R35.Twist.Short.coherent
#print axioms R35.Twist.Short.sparse_bound
#print axioms R35.Twist.Short.project_off
#print axioms R35.Twist.Short.local_sum
#print axioms R35.Twist.Short.incident_linear
#print axioms R35.Twist.Short.term_off
#print axioms R35.Twist.Short.part_linear
#print axioms R35.Twist.Short.part_rest
#print axioms R35.Twist.Short.part_remote
#print axioms R35.Twist.Short.trace_sum
#print axioms R35.Twist.Short.four
#print axioms R35.Twist.Short.recover
#print axioms R35.Twist.Short.trace_energy
#print axioms R35.Twist.Short.short_cost
#print axioms R35.Twist.Short.obstruction
#print axioms R35.Twist.Short.exclusion

example (x : ℝ) (hx : -1 ≤ x) (hx' : x ≤ 1) : Real.cos (Real.arccos x) = x :=
  Real.cos_arccos hx hx'

example {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i)^2 ≤ (s.card:ℝ) * ∑ i ∈ s, f i ^ 2 :=
  sq_sum_le_card_mul_sum_sq

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

example (β : ℝ) (hL : 2 ≤ L) (S : Finset (Link L)) (x : Ω)
    (e : Link L) (he : e ∈ S) (X Y : C(Ω,ℝ)) (hx : LinearAt e X)
    (hy : Supports ({e} : Finset (Link L))ᶜ Y) :
    total β S x (X*X) ≤ cost β * total β S x ((X-Y)*(X-Y)) :=
  Short.single β hL S x e he X Y hx hy

example (β : ℝ) (hL : 2 ≤ L) (S : Finset (Link L)) (x : Ω)
    (z : LatticeSite L) (i j : Fin 4) (hij : i ≠ j) (he : (z,i) ∈ S)
    (Y : C(Ω,ℝ)) (hy : Supports ({(z,i)} : Finset (Link L))ᶜ Y) :
    let X := face z i j
    total β S x (X*X) ≤ 491520 * (1+|β|)^2 * total β S x ((X-Y)*(X-Y)) :=
  Short.plaquette β hL S x z i j hij he Y hy

example (β : ℝ) (hL : 2 ≤ L) (S : Finset (Link L)) (x : Ω)
    (s : Finset (Link L)) (hs : s ⊆ S)
    (hd : ∀ e ∈ s, ∀ b ∈ s, e ≠ b → ¬ coface e b)
    (F : Link L → C(Ω,ℝ)) (hf : ∀ e ∈ s, LinearAt e (F e))
    (ho : ∀ e ∈ s, ∀ b ∈ s, e ≠ b → Supports ({b} : Finset (Link L))ᶜ (F e))
    (Z : C(Ω,ℝ)) (hz : ∀ e ∈ s, Supports ({e} : Finset (Link L))ᶜ Z) :
    let W := (∑ e ∈ s, F e) + Z
    ∑ e ∈ s, total β S x (F e * F e) ≤ cost β * total β S x (W*W) :=
  Short.marked β hL S x s hs hd F hf ho Z hz

example (β : ℝ) (hL : 2 ≤ L) (S : Finset (Link L)) (x : Ω)
    (s : Finset (Link L)) (hs : s ⊆ S)
    (W : C(Ω,ℝ)) (F : s → C(Ω,ℝ)) (hf : ∀ e : s, LinearAt e.val (F e))
    (hw : ∀ e : s, Supports ({e.val} : Finset (Link L))ᶜ (W-F e : C(Ω,ℝ)))
    (ho : ∀ e b : s, e ≠ b → ¬ coface e.val b.val →
      Supports ({b.val} : Finset (Link L))ᶜ (F e)) :
    ∑ e, total β S x (F e * F e) ≤ cost β * (65 * total β S x (W*W)) :=
  Short.local_sum β hL S x s hs W F hf hw ho

example (β : ℝ) (hL : 2 ≤ L) (S : Finset (Link L)) (x : Ω)
    (s : Finset (Link L)) (hs : s ⊆ S) (w : FaceId L → ℝ) (Y : C(Ω,ℝ))
    (hy : ∀ e ∈ s, Supports ({e} : Finset (Link L))ᶜ Y) :
    ∑ e : s, total β S x (part w e.val * part w e.val) ≤
      cost β * (65 * total β S x ((traces w-Y)*(traces w-Y))) :=
  Short.trace_sum β hL S x s hs w Y hy

variable {n h : ℕ} [NeZero (n*h)]
local notation "Λ" => LatticeConfig 2 (n*h)

example (β : ℝ) (hn : 8 ≤ n) (hh : 4 ≤ h) (i j : Fin n)
    (ha : ¬ Apart i j) (hord : j.val.succ = i.val ∨ j.val.succ = n + i.val)
    (x : Λ) (X Y : C(Λ,ℝ)) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    let S := A ∪ B
    let Q := fun a => rowPred β S (B \ A) x X a
    let E := fun a => total β S x (Q a * Q a)
    Supports (spatialRim 0 A B) X → Supports (spatialRim 0 B A) Y →
    Quiet B X → conditionalMean β S X x = 0 → 0 < signedPair β S (15/34) X Y x →
    ∃ a < h-3, Supports (spatialRow (cutTime h j a)) (Q a) ∧ Quiet B (Q a) ∧
      conditionalMean β S (Q a) x = 0 ∧ 0 < E a ∧
      ∀ s ⊆ spatialRow (cutTime h j a), ∀ (w : FaceId (n*h) → ℝ) (z : ℝ),
      Covered s w → bill β s.card * stepPrice h ≤ 2 →
      let W := traces w + ContinuousMap.const Λ z
      2 * E a ≤ (8 + bill β s.card) * total β S x ((Q a-W)*(Q a-W)) :=
  Short.exclusion β hn hh i j ha hord x X Y

example (β : ℝ) (hn : 8 ≤ n) (hh : 4 ≤ h) (i j : Fin n)
    (ha : ¬ Apart i j) (hord : j.val.succ = i.val ∨ j.val.succ = n + i.val)
    (x : Λ) (X Y : C(Λ,ℝ)) :
    let A := mask (h:=h) 0 i
    let B := mask (h:=h) 0 j
    let S := A ∪ B
    let Q := fun a => rowPred β S (B \ A) x X a
    let E := fun a => total β S x (Q a * Q a)
    Supports (spatialRim 0 A B) X → Supports (spatialRim 0 B A) Y →
    Quiet B X → conditionalMean β S X x = 0 → 0 < signedPair β S (15/34) X Y x →
    ∃ a < h-3, Supports (spatialRow (cutTime h j a)) (Q a) ∧ Quiet B (Q a) ∧
      conditionalMean β S (Q a) x = 0 ∧ 0 < E a ∧
      ∀ s ⊆ spatialRow (cutTime h j a), ∀ (w : FaceId (n*h) → ℝ) (Z : C(Λ,ℝ)),
      (∀ e ∈ s, Supports ({e} : Finset (Link (n*h)))ᶜ Z) →
      let W := traces w + Z
      let T := total β S x
      let err := T ((Q a-W)*(Q a-W))
      (∑ e : s, T (part w e.val * part w e.val)) <
        130 * cost β * (err + stepPrice h * E a) ∧
      (Covered s w → 4 * T ((Q a-Z)*(Q a-Z)) ≤
        8*err + 65*(s.card:ℝ)*cost β * (err + stepPrice h * E a)) :=
  Short.obstruction β hn hh i j ha hord x X Y
