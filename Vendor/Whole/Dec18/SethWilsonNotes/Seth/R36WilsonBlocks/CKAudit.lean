import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.CKScale

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter R35.Block.Reflected StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
open YMCentre.Twist.ElectricRP R35.Twist R35.Twist.Chunk
noncomputable section

open scoped Topology

#print axioms MeasureTheory.integral_mul_left_eq_self
#print axioms MeasureTheory.integral_mul_right_eq_self
#print axioms MeasureTheory.integral_integral_swap
#print axioms one_add_mul_le_pow
#print axioms R35.Block.pinned_mass_pos
#print axioms R35.Twist.FrontBase.sub_total
#print axioms R35.Twist.spread_one
#print axioms R35.Twist.joint_square
#print axioms R35.Twist.joint_haar
#print axioms R35.Twist.row_obstruction
#print axioms R35.Twist.row_cov
#print axioms R35.Twist.cut_link
#print axioms R35.Twist.Chunk.pt_skip
#print axioms R35.Twist.Chunk.split_product
#print axioms R35.Twist.Chunk.suffix_in
#print axioms R35.Twist.Chunk.separate
#print axioms R35.Twist.Chunk.suffix_piece
#print axioms R35.Twist.Chunk.keep_prefix
#print axioms R35.Twist.Chunk.read_suffix
#print axioms R35.Twist.Chunk.mean_away
#print axioms R35.Twist.Chunk.moment
#print axioms R35.Twist.Chunk.residual_rotation
#print axioms R35.Twist.Chunk.shift_away
#print axioms R35.Twist.Chunk.shift_mean
#print axioms R35.Twist.Chunk.shift_product
#print axioms R35.Twist.Chunk.advance
#print axioms R35.Twist.Chunk.lower
#print axioms R35.Twist.Chunk.prob
#print axioms R35.Twist.Chunk.factor_pos
#print axioms R35.Twist.Chunk.compare
#print axioms R35.Twist.Chunk.joint_rotate
#print axioms R35.Twist.Chunk.joint_residual
#print axioms R35.Twist.Chunk.joint_signed
#print axioms R35.Twist.Chunk.price
#print axioms R35.Twist.Chunk.family_signed
#print axioms R35.Twist.Chunk.physical_family
#print axioms R35.Twist.Chunk.family_exclusion
#print axioms R35.Twist.Chunk.residual_cost
#print axioms R35.Twist.Chunk.triangle
#print axioms R35.Twist.Chunk.erase_cost
#print axioms R35.Twist.Chunk.retention
#print axioms R35.Twist.Chunk.obstruction
#print axioms R35.Twist.Chunk.restricted_support

example {G E : Type*} [MeasurableSpace G] [Group G] [MeasurableMul G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure G} [μ.IsMulLeftInvariant]
    (f : G → E) (g : G) :
    (∫ x, f (g * x) ∂μ) = ∫ x, f x ∂μ :=
  integral_mul_left_eq_self f g

example (β : ℝ) (l : ℕ) (hcst : spreadPrice β l ≤ 1/2) :
    1 - (factor β l 16)^1024 ≤ (1:ℝ)/32 := by
  exact (Chunk.price β l 16 1024 hcst).trans (by norm_num)

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

example (β : ℝ) (l k : ℕ) (hl : 4 ≤ l) (hk : 0 < k)
    (S : Finset (Link L)) (x : Ω) (z : LatticeSite L) (t m : ℕ)
    (hn : k*l ≤ m) (hL : m ≤ L) (hs : runLinks z t m ⊆ S)
    (f : C(Ω × SUN 2, ℝ)) (hpos : ∀ u r, 0 ≤ f (u,r))
    (hf : ∀ r, Avoids (runLinks z t m) (fun u => f (u,r))) (b r : SUN 2) :
    factor β l k * total β S x (obs z t m f r) ≤ total β S x (obs z t m f b) :=
  Chunk.compare β l k hl hk S x z t m hn hL hs f hpos hf b r

example (β : ℕ → ℝ) (h K l b : ℕ → ℕ)
    (hh : ∀ᶠ k in atTop, 4 ≤ l k ∧ 0 < b k ∧ b k * l k ≤ h k ∧ spreadPrice (β k) (l k) ≤ 1/2)
    (hr : Tendsto (fun k => (K k:ℝ) * (1/2 : ℝ)^(b k)) atTop (𝓝 0))
    (c : ℝ) (hc : 0 < c) :
    ∀ᶠ k in atTop, ∀ n : ℕ, ∀ [NeZero (n*h k)] (i j : Fin n)
      (x : LatticeConfig 2 (n*h k)) (ι : Type) [Fintype ι]
      (z : ι → LatticeSite (n*h k)) (m d : ι → ℕ),
      Fintype.card ι ≤ K k → (∀ r, Hits (h k) j (z r 0)) →
      (∀ r, h k ≤ m r) → (∀ r, m r ≤ n*h k) →
      (∀ r, 0 < d r) → (∀ r, d r < n*h k) →
      (∀ r s, s ≠ r → z r 2 ≠ z s 2 ∧ z r 2 ≠ z s 2 + (d s : ZMod (n*h k))) →
      ∀ (f : C(ι → SUN 2, ℝ)) (Y : C(LatticeConfig 2 (n*h k), ℝ)),
      let A := mask (h:=h k) 0 i
      let B := mask (h:=h k) 0 j
      Supports (spatialRim 0 B A) Y → conditionalMean (β k) (A ∪ B) Y x = 0 →
      signedPair (β k) (A ∪ B) c
        (f.comp (pack (fun r => rectRoute (z r) (m r) (d r)))) Y x ≤ 0 :=
  Chunk.physical_family β h K l b hh hr c hc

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
      ∀ (ι : Type) [Fintype ι] (b : ι → Route (n*h)), Valid S b →
      (∀ r, (b r).links ⊆ spatialRow (cutTime h j a)) →
      ∀ l k : ℕ, 4 ≤ l → 0 < k → (∀ r, k*l ≤ (b r).m) →
      ∀ f : C(Λ × (ι → SUN 2), ℝ),
      (∀ r v, Avoids (b r).links (fun u => f (u,v))) →
      ∀ Z : C(Λ,ℝ), (∀ u, (∫ v, f (u,v) ∂(rotations ι)) = Z u) →
      let W := rotated (pack b) f 1
      let p := (factor β l k)^(Fintype.card ι)
      p * total β S x ((Q a-Z)*(Q a-Z)) <
        4 * total β S x ((Q a-W)*(Q a-W)) + (2*p+4)*stepPrice h*E a ∧
      (Z = 0 → (2*p*(1-stepPrice h)-1) * E a < total β S x ((Q a-W)*(Q a-W))) :=
  Chunk.retention β hn hh i j ha hord x X Y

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
      ∀ (ι : Type) [Fintype ι] (b : ι → Route (n*h)), Valid S b →
      (∀ r, (b r).links ⊆ spatialRow (cutTime h j a)) →
      ∀ l k : ℕ, 4 ≤ l → 0 < k → (∀ r, k*l ≤ (b r).m) →
      ∀ C₀ : Finset (Link (n*h)), (∀ r, Disjoint C₀ (b r).links) →
      ∀ f : C(Λ × (ι → SUN 2), ℝ), (∀ v, Supports C₀ (fun u => f (u,v))) →
      let W := rotated (pack b) f 1
      let p := (factor β l k)^(Fintype.card ι)
      ∃ Z : C(Λ,ℝ), Supports C₀ Z ∧
        (∀ u, (∫ v, f (u,v) ∂(rotations ι)) = Z u) ∧
        p * total β S x ((Q a-Z)*(Q a-Z)) <
          4 * total β S x ((Q a-W)*(Q a-W)) + (2*p+4)*stepPrice h*E a :=
  Chunk.restricted_support β hn hh i j ha hord x X Y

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
      ∀ (ι : Type) [Fintype ι] (b : ι → Route (n*h)), Valid S b →
      (∀ r, (b r).links ⊆ spatialRow (cutTime h j a)) →
      ∀ l k : ℕ, 4 ≤ l → 0 < k → (∀ r, k*l ≤ (b r).m) →
      ∀ f : C(Λ × (ι → SUN 2), ℝ),
      (∀ r v, Avoids (b r).links (fun u => f (u,v))) →
      (∀ u, (∫ v, f (u,v) ∂(rotations ι)) = 0) →
      let W := rotated (pack b) f 1
      (2*(factor β l k)^(Fintype.card ι)*(1-stepPrice h)-1) * E a <
        total β S x ((Q a-W)*(Q a-W)) :=
  Chunk.obstruction β hn hh i j ha hord x X Y
