import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.JFScale

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Filter MeasureTheory R35.Twist R35.Block R35.Cut R35.Spokes StatementsV3 YMIRBasin.ConcreteLink
open scoped Topology

#print axioms MeasureTheory.measurePreserving_pi
#print axioms MeasureTheory.measurePreserving_eval
#print axioms MeasureTheory.integral_integral_swap
#print axioms MeasureTheory.integral_mul_right_eq_self
#print axioms MeasureTheory.integral_mul_left_eq_self
#print axioms continuous_parametric_integral_of_continuous
#print axioms Real.add_one_le_exp
#print axioms R35.Twist.spread_one
#print axioms R35.Twist.joint_moment
#print axioms R35.Twist.joint_square
#print axioms R35.Twist.square_total
#print axioms R35.Twist.joint_haar
#print axioms R35.Twist.rotate_pack
#print axioms R35.Twist.joint_rotate
#print axioms R35.Twist.joint_residual
#print axioms R35.Twist.joint_signed
#print axioms R35.Twist.square_transfer
#print axioms R35.Twist.rect_valid
#print axioms R35.Twist.end_plaquette
#print axioms R35.Twist.end_phase
#print axioms R35.Twist.end_avoids
#print axioms R35.Twist.family_signed
#print axioms R35.Twist.physical_family
#print axioms R35.Twist.family_exclusion
#print axioms R35.Twist.edgeAverage_conj
#print axioms R35.Twist.edgeAverage_unit
#print axioms R35.Twist.nested_lift
#print axioms R35.Twist.nested_square
#print axioms R35.Twist.nested_transfer
#print axioms R35.Twist.nested_necessary
#print axioms R35.Twist.nested_threshold
#print axioms R35.Twist.nested_detail
#print axioms R35.Twist.physical_nested_detail

example {L : ℕ} [NeZero L] {ι : Type} [Fintype ι]
    (β : ℝ) (S : Finset (Link L)) (x : LatticeConfig 2 L) (a : ι → Route L)
    (ha : Valid S a) (f : C(ι → SUN 2, ℝ)) (Y : C(LatticeConfig 2 L, ℝ))
    (hy : ∀ i, Avoids (a i).links Y) (hz : conditionalMean β S Y x = 0)
    (c : ℝ) (hc : 0 < c)
    (he : 1 - Real.exp (-(∑ i, 32*Real.pi^2*|β| / (a i).m)) ≤ c^2) :
    let E := fun F => conditionalMean β S F x
    let X := f.comp (pack a)
    2 * E (X*Y) ≤ c * (E (X*X) + E (Y*Y)) :=
  sub_nonpos.mp (joint_signed β S x a ha f Y hy hz c hc he)

example {L : ℕ} [NeZero L] (z : LatticeSite L) (m : ℕ) (u : LatticeConfig 2 L)
    (g : C(SUN 2, ℝ)) (hg : ∀ b q, g (b*q*b⁻¹) = g q) :
    g ((rectangle z 0 m 1 u)⁻¹ * rectangle z 0 (m+1) 1 u) =
      g (plaquetteHolonomy u (pt z 0 m) 1 2) :=
  DFunLike.congr_fun (nested_lift z m g hg).2 u

example {L : ℕ} [NeZero L] (β : ℝ) (S : Finset (Link L)) (x : LatticeConfig 2 L)
    (z : LatticeSite L) (m : ℕ) (hm : 4 ≤ m) (hl : m < L)
    (hs : runLinks z 0 m ⊆ S) (Y : C(LatticeConfig 2 L, ℝ)) (hy : Avoids (runLinks z 0 m) Y)
    (he : 32 * Real.pi^2 * |β| / m ≤ 1/25)
    (hb : ∀ g : C(SUN 2, ℝ), (∀ b q, g (b*q*b⁻¹) = g q) →
       signedPair β S (2/5) (endFace z m g) Y x ≤ 0)
    (f : C(SUN 2 × SUN 2, ℝ)) (hf : Simultaneous f) :
    let E := fun F => conditionalMean β S F x
    let X := nestedPair z m f
    2 * E (X*Y) ≤ 15/34 * (E (X*X) + E (Y*Y)) :=
  sub_nonpos.mp (nested_threshold β S x z m hm hl hs Y hy he hb f hf)

example (β : ℕ → ℝ) (h : ℕ → ℕ)
    (hh : ∀ᶠ k in atTop, 4 ≤ h k)
    (hr : Tendsto (fun k => |β k| / (h k:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∀ n : ℕ, ∀ [NeZero (n*h k)] (i j : Fin n)
      (x : LatticeConfig 2 (n*h k)) (z : LatticeSite (n*h k)) (m : ℕ),
      Hits (h k) j (z 0) → h k ≤ m → m < n*h k →
      ∀ (f : C(SUN 2 × SUN 2, ℝ)), Simultaneous f →
      ∀ (Y : C(LatticeConfig 2 (n*h k), ℝ)),
      let A := mask (h:=h k) 0 i
      let B := mask (h:=h k) 0 j
      let E := fun F => conditionalMean (β k) (A ∪ B) F (onCollar (A ∪ B) x)
      let X := nestedPair z m f - endFace z m (edgeAverage f)
      Supports (spatialRim 0 B A) Y →
      2 * E (X*Y) ≤ 15/34 * (E (X*X) + E (Y*Y)) := by
  filter_upwards [physical_nested_detail β h hh hr (15/34) (by norm_num)] with k hk
  intro n _ i j x z m ht hm hl f hf Y A B E X hy
  exact sub_nonpos.mp (hk n i j (onCollar (A ∪ B) x) z m ht hm hl f hf Y hy)
