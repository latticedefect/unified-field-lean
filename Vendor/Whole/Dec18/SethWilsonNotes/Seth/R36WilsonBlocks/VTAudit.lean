import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.VTScale

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Filter MeasureTheory R35.Twist R35.Block R35.Cut R35.Spokes StatementsV3 YMIRBasin.ConcreteLink
open scoped Topology

#print axioms ProbabilityTheory.integral_condVar_add_variance_condExp
#print axioms Real.exp_bound_div_one_sub_of_interval
#print axioms Real.add_one_le_exp
#print axioms Real.sq_sqrt
#print axioms MeasureTheory.integral_finsetSum
#print axioms Real.exp_log
#print axioms ZMod.val_natCast_of_lt
#print axioms Nat.ceil_lt_add_one
#print axioms Real.log_le_sub_one_of_pos
#print axioms Finset.single_le_sum
#print axioms Finset.sum_const
#print axioms tendsto_natCast_atTop_atTop
#print axioms R35.Twist.edge_log
#print axioms R35.Twist.nested_threshold
#print axioms R35.Twist.sub_cross
#print axioms R35.Twist.sub_total
#print axioms R35.Twist.response_drop
#print axioms R35.Twist.response_energy
#print axioms R35.Twist.diagonal_square
#print axioms R35.Twist.hat_total
#print axioms R35.Twist.probe_nonneg
#print axioms R35.Twist.probe_sum
#print axioms R35.Twist.sum_drop
#print axioms R35.Twist.sum_mono
#print axioms R35.Twist.charge_square
#print axioms R35.Twist.charge_range
#print axioms R35.Twist.sum_from_patch
#print axioms R35.Twist.wilson_sum
#print axioms R35.Twist.exp_pair_small
#print axioms R35.Twist.bins_residual
#print axioms R35.Twist.class_from_sum
#print axioms R35.Twist.class_small
#print axioms R35.Twist.nested_sum
#print axioms R35.Twist.physical_sum
#print axioms R35.Twist.sum_count
#print axioms R35.Twist.sum_positive
#print axioms R35.Twist.layers_bound
#print axioms R35.Twist.exclusive_distance
#print axioms R35.Twist.band_mono
#print axioms R35.Twist.band_inside
#print axioms R35.Twist.slow_layer
#print axioms R35.Twist.nested_obstruction
#print axioms R35.Twist.rate_eventually
#print axioms R35.Twist.physical_obstruction

example {α : Type*} {m₀ m : MeasurableSpace α} (hm : m ≤ m₀)
    {P : @Measure α m₀} [IsProbabilityMeasure P] {X : α → ℝ} (hX : MemLp X 2 P) :
    (∫ u, ProbabilityTheory.condVar m X P u ∂P) +
      ProbabilityTheory.variance (MeasureTheory.condExp m P X) P =
        ProbabilityTheory.variance X P :=
  ProbabilityTheory.integral_condVar_add_variance_condExp hm hX

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

example (β : ℝ) (S R : Finset (Link L)) (x : Ω)
    (hL : 2 ≤ L) (hr : R ⊆ S) (z : LatticeSite L) (hs : (z,(1:Fin 4)) ∈ R)
    (hb : |β| ≤ 1/(64*Real.pi))
    (Y : C(Ω,ℝ)) (hy : Supports Rᶜ Y) (hz : conditionalMean β S Y x = 0)
    (g : C(SUN 2,ℝ)) (hg : ∀ b q, g (b*q*b⁻¹) = g q) :
    let X := g.comp (faceMap z)
    2 * conditionalMean β S (X*Y) x ≤
      2/5 * (conditionalMean β S (X*X) x + conditionalMean β S (Y*Y) x) :=
  sub_nonpos.mp (class_small β S R x hL hr z hs hb Y hy hz g hg)

example (β : ℝ) (S R D : Finset (Link L)) (x : Ω) (hL : 2 ≤ L)
    (hr : R ⊆ S) (hd : D ⊆ R) (z : LatticeSite L) (hs : (z,(1:Fin 4)) ∈ R)
    (N : ℕ) (hN : 0 < N) (hn : 1600 * Real.pi * |β| ≤ (N:ℝ))
    (lo hi : Fin (N+1) → ℝ) (hl : ∀ i, 0 ≤ lo i)
    (hq : ∀ i u, lo i ≤ conditionalMean β D (phaseProbes z N i) u ∧
      conditionalMean β D (phaseProbes z N i) u ≤ hi i)
    (hb : ∑ i, (Real.sqrt (hi i) - Real.sqrt (lo i))^2 ≤ 9/64)
    (Y : C(Ω,ℝ)) (hy : Supports Rᶜ Y) (hz : conditionalMean β S Y x = 0)
    (g : C(SUN 2,ℝ)) (hg : ∀ b q, g (b*q*b⁻¹) = g q) :
    signedPair β S (2/5) (g.comp (faceMap z)) Y x ≤ 0 :=
  class_from_sum β S R x hL hr z hs N hN hn
    ((sum_from_patch β S R D x hr hd z N lo hi hl hq).trans hb) Y hy hz g hg

example (β : ℕ → ℝ) (h : ℕ → ℕ) (hh : Tendsto h atTop atTop)
    (hr : Tendsto (fun k => |β k| / (h k:ℝ)) atTop (𝓝 0)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ (n : ℕ) [NeZero (n*h k)] (i j : Fin n)
      (x : LatticeConfig 2 (n*h k)) (z : LatticeSite (n*h k)) (m : ℕ),
      8 ≤ n → ¬ Apart i j → Hits (h k) j (z 0) → ¬ Hits (h k) i (z 0) →
      h k ≤ m → m < n*h k →
      ∀ (Y : C(LatticeConfig 2 (n*h k),ℝ)) (f : C(SUN 2 × SUN 2,ℝ)), Simultaneous f →
      let A := mask (h:=h k) 0 i
      let B := mask (h:=h k) 0 j
      let S := A ∪ B
      let N := ⌈1600 * Real.pi * |β k|⌉₊ + 1
      let D := timeBand S (z 0)
      let u := onCollar S x
      let p := pt z 0 m
      Supports (spatialRim 0 B A) Y → conditionalMean (β k) S Y u = 0 →
      0 < signedPair (β k) S (15/34) (nestedPair z m f) Y u →
      ∃ l, h k/3 ≤ l ∧ l < 2*(h k/3) ∧ 9/64 < responseSum (β k) S (D l) u p N ∧
        layerLoss (β k) S (D (l+1)) (D l) u p N <
          ε * responseSum (β k) S (D l) u p N := by
  filter_upwards [physical_obstruction β h hh hr ε he] with k hk
  intro n _ i j x z m hn ha ht hti hm hl Y f hf A B S N D u p hy hz hfail
  exact hk n i j u z m hn ha ht hti hm hl Y f hf hy hz hfail
