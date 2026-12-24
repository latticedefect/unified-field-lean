import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.LCScale

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Filter MeasureTheory R35.Twist R35.Block R35.Cut R35.Spokes StatementsV3 YMIRBasin.ConcreteLink
open scoped Topology

#print axioms Real.abs_cos_sub_cos_le
#print axioms Real.add_one_le_exp
#print axioms Real.arccos_cos
#print axioms MeasureTheory.measurePreserving_eval
#print axioms MeasureTheory.integral_integral_swap
#print axioms MeasureTheory.integral_finsetSum
#print axioms MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
#print axioms ContinuousMap.sum_apply
#print axioms Nat.le_ceil
#print axioms R35.Twist.square_transfer
#print axioms R35.Twist.nested_square
#print axioms R35.Twist.nested_threshold
#print axioms R35.Twist.edge_log
#print axioms R35.Twist.fill_edge
#print axioms R35.Twist.fill_off
#print axioms R35.Twist.face_fill
#print axioms R35.Twist.fill_ratio
#print axioms R35.Twist.refresh_fill
#print axioms R35.Twist.gridPoint_bounds
#print axioms R35.Twist.tent_nonneg
#print axioms R35.Twist.tent_sum
#print axioms R35.Twist.tent_close
#print axioms R35.Twist.orbit_fixed
#print axioms R35.Twist.orbit_integral
#print axioms R35.Twist.orbit_radial
#print axioms R35.Twist.diag_dist
#print axioms R35.Twist.orbit_near
#print axioms R35.Twist.bin_square
#print axioms R35.Twist.hat_nonneg
#print axioms R35.Twist.hat_sum
#print axioms R35.Twist.hat_conj
#print axioms R35.Twist.fan_conj
#print axioms R35.Twist.fan_sq
#print axioms R35.Twist.class_squares
#print axioms R35.Twist.link_squares
#print axioms R35.Twist.coarse_square
#print axioms R35.Twist.coarse_threshold
#print axioms R35.Twist.nested_fan
#print axioms R35.Twist.gram_value
#print axioms R35.Twist.response_cross
#print axioms R35.Twist.gram_sign
#print axioms R35.Twist.fan_from_gram
#print axioms R35.Twist.class_from_gram
#print axioms R35.Twist.interior_in
#print axioms R35.Twist.nested_gram
#print axioms R35.Twist.null_square
#print axioms R35.Twist.class_tail
#print axioms R35.Twist.nested_tail
#print axioms R35.Twist.physical_angles

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

example (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (hL : 2 ≤ L) (z : LatticeSite L) (hs : (z,(1:Fin 4)) ∈ S)
    (N : ℕ) (hN : 0 < N) (hn : 1600 * Real.pi * |β| ≤ (N:ℝ))
    (g : C(SUN 2, ℝ)) (hg : ∀ b q, g (b*q*b⁻¹) = g q)
    (Y : C(Ω,ℝ)) (hy : Avoids {(z,1)} Y) (c : ℝ) :
    let X := g.comp (faceMap z)
    let A := (fan N (fun i => binMean (hat N i) g)).comp (faceMap z)
    let E := fun F => conditionalMean β S F x
    (9801/10000:ℝ) * E ((c • A - Y)*(c • A - Y)) ≤ E ((c • X - Y)*(c • X - Y)) := by
  have h := coarse_square β S x hL z hs N hN hn g hg Y hy c
  dsimp only at h
  rw [total_eq, total_eq, ← mul_assoc, show (99/100:ℝ)^2 = 9801/10000 by norm_num] at h
  exact le_of_mul_le_mul_right h (pinned_mass_pos _ _ _)

example (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (hL : 2 ≤ L) (z : LatticeSite L) (hs : (z,(1:Fin 4)) ∈ S)
    (N : ℕ) (hN : 0 < N) (hn : 1600 * Real.pi * |β| ≤ (N:ℝ))
    (g : C(SUN 2,ℝ)) (hg : ∀ b q, g (b*q*b⁻¹) = g q)
    (ht : ∀ i, (∫ p, tent N i (phase p) * g p ∂(sunHaar 2)) = 0)
    (Y : C(Ω,ℝ)) (hy : ∀ u v : Ω, (∀ e : Link L, e ≠ (z,1) →
      u e.1 e.2 = v e.1 e.2) → Y u = Y v) :
    let X : C(Ω,ℝ) := ⟨fun u => g (plaquetteHolonomy u z 1 2),
      g.continuous.comp (plaquetteHolonomy_continuous _ _ _)⟩
    let E := fun F => conditionalMean β S F x
    2 * E (X*Y) ≤ 1/7 * (E (X*X) + E (Y*Y)) :=
  sub_nonpos.mp (class_tail β S x hL z hs N hN hn g hg ht Y
    (fun u v h => hy u v fun e he => h e fun h' => he (Finset.mem_singleton.mp h')))

example (β : ℝ) (S R : Finset (Link L)) (x : Ω)
    (hL : 2 ≤ L) (hr : R ⊆ S) (z : LatticeSite L) (hs : (z,(1:Fin 4)) ∈ R)
    (N : ℕ) (hN : 0 < N) (hn : 1600 * Real.pi * |β| ≤ (N:ℝ))
    (hM : ∀ a : Fin (N+1) → ℝ,
      gramValue β S x (fun i => rowResponse β S R x (phaseProbes z N i)) a ≤
        (9/64:ℝ) * gramValue β S x (phaseProbes z N) a)
    (Y : C(Ω,ℝ)) (hy : Supports Rᶜ Y) (hz : conditionalMean β S Y x = 0)
    (g : C(SUN 2,ℝ)) (hg : ∀ b q, g (b*q*b⁻¹) = g q) :
    signedPair β S (2/5) (g.comp (faceMap z)) Y x ≤ 0 := by
  apply class_from_gram β S R x hL hr z hs N hN hn _ Y hy hz g hg
  unfold PhaseGram
  rw [show (3/8:ℝ)^2 = 9/64 by norm_num]
  exact hM

example (β : ℕ → ℝ) (h : ℕ → ℕ)
    (hh : ∀ᶠ k in atTop, 4 ≤ h k)
    (hr : Tendsto (fun k => |β k| / (h k:ℝ)) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ∀ n : ℕ, ∀ [NeZero (n*h k)] (i j : Fin n)
      (x : LatticeConfig 2 (n*h k)) (z : LatticeSite (n*h k)) (m : ℕ),
      Hits (h k) j (z 0) → h k ≤ m → m < n*h k →
      ∀ (Y : C(LatticeConfig 2 (n*h k), ℝ)) (f : C(SUN 2 × SUN 2, ℝ)), Simultaneous f →
      let A := mask (h:=h k) 0 i
      let B := mask (h:=h k) 0 j
      let N := ⌈1600 * Real.pi * |β k|⌉₊ + 1
      let u := onCollar (A ∪ B) x
      Supports (spatialRim 0 B A) Y →
      (NullMoments N (edgeAverage f) →
        signedPair (β k) (A ∪ B) (1/4) (nestedPair z m f) Y u ≤ 0) ∧
      (PhaseGram (β k) (A ∪ B) (interiorOf A B) u (pt z 0 m) N →
        conditionalMean (β k) (A ∪ B) Y u = 0 →
        signedPair (β k) (A ∪ B) (15/34) (nestedPair z m f) Y u ≤ 0) := by
  filter_upwards [physical_angles β h hh hr] with k hk
  intro n _ i j x z m ht hm hl Y f hf A B N u hy
  exact hk n i j u z m ht hm hl Y f hf hy
