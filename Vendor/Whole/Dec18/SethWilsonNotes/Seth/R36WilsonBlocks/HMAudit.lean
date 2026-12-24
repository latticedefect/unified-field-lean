import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.HMTorus

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Filter R35.Twist R35.Block R35.Cut R35.Spokes StatementsV3 YMIRBasin.ConcreteLink

#print axioms MeasureTheory.measurePreserving_eval
#print axioms MeasureTheory.measurePreserving_mul_left
#print axioms MeasureTheory.measurePreserving_mul_right
#print axioms one_add_mul_le_pow
#print axioms tendsto_pow_const_mul_const_pow_of_lt_one
#print axioms R35.Twist.coin_bounds
#print axioms R35.Twist.coin_fixed
#print axioms R35.Twist.coin_mass
#print axioms R35.Twist.haar_union
#print axioms R35.Twist.haar_keep
#print axioms R35.Twist.haar_positive
#print axioms R35.Twist.haar_coin_identity
#print axioms R35.Twist.loop_cont
#print axioms R35.Twist.loop_away
#print axioms R35.Twist.loop_haar
#print axioms R35.Twist.tracks_card
#print axioms R35.Twist.tracks_spatial
#print axioms R35.Twist.tracks_unique
#print axioms R35.Twist.circuit_support
#print axioms R35.Twist.tracks_separated
#print axioms R35.Twist.circuit_haar
#print axioms R35.Twist.miss_pos
#print axioms R35.Twist.miss_fixed
#print axioms R35.Twist.miss_step
#print axioms R35.Twist.leftOver_bounds
#print axioms R35.Twist.miss_identity
#print axioms R35.Twist.same_haar
#print axioms R35.Twist.strand_lower
#print axioms R35.Twist.refresh_comm
#print axioms R35.Twist.retained_nonneg
#print axioms R35.Twist.family_lower
#print axioms R35.Twist.haar_variance
#print axioms R35.Twist.whole_spatial
#print axioms R35.Twist.track_whole
#print axioms R35.Twist.bundle_average
#print axioms R35.Twist.bundle_square
#print axioms R35.Twist.winding_count
#print axioms R35.Twist.miss_budget
#print axioms R35.Twist.winding_signed
#print axioms R35.Twist.block_winding
#print axioms R35.Twist.winding_budget
#print axioms R35.Twist.volume_winding
#print axioms R35.Twist.winding_exclusion

example {L : ℕ} [NeZero L] (β : ℝ) (S : Finset (Link L))
    (x : LatticeConfig 2 L) (t : ZMod L) (hs : whole t ⊆ S)
    (f : C((Fin 3 × (ZMod L × ZMod L) → SUN 2), ℝ)) (Y : C(LatticeConfig 2 L, ℝ))
    (hy : Supports (whole t)ᶜ Y) (hz : conditionalMean β S Y x = 0)
    (c : ℝ) (hc : 0 < c) (hb : 3 * (L:ℝ)^2 * (1 - Real.exp (-(32 * |β|))) ^ L ≤ c^2) :
    let X := f.comp (bundleAt t)
    let E := fun F => conditionalMean β S F x
    2 * E (X*Y) ≤ c * (E (X*X) + E (Y*Y)) :=
  sub_nonpos.mp (winding_signed β S x t hs f Y hy hz c hc hb)

example (β : ℕ → ℝ) (n : ℕ → ℕ → ℕ) (h : ℕ → ℕ)
    [∀ k v, NeZero (n k v * h k)] (hh : ∀ k, 2 ≤ h k)
    (hn : ∀ k, Tendsto (n k) atTop atTop) :
    ∀ k, ∀ᶠ v in atTop, ∀ i j : Fin (n k v), ∀ x : LatticeConfig 2 (n k v * h k),
      ∀ t : ZMod (n k v * h k), Hits (h k) j t →
      ∀ (f : C(Windings (n k v * h k), ℝ)) (Y : C(LatticeConfig 2 (n k v * h k), ℝ)),
      let A := mask (h:=h k) 0 i
      let B := mask (h:=h k) 0 j
      let E := fun F => conditionalMean (β k) (A ∪ B) F (onCollar (A ∪ B) x)
      let X := f.comp (bundleAt t)
      Supports (spatialRim 0 B A) Y → E Y = 0 →
      2 * E (X * Y) ≤ 15/34 * (E (X*X) + E (Y*Y)) := by
  intro k
  filter_upwards [volume_winding β n h hh hn (15/34) (by norm_num) k] with v hv
  intro i j x t ht f Y A B E X hy hz
  exact sub_nonpos.mp (hv i j (onCollar (A ∪ B) x) t ht f Y hy hz)

example (β : ℕ → ℝ) (n : ℕ → ℕ → ℕ) (h : ℕ → ℕ)
    [∀ k v, NeZero (n k v * h k)] (hh : ∀ k, 2 ≤ h k)
    (hn : ∀ k, Tendsto (n k) atTop atTop) :
    ∀ k, ∀ᶠ v in atTop, ∀ i j : Fin (n k v), ∀ x : LatticeConfig 2 (n k v * h k),
      ∀ X Y : C(LatticeConfig 2 (n k v * h k), ℝ),
      let A := mask (h:=h k) 0 i
      let B := mask (h:=h k) 0 j
      let E := fun F => conditionalMean (β k) (A ∪ B) F x
      Supports (spatialRim 0 B A) Y → E Y = 0 →
      15/34 * (E (X*X) + E (Y*Y)) < 2 * E (X*Y) →
      ∀ t : ZMod (n k v * h k), Hits (h k) j t → ∀ f : C(Windings (n k v * h k), ℝ),
      let W := f.comp (bundleAt t)
      E (X*X) < 6 * E ((X-W)*(X-W)) := by
  intro k
  filter_upwards [winding_exclusion β n h hh hn k] with v hv
  intro i j x X Y A B E hy hz hbad t ht f W
  have ha := hv i j x X Y hy hz (sub_pos.mpr hbad) t ht f
  change total (β k) (A ∪ B) x (X * X) <
    6 * total (β k) (A ∪ B) x ((X-W)*(X-W)) at ha
  rw [total_eq, total_eq, ← mul_assoc] at ha
  exact lt_of_mul_lt_mul_right ha (pinned_mass_pos _ _ _).le
