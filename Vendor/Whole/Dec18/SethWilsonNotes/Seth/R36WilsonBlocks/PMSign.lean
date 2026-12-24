import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.PMSeam
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.PMWire

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

variable {S : Finset (Link L)}

theorem swing_fixed (l : List (Wire S)) (V : C(Ω, ℝ))
    (hv : ∀ a ∈ l, ∀ e ∈ a.links, ∀ u, V (toggle e u) = V u) (u : Ω) :
    V (swing l u) = V u := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [swing, hv a List.mem_cons_self a.pivot a.mem]
    exact ih fun b hb => hv b (List.mem_cons_of_mem _ hb)

/-- Centering X introduces a constant in its sign reversal. The resulting
extra square has a favorable sign. -/
theorem seam_signed (β : ℝ) (x : Ω) (l : List (Wire S)) (X Y : C(Ω, ℝ)) (a c : ℝ)
    (hc : cost β l ≤ c) (hc' : c ≤ 1)
    (hx : total β S x X = 0) (hy : total β S x Y = 0) (hX : coherent l X)
    (hodd : ∀ u, X (swing l u) = -X u - 2*a)
    (hY : ∀ b ∈ l, ∀ e ∈ b.links, ∀ u, Y (toggle e u) = Y u) :
    signedPair β S c X Y x ≤ 0 := by
  let F := (X - Y) * (X - Y)
  have hf (u : Ω) : 0 ≤ F u := mul_self_nonneg _
  have he : coherent l F := by
    intro b hb e he u
    simp only [F, ContinuousMap.mul_apply, ContinuousMap.sub_apply, hX b hb e he,
      hY b hb e he, hY b hb b.pivot b.mem]
  have h := total_seam β x l F hf he
  have h₁ := total_nonneg β S x F hf
  have h₂ := total_nonneg β S x (afterSwing l F) (fun u => hf _)
  have hs : (1-c)*total β S x (afterSwing l F) ≤ (1+c)*total β S x F :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hc 1) h₂).trans
      (h.trans (mul_le_mul_of_nonneg_right (by linarith only [hc]) h₁))
  have hG : afterSwing l F = X * X + Y * Y + (2:ℝ) • (X*Y) +
      (4*a) • (X + Y) + ContinuousMap.const Ω (4*a^2) := by
    ext u
    change (X (swing l u) - Y (swing l u)) * (X (swing l u) - Y (swing l u)) =
      X u * X u + Y u * Y u + 2 * (X u * Y u) + 4*a*(X u + Y u) + 4*a^2
    rw [hodd, swing_fixed l Y hY]
    ring
  have hF : F = X * X + Y * Y - (2:ℝ) • (X*Y) := by
    ext u
    change (X u - Y u) * (X u - Y u) = X u * X u + Y u * Y u - 2 * (X u * Y u)
    ring
  rw [hG, hF] at hs
  simp only [map_add, map_sub, map_smul, smul_eq_mul, hx, hy, total_const,
    mul_zero, add_zero] at hs
  have hp := pinned_mass_pos β S x
  have hq := mul_nonneg (sub_nonneg.mpr hc') (mul_nonneg
    (show 0 ≤ 4 * a^2 by positivity) hp.le)
  have hd : 2*total β S x (X*Y) ≤ c*(total β S x (X*X) + total β S x (Y*Y)) := by
    linarith only [hs,hq]
  rw [total_eq, total_eq, total_eq, ← mul_assoc, ← add_mul, ← mul_assoc] at hd
  exact sub_nonpos.mpr (le_of_mul_le_mul_right hd hp)

def centeredAt (β : ℝ) (S : Finset (Link L)) (x : Ω) (U : C(Ω, ℝ)) : C(Ω, ℝ) :=
  U - ContinuousMap.const Ω (conditionalMean β S U x)

theorem total_centeredAt (β : ℝ) (S : Finset (Link L)) (x : Ω) (U : C(Ω, ℝ)) :
    total β S x (centeredAt β S x U) = 0 := by
  rw [centeredAt, map_sub, total_const, total_eq, sub_self]

theorem centered_seam (β : ℝ) (x : Ω) (l : List (Wire S)) (U V : C(Ω, ℝ)) (c : ℝ)
    (hc : cost β l ≤ c) (hc' : c ≤ 1) (hu : coherent l U)
    (hodd : ∀ u, U (swing l u) = -U u)
    (hv : ∀ b ∈ l, ∀ e ∈ b.links, ∀ u, V (toggle e u) = V u) :
    signedPair β S c (centeredAt β S x U) (centeredAt β S x V) x ≤ 0 := by
  refine seam_signed β x l _ _ (conditionalMean β S U x) c hc hc'
    (total_centeredAt ..) (total_centeredAt ..) ?_ ?_ ?_
  · intro b hb e he u
    simp only [centeredAt, ContinuousMap.sub_apply, ContinuousMap.const_apply, hu b hb e he]
  · intro u
    simp only [centeredAt, ContinuousMap.sub_apply, ContinuousMap.const_apply, hodd]
    ring
  · intro b hb e he u
    simp only [centeredAt, ContinuousMap.sub_apply, ContinuousMap.const_apply, hv b hb e he]

/-- A single free winding line, with no geometric condition on the other
probe except invariance under its flips. -/
theorem centered_strand (β : ℝ) (x : Ω) (z : LatticeSite L) (t : ℕ)
    (hs : strand z t ⊆ S) (U V : C(Ω, ℝ)) (c : ℝ)
    (hc : damp β ^ L ≤ c) (hc' : c ≤ 1)
    (hu : ∀ e ∈ strand z t, ∀ u, U (toggle e u) = -U u)
    (hv : ∀ e ∈ strand z t, ∀ u, V (toggle e u) = V u) :
    signedPair β S c (centeredAt β S x U) (centeredAt β S x V) x ≤ 0 := by
  have hp : (pt z t 0, (1 : Fin 4)) ∈ strand z t :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (NeZero.pos L), rfl⟩
  let a : Wire S := ⟨strand z t, (pt z t 0, 1), hp, strand_card z t, hs, strand_separated z t⟩
  refine centered_seam β x [a] U V c (by simpa [cost] using hc) hc' ?_ ?_ ?_
  · intro b hb e he u
    obtain rfl := List.mem_singleton.mp hb
    exact (hu e he u).trans (hu _ hp u).symm
  · exact hu _ hp
  · intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact hv

theorem centered_readings (β : ℝ) (x : Ω) (z : LatticeSite L) (t t' : ℕ)
    (hs : strand z t ⊆ S) (hne : (t : ZMod L) ≠ (t' : ZMod L)) (c : ℝ)
    (hc : damp β ^ L ≤ c) (hc' : c ≤ 1) :
    signedPair β S c (centeredAt β S x (reading z t))
      (centeredAt β S x (reading z t')) x ≤ 0 :=
  centered_strand β x z t hs _ _ c hc hc' (reading_odd z t) (reading_fixed z t t' hne)

/-- The precise obstruction pair, now centered separately on each fiber.
No restriction on the exterior or on the relative size of h and β. -/
theorem facing_readings {n h : ℕ} [NeZero (n*h)] (hn : 8 ≤ n) (hh : 2 ≤ h)
    (i j : Fin n) (hi : i.val = 0) (hj : j.val = 1)
    (β : ℝ) (x : LatticeConfig 2 (n*h)) (z : LatticeSite (n*h)) (hz : z 0 = -1)
    (c : ℝ) (hc : damp β ^ (n*h) ≤ c) (hc' : c ≤ 1) :
    let A := mask (h:=h) 0 i ∪ mask (h:=h) 0 j
    signedPair β A c (centeredAt β A x (reading z (2*h)))
      (centeredAt β A x (reading z h)) x ≤ 0 := by
  intro A
  refine centered_readings β x z (2*h) h ?_ ?_ c hc hc'
  · refine strand_in z (2*h) A ?_
    intro v hv
    have ht : 1 ≤ 2*h := by omega
    have ht' : z 0 + ((2*h:ℕ) : ZMod (n*h)) = ((2*h-1:ℕ) : ZMod (n*h)) := by
      rw [hz, Nat.cast_sub ht, Nat.cast_one, sub_eq_add_neg, add_comm]
    rw [ht'] at hv
    exact Finset.mem_inter.mp ((faces_of_masks hn hh i j hi hj).2.1 v hv 1 (by decide)) |>.2
  · intro he
    have hb := Nat.mul_le_mul_right h hn
    have he' := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (by omega : 2*h < n*h),
      ZMod.val_natCast_of_lt (by omega : h < n*h)] at he'
    omega


theorem signed_total (β : ℝ) (x : Ω) (A : Finset (Link L)) (c : ℝ) (X Y : C(Ω, ℝ)) :
    signedPair β A c X Y x ≤ 0 ↔
    2 * total β A x (X*Y) ≤ c * (total β A x (X*X) + total β A x (Y*Y)) := by
  rw [total_eq, total_eq, total_eq, ← mul_assoc, ← add_mul, ← mul_assoc,
    mul_le_mul_iff_left₀ (pinned_mass_pos β A x), signedPair, sub_nonpos]

/-- A perturbation statement in the Wilson fiber norm. It retains the
entire mixed term between the approximation error and the second probe. -/
theorem sign_stable (β : ℝ) (x : Ω) (A : Finset (Link L)) (X Y W : C(Ω, ℝ))
    (hw : signedPair β A (1/100) W Y x ≤ 0)
    (he : 6 * total β A x ((X-W)*(X-W)) ≤ total β A x (X*X)) :
    signedPair β A (15/34) X Y x ≤ 0 := by
  rw [signed_total] at hw ⊢
  have hW : total β A x (W*W) ≤
      2 * total β A x (X*X) + 2 * total β A x ((X-W)*(X-W)) := by
    have ha : W * W = (2:ℝ) • (X*X) + (2:ℝ) • ((X-W)*(X-W)) -
        ((X + X - W)*(X + X - W)) := by
      ext u
      simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.sub_apply,
        ContinuousMap.smul_apply, smul_eq_mul]
      ring
    rw [ha, map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact sub_le_self _ (total_nonneg β A x _ (fun u => mul_self_nonneg _))
  have hE : (10:ℝ) • (X*Y) ≤ (10:ℝ) • (W*Y) + (25/2:ℝ) • ((X-W)*(X-W)) +
      (2:ℝ) • (Y*Y) := by
    intro u
    change 10*(X u * Y u) ≤ 10*(W u * Y u) + (25/2)*((X u - W u)*(X u - W u)) +
      2*(Y u * Y u)
    linarith only [sq_nonneg (5 * (X u - W u) - 2 * Y u)]
  have h := total_mono β A x hE
  simp only [map_add, map_smul, smul_eq_mul] at h
  have hx := total_nonneg β A x (X*X) (fun u => mul_self_nonneg _)
  have hy := total_nonneg β A x (Y*Y) (fun u => mul_self_nonneg _)
  linarith only [hw,he,hW,h,hx,hy]

theorem rim_invariant (A B : Finset (Link L)) (V : C(Ω, ℝ))
    (hv : Supports (spatialRim 0 B A) V) (e : Link L) (he : e ∈ B) (u : Ω) :
    V (toggle e u) = V u := by
  apply hv
  rintro ⟨p,d⟩ hk
  have ht := rim_out B A (Finset.mem_inter.mp (Finset.mem_filter.mp hk).1).1
  have hn : (p,d) ≠ e := fun h => Finset.mem_compl.mp ht (h ▸ he)
  exact if_neg hn

/-- Every violation has a quantitative distance from *each* coherent
odd approximation on the first rim. No symmetry is imposed on X or Y.
The list of wires and the approximation can depend on the observed fiber. -/
theorem far_of_bad (β : ℝ) (x : Ω) (A B : Finset (Link L)) (X Y : C(Ω, ℝ))
    (hv : Supports (spatialRim 0 B A) Y) (hy : conditionalMean β (A ∪ B) Y x = 0)
    (hbad : 0 < signedPair β (A ∪ B) (15/34) X Y x)
    (l : List (Wire (A ∪ B))) (hs : ∀ b ∈ l, b.links ⊆ B)
    (hc : cost β l ≤ 1/100) (U : C(Ω, ℝ)) (hu : coherent l U)
    (ho : ∀ u, U (swing l u) = -U u) :
    let W := centeredAt β (A ∪ B) x U
    total β (A ∪ B) x (X*X) < 6 * total β (A ∪ B) x ((X-W)*(X-W)) := by
  intro W
  have he : centeredAt β (A ∪ B) x Y = Y := by
    ext u
    rw [centeredAt, ContinuousMap.sub_apply, ContinuousMap.const_apply, hy, sub_zero]
  have hw := centered_seam β x l U Y (1/100) hc (by norm_num) hu ho
    (fun b hb e he => rim_invariant A B Y hv e (hs b hb he))
  rw [he] at hw
  exact lt_of_not_ge fun h => hbad.not_ge (sign_stable β x (A ∪ B) X Y W hw h)


/-- Volume first. The cutoff may change arbitrarily with k and there is
no restriction on the pinned field. No threshold uniform in k is claimed. -/
theorem volume_readings (β : ℕ → ℝ) (n : ℕ → ℕ → ℕ) (h : ℕ → ℕ)
    [∀ k v, NeZero (n k v * h k)] (hh : ∀ k, 2 ≤ h k)
    (hn : ∀ k, Tendsto (n k) atTop atTop) :
    ∀ k, ∀ᶠ v in atTop, ∀ i j : Fin (n k v), i.val = 0 → j.val = 1 →
      ∀ x : LatticeConfig 2 (n k v * h k), ∀ z : LatticeSite (n k v * h k), z 0 = -1 →
      let A := mask (h:=h k) 0 i ∪ mask (h:=h k) 0 j
      signedPair (β k) A (15/34) (centeredAt (β k) A x (reading z (2*h k)))
        (centeredAt (β k) A x (reading z (h k))) x ≤ 0 := by
  intro k
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (damp_bounds (β k)).1
    (damp_bounds (β k)).2
  obtain ⟨M, hM⟩ := eventually_atTop.1
    (hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 15/34)))
  filter_upwards [(hn k).eventually (eventually_ge_atTop (max 8 M))] with v hv
  intro i j hi hj x z hz
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hv
  refine facing_readings h₁ (hh k) i j hi hj (β k) x z hz (15/34) ?_ (by norm_num)
  exact (hM (n k v * h k) (h₂.trans (Nat.le_mul_of_pos_right _ (by have := hh k; omega)))).le

theorem volume_exclusion (β : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] (x : LatticeConfig 2 N) (A B : Finset (Link N))
      (X Y : C(LatticeConfig 2 N, ℝ)), Supports (spatialRim 0 B A) Y →
      conditionalMean β (A ∪ B) Y x = 0 → 0 < signedPair β (A ∪ B) (15/34) X Y x →
      ∀ l : List (Wire (A ∪ B)), l.length ≤ N^2 → (∀ b ∈ l, b.links ⊆ B) →
      ∀ U : C(LatticeConfig 2 N, ℝ), coherent l U → (∀ u, U (swing l u) = -U u) →
      let W := centeredAt β (A ∪ B) x U
      total β (A ∪ B) x (X*X) < 6 * total β (A ∪ B) x ((X-W)*(X-W)) := by
  filter_upwards [eventual_seam β (by norm_num : (0:ℝ) < 1/100)] with N hN
  intro _ x A B X Y hv hy hbad l hl hs U hu ho
  exact far_of_bad β x A B X Y hv hy hbad l hs (hN l hl) U hu ho

end R35.Twist
