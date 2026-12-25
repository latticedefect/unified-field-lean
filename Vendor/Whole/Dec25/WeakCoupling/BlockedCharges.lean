import Vendor.Whole.Dec25.WeakCoupling.BlockedArea
import Vendor.Whole.Dec25.ToricCode.SpanSheets
import Vendor.Whole.Dec25.ToricCode.SheetBridge

/-!
# Two static charges in the blocked theory: an area law from Wilson's weight at every coupling

**This is the 4D lattice theory with the blocked weight, not Wilson's theory at the coupling `β`.**

A static charge is a line that runs round the torus in one direction: `polyakov U ν x` is half the trace of the product of its links. `chargePair` is the
product of two of them, a distance `R` apart.

* **`obs_deletion`**: the deletion bound with an observable `F`, `|F| ≤ 1`: if on every set of faces that contains no member of `𝒲` the observable
  averages to zero, its integral is at most `∑ A ∈ 𝒲, (1 - c)^|A|` of the partition function. It is `deletion_deficit_le` with `F` as the weight of one more face.
* **`chargePair_area`**: for a weight with values in `[r, 1]`, `576 (1 - r) ≤ ½`, the average of the pair is at most `(576 (1 - r))^{min R (L-R) · L}`.
* **`blocked_charges`**: for every `β ≥ 0` and `0 < y < 1` there is a number of block steps from which on, for every side `L`, direction, place and distance
  `0 < R < L`, the average of the pair in the blocked theory is at most `y^{min R (L-R) · L}`: the area between the two lines. So the energy of the pair grows
  at least linearly in the distance, `-log y` a step.

What is not here: the closed `R × T` rectangle, and anything about Wilson's weight at weak coupling.

Used by name: `exists_spanSheet_subset`, `pairWord_irr`, `sum_spanSheets_le` (`ToricCode/SpanSheets.lean`), `deletion_deficit_le`,
`halfReTr_cs_mul`, `mk_reaches`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.WeakCoupling

open MeasureTheory StatementsV3 Filter Topology RH.HurwitzGauge RH.OneBox RH.CubeGlue RH.ToricCode
open YMCentre.Twist.ElectricRP (cs cs_zero cs_add cs_mul_cs_mul flipConfig integral_flipConfig neg_one_pow_val_add)
open YMCentre.Compactified (halfReTr)

variable {L : ℕ} [NeZero L]

/-! ## The deletion bound with an observable -/

theorem int_cfg {F : LatticeConfig 2 L → ℝ} (hF : Continuous F) : Integrable F (latticeHaar 2 L) :=
  hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem obs_deletion_one {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) {w : Face L → LatticeConfig 2 L → ℝ} (hw : ∀ p, Continuous (w p))
    (hl : ∀ p U, c ≤ w p U) (hu : ∀ p U, w p U ≤ 1) {F : LatticeConfig 2 L → ℝ} (hF : Continuous F) (hF1 : ∀ U, |F U| ≤ 1)
    (𝒲 : Finset (Finset (Face L)))
    (h : ∀ S : Finset (Face L), (¬∃ A ∈ 𝒲, A ⊆ S) → ∫ U, F U * ∏ p ∈ S, (w p U - c) ∂latticeHaar 2 L = 0) :
    ∫ U, F U * ∏ p, w p U ∂latticeHaar 2 L ≤ (∫ U, ∏ p, w p U ∂latticeHaar 2 L) * ∑ A ∈ 𝒲, (1 - c) ^ A.card := by
  classical
  have hF' := fun U => abs_le.1 (hF1 U)
  let v : ℝ → Option (Face L) → LatticeConfig 2 L → ℝ := fun s o U => o.elim (c + (1 - c) * ((1 + s * F U) / 2)) fun p => w p U
  have hv0 : ∀ s, (s = 1 ∨ s = -1) → ∀ o U, c ≤ v s o U ∧ v s o U ≤ 1 := by
    rintro s hs (_ | p) U
    · have := hF' U
      constructor
      · show c ≤ c + (1 - c) * ((1 + s * F U) / 2)
        have : 0 ≤ (1 + s * F U) / 2 := by rcases hs with rfl | rfl <;> linarith
        nlinarith
      · show c + (1 - c) * ((1 + s * F U) / 2) ≤ 1
        have : (1 + s * F U) / 2 ≤ 1 := by rcases hs with rfl | rfl <;> linarith
        nlinarith
    · exact ⟨hl p U, hu p U⟩
  have hvc : ∀ s o, Continuous (v s o) := by
    rintro s (_ | p)
    · show Continuous fun U => c + (1 - c) * ((1 + s * F U) / 2)
      fun_prop
    · exact hw p
  have key := deletion_deficit_le (latticeHaar 2 L) hc (w := v 1) (w' := v (-1)) (fun o => (hvc 1 o).measurable) (fun o => (hvc (-1) o).measurable)
    (fun o U => (hv0 1 (Or.inl rfl) o U).1) (fun o U => (hv0 (-1) (Or.inr rfl) o U).1) (fun o U => (hv0 1 (Or.inl rfl) o U).2)
    (fun o U => (hv0 (-1) (Or.inr rfl) o U).2) (𝒲.map Finset.insertNone.toEmbedding) fun S hS => by
      by_cases hn : none ∈ S
      · have hSe : S = Finset.insertNone (Finset.eraseNone S) := by rw [Finset.insertNone_eraseNone, Finset.insert_eq_of_mem hn]
        have h0 := h (Finset.eraseNone S) (by
          rintro ⟨A, hA, hAS⟩
          exact hS ⟨Finset.insertNone A, Finset.mem_map_of_mem _ hA, by rw [hSe]; exact Finset.insertNone.monotone hAS⟩)
        have hp : Continuous fun U => ∏ p ∈ Finset.eraseNone S, (w p U - c) := continuous_finsetProd _ fun p _ => (hw p).sub continuous_const
        have hFp : Continuous fun U => F U * ∏ p ∈ Finset.eraseNone S, (w p U - c) := hF.mul hp
        have e : ∀ s, ∫ U, ∏ o ∈ S, (v s o U - c) ∂latticeHaar 2 L =
            (1 - c) / 2 * ∫ U, ∏ p ∈ Finset.eraseNone S, (w p U - c) ∂latticeHaar 2 L := fun s => by
          have e1 : ∀ U, ∏ o ∈ S, (v s o U - c) = (1 - c) / 2 * ∏ p ∈ Finset.eraseNone S, (w p U - c) +
              (1 - c) / 2 * s * (F U * ∏ p ∈ Finset.eraseNone S, (w p U - c)) := fun U => by
            conv_lhs => rw [hSe]
            rw [Finset.prod_insertNone]
            show (c + (1 - c) * ((1 + s * F U) / 2) - c) * ∏ p ∈ Finset.eraseNone S, (w p U - c) = _
            ring
          simp only [e1]
          rw [integral_add ((int_cfg hp).const_mul _) ((int_cfg hFp).const_mul _), integral_const_mul, integral_const_mul, h0]
          ring
        rw [e, e]
      · refine integral_congr_ae (Eventually.of_forall fun U => Finset.prod_congr rfl fun o ho => ?_)
        rcases o with _ | p
        · exact absurd ho hn
        · rfl
  have hpc : Continuous fun U => ∏ p, w p U := continuous_finsetProd _ fun p _ => hw p
  have hFpc : Continuous fun U => F U * ∏ p, w p U := hF.mul hpc
  have e : ∀ s, ∫ U, ∏ o, v s o U ∂latticeHaar 2 L =
      (c + (1 - c) / 2) * ∫ U, ∏ p, w p U ∂latticeHaar 2 L + (1 - c) / 2 * s * ∫ U, F U * ∏ p, w p U ∂latticeHaar 2 L := fun s => by
    have e1 : ∀ U, ∏ o, v s o U = (c + (1 - c) / 2) * ∏ p, w p U + (1 - c) / 2 * s * (F U * ∏ p, w p U) := fun U => by
      rw [Fintype.prod_option]
      show (c + (1 - c) * ((1 + s * F U) / 2)) * ∏ p, w p U = _
      ring
    simp only [e1]
    rw [integral_add ((int_cfg hpc).const_mul _) ((int_cfg hFpc).const_mul _), integral_const_mul, integral_const_mul]
  have hle : ∫ U, ∏ o, v 1 o U ∂latticeHaar 2 L ≤ ∫ U, ∏ p, w p U ∂latticeHaar 2 L := by
    refine integral_mono (int_cfg (continuous_finsetProd _ fun o _ => hvc 1 o)) (int_cfg hpc) fun U => ?_
    simp only []
    rw [Fintype.prod_option]
    exact mul_le_of_le_one_left (Finset.prod_nonneg fun p _ => hc.trans (hl p U)) (hv0 1 (Or.inl rfl) none U).2
  have hsum : ∑ A ∈ 𝒲.map Finset.insertNone.toEmbedding, (1 - c) ^ A.card = (1 - c) * ∑ A ∈ 𝒲, (1 - c) ^ A.card := by
    rw [Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    show (1 - c) ^ (Finset.insertNone A).card = _
    rw [Finset.card_insertNone, pow_succ']
  have hs0 : 0 ≤ ∑ A ∈ 𝒲, (1 - c) ^ A.card := Finset.sum_nonneg fun A _ => pow_nonneg (by linarith) _
  rw [hsum] at key
  have key2 := key.trans (mul_le_mul_of_nonneg_right hle (mul_nonneg (by linarith) hs0))
  rw [e, e] at key2
  refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < 1 - c)
  linarith

/-- **The deletion bound with an observable.** -/
theorem obs_deletion {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) {w : Face L → LatticeConfig 2 L → ℝ} (hw : ∀ p, Continuous (w p))
    (hl : ∀ p U, c ≤ w p U) (hu : ∀ p U, w p U ≤ 1) {F : LatticeConfig 2 L → ℝ} (hF : Continuous F) (hF1 : ∀ U, |F U| ≤ 1)
    (𝒲 : Finset (Finset (Face L)))
    (h : ∀ S : Finset (Face L), (¬∃ A ∈ 𝒲, A ⊆ S) → ∫ U, F U * ∏ p ∈ S, (w p U - c) ∂latticeHaar 2 L = 0) :
    |∫ U, F U * ∏ p, w p U ∂latticeHaar 2 L| ≤ (∫ U, ∏ p, w p U ∂latticeHaar 2 L) * ∑ A ∈ 𝒲, (1 - c) ^ A.card := by
  have h1 := obs_deletion_one hc hc1 hw hl hu hF hF1 𝒲 h
  have h2 := obs_deletion_one hc hc1 hw hl hu hF.neg (fun U => by rw [Pi.neg_apply, abs_neg]; exact hF1 U) 𝒲 fun S hS => by
    simp only [Pi.neg_apply, neg_mul]
    rw [integral_neg, h S hS, neg_zero]
  simp only [Pi.neg_apply, neg_mul] at h2
  rw [integral_neg] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

/-! ## The lines -/

/-- The product of `k` links in the direction `ν` from the site `x`. -/
def lineHol (U : LatticeConfig 2 L) (ν : Fin 4) : ℕ → LatticeSite L → SUN 2
  | 0, _ => 1
  | k + 1, x => U x ν * lineHol U ν k (latticeShift x ν)

omit [NeZero L] in
theorem continuous_lineHol (ν : Fin 4) (k : ℕ) (x : LatticeSite L) : Continuous fun U : LatticeConfig 2 L => lineHol U ν k x := by
  induction k generalizing x with
  | zero => exact continuous_const
  | succ k ih =>
    have h := ih (latticeShift x ν)
    exact (show Continuous fun U : LatticeConfig 2 L => U x ν from (continuous_apply ν).comp (continuous_apply x)).mul h

/-- The site `t` steps from `x` in the direction `ν`. -/
def along (x : LatticeSite L) (ν : Fin 4) (t : ℕ) : LatticeSite L := Function.update x ν (x ν + (t : ZMod L))

theorem along_shift (x : LatticeSite L) (ν : Fin 4) (t : ℕ) : along (latticeShift x ν) ν t = along x ν (t + 1) := by
  funext i
  by_cases hi : i = ν
  · subst hi; simp [along, shift_apply]; ring
  · simp [along, shift_apply, hi]

/-- Signs on the links multiply a line by the sign of their sum along it. -/
theorem lineHol_flip (c : LatticeSite L → Fin 4 → ZMod 2) (U : LatticeConfig 2 L) (ν : Fin 4) (k : ℕ) (x : LatticeSite L) :
    lineHol (flipConfig c U) ν k x = cs (∑ t ∈ Finset.range k, c (along x ν t) ν) * lineHol U ν k x := by
  induction k generalizing x with
  | zero => simp [lineHol, cs_zero]
  | succ k ih =>
    rw [lineHol, ih, Finset.sum_range_succ']
    simp only [along_shift]
    have e0 : along x ν 0 = x := by simp [along]
    show cs (c x ν) * U x ν * _ = _
    rw [cs_mul_cs_mul, e0, add_comm]
    rfl

/-- The sum of the signs along the line through `x` is their sum against its word. -/
theorem sum_along (z : Link L → ZMod 2) (ν : Fin 4) (x : LatticeSite L) :
    ∑ t ∈ Finset.range L, z (along x ν t, ν) = ∑ l, lineWord ν x l * z l := by
  classical
  simp only [lineWord, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun t _ => (along x ν t, ν)) (fun l _ => (l.1 ν - x ν).val) (fun t _ => ?_) (fun l _ => ?_) (fun t ht => ?_)
    (fun l hl => ?_) fun t _ => rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun i hi => by simp [along, hi]
  · exact Finset.mem_range.2 (ZMod.val_lt _)
  · simp [along, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 ht)]
  · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hl
    refine Prod.ext (funext fun i => ?_) h1.symm
    by_cases hi : i = ν
    · subst hi; simp [along]
    · simp [along, hi, h2 i hi]

/-- **A static charge**: half the trace of the line through `x` round the torus in the direction `ν`. -/
def polyakov (U : LatticeConfig 2 L) (ν : Fin 4) (x : LatticeSite L) : ℝ := halfReTr (lineHol U ν L x)

theorem polyakov_flip (z : Link L → ZMod 2) (U : LatticeConfig 2 L) (ν : Fin 4) (x : LatticeSite L) :
    polyakov (flipConfig (fun x μ => z (x, μ)) U) ν x = (-1 : ℝ) ^ (∑ l, lineWord ν x l * z l).val * polyakov U ν x := by
  unfold polyakov
  rw [lineHol_flip, halfReTr_cs_mul, sum_along]

/-- **Two static charges**, a distance `R` apart in the first direction of `q`, their lines in the second. -/
def chargePair (q : Pair) (x : LatticeSite L) (R : ℕ) (U : LatticeConfig 2 L) : ℝ := polyakov U q.1.2 x * polyakov U q.1.2 (far q x R)

theorem continuous_chargePair (q : Pair) (x : LatticeSite L) (R : ℕ) : Continuous (chargePair q x R) :=
  (YMCentre.Toy2D.continuous_halfReTr.comp (continuous_lineHol _ _ _)).mul (YMCentre.Toy2D.continuous_halfReTr.comp (continuous_lineHol _ _ _))

theorem abs_chargePair_le (q : Pair) (x : LatticeSite L) (R : ℕ) (U : LatticeConfig 2 L) : |chargePair q x R U| ≤ 1 := by
  unfold chargePair polyakov
  rw [abs_mul]
  exact mul_le_one₀ (YMCentre.Toy2D.abs_halfReTr_le _) (abs_nonneg _) (YMCentre.Toy2D.abs_halfReTr_le _)

theorem chargePair_flip (z : Link L → ZMod 2) (q : Pair) (x : LatticeSite L) (R : ℕ) (U : LatticeConfig 2 L) :
    chargePair q x R (flipConfig (fun x μ => z (x, μ)) U) = (-1 : ℝ) ^ (∑ l, pairWord q x R l * z l).val * chargePair q x R U := by
  unfold chargePair
  rw [polyakov_flip, polyakov_flip]
  simp only [pairWord, add_mul, Finset.sum_add_distrib]
  rw [neg_one_pow_val_add]
  ring

/-! ## The area law -/

/-- **Two static charges cost area**, for any plaquette weight with values in `[r, 1]`, `r` close enough to `1`. -/
theorem chargePair_area (ω : PlaqWeight 2) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hr : ∀ g, r ≤ ω.w g) (h : (sheetBase : ℝ) * (1 - r) ≤ 1 / 2)
    (q : Pair) (x : LatticeSite L) {R : ℕ} (h0 : 0 < R) (hL : R < L) :
    |∫ U, chargePair q x R U * ∏ p : Face L, ω.w (hol U p) ∂latticeHaar 2 L| ≤
      torusW ω L * ((sheetBase : ℝ) * (1 - r)) ^ (min R (L - R) * L) := by
  have hw : ∀ p : Face L, Continuous fun U : LatticeConfig 2 L => ω.w (hol U p) := fun p => ω.cont.comp (continuous_face p)
  have key := obs_deletion hr0 hr1 hw (fun p U => hr _) (fun p U => ω.hi _) (continuous_chargePair q x R) (abs_chargePair_le q x R)
    (spanSheets (pairWord q x R)) fun S hS => by
      have hz : ∃ z : Link L → ZMod 2, (∀ p ∈ S, ∑ l, (meets p l : ZMod 2) * z l = 0) ∧ ∑ l, pairWord q x R l * z l = 1 := by
        by_contra hn
        exact hS (exists_spanSheet_subset _ (pairWord_irr q x h0 hL) S hn)
      obtain ⟨z, hz, hz1⟩ := hz
      have hc : Continuous fun U : LatticeConfig 2 L => chargePair q x R U * ∏ p ∈ S, (ω.w (hol U p) - r) :=
        (continuous_chargePair q x R).mul (continuous_finsetProd _ fun p _ => (hw p).sub continuous_const)
      have h1 := integral_flipConfig L (fun x μ => z (x, μ)) _ hc
      have h2 : ∀ U : LatticeConfig 2 L, chargePair q x R (flipConfig (fun x μ => z (x, μ)) U) *
          ∏ p ∈ S, (ω.w (hol (flipConfig (fun x μ => z (x, μ)) U) p) - r) = -(chargePair q x R U * ∏ p ∈ S, (ω.w (hol U p) - r)) := fun U => by
        rw [chargePair_flip, hz1, Finset.prod_congr rfl fun p hp => by rw [hol_flipConfig, hz p hp, cs_zero, one_mul]]
        rw [show (1 : ZMod 2).val = 1 from rfl]
        ring
      simp only [h2] at h1
      rw [integral_neg] at h1
      linarith
  have hZ : torusW ω L = ∫ U, ∏ p : Face L, ω.w (hol U p) ∂latticeHaar 2 L := by
    rw [← torusS_zero, torusS_eq]
    simp only [cs_zero, one_mul]
  rw [hZ]
  refine key.trans (mul_le_mul_of_nonneg_left (sum_spanSheets_le q x h0 hL (by linarith) h) ?_)
  exact integral_nonneg fun U => Finset.prod_nonneg fun p _ => (ω.w_pos _).le

/-- The same for a weight whose least value is at least `r` times its largest. -/
theorem chargePair_area_of_osc (ω : PlaqWeight 2) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hr : ∀ x y, r * ω.w y ≤ ω.w x)
    (h : (sheetBase : ℝ) * (1 - r) ≤ 1 / 2) (q : Pair) (x : LatticeSite L) {R : ℕ} (h0 : 0 < R) (hL : R < L) :
    |∫ U, chargePair q x R U * ∏ p : Face L, ω.w (hol U p) ∂latticeHaar 2 L| ≤
      torusW ω L * ((sheetBase : ℝ) * (1 - r)) ^ (min R (L - R) * L) := by
  have hM := ω.w_pos (exists_max ω).choose
  have h1 := chargePair_area (renorm ω) hr0 hr1 (fun g => (le_div_iff₀ hM).2 (hr _ _)) h q x h0 hL
  have e : ∫ U, chargePair q x R U * ∏ p : Face L, (renorm ω).w (hol U p) ∂latticeHaar 2 L =
      (ω.w (exists_max ω).choose)⁻¹ ^ Fintype.card (Face L) * ∫ U, chargePair q x R U * ∏ p : Face L, ω.w (hol U p) ∂latticeHaar 2 L := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    have e2 : ∏ p : Face L, (renorm ω).w (hol U p) = (ω.w (exists_max ω).choose)⁻¹ ^ Fintype.card (Face L) * ∏ p : Face L, ω.w (hol U p) := by
      rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p _ => by
        show ω.w _ / ω.w (exists_max ω).choose = _
        rw [div_eq_inv_mul]
    simp only [e2]
    ring
  rw [e, ← torusS_zero, torusS_renorm, torusS_zero, abs_mul, abs_of_nonneg (by positivity), mul_assoc] at h1
  exact le_of_mul_le_mul_left h1 (by positivity)

/-- **Two static charges in the blocked theory, from Wilson's weight at every coupling.** For every `β ≥ 0` and `0 < y < 1` there is a number of block steps
from which on, for every side `L`, pair of directions, place and distance `0 < R < L`, the pair averages to at most `y^{min R (L-R) · L}`. -/
theorem blocked_charges {β : ℝ} (hβ : 0 ≤ β) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ (L : ℕ) [NeZero L] (q : Pair) (x : LatticeSite L) (R : ℕ), 0 < R → R < L →
      |∫ U, chargePair q x R U * ∏ p : Face L, (mkIter k (wilson 2 hβ)).w (hol U p) ∂latticeHaar 2 L| ≤
        torusW (mkIter k (wilson 2 hβ)) L * y ^ (min R (L - R) * L) := by
  have hs : (0 : ℝ) < sheetBase := by norm_num [sheetBase]
  have hs1 : (1 : ℝ) ≤ sheetBase := by norm_num [sheetBase]
  have hr : 1 - y / (2 * (sheetBase : ℝ)) < 1 := by
    have : 0 < y / (2 * (sheetBase : ℝ)) := by positivity
    linarith
  have hr0 : 0 ≤ 1 - y / (2 * (sheetBase : ℝ)) := by
    rw [sub_nonneg, div_le_one (by positivity)]
    linarith
  obtain ⟨k₀, hk₀⟩ := mk_reaches hβ hr
  refine ⟨k₀, fun k hk L _ q x R h0 hL => ?_⟩
  have e : (sheetBase : ℝ) * (1 - (1 - y / (2 * sheetBase))) = y / 2 := by field_simp; ring
  have h := chargePair_area_of_osc (mkIter k (wilson 2 hβ)) hr0 hr (hk₀ k hk) (by rw [e]; linarith) q x h0 hL
  rw [e] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (torusW_pos _ L).le)

end RH.WeakCoupling

#print axioms RH.WeakCoupling.obs_deletion
#print axioms RH.WeakCoupling.chargePair_area
#print axioms RH.WeakCoupling.blocked_charges
