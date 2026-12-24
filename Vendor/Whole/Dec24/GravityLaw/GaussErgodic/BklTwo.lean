import Vendor.Whole.Dec24.GravityLaw.GaussErgodic.NatExt

/-!
# The two-sided extension of the epoch map

`bklTwo (a, b) = (a − 1, b − 1)` for `b ≥ 2` and `(1/(a − 1), 1/(b − 1))` for `b < 2`, on `a < 0`, `b > 1`: the coordinate `b`
moves by `bkl` (`bklTwo_snd`) and `a` carries the past.

* `bklTwo_bijOn`: it is a bijection of the irrational pairs of `epDom = {a < 0} × {b > 1}`.
* `bklTwo_mp`: it preserves `da db/(b − a)²` on `epDom`.
* `bklTwo_ergodic`: it is ergodic there.
* `bklTwo_past`: two irrational pairs whose backward orbits have the same `b`-coordinates are equal, so the extension adds
  nothing to `bkl` but its past.

On the path: it is the return map of the billiard to the wall `x = 0`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.GaussErgodic

open MeasureTheory Set Filter Topology RH.BilliardBound
open scoped ENNReal

/-- **The two-sided extension of the epoch map** on pairs `(a, b)`, `a < 0` the past and `b > 1` the Kasner parameter. -/
def bklTwo (z : ℝ × ℝ) : ℝ × ℝ :=
  if 2 ≤ z.2 then (z.1 - 1, z.2 - 1) else ((z.1 - 1)⁻¹, (z.2 - 1)⁻¹)

theorem bklTwo_of_le {z : ℝ × ℝ} (h : 2 ≤ z.2) : bklTwo z = (z.1 - 1, z.2 - 1) := if_pos h

theorem bklTwo_of_lt {z : ℝ × ℝ} (h : z.2 < 2) : bklTwo z = ((z.1 - 1)⁻¹, (z.2 - 1)⁻¹) := if_neg (not_le.2 h)

/-- **The coordinate `b` moves by `bkl`.** -/
theorem bklTwo_snd (z : ℝ × ℝ) : (bklTwo z).2 = bkl z.2 := by
  rcases le_or_gt 2 z.2 with h | h
  · rw [bklTwo_of_le h, bkl_of_two_le h]
  · rw [bklTwo_of_lt h, bkl_of_lt_two h]

/-- The pairs `a < 0`, `b > 1`. -/
def epDom : Set (ℝ × ℝ) := Iio 0 ×ˢ Ioi 1

theorem measurableSet_epDom : MeasurableSet epDom := measurableSet_Iio.prod measurableSet_Ioi

/-- The irrational pairs of `epDom`. -/
def epIrr : Set (ℝ × ℝ) := {z | z ∈ epDom ∧ Irrational z.1 ∧ Irrational z.2}

/-- The inverse of `bklTwo`. -/
def bklBack (z : ℝ × ℝ) : ℝ × ℝ := if z.1 < -1 then (z.1 + 1, z.2 + 1) else (z.1⁻¹ + 1, z.2⁻¹ + 1)

theorem sub_one_irr {x : ℝ} (h : Irrational x) : Irrational (x - 1) := by exact_mod_cast h.sub_intCast 1

theorem add_one_irr {x : ℝ} (h : Irrational x) : Irrational (x + 1) := by exact_mod_cast h.add_intCast 1

theorem bklTwo_maps {z : ℝ × ℝ} (h : z ∈ epIrr) : bklTwo z ∈ epIrr := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have h1' : z.1 < 0 := h1
  have h2' : 1 < z.2 := h2
  rcases le_or_gt 2 z.2 with hb | hb
  · rw [bklTwo_of_le hb]
    have : z.2 ≠ 2 := h4.ne_ofNat 2
    refine ⟨⟨?_, ?_⟩, sub_one_irr h3, sub_one_irr h4⟩
    · show z.1 - 1 < 0; linarith
    · show 1 < z.2 - 1
      have := lt_of_le_of_ne hb this.symm
      linarith
  · rw [bklTwo_of_lt hb]
    refine ⟨⟨?_, ?_⟩, (sub_one_irr h3).inv, (sub_one_irr h4).inv⟩
    · show (z.1 - 1)⁻¹ < 0; exact inv_lt_zero.2 (by linarith)
    · show 1 < (z.2 - 1)⁻¹; exact one_lt_inv_iff₀.2 ⟨by linarith, by linarith⟩

theorem bklBack_maps {z : ℝ × ℝ} (h : z ∈ epIrr) : bklBack z ∈ epIrr := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have h1' : z.1 < 0 := h1
  have h2' : 1 < z.2 := h2
  unfold bklBack
  split_ifs with ha
  · exact ⟨⟨by show z.1 + 1 < 0; linarith, by show 1 < z.2 + 1; linarith⟩, add_one_irr h3, add_one_irr h4⟩
  · have hne : z.1 ≠ -1 := fun h => h3 ⟨-1, by rw [h]; norm_num⟩
    have ha' : -1 < z.1 := lt_of_le_of_ne (not_lt.1 ha) hne.symm
    have h5 : 1 < (-z.1)⁻¹ := one_lt_inv_iff₀.2 ⟨by linarith, by linarith⟩
    rw [inv_neg] at h5
    have h6 : 0 < z.2⁻¹ := by positivity
    exact ⟨⟨by show z.1⁻¹ + 1 < 0; linarith, by show 1 < z.2⁻¹ + 1; linarith⟩, add_one_irr h3.inv, add_one_irr h4.inv⟩

theorem bklBack_bklTwo {z : ℝ × ℝ} (h : z ∈ epIrr) : bklBack (bklTwo z) = z := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have h1' : z.1 < 0 := h1
  have h2' : 1 < z.2 := h2
  rcases le_or_gt 2 z.2 with hb | hb
  · rw [bklTwo_of_le hb, bklBack, if_pos (by show z.1 - 1 < -1; linarith)]
    simp
  · have h5 : (1 - z.1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have h6 : (z.1 - 1)⁻¹ = -(1 - z.1)⁻¹ := by rw [← inv_neg, neg_sub]
    rw [bklTwo_of_lt hb, bklBack, if_neg (by show ¬(z.1 - 1)⁻¹ < -1; rw [h6]; linarith)]
    simp

theorem bklTwo_bklBack {z : ℝ × ℝ} (h : z ∈ epIrr) : bklTwo (bklBack z) = z := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have h1' : z.1 < 0 := h1
  have h2' : 1 < z.2 := h2
  unfold bklBack
  split_ifs with ha
  · rw [bklTwo_of_le (by show 2 ≤ z.2 + 1; linarith)]; simp
  · have h5 : z.2⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2'
    rw [bklTwo_of_lt (by show z.2⁻¹ + 1 < 2; linarith)]; simp

/-- **`bklTwo` is a bijection of the irrational pairs of `epDom`.** -/
theorem bklTwo_bijOn : BijOn bklTwo epIrr epIrr :=
  ⟨fun _ h => bklTwo_maps h, fun x hx y hy h => by rw [← bklBack_bklTwo hx, h, bklBack_bklTwo hy],
    fun z hz => ⟨bklBack z, bklBack_maps hz, bklTwo_bklBack hz⟩⟩

theorem measurable_bklTwo : Measurable bklTwo :=
  Measurable.ite (measurableSet_le measurable_const measurable_snd) (by fun_prop) (by fun_prop)

/-! ## 1. The invariant measure -/

theorem epf1 : MeasurePreserving (fun z : ℝ × ℝ => (z.1 - 1, z.2 - 1)) pm pm := by
  simpa only [sub_eq_add_neg] using pm_add (-1)

theorem epf2 : MeasurePreserving (fun z : ℝ × ℝ => ((z.1 - 1)⁻¹, (z.2 - 1)⁻¹)) pm pm := pm_inv.comp epf1

theorem ae_ep_irr : ∀ᵐ z ∂pm, z ∈ epDom → z ∈ epIrr := by
  filter_upwards [ae_pm_irr2] with z hz h using ⟨h, hz⟩

/-- **`bklTwo` preserves `da db/(b − a)²` on `epDom`.** -/
theorem bklTwo_mp : MeasurePreserving bklTwo (pm.restrict epDom) (pm.restrict epDom) := by
  refine ⟨measurable_bklTwo, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply measurable_bklTwo hS, Measure.restrict_apply (measurable_bklTwo hS), Measure.restrict_apply hS]
  set R1 : Set (ℝ × ℝ) := Iio (-1) ×ˢ Ioi 1 with hR1
  set R2 : Set (ℝ × ℝ) := Ioo (-1) 0 ×ˢ Ioi 1 with hR2
  have m1 : MeasurableSet R1 := measurableSet_Iio.prod measurableSet_Ioi
  have m2 : MeasurableSet R2 := measurableSet_Ioo.prod measurableSet_Ioi
  have h1 : (bklTwo ⁻¹' S ∩ epDom : Set (ℝ × ℝ)) =ᵐ[pm]
      ((fun z : ℝ × ℝ => (z.1 - 1, z.2 - 1)) ⁻¹' (S ∩ R1) ∪
        (fun z : ℝ × ℝ => ((z.1 - 1)⁻¹, (z.2 - 1)⁻¹)) ⁻¹' (S ∩ R2) : Set (ℝ × ℝ)) := by
    filter_upwards [ae_pm_irr2] with z hz
    apply propext
    show (bklTwo z ∈ S ∧ z ∈ epDom) ↔ (((z.1 - 1, z.2 - 1) ∈ S ∧ z.1 - 1 < -1 ∧ 1 < z.2 - 1) ∨
      (((z.1 - 1)⁻¹, (z.2 - 1)⁻¹) ∈ S ∧ (-1 < (z.1 - 1)⁻¹ ∧ (z.1 - 1)⁻¹ < 0) ∧ 1 < (z.2 - 1)⁻¹))
    have hb2 : z.2 ≠ 2 := hz.2.ne_ofNat 2
    constructor
    · rintro ⟨h, ha, hb⟩
      have ha' : z.1 < 0 := ha
      have hb' : 1 < z.2 := hb
      rcases le_or_gt 2 z.2 with h2 | h2
      · left
        rw [bklTwo_of_le h2] at h
        have := lt_of_le_of_ne h2 hb2.symm
        exact ⟨h, by linarith, by linarith⟩
      · right
        rw [bklTwo_of_lt h2] at h
        have h5 : (1 - z.1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        have h6 : (z.1 - 1)⁻¹ = -(1 - z.1)⁻¹ := by rw [← inv_neg, neg_sub]
        exact ⟨h, ⟨by rw [h6]; linarith, inv_lt_zero.2 (by linarith)⟩,
          one_lt_inv_iff₀.2 ⟨by linarith, by linarith⟩⟩
    · rintro (⟨h, h1, h2⟩ | ⟨h, ⟨h1, h2⟩, h3⟩)
      · refine ⟨?_, by show z.1 < 0; linarith, by show 1 < z.2; linarith⟩
        rw [bklTwo_of_le (by linarith)]; exact h
      · obtain ⟨h4, h5⟩ := one_lt_inv_iff₀.1 h3
        have h6 : z.1 - 1 < 0 := inv_lt_zero.1 h2
        have h7 : (1 - z.1)⁻¹ < 1 := by
          have : (z.1 - 1)⁻¹ = -(1 - z.1)⁻¹ := by rw [← inv_neg, neg_sub]
          rw [this] at h1; linarith
        have h8 : 1 < 1 - z.1 := (inv_lt_one₀ (by linarith)).1 h7
        refine ⟨?_, by show z.1 < 0; linarith, by show 1 < z.2; linarith⟩
        rw [bklTwo_of_lt (by linarith)]; exact h
  have h2 : (S ∩ epDom : Set (ℝ × ℝ)) =ᵐ[pm] (S ∩ R1 ∪ S ∩ R2 : Set (ℝ × ℝ)) := by
    filter_upwards [ae_pm_irr2] with z hz
    apply propext
    show (z ∈ S ∧ z.1 < 0 ∧ 1 < z.2) ↔ ((z ∈ S ∧ z.1 < -1 ∧ 1 < z.2) ∨ (z ∈ S ∧ (-1 < z.1 ∧ z.1 < 0) ∧ 1 < z.2))
    have hne : z.1 ≠ -1 := fun h => hz.1 ⟨-1, by rw [h]; norm_num⟩
    constructor
    · rintro ⟨h, ha, hb⟩
      rcases lt_or_gt_of_ne hne with h1 | h1
      · exact Or.inl ⟨h, h1, hb⟩
      · exact Or.inr ⟨h, ⟨h1, ha⟩, hb⟩
    · rintro (⟨h, h1, h2⟩ | ⟨h, ⟨h1, h2⟩, h3⟩)
      · exact ⟨h, by linarith, h2⟩
      · exact ⟨h, h2, h3⟩
  have d2 : Disjoint (S ∩ R1) (S ∩ R2) := by
    rw [Set.disjoint_left]
    rintro z ⟨_, h1, _⟩ ⟨_, ⟨h2, _⟩, _⟩
    have h1' : z.1 < -1 := h1
    linarith
  have d1 : Disjoint ((fun z : ℝ × ℝ => (z.1 - 1, z.2 - 1)) ⁻¹' (S ∩ R1))
      ((fun z : ℝ × ℝ => ((z.1 - 1)⁻¹, (z.2 - 1)⁻¹)) ⁻¹' (S ∩ R2)) := by
    rw [Set.disjoint_left]
    rintro z ⟨_, _, h1⟩ ⟨_, _, h2⟩
    have h1' : 1 < z.2 - 1 := h1
    have h2' : 1 < (z.2 - 1)⁻¹ := h2
    linarith [(one_lt_inv_iff₀.1 h2').2]
  rw [measure_congr h1, measure_congr h2, measure_union d2 (hS.inter m2),
    measure_union d1 (epf2.measurable (hS.inter m2)), epf1.measure_preimage (hS.inter m1).nullMeasurableSet,
    epf2.measure_preimage (hS.inter m2).nullMeasurableSet]

/-! ## 2. Ergodicity -/

theorem bklTwo_iterate_sub (k : ℕ) (z : ℝ × ℝ) (h : (k : ℝ) + 1 ≤ z.2) : bklTwo^[k] z = (z.1 - k, z.2 - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast at h
    rw [Function.iterate_succ_apply', ih (by linarith), bklTwo_of_le (by show 2 ≤ z.2 - k; linarith)]
    push_cast
    simp only [Prod.mk.injEq]
    constructor <;> ring

/-- One era of `eraTwo` is `⌊b⌋` epochs of `bklTwo`. -/
theorem eraTwo_eq_iterate {z : ℝ × ℝ} (hb : 1 < z.2) (hi : Irrational z.2) : eraTwo z = bklTwo^[⌊z.2⌋₊] z := by
  obtain ⟨m, h1, h2⟩ := exists_branch hb hi
  have hf : ⌊z.2⌋₊ = m + 1 := by
    rw [Nat.floor_eq_iff (by linarith)]; push_cast; constructor <;> linarith
  rw [hf, Function.iterate_succ_apply', bklTwo_iterate_sub m z (by linarith),
    bklTwo_of_lt (by show z.2 - m < 2; linarith), eraTwo, floor_branch h1 h2]
  simp only [sub_sub]

/-- **The two-sided extension of the epoch map is ergodic** for `da db/(b − a)²` on `epDom`. -/
theorem bklTwo_ergodic : Ergodic bklTwo (pm.restrict epDom) := by
  refine ⟨bklTwo_mp, ⟨fun E hE hinv => ?_⟩⟩
  have hit : ∀ n z, bklTwo^[n] z ∈ E ↔ z ∈ E := fun n z =>
    Set.ext_iff.1 (Function.IsFixedPt.preimage_iterate hinv n : bklTwo^[n] ⁻¹' E = E) z
  have h1 : eraTwo ⁻¹' E =ᵐ[pm.restrict eraDom] E := by
    filter_upwards [ae_restrict_mem measurableSet_eraDom, ae_restrict_of_ae ae_pm_irr2] with z hz hi
    apply propext
    show eraTwo z ∈ E ↔ z ∈ E
    rw [eraTwo_eq_iterate hz.2 hi.2, hit]
  have key : ∀ F : Set (ℝ × ℝ), (∀ n z, bklTwo^[n] z ∈ F ↔ z ∈ F) → (∀ᵐ z ∂(pm.restrict eraDom), z ∉ F) →
      ∀ᵐ z ∂(pm.restrict epDom), z ∉ F := by
    intro F hF h0
    have h2 : ∀ᵐ z ∂pm, z ∈ eraDom → z ∉ F := (ae_restrict_iff' measurableSet_eraDom).1 h0
    have h3 : ∀ᵐ z ∂pm, ∀ k : ℕ, ((z.1 + (k : ℝ), z.2 + (k : ℝ)) : ℝ × ℝ) ∈ eraDom →
        ((z.1 + (k : ℝ), z.2 + (k : ℝ)) : ℝ × ℝ) ∉ F :=
      ae_all_iff.2 fun k => (pm_add k).quasiMeasurePreserving.ae h2
    refine (ae_restrict_iff' measurableSet_epDom).2 ?_
    filter_upwards [h3, ae_pm_irr2] with z hz hi hd hzF
    have ha : z.1 < 0 := hd.1
    have hb : 1 < z.2 := hd.2
    have hk0 : (0 : ℝ) ≤ (⌊-z.1⌋₊ : ℝ) := Nat.cast_nonneg _
    have hk1 := Nat.floor_le (show 0 ≤ -z.1 by linarith)
    have hk2 := Nat.lt_floor_add_one (-z.1)
    have hk3 : z.1 + (⌊-z.1⌋₊ : ℝ) ≠ 0 := (hi.1.add_natCast _).ne_zero
    refine hz ⌊-z.1⌋₊ ⟨⟨?_, ?_⟩, ?_⟩ ?_
    · show -1 < z.1 + (⌊-z.1⌋₊ : ℝ); linarith
    · exact lt_of_le_of_ne (by show z.1 + (⌊-z.1⌋₊ : ℝ) ≤ 0; linarith) hk3
    · show 1 < z.2 + (⌊-z.1⌋₊ : ℝ); linarith
    · rw [← hF ⌊-z.1⌋₊, bklTwo_iterate_sub _ _ (by show (⌊-z.1⌋₊ : ℝ) + 1 ≤ z.2 + (⌊-z.1⌋₊ : ℝ); linarith)]
      simpa using hzF
  rw [eventuallyConst_set]
  rcases eraTwo_ergodic.quasiErgodic.ae_mem_or_ae_notMem₀ hE.nullMeasurableSet h1 with h | h
  · left
    filter_upwards [key Eᶜ (fun n z => not_congr (hit n z)) (h.mono fun z hz hz' => hz' hz)] with z hz
    exact not_not.1 hz
  · exact Or.inr (key E hit h)

/-! ## 3. The past is determined by the itinerary -/

/-- Backward orbits with the same `b`-coordinates. -/
def SameIt (z z' : ℝ × ℝ) : Prop := ∀ n : ℕ, (bklBack^[n] z).2 = (bklBack^[n] z').2

theorem SameIt.iterate {z z' : ℝ × ℝ} (h : SameIt z z') (k : ℕ) : SameIt (bklBack^[k] z) (bklBack^[k] z') := fun n => by
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]; exact h _

theorem bklBack_iterate_maps {z : ℝ × ℝ} (h : z ∈ epIrr) (n : ℕ) : bklBack^[n] z ∈ epIrr := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact bklBack_maps ih

theorem past_lt {z : ℝ × ℝ} (h : z ∈ epIrr) {j : ℕ} (hj : j < ⌊-z.1⌋₊) : z.1 + j < -1 := by
  have h1 : z.1 < 0 := h.1.1
  have h2 := Nat.floor_le (show 0 ≤ -z.1 by linarith)
  have h3 : ((j + 1 : ℕ) : ℝ) ≤ ⌊-z.1⌋₊ := by exact_mod_cast hj
  push_cast at h3
  have h4 : z.1 + j ≠ -1 := fun he => h.2.1 ⟨-(j + 1), by push_cast; linarith⟩
  exact lt_of_le_of_ne (by linarith) h4

theorem bklBack_run {z : ℝ × ℝ} (h : z ∈ epIrr) : ∀ j : ℕ, j ≤ ⌊-z.1⌋₊ → bklBack^[j] z = (z.1 + j, z.2 + j) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega), bklBack, if_pos (past_lt h (by omega))]
    push_cast
    simp only [Prod.mk.injEq]
    constructor <;> ring

/-- The backward run to the start of the era. -/
theorem run_mem {z : ℝ × ℝ} (h : z ∈ epIrr) :
    ((z.1 + (⌊-z.1⌋₊ : ℝ), z.2 + (⌊-z.1⌋₊ : ℝ)) : ℝ × ℝ) ∈ eraDom ∩ epIrr := by
  have h0 := bklBack_iterate_maps h ⌊-z.1⌋₊
  rw [bklBack_run h _ le_rfl] at h0
  have h1 : z.1 < 0 := h.1.1
  have h2 := Nat.lt_floor_add_one (-z.1)
  exact ⟨⟨⟨by show -1 < z.1 + (⌊-z.1⌋₊ : ℝ); linarith, h0.1.1⟩, h0.1.2⟩, h0⟩

theorem run_same {z z' : ℝ × ℝ} (h : z ∈ epIrr) (h' : z' ∈ epIrr) (hs : SameIt z z') : ⌊-z.1⌋₊ = ⌊-z'.1⌋₊ := by
  have key : ∀ z z' : ℝ × ℝ, z ∈ epIrr → z' ∈ epIrr → SameIt z z' → ¬⌊-z.1⌋₊ < ⌊-z'.1⌋₊ := by
    intro z z' h h' hs hlt
    have h1 := hs (⌊-z.1⌋₊ + 1)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', bklBack_run h _ le_rfl, bklBack_run h' _ hlt.le,
      bklBack, bklBack, if_pos (past_lt h' hlt)] at h1
    have h2 := (run_mem h).1
    have h3 : -1 < z.1 + (⌊-z.1⌋₊ : ℝ) := h2.1.1
    have h4 : 1 < z.2 + (⌊-z.1⌋₊ : ℝ) := h2.2
    have h5 : 1 < z'.2 := h'.1.2
    have h6 : (0 : ℝ) ≤ (⌊-z.1⌋₊ : ℝ) := Nat.cast_nonneg _
    rw [if_neg (by show ¬(z.1 + (⌊-z.1⌋₊ : ℝ) < -1); linarith)] at h1
    have h7 : (z.2 + (⌊-z.1⌋₊ : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h4
    simp only at h1
    linarith
  exact le_antisymm (not_lt.1 (key z' z h' h fun n => (hs n).symm)) (not_lt.1 (key z z' h h' hs))

/-- One era back. -/
theorem era_back {z z' : ℝ × ℝ} (h : z ∈ eraDom ∩ epIrr) (h' : z' ∈ eraDom ∩ epIrr) (hs : SameIt z z') :
    ∃ y y' : ℝ × ℝ, y ∈ eraDom ∩ epIrr ∧ y' ∈ eraDom ∩ epIrr ∧ SameIt y y' ∧ eraTwo y = z ∧ eraTwo y' = z' := by
  have hb := bklBack_maps h.2
  have hb' := bklBack_maps h'.2
  have hs1 := hs.iterate 1
  have hk := run_same hb hb' hs1
  set k := ⌊-(bklBack z).1⌋₊ with hkdef
  have hrun := bklBack_run hb k le_rfl
  have hrun' := bklBack_run hb' k hk.le
  have form : ∀ w : ℝ × ℝ, w ∈ eraDom ∩ epIrr → bklBack w = (w.1⁻¹ + 1, w.2⁻¹ + 1) := by
    intro w hw
    have : -1 < w.1 := hw.1.1.1
    rw [bklBack, if_neg (by linarith)]
  have back : ∀ w : ℝ × ℝ, w ∈ eraDom ∩ epIrr → eraTwo ((bklBack w).1 + k, (bklBack w).2 + k) = w := by
    intro w hw
    have h1 : 1 < w.2 := hw.1.2
    have h2 : 0 < w.2⁻¹ := by positivity
    have h3 : w.2⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    rw [form w hw, eraTwo]
    have hf : ((⌊w.2⁻¹ + 1 + (k : ℝ)⌋ : ℤ) : ℝ) = k + 1 := floor_branch (by linarith) (by linarith)
    simp only [hf]
    rw [show w.1⁻¹ + 1 + (k : ℝ) - (k + 1) = w.1⁻¹ by ring, show w.2⁻¹ + 1 + (k : ℝ) - (k + 1) = w.2⁻¹ by ring,
      inv_inv, inv_inv]
  have hsk : SameIt ((bklBack z).1 + k, (bklBack z).2 + k) ((bklBack z').1 + k, (bklBack z').2 + k) := by
    have := hs1.iterate k
    simp only [Function.iterate_one] at this
    rwa [hrun, hrun'] at this
  have hm' := run_mem hb'
  rw [← hk] at hm'
  exact ⟨_, _, run_mem hb, hm', hsk, back z h, back z' h'⟩

/-- **The extension adds only the past**: two irrational pairs whose backward orbits have the same `b`-coordinates are
equal. -/
theorem bklTwo_past {z z' : ℝ × ℝ} (h : z ∈ epIrr) (h' : z' ∈ epIrr) (hs : SameIt z z') : z = z' := by
  have deep : ∀ (N : ℕ) (z z' : ℝ × ℝ), z ∈ eraDom ∩ epIrr → z' ∈ eraDom ∩ epIrr → SameIt z z' →
      ∃ y y' : ℝ × ℝ, y ∈ eraDom ∩ epIrr ∧ y' ∈ eraDom ∩ epIrr ∧ y.2 = y'.2 ∧ eraTwo^[N] y = z ∧ eraTwo^[N] y' = z' := by
    intro N
    induction N with
    | zero => intro z z' h h' hs; exact ⟨z, z', h, h', hs 0, rfl, rfl⟩
    | succ N ih =>
      intro z z' h h' hs
      obtain ⟨y, y', hy, hy', hsy, e, e'⟩ := era_back h h' hs
      obtain ⟨w, w', hw, hw', hww, f, f'⟩ := ih y y' hy hy' hsy
      exact ⟨w, w', hw, hw', hww, by rw [Function.iterate_succ_apply', f, e],
        by rw [Function.iterate_succ_apply', f', e']⟩
  have eraCase : ∀ z z' : ℝ × ℝ, z ∈ eraDom ∩ epIrr → z' ∈ eraDom ∩ epIrr → SameIt z z' → z.1 = z'.1 := by
    intro z z' h h' hs
    have hb : ∀ N : ℕ, |z.1 - z'.1| ≤ (1 / 4) ^ N * 1 := by
      intro N
      obtain ⟨y, y', hy, hy', hyy, e, e'⟩ := deep (2 * N) z z' h h' hs
      have hc := (eraTwo_contract N (a := y.1) (a' := y'.1) (b := y.2) ⟨hy.1.1.1.le, hy.1.1.2.le⟩
        ⟨hy'.1.1.1.le, hy'.1.1.2.le⟩ hy.1.2 hy.2.2.2).2
      rw [show ((y.1, y.2) : ℝ × ℝ) = y from rfl, show ((y'.1, y.2) : ℝ × ℝ) = y' by rw [hyy], e, e'] at hc
      refine hc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have h1 : -1 < y.1 := hy.1.1.1
      have h2 : y.1 < 0 := hy.1.1.2
      have h3 : -1 < y'.1 := hy'.1.1.1
      have h4 : y'.1 < 0 := hy'.1.1.2
      rw [abs_le]; constructor <;> linarith
    have hl : Tendsto (fun N : ℕ => (1 / 4 : ℝ) ^ N * 1) atTop (𝓝 0) := by
      simpa using tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
    have h0 : |z.1 - z'.1| ≤ 0 := ge_of_tendsto' hl hb
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)
  have hk := run_same h h' hs
  have h1 := eraCase _ _ (run_mem h) (run_mem h') (by
    have := hs.iterate ⌊-z.1⌋₊
    rw [bklBack_run h _ le_rfl, bklBack_run h' _ hk.le] at this
    rwa [← hk])
  have h2 : z.1 = z'.1 := by
    simp only [hk] at h1; linarith
  exact Prod.ext h2 (hs 0)

end RH.GravityLaw.GaussErgodic
