import Vendor.Whole.Dec24.GravityLaw.GaussErgodic.Levy

/-!
# The Gauss–Kuzmin law of the billiard's eras

An era of `bkl` starting at `u` runs through the epochs `u, u − 1, …` and ends with the first epoch whose parameter is below
`2`; `epochs u` is their number and `era u` the parameter at the start of the next era.

* `epochs_eq`: `epochs u = ⌊u⌋₊` for `u ≥ 1`.
* `fract_era_iterate`: the fractional parts of the starts of the eras move by `gaussMap`.
* `gaussMeasure_digit`: the Gauss measure gives `{x | ⌊1/x⌋₊ = k}` the mass `log₂ (1 + 1/(k(k + 2)))`.
* `era_frequency`: for almost every `u > 1` and every `k ≥ 1`, the proportion of eras with `k` epochs tends to
  `log₂ (1 + 1/(k(k + 2)))`.
* `era_law_rate`: for `u` whose fractional part is uniform, the probability that the era `n + 1` has `k` epochs is within
  `(5/6)ⁿ log 2` of `log₂ (1 + 1/(k(k + 2)))`.

On the path: it turns the invariant law of the eras into a statement about almost every history of the billiard.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.GaussErgodic

open MeasureTheory Set Filter Topology RH.BilliardBound

/-- The number of epochs of the era that starts at `u`: up to and including the first epoch with parameter below `2`. -/
def epochs (u : ℝ) : ℕ := sInf {k : ℕ | bkl^[k] u < 2} + 1

/-- The parameter at the start of the next era. -/
def era (u : ℝ) : ℝ := bkl^[epochs u] u

theorem bkl_iterate_sub {u : ℝ} (k : ℕ) (h : (k : ℝ) + 1 ≤ u) : bkl^[k] u = u - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast at h
    rw [Function.iterate_succ_apply', ih (by linarith), bkl_of_two_le (by linarith)]
    push_cast; ring

/-- **An era starting at `u` has `⌊u⌋` epochs.** -/
theorem epochs_eq {u : ℝ} (hu : 1 ≤ u) : epochs u = ⌊u⌋₊ := by
  have hk : 1 ≤ ⌊u⌋₊ := Nat.le_floor (by exact_mod_cast hu)
  have hlo := Nat.floor_le (show 0 ≤ u by linarith)
  have hhi := Nat.lt_floor_add_one u
  have hin : ∀ k : ℕ, k + 1 ≤ ⌊u⌋₊ → bkl^[k] u = u - k := fun k h =>
    bkl_iterate_sub k (by have : ((k + 1 : ℕ) : ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast h
                          push_cast at this; linarith)
  have hcast : ((⌊u⌋₊ - 1 : ℕ) : ℝ) = ⌊u⌋₊ - 1 := by push_cast [Nat.cast_sub hk]; ring
  have hmem : (⌊u⌋₊ - 1) ∈ {k : ℕ | bkl^[k] u < 2} := by
    show bkl^[⌊u⌋₊ - 1] u < 2
    rw [hin _ (by omega), hcast]; linarith
  have h1 : sInf {k : ℕ | bkl^[k] u < 2} = ⌊u⌋₊ - 1 := by
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ fun k hk2 => ?_)
    by_contra hcon
    have h2 : bkl^[k] u < 2 := hk2
    rw [hin k (by omega)] at h2
    have h3 : ((k + 2 : ℕ) : ℝ) ≤ ⌊u⌋₊ := by exact_mod_cast (by omega : k + 2 ≤ ⌊u⌋₊)
    push_cast at h3
    linarith
  unfold epochs
  omega

/-- The next era starts at the reciprocal of the fractional part. -/
theorem era_eq {u : ℝ} (hu : 1 < u) (hi : Irrational u) : era u = (Int.fract u)⁻¹ := by
  have hu0 : 0 ≤ u := by linarith
  have hk1 : 1 ≤ ⌊u⌋₊ := Nat.le_floor (by exact_mod_cast hu.le)
  have hlo : (⌊u⌋₊ : ℝ) < u := lt_of_le_of_ne (Nat.floor_le hu0) (hi.ne_nat _).symm
  unfold era
  rw [epochs_eq hu.le, bkl_era hk1 hlo (Nat.lt_floor_add_one u), ← Int.self_sub_floor,
    ← natCast_floor_eq_intCast_floor hu0]

theorem fract_irrational {u : ℝ} (hi : Irrational u) : Irrational (Int.fract u) := by
  unfold Int.fract; exact hi.sub_intCast _

theorem fract_mem {u : ℝ} (hi : Irrational u) : Int.fract u ∈ Ioo (0 : ℝ) 1 :=
  ⟨lt_of_le_of_ne (Int.fract_nonneg _) (fract_irrational hi).ne_zero.symm, Int.fract_lt_one _⟩

/-- **The eras along the Gauss orbit**: era `n + 1` starts at the reciprocal of `gaussMap^[n] (fract u)`. -/
theorem era_iterate {u : ℝ} (hu : 1 < u) (hi : Irrational u) (n : ℕ) :
    era^[n + 1] u = (gaussMap^[n] (Int.fract u))⁻¹ := by
  induction n with
  | zero => simpa using era_eq hu hi
  | succ n ih =>
    have h1 := orbit_mem (fract_irrational hi) (fract_mem hi) n
    have h2 := orbit_irrational (fract_irrational hi) n
    rw [Function.iterate_succ_apply', ih, era_eq ((one_lt_inv₀ h1.1).2 h1.2) h2.inv,
      Function.iterate_succ_apply' gaussMap]
    rfl

theorem fract_era_iterate {u : ℝ} (hu : 1 < u) (hi : Irrational u) (n : ℕ) :
    Int.fract (era^[n] u) = gaussMap^[n] (Int.fract u) := by
  cases n with
  | zero => rfl
  | succ n => rw [era_iterate hu hi, Function.iterate_succ_apply' gaussMap]; rfl

theorem epochs_era_iterate {u : ℝ} (hu : 1 < u) (hi : Irrational u) (n : ℕ) :
    epochs (era^[n + 1] u) = ⌊(gaussMap^[n] (Int.fract u))⁻¹⌋₊ := by
  have h1 := orbit_mem (fract_irrational hi) (fract_mem hi) n
  rw [era_iterate hu hi, epochs_eq ((one_lt_inv₀ h1.1).2 h1.2).le]

/-! ## The Gauss–Kuzmin masses -/

/-- The points of the first digit `k`. -/
def digitSet (k : ℕ) : Set ℝ := {x | ⌊x⁻¹⌋₊ = k}

theorem measurableSet_digitSet (k : ℕ) : MeasurableSet (digitSet k) :=
  (Nat.measurable_floor.comp measurable_inv) (measurableSet_singleton k)

theorem digitSet_inter {k : ℕ} (hk : 1 ≤ k) : digitSet k ∩ Ioc 0 1 = Ioc (((k : ℝ) + 1)⁻¹) ((k : ℝ)⁻¹) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  ext x
  simp only [digitSet, mem_inter_iff, mem_setOf_eq, mem_Ioc]
  constructor
  · rintro ⟨h, h0, h1⟩
    rw [Nat.floor_eq_iff (inv_pos.2 h0).le] at h
    exact ⟨(inv_lt_comm₀ h0 (by positivity)).1 h.2, (le_inv_comm₀ hk0 h0).1 h.1⟩
  · rintro ⟨h0, h1⟩
    have hx : 0 < x := lt_trans (by positivity) h0
    refine ⟨(Nat.floor_eq_iff (inv_pos.2 hx).le).2
      ⟨(le_inv_comm₀ hx hk0).1 h1, (inv_lt_comm₀ (by positivity) hx).1 h0⟩, hx, h1.trans ?_⟩
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hk)

/-- **The Gauss–Kuzmin mass**: `gaussMeasure {x | ⌊1/x⌋ = k} = log₂ (1 + 1/(k(k + 2)))` for `k ≥ 1`. -/
theorem gaussMeasure_digit {k : ℕ} (hk : 1 ≤ k) :
    gaussMeasure.real (digitSet k) = Real.logb 2 (1 + 1 / ((k : ℝ) * (k + 2))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hle : ((k : ℝ) + 1)⁻¹ ≤ (k : ℝ)⁻¹ := inv_anti₀ hk0 (by linarith)
  rw [measureReal_def, gaussMeasure_apply (measurableSet_digitSet k), digitSet_inter hk,
    setLIntegral_congr Ioc_ae_eq_Icc, lintegral_gaussDensity (by positivity) hle,
    ENNReal.toReal_ofReal (sub_nonneg.2 (gaussCDF_mono (by positivity) hle))]
  unfold gaussCDF Real.logb
  rw [← sub_div, ← Real.log_div (by positivity) (by positivity)]
  congr 2
  field_simp
  ring

/-! ## Almost every history -/

/-- A property of almost every point of the Gauss measure holds for the fractional part of almost every real. -/
theorem ae_fract {P : ℝ → Prop} (h : ∀ᵐ x ∂gaussMeasure, P x) : ∀ᵐ u : ℝ, P (Int.fract u) := by
  have hac : volume.restrict (Ioc (0 : ℝ) 1) ≪ gaussMeasure := by
    refine withDensity_absolutelyContinuous' measurable_gaussDensity.aemeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have h1 : 0 < 1 + x := by linarith [hx.1]
    exact (ENNReal.ofReal_pos.2 (one_div_pos.2 (mul_pos h1 gauss_log_two_pos))).ne'
  have h1 : ∀ᵐ x : ℝ, x ∈ Ioc (0 : ℝ) 1 → P x := (ae_restrict_iff' measurableSet_Ioc).1 (hac.ae_le h)
  have h2 : ∀ᵐ u : ℝ, ∀ n : ℤ, u - n ∈ Ioc (0 : ℝ) 1 → P (u - n) :=
    ae_all_iff.2 fun n => (measurePreserving_sub_right volume (n : ℝ)).quasiMeasurePreserving.ae h1
  filter_upwards [h2, ae_irrational] with u h3 h4
  have h5 := fract_mem h4
  have := h3 ⌊u⌋
  rw [Int.self_sub_floor] at this
  exact this ⟨h5.1, h5.2.le⟩

/-- **The Gauss–Kuzmin law of the eras**: for almost every `u > 1` and every `k ≥ 1`, the proportion of the first `n` eras
of `bkl` from `u` that have exactly `k` epochs tends to `log₂ (1 + 1/(k(k + 2)))`. -/
theorem era_frequency : ∀ᵐ u : ℝ, 1 < u → ∀ k : ℕ, 1 ≤ k → Tendsto
    (fun n : ℕ => (((Finset.range n).filter fun j => epochs (era^[j] u) = k).card : ℝ) / n) atTop
      (𝓝 (Real.logb 2 (1 + 1 / ((k : ℝ) * (k + 2))))) := by
  have hb : ∀ᵐ x ∂gaussMeasure, ∀ k : ℕ, Tendsto (fun n : ℕ => (1 / n : ℝ) *
      ∑ j ∈ Finset.range n, (digitSet k).indicator (fun _ => (1 : ℝ)) (gaussMap^[j] x)) atTop
        (𝓝 (gaussMeasure.real (digitSet k))) := by
    refine ae_all_iff.2 fun k => ?_
    have h := birkhoff_ae gauss_ergodic (measurable_const.indicator (measurableSet_digitSet k))
      ((integrable_const (1 : ℝ)).indicator (measurableSet_digitSet k))
    have e : ∫ x, (digitSet k).indicator (fun _ => (1 : ℝ)) x ∂gaussMeasure = gaussMeasure.real (digitSet k) := by
      rw [integral_indicator (measurableSet_digitSet k)]; simp
    rwa [e] at h
  filter_upwards [ae_fract hb, ae_irrational] with u h1 h2 hu k hk
  rw [← gaussMeasure_digit hk, ← tendsto_add_atTop_iff_nat 1]
  have h3 := h1 k
  set S : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n,
    (digitSet k).indicator (fun _ => (1 : ℝ)) (gaussMap^[j] (Int.fract u)) with hS
  set a : ℝ := if epochs u = k then 1 else 0 with ha
  have hcard : ∀ n : ℕ, (((Finset.range (n + 1)).filter fun j => epochs (era^[j] u) = k).card : ℝ) = S n + a := by
    intro n
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_range_succ', hS, ha]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [epochs_era_iterate hu h2]
      by_cases hj : ⌊(gaussMap^[j] (Int.fract u))⁻¹⌋₊ = k <;> simp [digitSet, indicator, hj]
    · by_cases h0 : epochs u = k <;> simp [h0]
  have hlim : Tendsto (fun n : ℕ => (1 / n : ℝ) * S n * ((n : ℝ) / (n + 1)) + a / (n + 1)) atTop
      (𝓝 (gaussMeasure.real (digitSet k) * 1 + 0)) := by
    refine (h3.mul (tendsto_natCast_div_add_atTop (1 : ℝ))).add ?_
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  rw [mul_one, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [hcard]
  push_cast
  field_simp

/-- **The law of one era, with a rate**: if the fractional part of `u = m + x` is uniform (`x` uniform on `(0, 1]`, `m ≥ 1`),
the probability that era `n + 1` has `k` epochs is within `(5/6)ⁿ log 2` of `log₂ (1 + 1/(k(k + 2)))`. -/
theorem era_law_rate {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (n : ℕ) :
    |(volume.restrict (Ioc (0 : ℝ) 1)).real {x | epochs (era^[n + 1] (m + x)) = k} -
      Real.logb 2 (1 + 1 / ((k : ℝ) * (k + 2)))| ≤ (5 / 6) ^ n * Real.log 2 := by
  have h := gauss_kuzmin (measurableSet_digitSet k) n
  rw [gaussMeasure_digit hk] at h
  have e : (volume.restrict (Ioc (0 : ℝ) 1)).real {x | epochs (era^[n + 1] (m + x)) = k} =
      (volume.restrict (Ioc (0 : ℝ) 1)).real (gaussMap^[n] ⁻¹' digitSet k) := by
    refine measureReal_congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae ae_irrational] with x hx hi
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hx1 : x < 1 := lt_of_le_of_ne hx.2 hi.ne_one
    have h1 := epochs_era_iterate (u := m + x) (by linarith [hx.1]) (hi.natCast_add m) n
    have h2 : Int.fract ((m : ℝ) + x) = x := by
      rw [Int.fract_natCast_add, Int.fract_eq_self.2 ⟨hx.1.le, hx1⟩]
    rw [h2] at h1
    apply propext
    show epochs (era^[n + 1] (m + x)) = k ↔ ⌊(gaussMap^[n] x)⁻¹⌋₊ = k
    rw [h1]
  rw [e]
  exact h

end RH.GravityLaw.GaussErgodic
