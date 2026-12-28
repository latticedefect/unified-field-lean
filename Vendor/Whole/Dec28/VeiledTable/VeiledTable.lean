import Vendor.Whole.Dec24.GravityLaw.GaussErgodic.Eras

/-!
# The BKL map predicts Hartnoll and Zhiboedov's Table 1 from its second row

Tom, 2026-12-28: "Lean: the BKL map from M2 gives the veiled paper's rows M3–M7".

**What was there.** Hartnoll and Zhiboedov, *A veiled BKL singularity and its holographic probes* (arXiv:2611.41791), Table 1 p. 19:
for the magnetic bounces M1–M7 of a numerical solution, the ratio `q_in/q_out` extracted from conserved quantities; footnote 2 p. 18:
`q_in/q_out = ((u + 1)/(u − 1))²` in the Khalatnikov–Lifshitz parameter `u` of the epoch. The paper speaks of epochs and eras but
never applies the bounce map to its table. In the tree: `RH.BilliardBound.bkl` (`u − 1` for `u ≥ 2`, `(u − 1)⁻¹` below),
`bkl_of_two_le`, `bkl_of_lt_two`, and `RH.GravityLaw.GaussErgodic.bkl_iterate_sub` (`bkl^[k] u = u − k` inside an era). The reader of
the paper found that M2 alone gives M3–M7 (`literature/papers/hartnoll2026veiledbkl.md`).

**In Lean.**
* `qRatio u = ((u + 1)/(u − 1))²`; **`qRatio_anti`**: it decreases on `u > 1`.
* **`bkl_three`**: for `4/3 < u < 3/2`, three bounces take `u` to `(u − 1)/(3 − 2u)`: an era of one epoch, one of two, then the
  start of a long era. **`bkl_even`**: if moreover `(u − 1)/(3 − 2u) ≥ 10`, the epochs `4, 6, 8, 10, 12` bounces later are
  `(u − 1)/(3 − 2u) − 1, −3, −5, −7, −9`.
* **`m2_epoch`**: every `u ∈ (1, 2)` whose ratio is M2's printed `26.81432` to its last digit lies in `[1.4786687, 1.4786689]`;
  **`m2_epoch_exists`**: there is one.
* **`table_one`**: for every such `u`, the ratios of the epochs `4, 6, 8, 10, 12` bounces later are Table 1's M3–M7,
  `1.480897, 1.630756, 1.913094, 2.628063, 6.966583`, to within `5·10⁻⁶, 8·10⁻⁶, 1.5·10⁻⁵, 5·10⁻⁵, 5·10⁻⁴`.

**What it says.** One number of the table, M2's ratio, and the BKL map give the next five to five or six significant digits: from
`u = 1.47867` the map makes an era of one epoch, one of two, and then an era of eleven epochs, `u = 11.21994, 10.21994, …`; the
table's M3–M7 are its epochs `10.21994, 8.21994, 6.21994, 4.21994, 2.21994`, every other one. So between M2 and M3 three bounces
make no veil, and inside the long era every other bounce does: the bounce map behind the paper's numerical solution is BKL's.

**Precision.** M2 is printed to seven digits, and the step `u ↦ (u − 1)/(3 − 2u)` multiplies its error by about `550`; the bounds
are what M2's printed digits allow, not the table's seven digits. Which bounces are magnetic is read from the table, not proved.

**Triviality check.** `bkl_three` and `bkl_even` are the map's definition applied twelve times; `table_one` is interval arithmetic
on top. Not put in: the table's numbers, which are the paper's numerical solution, and that a single parameter fits all six rows.
-/

set_option autoImplicit false

noncomputable section

namespace RH.VeiledTable

open RH.BilliardBound RH.GravityLaw.GaussErgodic

/-- The ratio `q_in/q_out` of a magnetic bounce at the epoch `u` (Hartnoll–Zhiboedov, footnote 2). -/
def qRatio (u : ℝ) : ℝ := ((u + 1) / (u - 1)) ^ 2

/-- **The ratio decreases in `u` on `u > 1`.** -/
theorem qRatio_anti {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) : qRatio b ≤ qRatio a := by
  have hb : 1 < b := lt_of_lt_of_le ha hab
  have h1 : (b + 1) / (b - 1) ≤ (a + 1) / (a - 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have h0 : 0 ≤ (b + 1) / (b - 1) := div_nonneg (by linarith) (by linarith)
  unfold qRatio
  exact pow_le_pow_left₀ h0 h1 2

/-- **Three bounces**: for `4/3 < u < 3/2`, `bkl³ u = (u − 1)/(3 − 2u)`. -/
theorem bkl_three {u : ℝ} (h1 : 4 / 3 < u) (h2 : u < 3 / 2) : bkl^[3] u = (u - 1) / (3 - 2 * u) := by
  have hu1 : 0 < u - 1 := by linarith
  have hb1 : bkl u = (u - 1)⁻¹ := bkl_of_lt_two (by linarith)
  have hge : 2 ≤ (u - 1)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hu1]; linarith
  have hlt : (u - 1)⁻¹ - 1 < 2 := by
    have : (u - 1)⁻¹ < 3 := by
      rw [inv_lt_comm₀ hu1 (by norm_num)]; linarith
    linarith
  show bkl (bkl (bkl u)) = _
  rw [hb1, bkl_of_two_le hge, bkl_of_lt_two hlt]
  have h3 : 0 < 3 - 2 * u := by linarith
  field_simp
  ring

/-- **The epochs of the long era**: `bkl^[4 + 2j] u = (u − 1)/(3 − 2u) − (1 + 2j)` for `j ≤ 4`. -/
theorem bkl_even {u : ℝ} (h1 : 4 / 3 < u) (h2 : u < 3 / 2) (h10 : 10 ≤ (u - 1) / (3 - 2 * u)) {j : ℕ} (hj : j ≤ 4) :
    bkl^[4 + 2 * j] u = (u - 1) / (3 - 2 * u) - (1 + 2 * j) := by
  have hk : 4 + 2 * j = (1 + 2 * j) + 3 := by ring
  rw [hk, Function.iterate_add_apply, bkl_three h1 h2,
    bkl_iterate_sub (1 + 2 * j) (by have h4 : (j : ℝ) ≤ 4 := (by exact_mod_cast hj); push_cast; linarith)]
  push_cast
  ring

/-- **M2's epoch**: a `u ∈ (1, 2)` whose ratio is `26.81432` to its last printed digit lies in `[1.4786687, 1.4786689]`. -/
theorem m2_epoch {u : ℝ} (h1 : 1 < u) (hlo : 26.814315 ≤ qRatio u) (hhi : qRatio u ≤ 26.814325) :
    1.4786687 ≤ u ∧ u ≤ 1.4786689 := by
  constructor
  · by_contra h
    rw [not_le] at h
    have := qRatio_anti h1 h.le
    have hv : (26.814325 : ℝ) < qRatio 1.4786687 := by unfold qRatio; norm_num
    linarith
  · by_contra h
    rw [not_le] at h
    have := qRatio_anti (by norm_num : (1 : ℝ) < 1.4786689) h.le
    have hv : qRatio 1.4786689 < (26.814315 : ℝ) := by unfold qRatio; norm_num
    linarith

/-- **There is such an epoch**: `u = 1.47866878` has ratio `26.81432` to seven digits. -/
theorem m2_epoch_exists : ∃ u : ℝ, 1 < u ∧ u < 2 ∧ 26.814315 ≤ qRatio u ∧ qRatio u ≤ 26.814325 :=
  ⟨1.47866878, by norm_num, by norm_num, by unfold qRatio; norm_num, by unfold qRatio; norm_num⟩

/-- `(u − 1)/(3 − 2u)` increases on `u < 3/2`. -/
theorem f_mono {a b : ℝ} (hab : a ≤ b) (hb : b < 3 / 2) : (a - 1) / (3 - 2 * a) ≤ (b - 1) / (3 - 2 * b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **Table 1, rows M3–M7, from row M2**: for every epoch `u` whose ratio is M2's to its printed digits, the ratios of the epochs
`4, 6, 8, 10, 12` bounces later are the table's M3–M7 within the stated bounds. -/
theorem table_one {u : ℝ} (h1 : 1 < u) (hlo : 26.814315 ≤ qRatio u) (hhi : qRatio u ≤ 26.814325) :
    |qRatio (bkl^[4] u) - 1.480897| ≤ 5e-6 ∧ |qRatio (bkl^[6] u) - 1.630756| ≤ 8e-6 ∧
      |qRatio (bkl^[8] u) - 1.913094| ≤ 1.5e-5 ∧ |qRatio (bkl^[10] u) - 2.628063| ≤ 5e-5 ∧
      |qRatio (bkl^[12] u) - 6.966583| ≤ 5e-4 := by
  obtain ⟨hl, hh⟩ := m2_epoch h1 hlo hhi
  set v := (u - 1) / (3 - 2 * u) with hv
  have hvl : (1.4786687 - 1) / (3 - 2 * 1.4786687) ≤ v := f_mono hl (by linarith)
  have hvh : v ≤ (1.4786689 - 1) / (3 - 2 * 1.4786689) := f_mono hh (by norm_num)
  have hvl' : (11.2198 : ℝ) ≤ v := le_trans (by norm_num) hvl
  have h43 : (4 : ℝ) / 3 < u := by linarith
  have h32 : u < 3 / 2 := by linarith
  have h10 : 10 ≤ v := by linarith
  have e : ∀ j : ℕ, j ≤ 4 → bkl^[4 + 2 * j] u = v - (1 + 2 * j) := fun j hj => bkl_even h43 h32 h10 hj
  -- each ratio lies between its values at the two ends of the interval for `v`
  have key : ∀ m : ℝ, m ≤ 9 → qRatio ((1.4786689 - 1) / (3 - 2 * 1.4786689) - m) ≤ qRatio (v - m) ∧
      qRatio (v - m) ≤ qRatio ((1.4786687 - 1) / (3 - 2 * 1.4786687) - m) := by
    intro m hm
    refine ⟨qRatio_anti (by linarith) (by linarith), qRatio_anti ?_ (by linarith)⟩
    have : (11.2198 : ℝ) ≤ (1.4786687 - 1) / (3 - 2 * 1.4786687) := by norm_num
    linarith
  have r3 := key 1 (by norm_num)
  have r4 := key 3 (by norm_num)
  have r5 := key 5 (by norm_num)
  have r6 := key 7 (by norm_num)
  have r7 := key 9 (by norm_num)
  rw [show (4 : ℕ) = 4 + 2 * 0 by rfl, e 0 (by norm_num), show (6 : ℕ) = 4 + 2 * 1 by rfl, e 1 (by norm_num),
    show (8 : ℕ) = 4 + 2 * 2 by rfl, e 2 (by norm_num), show (10 : ℕ) = 4 + 2 * 3 by rfl, e 3 (by norm_num),
    show (12 : ℕ) = 4 + 2 * 4 by rfl, e 4 (by norm_num)]
  norm_num at r3 r4 r5 r6 r7 ⊢
  unfold qRatio at r3 r4 r5 r6 r7 ⊢
  norm_num at r3 r4 r5 r6 r7 ⊢
  refine ⟨abs_le.2 ⟨by linarith [r3.1], by linarith [r3.2]⟩, abs_le.2 ⟨by linarith [r4.1], by linarith [r4.2]⟩,
    abs_le.2 ⟨by linarith [r5.1], by linarith [r5.2]⟩, abs_le.2 ⟨by linarith [r6.1], by linarith [r6.2]⟩,
    abs_le.2 ⟨by linarith [r7.1], by linarith [r7.2]⟩⟩

end RH.VeiledTable
