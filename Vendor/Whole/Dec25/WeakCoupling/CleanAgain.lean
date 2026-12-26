import Vendor.Whole.Dec25.WeakCoupling.FrameNoise

/-!
# Averaging the links and cleaning them again never adds jitter

Tom, 2026-12-26: "average the links and clean them again at larger scales". Cleaning is choosing the frames in which the links are closest to one (`FrameNoise`: a change of frame costs nothing).

* `avg`: the weighted average of rotations, made a rotation again. **`avg_closer`**: its distance from closing is at most the average of the distances, as long as it points forward.
* `averaged`, **`averaged_jitter_le`**: so one averaging over the lattice does not raise the jitter of the field.
* `exists_clean`, `cleaned`: there are frames of least jitter (the frames are a compact set). `cleaned_jitter_le`, `cleaned_action`: cleaning does not raise the jitter and does not change the action.
* **`clean_again`**: average and clean again; the jitter is at most what it was. The step can be repeated at every scale.

**Computed, not proved** (thermal fields, frames relaxed, weights 1, 2, 1 in every direction, everything linear in the links projected out, since light has that part too). What two turns at the side `ℓ` take from a
twist, per unit of the twist, in the clean field and after averaging and cleaning it:

| `β`, lattice | averaged | jitter | side 3 | 4 | 6 | 8 |
|---|---|---|---|---|---|---|
| 8, `24⁴` | no | 0.0237 | 0.028(4) | 0.023(3) | 0.009(3) | 0.004(2) |
| 8, `24⁴` | once | 0.0020 | 0.041(2) | 0.043(2) | 0.047(2) | 0.045(3) |
| 8, `24⁴` | four times | 0.0005 | 0.047(1) | 0.049(1) | 0.050(2) | 0.046(3) |
| 32, `24⁴` | no | 0.0056 | 0.026(4) | 0.032(5) | 0.033(4) | 0.021(2) |
| 32, `24⁴` | four times | 0.0001 | 0.044(4) | 0.047(3) | 0.048(4) | 0.040(5) |
| 128, `16⁴` | four times | 0.0001 | 0.048(10) | 0.047(11) | 0.040(11) | |

So after the cleaning the bite is the same at every side and at every one of these couplings. At `β = 4` on `16⁴` it is 0.10 at every side from 2 to 6. At weak coupling this twist can lose at most `4 log 2/(8π²) = 0.035`
for each doubling in these frames (`J` is then `2β (A × A)`, and its variance is a sum over the momenta).

**What is not here.** None of the table is proved. The whole running of the coupling is 0.26 for a doubling, seven times this: the twist put on the plaquettes of a cell carries only a part of it, and the wall
twist (`WallTwist`) has to be used for the rest. That the bites of different sides add up is not seen: all sides together give 0.067(11) in a window of half-width 5 and 0.066(5) in one of 10 at `β = 32`, where 0.02
more would be expected. `clean_again` bounds the jitter and not the bite, and the clean frames depend on the field. No gap follows.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SharedLink

open StatementsV3 Finset

/-! ### The average of rotations, made a rotation again -/

section Average

variable {ι : Type*} [Fintype ι]

/-- The length of the weighted average of the unit quaternions `P i`. -/
def len (w : ι → ℝ) (P : ι → SUN 2) : ℝ := √((∑ i, w i * c0 (P i)) ^ 2 + (∑ i, w i * c1 (P i)) ^ 2 + (∑ i, w i * c2 (P i)) ^ 2 + (∑ i, w i * c3 (P i)) ^ 2)

/-- The average of rotations, made a rotation again. -/
def avg (w : ι → ℝ) (P : ι → SUN 2) (h : len w P ≠ 0) : SUN 2 :=
  su2 ((∑ i, w i * c0 (P i)) / len w P) ((∑ i, w i * c1 (P i)) / len w P) ((∑ i, w i * c2 (P i)) / len w P) ((∑ i, w i * c3 (P i)) / len w P) (by
    have h2 : len w P ^ 2 = (∑ i, w i * c0 (P i)) ^ 2 + (∑ i, w i * c1 (P i)) ^ 2 + (∑ i, w i * c2 (P i)) ^ 2 + (∑ i, w i * c3 (P i)) ^ 2 := Real.sq_sqrt (by positivity)
    simp only [div_pow]; rw [← add_div, ← add_div, ← add_div, ← h2]; exact div_self (pow_ne_zero 2 h))

variable {w : ι → ℝ} {P : ι → SUN 2}

lemma pair_le (A B : SUN 2) : c0 A * c0 B + c1 A * c1 B + c2 A * c2 B + c3 A * c3 B ≤ 1 := by
  have hA := sum_sq A
  have hB := sum_sq B
  nlinarith [sq_nonneg (c0 A - c0 B), sq_nonneg (c1 A - c1 B), sq_nonneg (c2 A - c2 B), sq_nonneg (c3 A - c3 B)]

/-- An average is no longer than one. -/
lemma len_le_one (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) : len w P ≤ 1 := by
  refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
  rw [one_pow]
  have e : (∑ i, w i * c0 (P i)) ^ 2 + (∑ i, w i * c1 (P i)) ^ 2 + (∑ i, w i * c2 (P i)) ^ 2 + (∑ i, w i * c3 (P i)) ^ 2 =
      ∑ i, ∑ j, w i * w j * (c0 (P i) * c0 (P j) + c1 (P i) * c1 (P j) + c2 (P i) * c2 (P j) + c3 (P i) * c3 (P j)) := by
    simp only [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  calc _ ≤ ∑ i, ∑ j, w i * w j * 1 := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (pair_le _ _) (mul_nonneg (hw i) (hw j))
    _ = 1 := by simp only [mul_one, ← Finset.mul_sum, h1]

/-- **Averaging never adds jitter**: if the average still points forward, its distance from closing is at most the average of the distances. -/
theorem avg_closer (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (h : len w P ≠ 0) (h0 : 0 ≤ ∑ i, w i * c0 (P i)) : 1 - c0 (avg w P h) ≤ ∑ i, w i * (1 - c0 (P i)) := by
  have hl : 0 < len w P := lt_of_le_of_ne (Real.sqrt_nonneg _) h.symm
  have e : ∑ i, w i * (1 - c0 (P i)) = 1 - ∑ i, w i * c0 (P i) := by simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h1]
  have h2 : ∑ i, w i * c0 (P i) ≤ (∑ i, w i * c0 (P i)) / len w P := by
    rw [le_div_iff₀ hl]; exact mul_le_of_le_one_right h0 (len_le_one hw h1)
  rw [e, avg, c0_su2]; linarith

end Average

/-! ### On the lattice -/

section Lattice

variable {L : ℕ} [NeZero L] {ι : Type*} [Fintype ι]

/-- The jitter of a field: how far its links are from one, all together. -/
def jitter (U : LatticeConfig 2 L) : ℝ := ∑ x : LatticeSite L, ∑ μ : Fin 4, (1 - c0 (U x μ))

/-- Every link replaced by the average of the links at the places `x + s i`. -/
def averaged (w : ι → ℝ) (s : ι → LatticeSite L) (U : LatticeConfig 2 L) (h : ∀ x μ, len w (fun i => U (x + s i) μ) ≠ 0) : LatticeConfig 2 L :=
  fun x μ => avg w (fun i => U (x + s i) μ) (h x μ)

/-- **One averaging does not raise the jitter of the field.** -/
theorem averaged_jitter_le {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (s : ι → LatticeSite L) (U : LatticeConfig 2 L) (h : ∀ x μ, len w (fun i => U (x + s i) μ) ≠ 0)
    (h0 : ∀ x μ, 0 ≤ ∑ i, w i * c0 (U (x + s i) μ)) : jitter (averaged w s U h) ≤ jitter U := by
  calc jitter (averaged w s U h) ≤ ∑ x : LatticeSite L, ∑ μ : Fin 4, ∑ i, w i * (1 - c0 (U (x + s i) μ)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ => avg_closer hw h1 (h x μ) (h0 x μ)
    _ = ∑ i, w i * ∑ x : LatticeSite L, ∑ μ : Fin 4, (1 - c0 (U (x + s i) μ)) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
    _ = ∑ i, w i * jitter U := Finset.sum_congr rfl fun i _ => by
        congr 1; exact Equiv.sum_comp (Equiv.addRight (s i)) fun x => ∑ μ : Fin 4, (1 - c0 (U x μ))
    _ = jitter U := by rw [← Finset.sum_mul, h1, one_mul]

/-- There are frames in which the jitter is least: the clean frames. -/
theorem exists_clean (U : LatticeConfig 2 L) : ∃ g : LatticeSite L → SUN 2, ∀ g' : LatticeSite L → SUN 2, jitter (gaugeTransform g U) ≤ jitter (gaugeTransform g' U) := by
  have c : Continuous fun g : LatticeSite L → SUN 2 => jitter (gaugeTransform g U) := by
    unfold jitter gaugeTransform
    exact continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun μ _ =>
      continuous_const.sub (continuous_c0.comp (((continuous_apply x).mul continuous_const).mul (continuous_apply _).inv))
  obtain ⟨g, -, hg⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty c.continuousOn
  exact ⟨g, fun g' => hg (Set.mem_univ g')⟩

/-- The field in its clean frames. -/
def cleaned (U : LatticeConfig 2 L) : LatticeConfig 2 L := gaugeTransform (exists_clean U).choose U

/-- Cleaning does not raise the jitter. -/
theorem cleaned_jitter_le (U : LatticeConfig 2 L) : jitter (cleaned U) ≤ jitter U := by
  have h := (exists_clean U).choose_spec fun _ => 1
  have e : gaugeTransform (fun _ => (1 : SUN 2)) U = U := by funext x μ; simp [gaugeTransform]
  rwa [e] at h

/-- Cleaning does not change the action. -/
theorem cleaned_action (β : ℝ) (U : LatticeConfig 2 L) : wilsonAction 2 L β (cleaned U) = wilsonAction 2 L β U := wilsonAction_gaugeTransform 2 L β _ U

/-- **Average and clean again**: the jitter of the averaged field in its own clean frames is at most the jitter before. -/
theorem clean_again {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (s : ι → LatticeSite L) (U : LatticeConfig 2 L) (h : ∀ x μ, len w (fun i => cleaned U (x + s i) μ) ≠ 0)
    (h0 : ∀ x μ, 0 ≤ ∑ i, w i * c0 (cleaned U (x + s i) μ)) : jitter (cleaned (averaged w s (cleaned U) h)) ≤ jitter (cleaned U) :=
  (cleaned_jitter_le _).trans (averaged_jitter_le hw h1 s _ h h0)

end Lattice

end RH.SharedLink

end
