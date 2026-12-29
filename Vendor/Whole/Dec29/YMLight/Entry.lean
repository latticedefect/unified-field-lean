import Vendor.Whole.Dec29.YMLight.Bridge

/-!
# The end of the repaired descent at the tree's own entry (light layer)

Tom, 2026-12-29: "try all 3"; the first of them, "End box at 1/4: push the strong-coupling box bound from influence 1/14 toward 1/4, for the
stopped weight".

**What the tree's box bound can reach, and why.** The box bound for a weight (`RH.BoxPurity.defW_le_of_infl`, through `trace_doubling`) is a
Dobrushin criterion. A spatial link has 12 neighbours in its slice (4 spatial plaquettes, 3 other links each), and the two time plaquettes
weigh `s` and `1/s`, so it asks `τ(12 + s + 1/s) < 1`, at best `14τ < 1`. The criterion with fewer neighbours, PatchGap's slab loss
`2δt + 4δs < 1` (`uniformGapW_of_slabLoss`, which reaches `β = 2/5` for Wilson's weight), has the forgetting constant `(chgC ω L)⁻²` of the
whole slice (`slab_forget_patch`). That constant grows with the volume, so the slab loss gives a gap but not a box. A box at influence near `1/4`
needs the patch forgetting in a local form: a constant for a function of a few links that does not see `L`. Then the link-by-link argument of
`cross_ratio` carries over with `patchR` in place of `1/s`. That is the missing statement. It is not proved here.

**What is proved.** The end test at the tree's own entry. `Entered ω` is `14τ < 1` for the renormalised weight (`BlockGap`), and the box
defect does not see the renormalisation:
* **`prodW_renorm`**, **`partW_renorm`**: renormalising divides the partition function by the maximum to the number of plaquettes.
  **`defB_renorm`**: `defB (renorm ω) L₀ = defB ω L₀` (`2·8L₀⁴·6 = 16L₀⁴·6`: a free energy per site cancels, as in the junction).
* **`eventually_defB_small_of_entered`**: an entered weight has a pure box at every large side.
* **`wilsonStop_of_entered`**: `WilsonStop P j L` at an entered weight is the `Purer` steps alone, from some side on.
* **`uniformGap_of_steps_to_entry`**: the gap at `P` from `Purer` at the `blockSteps P` steps to the tree's entry, at boxes enlarged by any
  `L` past some `L₁`. With **`blockSteps_le_count`**, at most `4P + 8 log P + 36` steps (CurvatureBite's `steps_sharp`), in place of the
  `4P + 8 log P + 118` of the flat end.

**What it teaches.** Run to the tree's entry with the box enlarged, the descent needs no flat end, and its last 82 steps go. The end is proved;
only the steps are left. By `Steps.lean` this is consistent when the step into the entry starts above the crossover `a = 1/16`, and the entry
`a < 1/56` lies below it. At leading order that holds for about 38% of couplings; for the rest the flow lands in `[1/56, 1/16)`, where the box
bound needs influence up to `1/4`. Closing that gap is the local patch forgetting above.

**What is not trivial and what is.** `defB_renorm` is algebra on the plaquette count. The rest is `eventually_defB_small` (the bridge) at
`infl_floor`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.YMLight

open MeasureTheory Filter Topology StatementsV3 RH.HurwitzGauge RH.TransferOperator RH.OneBox RH.WeakCoupling RH.SameTable

/-- **Renormalising divides the plaquette product by the maximum to the number of plaquettes.** -/
theorem prodW_renorm {X : Type} [Fintype X] (ω : PlaqWeight 2) (sh : Fin 4 → X → X) (U : X → Fin 4 → SUN 2) :
    prodW (renorm ω) sh (fun _ _ => 1) U = prodW ω sh (fun _ _ => 1) U / ω.w (exists_max ω).choose ^ (Fintype.card X * 6) := by
  unfold prodW
  have hx : ∀ x : X, ∏ p : Plane, (renorm ω).w (plaq4 sh U x p.1.1 p.1.2) ^ 1 =
      (∏ p : Plane, ω.w (plaq4 sh U x p.1.1 p.1.2) ^ 1) / ω.w (exists_max ω).choose ^ 6 := fun x => by
    simp only [pow_one]
    show ∏ p : Plane, (ω.w (plaq4 sh U x p.1.1 p.1.2) / ω.w (exists_max ω).choose) = _
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, card_plane]
  simp only [hx]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul, Nat.mul_comm 6]

theorem partW_renorm {X : Type} [Fintype X] (ω : PlaqWeight 2) (sh : Fin 4 → X → X) :
    partW (renorm ω) sh (fun _ _ => 1) = partW ω sh (fun _ _ => 1) / ω.w (exists_max ω).choose ^ (Fintype.card X * 6) := by
  unfold partW
  simp_rw [prodW_renorm]
  exact integral_div _ _

/-- **The box defect does not see the renormalisation.** -/
theorem defB_renorm (ω : PlaqWeight 2) (L₀ : ℕ) : defB (renorm ω) L₀ = defB ω L₀ := by
  have z1 : 0 < partW ω (boxSh L₀ (2 * L₀) (2 * L₀) (2 * L₀)) (fun _ _ => 1) := boxW_pos ω L₀ (2 * L₀) (2 * L₀) (2 * L₀)
  have z2 : 0 < partW ω (boxSh (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀)) (fun _ _ => 1) :=
    boxW_pos ω (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀)
  have hM : 0 < ω.w (exists_max ω).choose := ω.w_pos _
  unfold defB boxW
  rw [partW_renorm, partW_renorm, card_box L₀]
  congr 1
  rw [div_pow, ← pow_mul, Nat.mul_comm _ 2]
  field_simp

/-- **An entered weight has a pure box at every large side.** -/
theorem eventually_defB_small_of_entered {ω : PlaqWeight 2} (h : Entered ω) : ∀ᶠ L in atTop, defB ω L ≤ 1 / 100 := by
  filter_upwards [eventually_defB_small (renorm ω) (RH.SpectralWeight.infl_floor (ω := renorm ω)) h] with L hL
  rwa [defB_renorm] at hL

/-- **At an entered weight the repaired descent is its steps alone**, from some side `L₁` on. -/
theorem wilsonStop_of_entered {P : ℝ} (hP : 0 ≤ P) {j : ℕ} (h : Entered (mkIter j (wilson 2 hP))) :
    ∃ L₁ : ℕ, ∀ L, L₁ ≤ L → (∀ i < j, Purer (mkIter i (wilson 2 hP)) (2 ^ (j - 1 - i) * L)) → WilsonStop P hP j L := by
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (eventually_defB_small_of_entered h)
  exact ⟨L₁, fun L hL hs => ⟨hs, hL₁ L hL⟩⟩

/-- **The gap at `P` from the steps to the tree's entry**, at boxes enlarged by any `L` past some `L₁`. -/
theorem uniformGap_of_steps_to_entry {P : ℝ} (hP : 0 ≤ P) :
    ∃ L₁ : ℕ, ∀ L, max L₁ 2 ≤ L →
      (∀ i < blockSteps hP, Purer (mkIter i (wilson 2 hP)) (2 ^ (blockSteps hP - 1 - i) * L)) → UniformGap 2 P := by
  obtain ⟨L₁, hL₁⟩ := wilsonStop_of_entered hP (entered_blockSteps hP)
  refine ⟨L₁, fun L hL hs => uniformGap_of_stop hP ?_ (hL₁ L (le_trans (le_max_left _ _) hL) hs)⟩
  exact (le_trans (le_max_right _ _) hL).trans (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)

/-- The count to the entry: at most `4P + 8 log P + 36` steps (CurvatureBite). -/
theorem blockSteps_le_count {P : ℝ} (hP : 1 ≤ P) :
    (blockSteps (zero_le_one.trans hP) : ℝ) ≤ 4 * P + 8 * Real.log P + 36 :=
  RH.CurvatureBite.steps_sharp hP

end RH.YMLight
