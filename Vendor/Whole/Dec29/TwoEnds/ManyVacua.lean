import Vendor.Whole.Dec27.SameTable.SameTable
import Vendor.Whole.Dec25.WeakCoupling.WeakCoupling

/-!
# Where the comparison of the two ends gets stuck: many equal vacua

Tom, 2026-12-29: "you're not trying lean".

The open step of the 4D gap, `RH.SameTable.Purer`, compares a doubled box of the real lattice with a box of the lattice after one Migdal–Kadanoff step. Here are the facts the tree has proved about the partition functions of such a pair on boxes, put in one place, and the question whether they are enough.

* `Known Zf Zc`: the fine partition function on boxes is reflection positive and symmetric in the axes (`Box`), its logarithm is bounded below by the volume (`Extensive`), the coarse one is positive, and moving the bonds does not lower it, on every box.
* **`known_wilson`**: Wilson's `SU(2)` lattice at any `β ≥ 0` and its Migdal–Kadanoff step are such a pair.
* `vac m`: `m` equal vacua and nothing else, `Z = m · m^{−volume}`. `box_vac`, `extensive_vac`: it has the same properties. `defect_vac`: its box defect is `1 − 1/m` on every box, so it is never pure for `m ≥ 2` (`not_small_vac`).
* **`known_not_enough`**: for every `m ≥ 1` there is a pair with everything in `Known`, the coarse one with the same properties and of defect `0` on every box, and the fine one of defect `1 − 1/m` on every box.

**What it says.** Reflection positivity, the symmetry of the axes, the volume bound and the bond-moving inequality on all boxes give no bound of the fine defect by the coarse one, not even one below `1`. A proof of `Purer` has to use something that forbids several equal vacua. That is a real case and not a trick: for `SU(N)` with `N ≥ 5` Wilson's lattice is known from simulations (from memory, not checked here) to have a coupling where two phases weigh the same.

**What it is not.** It does not say that `Purer` is false for `SU(2)`. `vac m` is not a gauge theory. Two proved facts are left out of `Known`, and the example does not have the first: at each finite side the vacuum of the real lattice is simple (`RH.TransferOperator.transfer_hasRatio`), with a ratio that may tend to `1` as the side grows;
and the centre symmetry (`RH.OneBox.FluxThree`). Whether `Known` with these two is still not enough is not settled here.
Relatives: ym_gap's `BondMoving.D_sandwich_sharp`, where the slack of a two-sided bound is attained by a function that need not be a trace; here the example is a trace in every direction.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwoEnds

open RH.OneBox RH.WeakCoupling RH.SameTable RH.HurwitzGauge RH.TransferOperator

/-- **The facts about a lattice and its bond-moved step on boxes**: the first two for the fine one, the inequality between the two on every box. -/
structure Known (Zf Zc : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop where
  box : Box Zf
  extensive : Extensive Zf
  coarse_pos : ∀ t a b c, 0 < Zc t a b c
  moved : ∀ t a b c, 1 ≤ t → 1 ≤ a → 1 ≤ b → 1 ≤ c → Zf (2 * t) (2 * a) (2 * b) (2 * c) ≤ Zc t a b c

/-- **Wilson's `SU(2)` lattice and its Migdal–Kadanoff step have all of it**, at every `β ≥ 0`. -/
theorem known_wilson {β : ℝ} (hβ : 0 ≤ β) : Known (boxZ 2 β) (boxW (mkStep (wilson 2 hβ))) where
  box := box_boxZ 2 hβ
  extensive := extensive_boxZ 2 hβ
  coarse_pos := boxW_pos _
  moved t a b c ht ha hb hc := by
    have : NeZero t := ⟨by omega⟩
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    have : NeZero c := ⟨by omega⟩
    have : NeZero (2 * t) := ⟨by omega⟩
    have : NeZero (2 * a) := ⟨by omega⟩
    have : NeZero (2 * b) := ⟨by omega⟩
    have : NeZero (2 * c) := ⟨by omega⟩
    rw [← boxW_wilson hβ]
    exact big_le_small _ t a b c

/-- `m` equal vacua. -/
def vac (m : ℕ) (t a b c : ℕ) : ℝ := m * ((1 / m : ℝ) ^ (a * b * c)) ^ t

theorem vac_eq (m t a b c : ℕ) : vac m t a b c = m * (1 / m : ℝ) ^ (a * b * c * t) := by unfold vac; rw [← pow_mul]

theorem box_vac {m : ℕ} (hm : 1 ≤ m) : Box (vac m) where
  pos t a b c := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    unfold vac; positivity
  spec a b c := by
    refine ⟨Fin m, fun _ => (1 / m : ℝ) ^ (a * b * c), fun _ => by positivity, fun n _ => ?_⟩
    have h := hasSum_fintype fun _ : Fin m => ((1 / m : ℝ) ^ (a * b * c)) ^ n
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  swap₁ t a b c := by rw [vac_eq, vac_eq]; congr 2; ring
  swap₂ t a b c := by rw [vac_eq, vac_eq]; congr 2; ring
  swap₃ t a b c := by rw [vac_eq, vac_eq]; congr 2; ring

theorem extensive_vac {m : ℕ} (hm : 1 ≤ m) : Extensive (vac m) := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h0 : (0 : ℝ) < m := by linarith
  refine ⟨Real.log m, fun L hL => ?_⟩
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 4 := by have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
                                         positivity
  have e : Real.log (vac m L L L L) = Real.log m - (L : ℝ) ^ 4 * Real.log m := by
    rw [vac_eq, Real.log_mul h0.ne' (by positivity), Real.log_pow, one_div, Real.log_inv]
    push_cast; ring
  unfold site
  rw [e, le_div_iff₀ hL0]
  linarith [Real.log_nonneg h1]

/-- **Every box of `m` equal vacua has the defect `1 − 1/m`.** -/
theorem defect_vac {m : ℕ} (hm : 1 ≤ m) (L : ℕ) : 1 - vac m (2 * L) (2 * L) (2 * L) (2 * L) / vac m L (2 * L) (2 * L) (2 * L) ^ 2 = 1 - 1 / m := by
  have h0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hp : (0 : ℝ) < (1 / m : ℝ) ^ (2 * L * (2 * L) * (2 * L) * (2 * L)) := by positivity
  have e : vac m L (2 * L) (2 * L) (2 * L) ^ 2 = m ^ 2 * (1 / m : ℝ) ^ (2 * L * (2 * L) * (2 * L) * (2 * L)) := by
    rw [vac_eq, mul_pow, ← pow_mul]; congr 2; ring
  rw [e, vac_eq]
  field_simp

theorem not_small_vac {m : ℕ} (hm : 2 ≤ m) : ¬ Small (vac m) := by
  rintro ⟨L, -, h⟩
  rw [defect_vac (by omega)] at h
  have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have : (1 : ℝ) / m ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
  linarith

/-- **These facts are not enough to compare the two ends**: the coarse box can be perfectly pure and the fine one as far from pure as one likes. -/
theorem known_not_enough (m : ℕ) (hm : 1 ≤ m) : ∃ Zf Zc : ℕ → ℕ → ℕ → ℕ → ℝ, Known Zf Zc ∧ Box Zc ∧ Extensive Zc ∧
    (∀ L, 1 - Zc (2 * L) (2 * L) (2 * L) (2 * L) / Zc L (2 * L) (2 * L) (2 * L) ^ 2 = 0) ∧
    (∀ L, 1 - Zf (2 * L) (2 * L) (2 * L) (2 * L) / Zf L (2 * L) (2 * L) (2 * L) ^ 2 = 1 - 1 / m) ∧ (2 ≤ m → ¬ Small Zf) := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h0 : (0 : ℝ) < m := by linarith
  have one : ∀ t a b c, vac 1 t a b c = 1 := fun t a b c => by simp [vac]
  refine ⟨vac m, vac 1, ⟨box_vac hm, extensive_vac hm, fun t a b c => by rw [one]; norm_num, fun t a b c ht ha hb hc => ?_⟩, box_vac le_rfl, extensive_vac le_rfl,
    fun L => by rw [one, one]; norm_num, defect_vac hm, not_small_vac⟩
  rw [one, vac_eq]
  have hn : 1 ≤ 2 * a * (2 * b) * (2 * c) * (2 * t) := Nat.one_le_iff_ne_zero.2 (by positivity)
  calc (m : ℝ) * (1 / m) ^ (2 * a * (2 * b) * (2 * c) * (2 * t)) ≤ m * (1 / m) ^ 1 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (by rw [div_le_one h0]; exact h1) hn) h0.le
    _ = 1 := by field_simp

end RH.TwoEnds

end

#print axioms RH.TwoEnds.known_wilson
#print axioms RH.TwoEnds.known_not_enough
