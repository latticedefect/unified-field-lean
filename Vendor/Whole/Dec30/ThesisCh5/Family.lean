import Vendor.Whole.Dec30.ThesisCh5.Hop
import Vendor.Whole.Dec30.OpenEnd.WindingFamily
import Vendor.Nov17.LatticeClasses

/-!
# Chapter 5 for every Ramanujan half-step family, and at level 167 as one instance

Tom, 2026-12-30: "see what we need and see how it builds in the tree more elegantly", "that looks like stale lean that could be
integrated in the more recent work".

The tree's framework for the networks of chapter 5 is `YangMills.HalfStepFamily`:
* classes with `q + 1` half-steps each (Ward);
* counts symmetric for the masses (Eichler);
* `F.Ramanujan`, the quadratic-form bound on functions orthogonal to the constants.

Level 167 is the family `level167_two` (count `B₂(167)`, masses `6/w`), Ramanujan by the kernel-checked certificate. At every
prime level `RH.FltInputs.ramanujan_every_level` gives a Ramanujan family (`EveryLevel.lean`). Join 536's `eigen_sq_le` turns
`F.Ramanujan` into `λ² ≤ 4q` for every mode other than the vacuum. So chapter 5's statements about the hopping hold once, for
every family, with no certificate per level.

**Used by name.** `RH.OpenEnd.WindingFamily.eigen_sq_le` (join 536); `YangMills.level167_two_ramanujan_vendored` (the
certificate at `(167, 2)`); join 533's `photon_first`, `hop_le`.

**What is proved here.**
* **`family_band`**: every mode of a Ramanujan family other than the vacuum has `|λ| ≤ 2√q`.
* **`photon_first_family`**: at the photon's Hagedorn hopping `1/(q + 1)` such a mode keeps the Hessian
  `1 − λ/(q + 1) ≥ (√q − 1)²/(q + 1) > 0`.
* **`family_never_condenses`**: at every real horizon variable `t`, `1 − λ·hop(q, t) ≥ 0`. The mode never condenses at a real
  hopping beyond the edge, so it has no real horizon past `T_min`.
* **`photon_first_167`**: the instance at level 167, `(√2 − 1)²/3 ≤ 1 − λ/3`.

**What it teaches.** The photon-first statement of chapter 5 is not a fact about 167. It is a fact about every lattice family
with Ward's `q + 1` and Eichler's balance once Ramanujan holds, and Ramanujan holds at every prime level. Level 167 is one
instance, and its certificate is no longer needed for this statement.

**Triviality check.** `family_band` is `eigen_sq_le` with a square root. The other two are join 533's `photon_first` and
`hop_le` applied to it. The content is the composition: a theorem stated for one level, proved for all.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh5

open YangMills RH.OpenEnd

variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **Every mode of a Ramanujan family other than the vacuum is in the band** `|λ| ≤ 2√q`. -/
theorem family_band (hR : F.Ramanujan) {u : ι → ℝ} {lam : ℝ} (hne : u ≠ 0)
    (he : ∀ i, WindingFamily.hop F u i = lam * u i) (hl : lam ≠ (F.q : ℝ) + 1) : |lam| ≤ 2 * √(F.q : ℝ) := by
  have h := WindingFamily.eigen_sq_le F hR hne he hl
  have hq : (0 : ℝ) ≤ F.q := Nat.cast_nonneg _
  have h4 : √(4 * (F.q : ℝ)) = 2 * √(F.q : ℝ) := by
    rw [Real.sqrt_mul' 4 hq, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← h4]
  exact Real.abs_le_sqrt h

/-- **The photon condenses first, in every Ramanujan family**: at the hopping `1/(q + 1)` every other mode keeps the margin
`(√q − 1)²/(q + 1)`. -/
theorem photon_first_family (hR : F.Ramanujan) (hq : 1 < F.q) {u : ι → ℝ} {lam : ℝ} (hne : u ≠ 0)
    (he : ∀ i, WindingFamily.hop F u i = lam * u i) (hl : lam ≠ (F.q : ℝ) + 1) :
    (√(F.q : ℝ) - 1) ^ 2 / ((F.q : ℝ) + 1) ≤ 1 - lam / ((F.q : ℝ) + 1) ∧ 0 < (√(F.q : ℝ) - 1) ^ 2 / ((F.q : ℝ) + 1) :=
  photon_first (by exact_mod_cast hq) (family_band F hR hne he hl)

/-- **No mode other than the vacuum condenses at a real hopping**: `1 − λ·hop(q, t) ≥ 0` for every real `t`. -/
theorem family_never_condenses (hR : F.Ramanujan) (hq : 0 < F.q) {u : ι → ℝ} {lam : ℝ} (hne : u ≠ 0)
    (he : ∀ i, WindingFamily.hop F u i = lam * u i) (hl : lam ≠ (F.q : ℝ) + 1) (t : ℝ) :
    0 ≤ 1 - lam * hop (F.q : ℝ) t := by
  have hb := family_band F hR hne he hl
  have hq' : (0 : ℝ) < F.q := by exact_mod_cast hq
  have hh := hop_le hq' t
  have hs : 0 < √(F.q : ℝ) := Real.sqrt_pos.2 hq'
  have h1 : |lam * hop (F.q : ℝ) t| ≤ 1 := by
    rw [abs_mul]
    calc |lam| * |hop (F.q : ℝ) t| ≤ (2 * √(F.q : ℝ)) * (1 / (2 * √(F.q : ℝ))) :=
          mul_le_mul hb hh (abs_nonneg _) (by positivity)
      _ = 1 := by field_simp
  linarith [le_abs_self (lam * hop (F.q : ℝ) t)]

/-- **At level 167**: every mode of `B₂(167)` other than the photon keeps `1 − λ/3 ≥ (√2 − 1)²/3` at the photon's point. -/
theorem photon_first_167 {u : Fin 15 → ℝ} {lam : ℝ} (hne : u ≠ 0)
    (he : ∀ i, WindingFamily.hop level167_two u i = lam * u i) (hl : lam ≠ 3) :
    (√2 - 1) ^ 2 / 3 ≤ 1 - lam / 3 ∧ 0 < (√2 - 1) ^ 2 / 3 := by
  have hq2 : ((level167_two.q : ℕ) : ℝ) = 2 := by norm_num [level167_two]
  have hl' : lam ≠ ((level167_two.q : ℕ) : ℝ) + 1 := by rw [hq2]; norm_num; exact hl
  have h := photon_first_family level167_two level167_two_ramanujan_vendored (by norm_num [level167_two]) hne he hl'
  rw [hq2, show (2 : ℝ) + 1 = 3 by norm_num] at h
  exact h

end RH.ThesisCh5
