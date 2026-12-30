import Mathlib
import Vendor.Whole.Dec30.LeechDesigns.Venkov
import Vendor.Whole.Dec24.PackingJoins.LeechKissing

/-!
# The 196560 minimal vectors of `Λ` as a finite set, and the shell `S_2`

Tom, 2026-12-30: "Leech designs and Δ²". The third of six modules (`IsoTheta`, `Venkov`, `MinShell`, `Count`, `Design`,
`Lehmer`), shared by `Count.lean` and `Design.lean`; the found-table is in `Lehmer.lean`.

`RH.LeechLattice` classifies the vectors `x ∈ √8 Λ ⊂ ℤ²⁴` with `x · x = 32` (`leechMin`) into three injective families:
`oddVec` (shape `(∓3, ±1²³)`, 98304), `fourVec` (shape `(±4², 0²²)`, 1104), `octVec` (shape `(±2⁸, 0¹⁶)` on an octad, 97152)
(`leechMin_cases`, `leechMin_ncard`). Here:

* `minF`, the union of the three images as a `Finset`; `coe_minF : ↑minF = leechMin`, and `minF_eq_leechShortest`: it is
  the tree's `RH.PackingJoins.leechShortest`, so `mem_minF`, `card_minF : |minF| = 196560` and `dot_le_of_mem_minF`
  (`x · y ≤ 16` for `x ≠ y`) are `mem_leechShortest`, `leechShortest_card` and `leechMin_dot_le` (`PackingJoins/LeechKissing.lean`);
* **`sum_minF`**: a sum over `minF` is the sum of the three family sums (disjoint images of injective maps; the two
  disjointness facts are the local steps of `leechMin_ncard`, which are not exported);
* **`shell_two_eq`**: the shell `S_2 = {v ∈ Λ : ‖v‖² = 4}` of `RH.ThetaEveryRank.shell` is `minF` under `x ↦ x/√8` (the set
  form appears inside `leech_shell_two` and `leechKissingCode_points` as a local step; this is the exported `Finset` form);
* `neg_mem_minF`.

**Used by name.** `RH.LeechLattice.leechMin`, `leechMin_cases`, `leechMin_ncard`, `oddVec_mem`, `fourVec_mem`,
`octVec_mem`, `oddVec_injective`, `fourVec_injective`, `octVec_injective`, `oddVec_zero_odd`, `fourVec_zero_even`,
`octVec_zero_even`, `fourVec_at`, `octVec_ne_four`, `mem_Λ_iff`, `norm_sq_leechVec`, `leechVec_injective`;
`RH.PackingJoins.leechShortest`, `mem_leechShortest`, `leechShortest_card`, `leechMin_dot_le`; `RH.ThetaEveryRank.mem_shell`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LeechDesigns

open RH.LeechLattice RH.ThetaEveryRank Finset

/-- The three families, as finite sets. Irreducible: unfolding `univ : Finset OctSign` makes `whnf` enumerate
`(Fin 12 → ZMod 2) × (Fin 24 → ZMod 2)`. -/
@[irreducible] def oddF : Finset (Fin 24 → ℤ) := univ.image oddVec

@[irreducible] def fourF : Finset (Fin 24 → ℤ) := univ.image fourVec

@[irreducible] def octF : Finset (Fin 24 → ℤ) := univ.image octVec

/-- The 196560 vectors `x ∈ √8 Λ` with `x · x = 32`. -/
@[irreducible] def minF : Finset (Fin 24 → ℤ) := (oddF ∪ fourF) ∪ octF

theorem mem_oddF {x : Fin 24 → ℤ} : x ∈ oddF ↔ ∃ p, oddVec p = x := by
  unfold oddF
  exact Finset.mem_image.trans (by simp only [Finset.mem_univ, true_and])

theorem mem_fourF {x : Fin 24 → ℤ} : x ∈ fourF ↔ ∃ p, fourVec p = x := by
  unfold fourF
  exact Finset.mem_image.trans (by simp only [Finset.mem_univ, true_and])

theorem mem_octF {x : Fin 24 → ℤ} : x ∈ octF ↔ ∃ p, octVec p = x := by
  unfold octF
  exact Finset.mem_image.trans (by simp only [Finset.mem_univ, true_and])

theorem sum_oddF {M : Type*} [AddCommMonoid M] (F : (Fin 24 → ℤ) → M) : ∑ x ∈ oddF, F x = ∑ p, F (oddVec p) := by
  unfold oddF
  exact Finset.sum_image oddVec_injective.injOn

theorem sum_fourF {M : Type*} [AddCommMonoid M] (F : (Fin 24 → ℤ) → M) : ∑ x ∈ fourF, F x = ∑ p, F (fourVec p) := by
  unfold fourF
  exact Finset.sum_image fourVec_injective.injOn

theorem sum_octF {M : Type*} [AddCommMonoid M] (F : (Fin 24 → ℤ) → M) : ∑ x ∈ octF, F x = ∑ p, F (octVec p) := by
  unfold octF
  exact Finset.sum_image octVec_injective.injOn

theorem coe_minF : (minF : Set (Fin 24 → ℤ)) = leechMin := by
  ext x
  rw [Finset.mem_coe, minF, Finset.mem_union, Finset.mem_union, mem_oddF, mem_fourF, mem_octF]
  constructor
  · rintro ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩)
    exacts [oddVec_mem p, fourVec_mem p, octVec_mem p]
  · intro hx
    rcases leechMin_cases hx with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-- `minF` is the tree's `Finset` of the shortest vectors, `RH.PackingJoins.leechShortest`. -/
theorem minF_eq_leechShortest : minF = RH.PackingJoins.leechShortest :=
  Finset.coe_injective (by rw [coe_minF, RH.PackingJoins.leechShortest, Set.Finite.coe_toFinset])

theorem mem_minF {x : Fin 24 → ℤ} : x ∈ minF ↔ x ∈ leechInt ∧ x ⬝ᵥ x = 32 := by
  rw [minF_eq_leechShortest]
  exact RH.PackingJoins.mem_leechShortest x

theorem card_minF : minF.card = 196560 := by
  rw [minF_eq_leechShortest]
  exact RH.PackingJoins.leechShortest_card

theorem disj_odd_four : Disjoint oddF fourF := by
  rw [Finset.disjoint_left]
  intro x hx hy
  rw [mem_oddF] at hx
  rw [mem_fourF] at hy
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, hq⟩ := hy
  exact oddVec_zero_odd p (hq ▸ fourVec_zero_even q)

theorem disj_oct : Disjoint (oddF ∪ fourF) octF := by
  rw [Finset.disjoint_left]
  intro x hx hy
  rw [mem_octF] at hy
  obtain ⟨q, hq⟩ := hy
  rw [Finset.mem_union, mem_oddF, mem_fourF] at hx
  rcases hx with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · exact oddVec_zero_odd p (hq ▸ octVec_zero_even q)
  · have h4 := fourVec_at p
    have h5 := octVec_ne_four q p.1.1
    rw [hq] at h5
    rcases h4 with h | h
    · exact h5.1 h
    · exact h5.2 h

/-- **A sum over the 196560 minimal vectors is the sum over the three families.** -/
theorem sum_minF {M : Type*} [AddCommMonoid M] (F : (Fin 24 → ℤ) → M) :
    ∑ x ∈ minF, F x = (∑ p, F (oddVec p)) + (∑ p, F (fourVec p)) + ∑ p, F (octVec p) := by
  rw [minF, Finset.sum_union disj_oct, Finset.sum_union disj_odd_four, sum_oddF, sum_fourF, sum_octF]

/-- **The shell `S_2 = {v ∈ Λ : ‖v‖² = 4}` is `minF / √8`.** -/
theorem shell_two_eq : shell Λ 2 = minF.image leechVec := by
  ext v
  rw [mem_shell, Finset.mem_image]
  constructor
  · rintro ⟨hv, h4⟩
    obtain ⟨x, hx, rfl⟩ := (mem_Λ_iff v).1 hv
    refine ⟨x, mem_minF.2 ⟨hx, ?_⟩, rfl⟩
    rw [norm_sq_leechVec] at h4
    have : ((x ⬝ᵥ x : ℤ) : ℝ) = 32 := by push_cast at h4 ⊢; linarith
    exact_mod_cast this
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hxL, h32⟩ := mem_minF.1 hx
    refine ⟨(mem_Λ_iff _).2 ⟨x, hxL, rfl⟩, ?_⟩
    rw [norm_sq_leechVec, h32]
    norm_num

theorem sum_shell_two {M : Type*} [AddCommMonoid M] (F : EuclideanSpace ℝ (Fin 24) → M) :
    ∑ v ∈ shell Λ 2, F v = ∑ x ∈ minF, F (leechVec x) := by
  rw [shell_two_eq, Finset.sum_image leechVec_injective.injOn]

theorem neg_mem_minF {x : Fin 24 → ℤ} (hx : x ∈ minF) : -x ∈ minF := by
  obtain ⟨hxL, h32⟩ := mem_minF.1 hx
  exact mem_minF.2 ⟨neg_mem hxL, by rw [neg_dotProduct, dotProduct_neg, neg_neg, h32]⟩

/-- **Two distinct minimal vectors have `x · y ≤ 16`**: the tree's `RH.PackingJoins.leechMin_dot_le`. -/
theorem dot_le_of_mem_minF {x y : Fin 24 → ℤ} (hx : x ∈ minF) (hy : y ∈ minF) (hxy : x ≠ y) : x ⬝ᵥ y ≤ 16 :=
  RH.PackingJoins.leechMin_dot_le (mem_minF.1 hx) (mem_minF.1 hy) hxy

end RH.LeechDesigns
