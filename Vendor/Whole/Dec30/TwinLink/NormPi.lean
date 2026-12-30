import Vendor.Whole.Dec30.TwinLink.OneChain

/-!
# The icosians over a prime above 11: exactly `120 · (11 + 1)`, the vacuum's count

Tom, 2026-12-30: "Count norm-π icosians", "Prove every icosian of norm 3 + 2φ is a step times a unit: exactly 120 · 12, closing ym_gap's open
count".

11 splits in `ℤ[φ]` into `3 + 2φ` and `5 − 2φ`. Shell 55 counted the icosians of squared length 11 (`RH.SeedShell.norm_eleven_ncard`,
`120 · 12 · 12`). Here are the icosians over each prime alone.

**What was there**, used by name: `RH.SeedShell.factor_A`, `factor_B` (a step divides on the left an icosian whose squared length the prime
divides), `unit_of_norm_one`, `dies_A`, `dies_B`, the kernel's `apart_A`, `apart_B` (two steps of one kind stay apart), `normA`, `normB`,
`normSq_R`, `gold_injective`, `step_mem`, `unit_mem`, `star_mem`, `phi_smul_mem`, `phi_inv_smul_mem`, `RH.Connect.H4Fold.icosianRing_mul_mem`,
`GoldenIcosian.R_injective_phi_vendored`, `units_normSq_one_vendored`, `fifths_twelve`; and `.lake/ym_gap/YMGap/IcosianOperators.lean`, whose
`halfStepsEleven` are `120 · 12 = 1440` icosians of reduced norm `3 + φ`, all different (`halfSteps_norm`, `halfSteps_count`,
`halfSteps_nodup`), and which leaves open that they are all of them.

* **`norm_pentagon_prime`**, **`norm_pentagon_ncard`**: every icosian of squared length `3 + 2φ` is `(2 + ζ) u` for exactly one pentagon step
  and one unit: there are `120 · (11 + 1)`.
* **`norm_pentagram_prime`**, **`norm_pentagram_ncard`**: every icosian of squared length `5 − 2φ` is `(2 + ζ²) u` for exactly one pentagram
  step and one unit: `120 · (11 + 1)`.
* **`norm_three_add_phi`**, **`norm_three_add_phi_ncard`**: `3 + φ = φ² (5 − 2φ)`, so the icosians of squared length `3 + φ` are `φ` times
  those of `5 − 2φ`: there are `120 · (11 + 1) = 1440`. ym_gap's `halfStepsEleven` are 1440 different icosians of that norm, so they are all
  of them: its open count is closed.
* `vacuum_counts_icosians`: over each prime above 11 the count is 120 times free light's value at 11, `11⁰ + 11¹`.

**What it teaches.** `12 = N π + 1` is not a property of a list: it is the number of icosians of norm `π` up to units, the degree of the Hecke
operator at `π` on the icosians (class number one), and the vacuum's eigenvalue there. The twin link's middle `K = 12` at `(11, 13)` is that
degree. Shell 55's `120 · 144` is the product over the two primes above 11, and each factor is `N π + 1`.

**Triviality check.** The proofs are the shell-55 argument with one step instead of two; what is new is that the count at one prime is
complete. The join to ym_gap is across two environments: its icosians are doubled `Ico` and ours `Q8` halves, the same 120 units
(`IcosianOperators.units_eq`: `H4Fold.units600`); that its list sits inside our set is read off its `halfSteps_norm`, not compiled here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real GoldenIcosian RH.SeedShell RH.Connect.H4Fold
open scoped goldenRatio

/-- A step and a unit: `s u`. -/
def stepPoint (x : Q8 × Q8) : Quaternion ℝ := R φ x.1 * R φ x.2

/-- The `12 · 120` pairs of a pentagon step and a unit. -/
def pairsA : Finset (Q8 × Q8) := stepA.toFinset ×ˢ units.toFinset

/-- The `12 · 120` pairs of a pentagram step and a unit. -/
def pairsB : Finset (Q8 × Q8) := stepB.toFinset ×ˢ units.toFinset

theorem pairsA_card : pairsA.card = 120 * (11 + 1) := by
  rw [pairsA, Finset.card_product, List.toFinset_card_of_nodup fifths_twelve.2.2.1,
    List.toFinset_card_of_nodup units_nodup_vendored, units_length_vendored, stepA, List.length_map, fifths_twelve.1]

theorem pairsB_card : pairsB.card = 120 * (11 + 1) := by
  rw [pairsB, Finset.card_product, List.toFinset_card_of_nodup fifths_twelve.2.2.2,
    List.toFinset_card_of_nodup units_nodup_vendored, units_length_vendored, stepB, List.length_map, fifths_twelve.1]

theorem mem_pairsA (x : Q8 × Q8) : x ∈ pairsA ↔ x.1 ∈ stepA ∧ x.2 ∈ units := by simp [pairsA, Finset.mem_product]

theorem mem_pairsB (x : Q8 × Q8) : x ∈ pairsB ↔ x.1 ∈ stepB ∧ x.2 ∈ units := by simp [pairsB, Finset.mem_product]

theorem threeTwo_ne : (3 + 2 * φ) ≠ 0 := by have := goldenRatio_pos; positivity

theorem rd_eight_twenty : rd 8 (20, -8) = 0 := by
  rw [show ((20, -8) : Z2) = (10, -4) + (10, -4) from rfl, rd_add, rd_twelve.2.1, add_zero]

/-! ### Every icosian over a prime is a step times a unit -/

/-- **Every icosian of squared length `3 + 2φ` is a pentagon step times a unit.** -/
theorem norm_pentagon_prime :
    {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 3 + 2 * φ} = stepPoint '' (pairsA : Set (Q8 × Q8)) := by
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    obtain ⟨v, rfl⟩ := (RH.SeedShell.mem_iff x).1 hx
    have n1 : (foldZ (toSRE v)).half.nrdRaw = (12, 8) :=
      gold_injective (by rw [normSq_R] at hn; simp only [gold] at hn ⊢; push_cast; linarith)
    obtain ⟨a, ha, w, hw, e1⟩ := factor_A hx (by rw [n1]; exact rd_twelve.1)
    have hw1 : Quaternion.normSq (R φ w) = 1 := by
      rw [e1, map_mul, normA ha] at hn
      exact mul_left_cancel₀ threeTwo_ne (by rw [hn, mul_one])
    obtain ⟨u, hu, e2⟩ := unit_of_norm_one hw hw1
    refine ⟨(a, u), (mem_pairsA _).2 ⟨ha, hu⟩, ?_⟩
    show R φ a * R φ u = _
    rw [e1, e2]
  · rintro ⟨⟨a, u⟩, h, rfl⟩
    obtain ⟨ha, hu⟩ := (mem_pairsA _).1 h
    refine ⟨icosianRing_mul_mem (step_mem.1 a ha) (unit_mem hu), ?_⟩
    show Quaternion.normSq (R φ a * R φ u) = 3 + 2 * φ
    rw [map_mul, normA ha, units_normSq_one_vendored φ goldenRatio_sq u hu, mul_one]

/-- **Every icosian of squared length `5 − 2φ` is a pentagram step times a unit.** -/
theorem norm_pentagram_prime :
    {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 5 - 2 * φ} = stepPoint '' (pairsB : Set (Q8 × Q8)) := by
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    obtain ⟨v, rfl⟩ := (RH.SeedShell.mem_iff x).1 hx
    have n1 : (foldZ (toSRE v)).half.nrdRaw = (20, -8) :=
      gold_injective (by rw [normSq_R] at hn; simp only [gold] at hn ⊢; push_cast; linarith)
    obtain ⟨b, hb, w, hw, e1⟩ := factor_B hx (by rw [n1]; exact rd_eight_twenty)
    have hw1 : Quaternion.normSq (R φ w) = 1 := by
      rw [e1, map_mul, normB hb] at hn
      exact mul_left_cancel₀ fiveSub_ne (by rw [hn, mul_one])
    obtain ⟨u, hu, e2⟩ := unit_of_norm_one hw hw1
    refine ⟨(b, u), (mem_pairsB _).2 ⟨hb, hu⟩, ?_⟩
    show R φ b * R φ u = _
    rw [e1, e2]
  · rintro ⟨⟨b, u⟩, h, rfl⟩
    obtain ⟨hb, hu⟩ := (mem_pairsB _).1 h
    refine ⟨icosianRing_mul_mem (step_mem.2 b hb) (unit_mem hu), ?_⟩
    show Quaternion.normSq (R φ b * R φ u) = 5 - 2 * φ
    rw [map_mul, normB hb, units_normSq_one_vendored φ goldenRatio_sq u hu, mul_one]

/-! ### Exactly one step and one unit -/

/-- `x u = y u'` with units `u, u'` gives `x = y (u' ū)`. -/
theorem cancel_unit {u u' : Q8} (hu : u ∈ units) {x y : Quaternion ℝ} (h : x * R φ u = y * R φ u') :
    x = y * (R φ u' * star (R φ u)) := by
  have hU : R φ u * star (R φ u) = 1 := by
    rw [Quaternion.self_mul_star, units_normSq_one_vendored φ goldenRatio_sq u hu, Quaternion.coe_one]
  rw [← mul_assoc, ← h, mul_assoc, hU, mul_one]

theorem stepB_nonempty : ∃ b, b ∈ stepB :=
  List.exists_mem_of_length_pos (by rw [stepB, List.length_map, fifths_twelve.1]; norm_num)

theorem pairsA_injOn : Set.InjOn stepPoint (pairsA : Set (Q8 × Q8)) := by
  rintro ⟨a, u⟩ h ⟨a', u'⟩ h' he
  obtain ⟨ha, hu⟩ := (mem_pairsA _).1 h
  obtain ⟨ha', hu'⟩ := (mem_pairsA _).1 h'
  change R φ a * R φ u = R φ a' * R φ u' at he
  have hm : R φ u' * star (R φ u) ∈ icosianRing := icosianRing_mul_mem (unit_mem hu') (star_mem (unit_mem hu))
  have e := cancel_unit hu he
  obtain ⟨b, hb⟩ := stepB_nonempty
  have hA : a = a' := by
    refine apart_A a ha a' ha' b hb (dies_A ha' (icosianRing_mul_mem hm (step_mem.2 b hb)) ?_)
    rw [e, mul_assoc]
  subst hA
  have ha0 : R φ a ≠ 0 := ne_zero_of_normSq (normA ha) threeTwo_ne
  exact Prod.ext rfl (R_injective_phi_vendored (mul_left_cancel₀ ha0 he))

theorem pairsB_injOn : Set.InjOn stepPoint (pairsB : Set (Q8 × Q8)) := by
  rintro ⟨b, u⟩ h ⟨b', u'⟩ h' he
  obtain ⟨hb, hu⟩ := (mem_pairsB _).1 h
  obtain ⟨hb', hu'⟩ := (mem_pairsB _).1 h'
  change R φ b * R φ u = R φ b' * R φ u' at he
  have hm : R φ u' * star (R φ u) ∈ icosianRing := icosianRing_mul_mem (unit_mem hu') (star_mem (unit_mem hu))
  have hB : b = b' := apart_B b hb b' hb' (dies_B hb' hm (cancel_unit hu he))
  subst hB
  have hb0 : R φ b ≠ 0 := ne_zero_of_normSq (normB hb) fiveSub_ne
  exact Prod.ext rfl (R_injective_phi_vendored (mul_left_cancel₀ hb0 he))

/-! ### The counts -/

/-- **There are `120 · (11 + 1)` icosians of squared length `3 + 2φ`.** -/
theorem norm_pentagon_ncard :
    {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 3 + 2 * φ}.ncard = 120 * (11 + 1) := by
  rw [norm_pentagon_prime, pairsA_injOn.ncard_image, Set.ncard_coe_finset, pairsA_card]

/-- **There are `120 · (11 + 1)` icosians of squared length `5 − 2φ`.** -/
theorem norm_pentagram_ncard :
    {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 5 - 2 * φ}.ncard = 120 * (11 + 1) := by
  rw [norm_pentagram_prime, pairsB_injOn.ncard_image, Set.ncard_coe_finset, pairsB_card]

/-- `3 + φ = φ² (5 − 2φ)`: ym_gap's prime is the pentagram prime times a unit square. -/
theorem three_add_phi : 3 + φ = φ ^ 2 * (5 - 2 * φ) := by
  linear_combination (2 * φ - 3) * goldenRatio_sq

/-- The icosians of squared length `3 + φ` are `φ` times those of `5 − 2φ`. -/
theorem norm_three_add_phi :
    {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 3 + φ} =
      (fun y => φ • y) '' {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 5 - 2 * φ} := by
  have hφ := goldenRatio_ne_zero
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    refine ⟨φ⁻¹ • x, ⟨phi_inv_smul_mem hx, ?_⟩, by show φ • φ⁻¹ • x = x; rw [smul_smul, mul_inv_cancel₀ hφ, one_smul]⟩
    rw [Quaternion.normSq_smul, hn, three_add_phi, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hφ, one_pow, one_mul]
  · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
    exact ⟨phi_smul_mem hy, by rw [Quaternion.normSq_smul, hn, three_add_phi]⟩

/-- **There are `120 · (11 + 1) = 1440` icosians of squared length `3 + φ`**: ym_gap's 1440 `halfStepsEleven` are all of them. -/
theorem norm_three_add_phi_ncard :
    {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 3 + φ}.ncard = 120 * (11 + 1) ∧ 120 * (11 + 1) = 1440 := by
  refine ⟨?_, by norm_num⟩
  rw [norm_three_add_phi, Set.ncard_image_of_injective _ (smul_right_injective (Quaternion ℝ) goldenRatio_ne_zero),
    norm_pentagram_ncard]

/-- **The vacuum counts the icosians over each prime above 11**: `120` times free light's value at 11, at `3 + 2φ`, at `5 − 2φ` and at `3 + φ`;
the two primes' counts multiply to shell 55's. -/
theorem vacuum_counts_icosians :
    ({x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 3 + 2 * φ}.ncard : ℝ) = 120 * ((11 : ℝ) ^ (0 : ℝ) + (11 : ℝ) ^ (1 - 0 : ℝ)) ∧
    ({x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 5 - 2 * φ}.ncard : ℝ) = 120 * ((11 : ℝ) ^ (0 : ℝ) + (11 : ℝ) ^ (1 - 0 : ℝ)) ∧
    ({x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 3 + φ}.ncard : ℝ) = 120 * ((11 : ℝ) ^ (0 : ℝ) + (11 : ℝ) ^ (1 - 0 : ℝ)) ∧
    {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 11}.ncard =
      120 * ((11 + 1) * (11 + 1)) := by
  have hv : (11 : ℝ) ^ (0 : ℝ) + (11 : ℝ) ^ (1 - 0 : ℝ) = 12 := by
    have := middle_is_vacuum (p := 11) (by norm_num); push_cast at this; linarith
  rw [hv, norm_pentagon_ncard, norm_pentagram_ncard, norm_three_add_phi_ncard.1, norm_eleven_ncard]
  norm_num

end RH.TwinLink
