import Vendor.Whole.Dec30.IcosianPrimes.InertCount

/-!
# `120 (N π + 1)` icosians of reduced norm `π`, at every prime `π` of `ℤ[φ]`

Tom, 2026-12-30: "Every prime of ℤ[φ]", "Aim at 120 (N π + 1) for every prime π of ℤ[φ], starting from the two over 11".

The primes of `ℤ[φ]` are of three kinds: above a split `p ≡ ±1 (mod 5)` (two of norm `p`), the inert `ℓ ≡ ±2 (mod 5)` (norm `ℓ²`; the
prime 2 among them, norm 4), and the ramified `2 + φ = φ√5` (norm 5). Each count is `120 (N π + 1)`, and it does not depend on which
totally positive generator is taken, because every totally positive unit is a square, `φ^{2k}`.

**What was there**, used by name: the split primes, `RH.GoldenLadder.card_T` (`120 (p + 1)` for every generator of a prime above a
split `p`, `PrimeCount.lean`); the inert odd primes, `count_inert` (`120 (ℓ² + 1)`, `InertCount.lean`, this folder); the second shell of
`E₈`, `RH.Connect.H4Fold.second_shell` (the `2160` vectors of norm 4 split by reduced norm as `120 · (1, 5, 6, 5, 1)` at
`2 − φ, 2, 2 + φ, 2φ², φ⁴`), which already holds the counts at the inert 2 (`600`) and at the ramified prime (`720`); the fold
`foldHom_injective`, `nrd_fst_fold`, `normSq_R`, `mem_iff`; the scalar units `zpow_smul_mem`, `sq_zpow_phi`.

* `count_shell2`: the icosians of reduced norm `ν_k` are `120 · (1, 5, 6, 5, 1)_k`, read from `second_shell` through the fold.
* **`count_two`**: `600 = 120 (4 + 1)` icosians of reduced norm 2. **`count_ramified`**: `720 = 120 (5 + 1)` of reduced norm `2 + φ`.
* `count_scale`: the count at `φ^{2k} c` is the count at `c`: any totally positive generator gives the same number.
* `ncard_eq_Tn`: the count over the real quaternions is the count of `Tn`.
* **`every_prime`**: `120 (N π + 1)` at every prime `π`: `120 (p + 1)` at each prime above a split `p`, `120 (ℓ² + 1)` at each inert odd
  `ℓ`, `120 (4 + 1)` at 2, `120 (5 + 1)` at `2 + φ`, each for every totally positive generator.

**What it teaches.** The number of icosians over a prime `π` is the number of points of the projective line over its residue field,
times the 120 units: `N π + 1` right ideals of norm `π`, each principal, because the icosian ring has one class (Euclid, from `E₈`'s
covering radius). This is the Hecke operator at `π` on the one-point class set: its degree is `N π + 1`, the vacuum's eigenvalue, free
light's `p + 1` at every prime of `ℚ(√5)` at once. The twin link's `12` at `(11, 13)` is the case `N π = 11`.

**Triviality check.** `count_two` and `count_ramified` are `second_shell` read through the fold; `every_prime` assembles `card_T`,
`count_inert` and them with the unit scaling. The new mathematics is in `InertCount.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.IcosianPrimes

open GoldenIcosian RH.Connect.H4Fold RH.SeedShell RH.GoldenLadder Real CartanMatrix

local notation "φ" => goldenRatio
local notation "ψ" => goldenConj

/-! ### The second shell of `E₈`, read as icosians -/

/-- **The icosians of reduced norm `ν_k`** (`2 − φ, 2, 2 + φ, 2φ², φ⁴`) number `120 · (1, 5, 6, 5, 1)_k`. -/
theorem count_shell2 (k : Fin 5) :
    {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = gold (shell2Nu k) / 4}.ncard = 120 * ![1, 5, 6, 5, 1] k := by
  set S := {v : Fin 8 → ℤ | RH.DLadder.Qi v = 4 ∧ (foldZ (toSRE v)).half.nrdRaw = shell2Nu k}
  have hS := (second_shell).2.2.1 k
  have hinj : Function.Injective (fun v : Fin 8 → ℤ => R φ (foldZ (toSRE v)).half) := foldHom_injective
  have e : {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = gold (shell2Nu k) / 4} =
      (fun v : Fin 8 → ℤ => R φ (foldZ (toSRE v)).half) '' S := by
    ext x
    constructor
    · rintro ⟨hx, hn⟩
      obtain ⟨v, rfl⟩ := (RH.SeedShell.mem_iff x).1 hx
      have hraw : (foldZ (toSRE v)).half.nrdRaw = shell2Nu k := by
        apply gold_injective
        rw [normSq_R] at hn; linarith
      refine ⟨v, ⟨?_, hraw⟩, rfl⟩
      have h1 := nrd_fst_fold v
      rw [hraw] at h1
      fin_cases k <;> simp [shell2Nu] at h1 <;> omega
    · rintro ⟨v, ⟨-, hraw⟩, rfl⟩
      exact ⟨(RH.SeedShell.mem_iff _).2 ⟨v, rfl⟩, by rw [normSq_R, hraw]⟩
  rw [e, Set.ncard_image_of_injective _ hinj, hS]

/-- **`600 = 120 (4 + 1)` icosians of reduced norm 2**, the inert prime 2 (norm 4). -/
theorem count_two : {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 2}.ncard = 120 * (4 + 1) := by
  have h := count_shell2 1
  have e : gold (shell2Nu 1) / 4 = 2 := by simp [shell2Nu, gold]; norm_num
  rw [e] at h; rw [h]; rfl

/-- **`720 = 120 (5 + 1)` icosians of reduced norm `2 + φ`**, the ramified prime `φ√5` (norm 5). -/
theorem count_ramified : {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = 2 + φ}.ncard = 120 * (5 + 1) := by
  have h := count_shell2 2
  have e : gold (shell2Nu 2) / 4 = 2 + φ := by simp [shell2Nu, gold]; ring
  rw [e] at h; rw [h]; rfl

/-! ### Any totally positive generator -/

/-- **The count at `φ^{2k} c` is the count at `c`.** -/
theorem count_scale (k : ℤ) (c : ℝ) :
    {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = (φ ^ 2) ^ k * c}.ncard =
      {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = c}.ncard := by
  have hφk : φ ^ k ≠ 0 := zpow_ne_zero _ goldenRatio_ne_zero
  have hmem : ∀ (m : ℤ) {y : Quaternion ℝ}, y ∈ icosianRing → (φ ^ m) • y ∈ icosianRing := fun m y hy => by
    have := icosianRing_mul_mem (zpow_smul_mem m) hy
    rwa [smul_mul_assoc, one_mul] at this
  have e : {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = (φ ^ 2) ^ k * c} =
      (fun y => (φ ^ k) • y) '' {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = c} := by
    ext x
    constructor
    · rintro ⟨hx, hn⟩
      refine ⟨(φ ^ (-k)) • x, ⟨hmem (-k) hx, ?_⟩, ?_⟩
      · rw [Quaternion.normSq_smul, hn, sq_zpow_phi, ← mul_assoc, ← zpow_add₀ (pow_ne_zero 2 goldenRatio_ne_zero),
          neg_add_cancel, zpow_zero, one_mul]
      · show (φ ^ k) • (φ ^ (-k)) • x = x
        rw [smul_smul, ← zpow_add₀ goldenRatio_ne_zero, add_neg_cancel, zpow_zero, one_smul]
    · rintro ⟨y, ⟨hy, hn⟩, rfl⟩
      exact ⟨hmem k hy, by rw [Quaternion.normSq_smul, hn, sq_zpow_phi]⟩
  rw [e, Set.ncard_image_of_injective _ (smul_right_injective (Quaternion ℝ) hφk)]

/-- The count over the real quaternions is the count of `Tn`. -/
theorem ncard_eq_Tn (z : Z2) :
    {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = gold z}.ncard = (Tn z).card := by
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext t
  simp only [Set.mem_image, Finset.mem_coe, mem_Tn, Set.mem_setOf_eq]
  constructor
  · rintro ⟨ht, hn⟩
    exact ⟨⟨t, ht⟩, gold_injective (by rw [gold_nrdZ]; exact hn), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨mem_ring x, by rw [← gold_nrdZ, hx]⟩

/-! ### Every prime -/

/-- **`120 (N π + 1)` icosians of reduced norm `π`, at every prime `π` of `ℤ[φ]`, for every totally positive generator.**
Above a split `p ≡ ±1 (mod 5)`: each generator `q` (`N q = p`), `120 (p + 1)`. At an inert `ℓ ≡ ±2 (mod 5)`, `ℓ ≠ 2`: `120 (ℓ² + 1)`. At
the inert 2 (norm 4): `120 (4 + 1)`. At the ramified `2 + φ` (norm 5): `120 (5 + 1)`. Each times any `φ^{2k}`. -/
theorem every_prime :
    (∀ (p : ℕ) [Fact p.Prime] (P : GPrime p), p ≠ 2 → p ≠ 5 → ∀ k : ℤ,
      {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = (φ ^ 2) ^ k * gold P.q}.ncard = 120 * (p + 1)) ∧
    (∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → (l % 5 = 2 ∨ l % 5 = 3) → ∀ k : ℤ,
      {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = (φ ^ 2) ^ k * l}.ncard = 120 * (l ^ 2 + 1)) ∧
    (∀ k : ℤ, {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = (φ ^ 2) ^ k * 2}.ncard = 120 * (4 + 1)) ∧
    (∀ k : ℤ, {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = (φ ^ 2) ^ k * (2 + φ)}.ncard = 120 * (5 + 1)) := by
  refine ⟨fun p _ P hp2 hp5 k => ?_, fun l _ h2 h5 k => ?_, fun k => ?_, fun k => ?_⟩
  · rw [count_scale, ncard_eq_Tn, card_T P hp2 hp5]
  · rw [count_scale, inert_count l h2 h5]
  · rw [count_scale, count_two]
  · rw [count_scale, count_ramified]

end RH.IcosianPrimes
