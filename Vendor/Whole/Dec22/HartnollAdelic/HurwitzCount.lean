import Vendor.Nov02.DLadderFour
import Vendor.Whole.Dec22.QuaternionRung.Hurwitz

/-!
# The Hurwitz quaternions of each norm, on the quaternionic rung

The tree has the Hurwitz order twice: `RH.DLadder.Four.Hur ⊆ ℍ[ℚ]` (the `ℤ`-span of `1, i, j, ω`), with Jacobi's count of its
elements of each norm, and `RH.QuaternionRung.hurwitz ⊆ ℍ[ℝ]`, on which the Hecke operator of the modular group on `ℍ⁵`
is built (`hurwitz_hecke`).

* `hur_eq_hurwitzQ`: the two rational orders are the same subring.
* `ncard_norm`: the elements of `hurwitz` of norm `k` are as many as `RH.DLadder.Four.S k`.
* `ncard_norm_one`: `24` units.
* `ncard_norm_prime`: `24 (p + 1)` of norm `p`, for an odd prime `p`, which is `p + 1` for each unit
  (`ncard_norm_prime_units`). These are Hartnoll–Yang's `p + 1` Hurwitz primes of norm `p` (arXiv:2612.30019 Thm 2.1).
* `ncard_norm_prime_pow`: `24 (1 + p + ⋯ + p^k)` of norm `p^k`.

Why it is here: the number of norm-`p` Hurwitz quaternions per unit is the first input of the count of the cosets
`Γ \ Hk(p)` of `RH.QuaternionRung` (the degree of the Hecke operator on `ℍ⁵`).
-/

set_option autoImplicit false

namespace RH.QuaternionRung

open Quaternion DesertOctavian.V172
open scoped Quaternion

/-- **The two rational Hurwitz orders agree**: `Hur`, spanned by `1, i, j, ω`, is `hurwitzQ`, the image of `hurwitzEmbed`. -/
theorem hur_eq_hurwitzQ : RH.DLadder.Four.Hur = hurwitzQ := by
  ext q
  constructor
  · rintro ⟨m, n, r, s, rfl⟩
    refine ⟨![m, n, r, s], ?_⟩
    ext <;> simp [hurwitzEmbed, RH.DLadder.Four.hq]
  · rintro ⟨c, rfl⟩
    refine ⟨c 0, c 1, c 2, c 3, ?_⟩
    ext <;> simp [hurwitzEmbed, RH.DLadder.Four.hq]

/-- The inclusion `ℍ[ℚ] → ℍ[ℝ]` is injective. -/
theorem castQ_injective : Function.Injective castQ := by
  intro a b h
  have h0 : ((a.re : ℚ) : ℝ) = b.re := by simpa using congrArg (fun x : ℍ[ℝ] => x.re) h
  have h1 : ((a.imI : ℚ) : ℝ) = b.imI := by simpa using congrArg (fun x : ℍ[ℝ] => x.imI) h
  have h2 : ((a.imJ : ℚ) : ℝ) = b.imJ := by simpa using congrArg (fun x : ℍ[ℝ] => x.imJ) h
  have h3 : ((a.imK : ℚ) : ℝ) = b.imK := by simpa using congrArg (fun x : ℍ[ℝ] => x.imK) h
  simp only [Rat.cast_inj] at h0 h1 h2 h3
  ext <;> assumption

/-- The elements of `RH.DLadder.Four.ℌ` as real quaternions. -/
noncomputable def toReal (x : RH.DLadder.Four.ℌ) : ℍ[ℝ] := castQ (x : ℍ[ℚ])

theorem toReal_injective : Function.Injective toReal :=
  castQ_injective.comp Subtype.val_injective

/-- The norm-`k` elements of `hurwitz` are the images of the norm-`k` elements of `ℌ`. -/
theorem norm_set_eq (k : ℕ) :
    {x : ℍ[ℝ] | x ∈ hurwitz ∧ normSq x = k} = toReal '' {y | RH.DLadder.Four.nrm y = k} := by
  ext x
  constructor
  · rintro ⟨hx, hk⟩
    obtain ⟨q, hq, rfl⟩ := mem_hurwitz.1 hx
    have hqH : q ∈ RH.DLadder.Four.Hur := (SetLike.ext_iff.1 hur_eq_hurwitzQ q).2 hq
    refine ⟨⟨q, hqH⟩, ?_, rfl⟩
    have e := RH.DLadder.Four.nrm_cast ⟨q, hqH⟩
    rw [normSq_castQ] at hk
    have hq' : normSq q = (k : ℚ) := by exact_mod_cast hk
    show RH.DLadder.Four.nrm ⟨q, hqH⟩ = k
    exact_mod_cast e.trans hq'
  · rintro ⟨y, hy, rfl⟩
    refine ⟨mem_hurwitz.2 ⟨(y : ℍ[ℚ]), ?_, rfl⟩, ?_⟩
    · exact (SetLike.ext_iff.1 hur_eq_hurwitzQ (y : ℍ[ℚ])).1 y.2
    · show normSq (castQ (y : ℍ[ℚ])) = k
      rw [normSq_castQ, ← RH.DLadder.Four.nrm_cast, show RH.DLadder.Four.nrm y = k from hy]
      norm_cast

/-- **As many of each norm as in `ℌ`.** -/
theorem ncard_norm (k : ℕ) :
    Set.ncard {x : ℍ[ℝ] | x ∈ hurwitz ∧ normSq x = k} = (RH.DLadder.Four.S k).card := by
  rw [norm_set_eq, Set.ncard_image_of_injective _ toReal_injective, ← Set.ncard_coe_finset]
  congr 1
  ext y
  simp [RH.DLadder.Four.mem_S]

/-- **24 units.** -/
theorem ncard_norm_one : Set.ncard {x : ℍ[ℝ] | x ∈ hurwitz ∧ normSq x = (1 : ℕ)} = 24 := by
  rw [ncard_norm, RH.DLadder.Four.card_S_one]

/-- **`24 (p + 1)` of odd prime norm `p`.** -/
theorem ncard_norm_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Set.ncard {x : ℍ[ℝ] | x ∈ hurwitz ∧ normSq x = p} = 24 * (p + 1) := by
  rw [ncard_norm, RH.DLadder.Four.card_S_prime' hp hp2]

/-- **`p + 1` for each unit**: the norm-`p` elements number `p + 1` times the units. -/
theorem ncard_norm_prime_units {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Set.ncard {x : ℍ[ℝ] | x ∈ hurwitz ∧ normSq x = p} =
      Set.ncard {x : ℍ[ℝ] | x ∈ hurwitz ∧ normSq x = (1 : ℕ)} * (p + 1) := by
  rw [ncard_norm_prime hp hp2, ncard_norm_one]

/-- **`24 (1 + p + ⋯ + p^k)` of norm `p^k`**, `p` an odd prime. -/
theorem ncard_norm_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    Set.ncard {x : ℍ[ℝ] | x ∈ hurwitz ∧ normSq x = ((p ^ k : ℕ) : ℝ)} = 24 * ∑ i ∈ Finset.range (k + 1), p ^ i := by
  rw [ncard_norm, RH.DLadder.Four.card_S_pow_odd hp hp2]

end RH.QuaternionRung
