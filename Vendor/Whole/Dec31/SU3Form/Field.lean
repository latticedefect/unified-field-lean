import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerField

/-!
# The arithmetic of `ℚ(√−7)` that Loeffler's form needs

Tom, 2026-12-31: "Go for SU(3)".

`E = ℚ(√−7)` is the tree's `RH.OggTheorem.qfield 7`, `θ = (1 + √−7)/2`, `s = 2θ − 1 = √−7`. No hypothesis.

* `pid`: class number one: the tree's discriminant is `−7`, and Minkowski's bound `(2/π)√7 = 1.68…` is below `2`.
* `lam`: the prime `(s)`, the only one over 7. `exists_residue`: every integer of `E` is an ordinary integer modulo `s`; `θ` and `1 − θ` are both `4`.
* `over_two`: a prime over 2 is `(θ)` or `(1 − θ)`. So its generator is `4` modulo `s`, and `4` has order `3` in `(ℤ/7)ˣ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SU3Form

open NumberField RH.OggTheorem IsDedekindDomain

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩
instance : Fact (7 % 4 = 1 ∨ 7 % 4 = 3) := ⟨by norm_num⟩

/-- `ℚ(√−7)`. -/
abbrev E : Type := qfield 7

/-- `θ = (1 + √−7)/2`. -/
def θ : 𝓞 E := qθ 7

theorem θ_sq : θ * θ = θ - 2 := by
  have h := qθ_sq 7
  norm_num [qt, qn] at h
  exact h

/-- `√−7`. -/
def s : 𝓞 E := 2 * θ - 1

theorem s_sq : s * s = -7 := by unfold s; linear_combination 4 * θ_sq

theorem norm_int (c d : ℤ) : Algebra.norm ℤ ((c : 𝓞 E) + d * θ) = c ^ 2 + c * d + 2 * d ^ 2 := by
  have h1 : ((Algebra.norm ℤ ((c : 𝓞 E) + d * θ) : ℤ) : ℚ) = Algebra.norm ℚ (((c : 𝓞 E) + d * θ : 𝓞 E) : E) := Algebra.coe_norm_int _
  have h2 : (((c : 𝓞 E) + d * θ : 𝓞 E) : E).re = c := coe_add_mul_qθ_re 7 c d
  have h3 : (((c : 𝓞 E) + d * θ : 𝓞 E) : E).im = d := coe_add_mul_qθ_im 7 c d
  rw [norm_qfield, h2, h3] at h1
  norm_num [qt, qn] at h1
  refine Int.cast_injective (α := ℚ) (h1.trans ?_)
  push_cast; ring

theorem absNorm_int (c d : ℤ) : Ideal.absNorm (Ideal.span {(c : 𝓞 E) + d * θ}) = (c ^ 2 + c * d + 2 * d ^ 2).natAbs := by
  rw [Ideal.absNorm_span_singleton, norm_int]

/-- **Class number one.** -/
instance pid : IsPrincipalIdealRing (𝓞 E) := by
  refine RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le fun I hI => ?_
  have hd : discr E = -7 := by rw [discr_qfield]; norm_num [qt, qn]
  rw [nrComplexPlaces_qfield, finrank_qfield, hd] at hI
  rw [show |((-7 : ℤ) : ℝ)| = 7 by norm_num] at hI
  have h7 : √(7 : ℝ) < 2.65 := by
    exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hpi : 4 / Real.pi < 1.28 := by
    rw [div_lt_iff₀ Real.pi_pos]; nlinarith [Real.pi_gt_d2]
  have h9 := mul_le_mul_of_nonneg_right hpi.le (Real.sqrt_nonneg 7)
  have h2 : (Ideal.absNorm (I : Ideal (𝓞 E)) : ℝ) < 2 := by
    refine lt_of_le_of_lt hI ?_
    have e : (4 / Real.pi) ^ 1 * (((2 : ℕ).factorial : ℝ) / ((2 : ℕ) : ℝ) ^ 2 * √(7 : ℝ)) = 4 / Real.pi * √7 / 2 := by norm_num [Nat.factorial]; ring
    rw [e]
    linarith
  have h1 : Ideal.absNorm (I : Ideal (𝓞 E)) < 2 := by exact_mod_cast h2
  have h3 : Ideal.absNorm (I : Ideal (𝓞 E)) ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors I
  rw [Ideal.absNorm_eq_one_iff.1 (show Ideal.absNorm (I : Ideal (𝓞 E)) = 1 by omega)]
  exact top_isPrincipal

theorem s_ne : s ≠ 0 := fun h => by
  have := s_sq
  rw [h, mul_zero] at this
  norm_num at this

/-- The prime `(√−7)`. -/
def lam : HeightOneSpectrum (𝓞 E) where
  asIdeal := Ideal.span {s}
  isPrime := Ideal.isPrime_of_irreducible_absNorm (by
    have h := absNorm_int (-1) 2
    have e : ((-1 : ℤ) : 𝓞 E) + ((2 : ℤ) : 𝓞 E) * θ = s := by unfold s; push_cast; ring
    rw [e] at h
    rw [h]
    exact (Nat.prime_iff.1 (by norm_num : Nat.Prime 7)).irreducible)
  ne_bot := by rw [Ne, Ideal.span_singleton_eq_bot]; exact s_ne

theorem mem_lam {x : 𝓞 E} : x ∈ lam.asIdeal ↔ s ∣ x := Ideal.mem_span_singleton

/-- `θ` is `4` modulo `√−7`. -/
theorem θ_res : s ∣ θ - 4 := ⟨θ, by unfold s; linear_combination -2 * θ_sq⟩

/-- `1 − θ` is `4` modulo `√−7`. -/
theorem θ_conj_res : s ∣ 1 - θ - 4 := ⟨-θ + s, by unfold s; linear_combination -2 * θ_sq⟩

/-- **Every integer of `E` is an ordinary integer modulo `√−7`.** -/
theorem exists_residue (x : 𝓞 E) : ∃ n : ℤ, s ∣ x - n := by
  obtain ⟨c, d, h⟩ := exists_eq_add_mul_qθ 7 x
  refine ⟨c + 4 * d, ?_⟩
  have e : x - ((c + 4 * d : ℤ) : 𝓞 E) = d * (θ - 4) := by rw [h]; show _ + _ * θ - _ = _; push_cast; ring
  rw [e]
  exact Dvd.dvd.mul_left θ_res _

theorem s_dvd_seven : s ∣ 7 := ⟨-s, by linear_combination s_sq⟩

/-- An ordinary integer divisible by `√−7` is divisible by `7`. -/
theorem seven_dvd {n : ℤ} (h : s ∣ (n : 𝓞 E)) : (7 : ℤ) ∣ n := by
  have h1 : Algebra.norm ℤ s ∣ Algebra.norm ℤ (n : 𝓞 E) := map_dvd _ h
  have e1 : Algebra.norm ℤ s = 7 := by
    have := norm_int (-1) 2
    rw [show ((-1 : ℤ) : 𝓞 E) + ((2 : ℤ) : 𝓞 E) * θ = s by unfold s; push_cast; ring] at this
    rw [this]; norm_num
  have e2 : Algebra.norm ℤ (n : 𝓞 E) = n ^ 2 := by
    have := norm_int n 0
    simpa using this
  rw [e1, e2] at h1
  exact Int.Prime.dvd_pow' (by norm_num) h1

theorem prime_span {c d : ℤ} (h : (c ^ 2 + c * d + 2 * d ^ 2).natAbs = 2) : (Ideal.span {(c : 𝓞 E) + d * θ}).IsPrime :=
  Ideal.isPrime_of_irreducible_absNorm (by rw [absNorm_int, h]; exact (Nat.prime_iff.1 Nat.prime_two).irreducible)

/-- **A prime over `2` has a generator that is `4` modulo `√−7`.** -/
theorem over_two (v : HeightOneSpectrum (𝓞 E)) (h : (2 : 𝓞 E) ∈ v.asIdeal) : ∃ β : 𝓞 E, v.asIdeal = Ideal.span {β} ∧ s ∣ β - 4 := by
  have key : ∀ (c d : ℤ) (β : 𝓞 E), (c : 𝓞 E) + d * θ = β → (c ^ 2 + c * d + 2 * d ^ 2).natAbs = 2 → β ∈ v.asIdeal → v.asIdeal = Ideal.span {β} := fun c d β e hn hβ => by
    have h1 : (Ideal.span {β}).IsPrime := e ▸ prime_span hn
    have h2 : β ≠ 0 := by
      rintro rfl
      have := absNorm_int c d
      rw [e, hn] at this
      simp at this
    have h3 : (Ideal.span {β}).IsMaximal := h1.isMaximal (by rwa [Ne, Ideal.span_singleton_eq_bot])
    exact (h3.eq_of_le v.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).2 hβ)).symm
  have h1 : θ * (1 - θ) ∈ v.asIdeal := by rwa [show θ * (1 - θ) = 2 by linear_combination -θ_sq]
  rcases v.isPrime.mem_or_mem h1 with h2 | h2
  · exact ⟨θ, key 0 1 θ (by push_cast; ring) (by norm_num) h2, θ_res⟩
  · exact ⟨1 - θ, key 1 (-1) (1 - θ) (by push_cast; ring) (by norm_num) h2, θ_conj_res⟩

/-- Congruent integers have powers as close as one likes: `x ≡ y (mod √−7)` gives `7^{k+1} ∣ x^{7^{k+1}} − y^{7^{k+1}}`. -/
theorem pow_close {x y : 𝓞 E} (h : s ∣ x - y) (k : ℕ) : (7 : 𝓞 E) ^ (k + 1) ∣ x ^ 7 ^ (k + 1) - y ^ 7 ^ (k + 1) := by
  obtain ⟨c, hc⟩ := h
  have hx : x = y + s * c := by linear_combination hc
  have h1 : ((7 : ℕ) : 𝓞 E) ∣ x ^ 7 - y ^ 7 := by
    refine ⟨y ^ 6 * (s * c) + 3 * y ^ 5 * (s * c) ^ 2 + 5 * y ^ 4 * (s * c) ^ 3 + 5 * y ^ 3 * (s * c) ^ 4 + 3 * y ^ 2 * (s * c) ^ 5 + y * (s * c) ^ 6 - 49 * s * c ^ 7, ?_⟩
    have hs : s ^ 7 = -343 * s := by linear_combination (s ^ 5 - 7 * s ^ 3 + 49 * s) * s_sq
    rw [hx]; push_cast
    linear_combination c ^ 7 * hs
  have h2 := dvd_sub_pow_of_dvd_sub h1 k
  rw [← pow_mul, ← pow_mul, ← pow_succ'] at h2
  exact_mod_cast h2

end RH.SU3Form

end

#print axioms RH.SU3Form.pid
#print axioms RH.SU3Form.over_two
#print axioms RH.SU3Form.pow_close
