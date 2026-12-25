import Mathlib

/-!
# The local rings `ℤ_ℓ ⊆ ℚ_ℓ` as completions of `ℚ`

For a finite place `v` of `ℚ` (a height-one prime of `𝓞 ℚ`), with residue characteristic `ℓ = primesEquiv v`, and
`O = v.adicCompletionIntegers ℚ` inside `v.adicCompletion ℚ`, read through Mathlib's isomorphism
`padicEquiv v : v.adicCompletion ℚ ≃ ℚ_[ℓ]`:

* `valuation_eq_one_iff_norm`, `valuation_lt_one_iff_norm`: `x` is a unit of `O` exactly when `‖x‖_ℓ = 1`, and lies in
  the maximal ideal exactly when `‖x‖_ℓ < 1`.
* `div_mem_of_valuation_lt_one`: the maximal ideal is `ℓ O`.
* `exists_int_valuation_sub_lt_one`: the residue field is `𝔽_ℓ`, every element of `O` is an integer mod `ℓ`;
  `valuation_lt_one_or_sub_one_lt_one` is the case `ℓ = 2`.
* `valuation_intCast_lt_one_iff`: an integer lies in the maximal ideal exactly when `ℓ` divides it.

On the proof path: the hypotheses of the local matrix lemmas (`DeuringEichlerLocal.lean`) at each finite place, for the
Deuring–Eichler count.
-/

set_option autoImplicit false

open IsDedekindDomain NumberField Rat.HeightOneSpectrum

namespace RH.OggTheorem

section ValuationSubring

variable {F : Type*} [Field F] (O : ValuationSubring F)

/-- A unit of a valuation subring: valuation `1` exactly when `x` and `x⁻¹` lie in `O`, `x ≠ 0`. -/
theorem valuation_eq_one_iff_mem_inv_mem (x : F) :
    O.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ O ∧ x⁻¹ ∈ O := by
  constructor
  · intro h
    have hx0 : x ≠ 0 := by rintro rfl; simp at h
    refine ⟨hx0, (O.valuation_le_one_iff x).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, h, inv_one]
  · rintro ⟨hx0, hx, hxi⟩
    have h1 := (O.valuation_le_one_iff x).2 hx
    have h2 := (O.valuation_le_one_iff _).2 hxi
    rw [map_inv₀] at h2
    have hv0 : O.valuation x ≠ 0 := by simpa using hx0
    exact le_antisymm h1 ((inv_le_one₀ (pos_iff_ne_zero.2 hv0)).1 h2)

end ValuationSubring

section Adic

variable (v : HeightOneSpectrum (𝓞 ℚ))

local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

/-- The residue characteristic of `v`. -/
noncomputable abbrev resChar : ℕ := (primesEquiv v : ℕ)

theorem mem_adicCompletionIntegers_iff_norm (x : v.adicCompletion ℚ) :
    x ∈ v.adicCompletionIntegers ℚ ↔ ‖adicCompletion.padicEquiv v x‖ ≤ 1 := by
  constructor
  · intro hx
    exact (adicCompletion.padicEquiv_bijOn v).mapsTo hx
  · intro hx
    obtain ⟨y, hy, hyx⟩ := (adicCompletion.padicEquiv_bijOn v).surjOn hx
    rw [(adicCompletion.padicEquiv v).injective hyx] at hy
    exact hy

theorem valuation_eq_one_iff_norm (x : v.adicCompletion ℚ) :
    (v.adicCompletionIntegers ℚ).valuation x = 1 ↔ ‖adicCompletion.padicEquiv v x‖ = 1 := by
  rw [valuation_eq_one_iff_mem_inv_mem, mem_adicCompletionIntegers_iff_norm,
    mem_adicCompletionIntegers_iff_norm, map_inv₀, norm_inv]
  constructor
  · rintro ⟨hx0, h1, h2⟩
    have hn0 : ‖adicCompletion.padicEquiv v x‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      intro h0
      apply hx0
      have h0' : adicCompletion.padicEquiv v x = adicCompletion.padicEquiv v 0 := by rw [h0, map_zero]
      exact (adicCompletion.padicEquiv v).injective h0'
    exact le_antisymm h1 ((inv_le_one₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn0))).1 h2)
  · intro h
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at h
    exact ⟨hx0, h.le, by rw [h, inv_one]⟩

theorem valuation_lt_one_iff_norm (x : v.adicCompletion ℚ) :
    (v.adicCompletionIntegers ℚ).valuation x < 1 ↔ ‖adicCompletion.padicEquiv v x‖ < 1 := by
  constructor
  · intro h
    have hle : ‖adicCompletion.padicEquiv v x‖ ≤ 1 :=
      (mem_adicCompletionIntegers_iff_norm v x).1 (((v.adicCompletionIntegers ℚ).valuation_le_one_iff x).1 h.le)
    refine lt_of_le_of_ne hle fun h1 => ?_
    rw [← valuation_eq_one_iff_norm] at h1
    rw [h1] at h
    exact lt_irrefl _ h
  · intro h
    have hle := ((v.adicCompletionIntegers ℚ).valuation_le_one_iff x).2
      ((mem_adicCompletionIntegers_iff_norm v x).2 h.le)
    refine lt_of_le_of_ne hle fun h1 => ?_
    rw [valuation_eq_one_iff_norm] at h1
    rw [h1] at h
    exact lt_irrefl _ h

theorem padicEquiv_natCast (n : ℕ) : adicCompletion.padicEquiv v (n : v.adicCompletion ℚ) = n :=
  map_natCast _ n

theorem padicEquiv_intCast (n : ℤ) : adicCompletion.padicEquiv v (n : v.adicCompletion ℚ) = n :=
  map_intCast _ n

/-- **The maximal ideal is `ℓ O`.** -/
theorem div_mem_of_valuation_lt_one {x : v.adicCompletion ℚ} (h : (v.adicCompletionIntegers ℚ).valuation x < 1) :
    x / (resChar v : v.adicCompletion ℚ) ∈ v.adicCompletionIntegers ℚ := by
  rw [valuation_lt_one_iff_norm] at h
  rw [mem_adicCompletionIntegers_iff_norm, map_div₀, padicEquiv_natCast, norm_div, Padic.norm_p]
  have hp : (1 : ℝ) < (resChar v : ℝ) := by exact_mod_cast (primesEquiv v).2.one_lt
  have h' : ‖adicCompletion.padicEquiv v x‖ ≤ (resChar v : ℝ) ^ (-1 : ℤ) := by
    have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one (adicCompletion.padicEquiv v x) (-1 : ℤ)).2
    apply this
    simpa using h
  rw [div_le_one (by positivity)]
  rw [zpow_neg_one] at h'
  exact h'

/-- **The residue field is `𝔽_ℓ`**: every element of `O` is an integer mod the maximal ideal. -/
theorem exists_int_valuation_sub_lt_one {x : v.adicCompletion ℚ} (hx : x ∈ v.adicCompletionIntegers ℚ) :
    ∃ n : ℤ, (v.adicCompletionIntegers ℚ).valuation (x - n) < 1 := by
  rw [mem_adicCompletionIntegers_iff_norm] at hx
  obtain ⟨n, -, hn⟩ := PadicInt.exists_mem_range (⟨adicCompletion.padicEquiv v x, hx⟩ : ℤ_[primesEquiv v])
  refine ⟨n, ?_⟩
  rw [valuation_lt_one_iff_norm, map_sub, padicEquiv_intCast]
  rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, PadicInt.norm_def] at hn
  have : ((⟨adicCompletion.padicEquiv v x, hx⟩ - (n : ℤ_[primesEquiv v]) : ℤ_[primesEquiv v]) :
      ℚ_[primesEquiv v]) = adicCompletion.padicEquiv v x - ((n : ℤ) : ℚ_[primesEquiv v]) := by
    push_cast; rfl
  rw [← this]
  exact hn

/-- **An integer is in the maximal ideal exactly when `ℓ` divides it.** -/
theorem valuation_intCast_lt_one_iff (n : ℤ) :
    (v.adicCompletionIntegers ℚ).valuation (n : v.adicCompletion ℚ) < 1 ↔ (resChar v : ℤ) ∣ n := by
  rw [valuation_lt_one_iff_norm, padicEquiv_intCast]
  rw [← PadicInt.norm_int_lt_one_iff_dvd, PadicInt.norm_def]
  push_cast
  rfl

theorem valuation_natCast_eq_one_iff (n : ℕ) :
    (v.adicCompletionIntegers ℚ).valuation (n : v.adicCompletion ℚ) = 1 ↔ ¬ resChar v ∣ n := by
  have hmem : (n : v.adicCompletion ℚ) ∈ v.adicCompletionIntegers ℚ := by simp
  have hle := ((v.adicCompletionIntegers ℚ).valuation_le_one_iff _).2 hmem
  have h := valuation_intCast_lt_one_iff v (n : ℤ)
  push_cast at h
  constructor
  · intro h1 hd
    have := h.2 (by exact_mod_cast hd)
    rw [h1] at this
    exact lt_irrefl _ this
  · intro hn
    refine le_antisymm hle (not_lt.1 fun hlt => hn ?_)
    exact_mod_cast h.1 hlt

/-- **The residue field at `2` is `𝔽₂`.** -/
theorem valuation_lt_one_or_sub_one_lt_one (h2 : resChar v = 2) {x : v.adicCompletion ℚ}
    (hx : x ∈ v.adicCompletionIntegers ℚ) :
    (v.adicCompletionIntegers ℚ).valuation x < 1 ∨ (v.adicCompletionIntegers ℚ).valuation (x - 1) < 1 := by
  obtain ⟨n, hn⟩ := exists_int_valuation_sub_lt_one v hx
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · left
    have hev : (v.adicCompletionIntegers ℚ).valuation ((n : ℤ) : v.adicCompletion ℚ) < 1 := by
      rw [valuation_intCast_lt_one_iff, h2]
      exact ⟨k, by rw [hk]; push_cast; ring⟩
    have : x = (x - n) + n := by ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hn hev)
  · right
    have hev : (v.adicCompletionIntegers ℚ).valuation (((2 * k : ℤ)) : v.adicCompletion ℚ) < 1 := by
      rw [valuation_intCast_lt_one_iff, h2]
      exact ⟨k, by push_cast; ring⟩
    have : x - 1 = (x - n) + ((2 * k : ℤ) : v.adicCompletion ℚ) := by rw [hk]; push_cast; ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hn hev)

end Adic

end RH.OggTheorem
