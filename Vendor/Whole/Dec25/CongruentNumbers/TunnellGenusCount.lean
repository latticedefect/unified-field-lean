import Vendor.Whole.Dec25.CongruentNumbers.TunnellCounts

/-!
# Tunnell's coefficient is a difference across the genus of `x² + t y² + 32 z²`

The genus of `Q = x² + t y² + 32 z²` (`t = 2, 4`) has two classes (Sage, `Genus(...).representatives()`): `Q` itself and
`Q' = t u² + (2v − w)² + 8 w²` (`2u² + 4v² − 4vw + 9w²` for `t = 2`, `4u² + 4v² − 4vw + 9w²` for `t = 4`); the genus of
`x² + t y² + 8 z²` has one. Both classes are index-`2` sublattices of `(ℤ³, x² + t y² + 8 z²)`: `{z even}` (with `z = 2w`) and
`{x ≡ z mod 2}` (with `(u, v, w) ↦ (2v − w, u, w)`, `repCount'_eq_card_odd`).

So for `m` odd, every solution of `x² + t y² + 8 z² = m` lies in exactly one of them (`x` is odd, so `x ≡ z` is `z` odd), and
**`repCount_eight_eq_add`**: `R(t, 8; m) = R(t, 32; m) + R'(t; m)`. With `2 a_t(m) = 2 R(t, 32; m) − R(t, 8; m)`
(`TunnellSeries.lean`, `TunnellJacobi.lean`) this makes Tunnell's coefficient half the difference of the representation numbers of
the two classes, `2 a_t(m) = R(t, 32; m) − R'(t; m)` (`two_mul_coeff_tunnellSeries_genus`, `TunnellGenus.lean`): the
combination of a genus that Gross's special-value formula is written in.
-/

set_option autoImplicit false

namespace RH.CongruentNumber

open Finset

/-- The second class of the genus: `R'(t; m) = #{(u, v, w) ∈ ℤ³ : t u² + (2v − w)² + 8 w² = m}`. -/
noncomputable def repCount' (t m : ℕ) : ℕ :=
  ((tripleBox m).filter fun v => (t : ℤ) * v.1 ^ 2 + (2 * v.2.1 - v.2.2) ^ 2 + 8 * v.2.2 ^ 2 = (m : ℤ)).card

/-- Every solution of `t u² + (2v − w)² + 8w² = m` (`t ≥ 1`) lies in the box `[−m, m]³`. -/
theorem mem_tripleBox_of' {t m : ℕ} {v : ℤ × ℤ × ℤ} (ht : 1 ≤ t)
    (h : (t : ℤ) * v.1 ^ 2 + (2 * v.2.1 - v.2.2) ^ 2 + 8 * v.2.2 ^ 2 = m) : v ∈ tripleBox m := by
  have h1 := sq_nonneg v.1
  have h2 := sq_nonneg (2 * v.2.1 - v.2.2)
  have h3 := sq_nonneg v.2.2
  have ht' : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have hu : v.1 ∈ Icc (-(m : ℤ)) m := mem_Icc_of_sq_le (by nlinarith)
  have hw : v.2.2 ∈ Icc (-(m : ℤ)) m := mem_Icc_of_sq_le (by nlinarith)
  have hs : 2 * v.2.1 - v.2.2 ∈ Icc (-(m : ℤ)) m := mem_Icc_of_sq_le (by nlinarith)
  simp only [mem_Icc] at hu hw hs
  simp only [tripleBox, mem_product, mem_Icc]
  refine ⟨hu, ⟨by omega, by omega⟩, hw⟩

/-- **`repCount'` counts every integer solution.** -/
theorem repCount'_eq_ncard {t m : ℕ} (ht : 1 ≤ t) :
    repCount' t m = {v : ℤ × ℤ × ℤ | (t : ℤ) * v.1 ^ 2 + (2 * v.2.1 - v.2.2) ^ 2 + 8 * v.2.2 ^ 2 = m}.ncard := by
  rw [repCount', ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [coe_filter, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨mem_tripleBox_of' ht h, h⟩⟩

/-- The solutions of `x² + t y² + 8 z² = m` with `z` even are those of `x² + t y² + 32 w² = m`. -/
theorem repCount_thirtytwo_eq {t m : ℕ} (ht1 : 1 ≤ t) :
    repCount t 32 m = (((tripleBox m).filter fun v => v.1 ^ 2 + (t : ℤ) * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = (m : ℤ)).filter
      fun v => Even v.2.2).card := by
  simp only [repCount, Nat.cast_ofNat]
  apply card_nbij' (fun v => (v.1, v.2.1, 2 * v.2.2)) (fun v => (v.1, v.2.1, v.2.2 / 2))
  · rintro ⟨x, y, z⟩ hv
    simp only [mem_coe, mem_filter] at hv ⊢
    have e : x ^ 2 + (t : ℤ) * y ^ 2 + 8 * (2 * z) ^ 2 = (m : ℤ) := by linear_combination hv.2
    exact ⟨⟨mem_tripleBox_of (u := 8) ht1 (by norm_num) (by exact_mod_cast e), e⟩, even_two_mul _⟩
  · rintro ⟨x, y, z⟩ hv
    simp only [mem_coe, mem_filter] at hv ⊢
    obtain ⟨⟨-, he⟩, w, hw⟩ := hv
    have hz : z / 2 = w := by omega
    rw [hz]
    have e : x ^ 2 + (t : ℤ) * y ^ 2 + 32 * w ^ 2 = (m : ℤ) := by rw [hw] at he; linear_combination he
    exact ⟨mem_tripleBox_of (u := 32) ht1 (by norm_num) (by exact_mod_cast e), e⟩
  · rintro ⟨x, y, z⟩ _
    simp only [Prod.mk.injEq, true_and]
    omega
  · rintro ⟨x, y, z⟩ hv
    simp only [mem_coe, mem_filter] at hv
    obtain ⟨-, w, hw⟩ := hv
    simp only [Prod.mk.injEq, true_and]
    omega

/-- **The second class is the sublattice `{x ≡ z mod 2}`**: for `t` even and `m` odd, `R'(t; m)` counts the solutions of
`x² + t y² + 8 z² = m` with `z` odd, by `(u, v, w) ↦ (2v − w, u, w)`. -/
theorem repCount'_eq_card_odd {t m : ℕ} (ht : Even t) (ht1 : 1 ≤ t) (hm : m % 2 = 1) :
    repCount' t m = (((tripleBox m).filter fun v => v.1 ^ 2 + (t : ℤ) * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = (m : ℤ)).filter
      fun v => ¬ Even v.2.2).card := by
  rw [repCount']
  apply card_nbij' (fun v => (2 * v.2.1 - v.2.2, v.1, v.2.2)) (fun v => (v.2.1, (v.1 + v.2.2) / 2, v.2.2))
  · rintro ⟨u, v, w⟩ hv
    simp only [mem_coe, mem_filter] at hv ⊢
    have e : (2 * v - w) ^ 2 + (t : ℤ) * u ^ 2 + 8 * w ^ 2 = (m : ℤ) := by linear_combination hv.2
    have hx := odd_of_eq ht hm e
    refine ⟨⟨mem_tripleBox_of (u := 8) ht1 (by norm_num) (by exact_mod_cast e), e⟩, ?_⟩
    show ¬ Even w
    rw [Int.not_even_iff_odd, Int.odd_iff]
    omega
  · rintro ⟨x, y, z⟩ hv
    simp only [mem_coe, mem_filter] at hv ⊢
    obtain ⟨⟨-, he⟩, hz⟩ := hv
    rw [Int.not_even_iff_odd, Int.odd_iff] at hz
    have hx := odd_of_eq ht hm he
    have h2 : 2 * ((x + z) / 2) - z = x := by omega
    have e : (t : ℤ) * y ^ 2 + (2 * ((x + z) / 2) - z) ^ 2 + 8 * z ^ 2 = (m : ℤ) := by
      rw [h2]; linear_combination he
    exact ⟨mem_tripleBox_of' ht1 e, e⟩
  · rintro ⟨u, v, w⟩ _
    show (u, (2 * v - w + w) / 2, w) = (u, v, w)
    rw [show (2 * v - w + w) / 2 = v by omega]
  · rintro ⟨x, y, z⟩ hv
    simp only [mem_coe, mem_filter] at hv
    obtain ⟨⟨-, he⟩, hz⟩ := hv
    rw [Int.not_even_iff_odd, Int.odd_iff] at hz
    have hx := odd_of_eq ht hm he
    show (2 * ((x + z) / 2) - z, y, z) = (x, y, z)
    rw [show 2 * ((x + z) / 2) - z = x by omega]

/-- **`R(t, 8; m) = R(t, 32; m) + R'(t; m)`** for `t` even and `m` odd: the one-class genus of `x² + t y² + 8 z²` splits
into the two classes of the genus of `x² + t y² + 32 z²`. -/
theorem repCount_eight_eq_add {t m : ℕ} (ht : Even t) (ht1 : 1 ≤ t) (hm : m % 2 = 1) :
    repCount t 8 m = repCount t 32 m + repCount' t m := by
  rw [repCount_thirtytwo_eq ht1, repCount'_eq_card_odd ht ht1 hm, card_filter_add_card_filter_not]
  simp only [repCount, Nat.cast_ofNat]

end RH.CongruentNumber
