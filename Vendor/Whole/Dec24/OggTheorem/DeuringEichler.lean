import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerCurves
import Vendor.Whole.Dec24.OggTheorem.ClassNumberBound
import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerCerts1
import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerCerts2
import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerCerts3
import Vendor.Whole.Dec24.OggTheorem.DeuringEichlerCerts4
import Vendor.Whole.Dec23.DeuringBridge.PizerRamified

/-!
# The Deuring–Eichler count, and Ogg's theorem on the curves

For a prime `p` with `p % 4 = 1` or `3`, let `K = ℚ(√−p)` (`qfield p`, `|disc K| = 4p` or `p`). Over an algebraically
closed `κ` of characteristic `p`, algebraic over `𝔽_p`:

* `ncard_fixed_le`: the number of supersingular `j ∈ κ` with `j^p = j` is at most `h(K)` when `p ≡ 1 mod 4`, and at most
  `2 h(K)` (`p ≡ 7 mod 8`) or `4 h(K)` (`p ≡ 3 mod 8`) when `p ≡ 3 mod 4`, given `Type1Bound p` in that case. The chain:
  each such `j` gives a class of `B^× \ B̂^× / Λ̂^×` whose left order contains `√−p` (`ncard_fixed_le_sqrtClasses`, by
  Čerednik–Drinfeld and Deuring's criterion), hence a class with a right ideal stable under `ω = √−p`
  (`mem_omegaClasses_of_containsSqrtNeg`, Skolem–Noether); these are stable under `𝒪_K` when `p ≡ 1 mod 4`, and stable
  under `𝒪_K` or of type 1 (stable under `ℤ[√−p]` only) when `p ≡ 3 mod 4`; the `𝒪_K`-stable classes are at most `h(K)`
  (`ncard_stableClasses_le`).
* `Type1Bound p` (node): the classes of type 1 are at most `3 h(K)`, and at most `h(K)` when `p ≡ 7 mod 8`. Classically
  they are `Pic ℤ[√−p]` with `h(ℤ[√−p]) = 3 h(K)` or `h(K)` as `2` is inert or split in `K`.
* `ssFpCountBound_of_gt`: the variant node `SsFpCountBound p` at every prime `p > 10000`, given `Type1Bound`.
* `oggCountDir_of_type1Bound`, `oggCurves_of_type1Bound`: the `→` direction of Ogg on the curves and Ogg's theorem
  `RH.OggShtuka.OggCurves`: up to `10000` by the certificates of `OggCount.lean`; for `10000 < p ≤ 34000`, `p ≡ 3 mod 8`, by
  the certificates of `DeuringEichlerCerts1.lean` … `DeuringEichlerCerts4.lean`; otherwise the count above is below the
  `⌊p/12⌋ + …` supersingular `j` (`card_eq_of_ssJSet`), with `h(K) ≤ M (6 log 2 + M/64)`, `M = (2/π)√|disc K|`
  (`classNumber_le_explicit`).

On the proof path: `RH.OggShtuka.OggCurves`, on which `OggRings` and its doors rest.
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion Pointwise
open IsDedekindDomain NumberField QuaternionAlgebra ModularCurve Module

namespace RH.OggTheorem

/-! ## The count -/

section Count

variable (p : ℕ) [hpf : Fact p.Prime] [hp4 : Fact (p % 4 = 1 ∨ p % 4 = 3)]

/-- **The classes of type 1 (node).** For the definite algebra ramified exactly at `p ≡ 3 mod 4`, a maximal order `Λ` and a
square root `ω` of `−p`, the classes containing a right ideal stable under `ω` but not under `(1 + ω)/2` number at most
`3 h(ℚ(√−p))`, and at most `h(ℚ(√−p))` when `p ≡ 7 mod 8`. Classically they are the classes of `Pic ℤ[√−p]`, of order
`3 h` or `h`. On the proof path: the classes of the `𝔽_p`-rational supersingular `j` whose Frobenius does not generate the
ring of integers. -/
def Type1Bound : Prop :=
  ∀ (a b : ℚ), IsDefiniteRamifiedExactlyAt a b p → ∀ (Λ : Submodule ℤ ℍ[ℚ, a, b]), IsMaximalOrder Λ →
    ∀ R : Root a b p, (R.Type1Classes Λ).ncard ≤ (if p % 8 = 7 then 1 else 3) * classNumber (qfield p)

/-- The factor of the count: `1`, `2` or `4` as `p ≡ 1 mod 4`, `7 mod 8` or `3 mod 8`. -/
def countFactor (p : ℕ) : ℕ := if p % 4 = 3 then (if p % 8 = 7 then 2 else 4) else 1

/-- **The Deuring–Eichler count.** The `𝔽_p`-rational supersingular `j` are at most `countFactor p · h(ℚ(√−p))`. -/
theorem ncard_fixed_le (hT : p % 4 = 3 → Type1Bound p) (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    [CharP κ p] [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ] :
    {j : κ | j ∈ ssJSet p κ ∧ j ^ p = j}.ncard ≤ countFactor p * classNumber (qfield p) := by
  classical
  obtain ⟨a, b, hdef⟩ := RH.OggShtuka.exists_isDefiniteRamifiedExactlyAt p
  obtain ⟨Λ, hΛ⟩ := RH.OggShtuka.exists_isMaximalOrder a b hdef.neg_left.ne hdef.neg_right.ne
  have hab : a < 0 ∧ b < 0 := ⟨hdef.neg_left, hdef.neg_right⟩
  haveI hCfin : Finite (ClassSet (Submodule.finiteIdeleStabilizer Λ)) :=
    RH.CdData.finite_classSet_of_isOrder hdef.neg_left hdef.neg_right Λ hΛ.isOrder
  refine (ncard_fixed_le_sqrtClasses p κ hdef hΛ).trans ?_
  rcases (SqrtClasses Λ p).eq_empty_or_nonempty with hS | ⟨c₀, x₀, -, γ, -, hγγ⟩
  · rw [hS, Set.ncard_empty]; exact Nat.zero_le _
  let R : Root a b p := ⟨γ, hγγ⟩
  have hsub : SqrtClasses Λ p ⊆ R.OmegaClasses Λ := by
    rintro c ⟨x, rfl, h⟩
    exact R.mem_omegaClasses_of_containsSqrtNeg hab hΛ.isOrder x h
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
  have hstab := R.ncard_stableClasses_le hdef hΛ
  by_cases h3 : p % 4 = 3
  · have h1 := Set.ncard_le_ncard (R.omegaClasses_subset (Λ := Λ)) (Set.toFinite _)
    have h2 := Set.ncard_union_le (R.StableClasses Λ) (R.Type1Classes Λ)
    have hT1 := hT h3 a b hdef Λ hΛ R
    simp only [countFactor, h3, if_true]
    split_ifs at hT1 ⊢ <;> omega
  · simp only [countFactor, h3, if_false, one_mul]
    exact (Set.ncard_le_ncard (R.omegaClasses_subset_stable h3) (Set.toFinite _)).trans hstab

end Count

/-! ## The numbers -/

/-- For `p > 10000`, `M (6 log 2 + M/64) < p/12 − 1` with `M = (2/π)√(4p)`. On the proof path: the case `p ≡ 1 mod 4`. -/
theorem bound_one_mod_four_twelve {p : ℕ} (hp : 10000 < p) :
    (2 / Real.pi * Real.sqrt (4 * p)) * (6 * Real.log 2 + (2 / Real.pi * Real.sqrt (4 * p)) / 64) <
      (p : ℝ) / 12 - 1 := by
  set x := Real.sqrt p with hx
  have hx0 : 100 < x := by
    rw [hx, show (100 : ℝ) = Real.sqrt (100 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (by omega : 100 ^ 2 < p))
  have hpx : (p : ℝ) = x ^ 2 := by rw [hx, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h4 : Real.sqrt (4 * p) = 2 * x := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  have hM : 2 / Real.pi * (2 * x) ≤ 1.274 * x := by
    rw [← mul_assoc, show 2 / Real.pi * 2 = 4 / Real.pi by ring]
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hM0 : 0 ≤ 2 / Real.pi * (2 * x) := by positivity
  have hl : 6 * Real.log 2 < 4.159 := by have := Real.log_two_lt_d9; linarith
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [hpx]
  calc (2 / Real.pi * (2 * x)) * (6 * Real.log 2 + (2 / Real.pi * (2 * x)) / 64) ≤
        (1.274 * x) * (4.159 + (1.274 * x) / 64) := by
        gcongr
    _ < x ^ 2 / 12 - 1 := by nlinarith [mul_pos (sub_pos.2 hx0) (sub_pos.2 hx0)]

/-- For `p > 34000`, `4 M (6 log 2 + M/64) < p/12` with `M = (2/π)√p`. On the proof path: the case `p ≡ 3 mod 8`. -/
theorem bound_three_mod_eight {p : ℕ} (hp : 34000 < p) :
    4 * ((2 / Real.pi * Real.sqrt p) * (6 * Real.log 2 + (2 / Real.pi * Real.sqrt p) / 64)) < (p : ℝ) / 12 := by
  set x := Real.sqrt p with hx
  have hx0 : 184 < x := by
    rw [hx, show (184 : ℝ) = Real.sqrt (184 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by exact_mod_cast (by omega : 184 ^ 2 < p))
  have hpx : (p : ℝ) = x ^ 2 := by rw [hx, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  have hM : 2 / Real.pi * x ≤ 0.637 * x := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hM0 : 0 ≤ 2 / Real.pi * x := by positivity
  have hl : 6 * Real.log 2 < 4.159 := by have := Real.log_two_lt_d9; linarith
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [hpx]
  calc 4 * ((2 / Real.pi * x) * (6 * Real.log 2 + (2 / Real.pi * x) / 64)) ≤
        4 * ((0.637 * x) * (4.159 + (0.637 * x) / 64)) := by
        gcongr
    _ < x ^ 2 / 12 := by nlinarith

/-! ## Ogg's theorem on the curves -/

/-- **The count above 10000 (variant node).** At `p > 10000` with `p % 4 = 1` or `3`, over every algebraically closed `κ`
of characteristic `p` algebraic over `𝔽_p`, the supersingular `j ∈ 𝔽_p` are at most `countFactor p · h(K)` for an
imaginary quadratic `K` with `|disc K| = p` (`p ≡ 3 mod 4`) or `4p`. -/
def SsFpCountBound (p : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K), finrank ℚ K = 2 ∧
    InfinitePlace.nrComplexPlaces K = 1 ∧ (discr K).natAbs = (if p % 4 = 3 then p else 4 * p) ∧
    ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p] [Algebra (ZMod p) κ]
      [Algebra.IsAlgebraic (ZMod p) κ],
      {j : κ | j ∈ ssJSet p κ ∧ j ^ p = j}.ncard ≤ countFactor p * classNumber K

/-- **`SsFpCountBound` at every odd prime**, given `Type1Bound`. -/
theorem ssFpCountBound (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hT : ∀ (_ : Fact (p % 4 = 1 ∨ p % 4 = 3)), p % 4 = 3 → Type1Bound p) : SsFpCountBound p := by
  have hodd : p % 2 = 1 := ((Fact.out : p.Prime).eq_two_or_odd).resolve_left hp2
  haveI hp4 : Fact (p % 4 = 1 ∨ p % 4 = 3) := ⟨by omega⟩
  exact ⟨qfield p, inferInstance, inferInstance, finrank_qfield p, nrComplexPlaces_qfield p, natAbs_discr_qfield p,
    fun κ _ _ _ _ _ _ => ncard_fixed_le p (hT hp4) κ⟩

/-- **The `→` direction of Ogg on the curves**, given `Type1Bound` at the primes `p ≡ 3 mod 4`. -/
theorem oggCountDir_of_type1Bound
    (hT : ∀ (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 1 ∨ p % 4 = 3)], p % 4 = 3 → Type1Bound p) : OggCountDir := by
  intro p _ κ _ _ _ _ _ _ h
  rcases le_or_gt p 10000 with hp | hp
  · exact ogg_count_dir_of_le p hp κ h
  by_contra hm
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := ((Fact.out : p.Prime).eq_two_or_odd).resolve_left hp2
  haveI hp4 : Fact (p % 4 = 1 ∨ p % 4 = 3) := ⟨by omega⟩
  -- the certificates for `10000 < p ≤ 34000`, `p ≡ 3 mod 8`
  by_cases hc : p % 8 = 3 ∧ p ≤ 34000
  · obtain ⟨s, t, hst⟩ : ∃ s t, SsCert p s t = true := by
      rcases (by omega : (10001 ≤ p ∧ p < 16001) ∨ (16001 ≤ p ∧ p < 22001) ∨ (22001 ≤ p ∧ p < 28001) ∨
          (28001 ≤ p ∧ p < 34001)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact exists_cert_of_rowScan8 _ _ _ rowScan8_certRows8_1 p h1 (by omega) Fact.out hc.1
      · exact exists_cert_of_rowScan8 _ _ _ rowScan8_certRows8_2 p h1 (by omega) Fact.out hc.1
      · exact exists_cert_of_rowScan8 _ _ _ rowScan8_certRows8_3 p h1 (by omega) Fact.out hc.1
      · exact exists_cert_of_rowScan8 _ _ _ rowScan8_certRows8_4 p h1 (by omega) Fact.out hc.1
    exact hm (ogg_count_dir_of_cert p κ hst h)
  -- otherwise the count
  have hall : ∀ j ∈ ssJSet p κ, j ^ p = j := by
    intro j hj
    have hX := h (WeierstrassCurve.ofJ j) (mem_ssJSet_iff.1 hj _ (WeierstrassCurve.ofJ_j j))
    rwa [WeierstrassCurve.ofJ_j] at hX
  have hset : {j : κ | j ∈ ssJSet p κ ∧ j ^ p = j} = ssJSet p κ := by
    ext j
    exact ⟨fun h => h.1, fun h => ⟨h, hall j h⟩⟩
  have hfin := ssJSet_finite p κ
  have hcard := card_eq_of_ssJSet p (by omega) κ hfin.toFinset (fun j => hfin.mem_toFinset)
  have hn : (ssJSet p κ).ncard = p / 12 + (if p % 3 = 2 then 1 else 0) + (if p % 4 = 3 then 1 else 0) := by
    rw [Set.ncard_eq_toFinset_card _ hfin, hcard]
  have hcount := ncard_fixed_le p (hT p) κ
  rw [hset, hn] at hcount
  have hbound := classNumber_le_explicit (finrank_qfield p) (nrComplexPlaces_qfield p)
  rw [minkowskiQ, natAbs_discr_qfield] at hbound
  have h12 : (p : ℝ) / 12 < (p / 12 : ℕ) + 1 := by
    have := Nat.lt_div_mul_add (a := p) (b := 12) (by norm_num)
    rw [div_lt_iff₀ (by norm_num)]
    exact_mod_cast (by omega : p < (p / 12 + 1) * 12)
  by_cases h3 : p % 4 = 3
  · simp only [h3, if_true] at hbound
    have hc' : ((p / 12 + (if p % 3 = 2 then 1 else 0) + 1 : ℕ) : ℝ) ≤
        (countFactor p : ℝ) * (classNumber (qfield p) : ℝ) := by
      simp only [h3, if_true] at hcount
      exact_mod_cast hcount
    have hlow : ((p / 12 : ℕ) : ℝ) + 1 ≤ ((p / 12 + (if p % 3 = 2 then 1 else 0) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : p / 12 + 1 ≤ p / 12 + (if p % 3 = 2 then 1 else 0) + 1)
    by_cases h7 : p % 8 = 7
    · have hf : (countFactor p : ℝ) = 2 := by simp [countFactor, h3, h7]
      rw [hf] at hc'
      have hb := bound_three_mod_four hp
      linarith
    · have hf : (countFactor p : ℝ) = 4 := by simp [countFactor, h3, h7]
      rw [hf] at hc'
      have h34 : 34000 < p := by omega
      have hb := bound_three_mod_eight h34
      linarith
  · simp only [h3, if_false] at hbound
    push_cast at hbound
    have hf : (countFactor p : ℝ) = 1 := by simp [countFactor, h3]
    have hc' : ((p / 12 + (if p % 3 = 2 then 1 else 0) + 0 : ℕ) : ℝ) ≤ (classNumber (qfield p) : ℝ) := by
      simp only [h3, if_false] at hcount
      have : ((p / 12 + (if p % 3 = 2 then 1 else 0) + 0 : ℕ) : ℝ) ≤
          (countFactor p : ℝ) * (classNumber (qfield p) : ℝ) := by exact_mod_cast hcount
      rwa [hf, one_mul] at this
    have hlow : ((p / 12 : ℕ) : ℝ) ≤ ((p / 12 + (if p % 3 = 2 then 1 else 0) + 0 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : p / 12 ≤ p / 12 + (if p % 3 = 2 then 1 else 0) + 0)
    have hb := bound_one_mod_four_twelve hp
    linarith

/-- **Ogg's theorem on the curves**, given `Type1Bound` at the primes `p ≡ 3 mod 4`. -/
theorem oggCurves_of_type1Bound
    (hT : ∀ (p : ℕ) [Fact p.Prime] [Fact (p % 4 = 1 ∨ p % 4 = 3)], p % 4 = 3 → Type1Bound p) :
    RH.OggShtuka.OggCurves :=
  oggCurves_iff_mp.2 (oggCountDir_of_type1Bound hT)

end RH.OggTheorem
