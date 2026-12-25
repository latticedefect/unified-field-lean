import Vendor.Whole.Dec25.NumberFieldAbc.Deduction
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# The triple of a point, over a field with one infinite place

Step 1 of the number-field form of OpenAI's `build` (`NOTES.md`, "Building `NFProbesOnePlace 201`"). For a number field
`F` with one infinite place `w` (so `mult w = [F : ℚ]` and `|N y| = w(y)^[F:ℚ]`) and `x ≠ 0, 1`:

* `exists_mem_mul_absNorm_le`: Minkowski in an ideal, with cofactor: every nonzero ideal `J` contains `a ≠ 0` with
  `(a) = J 𝔠` and `N 𝔠 ≤ √|disc F|` (Mathlib's `exists_ne_zero_mem_ideal_of_norm_le_mul_sqrt_discr`, as in its proof
  of `exists_ideal_in_class_of_norm_le`; the Minkowski constant is `≤ 1` at one infinite place).
* `NFTriple x`: `a₀ + a₁ = a₂` in `𝓞 F`, all nonzero, `(a ℓ) = 𝔡 𝔞 ℓ` with the `𝔞 ℓ` pairwise coprime,
  `N 𝔡 ≤ √|disc F|`, `ht x ≤ log w(a i)` for some `i`, and the radical bound
  `∑_ℓ ∑_{𝔭 ∣ 𝔞 ℓ} log N 𝔭 ≤ [F : ℚ] · logarithmicRadical x`.
* `exists_triple_small`: such a triple with `w(a₀)` smallest.

The gcd `𝔡` is the cofactor of a Minkowski element of the denominator ideal of `x`: it is small, but in general not
`1` (it lies in the class of the denominator), which is why the replacements (`ReplacementNF.lean`) lift to a higher
power of the auxiliary prime.
-/

set_option autoImplicit false

noncomputable section

open Real NumberField NumberField.InfinitePlace Module Ideal IsDedekindDomain
open Alpoge.AbcStatement
open scoped nonZeroDivisors

namespace RH.NumberFieldAbc

variable {F : Type} [Field F] [NumberField F]

/-! ## One infinite place -/

theorem subsingleton_of_card_eq_one (hF : Fintype.card (InfinitePlace F) = 1) :
    Subsingleton (InfinitePlace F) :=
  Fintype.card_le_one_iff_subsingleton.mp hF.le

theorem mult_eq_finrank (hF : Fintype.card (InfinitePlace F) = 1) (w : InfinitePlace F) :
    (w.mult : ℕ) = finrank ℚ F := by
  haveI := subsingleton_of_card_eq_one hF
  have h := sum_mult_eq (K := F)
  rwa [Fintype.sum_subsingleton _ w] at h

/-- `|N y| = w(y)^[F:ℚ]`. -/
theorem abs_norm_eq_pow (hF : Fintype.card (InfinitePlace F) = 1) (w : InfinitePlace F) (y : F) :
    |((Algebra.norm ℚ y : ℚ) : ℝ)| = w y ^ finrank ℚ F := by
  haveI := subsingleton_of_card_eq_one hF
  have h := prod_eq_abs_norm y
  rw [Fintype.prod_subsingleton _ w, mult_eq_finrank hF w] at h
  rw [h, Rat.cast_abs]

/-- `N (y) = w(y)^[F:ℚ]` for an integer `y`. -/
theorem absNorm_span_eq_pow (hF : Fintype.card (InfinitePlace F) = 1) (w : InfinitePlace F) (y : 𝓞 F) :
    ((absNorm (span {y} : Ideal (𝓞 F)) : ℕ) : ℝ) = w (y : F) ^ finrank ℚ F := by
  rw [absNorm_span_singleton, ← abs_norm_eq_pow hF w, Nat.cast_natAbs, Int.cast_abs,
    ← Algebra.coe_norm_int]
  rfl

theorem one_le_place (hF : Fintype.card (InfinitePlace F) = 1) (w : InfinitePlace F) {y : 𝓞 F}
    (hy : y ≠ 0) : 1 ≤ w (y : F) := by
  have h1 : (1 : ℝ) ≤ ((absNorm (span {y} : Ideal (𝓞 F)) : ℕ) : ℝ) := by
    have : absNorm (span {y} : Ideal (𝓞 F)) ≠ 0 := by
      rw [Ne, absNorm_eq_zero_iff, span_singleton_eq_bot]; exact hy
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  rw [absNorm_span_eq_pow hF w] at h1
  have hd : finrank ℚ F ≠ 0 := Module.finrank_pos.ne'
  exact (one_le_pow_iff_of_nonneg (by positivity) hd).mp h1

theorem finrank_le_two (hF : Fintype.card (InfinitePlace F) = 1) : finrank ℚ F ≤ 2 := by
  have h1 := card_eq_nrRealPlaces_add_nrComplexPlaces (K := F)
  have h2 := card_add_two_mul_card_eq_rank (K := F)
  omega

/-- The Minkowski constant at one infinite place is at most `√|disc F|`. -/
theorem minkowski_le_sqrt (hF : Fintype.card (InfinitePlace F) = 1) :
    (4 / π) ^ nrComplexPlaces F * ((finrank ℚ F).factorial / (finrank ℚ F : ℝ) ^ (finrank ℚ F) *
      √|(discr F : ℝ)|) ≤ √|(discr F : ℝ)| := by
  have h1 := card_eq_nrRealPlaces_add_nrComplexPlaces (K := F)
  have h2 := card_add_two_mul_card_eq_rank (K := F)
  have hs : 0 ≤ √|(discr F : ℝ)| := Real.sqrt_nonneg _
  have hpi : (2 : ℝ) ≤ π := by linarith [Real.pi_gt_three]
  rcases Nat.lt_or_ge (nrComplexPlaces F) 1 with h | h
  · have hc : nrComplexPlaces F = 0 := by omega
    have hd : finrank ℚ F = 1 := by omega
    rw [hc, hd]
    norm_num
  · have hc : nrComplexPlaces F = 1 := by omega
    have hd : finrank ℚ F = 2 := by omega
    rw [hc, hd]
    norm_num
    have : 4 / π * (1 / 2) ≤ 1 := by
      rw [div_mul_eq_mul_div, mul_one_div, div_div, div_le_one (by positivity)]
      linarith
    calc 4 / π * (1 / 2 * √|(discr F : ℝ)|) = (4 / π * (1 / 2)) * √|(discr F : ℝ)| := by ring
      _ ≤ 1 * √|(discr F : ℝ)| := by gcongr
      _ = √|(discr F : ℝ)| := one_mul _

/-- **Minkowski in an ideal, with cofactor.** At one infinite place every nonzero ideal `J` contains `a ≠ 0` with
`(a) = J 𝔠`, `N 𝔠 ≤ √|disc F|`. (The proof is Mathlib's for `exists_ideal_in_class_of_norm_le`.) -/
theorem exists_mem_mul_absNorm_le (hF : Fintype.card (InfinitePlace F) = 1) (J : Ideal (𝓞 F))
    (hJ : J ≠ ⊥) :
    ∃ (a : 𝓞 F) (𝔠 : Ideal (𝓞 F)), a ≠ 0 ∧ span {a} = J * 𝔠 ∧
      (absNorm 𝔠 : ℝ) ≤ √|(discr F : ℝ)| := by
  let J' : (Ideal (𝓞 F))⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, h_nz, h_nm⟩ :=
    exists_ne_zero_mem_ideal_of_norm_le_mul_sqrt_discr F (FractionalIdeal.mk0 F J')
  obtain ⟨I₀, hI⟩ := dvd_iff_le.mpr ((span_singleton_le_iff_mem J).mpr (by exact ha))
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact h_nz (by simp)
  refine ⟨a, I₀, ha0, hI, ?_⟩
  rw [← FractionalIdeal.absNorm_span_singleton (𝓞 F), Algebra.linearMap_apply,
    ← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.coeIdeal_absNorm, hI, map_mul,
    Nat.cast_mul, Rat.cast_mul, absNorm_apply, Rat.cast_natCast, Rat.cast_natCast,
    FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast, mul_div_assoc,
    mul_assoc, mul_assoc] at h_nm
  have hpos : (0 : ℝ) < (absNorm J : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (absNorm_ne_zero_of_nonZeroDivisors J'))
  have h2 := le_of_mul_le_mul_of_pos_left h_nm hpos
  refine h2.trans ?_
  have := minkowski_le_sqrt hF
  calc _ = (4 / π) ^ nrComplexPlaces F * ((finrank ℚ F).factorial / (finrank ℚ F : ℝ) ^ (finrank ℚ F) *
      √|(discr F : ℝ)|) := by ring
    _ ≤ _ := this

/-! ## Prime factors of an ideal -/

/-- The primes dividing a nonzero ideal. -/
def primesOf (I : Ideal (𝓞 F)) : Finset (HeightOneSpectrum (𝓞 F)) :=
  if h : I = 0 then ∅ else (Ideal.finite_factors h).toFinset

theorem mem_primesOf {I : Ideal (𝓞 F)} (hI : I ≠ 0) {v : HeightOneSpectrum (𝓞 F)} :
    v ∈ primesOf I ↔ v.asIdeal ∣ I := by
  rw [primesOf, dif_neg hI, Set.Finite.mem_toFinset]
  rfl

/-! ## Valuations of the entries -/

theorem prime_asIdeal (v : HeightOneSpectrum (𝓞 F)) : Prime v.asIdeal :=
  Ideal.prime_of_isPrime v.ne_bot v.isPrime

/-- If `(α) = 𝔡 𝔞`, `(β) = 𝔡 𝔟`, `v ∣ 𝔞`, `v ∤ 𝔟`, then `v(α) < v(β)`. -/
theorem intValuation_lt_of_dvd (v : HeightOneSpectrum (𝓞 F)) {𝔡 𝔞 𝔟 : Ideal (𝓞 F)} (h𝔡 : 𝔡 ≠ 0)
    {α β : 𝓞 F} (hα : span {α} = 𝔡 * 𝔞) (hβ : span {β} = 𝔡 * 𝔟) (ha : v.asIdeal ∣ 𝔞)
    (hb : ¬ v.asIdeal ∣ 𝔟) : v.intValuation α < v.intValuation β := by
  have hp := prime_asIdeal v
  have hfin : FiniteMultiplicity v.asIdeal 𝔡 :=
    FiniteMultiplicity.of_not_isUnit (by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top) h𝔡
  set n := multiplicity v.asIdeal 𝔡 with hn
  have hd : emultiplicity v.asIdeal 𝔡 = n := hfin.emultiplicity_eq_multiplicity
  have hb0 : emultiplicity v.asIdeal 𝔟 = 0 := emultiplicity_eq_zero.mpr hb
  have ha1 : 1 ≤ emultiplicity v.asIdeal 𝔞 := by
    rw [← pow_one v.asIdeal] at ha
    exact le_emultiplicity_of_pow_dvd ha
  have hβe : emultiplicity v.asIdeal (span {β}) ≤ n := by
    rw [hβ, emultiplicity_mul hp, hd, hb0, add_zero]
  have hαe : ((n + 1 : ℕ) : ℕ∞) ≤ emultiplicity v.asIdeal (span {α}) := by
    rw [hα, emultiplicity_mul hp, hd]
    push_cast
    exact add_le_add le_rfl ha1
  have h1 := (v.exp_le_intValuation_iff_emultiplicity_le (r := β) (n := n)).mpr hβe
  have h2 := (v.intValuation_le_exp_iff_le_emultiplicity (r := α) (n := n + 1)).mpr hαe
  refine lt_of_le_of_lt h2 (lt_of_lt_of_le ?_ h1)
  rw [WithZero.exp_lt_exp]
  push_cast
  omega

/-! ## The triple -/

/-- A triple for `x`: `a₀ + a₁ = a₂` in `𝓞 F`, `(a ℓ) = 𝔡 𝔞 ℓ` with the `𝔞 ℓ` pairwise coprime, a small gcd `𝔡`, the
height of `x` bounded by one entry, and the radical of the `𝔞 ℓ` bounded by `logarithmicRadical x`. -/
structure NFTriple (x : F) where
  a : Fin 3 → 𝓞 F
  ne : ∀ i, a i ≠ 0
  add : a 0 + a 1 = a 2
  𝔡 : Ideal (𝓞 F)
  𝔞 : Fin 3 → Ideal (𝓞 F)
  span_eq : ∀ i, span {a i} = 𝔡 * 𝔞 i
  cop : Pairwise fun i j => IsCoprime (𝔞 i) (𝔞 j)
  d_le : (absNorm 𝔡 : ℝ) ≤ √|(discr F : ℝ)|
  ht_le : ∃ i, ∀ w : InfinitePlace F, ht x ≤ Real.log (w (a i : F))
  rad : ∑ i, ∑ v ∈ primesOf (𝔞 i), Real.log (absNorm v.asIdeal : ℝ) ≤
    finrank ℚ F * logarithmicRadical x

theorem NFTriple.𝔡_ne {x : F} (t : NFTriple x) : t.𝔡 ≠ 0 := by
  intro h
  have := t.span_eq 0
  rw [h, zero_mul, Ideal.zero_eq_bot, span_singleton_eq_bot] at this
  exact t.ne 0 this

theorem NFTriple.𝔞_ne {x : F} (t : NFTriple x) (i : Fin 3) : t.𝔞 i ≠ 0 := by
  intro h
  have := t.span_eq i
  rw [h, mul_zero, Ideal.zero_eq_bot, span_singleton_eq_bot] at this
  exact t.ne i this

/-- The height of `x = α₀ / α₂` is at most `log max(w α₀, w α₂)`. -/
theorem ht_le_log_max (hF : Fintype.card (InfinitePlace F) = 1) (w : InfinitePlace F) {x : F}
    {α₀ α₂ : 𝓞 F} (h2 : α₂ ≠ 0) (hx : x = (α₀ : F) / α₂) :
    ht x ≤ Real.log (max (w (α₀ : F)) (w (α₂ : F))) := by
  haveI := subsingleton_of_card_eq_one hF
  set M := max (w (α₀ : F)) (w (α₂ : F))
  have hM1 : 1 ≤ M := (one_le_place hF w h2).trans (le_max_right _ _)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  let y : Fin 2 → 𝓞 F := ![α₀, α₂]
  have hy0 : y ≠ 0 := fun h => h2 (by simpa [y] using congrFun h 1)
  have hyF : (fun i => ((y i : 𝓞 F) : F)) = ![(α₀ : F), α₂] := by
    funext i; fin_cases i <;> rfl
  have hyF0 : (fun i => ((y i : 𝓞 F) : F)) ≠ 0 := by
    intro h
    apply h2
    have := congrFun h 1
    simpa [y] using this
  have hfin := NumberField.absNorm_mul_finprod_finitePlace_eq_one (K := F) hy0
  have hfin' : ∏ᶠ v : FinitePlace F, ⨆ i, v (((y i : 𝓞 F)) : F) ≤ 1 := by
    have hN : (1 : ℝ) ≤ ((span (Set.range y)).absNorm : ℝ) := by
      have : (span (Set.range y)).absNorm ≠ 0 := by
        intro h0
        rw [h0, Nat.cast_zero, zero_mul] at hfin
        exact zero_ne_one hfin
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
    by_contra hc
    push Not at hc
    have := mul_lt_mul' hN hc zero_le_one (by linarith)
    rw [one_mul] at this
    linarith
  have hinf : (∏ v : InfinitePlace F, (⨆ i, v (((y i : 𝓞 F)) : F)) ^ v.mult) ≤
      M ^ finrank ℚ F := by
    rw [Fintype.prod_subsingleton _ w, mult_eq_finrank hF w]
    gcongr
    · exact Real.iSup_nonneg_of_nonnegHomClass ..
    · refine ciSup_le fun i => ?_
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
  have hmh : Height.mulHeight₁ x ≤ M ^ finrank ℚ F := by
    rw [hx, Height.mulHeight₁_div_eq_mulHeight, ← hyF, NumberField.mulHeight_eq hyF0]
    calc _ ≤ M ^ finrank ℚ F * 1 := by
          refine mul_le_mul hinf hfin' (finprod_nonneg fun _ => Real.iSup_nonneg_of_nonnegHomClass ..)
            (by positivity)
      _ = _ := mul_one _
  have hlog : Height.logHeight₁ x ≤ finrank ℚ F * Real.log M := by
    rw [Height.logHeight₁_eq_log_mulHeight₁, ← Real.log_pow]
    exact Real.log_le_log (Height.mulHeight₁_pos x) hmh
  unfold ht
  rw [div_le_iff₀ hd]
  linarith

/-- If `(α) = 𝔡 𝔞` and `v ∤ 𝔞`, then `v(α) = exp(-mult_v 𝔡)`. -/
theorem intValuation_eq_of_not_dvd (v : HeightOneSpectrum (𝓞 F)) {𝔡 𝔞 : Ideal (𝓞 F)} (h𝔡 : 𝔡 ≠ 0)
    {α : 𝓞 F} (hα : span {α} = 𝔡 * 𝔞) (ha : ¬ v.asIdeal ∣ 𝔞) :
    v.intValuation α = WithZero.exp (-((multiplicity v.asIdeal 𝔡 : ℕ) : ℤ)) := by
  have hp := prime_asIdeal v
  have hfin : FiniteMultiplicity v.asIdeal 𝔡 :=
    FiniteMultiplicity.of_not_isUnit (by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top) h𝔡
  have hd : emultiplicity v.asIdeal 𝔡 = multiplicity v.asIdeal 𝔡 := hfin.emultiplicity_eq_multiplicity
  have ha0 : emultiplicity v.asIdeal 𝔞 = 0 := emultiplicity_eq_zero.mpr ha
  have he : emultiplicity v.asIdeal (span {α}) = multiplicity v.asIdeal 𝔡 := by
    rw [hα, emultiplicity_mul hp, hd, ha0, add_zero]
  exact le_antisymm ((v.intValuation_le_exp_iff_le_emultiplicity).mpr he.ge)
    ((v.exp_le_intValuation_iff_emultiplicity_le).mpr he.le)

theorem not_dvd_of_coprime (v : HeightOneSpectrum (𝓞 F)) {I J : Ideal (𝓞 F)} (h : IsCoprime I J)
    (hI : v.asIdeal ∣ I) : ¬ v.asIdeal ∣ J := by
  intro hJ
  rw [Ideal.isCoprime_iff_sup_eq] at h
  have : I ⊔ J ≤ v.asIdeal := sup_le (Ideal.le_of_dvd hI) (Ideal.le_of_dvd hJ)
  rw [h, top_le_iff] at this
  exact v.isPrime.ne_top this

theorem valuation_coe (v : HeightOneSpectrum (𝓞 F)) (r : 𝓞 F) :
    v.valuation F (r : F) = v.intValuation r := by
  rw [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap]

/-- **The triple of a point.** -/
theorem exists_triple (hF : Fintype.card (InfinitePlace F) = 1) (x : F) (h0 : x ≠ 0) (h1 : x ≠ 1) :
    Nonempty (NFTriple x) := by
  classical
  haveI := subsingleton_of_card_eq_one hF
  obtain ⟨n, hn, a, hna, -⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  set 𝔫 : Ideal (𝓞 F) := span {(n : 𝓞 F), a} with h𝔫
  have hn𝔫 : span {(n : 𝓞 F)} ≤ 𝔫 := span_mono (by simp)
  obtain ⟨𝔟, h𝔟⟩ := dvd_iff_le.mpr hn𝔫
  have hn0 : (n : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnF : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h𝔟0 : 𝔟 ≠ ⊥ := by
    rintro rfl
    rw [mul_bot, span_singleton_eq_bot] at h𝔟
    exact hn0 h𝔟
  obtain ⟨μ, 𝔠, hμ0, hμ, h𝔠⟩ := exists_mem_mul_absNorm_le hF 𝔟 h𝔟0
  have hμa : μ * a ∈ span {(n : 𝓞 F)} := by
    have hle : span {μ * a} ≤ span {(n : 𝓞 F)} := by
      rw [← span_singleton_mul_span_singleton, hμ, h𝔟]
      calc 𝔟 * 𝔠 * span {a} ≤ 𝔟 * span {a} := Ideal.mul_mono_left Ideal.mul_le_left
        _ ≤ 𝔟 * 𝔫 := Ideal.mul_mono_right (span_mono (by simp [𝔫]))
        _ = 𝔫 * 𝔟 := mul_comm _ _
    exact hle (mem_span_singleton_self _)
  obtain ⟨α₀, hα₀⟩ := mem_span_singleton'.mp hμa
  have hμF : (μ : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hμ0
  have hα₀F : (α₀ : F) = μ * x := by
    have h : (α₀ : F) * (n : F) = (μ : F) * (a : F) := by
      have := congrArg (algebraMap (𝓞 F) F) hα₀
      rwa [map_mul, map_mul, map_natCast] at this
    rw [← hna] at h
    apply mul_right_cancel₀ hnF
    rw [h]; ring
  have hxF : x = (α₀ : F) / μ := by rw [hα₀F]; field_simp
  -- the triple
  let t : Fin 3 → 𝓞 F := ![α₀, μ - α₀, μ]
  have ht0 : t 0 = α₀ := rfl
  have ht1 : t 1 = μ - α₀ := rfl
  have ht2 : t 2 = μ := rfl
  have hne : ∀ i, t i ≠ 0 := by
    intro i
    fin_cases i
    · change α₀ ≠ 0
      intro h
      have : (α₀ : F) = 0 := by rw [h]; rfl
      rw [hα₀F] at this
      exact mul_ne_zero hμF h0 this
    · change μ - α₀ ≠ 0
      intro h
      have : ((μ - α₀ : 𝓞 F) : F) = 0 := by rw [h]; rfl
      rw [show ((μ - α₀ : 𝓞 F) : F) = (μ : F) - α₀ from map_sub (algebraMap (𝓞 F) F) μ α₀] at this
      rw [hα₀F, show (μ : F) - μ * x = μ * (1 - x) by ring] at this
      exact mul_ne_zero hμF (sub_ne_zero.mpr (Ne.symm h1)) this
    · exact hμ0
  set 𝔡 : Ideal (𝓞 F) := span {α₀, μ} with h𝔡
  -- `𝔡 = 𝔠`
  have h𝔡𝔠 : 𝔡 = 𝔠 := by
    have hL : span {(n : 𝓞 F)} * 𝔡 = span {μ * a, μ * n} := by
      rw [h𝔡, span_mul_span', Set.singleton_mul, Set.image_insert_eq, Set.image_singleton]
      congr 2
      · rw [mul_comm, hα₀]
      · rw [mul_comm]
    have hR : span {μ * a, μ * n} = span {(n : 𝓞 F)} * 𝔠 := by
      rw [← Set.image_pair (μ * ·), ← Set.singleton_mul, ← span_mul_span', hμ, Set.pair_comm,
        ← h𝔫, mul_assoc, mul_comm 𝔠, ← mul_assoc, mul_comm 𝔟, ← h𝔟]
    have hn' : span {(n : 𝓞 F)} ≠ 0 := by
      rw [Ne, Ideal.zero_eq_bot, span_singleton_eq_bot]; exact hn0
    exact mul_left_cancel₀ hn' (hL.trans hR)
  have hmem : ∀ i, t i ∈ 𝔡 := by
    intro i
    fin_cases i
    · exact subset_span (by simp [t])
    · exact sub_mem (subset_span (by simp)) (subset_span (by simp))
    · exact subset_span (by simp [t])
  have hdvd : ∀ i, ∃ 𝔞 : Ideal (𝓞 F), span {t i} = 𝔡 * 𝔞 := fun i =>
    dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr (hmem i))
  choose 𝔞 h𝔞 using hdvd
  have h𝔡0 : 𝔡 ≠ 0 := by
    intro h
    have := h𝔞 2
    rw [h, zero_mul, Ideal.zero_eq_bot, span_singleton_eq_bot] at this
    exact hμ0 this
  have hsup : ∀ i j, i ≠ j → 𝔡 ≤ span {t i} ⊔ span {t j} := by
    intro i j hij
    rw [h𝔡, span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    have hi : t i ∈ span {t i} ⊔ span {t j} := mem_sup_left (mem_span_singleton_self _)
    have hj : t j ∈ span {t i} ⊔ span {t j} := mem_sup_right (mem_span_singleton_self _)
    fin_cases i <;> fin_cases j <;> simp only [Fin.isValue] at hij hi hj ⊢ <;>
      first
      | exact absurd rfl hij
      | exact ⟨hi, by simpa [t] using add_mem hi hj⟩
      | exact ⟨hi, hj⟩
      | exact ⟨by simpa [t] using sub_mem hj hi, hj⟩
      | exact ⟨hj, by simpa [t] using add_mem hj hi⟩
      | exact ⟨hj, hi⟩
      | exact ⟨by simpa [t] using sub_mem hi hj, hi⟩
  have hcop : Pairwise fun i j => IsCoprime (𝔞 i) (𝔞 j) := by
    intro i j hij
    rw [Ideal.isCoprime_iff_sup_eq]
    have h1 : 𝔡 * (𝔞 i ⊔ 𝔞 j) = 𝔡 * ⊤ := by
      rw [Ideal.mul_sup, ← h𝔞, ← h𝔞, Ideal.mul_top]
      exact le_antisymm (sup_le ((span_singleton_le_iff_mem _).mpr (hmem i))
        ((span_singleton_le_iff_mem _).mpr (hmem j))) (hsup i j hij)
    exact mul_left_cancel₀ h𝔡0 h1
  -- the radical
  have hrad : ∑ i, ∑ v ∈ primesOf (𝔞 i), Real.log (absNorm v.asIdeal : ℝ) ≤
      finrank ℚ F * logarithmicRadical x := by
    have h𝔞0 : ∀ i, 𝔞 i ≠ 0 := by
      intro i h
      have := h𝔞 i
      rw [h, mul_zero, Ideal.zero_eq_bot, span_singleton_eq_bot] at this
      exact hne i this
    let T := Finset.univ.biUnion fun i => primesOf (𝔞 i)
    have hdisj : (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
        fun i => primesOf (𝔞 i) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro v hvi hvj
      exact not_dvd_of_coprime v (hcop hij) ((mem_primesOf (h𝔞0 i)).mp hvi)
        ((mem_primesOf (h𝔞0 j)).mp hvj)
    have hsum : ∑ i, ∑ v ∈ primesOf (𝔞 i), Real.log (absNorm v.asIdeal : ℝ) =
        ∑ v ∈ T, Real.log (absNorm v.asIdeal : ℝ) := (Finset.sum_biUnion hdisj).symm
    -- the set of the radical is `T`
    have hT : {v : HeightOneSpectrum (𝓞 F) |
        v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1} = ↑T := by
      ext v
      rw [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_biUnion]
      simp only [Finset.mem_univ, true_and]
      have hx1 : x - 1 = -((μ - α₀ : 𝓞 F) : F) / μ := by
        rw [hxF]; push_cast; field_simp; ring
      have hval : ∀ r : 𝓞 F, v.valuation F (r : F) = v.intValuation r := valuation_coe v
      have hμv : v.intValuation μ ≠ 0 := v.intValuation_ne_zero μ hμ0
      constructor
      · intro hP
        by_contra hnot
        have hnot : ∀ i, v ∉ primesOf (𝔞 i) := fun i hi => hnot ⟨i, hi⟩
        have hnd : ∀ i, ¬ v.asIdeal ∣ 𝔞 i := fun i h => hnot i ((mem_primesOf (h𝔞0 i)).mpr h)
        have e0 := intValuation_eq_of_not_dvd v h𝔡0 (h𝔞 0) (hnd 0)
        have e1 := intValuation_eq_of_not_dvd v h𝔡0 (h𝔞 1) (hnd 1)
        have e2 := intValuation_eq_of_not_dvd v h𝔡0 (h𝔞 2) (hnd 2)
        rw [ht0] at e0; rw [ht1] at e1; rw [ht2] at e2
        rcases hP with hP | hP
        · apply hP
          rw [hxF, map_div₀, hval, hval, e0, e2, div_self]
          rw [← e2]; exact hμv
        · apply hP
          rw [hx1, map_div₀, Valuation.map_neg, hval, hval, e1, e2, div_self]
          rw [← e2]; exact hμv
      · rintro ⟨i, hi⟩
        have hvi := (mem_primesOf (h𝔞0 i)).mp hi
        fin_cases i
        · left
          have hlt := intValuation_lt_of_dvd v h𝔡0 (h𝔞 0) (h𝔞 2) hvi
            (not_dvd_of_coprime v (hcop (by decide)) hvi)
          rw [ht0, ht2] at hlt
          rw [hxF, map_div₀, hval, hval]
          intro h
          rw [div_eq_one_iff_eq hμv] at h
          exact (ne_of_lt hlt) h
        · right
          have hlt := intValuation_lt_of_dvd v h𝔡0 (h𝔞 1) (h𝔞 2) hvi
            (not_dvd_of_coprime v (hcop (by decide)) hvi)
          rw [ht1, ht2] at hlt
          rw [hx1, map_div₀, Valuation.map_neg, hval, hval]
          intro h
          rw [div_eq_one_iff_eq hμv] at h
          exact (ne_of_lt hlt) h
        · left
          have hlt := intValuation_lt_of_dvd v h𝔡0 (h𝔞 2) (h𝔞 0) hvi
            (not_dvd_of_coprime v (hcop (by decide)) hvi)
          rw [ht0, ht2] at hlt
          rw [hxF, map_div₀, hval, hval]
          intro h
          rw [div_eq_one_iff_eq hμv] at h
          exact (ne_of_lt hlt) h.symm
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    unfold logarithmicRadical
    rw [mul_div_cancel₀ _ hd.ne', hsum]
    change _ ≤ ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
        v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}, Real.log (absNorm v.asIdeal : ℝ)
    rw [hT, finsum_mem_coe_finset]
  -- the height
  have hht : ∃ i, ∀ w : InfinitePlace F, ht x ≤ Real.log (w (t i : F)) := by
    obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hb := ht_le_log_max hF w₀ hμ0 hxF
    rcases le_total (w₀ (α₀ : F)) (w₀ (μ : F)) with h | h
    · refine ⟨2, fun w => ?_⟩
      rw [Subsingleton.elim w w₀, ht2]
      rwa [max_eq_right h] at hb
    · refine ⟨0, fun w => ?_⟩
      rw [Subsingleton.elim w w₀, ht0]
      rwa [max_eq_left h] at hb
  have hadd : t 0 + t 1 = t 2 := by simp [t]
  have hdle : (absNorm 𝔡 : ℝ) ≤ √|(discr F : ℝ)| := by rw [h𝔡𝔠]; exact h𝔠
  exact ⟨⟨t, hne, hadd, 𝔡, 𝔞, h𝔞, hcop, hdle, hht, hrad⟩⟩

/-- **The triple with its smallest entry first** (relabelled with a sign). -/
theorem exists_triple_small (hF : Fintype.card (InfinitePlace F) = 1) (x : F) (h0 : x ≠ 0)
    (h1 : x ≠ 1) :
    ∃ t : NFTriple x, ∀ w : InfinitePlace F, w (t.a 0 : F) ≤ w (t.a 1 : F) ∧
      w (t.a 0 : F) ≤ w (t.a 2 : F) := by
  classical
  haveI := subsingleton_of_card_eq_one hF
  obtain ⟨t⟩ := exists_triple hF x h0 h1
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have hall : ∀ (P : InfinitePlace F → Prop), P w₀ → ∀ w, P w := fun P h w => by
    rwa [Subsingleton.elim w w₀]
  have hrad3 : ∀ (f : Ideal (𝓞 F) → ℝ), ∑ i, f (t.𝔞 i) = f (t.𝔞 0) + f (t.𝔞 1) + f (t.𝔞 2) :=
    fun f => Fin.sum_univ_three _
  -- which entry is smallest at `w₀`
  by_cases h01 : w₀ (t.a 0 : F) ≤ w₀ (t.a 1 : F) ∧ w₀ (t.a 0 : F) ≤ w₀ (t.a 2 : F)
  · exact ⟨t, hall _ h01⟩
  by_cases h10 : w₀ (t.a 1 : F) ≤ w₀ (t.a 0 : F) ∧ w₀ (t.a 1 : F) ≤ w₀ (t.a 2 : F)
  · -- swap `0` and `1`
    let pm : Fin 3 → Fin 3 := ![1, 0, 2]
    have hpm : Function.Injective pm := by decide
    refine ⟨⟨fun i => t.a (pm i), fun i => t.ne _, ?_, t.𝔡, fun i => t.𝔞 (pm i),
      fun i => t.span_eq _, fun i j hij => t.cop (hpm.ne hij), t.d_le, ?_, ?_⟩, hall _ ?_⟩
    · simp only [pm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      rw [add_comm]; exact t.add
    · obtain ⟨i, hi⟩ := t.ht_le
      exact ⟨pm i, by fin_cases i <;> simpa [pm] using hi⟩
    · have := t.rad
      rw [Fin.sum_univ_three] at this ⊢
      simp only [pm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      linarith
    · simp only [pm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      exact ⟨h10.1, h10.2⟩
  · -- `a 2` is smallest: `a 2 + (-a 0) = a 1`
    have h2 : w₀ (t.a 2 : F) ≤ w₀ (t.a 0 : F) ∧ w₀ (t.a 2 : F) ≤ w₀ (t.a 1 : F) := by
      push Not at h01 h10
      rcases le_total (w₀ (t.a 0 : F)) (w₀ (t.a 1 : F)) with h' | h'
      · have := h01 h'; exact ⟨this.le, this.le.trans h'⟩
      · have := h10 h'; exact ⟨this.le.trans h', this.le⟩
    let pm : Fin 3 → Fin 3 := ![2, 0, 1]
    have hpm : Function.Injective pm := by decide
    let a' : Fin 3 → 𝓞 F := ![t.a 2, -t.a 0, t.a 1]
    have hwa : ∀ (w : InfinitePlace F) i, w (a' i : F) = w (t.a (pm i) : F) := by
      intro w i
      fin_cases i
      · rfl
      · show w ((-t.a 0 : 𝓞 F) : F) = w (t.a 0 : F)
        rw [show ((-t.a 0 : 𝓞 F) : F) = -((t.a 0 : 𝓞 F) : F) from map_neg (algebraMap (𝓞 F) F) _]
        exact AbsoluteValue.map_neg _ _
      · rfl
    refine ⟨⟨a', ?_, ?_, t.𝔡, fun i => t.𝔞 (pm i), ?_, fun i j hij => t.cop (hpm.ne hij), t.d_le,
      ?_, ?_⟩, hall _ ?_⟩
    · intro i; fin_cases i <;> simp [a', t.ne]
    · simp only [a', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      rw [← t.add]; ring
    · intro i
      fin_cases i
      · exact t.span_eq 2
      · show span {-t.a 0} = t.𝔡 * t.𝔞 0
        rw [span_singleton_neg]; exact t.span_eq 0
      · exact t.span_eq 1
    · obtain ⟨i, hi⟩ := t.ht_le
      refine ⟨![1, 2, 0] i, fun w => ?_⟩
      rw [hwa]
      fin_cases i <;> simpa [pm] using hi w
    · have := t.rad
      rw [Fin.sum_univ_three] at this ⊢
      simp only [pm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      linarith
    · rw [hwa, hwa, hwa]
      simp only [pm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      exact h2

end RH.NumberFieldAbc

#print axioms RH.NumberFieldAbc.exists_triple_small
