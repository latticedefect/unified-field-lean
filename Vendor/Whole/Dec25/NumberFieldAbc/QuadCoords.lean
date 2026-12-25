import Vendor.Whole.Dec25.NumberFieldAbc.QuadraticNorm
import Vendor.Whole.Dec25.NumberFieldAbc.TripleNF
import Vendor.Whole.Dec25.NumberFieldAbc.FormR
import OAI.NumberTheory.ABC.Rational.ProbesDigits
import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Coordinates and digits over a field with one infinite place

Step 3 of the number-field form of OpenAI's `build` (`NOTES.md`).

* `Frame F`: an integral basis `1, ω` of `𝓞 F` (`ω = 0` in degree `1`) with `ω² = t ω − n`, integer coordinates
  `z = p + q ω` bounded by `C · w(z)`, `|ω|, |t|, |n| ≤ C`, and `log C ≤ 20 (1 + log |disc F|)`.
  - `frameOne`: degree `1` (`ω = 0`).
  - `frameTwo`: imaginary quadratic. `ω` is an element of `𝓞 F \ ℤ` with the smallest `|disc(1, ω)|`: then
    `𝓞 F = ℤ + ℤ ω` (a smaller discriminant would come from `z − ⌊q₀⌋ − ⌊q₁⌋ ω`, by
    `Algebra.discr_of_matrix_vecMul`), translated so that `|Tr ω| ≤ 1`. Its size is bounded through Mathlib's
    primitive element of Hermite's theorem (`exists_primitive_element_lt_of_isComplex`, `boundOfDiscBdd`).
  - `frameOfCard`: the frame at one infinite place.
* `frameForm`: the digit form over a frame, OpenAI's `digitForm` with two digit strings per factor
  (`D(z_{·,0}) + ω D(z_{·,1})`, `Digits.poly`).
* `exists_frameRecord`: the encoding of prescribed factor values by a code and an integer point (OpenAI's
  `exists_record`, digits with signs).
-/

set_option autoImplicit false

noncomputable section

open Real NumberField NumberField.InfinitePlace Module Ideal IsDedekindDomain Polynomial Matrix
open scoped NNReal IntermediateField

namespace RH.NumberFieldAbc

variable {F : Type} [Field F] [NumberField F]

/-- An integral basis `1, ω` with controlled sizes, at one infinite place. -/
structure Frame (F : Type) [Field F] [NumberField F] where
  ω : 𝓞 F
  t : ℤ
  n : ℤ
  sq : ω * ω = (t : 𝓞 F) * ω - (n : 𝓞 F)
  C : ℝ
  two_le_C : 2 ≤ C
  ω_le : ∀ w : InfinitePlace F, w (ω : F) ≤ C
  t_le : |(t : ℝ)| ≤ C
  n_le : |(n : ℝ)| ≤ C
  coord : ∀ z : 𝓞 F, ∃ p q : ℤ, z = (p : 𝓞 F) + (q : 𝓞 F) * ω ∧
    ∀ w : InfinitePlace F, |(p : ℝ)| ≤ C * w (z : F) ∧ |(q : ℝ)| ≤ C * w (z : F)
  indep : ∀ p q : ℤ, 0 < p → 0 ≤ q → ((p : 𝓞 F) + (q : 𝓞 F) * ω) ≠ 0
  log_C : Real.log C ≤ 20 * (1 + Real.log |(discr F : ℝ)|)

/-! ## Degree one -/

theorem exists_int_eq_of_finrank_one (h1 : finrank ℚ F = 1) (z : 𝓞 F) : ∃ m : ℤ, z = m := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : F) one_ne_zero).mp h1 (z : F)
  by_contra hne
  push Not at hne
  exact coe_ne_algebraMap_of_ne_int hne c (by rw [← hc, Algebra.smul_def, mul_one])

theorem place_intCast (w : InfinitePlace F) (m : ℤ) : w ((m : 𝓞 F) : F) = |(m : ℝ)| := by
  rw [show ((m : 𝓞 F) : F) = (m : F) by simp, InfinitePlace.map_intCast, Int.norm_eq_abs]

theorem log_two_le_disc : Real.log 2 ≤ 20 * (1 + Real.log |(discr F : ℝ)|) := by
  have h1 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have h2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; norm_num at this; linarith
  linarith

/-- The frame in degree `1`: `ω = 0`. -/
def frameOne (h1 : finrank ℚ F = 1) : Frame F where
  ω := 0
  t := 0
  n := 0
  sq := by simp
  C := 2
  two_le_C := le_rfl
  ω_le w := by simp
  t_le := by simp
  n_le := by simp
  coord z := by
    obtain ⟨m, rfl⟩ := exists_int_eq_of_finrank_one h1 z
    refine ⟨m, 0, by simp, fun w => ⟨?_, ?_⟩⟩
    · rw [place_intCast]
      nlinarith [abs_nonneg (m : ℝ)]
    · simp only [Int.cast_zero, abs_zero]
      positivity
  indep p q hp _ := by
    simp only [mul_zero, add_zero, ne_eq, Int.cast_eq_zero]
    omega
  log_C := log_two_le_disc

/-! ## Imaginary quadratic fields -/

section Two

variable (h2 : finrank ℚ F = 2) (hc : IsTotallyComplex F)
include h2

/-- The discriminant of `1, z` is an integer. -/
theorem exists_disc_int {z : 𝓞 F} (hz : ∀ n : ℤ, z ≠ n) :
    ∃ d : ℤ, Algebra.discr ℚ (basisOneCoe h2 hz) = d := by
  have hint : ∀ i, IsIntegral ℤ (basisOneCoe h2 hz i) := by
    intro i
    simp only [coe_basisOneCoe]
    fin_cases i
    · simpa using (isIntegral_one : IsIntegral ℤ (1 : F))
    · simpa using RingOfIntegers.isIntegral_coe z
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.discr_isIntegral ℚ hint)
  exact ⟨d, by rw [← hd]; rfl⟩

/-- The discriminant of `1, z` for `z = a + b β`: `b² disc(1, β)`. -/
theorem discr_affine {z β : 𝓞 F} (hz : ∀ n : ℤ, z ≠ n) (hβ : ∀ n : ℤ, β ≠ n) {a b : ℚ}
    (hzab : (z : F) = algebraMap ℚ F a + algebraMap ℚ F b * β) :
    Algebra.discr ℚ (basisOneCoe h2 hz) = b ^ 2 * Algebra.discr ℚ (basisOneCoe h2 hβ) := by
  let P : Matrix (Fin 2) (Fin 2) ℚ := !![1, a; 0, b]
  have hb : ⇑(basisOneCoe h2 hz) = ⇑(basisOneCoe h2 hβ) ᵥ* P.map (algebraMap ℚ F) := by
    rw [coe_basisOneCoe, coe_basisOneCoe]
    funext j
    fin_cases j
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, P]
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, P, hzab, mul_comm]
  rw [hb, Algebra.discr_of_matrix_vecMul]
  simp [P, Matrix.det_fin_two]

theorem trace_coe_int (z : 𝓞 F) : ∃ m : ℤ, Algebra.trace ℚ F (z : F) = m := by
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_trace (R := ℤ) (L := ℚ) (RingOfIntegers.isIntegral_coe z))
  exact ⟨m, by rw [← hm]; rfl⟩

theorem norm_coe_int (z : 𝓞 F) : ∃ m : ℤ, Algebra.norm ℚ (z : F) = m := by
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_norm ℚ (R := ℤ) (RingOfIntegers.isIntegral_coe z))
  exact ⟨m, by rw [← hm]; rfl⟩

include hc

theorem card_one_of_two : Fintype.card (InfinitePlace F) = 1 := by
  have h0 : nrRealPlaces F = 0 := nrRealPlaces_eq_zero_iff.mpr hc
  have h1 := card_eq_nrRealPlaces_add_nrComplexPlaces (K := F)
  have h3 := card_add_two_mul_card_eq_rank (K := F)
  omega

theorem norm_eq_sq (w : InfinitePlace F) (z : 𝓞 F) :
    |((Algebra.norm ℚ (z : F) : ℚ) : ℝ)| = w (z : F) ^ 2 := by
  rw [abs_norm_eq_pow (card_one_of_two h2 hc) w, h2]

/-- `|Tr z| ≤ 2 w(z)` for integers `z`. -/
theorem abs_trace_le (w : InfinitePlace F) (z : 𝓞 F) :
    |((Algebra.trace ℚ F (z : F) : ℚ) : ℝ)| ≤ 2 * w (z : F) := by
  by_cases hz : ∀ n : ℤ, z ≠ n
  · have h := abs_discr_add_trace_sq_le h2 hc hz
    have hD : (0 : ℚ) ≤ |((discr F : ℤ) : ℚ)| := abs_nonneg _
    have hN : Algebra.trace ℚ F (z : F) ^ 2 ≤ |Algebra.norm ℚ (z : F)| * 4 := by
      nlinarith [le_abs_self (Algebra.norm ℚ (z : F))]
    have hN' : ((Algebra.trace ℚ F (z : F) : ℚ) : ℝ) ^ 2 ≤ (2 * w (z : F)) ^ 2 := by
      rw [mul_pow, ← norm_eq_sq h2 hc w z]
      have := (Rat.cast_le (K := ℝ)).mpr hN
      push_cast at this
      linarith
    exact abs_le_of_sq_le_sq' hN' (by positivity) |> fun h => abs_le.mpr h
  · push Not at hz
    obtain ⟨m, rfl⟩ := hz
    have : Algebra.trace ℚ F ((m : 𝓞 F) : F) = 2 * m := by
      rw [show ((m : 𝓞 F) : F) = algebraMap ℚ F (m : ℚ) by simp, Algebra.trace_algebraMap, h2]
      simp [mul_comm]
    rw [this, place_intCast]
    push_cast
    rw [abs_mul]
    simp

end Two

/-! ### The size of Hermite's bound -/

theorem pow_rankOfDiscrBdd_le (N : ℕ) (hN : 1 ≤ N) :
    (2 : ℝ) ^ hermiteTheorem.rankOfDiscrBdd N ≤ 9 / 2 * N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpi : (2 : ℝ) ≤ 3 * π / 4 := by linarith [Real.pi_gt_three]
  have hl2 : Real.log 2 ≤ Real.log (3 * π / 4) := Real.log_le_log (by norm_num) hpi
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlpi : 0 < Real.log (3 * π / 4) := lt_of_lt_of_le hl2' hl2
  set y := Real.log ((9 / 4 : ℝ) * N) / Real.log (3 * π / 4) with hy
  have hlogN : 0 ≤ Real.log ((9 / 4 : ℝ) * N) := Real.log_nonneg (by nlinarith)
  have hy0 : 0 ≤ y := div_nonneg hlogN hlpi.le
  have hfl : (2 : ℝ) ^ ⌊y⌋₊ ≤ 9 / 4 * N := by
    have h1 : (2 : ℝ) ^ ⌊y⌋₊ ≤ (2 : ℝ) ^ y := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hy0)
    have h2 : (2 : ℝ) ^ y ≤ 9 / 4 * N := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      have : Real.log 2 * y ≤ Real.log ((9 / 4 : ℝ) * N) := by
        rw [hy, mul_div_assoc', div_le_iff₀ hlpi]
        nlinarith
      calc Real.exp (Real.log 2 * y) ≤ Real.exp (Real.log ((9 / 4 : ℝ) * N)) := Real.exp_le_exp.mpr this
        _ = 9 / 4 * N := Real.exp_log (by positivity)
    exact h1.trans h2
  unfold hermiteTheorem.rankOfDiscrBdd
  rcases le_total 1 ⌊y⌋₊ with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; norm_num; linarith

theorem boundOfDiscBdd_le (N : ℕ) (hN : 1 ≤ N) :
    ((hermiteTheorem.boundOfDiscBdd N : ℝ≥0) : ℝ) ≤ 6 * (N : ℝ) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs : Real.sqrt N ≤ N := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hp := pow_rankOfDiscrBdd_le N hN
  have hs0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have e : ((hermiteTheorem.boundOfDiscBdd N : ℝ≥0) : ℝ) =
      Real.sqrt N * 2 ^ hermiteTheorem.rankOfDiscrBdd N + 1 := by
    unfold hermiteTheorem.boundOfDiscBdd
    push_cast
    rfl
  rw [e]
  nlinarith

theorem one_le_boundOfDiscBdd (N : ℕ) : (1 : ℝ) ≤ ((hermiteTheorem.boundOfDiscBdd N : ℝ≥0) : ℝ) := by
  have : (1 : ℝ≥0) ≤ hermiteTheorem.boundOfDiscBdd N := by
    unfold hermiteTheorem.boundOfDiscBdd; exact le_add_self
  exact_mod_cast this

/-- `log (3 + B²) ≤ 20 (1 + log |disc F|)` for Hermite's bound `B`. -/
theorem log_frame_C_le :
    Real.log (3 + ((hermiteTheorem.boundOfDiscBdd (discr F).natAbs : ℝ≥0) : ℝ) ^ 2) ≤
      20 * (1 + Real.log |(discr F : ℝ)|) := by
  set N : ℕ := (discr F).natAbs with hNdef
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (by rw [hNdef]; exact Int.natAbs_ne_zero.mpr (discr_ne_zero F))
  set B := ((hermiteTheorem.boundOfDiscBdd N : ℝ≥0) : ℝ)
  have hBle := boundOfDiscBdd_le N hN1
  have hB1 := one_le_boundOfDiscBdd N
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hDN : |(discr F : ℝ)| = (N : ℝ) := by
    rw [hNdef, Nat.cast_natAbs, Int.cast_abs]
  rw [hDN]
  have hC : 3 + B ^ 2 ≤ 39 * (N : ℝ) ^ 4 := by
    have : B ^ 2 ≤ 36 * (N : ℝ) ^ 4 := by
      calc B ^ 2 ≤ (6 * (N : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hBle 2
        _ = 36 * (N : ℝ) ^ 4 := by ring
    have : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN1'
    linarith
  have h39 : Real.log 39 ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have e1 := Real.exp_one_gt_d9
    have e2 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e2]
    have h : (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    norm_num at h
    linarith
  calc Real.log (3 + B ^ 2) ≤ Real.log (39 * (N : ℝ) ^ 4) := Real.log_le_log (by positivity) hC
    _ = Real.log 39 + 4 * Real.log N := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    _ ≤ 20 * (1 + Real.log N) := by
        have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1'
        linarith

theorem trace_affine (h2 : finrank ℚ F = 2) (p q : ℤ) (β : 𝓞 F) :
    Algebra.trace ℚ F (((p : 𝓞 F) + (q : 𝓞 F) * β : 𝓞 F) : F) =
      2 * p + q * Algebra.trace ℚ F (β : F) := by
  have e : (((p : 𝓞 F) + (q : 𝓞 F) * β : 𝓞 F) : F) = algebraMap ℚ F (p : ℚ) + (q : ℚ) • (β : F) := by
    rw [Algebra.smul_def]; push_cast; simp
  rw [e, map_add, Algebra.trace_algebraMap, map_smul, h2, smul_eq_mul, nsmul_eq_mul]
  push_cast; ring

section Frame2

variable (h2 : finrank ℚ F = 2) (hc : IsTotallyComplex F)
include h2 hc

/-- The discriminant of `1, z` (`z ∉ ℤ`) is `−m` with `|D| ≤ m`. -/
theorem exists_disc_nat {z : 𝓞 F} (hz : ∀ n : ℤ, z ≠ n) :
    ∃ m : ℕ, Algebra.discr ℚ (basisOneCoe h2 hz) = -(m : ℚ) ∧ |((discr F : ℤ) : ℚ)| ≤ m := by
  obtain ⟨d, hd⟩ := exists_disc_int h2 hz
  have hle : Algebra.discr ℚ (basisOneCoe h2 hz) ≤ -|((discr F : ℤ) : ℚ)| := by
    rw [discr_basisOneCoe]
    have := abs_discr_add_trace_sq_le h2 hc hz
    linarith
  have h1 : (1 : ℚ) ≤ |((discr F : ℤ) : ℚ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  rw [hd] at hle
  have hd0 : d < 0 := by
    have : (d : ℚ) < 0 := by linarith
    exact_mod_cast this
  refine ⟨d.natAbs, ?_, ?_⟩
  · rw [hd, Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hd0), neg_neg]
  · rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (show (d : ℚ) < 0 by exact_mod_cast hd0)]
    linarith

/-- `m ≤ 4 w(z)²` when `disc(1, z) = −m`. -/
theorem disc_nat_le {z : 𝓞 F} (hz : ∀ n : ℤ, z ≠ n) {m : ℕ}
    (hm : Algebra.discr ℚ (basisOneCoe h2 hz) = -(m : ℚ)) (w : InfinitePlace F) :
    (m : ℝ) ≤ 4 * w (z : F) ^ 2 := by
  have hdd := discr_basisOneCoe h2 hz
  rw [hm] at hdd
  have key : (m : ℚ) ≤ 4 * |Algebra.norm ℚ (z : F)| := by
    nlinarith [sq_nonneg (Algebra.trace ℚ F (z : F)), le_abs_self (Algebra.norm ℚ (z : F))]
  have := (Rat.cast_le (K := ℝ)).mpr key
  push_cast at this
  rw [← norm_eq_sq h2 hc w z]
  exact this

/-- A non-rational integer of size controlled by Hermite's bound. -/
theorem exists_small_nonint :
    ∃ β : 𝓞 F, (∀ n : ℤ, β ≠ n) ∧ ∀ w : InfinitePlace F,
      w (β : F) ^ 2 ≤ 1 + ((hermiteTheorem.boundOfDiscBdd (discr F).natAbs : ℝ≥0) : ℝ) ^ 2 := by
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hw₀ : IsComplex w₀ := hc.isComplex w₀
  set N : ℕ := (discr F).natAbs with hNdef
  have hK : |discr F| ≤ (N : ℤ) := by rw [hNdef, Int.natCast_natAbs]
  have hB : mixedEmbedding.minkowskiBound F 1 <
      mixedEmbedding.convexBodyLT'Factor F * hermiteTheorem.boundOfDiscBdd N := by
    calc mixedEmbedding.minkowskiBound F 1 < hermiteTheorem.boundOfDiscBdd N :=
          hermiteTheorem.minkowskiBound_lt_boundOfDiscBdd hK
      _ = 1 * (hermiteTheorem.boundOfDiscBdd N : ENNReal) := by rw [one_mul]
      _ ≤ _ := by gcongr; exact_mod_cast mixedEmbedding.one_le_convexBodyLT'Factor F
  obtain ⟨β, hβtop, hβlt⟩ := mixedEmbedding.exists_primitive_element_lt_of_isComplex F hw₀ hB
  refine ⟨β, ?_, fun w => ?_⟩
  · rintro m rfl
    have hbot : ℚ⟮(((m : 𝓞 F) : F))⟯ = ⊥ := by
      rw [IntermediateField.adjoin_simple_eq_bot_iff]
      simpa using IntermediateField.intCast_mem (⊥ : IntermediateField ℚ F) m
    rw [hbot] at hβtop
    have := congrArg (fun K : IntermediateField ℚ F => finrank ℚ K) hβtop
    simp only [IntermediateField.finrank_bot, IntermediateField.finrank_top', h2] at this
    omega
  · have h0 : 0 ≤ w (β : F) := by positivity
    have := pow_le_pow_left₀ h0 (hβlt w).le 2
    rwa [Real.sq_sqrt (by positivity)] at this

/-- An element of `𝓞 F \ ℤ` with the smallest discriminant. -/
theorem exists_basis_min :
    ∃ (β₀ : 𝓞 F) (hβ₀ : ∀ n : ℤ, β₀ ≠ n) (m₀ : ℕ),
      Algebra.discr ℚ (basisOneCoe h2 hβ₀) = -(m₀ : ℚ) ∧
      ∀ (z : 𝓞 F) (hz : ∀ n : ℤ, z ≠ n) (m : ℕ), Algebra.discr ℚ (basisOneCoe h2 hz) = -(m : ℚ) →
        m₀ ≤ m := by
  classical
  obtain ⟨β₁, hβ₁, -⟩ := exists_small_nonint h2 hc
  let Q : ℕ → Prop := fun m => ∃ (z : 𝓞 F) (hz : ∀ n : ℤ, z ≠ n),
    Algebra.discr ℚ (basisOneCoe h2 hz) = -(m : ℚ)
  obtain ⟨m₁, hm₁, -⟩ := exists_disc_nat h2 hc hβ₁
  have hex : ∃ m, Q m := ⟨m₁, β₁, hβ₁, hm₁⟩
  obtain ⟨β₀, hβ₀, hd₀⟩ := Nat.find_spec hex
  exact ⟨β₀, hβ₀, Nat.find hex, hd₀, fun z hz m hm => Nat.find_min' hex ⟨z, hz, hm⟩⟩

/-- **`𝓞 F = ℤ + ℤ β₀`** for the element with the smallest discriminant. -/
theorem basis_rep {β₀ : 𝓞 F} (hβ₀ : ∀ n : ℤ, β₀ ≠ n) {m₀ : ℕ}
    (hd₀ : Algebra.discr ℚ (basisOneCoe h2 hβ₀) = -(m₀ : ℚ))
    (hmin : ∀ (z : 𝓞 F) (hz : ∀ n : ℤ, z ≠ n) (m : ℕ),
      Algebra.discr ℚ (basisOneCoe h2 hz) = -(m : ℚ) → m₀ ≤ m) (z : 𝓞 F) :
    ∃ p q : ℤ, z = (p : 𝓞 F) + (q : 𝓞 F) * β₀ := by
  set b := basisOneCoe h2 hβ₀
  have hz := b.sum_repr (z : F)
  rw [Fin.sum_univ_two, basisOneCoe_zero, basisOneCoe_one] at hz
  set q₀ := b.repr (z : F) 0
  set q₁ := b.repr (z : F) 1
  set z' : 𝓞 F := z - (⌊q₀⌋ : 𝓞 F) - (⌊q₁⌋ : 𝓞 F) * β₀ with hz'def
  have hz' : (z' : F) = algebraMap ℚ F (Int.fract q₀) + algebraMap ℚ F (Int.fract q₁) * β₀ := by
    have e : (z' : F) = (z : F) - (⌊q₀⌋ : F) - (⌊q₁⌋ : F) * β₀ := by
      rw [hz'def]; push_cast; rfl
    rw [e, ← hz, Algebra.smul_def, Algebra.smul_def, mul_one, Int.fract, Int.fract]
    simp only [map_sub, map_intCast]
    ring
  refine ⟨⌊q₀⌋, ⌊q₁⌋, ?_⟩
  suffices h0 : z' = 0 by
    rw [hz'def, sub_sub, sub_eq_zero] at h0
    exact h0
  by_cases hr : Int.fract q₁ = 0
  · rw [hr, map_zero, zero_mul, add_zero] at hz'
    by_cases hint : ∀ n : ℤ, z' ≠ n
    · exact absurd hz' (coe_ne_algebraMap_of_ne_int hint _)
    · push Not at hint
      obtain ⟨n, hn⟩ := hint
      have hq : ((n : ℤ) : ℚ) = Int.fract q₀ := by
        apply (algebraMap ℚ F).injective
        rw [← hz', hn]; simp
      have hf0 := Int.fract_nonneg q₀
      have hf1 := Int.fract_lt_one q₀
      have hn0 : n = 0 := by
        have h1 : (0 : ℚ) ≤ n := by rw [hq]; exact hf0
        have h2 : (n : ℚ) < 1 := by rw [hq]; exact hf1
        have : (0 : ℤ) ≤ n := by exact_mod_cast h1
        have : n < (1 : ℤ) := by exact_mod_cast h2
        omega
      rw [hn, hn0, Int.cast_zero]
  · exfalso
    have hint : ∀ n : ℤ, z' ≠ n := by
      intro n hn
      apply coe_ne_algebraMap_of_ne_int hβ₀ ((n - Int.fract q₀) / Int.fract q₁)
      have h := hz'
      rw [hn] at h
      have hr' : algebraMap ℚ F (Int.fract q₁) ≠ 0 := (_root_.map_ne_zero _).mpr hr
      rw [map_div₀, map_sub, eq_div_iff hr']
      rw [show (((n : 𝓞 F)) : F) = algebraMap ℚ F (n : ℚ) by simp] at h
      linear_combination -h
    have hd := discr_affine h2 hint hβ₀ hz'
    rw [hd₀] at hd
    obtain ⟨m', hm', -⟩ := exists_disc_nat h2 hc hint
    have hle := hmin z' hint m' hm'
    rw [hm'] at hd
    have hf0 : 0 < Int.fract q₁ := lt_of_le_of_ne (Int.fract_nonneg q₁) (Ne.symm hr)
    have hf1 := Int.fract_lt_one q₁
    have hm₀pos : (0 : ℚ) < m₀ := by
      obtain ⟨_, _, hD⟩ := exists_disc_nat h2 hc hβ₀
      have h1 : (1 : ℚ) ≤ |((discr F : ℤ) : ℚ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
      have : Algebra.discr ℚ (basisOneCoe h2 hβ₀) ≤ -|((discr F : ℤ) : ℚ)| := by
        rw [discr_basisOneCoe]
        have := abs_discr_add_trace_sq_le h2 hc hβ₀
        linarith
      rw [hd₀] at this
      linarith
    have hlt : (m' : ℚ) < m₀ := by
      have hsq : Int.fract q₁ ^ 2 < 1 := by nlinarith
      have : (m' : ℚ) = Int.fract q₁ ^ 2 * m₀ := by linarith
      rw [this]; nlinarith
    have : (m₀ : ℚ) ≤ m' := by exact_mod_cast hle
    linarith

/-- Coordinates in `1, ω` are bounded by `2 w(z)` when `|Tr ω| ≤ 1` and `disc(1, ω) = −m₀`, `m₀ ≥ 1`. -/
theorem coord_bound {ω : 𝓞 F} (hω : ∀ n : ℤ, ω ≠ n) {m₀ : ℕ} (hm₁ : 1 ≤ m₀)
    (hd : Algebra.discr ℚ (basisOneCoe h2 hω) = -(m₀ : ℚ)) {t : ℤ}
    (hTr : Algebra.trace ℚ F (ω : F) = t) (ht : |(t : ℝ)| ≤ 1) {z : 𝓞 F} {p q : ℤ}
    (hz : z = (p : 𝓞 F) + (q : 𝓞 F) * ω) (w : InfinitePlace F) :
    |(p : ℝ)| ≤ 2 * w (z : F) ∧ |(q : ℝ)| ≤ 2 * w (z : F) := by
  have hwz : 0 ≤ w (z : F) := by positivity
  have hTrz := abs_trace_le h2 hc w z
  have hq : |(q : ℝ)| ≤ 2 * w (z : F) := by
    by_cases hq0 : q = 0
    · rw [hq0]; simp only [Int.cast_zero, abs_zero]; positivity
    have hzint : ∀ n : ℤ, z ≠ n := by
      intro n hn
      apply coe_ne_algebraMap_of_ne_int hω (((n : ℚ) - p) / q)
      have hq' : algebraMap ℚ F (q : ℚ) ≠ 0 := (_root_.map_ne_zero _).mpr (by exact_mod_cast hq0)
      rw [map_div₀, map_sub, eq_div_iff hq']
      have h := congrArg (fun r : 𝓞 F => (r : F)) (hz.symm.trans hn)
      simp only [map_add, map_mul, map_intCast] at h
      simp only [map_intCast]
      linear_combination h
    have hzω : (z : F) = algebraMap ℚ F (p : ℚ) + algebraMap ℚ F (q : ℚ) * ω := by
      rw [hz]; simp
    have hdz := discr_affine h2 hzint hω hzω
    rw [hd] at hdz
    obtain ⟨mz, hmz, -⟩ := exists_disc_nat h2 hc hzint
    have hbound := disc_nat_le h2 hc hzint hmz w
    rw [hmz] at hdz
    have hmzv : (mz : ℝ) = (q : ℝ) ^ 2 * m₀ := by
      have : (mz : ℚ) = (q : ℚ) ^ 2 * m₀ := by linarith
      exact_mod_cast this
    have hm1 : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₁
    have : (q : ℝ) ^ 2 ≤ (2 * w (z : F)) ^ 2 := by nlinarith [sq_nonneg (q : ℝ)]
    exact abs_le_of_sq_le_sq' this (by positivity) |> fun h => abs_le.mpr h
  refine ⟨?_, hq⟩
  have hTr' : Algebra.trace ℚ F (z : F) = 2 * (p : ℚ) + q * t := by
    rw [hz, trace_affine h2, hTr]
  have hTrR : |2 * (p : ℝ) + q * t| ≤ 2 * w (z : F) := by
    have := hTrz
    rw [hTr'] at this
    push_cast at this ⊢
    exact this
  have hqt : |(q : ℝ) * t| ≤ 2 * w (z : F) := by
    rw [abs_mul]; nlinarith [abs_nonneg (q : ℝ), abs_nonneg (t : ℝ)]
  have h2p : |2 * (p : ℝ)| ≤ 4 * w (z : F) := by
    have := abs_sub (2 * (p : ℝ) + q * t) ((q : ℝ) * t)
    simp only [add_sub_cancel_right] at this
    linarith
  rw [abs_mul, abs_two] at h2p
  linarith

/-- **The frame of an imaginary quadratic field.** -/
theorem exists_frameTwo : Nonempty (Frame F) := by
  classical
  obtain ⟨β₁, hβ₁, hβ₁le⟩ := exists_small_nonint h2 hc
  obtain ⟨β₀, hβ₀, m₀, hd₀, hmin⟩ := exists_basis_min h2 hc
  set B := ((hermiteTheorem.boundOfDiscBdd (discr F).natAbs : ℝ≥0) : ℝ) with hBdef
  have hB1 := one_le_boundOfDiscBdd (discr F).natAbs
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  -- `1 ≤ m₀ ≤ 4 (1 + B²)`
  have hm₀1 : 1 ≤ m₀ := by
    obtain ⟨m, hm, hD⟩ := exists_disc_nat h2 hc hβ₀
    rw [hd₀] at hm
    have : (m₀ : ℚ) = m := by linarith
    have h1 : (1 : ℚ) ≤ |((discr F : ℤ) : ℚ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    have : (1 : ℚ) ≤ m₀ := by linarith
    exact_mod_cast this
  have hm₀le : (m₀ : ℝ) ≤ 4 * (1 + B ^ 2) := by
    obtain ⟨m₁, hm₁, -⟩ := exists_disc_nat h2 hc hβ₁
    have h1 := hmin β₁ hβ₁ m₁ hm₁
    have h2' := disc_nat_le h2 hc hβ₁ hm₁ w₀
    have : (m₀ : ℝ) ≤ m₁ := by exact_mod_cast h1
    nlinarith [hβ₁le w₀]
  -- the translation
  obtain ⟨τ, hτ⟩ := trace_coe_int h2 β₀
  set sh : ℤ := τ / 2
  set ω : 𝓞 F := β₀ - (sh : 𝓞 F) with hωdef
  have hωF : (ω : F) = algebraMap ℚ F (-(sh : ℚ)) + algebraMap ℚ F 1 * β₀ := by
    rw [hωdef]; push_cast; simp; ring
  have hω : ∀ n : ℤ, ω ≠ n := by
    intro n hn
    apply hβ₀ (n + sh)
    rw [Int.cast_add, ← hn, hωdef]; ring
  have hdiscω : Algebra.discr ℚ (basisOneCoe h2 hω) = -(m₀ : ℚ) := by
    rw [discr_affine h2 hω hβ₀ hωF, hd₀]; ring
  set t : ℤ := τ - 2 * sh with htdef
  have hTrω : Algebra.trace ℚ F (ω : F) = (t : ℚ) := by
    have e : (ω : F) = (β₀ : F) - algebraMap ℚ F (sh : ℚ) := by rw [hωdef]; push_cast; simp
    rw [e, map_sub, Algebra.trace_algebraMap, h2, hτ, htdef]
    push_cast; ring
  have ht01 : 0 ≤ t ∧ t ≤ 1 := by
    rw [htdef]
    constructor <;> omega
  have ht1 : |(t : ℝ)| ≤ 1 := by
    rw [abs_le]; constructor
    · have : (0 : ℝ) ≤ t := by exact_mod_cast ht01.1
      linarith
    · exact_mod_cast ht01.2
  obtain ⟨nω, hnω⟩ := norm_coe_int h2 ω
  have hNω : (nω : ℚ) = ((t : ℚ) ^ 2 + m₀) / 4 := by
    have := discr_basisOneCoe h2 hω
    rw [hdiscω, hTrω, hnω] at this
    linarith
  have hsq : ω * ω = (t : 𝓞 F) * ω - (nω : 𝓞 F) := by
    have h := sq_eq_of_minpoly h2 hω
    rw [← trace_coe_eq h2 hω, ← norm_coe_eq h2 hω, hTrω, hnω, map_intCast, map_neg,
      map_intCast] at h
    apply RingOfIntegers.coe_injective
    simp only [map_mul, map_sub, map_intCast]
    show (ω : F) * (ω : F) = (t : F) * (ω : F) - (nω : F)
    rw [← sq, h]; ring
  have hnωR : ((nω : ℤ) : ℝ) = ((t : ℝ) ^ 2 + m₀) / 4 := by
    have := congrArg (fun r : ℚ => (r : ℝ)) hNω
    push_cast at this; exact this
  have ht2 : (t : ℝ) ^ 2 ≤ 1 := by
    have h := abs_le.mp ht1
    nlinarith
  have hnω0 : (0 : ℝ) ≤ (nω : ℝ) := by rw [hnωR]; positivity
  have hNωR : ((nω : ℤ) : ℝ) ≤ 2 + B ^ 2 := by rw [hnωR]; linarith
  have hwω : ∀ w : InfinitePlace F, w (ω : F) ^ 2 = (nω : ℝ) := by
    intro w
    rw [← norm_eq_sq h2 hc w ω, hnω, Rat.cast_intCast, abs_of_nonneg hnω0]
  refine ⟨⟨ω, t, nω, hsq, 3 + B ^ 2, by nlinarith, ?_, by linarith, ?_, ?_, ?_, ?_⟩⟩
  · intro w
    have h := hwω w
    have h0 : 0 ≤ w (ω : F) := by positivity
    nlinarith
  · rw [abs_of_nonneg hnω0]; linarith
  · intro z
    obtain ⟨p, q, hpq⟩ := basis_rep h2 hc hβ₀ hd₀ hmin z
    have e : z = ((p + q * sh : ℤ) : 𝓞 F) + (q : 𝓞 F) * ω := by rw [hpq, hωdef]; push_cast; ring
    refine ⟨p + q * sh, q, e, fun w => ?_⟩
    have h := coord_bound h2 hc hω hm₀1 hdiscω hTrω ht1 e w
    have hwz : 0 ≤ w (z : F) := by positivity
    constructor <;> nlinarith [h.1, h.2]
  · intro p q hp hq h
    rcases hq.lt_or_eq with hq | hq
    · apply coe_ne_algebraMap_of_ne_int hω (-(p : ℚ) / q)
      have hq' : algebraMap ℚ F (q : ℚ) ≠ 0 := (_root_.map_ne_zero _).mpr (by exact_mod_cast hq.ne')
      rw [map_div₀, map_neg, eq_div_iff hq']
      have h' := congrArg (fun r : 𝓞 F => (r : F)) h
      simp only [map_add, map_mul, map_intCast, map_zero] at h'
      simp only [map_intCast]
      linear_combination h'
    · rw [← hq] at h
      simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at h
      omega
  · exact log_frame_C_le

end Frame2

/-- **The frame at one infinite place.** -/
theorem exists_frame (hF : Fintype.card (InfinitePlace F) = 1) : Nonempty (Frame F) := by
  rcases Nat.lt_or_ge (finrank ℚ F) 2 with h | h
  · have h1 : finrank ℚ F = 1 := by have := Module.finrank_pos (R := ℚ) (M := F); omega
    exact ⟨frameOne h1⟩
  · have h2 : finrank ℚ F = 2 := le_antisymm (finrank_le_two hF) h
    have hc : IsTotallyComplex F := by
      rw [← nrRealPlaces_eq_zero_iff]
      have h1 := card_eq_nrRealPlaces_add_nrComplexPlaces (K := F)
      have h3 := card_add_two_mul_card_eq_rank (K := F)
      omega
    exact exists_frameTwo h2 hc

/-! ## The digit form over a frame -/

open MvPolynomial OAI.NumberTheory.ABC.Rational OAI.NumberTheory.ABC.Rational.Probes

/-- The axes: the base (`none`) and, for each entry `ℓ`, exponent `x`, coordinate `b` (`false`: of `1`, `true`: of
`ω`) and digit `j`. -/
abbrev FAxis (E k : ℕ) : Type := Option (Fin 3 × Fin E × Bool × Fin (k + 2))

/-- Digit counts minus one. -/
abbrev FCode (E k : ℕ) : Type := Fin 3 → Fin E → Fin (k + 2)

variable {E k : ℕ}

/-- The number of digits of a factor. -/
def flen (c : FCode E k) (ℓ : Fin 3) (x : Fin E) : ℕ := (c ℓ x).val + 1

theorem flen_le (c : FCode E k) (ℓ : Fin 3) (x : Fin E) : flen c ℓ x ≤ k + 2 := (c ℓ x).isLt

/-- The coordinate of digit `j` of coordinate `b` of factor `(ℓ, x)`. -/
def fcoord (c : FCode E k) (ℓ : Fin 3) (x : Fin E) (b : Bool) (j : Fin (flen c ℓ x)) : FAxis E k :=
  some (ℓ, x, b, Fin.castLE (flen_le c ℓ x) j)

/-- The integer digit polynomial of one coordinate. -/
def fdig (c : FCode E k) (ℓ : Fin 3) (x : Fin E) (b : Bool) : MvPolynomial (FAxis E k) ℤ :=
  Digits.poly none (fcoord c ℓ x b)

/-- The factor polynomial `D(z_{·,0}) + ω D(z_{·,1})`. -/
def fpoly (fr : Frame F) (c : FCode E k) (ℓ : Fin 3) (x : Fin E) : MvPolynomial (FAxis E k) (𝓞 F) :=
  map (Int.castRingHom (𝓞 F)) (fdig c ℓ x false) +
    MvPolynomial.C fr.ω * map (Int.castRingHom (𝓞 F)) (fdig c ℓ x true)

theorem totalDegree_fpoly (fr : Frame F) (c : FCode E k) (ℓ : Fin 3) (x : Fin E) :
    (fpoly fr c ℓ x).totalDegree ≤ flen c ℓ x := by
  unfold fpoly
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans (Digits.degree _ _)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans (Digits.degree _ _)

/-- **The digit form over a frame.** -/
def frameForm (fr : Frame F) (c : FCode E k) : FormR (𝓞 F) (FAxis E k) E where
  g := fpoly fr c
  n := flen c
  K := Finset.univ.sup' Finset.univ_nonempty fun ℓ => ∑ x, powIdx x * flen c ℓ x
  deg := totalDegree_fpoly fr c
  bound ℓ := Finset.le_sup' (fun i => ∑ x, powIdx x * flen c i x) (Finset.mem_univ ℓ)

theorem eval_fdig (c : FCode E k) (ℓ : Fin 3) (x : Fin E) (b : Bool) (y : FAxis E k → ℤ) :
    eval y (fdig c ℓ x b) = ∑ j, y (fcoord c ℓ x b j) * y none ^ j.val := by
  simp only [fdig, Digits.poly, map_sum, map_mul, map_pow, MvPolynomial.eval_X]

theorem eval_map_intCast {σ : Type} (y : σ → ℤ) (P : MvPolynomial σ ℤ) :
    eval (fun i => (y i : 𝓞 F)) (map (Int.castRingHom (𝓞 F)) P) = ((eval y P : ℤ) : 𝓞 F) := by
  rw [← eq_intCast (Int.castRingHom (𝓞 F)), ringHom_eval]
  congr 1

theorem eval_fpoly (fr : Frame F) (c : FCode E k) (ℓ : Fin 3) (x : Fin E) (y : FAxis E k → ℤ) :
    eval (fun i => (y i : 𝓞 F)) (fpoly fr c ℓ x) =
      ((eval y (fdig c ℓ x false) : ℤ) : 𝓞 F) + ((eval y (fdig c ℓ x true) : ℤ) : 𝓞 F) * fr.ω := by
  simp only [fpoly, map_add, map_mul, MvPolynomial.eval_C, eval_map_intCast]
  ring

/-! ## Encoding prescribed factor values -/

/-- Copied from OAI `Rational/ProbesRecord.lean` (`choose_count`, private), with `(k + 1) h` in place of `t.H`, so
that the digit counts range over `Fin (k + 2)`. -/
theorem choose_count' {h : ℝ} (hh : 0 < h) {g : ℕ} (gp : 0 < g) (gle : Real.log g ≤ (k + 1) * h) :
    ∃ i : Fin (k + 2), ((i.val + 1 : ℕ) : ℝ) * h ≤ Real.log g + h ∧
      (g : ℝ) < Real.exp (((i.val + 1 : ℕ) : ℝ) * h) := by
  have hlog : 0 ≤ Real.log g := Real.log_nonneg (Nat.one_le_cast.mpr gp)
  let q := Real.log g / h
  have hq : q ≤ (k + 1 : ℕ) := by
    rw [div_le_iff₀ hh]; push_cast; exact gle
  refine ⟨⟨⌊q⌋₊, Nat.lt_succ_of_le (Nat.floor_le_of_le hq)⟩, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add ((le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg hlog hh.le))) le_rfl
  · rw [← Real.log_lt_iff_lt_exp (Nat.cast_pos.mpr gp), ← div_lt_iff₀ hh, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one q

/-- An encoding of prescribed factor values `ρ ℓ x` by a code and an integer point, in base `⌈exp h⌉`. -/
structure FRecord (fr : Frame F) (E k : ℕ) (ρ : Fin 3 → Fin E → 𝓞 F) (h : ℝ) where
  c : FCode E k
  z : FAxis E k → ℤ
  eval_g : ∀ ℓ x, eval (fun i => (z i : 𝓞 F)) ((frameForm fr c).g ℓ x) = ρ ℓ x
  z_none : z none = Digits.base h
  z_bound : ∀ i, |(z i : ℝ)| ≤ Real.exp h + 1
  cost : ∀ ℓ x (w : InfinitePlace F), (flen c ℓ x : ℝ) * h ≤ Real.log (fr.C * w (ρ ℓ x : F) + 1) + h

/-- **The encoding exists** (OpenAI's `exists_record`, with signed digits for the two coordinates). -/
theorem exists_frameRecord (fr : Frame F) (hF : Fintype.card (InfinitePlace F) = 1)
    (ρ : Fin 3 → Fin E → 𝓞 F) {h : ℝ} (hh : 0 < h)
    (hsize : ∀ ℓ x (w : InfinitePlace F), Real.log (fr.C * w (ρ ℓ x : F) + 1) ≤ (k + 1) * h) :
    Nonempty (FRecord fr E k ρ h) := by
  classical
  haveI := subsingleton_of_card_eq_one hF
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hC0 : 0 ≤ fr.C := by linarith [fr.two_le_C]
  -- coordinates
  have hco := fun ℓ x => fr.coord (ρ ℓ x)
  choose p q hpq hbd using hco
  let pc : Fin 3 → Fin E → Bool → ℤ := fun ℓ x b => if b then q ℓ x else p ℓ x
  let G : Fin 3 → Fin E → ℕ := fun ℓ x => ⌊fr.C * w₀ (ρ ℓ x : F)⌋₊ + 1
  have hGpos : ∀ ℓ x, 0 < G ℓ x := fun _ _ => Nat.succ_pos _
  have hGle : ∀ ℓ x, (G ℓ x : ℝ) ≤ fr.C * w₀ (ρ ℓ x : F) + 1 := by
    intro ℓ x
    simp only [G]; push_cast
    have := Nat.floor_le (show 0 ≤ fr.C * w₀ (ρ ℓ x : F) by positivity)
    linarith
  have hpcG : ∀ ℓ x b, ((pc ℓ x b).natAbs : ℝ) < G ℓ x := by
    intro ℓ x b
    have hlt : fr.C * w₀ (ρ ℓ x : F) < G ℓ x := by
      simp only [G]; push_cast; exact Nat.lt_floor_add_one _
    have hb : |((pc ℓ x b : ℤ) : ℝ)| ≤ fr.C * w₀ (ρ ℓ x : F) := by
      cases b
      · exact (hbd ℓ x w₀).1
      · exact (hbd ℓ x w₀).2
    rw [Nat.cast_natAbs, Int.cast_abs]
    linarith
  have hcount := fun ℓ x => choose_count' (k := k) hh (hGpos ℓ x)
    ((Real.log_le_log (by exact_mod_cast hGpos ℓ x) (hGle ℓ x)).trans (hsize ℓ x w₀))
  choose c hcost hlt using hcount
  -- the digits
  have hwrite := fun ℓ x b => Digits.write none (fcoord c ℓ x b) (h := h) (m := (pc ℓ x b).natAbs)
    (lt_trans (hpcG ℓ x b) (by simpa [flen] using hlt ℓ x))
  choose d hd using hwrite
  let zp : FAxis E k → ℤ
    | none => Digits.base h
    | some (ℓ, x, b, j) => if hj : j.val < flen c ℓ x then (d ℓ x b ⟨j.val, hj⟩).val else 0
  let z : FAxis E k → ℤ
    | none => Digits.base h
    | some (ℓ, x, b, j) => (pc ℓ x b).sign * zp (some (ℓ, x, b, j))
  have hzp_coord : ∀ ℓ x b (j : Fin (flen c ℓ x)), zp (fcoord c ℓ x b j) = (d ℓ x b j).val := by
    intro ℓ x b j
    simp only [zp, fcoord, Fin.coe_castLE, j.isLt, dif_pos]
  have hz_coord : ∀ ℓ x b (j : Fin (flen c ℓ x)),
      z (fcoord c ℓ x b j) = (pc ℓ x b).sign * zp (fcoord c ℓ x b j) := by
    intro ℓ x b j; rfl
  have hevp : ∀ ℓ x b, eval zp (fdig c ℓ x b) = (pc ℓ x b).natAbs := by
    intro ℓ x b
    exact hd ℓ x b zp rfl (hzp_coord ℓ x b)
  have hev : ∀ ℓ x b, eval z (fdig c ℓ x b) = pc ℓ x b := by
    intro ℓ x b
    rw [eval_fdig, show z none = zp none from rfl]
    simp_rw [hz_coord, mul_assoc]
    rw [← Finset.mul_sum, ← eval_fdig, hevp, Int.sign_mul_natAbs]
  refine ⟨⟨c, z, ?_, rfl, ?_, ?_⟩⟩
  · intro ℓ x
    change eval (fun i => (z i : 𝓞 F)) (fpoly fr c ℓ x) = ρ ℓ x
    rw [eval_fpoly, hev, hev]
    simp only [pc, Bool.false_eq_true, if_false, if_true]
    exact (hpq ℓ x).symm
  · intro i
    have hb := Digits.base_le h
    rcases i with _ | ⟨ℓ, x, b, j⟩
    · simp only [z]
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact hb
    · simp only [z, zp]
      split
      · next hj =>
        push_cast
        rw [abs_mul]
        have hs : |((pc ℓ x b).sign : ℝ)| ≤ 1 := by
          rcases Int.sign_trichotomy (pc ℓ x b) with h | h | h <;> rw [h] <;> norm_num
        have hdj : |(((d ℓ x b ⟨j.val, hj⟩).val : ℕ) : ℝ)| ≤ Real.exp h + 1 := by
          rw [abs_of_nonneg (by positivity)]
          exact (Nat.cast_le.mpr (d ℓ x b ⟨j.val, hj⟩).isLt.le).trans hb
        calc |((pc ℓ x b).sign : ℝ)| * |(((d ℓ x b ⟨j.val, hj⟩).val : ℕ) : ℝ)| ≤
            1 * (Real.exp h + 1) := mul_le_mul hs hdj (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
      · simp only [mul_zero, Int.cast_zero, abs_zero]
        positivity
  · intro ℓ x w
    rw [Subsingleton.elim w w₀]
    exact (hcost ℓ x).trans (add_le_add_left (Real.log_le_log (by exact_mod_cast hGpos ℓ x)
      (hGle ℓ x)) _)

end RH.NumberFieldAbc

#print axioms RH.NumberFieldAbc.exists_frame
#print axioms RH.NumberFieldAbc.exists_frameRecord
