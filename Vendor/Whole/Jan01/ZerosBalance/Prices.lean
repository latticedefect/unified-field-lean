import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Obstruction
import OAI.NumberTheory.Transcendence.Arith.Geometry.Transference
import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Square
import OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Existence
import OAI.NumberTheory.Transcendence.Schanuel.Cube.Amplification
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskPanel
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DiskRouting
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Final
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarStep
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostSimulate
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchFinish
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBOutput
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorConstruction
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorMeso
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorNumeric
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree
import OAI.NumberTheory.Transcendence.Tensor.Robust.Final
import OAI.NumberTheory.Transcendence.Tensor.Tropical.Crossing
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Crossing
import OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Kirsz
import AlpogeZeros.P.M44547
import AlpogeZeros.P.M19771
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Global
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# OpenAI's crossing bound gives Alpöge's engine, and his product formula

Tom, 2027-01-02: "Start it" (item 2 of `dag/plans/2027-01-02_balance_open_items_todo.md`).

Every one of Alpöge's 56 target theorems reaches one theorem, `w357961.v810778.w423685 : w026558`: the crossing tensor
`[x₀ = x₂ ∧ x₁ = x₃]` on `(Fin 2^N)⁴` cannot be approximated modulo the integers by fewer than `2^{δN}` four-cycle
networks (`P/M32970`). From it his chain builds a flat price (`w039973`), an ultraproduct lattice (`v827334`) and the model
`v746865`, one field of which is his product formula `w626813`: `Σ_ℓ log ℓ · (relative degrees at ℓ) ≤` the archimedean
term. OpenAI proves the same obstruction for the same array (`Transcendence/Tensor/Diagonal/PatchCrossing`, `NoCrossing`,
proved in `ExtendedRiemannHypothesis/Price/TensorHeight`) and runs its ERH on it.

* **`alpoge_of_crossingRule`**: a failure of Alpöge's bound gives OpenAI's `CrossingRule`. An approximation
  `|2^{−KN} · crossing − Σ_j t_j / 2^{h_j} − Z| ≤ 2^{−2KN}` with `K = A + 1`, multiplied by `2^{KN}`, is a crossing rule at
  precision `A` and modulus `2^{AN}` (`z = 2^N Z`): each of Alpöge's sign tables, with bonds `p` and `N − p`, is one of
  OpenAI's terms with `u + v ≤ w` and exponent `KN − h_j` (`toTerm`, `toTerm_eq`); the terms with `h_j` past
  `(K + A + 4) N` are dropped, at a cost `≤ 2^{−(A+1)N}` in all (`abs_v_le`, `term_err`).
* **`w026558_of_noCrossing`**: so OpenAI's `NoCrossing` gives Alpöge's `w026558`; `noCrossing'` is OpenAI's proof of
  `NoCrossing`, assembled here from its public steps.
* **`alpoge_model_of_openai`**: from that bound alone, Alpöge's chain (`w026558.w549186`, `v452872`, `w879574`, `w347637`,
  `w457598`, `w912216`, `w793857`) gives his model `A : v746865` with `w230002 A`; its field `w626813` is his product
  formula. **`openai_feeds_alpoge`** puts it with OpenAI's product formula (`ColdPrice.exists_pf`): one obstruction,
  OpenAI's, under both product formulas.

**Triviality check.** The translation is bookkeeping on exponents and the error budget; the content is OpenAI's
`NoCrossing` and Alpöge's chain, both used by name. New is that the two proofs' engines are one theorem, proved once.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace RH.ZerosBalance.Prices

open OAI.NumberTheory.Transcendence Tensor Diagonal WireGeometry
open OAI.NumberTheory.Transcendence.Schanuel

/-- **OpenAI's proof of `NoCrossing`**, assembled from its public steps as in `Price/TensorHeight.lean`. -/
theorem noCrossing' : NoCrossing := by
  have panels := @HasPanelCert.assemblyStep HasNames.assemblyStep
  have compression := @PatchImpliesCompression.assemblyStep panels
    HasOpenLift.assemblyStep SparseGenus.assemblyStep HasSeparator.assemblyStep
  have meso := @HasMeso.assemblyStep Graded.Numeric.assemblyStep
  have phaseA := @CompressionImpliesPhaseA.assemblyStep SparseGenus.assemblyStep meso
  exact NoCrossing.assemblyStep Host.assemblyStep CrossingImpliesPatch.assemblyStep
    compression phaseA Recut.assemblyStep

/-! ## 1. Alpöge's terms as OpenAI's -/

theorem abs_sign_le (s : SignType) : |(s : ℝ)| ≤ 1 := by
  cases s <;> simp

theorem abs_int_sign_le (s : SignType) : |((s : ℤ))| ≤ 1 := by
  cases s <;> simp

theorem abs_sum_le_card {ι : Type} [Fintype ι] (f : ι → ℝ) (c : ℝ) (h : ∀ i, |f i| ≤ c) :
    |∑ i, f i| ≤ Fintype.card ι * c := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => h i
  simpa [Finset.sum_const, nsmul_eq_mul] using this

/-- `|t / 2^h| ≤ 2^{2N} / 2^h` for one of Alpöge's four-cycle terms. -/
theorem abs_v_le {N : ℕ} (t : w357961.w737099 N) (x : Fin 4 → Fin (2 ^ N)) :
    |t.v080867 x| ≤ (2 : ℝ) ^ (2 * N) / 2 ^ t.h := by
  rw [w357961.w737099.v080867, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ t.h)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h1 : ∀ a b c d, |(t.table 0 (x 0) a c : ℝ) * (t.table 1 (x 1) a d : ℝ) * (t.table 2 (x 2) b d : ℝ) *
      (t.table 3 (x 3) b c : ℝ)| ≤ 1 := by
    intro a b c d
    rw [abs_mul, abs_mul, abs_mul]
    have s0 := abs_sign_le (t.table 0 (x 0) a c); have s1 := abs_sign_le (t.table 1 (x 1) a d)
    have s2 := abs_sign_le (t.table 2 (x 2) b d); have s3 := abs_sign_le (t.table 3 (x 3) b c)
    have h0 := abs_nonneg (t.table 0 (x 0) a c : ℝ); have h1 := abs_nonneg (t.table 1 (x 1) a d : ℝ)
    have h2 := abs_nonneg (t.table 2 (x 2) b d : ℝ); have h3 := abs_nonneg (t.table 3 (x 3) b c : ℝ)
    have hm : |(t.table 0 (x 0) a c : ℝ)| * |(t.table 1 (x 1) a d : ℝ)| * |(t.table 2 (x 2) b d : ℝ)| *
        |(t.table 3 (x 3) b c : ℝ)| ≤ 1 * 1 * 1 * 1 := by gcongr
    simpa using hm
  have hp := t.hp
  have hb : (Fintype.card (Fin (2 ^ t.p)) : ℝ) * (Fintype.card (Fin (2 ^ t.p)) *
      (Fintype.card (Fin (2 ^ (N - t.p))) * (Fintype.card (Fin (2 ^ (N - t.p))) * 1))) = 2 ^ (2 * N) := by
    simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, mul_one]
    rw [show 2 * N = t.p + (N - t.p) + (t.p + (N - t.p)) by omega, pow_add, pow_add]
    ring
  rw [← hb]
  refine abs_sum_le_card _ _ fun a => ?_
  refine abs_sum_le_card _ _ fun b => ?_
  refine abs_sum_le_card _ _ fun c => ?_
  refine abs_sum_le_card _ _ fun d => ?_
  exact h1 a b c d

open Crossing in
/-- One of Alpöge's sign tables as one of OpenAI's terms, with exponent `K − h` (`K = KN` below); zero past `T`. -/
def toTerm (K T : ℕ) {N : ℕ} (t : w357961.w737099 N) : Term N :=
  if t.h < T then
    { u := t.p, v := N - t.p, width := by have := t.hp; omega,
      t₁ := fun x i b => (t.table 0 x i b : ℤ), t₂ := fun x i a => (t.table 1 x i a : ℤ),
      t₃ := fun x j a => (t.table 2 x j a : ℤ), t₄ := fun x j b => (t.table 3 x j b : ℤ),
      e := (K : ℤ) - t.h }
  else { u := 0, v := 0, width := by omega, t₁ := 0, t₂ := 0, t₃ := 0, t₄ := 0, e := 0 }

/-- Below `T`, the term is Alpöge's scaled by `2^K`. -/
theorem toTerm_eq (K T : ℕ) {N : ℕ} (t : w357961.w737099 N) (ht : t.h < T) (x₁ x₂ x₃ x₄ : Fin (2 ^ N)) :
    (2 : ℝ) ^ K * t.v080867 ![x₁, x₂, x₃, x₄] =
      (2 : ℝ) ^ (toTerm K T t).e * ((toTerm K T t).contract x₁ x₂ x₃ x₄ : ℝ) := by
  unfold toTerm
  rw [if_pos ht]
  simp only [Crossing.Term.contract, w357961.w737099.v080867]
  rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
  push_cast [SignType.intCast_cast]
  have e : (∑ i : Fin (2 ^ t.p), ∑ j : Fin (2 ^ t.p), ∑ b : Fin (2 ^ (N - t.p)), ∑ a : Fin (2 ^ (N - t.p)),
      (t.table 0 x₁ i b : ℝ) * (t.table 1 x₂ i a : ℝ) * (t.table 2 x₃ j a : ℝ) * (t.table 3 x₄ j b : ℝ)) =
      ∑ i : Fin (2 ^ t.p), ∑ j : Fin (2 ^ t.p), ∑ a : Fin (2 ^ (N - t.p)), ∑ b : Fin (2 ^ (N - t.p)),
      (t.table 0 x₁ i b : ℝ) * (t.table 1 x₂ i a : ℝ) * (t.table 2 x₃ j a : ℝ) * (t.table 3 x₄ j b : ℝ) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [e]
  ring

/-- Past `T`, the term is zero. -/
theorem toTerm_contract_of_le (K T : ℕ) {N : ℕ} (t : w357961.w737099 N) (ht : ¬ t.h < T)
    (x₁ x₂ x₃ x₄ : Fin (2 ^ N)) : (toTerm K T t).contract x₁ x₂ x₃ x₄ = 0 := by
  unfold toTerm
  rw [if_neg ht]
  simp [Crossing.Term.contract]

/-- **The cost of one term**: `|2^K t − 2^e · contract| ≤ 2^{K + 2N} / 2^T`. -/
theorem term_err (K T : ℕ) {N : ℕ} (t : w357961.w737099 N) (x₁ x₂ x₃ x₄ : Fin (2 ^ N)) :
    |(2 : ℝ) ^ K * t.v080867 ![x₁, x₂, x₃, x₄] -
        (2 : ℝ) ^ (toTerm K T t).e * ((toTerm K T t).contract x₁ x₂ x₃ x₄ : ℝ)| ≤
      (2 : ℝ) ^ (K + 2 * N) / 2 ^ T := by
  by_cases ht : t.h < T
  · rw [toTerm_eq K T t ht, sub_self, abs_zero]; positivity
  · rw [toTerm_contract_of_le K T t ht, Int.cast_zero, mul_zero, sub_zero, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ K)]
    have hv := abs_v_le t ![x₁, x₂, x₃, x₄]
    have hT : (2 : ℝ) ^ T ≤ 2 ^ t.h := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (2 : ℝ) ^ K * |t.v080867 ![x₁, x₂, x₃, x₄]| ≤ 2 ^ K * (2 ^ (2 * N) / 2 ^ t.h) := by gcongr
      _ ≤ 2 ^ K * (2 ^ (2 * N) / 2 ^ T) := by gcongr
      _ = 2 ^ (K + 2 * N) / 2 ^ T := by rw [pow_add]; ring

open Crossing in
theorem toTerm_small (K T C : ℕ) {N : ℕ} (t : w357961.w737099 N) (hK : K ≤ C * N) (hT : T ≤ C * N) :
    (toTerm K T t).Small C := by
  have hone : (1 : ℤ) ≤ 2 ^ (C * N) := one_le_pow₀ (by norm_num)
  by_cases ht : t.h < T
  · unfold toTerm
    rw [if_pos ht]
    refine ⟨?_, fun x i a => (abs_int_sign_le _).trans hone, fun x i a => (abs_int_sign_le _).trans hone,
      fun x i a => (abs_int_sign_le _).trans hone, fun x i a => (abs_int_sign_le _).trans hone⟩
    rw [abs_le]; push_cast; constructor <;> omega
  · unfold toTerm
    rw [if_neg ht]
    refine ⟨by simp only [abs_zero]; positivity, fun _ _ _ => by simpa using hone, fun _ _ _ => by simpa using hone,
      fun _ _ _ => by simpa using hone, fun _ _ _ => by simpa using hone⟩

/-! ## 2. Alpöge's bound from OpenAI's -/

/-- The count: `2^{N/(2D)} ≤ 2^{⌊N/D⌋}` once `N ≥ 2D`. -/
theorem count_le {D N : ℕ} (hD : 0 < D) (hN : 2 * D ≤ N) :
    (2 : ℝ) ^ ((1 / (2 * D : ℝ)) * N) ≤ ((2 ^ (N / D) : ℕ) : ℝ) := by
  push_cast
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have h1 : N < N / D * D + D := Nat.lt_div_mul_add hD
  have h1' : (N : ℝ) < ((N / D : ℕ) : ℝ) * D + D := by exact_mod_cast h1
  have h2 : (2 * D : ℝ) ≤ N := by exact_mod_cast hN
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

/-- **A failure of Alpöge's bound is OpenAI's crossing rule.** -/
theorem crossingRule_of_not (h : ¬ w357961.w026558) : CrossingRule := by
  intro A D hD
  refine ⟨2 * A + 5, ?_⟩
  have hδ : (0 : ℝ) < 1 / (2 * D) := by positivity
  have hfr : ¬ ∃ᶠ N : ℕ in Filter.atTop, ∀ J : ℕ, (J : ℝ) ≤ 2 ^ ((1 / (2 * D : ℝ)) * N) →
      ¬ w357961.w746401 N J (1 / 2 ^ ((A + 1) * N)) (1 / 2 ^ (2 * (A + 1) * N)) :=
    fun hf => h ⟨1 / (2 * D), A + 1, hδ, hf⟩
  rw [Filter.not_frequently] at hfr
  filter_upwards [hfr, Filter.eventually_ge_atTop (2 * D + 1)] with N hN hND
  push_neg at hN
  obtain ⟨J, hJ, t, Z, happ⟩ := hN
  have hJc : J ≤ 2 ^ (N / D) := by exact_mod_cast hJ.trans (count_le hD (by omega))
  have hJN : (J : ℝ) ≤ 2 ^ N := by
    have : J ≤ 2 ^ N := hJc.trans (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self N D))
    exact_mod_cast this
  set K := (A + 1) * N with hKdef
  set T := (A + 1 + A + 4) * N with hTdef
  refine ⟨J, fun j => toTerm K T (t j), hJc,
    fun j => toTerm_small K T (2 * A + 5) (t j) (by rw [hKdef]; nlinarith) (by rw [hTdef]; nlinarith), ?_⟩
  intro x₁ x₂ x₃ x₄
  refine ⟨2 ^ N * Z ![x₁, x₂, x₃, x₄], ?_⟩
  have hx := happ ![x₁, x₂, x₃, x₄]
  have hcross : ((w357961.w747749 N ![x₁, x₂, x₃, x₄] : ℤ) : ℝ) = if x₁ = x₃ ∧ x₂ = x₄ then (1 : ℝ) else 0 := by
    simp only [w357961.w747749, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons]
    split_ifs <;> simp
  rw [← hcross]
  have hK : (2 : ℝ) ^ K = 2 ^ (A * N) * 2 ^ N := by rw [hKdef, ← pow_add]; congr 1; ring
  have hKpos : (0 : ℝ) < 2 ^ K := by positivity
  -- the decomposition
  have hsplit : (w357961.w747749 N ![x₁, x₂, x₃, x₄] : ℝ) -
      ∑ j, (2 : ℝ) ^ (toTerm K T (t j)).e * ((toTerm K T (t j)).contract x₁ x₂ x₃ x₄ : ℝ) -
      2 ^ (A * N) * ((2 ^ N * Z ![x₁, x₂, x₃, x₄] : ℤ) : ℝ) =
      2 ^ K * (1 / 2 ^ K * (w357961.w747749 N ![x₁, x₂, x₃, x₄] : ℝ) -
        ∑ j, (t j).v080867 ![x₁, x₂, x₃, x₄] - (Z ![x₁, x₂, x₃, x₄] : ℝ)) +
      ∑ j, ((2 : ℝ) ^ K * (t j).v080867 ![x₁, x₂, x₃, x₄] -
        (2 : ℝ) ^ (toTerm K T (t j)).e * ((toTerm K T (t j)).contract x₁ x₂ x₃ x₄ : ℝ)) := by
    have hK' : (2 : ℝ) ^ (A * N) * ((2 : ℝ) ^ N * (Z ![x₁, x₂, x₃, x₄] : ℝ)) = 2 ^ K * Z ![x₁, x₂, x₃, x₄] := by
      rw [← mul_assoc, ← hK]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    push_cast
    rw [hK']
    field_simp
    ring
  rw [hsplit]
  -- the two errors
  have e1 : |(2 : ℝ) ^ K * (1 / 2 ^ K * (w357961.w747749 N ![x₁, x₂, x₃, x₄] : ℝ) -
      ∑ j, (t j).v080867 ![x₁, x₂, x₃, x₄] - (Z ![x₁, x₂, x₃, x₄] : ℝ))| ≤ 1 / 2 ^ K := by
    rw [abs_mul, abs_of_pos hKpos]
    have h2K : (2 : ℝ) ^ (2 * (A + 1) * N) = 2 ^ K * 2 ^ K := by rw [hKdef, ← pow_add]; congr 1; ring
    rw [h2K] at hx
    calc (2 : ℝ) ^ K * |1 / 2 ^ K * (w357961.w747749 N ![x₁, x₂, x₃, x₄] : ℝ) -
        ∑ j, (t j).v080867 ![x₁, x₂, x₃, x₄] - (Z ![x₁, x₂, x₃, x₄] : ℝ)| ≤ 2 ^ K * (1 / (2 ^ K * 2 ^ K)) := by
          gcongr
      _ = 1 / 2 ^ K := by field_simp
  have e2 : |∑ j, ((2 : ℝ) ^ K * (t j).v080867 ![x₁, x₂, x₃, x₄] -
      (2 : ℝ) ^ (toTerm K T (t j)).e * ((toTerm K T (t j)).contract x₁ x₂ x₃ x₄ : ℝ))| ≤ 1 / 2 ^ K := by
    have hc := abs_sum_le_card _ _ fun j => term_err K T (t j) x₁ x₂ x₃ x₄
    rw [Fintype.card_fin] at hc
    refine hc.trans ?_
    have hT : (2 : ℝ) ^ T = 2 ^ (K + 2 * N) * (2 ^ N * 2 ^ K) := by
      rw [hTdef, hKdef, ← pow_add, ← pow_add]; congr 1; ring
    rw [hT]
    have hN0 : (0 : ℝ) < 2 ^ N := by positivity
    calc (J : ℝ) * (2 ^ (K + 2 * N) / (2 ^ (K + 2 * N) * (2 ^ N * 2 ^ K)))
        = (J : ℝ) / (2 ^ N * 2 ^ K) := by field_simp
      _ ≤ 2 ^ N / (2 ^ N * 2 ^ K) := by gcongr
      _ = 1 / 2 ^ K := by field_simp
  have hN1 : (2 : ℝ) ≤ 2 ^ N := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) (by omega)
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 1 / 2 ^ K + 1 / 2 ^ K := add_le_add e1 e2
    _ = 2 / (2 ^ (A * N) * 2 ^ N) := by rw [hK]; ring
    _ ≤ (2 ^ (A * N))⁻¹ := by
      rw [div_le_iff₀ (by positivity)]
      calc (2 : ℝ) ≤ 2 ^ N := hN1
        _ = (2 ^ (A * N))⁻¹ * (2 ^ (A * N) * 2 ^ N) := by field_simp

/-- **OpenAI's `NoCrossing` gives Alpöge's `w026558`**, the theorem every one of his targets reaches. -/
theorem w026558_of_noCrossing [NoCrossing] : w357961.w026558 := by
  by_contra h
  exact NoCrossing.impossible (crossingRule_of_not h)

/-- **Alpöge's bound, proved by OpenAI's proof.** -/
theorem w026558_openai : w357961.w026558 :=
  @w026558_of_noCrossing noCrossing'

/-! ## 3. Alpöge's model from OpenAI's bound -/

/-- **Alpöge's model `v746865`, with his product formula `w626813`, from OpenAI's crossing bound**: his chain run from
`w026558_openai` in place of his own `w423685`. -/
theorem alpoge_model_of_openai : ∃ A : w357961.v746865, w883580.w230002 A := by
  obtain ⟨c⟩ := w026558_openai.w549186
  obtain ⟨m⟩ := w357961.v174784.v452872 c
  obtain ⟨m'⟩ := m.w879574.w347637
  obtain ⟨P⟩ := m'.w457598
  obtain ⟨Z⟩ := P.w912216
  exact Z.w793857

open OAI.NumberTheory.ExtendedRiemannHypothesis in
/-- **One obstruction under both product formulas.** OpenAI's crossing bound gives Alpöge's (`w026558_openai`); from it,
Alpöge's model `A`, on which his product formula `w626813` is a field; and OpenAI's cold price satisfies its own product
formula at every number field (`ColdPrice.exists_pf`). -/
theorem openai_feeds_alpoge :
    w357961.w026558 ∧ (∃ A : w357961.v746865, w883580.w230002 A) ∧
      ∃ H : ColdPrice (AlgebraicClosure ℚ), H.ProductFormula :=
  ⟨w026558_openai, alpoge_model_of_openai, by
    have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
      convert AlgebraicClosure.isAlgebraic ℚ
      exact Subsingleton.elim _ _
    exact ColdPrice.exists_pf (AlgebraicClosure ℚ)⟩

end RH.ZerosBalance.Prices
