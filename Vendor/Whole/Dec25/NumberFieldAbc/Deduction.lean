import Vendor.Whole.Dec19.MordellWeil.NaturalAndRelativeAbc
import OAI.NumberTheory.ABC.Effective.Params

/-!
# From a violation of the relative inequality to a target case

OpenAI's `Effective.Rational.log_radical_bound_of_no_exception` turns a violation of the logarithmic radical bound at
large height into a target `Case` with parameters `Params` (`s`, `k`, `H = log c`, `X = H^(1/1000)`, `q`, `T`). Here the
same over a number field: for `ε₀ > 0` and a degree `d` the constant

`A = exp(1000 k^10000) + s^4 + exp(k^3)`

(with `η = ε₀/(1+ε₀)`, `s = 2^(⌈8000/η⌉ + 2d + 34)`, `k = 2^(s^301)`) is such that a point `x ≠ 0, 1` of a field of degree
`d` with `ht x > (1 + ε₀) logarithmicRadical x + A (1 + log |disc F|)` is bad at the scales `s`, `k` (`IsBad`): the radical
deficit `logarithmicRadical x ≤ (1 − 100 ε) ht x` at `ε = η/100`, the discriminant bound
`exp(k^3) (1 + log |disc F|) ≤ ht x`, and `[F : ℚ] ≤ log s`; and every `H ≥ ht x` is the target height of parameters
`P : Params` with `P.s = s`, `P.k = k`.

The target height `H` is left to the construction (`H ≥ ht x`; over `ℚ` OpenAI takes `H = log c` for the triple
`a + b = c` behind `x`, which exceeds `ht x` by at most `log 2`): `relativeInequality_of_noCase`: if at every bad point
(`IsBad`, over fields whose degree satisfies `Dg`) some `H ≥ ht x` admits no parameters `P` with `P.s = s`, `P.k = k`,
`P.H = H`, the relative inequality holds at every degree satisfying `Dg`. With `Dg = True` this is `UniformImpl`.
-/

set_option autoImplicit false

noncomputable section

open Real NumberField Module
open OAI.NumberTheory.ABC.Effective
open Alpoge.AbcStatement

namespace RH.NumberFieldAbc

/-- A bad point at the scales `s` (Witt length) and `k` (digit parameter): the hypotheses of a target case that do
not involve the target height. -/
structure IsBad (ε : ℝ) (s k : ℕ) (F : Type) [Field F] [NumberField F] (x : F) : Prop where
  εpos : 0 < ε
  εle : ε ≤ 1 / 100
  init : 40 ≤ ε * Real.log s
  ne_zero : x ≠ 0
  ne_one : x ≠ 1
  deg_le : (finrank ℚ F : ℝ) ≤ Real.log s
  deficit : logarithmicRadical x ≤ (1 - 100 * ε) * ht x
  disc : Real.exp ((k : ℝ) ^ 3) * (1 + Real.log |(discr F : ℝ)|) ≤ ht x

theorem logarithmicRadical_nonneg {F : Type} [Field F] [NumberField F] (x : F) :
    0 ≤ logarithmicRadical x := by
  unfold logarithmicRadical
  refine div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => ?_) (Nat.cast_nonneg _)
  exact Real.log_natCast_nonneg _

theorem log_abs_discr_nonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

private lemma half_log : 1 / 2 ≤ Real.log 2 := by
  linarith only [one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)]

private lemma log_pow2 (n : ℕ) : (n : ℝ) / 2 ≤ Real.log ((2 ^ n : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left half_log (Nat.cast_nonneg n)

/-- OpenAI's `degree` (`Effective/Rational/ParameterChoice.lean`): `q = s³ ⌈H³⌉`, `T = k⁶ ⌈H³⌉`. -/
private lemma degree {s : ℕ} (k : ℕ) {H : ℝ}
    (hs : 2 ≤ (s : ℝ)) (h : (s : ℝ) ^ 4 ≤ H) :
    ∃ q T : ℕ, H ^ 3 ≤ q ∧ (q : ℝ) ≤ H ^ 4 ∧
      (T : ℝ) = 1 / (s : ℝ) ^ 3 * (k : ℝ) ^ 6 * q := by
  let n := ⌈H ^ 3⌉₊
  have s1 : 1 ≤ (s : ℝ) := by linarith only [hs]
  have H1 : 1 ≤ H := (one_le_pow₀ s1).trans h
  have H3 := one_le_pow₀ (n := 3) H1
  have hn : (n : ℝ) ≤ 2 * H ^ 3 :=
    (Nat.ceil_lt_add_one (zero_le_one.trans H3)).le.trans (by linarith only [H3])
  refine ⟨s ^ 3 * n, k ^ 6 * n, ?_, ?_, ?_⟩
  · rw [Nat.cast_mul, Nat.cast_pow]
    exact (Nat.le_ceil _).trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ s1))
  · rw [Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ (s : ℝ) ^ 3 * (s * H ^ 3) :=
        mul_le_mul_of_nonneg_left
          (hn.trans (mul_le_mul_of_nonneg_right hs (zero_le_one.trans H3)))
          (by positivity)
      _ ≤ _ := by
        rw [← mul_assoc, ← pow_succ, pow_succ' H 3]
        exact mul_le_mul_of_nonneg_right h (zero_le_one.trans H3)
  · have : (s : ℝ) ≠ 0 := (zero_lt_one.trans_le s1).ne'
    push_cast
    field_simp

private lemma exp_le_two_pow (s : ℕ) (hs : (2 : ℝ) ≤ s) :
    Real.exp ((s : ℝ) ^ 300) ≤ ((2 ^ (s ^ 301) : ℕ) : ℝ) := by
  apply (le_log_iff_exp_le (by positivity)).mp
  refine le_trans ?_ (log_pow2 _)
  rw [Nat.cast_pow, pow_succ (s : ℝ) 300, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

/-- The no-parameters condition at a point: at every pair of scales at which `x` is bad, some target height
`H ≥ ht x` admits no parameters. -/
def NoCaseAt {F : Type} [Field F] [NumberField F] (x : F) : Prop :=
  ∀ (ε : ℝ) (s k : ℕ), IsBad ε s k F x →
    ∃ H, ht x ≤ H ∧ ∀ P : Params, P.s = s → P.k = k → P.H = H → False

/-- The no-parameters condition at a point, at the bad scales where also `exp(k³) (1 + log |disc F|)^θ ≤ ht x`. -/
def NoCaseAtPow {F : Type} [Field F] [NumberField F] (θ : ℝ) (x : F) : Prop :=
  ∀ (ε : ℝ) (s k : ℕ), IsBad ε s k F x →
    Real.exp ((k : ℝ) ^ 3) * (1 + Real.log |(discr F : ℝ)|) ^ θ ≤ ht x →
    ∃ H, ht x ≤ H ∧ ∀ P : Params, P.s = s → P.k = k → P.H = H → False

theorem NoCaseAt.pow {F : Type} [Field F] [NumberField F] {x : F} (h : NoCaseAt x) (θ : ℝ) :
    NoCaseAtPow θ x :=
  fun ε s k hb _ => h ε s k hb

/-- For `ε₀ > 0`, `θ ≥ 1` and a degree `d` there is `A` such that every point `x ≠ 0, 1` of a field of degree `d`
satisfying `NoCaseAtPow θ x` satisfies `ht x ≤ (1 + ε₀) logarithmicRadical x + A (1 + log |disc F|)^θ`. -/
theorem relativeInequality_at_point_pow (ε₀ : ℝ) (hε₀ : 0 < ε₀) (θ : ℝ) (hθ : 1 ≤ θ) (d : ℕ) :
    ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      NoCaseAtPow θ x →
        ht x ≤ (1 + ε₀) * logarithmicRadical x + A * (1 + Real.log |(discr F : ℝ)|) ^ θ := by
  set η := ε₀ / (1 + ε₀) with hη
  have hηpos : 0 < η := by positivity
  have hη1 : η < 1 := by rw [hη, div_lt_one (by linarith)]; linarith
  -- The Witt length `s`.
  let e : ℕ := ⌈8000 / η⌉₊ + 2 * d + 34
  let s : ℕ := 2 ^ e
  have he : 8000 / η ≤ e := by
    have := Nat.le_ceil (8000 / η)
    simp only [e]
    push_cast
    linarith
  have hed : (2 * d : ℝ) ≤ e := by simp only [e]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈8000 / η⌉₊]
  have hlogs : (e : ℝ) / 2 ≤ Real.log s := log_pow2 e
  have hs10 : (10 : ℝ) ^ 10 ≤ s := by
    have h34 : 34 ≤ e := by simp only [e]; omega
    have : 10 ^ 10 ≤ s := (by decide : 10 ^ 10 ≤ 2 ^ 34).trans (Nat.pow_le_pow_right (by decide) h34)
    exact_mod_cast this
  have hs1 : (1 : ℝ) ≤ s := (by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans hs10
  have hinit : 40 ≤ η / 100 * Real.log s := by
    have h1 : 4000 / η ≤ Real.log s := by
      have h2 : 4000 / η = (8000 / η) / 2 := by ring
      linarith [div_le_div_of_nonneg_right he (by norm_num : (0 : ℝ) ≤ 2)]
    calc (40 : ℝ) = η / 100 * (4000 / η) := by field_simp; norm_num
      _ ≤ η / 100 * Real.log s := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hdlog : (d : ℝ) ≤ Real.log s := by linarith
  -- The digit parameter `k`.
  let k : ℕ := 2 ^ (s ^ 301)
  have hk : Real.exp ((s : ℝ) ^ 300) ≤ k := exp_le_two_pow s (by linarith)
  -- The constant.
  let A : ℝ := Real.exp (1000 * (k : ℝ) ^ 10000) + (s : ℝ) ^ 4 + Real.exp ((k : ℝ) ^ 3)
  refine ⟨A, ?_⟩
  intro F _ _ hdeg x hx0 hx1 h
  by_contra hlt
  push Not at hlt
  set L := Real.log |(discr F : ℝ)|
  have hL : 0 ≤ L := log_abs_discr_nonneg F
  have hR := logarithmicRadical_nonneg x
  have hApos : 0 < A := by simp only [A]; positivity
  have hLθ : 1 + L ≤ (1 + L) ^ θ := Real.self_le_rpow_of_one_le (by linarith) hθ
  have hA : A ≤ A * (1 + L) ^ θ := le_mul_of_one_le_right hApos.le (by linarith)
  have hA0 : 0 ≤ A * (1 + L) ^ θ := by positivity
  have hR0 : 0 ≤ (1 + ε₀) * logarithmicRadical x := by positivity
  have hAht : A * (1 + L) ^ θ < ht x := by linarith
  have hk3 : Real.exp ((k : ℝ) ^ 3) ≤ A := by
    simp only [A]
    linarith [Real.exp_pos (1000 * (k : ℝ) ^ 10000), pow_nonneg (Nat.cast_nonneg (α := ℝ) s) 4]
  have hbad : IsBad (η / 100) s k F x := by
    refine ⟨by positivity, by linarith, hinit, hx0, hx1, by rw [hdeg]; exact hdlog, ?_, ?_⟩
    · -- the radical deficit
      rw [show 100 * (η / 100) = η by ring]
      have h1 : (1 + ε₀) * logarithmicRadical x < ht x := by linarith
      have h2 : 1 - η = 1 / (1 + ε₀) := by rw [hη]; field_simp; ring
      rw [h2, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]
      linarith
    · -- the discriminant
      calc Real.exp ((k : ℝ) ^ 3) * (1 + L) ≤ A * (1 + L) ^ θ :=
            mul_le_mul hk3 hLθ (by linarith) hApos.le
        _ ≤ ht x := hAht.le
  have hdisc : Real.exp ((k : ℝ) ^ 3) * (1 + L) ^ θ ≤ ht x :=
    (mul_le_mul_of_nonneg_right hk3 (by positivity)).trans hAht.le
  obtain ⟨H, hxH, hP⟩ := h (η / 100) s k hbad hdisc
  have hAH : A * (1 + L) ^ θ < H := lt_of_lt_of_le hAht hxH
  have hHpos : 0 < H := lt_of_le_of_lt hA0 hAH
  -- `X = H^(1/1000)`.
  let X := Real.exp (Real.log H / 1000)
  have hX : Real.exp ((k : ℝ) ^ 10000) ≤ X := by
    apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1000)]
    have h1 : Real.exp (1000 * (k : ℝ) ^ 10000) ≤ H := by
      have : Real.exp (1000 * (k : ℝ) ^ 10000) ≤ A := by
        simp only [A]; linarith [Real.exp_pos ((k : ℝ) ^ 3), pow_nonneg (Nat.cast_nonneg (α := ℝ) s) 4]
      linarith
    have := (Real.le_log_iff_exp_le hHpos).mpr h1
    linarith
  have hXH : H = X ^ 1000 := by
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show (1000 : ℝ) * (Real.log H / 1000) = Real.log H by ring, Real.exp_log hHpos]
  have hs4 : (s : ℝ) ^ 4 ≤ H := by
    have : (s : ℝ) ^ 4 ≤ A := by
      simp only [A]; linarith [Real.exp_pos ((k : ℝ) ^ 3), Real.exp_pos (1000 * (k : ℝ) ^ 10000)]
    linarith
  obtain ⟨q, T, qlo, qhi, teq⟩ := degree k (by linarith) hs4
  exact hP ⟨s, k, H, X, q, T, hs10, ⟨_, rfl⟩, hk, hX, hXH, qlo, qhi, teq⟩ rfl rfl rfl

/-- For `ε₀ > 0` and a degree `d` there is `A` such that every point `x ≠ 0, 1` of a field of degree `d` satisfying
`NoCaseAt x` satisfies the relative inequality at `ε₀`, `A` (the case `θ = 1` of `relativeInequality_at_point_pow`). -/
theorem relativeInequality_at_point (ε₀ : ℝ) (hε₀ : 0 < ε₀) (d : ℕ) :
    ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      NoCaseAt x → ht x ≤ (1 + ε₀) * logarithmicRadical x + A * (1 + Real.log |(discr F : ℝ)|) := by
  obtain ⟨A, hA⟩ := relativeInequality_at_point_pow ε₀ hε₀ 1 le_rfl d
  refine ⟨A, fun F _ _ hdeg x hx0 hx1 h => ?_⟩
  have := hA F hdeg x hx0 hx1 (h.pow 1)
  rwa [Real.rpow_one] at this

/-- If at every bad point some target height `H ≥ ht x` admits no parameters (over fields whose degree satisfies `Dg`),
the relative inequality holds at every such degree, for every `ε > 0`. -/
theorem relativeInequality_of_noCase (Dg : ℕ → Prop)
    (h : ∀ (F : Type) [Field F] [NumberField F] (x : F), Dg (finrank ℚ F) → NoCaseAt x) :
    ∀ ε₀ > 0, ∀ d, Dg d → ∃ A, RelativeInequalityAt d ε₀ A := by
  intro ε₀ hε₀ d hd
  obtain ⟨A, hA⟩ := relativeInequality_at_point ε₀ hε₀ d
  exact ⟨A, fun F _ _ hdeg x hx0 hx1 => hA F hdeg x hx0 hx1 (h F x (hdeg ▸ hd))⟩

end RH.NumberFieldAbc
