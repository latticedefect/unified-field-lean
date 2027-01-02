import Vendor.Whole.Jan01.ShrinkingPair.Throat
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# What comes back beyond what was sent is the number of pairs

Tom, 2027-01-02: "so how could you push and connect and prove and force things", and "Yes, go", to making theorems of what `Throat.lean` had put in. There more of a wave comes back from a charged hole than was sent, `1 + N` times as much, and `N` was called the number of pairs made when nothing is sent. Here that is proved, in the quantised field of the two waves that one frequency has.

* `a`, `a'`, `c`, `c'`, `mean`: two kinds of quanta, built on polynomials in two letters as in `Bogoliubov/Fock.lean`: what is sent from far away, and what comes out of the edge with the other charge. `ccr_a`, `ccr_c`, `apart`: their exchange rules. `mean`: the mean in the state with none of either.
* `mix A B = A a + B c'`: **`mix_ccr`**: it is a kind of quantum itself exactly if `|A|² − |B|² = 1`. **`mix_mean`**: in the state with nothing sent there are `|B|²` of them.
* `sends`, `returns`: how much of each far wave is in a field `φ P + φ̄ R`, at a distance, as operators. **`forced`**: let what is sent be the quantum `a`, and what comes out of the edge a multiple of `c'`. If what returns is a kind of quantum, then in the state with nothing sent the number of them is what comes back for one sent, less one.
* **`extra_is_pairs`**: as the distance goes out this goes to `number L u`, for every wave of `ThroatWave.comes_back`.

**What it teaches.** Nothing is left to choose. That a returning particle is a particle, with the same exchange rule as the one sent, fixes the second coefficient, and with it the number.

**Put in.** That the field is one of quanta that may share a state, which is so for a particle without spin. That what comes out of the edge at this frequency carries the other charge: its energy is below zero there (`Throat.made_at`).

**Triviality check.** Bogoliubov's transformation of two kinds. New in the tree: the join to the wave at the edge, with the coefficients read off at every distance and not only at the end.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.CountsPairs

open Complex Filter Topology RH.ShrinkingPair.HalfTurn RH.ShrinkingPair.ThroatWave
open scoped ComplexConjugate

/-! ## 1. Two kinds of quanta -/

/-- The states: polynomials in two letters. -/
abbrev States := MvPolynomial (Fin 2) ℂ

/-- One more quantum of the kind `i`, and one less. -/
def more (i : Fin 2) : Module.End ℂ States := LinearMap.mulLeft ℂ (MvPolynomial.X i)

/-- The slope in one letter. -/
def slopeIn (i : Fin 2) : Derivation ℂ States States := MvPolynomial.pderiv i

def less (i : Fin 2) : Module.End ℂ States := (slopeIn i : States →ₗ[ℂ] States)

/-- The mean in the state with no quantum at all. -/
def mean (T : Module.End ℂ States) : ℂ := MvPolynomial.constantCoeff (T 1)

/-- **The exchange rules.** -/
theorem rules (i j : Fin 2) : less i * more j - more j * less i = (if i = j then (1 : ℂ) else 0) • (1 : Module.End ℂ States) := by
  refine LinearMap.ext fun p => ?_
  show MvPolynomial.pderiv i (MvPolynomial.X j * p) - MvPolynomial.X j * MvPolynomial.pderiv i p = (if i = j then (1 : ℂ) else 0) • p
  rw [(MvPolynomial.pderiv i).leibniz, MvPolynomial.pderiv_X]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Pi.single_apply]

theorem more_comm (i j : Fin 2) : more i * more j = more j * more i := LinearMap.ext fun p => by
  show MvPolynomial.X i * (MvPolynomial.X j * p) = MvPolynomial.X j * (MvPolynomial.X i * p)
  ring

theorem slope_letter (i k : Fin 2) : slopeIn i (MvPolynomial.X k) = if k = i then 1 else 0 := by
  rw [slopeIn, MvPolynomial.pderiv_X, Pi.single_apply]

theorem less_comm (i j : Fin 2) : less i * less j = less j * less i := by
  refine LinearMap.ext fun p => ?_
  show slopeIn i (slopeIn j p) = slopeIn j (slopeIn i p)
  have z : ∀ (i : Fin 2) (P : Prop) [Decidable P], slopeIn i (if P then (1 : States) else 0) = 0 := fun i P _ => by
    split_ifs
    · exact (slopeIn i).map_one_eq_zero
    · exact map_zero _
  have h : ⁅slopeIn i, slopeIn j⁆ = (0 : Derivation ℂ States States) := by
    refine MvPolynomial.derivation_ext fun k => ?_
    rw [Derivation.commutator_apply, slope_letter, slope_letter, z, z, sub_self]; rfl
  have h2 := congrArg (fun D : Derivation ℂ States States => D p) h
  simp only [Derivation.commutator_apply, Derivation.coe_zero, Pi.zero_apply] at h2
  exact sub_eq_zero.1 h2

theorem less_none (i : Fin 2) : less i 1 = 0 := (slopeIn i).map_one_eq_zero

theorem mean_more (i : Fin 2) (T : Module.End ℂ States) : mean (more i * T) = 0 := by
  show MvPolynomial.constantCoeff (MvPolynomial.X i * T 1) = 0
  rw [map_mul, MvPolynomial.constantCoeff_X, zero_mul]

theorem mean_less (i : Fin 2) (T : Module.End ℂ States) : mean (T * less i) = 0 := by
  show MvPolynomial.constantCoeff (T (less i 1)) = 0
  rw [less_none, map_zero, map_zero]

theorem mean_one : mean 1 = 1 := by show MvPolynomial.constantCoeff (1 : States) = 1; exact map_one _

theorem mean_add (S T : Module.End ℂ States) : mean (S + T) = mean S + mean T := by show MvPolynomial.constantCoeff (S 1 + T 1) = _; rw [map_add]; rfl

theorem mean_smul (k : ℂ) (T : Module.End ℂ States) : mean (k • T) = k * mean T := by
  show MvPolynomial.constantCoeff (k • T 1) = k * _
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.constantCoeff_C]; rfl

/-- What is sent from far away: one less, one more. -/
def a : Module.End ℂ States := less 0

def a' : Module.End ℂ States := more 0

/-- What comes out of the edge, with the other charge. -/
def c : Module.End ℂ States := less 1

def c' : Module.End ℂ States := more 1

/-- A mixture, and what undoes it. -/
def mix (A B : ℂ) : Module.End ℂ States := A • a + B • c'

def mix' (A B : ℂ) : Module.End ℂ States := conj A • a' + conj B • c

/-- **When a mixture is a kind of quantum itself.** -/
theorem mix_ccr (A B : ℂ) : mix A B * mix' A B - mix' A B * mix A B = ((‖A‖ ^ 2 - ‖B‖ ^ 2 : ℝ) : ℂ) • (1 : Module.End ℂ States) := by
  have r0 := rules 0 0
  have r1 := rules 1 1
  have r2 := less_comm 0 1
  have r3 := more_comm 1 0
  rw [if_pos rfl, one_smul] at r0 r1
  have e : mix A B * mix' A B - mix' A B * mix A B = (A * conj A) • (less 0 * more 0 - more 0 * less 0) - (B * conj B) • (less 1 * more 1 - more 1 * less 1) + (A * conj B) • (less 0 * less 1 - less 1 * less 0) + (B * conj A) • (more 1 * more 0 - more 0 * more 1) := by
    simp only [mix, mix', a, a', c, c', add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
    module
  have n : ((‖A‖ ^ 2 - ‖B‖ ^ 2 : ℝ) : ℂ) = A * conj A - B * conj B := by rw [mul_conj', mul_conj']; push_cast; rfl
  rw [e, r0, r1, r2, r3, sub_self, sub_self, smul_zero, smul_zero, add_zero, add_zero, n]
  module

/-- **How many of them there are when nothing is sent**: `|B|²`. -/
theorem mix_mean (A B : ℂ) : mean (mix' A B * mix A B) = ((‖B‖ ^ 2 : ℝ) : ℂ) := by
  have r1 := rules 1 1
  rw [if_pos rfl, one_smul] at r1
  have r2 : less 1 * more 1 = 1 + more 1 * less 1 := by rw [← r1]; abel
  have e : mix' A B * mix A B = (conj A * A) • (more 0 * less 0) + (conj A * B) • (more 0 * more 1) + (conj B * A) • (less 1 * less 0) + (conj B * B) • (less 1 * more 1) := by
    simp only [mix, mix', a, a', c, c', add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
    module
  have n : conj B * B = ((‖B‖ ^ 2 : ℝ) : ℂ) := by rw [conj_mul']; push_cast; rfl
  rw [e, mean_add, mean_add, mean_add, mean_smul, mean_smul, mean_smul, mean_smul, mean_more, mean_more, mean_less, r2, mean_add, mean_one, mean_more, n]
  ring

/-! ## 2. The field of one frequency -/

section field
variable {u : ℝ} {φ φ₁ : ℝ → ℂ}

/-- How much of the far wave that goes in is in the field `φ P + φ̄ R`, at the distance `x`, as an operator. -/
def sends (u : ℝ) (φ φ₁ : ℝ → ℂ) (P R : Module.End ℂ States) (x : ℝ) : Module.End ℂ States := (x * φ₁ x - pp u * φ x) • P + (x * conj (φ₁ x) - pp u * conj (φ x)) • R

/-- And how much of the one that goes out. -/
def returns (u : ℝ) (φ φ₁ : ℝ → ℂ) (P R : Module.End ℂ States) (x : ℝ) : Module.End ℂ States := (x * φ₁ x - pp (-u) * φ x) • P + (x * conj (φ₁ x) - pp (-u) * conj (φ x)) • R

theorem swap_parts (v x : ℝ) : (x : ℂ) * conj (φ₁ x) - pp v * conj (φ x) = conj (x * φ₁ x - pp (-v) * φ x) := by
  have h := star_pp (-v)
  rw [neg_neg, star_def] at h
  rw [map_sub, map_mul, map_mul, conj_ofReal, h]

/-- **What returns is fixed by what is sent.** Let what is sent at the distance `x` be the quantum `a`, and what comes out of the edge a multiple of `c'`. Then what returns is a mixture, and if it is a kind of quantum itself, in the state with nothing sent there are as many as come back for one sent, less one. -/
theorem forced {x : ℝ} (hx : 0 < x) (hu : u ≠ 0) (some : 0 < goesIn u φ φ₁ x) {P : Module.End ℂ States} {r k : ℂ} (hk : k ≠ 0) (one : sends u φ φ₁ P (r • c') x = k • a) :
    ∃ A B : ℂ, returns u φ φ₁ P (r • c') x = k • mix A B ∧ ‖A‖ ^ 2 = goesOut u φ φ₁ x / goesIn u φ φ₁ x ∧
      (mix A B * mix' A B - mix' A B * mix A B = 1 → mean (mix' A B * mix A B) = ((goesOut u φ φ₁ x / goesIn u φ φ₁ x - 1 : ℝ) : ℂ)) := by
  set s := (x : ℂ) * φ₁ x - pp u * φ x with hs
  set t := (x : ℂ) * φ₁ x - pp (-u) * φ x with ht
  have d0 : 0 < 4 * u ^ 2 * x := by positivity
  have s0 : s ≠ 0 := fun h => by
    rw [goesIn, ← hs, h, norm_zero] at some
    norm_num at some
  have g1 : goesOut u φ φ₁ x / goesIn u φ φ₁ x = ‖t‖ ^ 2 / ‖s‖ ^ 2 := by rw [goesIn, goesOut, ← hs, ← ht, div_div_div_cancel_right₀ d0.ne']
  have e1 : (x : ℂ) * conj (φ₁ x) - pp u * conj (φ x) = conj t := swap_parts u x
  have e2 : (x : ℂ) * conj (φ₁ x) - pp (-u) * conj (φ x) = conj s := by rw [swap_parts, neg_neg]
  rw [sends, ← hs, e1] at one
  have hP : P = s⁻¹ • (k • a - (conj t * r) • c') := by
    have h1 : s • P = k • a - (conj t * r) • c' := by rw [← one]; module
    rw [← h1, smul_smul, inv_mul_cancel₀ s0, one_smul]
  refine ⟨t / s, k⁻¹ * (r * (conj s - t * conj t / s)), ?_, ?_, fun h => ?_⟩
  · have k1 : -(t * s⁻¹ * (conj t * r)) + conj s * r = k * (k⁻¹ * (r * (conj s - t * conj t / s))) := by field_simp; ring
    have k2 : t • (s⁻¹ • (k • a - (conj t * r) • c')) + conj s • (r • c') = (k * (t / s)) • a + (-(t * s⁻¹ * (conj t * r)) + conj s * r) • c' := by rw [div_eq_mul_inv]; module
    rw [returns, ← ht, e2, hP, k2, k1, mix]; module
  · rw [g1, norm_div, div_pow]
  · have h1 := mix_ccr (t / s) (k⁻¹ * (r * (conj s - t * conj t / s)))
    rw [h] at h1
    have h2 := congrArg mean h1
    rw [mean_smul, mean_one, mul_one] at h2
    have h3 : (1 : ℝ) = ‖t / s‖ ^ 2 - ‖k⁻¹ * (r * (conj s - t * conj t / s))‖ ^ 2 := by exact_mod_cast h2
    rw [mix_mean, g1, ← div_pow, ← norm_div]
    congr 1; linarith

/-- Such a field exists at every distance where something is sent, with what returns a kind of quantum: nothing is assumed in vain. -/
theorem field_exists {x : ℝ} (hx : 0 < x) (hu : u ≠ 0) (some : 0 < goesIn u φ φ₁ x) (more : goesIn u φ φ₁ x < goesOut u φ φ₁ x) :
    ∃ (P : Module.End ℂ States) (r : ℂ), sends u φ φ₁ P (r • c') x = (1 : ℂ) • a ∧ ∃ A B : ℂ, returns u φ φ₁ P (r • c') x = (1 : ℂ) • mix A B ∧ mix A B * mix' A B - mix' A B * mix A B = 1 := by
  set s := (x : ℂ) * φ₁ x - pp u * φ x with hs
  set t := (x : ℂ) * φ₁ x - pp (-u) * φ x with ht
  have d0 : 0 < 4 * u ^ 2 * x := by positivity
  have st : ‖s‖ ^ 2 < ‖t‖ ^ 2 := by
    rw [goesIn, goesOut, ← hs, ← ht] at more
    exact (div_lt_div_iff_of_pos_right d0).1 more
  have s0 : s ≠ 0 := fun h => by
    rw [goesIn, ← hs, h, norm_zero] at some
    norm_num at some
  have n0 : 0 < ‖s‖ := norm_pos_iff.2 s0
  have e1 : (x : ℂ) * conj (φ₁ x) - pp u * conj (φ x) = conj t := swap_parts u x
  have e2 : (x : ℂ) * conj (φ₁ x) - pp (-u) * conj (φ x) = conj s := by rw [swap_parts, neg_neg]
  set g := √(‖t‖ ^ 2 - ‖s‖ ^ 2) with hg
  have g2 : g ^ 2 = ‖t‖ ^ 2 - ‖s‖ ^ 2 := Real.sq_sqrt (by linarith)
  have g0 : 0 < g := Real.sqrt_pos.2 (by linarith)
  have gc : (g : ℂ) ≠ 0 := ofReal_ne_zero.2 g0.ne'
  have g2c : (g : ℂ) ^ 2 = t * conj t - s * conj s := by rw [mul_conj', mul_conj']; exact_mod_cast congrArg Complex.ofReal g2
  refine ⟨s⁻¹ • (a - (conj t * (g : ℂ)⁻¹) • c'), (g : ℂ)⁻¹, ?_, t / s, -((g : ℂ) / s), ?_, ?_⟩
  · rw [sends, ← hs, e1, smul_smul, mul_inv_cancel₀ s0]; module
  · have k1 : -(t * s⁻¹ * (conj t * (g : ℂ)⁻¹)) + conj s * (g : ℂ)⁻¹ = -((g : ℂ) / s) := by
      rw [show -((g : ℂ) / s) = -((g : ℂ) ^ 2) / (s * g) by field_simp, g2c]; field_simp; ring
    have k2 : t • (s⁻¹ • (a - (conj t * (g : ℂ)⁻¹) • c')) + conj s • ((g : ℂ)⁻¹ • c') = (t / s) • a + (-(t * s⁻¹ * (conj t * (g : ℂ)⁻¹)) + conj s * (g : ℂ)⁻¹) • c' := by rw [div_eq_mul_inv]; module
    rw [returns, ← ht, e2, k2, k1, mix, one_smul]
  · rw [mix_ccr, norm_div, norm_neg, norm_div, norm_real, Real.norm_of_nonneg g0.le, div_pow, div_pow, g2, ← sub_div, sub_sub_cancel, div_self (pow_pos n0 2).ne', ofReal_one, one_smul]

/-- **The extra wave is the number of pairs.** For every wave of a charged particle that falls in at the edge of the hole, what comes back for one sent, less one, goes to `number L u`: and that is the number of quanta that return when none is sent (`forced`). -/
theorem extra_is_pairs {L : ℝ} (hu : 0 < u) (h : Near (-L) u φ φ₁) (falls : Tendsto (fun x => φ₁ x + I * φ x) atTop (𝓝 0)) (some : ∃ x, 0 < x ∧ φ x ≠ 0) :
    Tendsto (fun x => goesOut u φ φ₁ x / goesIn u φ φ₁ x - 1) (𝓝[>] 0) (𝓝 (number L u)) ∧ ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < goesIn u φ φ₁ x ∧ goesIn u φ φ₁ x < goesOut u φ φ₁ x := by
  obtain ⟨sent, s0, t1, t2⟩ := comes_back hu h falls some
  have n0 := number_pos L hu
  constructor
  · have h1 := (t2.div t1 s0.ne').sub_const 1
    rwa [mul_div_cancel_right₀ _ s0.ne', add_sub_cancel_left] at h1
  · have h2 := (t2.sub t1).eventually (lt_mem_nhds (show (0 : ℝ) < (1 + number L u) * sent - sent by nlinarith [mul_pos n0 s0]))
    filter_upwards [t1.eventually (lt_mem_nhds s0), h2] with x a1 a2
    exact ⟨a1, by linarith⟩

/-- **So a charged hole makes `number (qM) (size q m M n)` pairs for each wave, with nothing sent**: near the far end there is a field in which one is sent as the quantum `a` and what returns is a quantum, and in the state with none sent the mean number of those that return is as near to it as one likes. -/
theorem pairs_from_nothing {L : ℝ} (hu : 0 < u) (h : Near (-L) u φ φ₁) (falls : Tendsto (fun x => φ₁ x + I * φ x) atTop (𝓝 0)) (some : ∃ x, 0 < x ∧ φ x ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), ∃ (P : Module.End ℂ States) (r A B : ℂ), sends u φ φ₁ P (r • c') x = a ∧ returns u φ φ₁ P (r • c') x = mix A B ∧ mix A B * mix' A B - mix' A B * mix A B = 1 ∧
      ∃ N : ℝ, mean (mix' A B * mix A B) = N ∧ |N - number L u| < δ := by
  obtain ⟨t1, t2⟩ := extra_is_pairs hu h falls some
  filter_upwards [self_mem_nhdsWithin, t2, t1.eventually (Metric.ball_mem_nhds _ hδ)] with x hx h2 h3
  have hx' : (0 : ℝ) < x := hx
  obtain ⟨P, r, e1, A, B, e2, e3⟩ := field_exists hx' hu.ne' h2.1 h2.2
  obtain ⟨A', B', f1, f2, f3⟩ := forced hx' hu.ne' h2.1 one_ne_zero e1
  have same : mix A' B' = mix A B := by rw [one_smul] at f1 e2; rw [← f1, e2]
  have coef : ∀ {S T S' T' : ℂ}, mix S T = mix S' T' → S = S' ∧ T = T' := fun {S T S' T'} he => by
    constructor
    · have := congrArg (fun Q : Module.End ℂ States => MvPolynomial.constantCoeff (Q (MvPolynomial.X 0))) he
      simpa [mix, a, c', less, more, slope_letter, MvPolynomial.smul_eq_C_mul] using this
    · have := congrArg (fun Q : Module.End ℂ States => MvPolynomial.coeff (Finsupp.single 1 1) (Q 1)) he
      simpa [mix, a, c', less, more, MvPolynomial.coeff_X', MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul] using this
  obtain ⟨q1, q2⟩ := coef same
  subst q1 q2
  refine ⟨P, r, A', B', by rw [e1, one_smul], by rw [e2, one_smul], e3, _, f3 e3, ?_⟩
  rw [Real.dist_eq] at h3
  exact h3

end field

end RH.ShrinkingPair.CountsPairs

end

#print axioms RH.ShrinkingPair.CountsPairs.mix_ccr
#print axioms RH.ShrinkingPair.CountsPairs.mix_mean
#print axioms RH.ShrinkingPair.CountsPairs.forced
#print axioms RH.ShrinkingPair.CountsPairs.field_exists
#print axioms RH.ShrinkingPair.CountsPairs.extra_is_pairs
#print axioms RH.ShrinkingPair.CountsPairs.pairs_from_nothing
