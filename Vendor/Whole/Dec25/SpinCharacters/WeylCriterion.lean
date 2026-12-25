import Vendor.Whole.Dec14.HeckeAngleLaw.HeckeAngleLaw
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# The spin characters, 6: Weyl's criterion for the classes of `SU(2)`, for any family of means

`RH.PrimeLayer.satoTate_iff_moments` (`Vendor/Whole/Dec24/PrimeLayer/SatoTate.lean`) proves, for the angles of one wave
averaged over the primes, that the Sato–Tate law is its moments. The argument uses only that the mean is linear and
bounded by the sup on `[0, π]`. Here it is stated for any family `M p` of such means indexed by `p : ℕ` along any set of
indices `Q` (in `HurwitzLaw.lean`, the odd primes and the Hurwitz quaternions of norm `p`): if the constant has mean `1`
and every character `χ_k`, `k ≥ 1`, has mean tending to `0`, then every continuous observable has mean tending to
`∫₀^π g(θ) (2/π) sin²θ dθ` (**`law_of_moments`**).

**Used by name.** `RH.HeckeAngleLaw.haar`, `continuous_haar`, `integral_su2Char_haar` (Weyl's orthogonality);
`RH.BoostRotation.su2Char`, `su2Char_zero`, `su2Char_one`, `su2Char_succ_succ`. Mathlib's
`exists_polynomial_near_of_continuousOn`.

**Restated, not imported.** `spanChars`, `cos_mul_mem`, `cos_pow_mem`, `poly_cos_mem`, `continuous_su2Char`,
`intervalIntegrable_mul_haar` and the integral estimate of `stGood_of_approx` (`Vendor/Whole/Dec24/PrimeLayer/
SatoTate.lean`) are restated here with the same proofs: importing `SatoTate.lean` (its cone runs through
`SeamAsymp` and the wave's `L`-function) takes one Lean process past the 10 GB cap of `scripts/memguard.sh` (stopped
twice, 2026-12-25), while this file needs only those six short lemmas. `spanChars` is the tree's `stSpan`, the same
definition, so nothing is new about it.

**New here.** The statement for an abstract family of means (`MeanFamily`), so that one prime at a time can use it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinCharacters

open Real
open RH.BoostRotation (su2Char)
open RH.HeckeAngleLaw (haar integral_su2Char_haar)


/-! ## Restated from `RH.PrimeLayer` (see the docstring) -/

theorem continuous_su2Char' (k : ℕ) : Continuous (su2Char k) := by
  unfold su2Char
  fun_prop

theorem intervalIntegrable_mul_haar' {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun θ => g θ * haar θ) MeasureTheory.volume 0 π :=
  (hg.mul RH.HeckeAngleLaw.continuous_haar).intervalIntegrable _ _

/-- The span of the characters (`spanChars`, the same definition). -/
abbrev spanChars : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (Set.range su2Char)

theorem su2Char_mem' (k : ℕ) : su2Char k ∈ spanChars := Submodule.subset_span ⟨k, rfl⟩

theorem cos_mul_mem' {g : ℝ → ℝ} (hg : g ∈ spanChars) : (fun θ => cos θ * g θ) ∈ spanChars := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    rcases k with _ | k
    · have e : (fun θ => cos θ * su2Char 0 θ) = (1 / 2 : ℝ) • su2Char 1 := by
        funext θ
        rw [Pi.smul_apply, smul_eq_mul, RH.BoostRotation.su2Char_zero, RH.BoostRotation.su2Char_one]
        ring
      rw [e]
      exact Submodule.smul_mem _ _ (su2Char_mem' 1)
    · have e : (fun θ => cos θ * su2Char (k + 1) θ) = (1 / 2 : ℝ) • (su2Char (k + 2) + su2Char k) := by
        funext θ
        rw [Pi.smul_apply, Pi.add_apply, smul_eq_mul, RH.BoostRotation.su2Char_succ_succ]
        ring
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ (su2Char_mem' _) (su2Char_mem' _))
  | zero =>
    have e : (fun θ => cos θ * (0 : ℝ → ℝ) θ) = 0 := by
      funext θ
      simp
    rw [e]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have e : (fun θ => cos θ * (x + y) θ) = (fun θ => cos θ * x θ) + fun θ => cos θ * y θ := by
      funext θ
      simp [mul_add]
    rw [e]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have e : (fun θ => cos θ * (a • x) θ) = a • fun θ => cos θ * x θ := by
      funext θ
      simp [mul_left_comm]
    rw [e]
    exact Submodule.smul_mem _ a hx

theorem cos_pow_mem' (n : ℕ) : (fun θ : ℝ => cos θ ^ n) ∈ spanChars := by
  induction n with
  | zero =>
    have e : (fun θ : ℝ => cos θ ^ 0) = su2Char 0 := by
      funext θ
      rw [pow_zero, RH.BoostRotation.su2Char_zero]
    rw [e]
    exact su2Char_mem' 0
  | succ n ih =>
    have e : (fun θ : ℝ => cos θ ^ (n + 1)) = fun θ => cos θ * cos θ ^ n := by
      funext θ
      rw [pow_succ]
      ring
    rw [e]
    exact cos_mul_mem' ih

/-- Every polynomial in `cos θ` is a combination of the characters (`RH.PrimeLayer.poly_cos_mem`). -/
theorem poly_cos_mem' (q : Polynomial ℝ) : (fun θ : ℝ => q.eval (cos θ)) ∈ spanChars := by
  have e : (fun θ : ℝ => q.eval (cos θ)) =
      ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i • fun θ : ℝ => cos θ ^ i := by
    funext θ
    rw [Polynomial.eval_eq_sum_range, Finset.sum_apply]
    simp
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (cos_pow_mem' i)

/-! ## The criterion -/

/-- **A family of means of observables on `[0, π]`**, indexed by `p` along the indices `Q`: linear, and bounded by
the sup on `[0, π]` at the indices in `Q`. -/
structure MeanFamily (M : ℕ → (ℝ → ℝ) → ℝ) (Q : ℕ → Prop) : Prop where
  add : ∀ p f g, M p (f + g) = M p f + M p g
  smul : ∀ p (a : ℝ) f, M p (a • f) = a * M p f
  bound : ∀ p, Q p → ∀ (g : ℝ → ℝ) (B : ℝ), (∀ θ ∈ Set.Icc (0 : ℝ) π, |g θ| ≤ B) → |M p g| ≤ B

/-- An observable whose mean tends to its Sato–Tate mean along `Q`. -/
def LawGood (M : ℕ → (ℝ → ℝ) → ℝ) (Q : ℕ → Prop) (g : ℝ → ℝ) : Prop :=
  Continuous g ∧ ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p : ℕ, Q p → P ≤ p → |M p g - ∫ θ in (0 : ℝ)..π, g θ * haar θ| < ε

variable {M : ℕ → (ℝ → ℝ) → ℝ} {Q : ℕ → Prop}

theorem MeanFamily.sub (hM : MeanFamily M Q) (p : ℕ) (f g : ℝ → ℝ) : M p (f - g) = M p f - M p g := by
  have h := hM.add p f ((-1 : ℝ) • g)
  rw [hM.smul] at h
  rw [show f - g = f + (-1 : ℝ) • g by funext θ; simp [sub_eq_add_neg], h]
  ring

theorem MeanFamily.zero (hM : MeanFamily M Q) (p : ℕ) : M p 0 = 0 := by
  have h := hM.smul p 0 0
  rw [zero_smul, zero_mul] at h
  exact h

theorem lawGood_zero (hM : MeanFamily M Q) : LawGood M Q 0 :=
  ⟨continuous_const, fun ε hε => ⟨0, fun p _ _ => by simp [hM.zero p, hε]⟩⟩

theorem LawGood.add (hM : MeanFamily M Q) {f g : ℝ → ℝ} (hf : LawGood M Q f) (hg : LawGood M Q g) :
    LawGood M Q (f + g) := by
  refine ⟨hf.1.add hg.1, fun ε hε => ?_⟩
  obtain ⟨P₁, h₁⟩ := hf.2 (ε / 2) (by positivity)
  obtain ⟨P₂, h₂⟩ := hg.2 (ε / 2) (by positivity)
  refine ⟨max P₁ P₂, fun p hp hP => ?_⟩
  have e : ∫ θ in (0 : ℝ)..π, (f + g) θ * haar θ =
      (∫ θ in (0 : ℝ)..π, f θ * haar θ) + ∫ θ in (0 : ℝ)..π, g θ * haar θ := by
    rw [← intervalIntegral.integral_add (intervalIntegrable_mul_haar' hf.1)
      (intervalIntegrable_mul_haar' hg.1)]
    congr 1; funext θ; simp [add_mul]
  rw [hM.add, e]
  have a1 := h₁ p hp (le_of_max_le_left hP)
  have a2 := h₂ p hp (le_of_max_le_right hP)
  calc |M p f + M p g - ((∫ θ in (0 : ℝ)..π, f θ * haar θ) + ∫ θ in (0 : ℝ)..π, g θ * haar θ)|
      = |(M p f - ∫ θ in (0 : ℝ)..π, f θ * haar θ) + (M p g - ∫ θ in (0 : ℝ)..π, g θ * haar θ)| := by
        ring_nf
    _ ≤ _ := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add a1 a2
    _ = ε := by ring

theorem LawGood.smul (hM : MeanFamily M Q) {f : ℝ → ℝ} (hf : LawGood M Q f) (a : ℝ) : LawGood M Q (a • f) := by
  refine ⟨continuous_const.mul hf.1, fun ε hε => ?_⟩
  obtain ⟨P, hP⟩ := hf.2 (ε / (|a| + 1)) (by positivity)
  refine ⟨P, fun p hp hPp => ?_⟩
  have e : ∫ θ in (0 : ℝ)..π, (a • f) θ * haar θ = a * ∫ θ in (0 : ℝ)..π, f θ * haar θ := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext θ; simp [mul_assoc]
  rw [hM.smul, e, ← mul_sub, abs_mul]
  have h := hP p hp hPp
  have ha : 0 < |a| + 1 := by positivity
  calc |a| * |M p f - ∫ θ in (0 : ℝ)..π, f θ * haar θ| ≤ (|a| + 1) * |M p f - ∫ θ in (0 : ℝ)..π, f θ * haar θ| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (|a| + 1) * (ε / (|a| + 1)) := mul_lt_mul_of_pos_left h ha
    _ = ε := by field_simp

/-- **Weyl's criterion for the classes of `SU(2)`**: for a family of means, if the constant has mean `1` along `Q`
and every character `χ_k` (`k ≥ 1`) has mean tending to `0`, then every continuous observable `f` has mean tending to
its Sato–Tate mean `∫₀^π f(θ) (2/π) sin²θ dθ`. -/
theorem law_of_moments (hM : MeanFamily M Q) (h0 : ∀ p, Q p → M p (su2Char 0) = 1)
    (hmom : ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p : ℕ, Q p → P ≤ p → |M p (su2Char k)| < ε)
    {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ ε : ℝ, 0 < ε → ∃ P : ℕ, ∀ p : ℕ, Q p → P ≤ p → |M p f - ∫ θ in (0 : ℝ)..π, f θ * haar θ| < ε := by
  -- the characters, then their span
  have hchar : ∀ k, LawGood M Q (su2Char k) := fun k => by
    refine ⟨continuous_su2Char' k, fun ε hε => ?_⟩
    rw [integral_su2Char_haar]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨0, fun p hp _ => by rw [h0 p hp, if_pos rfl, sub_self, abs_zero]; exact hε⟩
    · obtain ⟨P, hP⟩ := hmom k hk ε hε
      exact ⟨P, fun p hp hPp => by rw [if_neg hk.ne', sub_zero]; exact hP p hp hPp⟩
  have hspan : ∀ g ∈ spanChars, LawGood M Q g := fun g hg => by
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact hchar k
    | zero => exact lawGood_zero hM
    | add x y _ _ hx hy => exact hx.add hM hy
    | smul a x _ hx => exact hx.smul hM a
  intro ε hε
  have hcont : ContinuousOn (fun x : ℝ => f (Real.arccos x)) (Set.Icc (-1) 1) :=
    (hf.comp Real.continuous_arccos).continuousOn
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn (-1) 1 _ hcont (ε / 4) (by positivity)
  set P : ℝ → ℝ := fun θ => q.eval (Real.cos θ)
  have hPg : LawGood M Q P := hspan P (poly_cos_mem' q)
  have hclose : ∀ θ ∈ Set.Icc (0 : ℝ) π, |f θ - P θ| ≤ ε / 4 := fun θ hθ => by
    have h1 := hq (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    rw [Real.arccos_cos hθ.1 hθ.2] at h1
    rw [abs_sub_comm]
    exact h1.le
  have hint : |(∫ θ in (0 : ℝ)..π, f θ * haar θ) - ∫ θ in (0 : ℝ)..π, P θ * haar θ| ≤ ε / 2 := by
    rw [← intervalIntegral.integral_sub (intervalIntegrable_mul_haar' hf)
      (intervalIntegrable_mul_haar' hPg.1)]
    have hb : ∀ θ ∈ Set.uIoc (0 : ℝ) π, ‖f θ * haar θ - P θ * haar θ‖ ≤ ε / 4 * (2 / π) := fun θ hθ => by
      rw [Set.uIoc_of_le Real.pi_pos.le] at hθ
      have hh0 : 0 ≤ haar θ := by unfold haar; positivity
      have hh1 : haar θ ≤ 2 / π := by
        unfold haar
        exact mul_le_of_le_one_right (by positivity) (Real.sin_sq_le_one θ)
      rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hh0]
      exact mul_le_mul (hclose θ ⟨hθ.1.le, hθ.2⟩) hh1 hh0 (by positivity)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.pi_pos] at h1
    calc _ ≤ ε / 4 * (2 / π) * π := h1
      _ = ε / 2 := by
        have := Real.pi_pos.ne'
        field_simp
        ring
  obtain ⟨N, hN⟩ := hPg.2 (ε / 4) (by positivity)
  refine ⟨N, fun p hp hNp => ?_⟩
  have hm : |M p f - M p P| ≤ ε / 4 := by
    rw [← hM.sub]; exact hM.bound p hp _ _ hclose
  have h2 := hN p hp hNp
  calc |M p f - ∫ θ in (0 : ℝ)..π, f θ * haar θ|
      = |(M p f - M p P) + (M p P - ∫ θ in (0 : ℝ)..π, P θ * haar θ) -
          ((∫ θ in (0 : ℝ)..π, f θ * haar θ) - ∫ θ in (0 : ℝ)..π, P θ * haar θ)| := by ring_nf
    _ ≤ |M p f - M p P| + |M p P - ∫ θ in (0 : ℝ)..π, P θ * haar θ| +
          |(∫ θ in (0 : ℝ)..π, f θ * haar θ) - ∫ θ in (0 : ℝ)..π, P θ * haar θ| :=
        (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
    _ < ε / 4 + ε / 4 + ε / 2 := by linarith
    _ = ε := by ring

end RH.SpinCharacters

#print axioms RH.SpinCharacters.law_of_moments
