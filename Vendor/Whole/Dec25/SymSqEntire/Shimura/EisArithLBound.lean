import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.DirichletCharacter.Bounds

/-!
# Dirichlet `L`-functions right of `0`, bounded uniformly in the modulus

For every Dirichlet character `χ` mod `Q` and every compact `K ⊆ {Re w > 0, w ≠ 1}` there is one `M`, independent of
`Q` and `χ`, with `‖L(w, χ)‖ ≤ M Q` on `K` (`exists_LFunction_bound`). For `χ ≠ 1` this is Abel summation:
`L(w, χ) = w ∫₁^∞ S(x) x^{−w−1} dx` on `Re w > 0` (`LFunction_eq_abel`), with `|S(x)| ≤ Q` because a full period of
`χ` sums to `0` (`norm_partialSum_le`), so `‖L(w, χ)‖ ≤ ‖w‖ Q / Re w` (`norm_LFunction_le`). For `χ = 1`,
`L(w, 1) = ∏_{p ∣ Q} (1 − p^{−w}) ζ(w)` and the product is at most `∏_{p ∣ Q} p ≤ Q`.

This is the analytic input of `EisArith` (Shimura's integral, piece 6): the coefficients `ζ(4u) Z(n, u)` are quadratic
`L`-values `L(2u, χ_n)` times Dirichlet polynomials, and the bound polynomial in `n` needs the `L`-value bound polynomial
in the conductor.

**Used by name.** `Vendor/Whole/Nov16/ChiGen.lean` (`RH.ChiGen.LFunction_eq`, `differentiableOn_genMellin`): the same
Abel-summation argument for real characters with nonnegative partial sums; here it is redone for any nontrivial complex
character (the nonnegativity is dropped and `|S| ≤ Q` replaces the bound). Mathlib's `LSeries_eq_mul_integral`,
`mellin_differentiableAt_of_isBigO_rpow`, `DirichletCharacter.LFunction_eq_LSeries`, `differentiable_LFunction`,
`LFunctionTrivChar_eq_mul_riemannZeta`, `MulChar.sum_eq_zero_of_ne_one`, `DirichletCharacter.norm_le_one`.
**New**: the bound on partial sums, the representation on `Re w > 0` for every nontrivial `χ`, and the bound uniform in
the modulus. (Searched: `lean_tree_search` for `norm_LFunction|LFunction.*le|convexity bound|Pólya` finds `ChiGen`,
GrhCompact's Pólya–Vinogradov and nothing stating a bound on `L(w, χ)` uniform in `χ`.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace RH.GravityLaw.SymSqEntireProof.Shimura

open Complex MeasureTheory Set Filter Topology Finset

variable {Q : ℕ} [NeZero Q]

/-- A full period of a nontrivial character sums to `0`, from any starting point. -/
lemma sum_range_shift_eq_zero (χ : DirichletCharacter ℂ Q) (hχ : χ ≠ 1) (c : ℕ) :
    ∑ i ∈ range Q, χ ((c + i : ℕ) : ZMod Q) = 0 := by
  have h1 : ∑ i ∈ range Q, χ ((c + i : ℕ) : ZMod Q) = ∑ a : ZMod Q, χ ((c : ZMod Q) + a) := by
    refine Finset.sum_bij' (fun i _ => (i : ZMod Q)) (fun a _ => a.val) (fun _ _ => Finset.mem_univ _)
      (fun a _ => Finset.mem_range.2 (ZMod.val_lt a)) (fun i hi => ZMod.val_cast_of_lt (Finset.mem_range.1 hi))
      (fun a _ => ZMod.natCast_zmod_val a) (fun i _ => by push_cast; rfl)
  rw [h1, Fintype.sum_equiv (Equiv.addLeft (c : ZMod Q)) (fun a => χ ((c : ZMod Q) + a)) (fun a => χ a)
    (fun _ => rfl)]
  exact MulChar.sum_eq_zero_of_ne_one hχ

/-- **The partial sums of a nontrivial character are bounded by its modulus.** -/
lemma norm_partialSum_le (χ : DirichletCharacter ℂ Q) (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Icc 1 n, χ (k : ZMod Q)‖ ≤ Q := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < Q
    · calc ‖∑ k ∈ Icc 1 n, χ (k : ZMod Q)‖ ≤ ∑ k ∈ Icc 1 n, ‖χ (k : ZMod Q)‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Icc 1 n, (1 : ℝ) := Finset.sum_le_sum (fun k _ => χ.norm_le_one _)
        _ = n := by simp
        _ ≤ Q := by exact_mod_cast hn.le
    · replace hn : Q ≤ n := Nat.le_of_not_lt hn
      have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
      have hI : ∀ m : ℕ, Finset.Icc 1 m = Finset.Ico 1 (m + 1) := fun m => by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      have hsplit : ∑ k ∈ Icc 1 n, χ (k : ZMod Q) =
          ∑ k ∈ Icc 1 (n - Q), χ (k : ZMod Q) + ∑ i ∈ range Q, χ ((n - Q + 1 + i : ℕ) : ZMod Q) := by
        rw [hI, hI, ← Finset.sum_Ico_consecutive _ (show 1 ≤ n - Q + 1 by omega)
          (show n - Q + 1 ≤ n + 1 by omega), Finset.sum_Ico_eq_sum_range _ (n - Q + 1) (n + 1),
          show n + 1 - (n - Q + 1) = Q by omega]
      rw [hsplit, sum_range_shift_eq_zero χ hχ, add_zero]
      exact ih (n - Q) (by omega)

/-- `S(x) = ∑_{1 ≤ k ≤ x} χ(k)`. -/
def partialS (χ : DirichletCharacter ℂ Q) (x : ℝ) : ℂ := ∑ k ∈ Icc 1 ⌊x⌋₊, χ (k : ZMod Q)

lemma measurable_partialS (χ : DirichletCharacter ℂ Q) : Measurable (partialS χ) :=
  (measurable_from_nat (f := fun n : ℕ => ∑ k ∈ Icc 1 n, χ (k : ZMod Q))).comp Nat.measurable_floor

/-- `S` on `(1, ∞)`, `0` elsewhere. -/
def abelF (χ : DirichletCharacter ℂ Q) (x : ℝ) : ℂ := Set.indicator (Ioi (1 : ℝ)) (partialS χ) x

lemma norm_abelF_le (χ : DirichletCharacter ℂ Q) (hχ : χ ≠ 1) (x : ℝ) : ‖abelF χ x‖ ≤ Q := by
  unfold abelF
  by_cases hx : x ∈ Ioi (1 : ℝ)
  · rw [Set.indicator_of_mem hx]; exact norm_partialSum_le χ hχ _
  · rw [Set.indicator_of_notMem hx, norm_zero]; positivity

lemma measurable_abelF (χ : DirichletCharacter ℂ Q) : Measurable (abelF χ) :=
  (measurable_partialS χ).indicator measurableSet_Ioi

lemma mellin_abelF (χ : DirichletCharacter ℂ Q) (s : ℂ) :
    mellin (abelF χ) (-s) = ∫ x in Ioi (1 : ℝ), partialS χ x * (x : ℂ) ^ (-(s + 1)) := by
  unfold mellin abelF
  have h : ∀ x : ℝ, (x : ℂ) ^ (-s - 1) • Set.indicator (Ioi (1 : ℝ)) (partialS χ) x
      = Set.indicator (Ioi (1 : ℝ)) (fun y => partialS χ y * (y : ℂ) ^ (-(s + 1))) x := by
    intro x
    by_cases hx : x ∈ Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, smul_eq_mul, mul_comm]
      congr 2
      ring
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]
  simp_rw [h]
  rw [setIntegral_indicator measurableSet_Ioi]
  congr 1
  rw [Set.Ioi_inter_Ioi, max_eq_right zero_le_one]

/-- `w ↦ w ∫₁^∞ S(x) x^{−w−1} dx` is holomorphic on `Re w > 0`. -/
lemma differentiableOn_abel (χ : DirichletCharacter ℂ Q) (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (fun s : ℂ => s * mellin (abelF χ) (-s)) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  refine (differentiableAt_id.mul ?_).differentiableWithinAt
  have hloc : LocallyIntegrableOn (abelF χ) (Ioi 0) volume := by
    intro x _
    refine ⟨Ioo (x - 1) (x + 1), nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by linarith)), ?_⟩
    exact Measure.integrableOn_of_bounded (M := (Q : ℝ)) (by simp [Real.volume_Ioo])
      (measurable_abelF χ).aestronglyMeasurable (ae_of_all _ (norm_abelF_le χ hχ))
  have hO : abelF χ =O[atTop] fun x : ℝ => x ^ (-(0 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (Q : ℝ) (Eventually.of_forall fun x => ?_)
    simp only [neg_zero, Real.rpow_zero, norm_one, mul_one]
    exact norm_abelF_le χ hχ x
  have hO0 : abelF χ =O[𝓝[>] (0 : ℝ)] fun x : ℝ => x ^ (-(-s.re - 1)) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    have : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
    filter_upwards [this] with x hx
    have hnot : x ∉ Ioi (1 : ℝ) := fun h => by simp at h; linarith [hx.2]
    simp [abelF, Set.indicator_of_notMem hnot]
  have hd := mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -s.re - 1) (s := -s) hloc hO
    (by simp; linarith) hO0 (by simp)
  exact hd.comp s differentiableAt_id.neg

/-- Abel summation on `Re w > 1`. -/
lemma LFunction_eq_abel_of_one_lt (χ : DirichletCharacter ℂ Q) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction χ s = s * mellin (abelF χ) (-s) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, χ (k : ZMod Q)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (0 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Q : ℝ) (Eventually.of_forall fun n => ?_)
    rw [Real.rpow_zero, norm_one, mul_one]
    exact norm_partialSum_le χ hχ n
  rw [LSeries_eq_mul_integral (fun n : ℕ => χ (n : ZMod Q)) le_rfl (by linarith)
    (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs) hO, mellin_abelF]
  rfl

/-- **Abel summation on `Re w > 0`**: `L(w, χ) = w ∫₁^∞ S(x) x^{−w−1} dx` for every nontrivial `χ`. -/
theorem LFunction_eq_abel (χ : DirichletCharacter ℂ Q) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s = s * mellin (abelF χ) (-s) := by
  set U : Set ℂ := {z : ℂ | 0 < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have h1 : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hUo
  have h2 : AnalyticOnNhd ℂ (fun z : ℂ => z * mellin (abelF χ) (-z)) U :=
    (differentiableOn_abel χ hχ).analyticOnNhd hUo
  have h2U : ((2 : ℝ) : ℂ) ∈ U := by show (0 : ℝ) < ((2 : ℝ) : ℂ).re; simp
  have hW : {z : ℂ | 1 < z.re} ∈ 𝓝 ((2 : ℝ) : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show (1 : ℝ) < ((2 : ℝ) : ℂ).re; simp)
  have hev : DirichletCharacter.LFunction χ =ᶠ[𝓝 ((2 : ℝ) : ℂ)] fun z : ℂ => z * mellin (abelF χ) (-z) := by
    filter_upwards [hW] with z hz using LFunction_eq_abel_of_one_lt χ hχ hz
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 hUc h2U hev hs

/-- **`‖L(w, χ)‖ ≤ ‖w‖ Q / Re w`** on `Re w > 0` for every nontrivial `χ` mod `Q`. -/
theorem norm_LFunction_le (χ : DirichletCharacter ℂ Q) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ ‖s‖ * Q / s.re := by
  rw [LFunction_eq_abel χ hχ hs, norm_mul, mellin_abelF]
  have ha : -(s.re + 1) < -1 := by linarith
  have hint : IntegrableOn (fun x : ℝ => (Q : ℝ) * x ^ (-(s.re + 1))) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt ha one_pos).const_mul _
  have hle : ‖∫ x in Ioi (1 : ℝ), partialS χ x * (x : ℂ) ^ (-(s + 1))‖ ≤
      ∫ x in Ioi (1 : ℝ), (Q : ℝ) * x ^ (-(s.re + 1)) := by
    refine norm_integral_le_of_norm_le hint (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
    have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have : (-(s + 1)).re = -(s.re + 1) := by simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (norm_partialSum_le χ hχ _) (Real.rpow_nonneg hx0.le _)
  have hval : ∫ x in Ioi (1 : ℝ), (Q : ℝ) * x ^ (-(s.re + 1)) = Q / s.re := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt ha one_pos, Real.one_rpow]
    have hne : s.re ≠ 0 := hs.ne'
    have : -(s.re + 1) + 1 = -s.re := by ring
    rw [this]
    field_simp
  rw [hval] at hle
  calc ‖s‖ * ‖∫ x in Ioi (1 : ℝ), partialS χ x * (x : ℂ) ^ (-(s + 1))‖ ≤ ‖s‖ * (Q / s.re) :=
        mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    _ = ‖s‖ * Q / s.re := by ring

/-- `‖∏_{p ∣ Q} (1 − p^{−w})‖ ≤ Q` on `Re w ≥ 0`. -/
lemma norm_prod_primeFactors_le {s : ℂ} (hs : 0 ≤ s.re) :
    ‖∏ p ∈ Q.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ Q := by
  rw [norm_prod]
  calc ∏ p ∈ Q.primeFactors, ‖1 - (p : ℂ) ^ (-s)‖ ≤ ∏ p ∈ Q.primeFactors, (p : ℝ) := by
        refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun p hp => ?_)
        have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
        have hp0 : 0 < p := by omega
        calc ‖1 - (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := by
              rw [norm_one, Complex.norm_natCast_cpow_of_pos hp0]
              gcongr
              exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp0) (by simp; linarith)
          _ ≤ p := by exact_mod_cast hp2
    _ = ((∏ p ∈ Q.primeFactors, p : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ Q := by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne Q)) (Nat.prod_primeFactors_dvd Q)

/-- **The `L`-value bound uniform in the modulus.** On a compact `K ⊆ {Re w > 0, w ≠ 1}` there is one `M ≥ 0` with
`‖L(w, χ)‖ ≤ M Q` for every modulus `Q`, every Dirichlet character `χ` mod `Q` and every `w ∈ K`. -/
theorem exists_LFunction_bound (K : Set ℂ) (hK : IsCompact K) (hK0 : ∀ w ∈ K, 0 < w.re ∧ w ≠ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q), ∀ w ∈ K,
      ‖DirichletCharacter.LFunction χ w‖ ≤ M * Q := by
  rcases K.eq_empty_or_nonempty with hKe | hne
  · exact ⟨0, le_rfl, fun Q _ χ w hw => by simp [hKe] at hw⟩
  obtain ⟨w0, hw0K, hw0⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
  have hσ : 0 < w0.re := (hK0 w0 hw0K).1
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hzc : ContinuousOn riemannZeta K := fun w hw =>
    (differentiableAt_riemannZeta (hK0 w hw).2).continuousAt.continuousWithinAt
  obtain ⟨Cz, hCz⟩ := hK.exists_bound_of_continuousOn hzc
  have hR0 : 0 ≤ R := le_trans (norm_nonneg _) (hR w0 hw0K)
  refine ⟨R / w0.re + max Cz 0, by positivity, fun Q _ χ w hw => ?_⟩
  have hwre : w0.re ≤ w.re := hw0 hw
  have hwpos : 0 < w.re := (hK0 w hw).1
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  by_cases hχ : χ = 1
  · subst hχ
    have h := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := Q) (hK0 w hw).2
    simp only [DirichletCharacter.LFunctionTrivChar] at h
    rw [h, norm_mul]
    calc ‖∏ p ∈ Q.primeFactors, (1 - (p : ℂ) ^ (-w))‖ * ‖riemannZeta w‖ ≤ Q * max Cz 0 :=
          mul_le_mul (norm_prod_primeFactors_le hwpos.le) ((hCz w hw).trans (le_max_left _ _))
            (norm_nonneg _) hQ0
      _ ≤ (R / w0.re + max Cz 0) * Q := by nlinarith [div_nonneg hR0 hσ.le]
  · calc ‖DirichletCharacter.LFunction χ w‖ ≤ ‖w‖ * Q / w.re := norm_LFunction_le χ hχ hwpos
      _ ≤ R * Q / w0.re := by
          rw [div_le_div_iff₀ hwpos hσ]
          have h1 : ‖w‖ * Q * w0.re ≤ R * Q * w0.re :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hR w hw) hQ0) hσ.le
          have h2 : R * Q * w0.re ≤ R * Q * w.re := mul_le_mul_of_nonneg_left hwre (by positivity)
          linarith
      _ = (R / w0.re) * Q := by ring
      _ ≤ (R / w0.re + max Cz 0) * Q := by nlinarith [le_max_right Cz 0]

end RH.GravityLaw.SymSqEntireProof.Shimura

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.norm_partialSum_le
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.LFunction_eq_abel
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.norm_LFunction_le
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.exists_LFunction_bound
