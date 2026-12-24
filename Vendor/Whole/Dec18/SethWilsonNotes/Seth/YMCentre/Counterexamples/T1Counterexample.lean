import Mathlib

/-!
# T1 interface counterexamples R1, R2, C1-drop (`YMCentre/Counterexamples/T1Counterexample.lean`)

AG's cheap witnesses, `scratch/antigravity/T1_REFUTATIONS.md` (PREREG-PATH-T1-REFUTE-V1). AG supplied
the Props and witnesses; the Lean proofs are new. Nothing here is about Yang–Mills. Each result fixes
one quantifier of `OneSidedRPDecay` / Lemma C1.
* `summableGramImpliesGap_false` (R1): time-summable RP correlators do not give a gap.
  Witness: `w_n = 4^{-(n+1)}`, `λ_n = 1 - 2^{-(n+1)}`.
* `oneObservableDecayImpliesGap_false` (R2): exponential decay of ONE observable does not give a
  gap. Witness: `T = diag(1, 1/2, 1)` on `ℝ³`, `Ω = e₀`, `ψ₁ = e₁`, failing on `e₂`.
* `gramWindows_without_selfAdjoint_false` (C1-drop): `norm_le_of_gram_windows`
  (`YMCentre/LogConvexGap.lean`) without its symmetry hypothesis is false on `ℝ²`.
  Witness: `S = [[0,2],[0,0]]`, `ψ = e₁`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Counterexamples.T1

/-! ## R1: summability is not a gap -/

/-- R1 (AG, verbatim): time-summable spectral Gram data force a gap. FALSE. -/
def SummableGramImpliesGap : Prop :=
  ∀ (lam w : ℕ → ℝ), (∀ n, 0 ≤ w n) → (∀ n, lam n ∈ Set.Ico (0 : ℝ) 1) →
    Summable (fun t : ℕ => ∑' n : ℕ, w n * lam n ^ t) →
    ∃ m > 0, ∀ n, w n ≠ 0 → lam n ≤ Real.exp (-m)

/-- R1 witness weights `4^{-(n+1)}`. -/
def r1w (n : ℕ) : ℝ := (1 / 4) ^ (n + 1)

/-- R1 witness eigenvalues `1 - 2^{-(n+1)}`. -/
def r1lam (n : ℕ) : ℝ := 1 - (1 / 2) ^ (n + 1)

lemma r1lam_mem (n : ℕ) : r1lam n ∈ Set.Ico (0 : ℝ) 1 := by
  have h1 := pow_le_one₀ (n := n + 1) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h2 := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n + 1)
  exact ⟨by rw [r1lam]; linarith, by rw [r1lam]; linarith⟩

lemma r1_summable : Summable (fun t : ℕ => ∑' n : ℕ, r1w n * r1lam n ^ t) := by
  have hf0 : 0 ≤ fun p : ℕ × ℕ => r1w p.1 * r1lam p.1 ^ p.2 := fun p =>
    mul_nonneg (by rw [r1w]; positivity) (pow_nonneg (r1lam_mem p.1).1 _)
  have hrow : ∀ n, ∑' t : ℕ, r1w n * r1lam n ^ t = (1 / 2) * (1 / 2) ^ n := fun n => by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (r1lam_mem n).1 (r1lam_mem n).2, r1w, r1lam]
    have h2 : (0 : ℝ) < (1 / 2) ^ (n + 1) := by positivity
    rw [sub_sub_cancel, show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num, mul_pow, mul_assoc,
      mul_inv_cancel₀ h2.ne', mul_one]
    ring
  have hf : Summable fun p : ℕ × ℕ => r1w p.1 * r1lam p.1 ^ p.2 :=
    (summable_prod_of_nonneg hf0).mpr
      ⟨fun n => (summable_geometric_of_lt_one (r1lam_mem n).1 (r1lam_mem n).2).mul_left (r1w n),
        (summable_geometric_two.mul_left (1 / 2)).congr fun n => (hrow n).symm⟩
  have hg0 : 0 ≤ fun p : ℕ × ℕ => r1w p.2 * r1lam p.2 ^ p.1 := fun p => hf0 p.swap
  exact ((summable_prod_of_nonneg hg0).mp hf.prod_symm).2

/-- **R1 is false.** -/
theorem summableGramImpliesGap_false : ¬ SummableGramImpliesGap := by
  intro h
  obtain ⟨m, hm, hgap⟩ := h r1lam r1w (fun n => by rw [r1w]; positivity) r1lam_mem r1_summable
  have he : Real.exp (-m) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr he) (by norm_num : (1 / 2 : ℝ) < 1)
  have h1 := hgap n (by rw [r1w]; positivity)
  have h2 : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
  rw [r1lam] at h1
  linarith

/-! ## R2: one observable is not a gap -/

/-- R2 (AG, verbatim): exponential decay of one observable forces a gap. FALSE. -/
def OneObservableDecayImpliesGap : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (Ω ψ₁ : H) (T : H →L[ℝ] H),
    ‖Ω‖ = 1 → T Ω = Ω → (∀ x y : H, inner ℝ (T x) y = inner ℝ x (T y)) →
    (∀ x : H, ‖T x‖ ≤ ‖x‖) → inner ℝ Ω ψ₁ = 0 →
    (∃ m > 0, ∃ K : ℝ, ∀ s : ℕ, ‖(T ^ s) ψ₁‖ ^ 2 ≤ K * Real.exp (-(2 * m * s))) →
    ∃ m > 0, ∀ φ : H, inner ℝ Ω φ = 0 → ‖T φ‖ ≤ Real.exp (-m) * ‖φ‖

/-- Standard basis vector of `ℝⁿ`. -/
abbrev e {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1

lemma inner_e {n : ℕ} (i j : Fin n) : inner ℝ (e i) (e j) = if i = j then 1 else 0 := by
  rw [EuclideanSpace.inner_single_left]
  by_cases h : i = j <;> simp [h]

lemma norm_e {n : ℕ} (i : Fin n) : ‖e i‖ = 1 := by simp [e]

/-- `diag(1, 1/2, 1)`. -/
def r2T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.id ℝ _ - (1 / 2 : ℝ) • (innerSL ℝ (e 1)).smulRight (e 1)

lemma r2T_apply (x : EuclideanSpace ℝ (Fin 3)) :
    r2T x = x - (1 / 2 * inner ℝ (e 1) x) • e 1 := by
  simp [r2T, smul_smul]

lemma r2T_e1 : r2T (e 1) = (1 / 2 : ℝ) • e 1 := by
  rw [r2T_apply, inner_e, if_pos rfl]; module

lemma r2T_pow_e1 (s : ℕ) : (r2T ^ s) (e 1) = ((1 / 2 : ℝ) ^ s) • e 1 := by
  rw [FunLike.coe_pow_eq_iterate]
  induction s with
  | zero => simp
  | succ s ih => rw [Function.iterate_succ_apply', ih, map_smul, r2T_e1, smul_smul, pow_succ]

/-- **R2 is false.** -/
theorem oneObservableDecayImpliesGap_false : ¬ OneObservableDecayImpliesGap := by
  intro h
  have hsym : ∀ x y, inner ℝ (r2T x) y = inner ℝ x (r2T y) := fun x y => by
    rw [r2T_apply, r2T_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm x (e 1)]
    ring
  have hcon : ∀ x, ‖r2T x‖ ≤ ‖x‖ := fun x => by
    have h2 : ‖r2T x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [r2T_apply, norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_e,
        real_inner_comm x (e 1), Real.norm_eq_abs, mul_one, sq_abs]
      nlinarith [sq_nonneg (inner ℝ (e 1) x)]
    nlinarith [norm_nonneg (r2T x), norm_nonneg x]
  have hdecay : ∃ m > 0, ∃ K : ℝ, ∀ s : ℕ,
      ‖(r2T ^ s) (e 1)‖ ^ 2 ≤ K * Real.exp (-(2 * m * s)) := by
    refine ⟨Real.log 2, Real.log_pos (by norm_num), 1, fun s => le_of_eq ?_⟩
    rw [r2T_pow_e1, norm_smul, norm_e, mul_one, Real.norm_eq_abs, sq_abs, one_mul,
      show -(2 * Real.log 2 * (s : ℝ)) = ((2 * s : ℕ) : ℝ) * (-Real.log 2) by push_cast; ring,
      Real.exp_nat_mul, Real.exp_neg, Real.exp_log two_pos]
    ring
  obtain ⟨m, hm, hgap⟩ := h (EuclideanSpace ℝ (Fin 3)) (e 0) (e 1) r2T (norm_e 0)
    (by rw [r2T_apply, inner_e]; simp) hsym hcon (by rw [inner_e]; simp) hdecay
  have h2 := hgap (e 2) (by rw [inner_e]; simp)
  rw [r2T_apply, inner_e] at h2
  simp at h2
  linarith [Real.exp_lt_one_iff.mpr (show -m < 0 by linarith)]

/-! ## C1-drop: Lemma C1 needs symmetry -/

/-- `[[0,2],[0,0]]`: `S x = 2 ⟪e₁, x⟫ e₀`. -/
def c1S : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (innerSL ℝ (e 1)).smulRight ((2 : ℝ) • e 0)

lemma c1S_apply (x : EuclideanSpace ℝ (Fin 2)) : c1S x = inner ℝ (e 1) x • (2 : ℝ) • e 0 := by
  simp [c1S]

/-- **C1 without symmetry is false.** -/
theorem gramWindows_without_selfAdjoint_false :
    ¬ ∀ (S : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (ψ : EuclideanSpace ℝ (Fin 2)) (m K : ℝ),
      (∀ s₀ : ℕ, ∃ s ≥ s₀, ‖S^[s] ψ‖ ^ 2 ≤ K * Real.exp (-(2 * m * s))) →
      ‖S ψ‖ ≤ Real.exp (-m) * ‖ψ‖ := by
  intro h
  have h0 : c1S (e 0) = 0 := by rw [c1S_apply, inner_e]; simp
  have h1 : c1S (e 1) = (2 : ℝ) • e 0 := by rw [c1S_apply, inner_e]; simp
  have hnil : ∀ s, c1S^[s + 2] (e 1) = 0 := fun s => by
    rw [Function.iterate_add_apply]
    have : c1S^[2] (e 1) = 0 := by
      show c1S (c1S (e 1)) = 0
      rw [h1, map_smul, h0, smul_zero]
    rw [this]
    exact Function.iterate_fixed (map_zero c1S) s
  have hb := h c1S (e 1) 1 1 fun s₀ => ⟨s₀ + 2, by omega, by
    rw [hnil, norm_zero, zero_pow two_ne_zero]; positivity⟩
  rw [h1, norm_smul, norm_e, norm_e, Real.norm_eq_abs, abs_two] at hb
  linarith [Real.exp_lt_one_iff.mpr (show -(1 : ℝ) < 0 by norm_num)]

end YMCentre.Counterexamples.T1
