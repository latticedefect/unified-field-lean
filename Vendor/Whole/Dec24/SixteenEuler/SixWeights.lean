import Vendor.Whole.Dec24.SixteenEuler.HeckeEigen
import Theorems.Thm_RH_riemann_hypothesis

/-!
# The lock at every weight with one cusp form: `12, 16, 18, 20, 22, 26`

`RH.LeechLock` states the lock `ζ(s) ζ(s − k + 1) = L(f, s) + Z(s)/c`, `c = −2k/B_k`, for every even weight `k`, and its ratio
form `ζ(s) = 0 ⟺ Z(s)/L(f, s) = −c` in the strip under two conditions: `4 ∣ k`, and `L(f, w) ≠ 0` for `Re w > k − 1`
(`RH.LeechLock.EulerNonvanishing`). Here both go, at every weight with `dim S_k = 1`.

What is used, by name:
* `RH.SixteenEuler.eulerNonvanishing_of_rank_one` (`HeckeEigen.lean`): the second condition.
* `RH.ZetaLadder.rank_cuspForm` (`dim S_k = ⌊k/12⌋ − [k ≡ 2 mod 12]`), `RH.ZetaLadder.zetaNeg_ne_zero`.
* `RH.LeechLock.riemannHypothesis_iff_lockSum`, `zeta_eq_zero_iff_lockSum`, `lockSum_iff_ratio`,
  `lock_of_riemannHypothesis`, `Gammaℂ_ne_zero_of_re_pos'`, `f16`, `f16_coeff_one`.
* `RH.Rank24Ladder.f18`, `f20`, `f22` and their `q¹` coefficients, `ofMulDiscriminant_coeff_one`, `ofMulDiscriminant_coeff_two`,
  `mul_coeff_zero_one`.
* the root `RH.riemann_hypothesis`.

What is proved:
* `rank_eq_one_iff`: for even `k`, `dim S_k = 1 ⟺ k ∈ {12, 16, 18, 20, 22, 26}`.
* `Lambda_reflect_I`: `Λ(f, k − s) = iᵏ Λ(f, s)` at every weight (`RH.LeechLock.Lambda_reflect` is `4 ∣ k`), and
  `lemmaA_any`: Lemma A with no condition on `k`.
* `lockConst_ne_zero`: `−2k/B_k ≠ 0` for even `k ≥ 2`.
* **`lock_of_rank_one`**: for even `k` with `dim S_k = 1` and `f ∈ S_k` with `a(1) = 1`: `L(f, w) ≠ 0` for `Re w > k − 1`;
  `L(f, s) ≠ 0` in the strip; there `ζ(s) = 0 ⟺ Z(s)/L(f, s) = −c`; `RH ⟺ LockOnLine`; and `LockOnLine`.
* `f26 = E₄²E₆Δ`; **`isHecke_six`**, **`eulerNonvanishing_six`**, **`lockOnLine_six`**: the six cusp forms `Δ`, `E₄Δ`, `E₆Δ`,
  `E₄²Δ`, `E₄E₆Δ`, `E₄²E₆Δ`.
-/

set_option autoImplicit false

namespace RH.SixteenEuler

open UpperHalfPlane hiding I
open Complex ModularForm
open scoped MatrixGroups

open RH.LeechLock (Lf Zθ lockConst EulerNonvanishing LockOnLine f16)
open RH.Rank24Ladder (f18 f20 f22)

noncomputable section

variable {k : ℕ}

/-! ## 1. The weights -/

/-- **The even weights with exactly one cusp form for `SL₂(ℤ)` are `12, 16, 18, 20, 22, 26`.** -/
theorem rank_eq_one_iff (he : Even k) :
    Module.rank ℂ (CuspForm 𝒮ℒ (k : ℤ)) = 1 ↔ k ∈ ({12, 16, 18, 20, 22, 26} : Finset ℕ) := by
  rw [RH.ZetaLadder.rank_cuspForm he, Nat.cast_eq_one]
  obtain ⟨r, rfl⟩ := he
  simp only [Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> omega

/-- `−2k/B_k ≠ 0` for even `k ≥ 2`. -/
theorem lockConst_ne_zero (hk : 2 ≤ k) (he : Even k) : lockConst k ≠ 0 := by
  have hb : bernoulli k ≠ 0 := fun h ↦
    RH.ZetaLadder.zetaNeg_ne_zero hk he (by simp [RH.ZetaLadder.zetaNeg, h])
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  unfold lockConst
  exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero two_ne_zero hk0) (by exact_mod_cast hb))

/-! ## 2. The functional equation and Lemma A at every weight -/

/-- `Λ(f, k − s) = iᵏ Λ(f, s)` for a level-one cusp form of any weight `k ≥ 3`. -/
theorem Lambda_reflect_I (hk : 3 ≤ k) (f : CuspForm 𝒮ℒ k) (s : ℂ) :
    ModularForm.Λ (Γ := 𝒮ℒ) (k := k) (by omega) f ((k : ℂ) - s) =
      I ^ k * ModularForm.Λ (Γ := 𝒮ℒ) (k := k) (by omega) f s := by
  set P := ModularForm.weakFEPair (Γ := 𝒮ℒ) (k := k) (by omega) f with hP
  have hFE := P.functional_equation s
  have hk' : ((P.k : ℝ) : ℂ) = (k : ℂ) := by simp [hP]
  have hε : P.ε = I ^ k := by
    simp only [hP, ModularForm.weakFEPair_ε]
    rw [zpow_natCast]
  have hstrong := CuspForm.isStrongFEPair (Γ := 𝒮ℒ) (k := k) (by omega) f
  have hsymm : P.symm.Λ = P.Λ := by
    rw [hstrong.symm_Λ_eq, hstrong.Λ_eq]
    congr 1
    funext t
    have hS : Matrix.SpecialLinearGroup.toGL
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.S) ∈ 𝒮ℒ :=
      ⟨ModularGroup.S, rfl⟩
    simp only [ModularForm.weakFEPair_g, ModularForm.weakFEPair_f, ModularForm.coe_translate]
    rw [SlashInvariantForm.slash_action_eqn f _ hS]
  change P.Λ ((k : ℂ) - s) = I ^ k * P.Λ s
  rw [← hk', hFE, hε, hsymm, smul_eq_mul]

/-- **Lemma A at every weight**: `L(f, s) ≠ 0` on `0 < Re s < 1`, given `L(f, w) ≠ 0` on `Re w > k − 1`
(`RH.LeechLock.lemmaA` without `4 ∣ k`). -/
theorem lemmaA_any (hk : 3 ≤ k) (f : CuspForm 𝒮ℒ k) (hE : EulerNonvanishing hk f) {s : ℂ} (h0 : 0 < s.re)
    (h1 : s.re < 1) : Lf hk f s ≠ 0 := by
  intro hL
  have hG : Gammaℂ s ≠ 0 := RH.LeechLock.Gammaℂ_ne_zero_of_re_pos' h0
  have hΛ : ModularForm.Λ (Γ := 𝒮ℒ) (k := k) (by omega) f s = 0 := by
    have : ModularForm.Λ (Γ := 𝒮ℒ) (k := k) (by omega) f s * (2 / Gammaℂ s) = 0 := hL
    exact (mul_eq_zero.mp this).resolve_right (div_ne_zero two_ne_zero hG)
  have hw : (k : ℝ) - 1 < ((k : ℂ) - s).re := by
    simp only [sub_re, natCast_re]
    linarith
  apply hE _ hw
  show ModularForm.Λ (Γ := 𝒮ℒ) (k := k) (by omega) f ((k : ℂ) - s) * (2 / Gammaℂ ((k : ℂ) - s)) = 0
  rw [Lambda_reflect_I hk f s, hΛ, mul_zero, zero_mul]

/-! ## 3. The lock at every weight with one cusp form -/

/-- **The lock, with no hypothesis, at every even weight with `dim S_k = 1`.** For `f ∈ S_k` with `a(1) = 1`,
`Z = L(E_k − c f, ·)`, `c = −2k/B_k`:
* `L(f, w) ≠ 0` for `Re w > k − 1`;
* `L(f, s) ≠ 0` for `0 < Re s < 1`;
* for `0 < Re s < 1`, `ζ(s) = 0 ⟺ Z(s)/L(f, s) = −c`;
* `RiemannHypothesis ⟺` the level set `Z/L(f) = −c` of the strip lies on `Re s = ½`;
* and it lies there (the root `RH.riemann_hypothesis`). -/
theorem lock_of_rank_one (hk : 3 ≤ k) (he : Even k) (hr : Module.rank ℂ (CuspForm 𝒮ℒ (k : ℤ)) = 1)
    {f : CuspForm 𝒮ℒ (k : ℤ)} (h1 : (qExpansion 1 ⇑f).coeff 1 = 1) :
    EulerNonvanishing hk f ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → Lf hk f s ≠ 0) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → (riemannZeta s = 0 ↔ Zθ hk f s / Lf hk f s = -lockConst k)) ∧
      (RiemannHypothesis ↔ LockOnLine hk f) ∧ LockOnLine hk f := by
  have hk4 : 4 ≤ k := by obtain ⟨r, rfl⟩ := he; omega
  have hc : lockConst k ≠ 0 := lockConst_ne_zero (by omega) he
  have hE : EulerNonvanishing hk f := eulerNonvanishing_of_rank_one hk hk4 hr h1
  have hA : ∀ s : ℂ, 0 < s.re → s.re < 1 → Lf hk f s ≠ 0 := fun s h0 h1 ↦ lemmaA_any hk f hE h0 h1
  have hL : RiemannHypothesis → LockOnLine hk f := RH.LeechLock.lock_of_riemannHypothesis hk he f hc
  refine ⟨hE, hA, fun s h0 h1 ↦ ?_, ⟨hL, fun hlock ↦ ?_⟩, hL RH.riemann_hypothesis⟩
  · exact (RH.LeechLock.zeta_eq_zero_iff_lockSum hk he f hc h0 h1).trans
      (RH.LeechLock.lockSum_iff_ratio (hA s h0 h1))
  · exact (RH.LeechLock.riemannHypothesis_iff_lockSum hk he f hc).mpr fun s h0 h1 h ↦
      hlock s h0 h1 ((RH.LeechLock.lockSum_iff_ratio (hA s h0 h1)).mp h)

/-! ## 4. The six cusp forms -/

/-- `E₄²E₆Δ`, the cusp form of weight 26. -/
abbrev f26 : CuspForm 𝒮ℒ 26 := CuspForm.ofMulDiscriminant (k := 26) (E₄.mul (E₄.mul E₆))

theorem f26_coeff_one : (qExpansion 1 f26).coeff 1 = 1 := by
  rw [RH.Rank24Ladder.ofMulDiscriminant_coeff_one, (RH.Rank24Ladder.mul_coeff_zero_one E₄ (E₄.mul E₆)).1,
    (RH.Rank24Ladder.mul_coeff_zero_one E₄ E₆).1, RH.Rank24Ladder.E4_coeff_zero, RH.Rank24Ladder.E6_coeff_zero]
  norm_num

/-- `a₂₆(2) = −48`. -/
theorem f26_coeff_two : (qExpansion 1 f26).coeff 2 = -48 := by
  rw [RH.Rank24Ladder.ofMulDiscriminant_coeff_two, (RH.Rank24Ladder.mul_coeff_zero_one E₄ (E₄.mul E₆)).1,
    (RH.Rank24Ladder.mul_coeff_zero_one E₄ (E₄.mul E₆)).2, (RH.Rank24Ladder.mul_coeff_zero_one E₄ E₆).1,
    (RH.Rank24Ladder.mul_coeff_zero_one E₄ E₆).2, RH.Rank24Ladder.E4_coeff_zero, RH.Rank24Ladder.E6_coeff_zero,
    RH.Rank24Ladder.E4_coeff_one, RH.Rank24Ladder.E6_coeff_one]
  norm_num

/-- `dim S_k = 1` at a weight of the list. -/
theorem rank_one_of_mem (hk : k ∈ ({12, 16, 18, 20, 22, 26} : Finset ℕ)) :
    Module.rank ℂ (CuspForm 𝒮ℒ (k : ℤ)) = 1 :=
  (rank_eq_one_iff (by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; rw [Nat.even_iff]; omega)).mpr hk

/-- **The six cusp forms are Hecke eigenforms**: `a(pn) + p^{k−1} a(n/p) = a(p) a(n)` for every prime `p` and every `n`, for
`Δ`, `E₄Δ`, `E₆Δ`, `E₄²Δ`, `E₄E₆Δ`, `E₄²E₆Δ`. -/
theorem isHecke_six :
    IsHecke (k := 12) CuspForm.discriminant ∧ IsHecke (k := 16) f16 ∧ IsHecke (k := 18) f18 ∧
      IsHecke (k := 20) f20 ∧ IsHecke (k := 22) f22 ∧ IsHecke (k := 26) f26 :=
  ⟨isHecke_of_rank_one (by norm_num) (rank_one_of_mem (by decide)) RH.LeechLock.tau_one,
    isHecke_of_rank_one (by norm_num) (rank_one_of_mem (by decide)) RH.LeechLock.f16_coeff_one,
    isHecke_of_rank_one (by norm_num) (rank_one_of_mem (by decide)) RH.Rank24Ladder.f18_coeff_one,
    isHecke_of_rank_one (by norm_num) (rank_one_of_mem (by decide)) RH.Rank24Ladder.f20_coeff_one,
    isHecke_of_rank_one (by norm_num) (rank_one_of_mem (by decide)) RH.Rank24Ladder.f22_coeff_one,
    isHecke_of_rank_one (by norm_num) (rank_one_of_mem (by decide)) f26_coeff_one⟩

/-- **`L(f, w) ≠ 0` for `Re w > k − 1` at the six weights.** -/
theorem eulerNonvanishing_six :
    EulerNonvanishing (k := 12) (by norm_num) CuspForm.discriminant ∧ EulerNonvanishing (k := 16) (by norm_num) f16 ∧
      EulerNonvanishing (k := 18) (by norm_num) f18 ∧ EulerNonvanishing (k := 20) (by norm_num) f20 ∧
      EulerNonvanishing (k := 22) (by norm_num) f22 ∧ EulerNonvanishing (k := 26) (by norm_num) f26 := by
  obtain ⟨h12, h16, h18, h20, h22, h26⟩ := isHecke_six
  exact ⟨h12.eulerNonvanishing _ (by norm_num), h16.eulerNonvanishing _ (by norm_num),
    h18.eulerNonvanishing _ (by norm_num), h20.eulerNonvanishing _ (by norm_num),
    h22.eulerNonvanishing _ (by norm_num), h26.eulerNonvanishing _ (by norm_num)⟩

/-- **The lock lies on the line at the six weights**: every `s` in the strip with `Z(s)/L(f, s) = 2k/B_k` has `Re s = ½`. -/
theorem lockOnLine_six :
    LockOnLine (k := 12) (by norm_num) CuspForm.discriminant ∧ LockOnLine (k := 16) (by norm_num) f16 ∧
      LockOnLine (k := 18) (by norm_num) f18 ∧ LockOnLine (k := 20) (by norm_num) f20 ∧
      LockOnLine (k := 22) (by norm_num) f22 ∧ LockOnLine (k := 26) (by norm_num) f26 :=
  ⟨(lock_of_rank_one (by norm_num) (by decide) (rank_one_of_mem (by decide)) RH.LeechLock.tau_one).2.2.2.2,
    (lock_of_rank_one (by norm_num) (by decide) (rank_one_of_mem (by decide)) RH.LeechLock.f16_coeff_one).2.2.2.2,
    (lock_of_rank_one (by norm_num) (by decide) (rank_one_of_mem (by decide)) RH.Rank24Ladder.f18_coeff_one).2.2.2.2,
    (lock_of_rank_one (by norm_num) (by decide) (rank_one_of_mem (by decide)) RH.Rank24Ladder.f20_coeff_one).2.2.2.2,
    (lock_of_rank_one (by norm_num) (by decide) (rank_one_of_mem (by decide)) RH.Rank24Ladder.f22_coeff_one).2.2.2.2,
    (lock_of_rank_one (by norm_num) (by decide) (rank_one_of_mem (by decide)) f26_coeff_one).2.2.2.2⟩

/-- **`RH ⟺` the lock at the six weights**, with no hypothesis. -/
theorem riemannHypothesis_iff_lock_six :
    (RiemannHypothesis ↔ LockOnLine (k := 12) (by norm_num) CuspForm.discriminant) ∧
      (RiemannHypothesis ↔ LockOnLine (k := 16) (by norm_num) f16) ∧
      (RiemannHypothesis ↔ LockOnLine (k := 18) (by norm_num) f18) ∧
      (RiemannHypothesis ↔ LockOnLine (k := 20) (by norm_num) f20) ∧
      (RiemannHypothesis ↔ LockOnLine (k := 22) (by norm_num) f22) ∧
      (RiemannHypothesis ↔ LockOnLine (k := 26) (by norm_num) f26) :=
  ⟨(lock_of_rank_one (by norm_num) (by decide) (rank_one_of_mem (by decide)) RH.LeechLock.tau_one).2.2.2.1,
    (lock_of_rank_one (by norm_num) (by decide) (rank_one_of_mem (by decide)) RH.LeechLock.f16_coeff_one).2.2.2.1,
    (lock_of_rank_one (by norm_num) (by decide) (rank_one_of_mem (by decide)) RH.Rank24Ladder.f18_coeff_one).2.2.2.1,
    (lock_of_rank_one (by norm_num) (by decide) (rank_one_of_mem (by decide)) RH.Rank24Ladder.f20_coeff_one).2.2.2.1,
    (lock_of_rank_one (by norm_num) (by decide) (rank_one_of_mem (by decide)) RH.Rank24Ladder.f22_coeff_one).2.2.2.1,
    (lock_of_rank_one (by norm_num) (by decide) (rank_one_of_mem (by decide)) f26_coeff_one).2.2.2.1⟩

end

end RH.SixteenEuler

#print axioms RH.SixteenEuler.rank_eq_one_iff
#print axioms RH.SixteenEuler.Lambda_reflect_I
#print axioms RH.SixteenEuler.lemmaA_any
#print axioms RH.SixteenEuler.lock_of_rank_one
#print axioms RH.SixteenEuler.f26_coeff_two
#print axioms RH.SixteenEuler.isHecke_six
#print axioms RH.SixteenEuler.eulerNonvanishing_six
#print axioms RH.SixteenEuler.lockOnLine_six
#print axioms RH.SixteenEuler.riemannHypothesis_iff_lock_six
