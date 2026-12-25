module
-- PORT: AndrewVSutherland/alpoge-anon-claude @91ea0fd9, projects/10-szpiro-over-rationals/src/P/SzpiroConjecture/MinimalDiscriminants/OnePosFiniteIcc.lean
-- (Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude). Written by
-- intake/raw/plans_2026-12-19/mordell_weil/prepare.py; the lines marked `-- PORT:` are the only changes.
public import Vendor.Whole.Dec19.MordellWeil.WeierstrassCurveHeightOneSpectrum  -- PORT: their `P.SzpiroConjecture.MinimalDiscriminants.WeierstrassCurveHeightOneSpectrum`

public section

namespace Alpoge  -- PORT: every name of this file is under `Alpoge`

namespace Corollaries

private lemma powBoundInProof_1413 (z : ℤ) {n : ℕ} (hn : n ≠ 0) : |z| ≤ |z| ^ n := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [hn]
  · exact le_self_pow₀ (Int.one_le_abs hz) hn

private lemma zBound_4 {z : ℤ} {B : ℝ} (h : (z : ℝ) ≤ B) : z ≤ ⌈B⌉ := by
  exact_mod_cast h.trans (Int.le_ceil B)

theorem onePosFiniteIcc : CorollariesCondition_145 := by
  intro hG X
  obtain ⟨C, hC⟩ := hG 1 one_pos
  set M : ℤ := ⌈|C| * (X : ℝ) ^ ((6 : ℝ) + 1)⌉ with hM
  refine ((Set.finite_Icc (-M) M).prod (Set.finite_Icc (-M) M)).subset ?_
  rintro q ⟨W, hΔ, hminImpl, hX, rfl⟩
  have hN : (corollariesInProof_3 W : ℝ) ^ ((6 : ℝ) + 1) ≤ (X : ℝ) ^ ((6 : ℝ) + 1) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hX) (by norm_num)
  have hB : ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) ≤
      |C| * (X : ℝ) ^ ((6 : ℝ) + 1) :=
    (hC W hΔ hminImpl).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hN (abs_nonneg C)))
  have hmax := zBound_4 hB
  rw [← hM] at hmax
  have h4 : |W.c₄| ≤ M := by
    refine (powBoundInProof_1413 W.c₄ three_ne_zero).trans ?_
    exact (le_max_left _ _).trans ((le_max_left _ _).trans hmax)
  have h6Impl : |W.c₆| ≤ M := by
    refine (powBoundInProof_1413 W.c₆ two_ne_zero).trans ?_
    rw [sq_abs]
    exact (le_max_right _ _).trans ((le_max_left _ _).trans hmax)
  exact Set.mk_mem_prod (abs_le.mp h4) (abs_le.mp h6Impl)

end Corollaries

end Alpoge  -- PORT: see the namespace line
