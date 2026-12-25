module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M63681.lean`, readable `P/Framework/GaussianModelRealization/PartitionPaths/IntegrableOnEqSucc.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import Mathlib

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Set MeasureTheory
namespace w357961.v174784.w631040

theorem w190609 {f : ℝ → ℝ} {n : ℕ} (e : Fin (n + 1) → ℝ) (he : Monotone e) (c : Fin n → ℝ)
    (hc : ∀ α : Fin n, ∀ t ∈ Ioc (e α.castSucc) (e α.succ), f t = c α) (h0 : ∀ t, e (Fin.last n) < t → f t = 0) :
    IntegrableOn f (Ioi (e 0)) ∧ ∫ t in Ioi (e 0), f t = ∑ α : Fin n, (e α.succ - e α.castSucc) * c α := by
  induction n with
  | zero =>
    have h : EqOn f 0 (Ioi (e 0)) := h0
    exact ⟨(integrableOn_congr_fun h measurableSet_Ioi).2 integrableOn_zero,
      by simp [setIntegral_congr_fun measurableSet_Ioi h]⟩
  | succ n ih =>
    obtain ⟨hi, hs⟩ := ih (fun α => e α.succ) (he.comp Fin.strictMono_succ.monotone) (fun α => c α.succ)
      (fun α => hc α.succ) h0
    have h₁ : e 0 ≤ e (Fin.succ 0) := he (Fin.zero_le _)
    have h : EqOn f (fun _ => c 0) (Ioc (e 0) (e (Fin.succ 0))) := hc 0
    have hi₀ : IntegrableOn f (Ioc (e 0) (e (Fin.succ 0))) :=
      (integrableOn_congr_fun h measurableSet_Ioc).2 (integrableOn_const (by simp))
    rw [← Ioc_union_Ioi_eq_Ioi h₁]
    refine ⟨hi₀.union hi, ?_⟩
    rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi₀ hi, hs, Fin.sum_univ_succ,
      setIntegral_congr_fun measurableSet_Ioc h, setIntegral_const, Real.volume_real_Ioc_of_le h₁]
    rfl

end w357961.v174784.w631040

end AlpogeP05  -- PORT: see the namespace line
