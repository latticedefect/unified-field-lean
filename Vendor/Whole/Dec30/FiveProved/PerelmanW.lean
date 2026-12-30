import Vendor.Whole.Dec27.SameTable.SameTable

/-!
# The block flow's W-functional: Purer is its monotonicity

Tom, 2026-12-30: "the mechanism of their proofs", then "okay just try". Perelman's mechanism is a quantity that is monotone along
the flow and changes by a finite total amount; the search of this pass found its place in the tree's block flow
(`RH.SameTable`, `Vendor/Whole/Dec27/SameTable/SameTable.lean`).

* **`blockW ω L₀ = −log(1 − defB ω L₀)`**, the W-functional of a weight at a box size; `defB` is SameTable's box defect
  (`1 − defB > 0`, `one_sub_defB_pos`).
* **`blockW_step`**: `blockW ω (2L₀) = excess ω L₀ + blockW (mkStep ω) L₀`, with `excess = loss(2L₀) − 2 loss(L₀)` the part of the
  step's loss of free energy that is not additive in the period. This is `RH.SameTable.fine_defect` read through `−log`.
* **`purer_iff_mono`**, **`purer_iff_excess`**: SameTable's open step `Purer ω L₀` (`defB ω (2L₀) ≤ defB (mkStep ω) L₀`) holds exactly
  when `blockW` does not rise from the coarse box to the fine one, exactly when the excess is not positive.
* **`blockW_chain_le`**, **`defB_chain_le`**: if `Purer` holds at every scale along the first `K` steps of the flow, the fine box at
  side `2^K L₀` is at least as pure as the coarse box after `K` steps: `defB ω (2^K L₀) ≤ defB (mkIter K ω) L₀`.

**What it teaches.** The weak-coupling gap, in the form SameTable gives it, is Perelman's mechanism with one sign left: the
W-functional `−log(1 − defB)` must be monotone along the block flow, and then the purity of the coarse end, where the gap is proved
(`defB_le_of_near`), comes back to the fine start. The excess is the loss of free energy that is not additive in the period; its sign
is the open input.

**Tried, and not done here.** The sign itself. The tree's own reading (`Vendor/Whole/Dec29/YMLight/Steps.lean`) is that it fails below
the line `a = 1/16` (`mk_outruns_iff`, on the leading tubes as named rates) and has the right sign above it at leading order, with a
margin of about 3% per doubling (Migdal–Kadanoff's `1/4` against the one-loop `0.2575`). A proof above the line is the gap at weak
coupling.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FiveProved

open RH.SameTable RH.HurwitzGauge RH.WeakCoupling

/-- **The block flow's W-functional**: `−log(1 − defB ω L₀)`. -/
def blockW (ω : PlaqWeight 2) (L₀ : ℕ) : ℝ := -Real.log (1 - defB ω L₀)

/-- The loss of free energy of a step that is not additive in the period: `loss(2L₀) − 2 loss(L₀)`. -/
def excess (ω : PlaqWeight 2) (L₀ : ℕ) : ℝ :=
  loss ω (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) - 2 * loss ω L₀ (2 * L₀) (2 * L₀) (2 * L₀)

/-- **One step of the flow**: `W(fine) = excess + W(coarse)`. -/
theorem blockW_step (ω : PlaqWeight 2) (L₀ : ℕ) : blockW ω (2 * L₀) = excess ω L₀ + blockW (mkStep ω) L₀ := by
  unfold blockW excess
  rw [fine_defect ω L₀, Real.log_mul (Real.exp_pos _).ne' (one_sub_defB_pos _ _).ne', Real.log_exp]
  ring

/-- **Purer is the monotonicity of W**: the fine box is purer exactly when W does not rise from coarse to fine. -/
theorem purer_iff_mono (ω : PlaqWeight 2) (L₀ : ℕ) : Purer ω L₀ ↔ blockW ω (2 * L₀) ≤ blockW (mkStep ω) L₀ := by
  unfold Purer blockW
  rw [neg_le_neg_iff, Real.log_le_log_iff (one_sub_defB_pos _ _) (one_sub_defB_pos _ _)]
  constructor <;> intro h <;> linarith

/-- **Purer is the sign of the excess.** -/
theorem purer_iff_excess (ω : PlaqWeight 2) (L₀ : ℕ) : Purer ω L₀ ↔ excess ω L₀ ≤ 0 := by
  rw [purer_iff_mono, blockW_step]
  constructor <;> intro h <;> linarith

/-- **Along the flow**: if `Purer` holds at every scale for the first `K` iterates, W at the fine side `2^K L₀` is at most W of the
`K`-th iterate at `L₀`. -/
theorem blockW_chain_le (K : ℕ) : ∀ (ω : PlaqWeight 2) (L₀ : ℕ), (∀ i < K, ∀ M, Purer (mkIter i ω) M) →
    blockW ω (2 ^ K * L₀) ≤ blockW (mkIter K ω) L₀ := by
  induction K with
  | zero => intro ω L₀ _; simp [mkIter]
  | succ K ih =>
    intro ω L₀ hP
    have h0 : Purer ω (2 ^ K * L₀) := hP 0 (Nat.succ_pos K) _
    have h1 := (purer_iff_mono ω _).1 h0
    have h2 := ih (mkStep ω) L₀ fun i hi M => by
      have := hP (i + 1) (by omega) M
      simpa [mkIter, Function.iterate_succ_apply] using this
    have e : 2 ^ (K + 1) * L₀ = 2 * (2 ^ K * L₀) := by ring
    have e2 : mkIter (K + 1) ω = mkIter K (mkStep ω) := by simp [mkIter, Function.iterate_succ_apply]
    rw [e, e2]
    linarith

/-- **The coarse end's purity comes back to the fine start** when W is monotone along the flow. -/
theorem defB_chain_le (K : ℕ) (ω : PlaqWeight 2) (L₀ : ℕ) (hP : ∀ i < K, ∀ M, Purer (mkIter i ω) M) :
    defB ω (2 ^ K * L₀) ≤ defB (mkIter K ω) L₀ := by
  have h := blockW_chain_le K ω L₀ hP
  unfold blockW at h
  rw [neg_le_neg_iff, Real.log_le_log_iff (one_sub_defB_pos _ _) (one_sub_defB_pos _ _)] at h
  linarith

end RH.FiveProved

end
