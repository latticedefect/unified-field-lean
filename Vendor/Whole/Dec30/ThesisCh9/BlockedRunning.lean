import Vendor.Whole.Dec30.ThesisCh9.Blocked
import Vendor.Whole.Dec25.YmChainJoins.BlockedLength
import Vendor.Whole.Dec30.FiveProved.WilsonSphere

/-!
# The root at `q = 2` in physical units, against the running coupling

Tom, 2026-12-30: "Join Blocked to the running", after the improved-holographic test was found not to run like Yang–Mills (LIVE_PROOF
§5, FIX of the same day). `Blocked.lean` puts the strict root at `q = 2` (the AdS₅ degree) on a block of `b` time steps of the
transfer operator once `b δ > log(3/(2√2))`, `δ` the gap in lattice units. Here the block is read in physical units and set against
the tree's two runnings: the Ricci flow of the group, and the Migdal–Kadanoff step.

**Found first and used by name.**
* `RH.ThesisCh9.blocked_root_two`, `exists_block_two` (`Blocked.lean`), `RH.PastExtremal.netRatio_two` (`2√2/3`).
* `RH.FiveProved.flowCoupling`, `flow_gap` (`Dec30/FiveProved/WilsonSphere.lean`): the Ricci flow of `SU(2) = S³` moves the coupling
  at rate `4` and carries every coupling into `0 ≤ β ≤ 11/25`, where `RH.PatchWide.uniformGap_wide` gives a volume-uniform gap.
  Its source is Tom's `YangMills.RicciFlow.hatBeta_coarse` (`.lake/ym_gap/YMGap/RicciFlow.lean`, Lean 4.32, cited and not compiled
  here): one block step of scale `b` toward the coarser lattice is the Ricci flow of the group for the time
  `flowTime (log b) = 11/(12π²) · log b`.
* `RH.YmChainJoins.drop_lt_running`, `blocked_length_unbounded` (`Dec25/YmChainJoins/BlockedLength.lean`, after ym_gap's `MixCount`):
  a Migdal–Kadanoff step of scale two lowers the coupling by `C/32`, less than the running's `11 C log 2/(24π²)`, and along a family
  with that running `a · 2^{32β/C} → ∞`.

**What is proved here.**
* `threshold_eq_logCosh`: `log(3/(2√2)) = log cosh(½ log 2)`. The `q = 2` threshold is `−log sech η₂`, `η₂ = ½ log 2` the rapidity of
  the AdS₅ step (`netRatio 2 = sech η₂ = 2√2/3`).
* **`rootTwo_of_time`**: with spacing `a` and physical gap `m = δ/a`, every block of physical time `b a > log cosh(½ log 2)/m` is a
  strict root at `q = 2`. The root time is `0.0589 ξ`, a fixed fraction of the correlation length `ξ = 1/m`.
* **`rootTime_bounded_iff`**: along any family, the `q = 2` root time stays bounded exactly when the physical gap stays above a
  positive number. In physical units the root at `q = 2` is the continuum gap: the root frame neither adds nor removes anything.
* `flow_block`: the flow of `WilsonSphere` for ym_gap's `flowTime (log b)` lowers the coupling by `11 · 8/(24π²) · log b`, the running
  of `SU(2)` (`C = 8`, the unit three-sphere) over a factor `b` of length. The two Ricci flows of the tree are the same clock.
* **`running_block_fixed`**: along the exact one-loop running `β = bar + s log(1/a)`, the block that carries the coupling from `β` to
  `β*` (`β − s log b = β*`) has the physical size `b a = e^{−(β* − bar)/s}`, the same for every `β`. The running is a homothety.
* **`ricci_root_two`**: from every `β₀` the Ricci flow reaches `11/25` at flow time `(β₀ − 11/25)/4`, and there a block of time steps of
  the 4D `SU(2)` transfer operator is a strict root at `q = 2` in every large volume.
* **`mk_block_unbounded`**: any schedule with at least `32(β − β*)/C` doublings from `β` to `β*`, the Migdal–Kadanoff count, has a block
  `a · 2^n` that tends to infinity along a family with the running.
* `running_fewer_doublings`: the running needs `(β − β*)/(s log 2)` doublings, fewer than `32(β − β*)/C`; the ratio is `44 log 2/(3π²) =
  1.030`, ym_gap's `MixCount` excess.

**What it teaches.** The `q = 2` root, read in physical time, sits at `log cosh(½ log 2)` correlation lengths, so "the root at a
bounded physical time" and "the continuum gap" are one statement (`rootTime_bounded_iff`). The tree's running, the Ricci flow of the
group, is a homothety: under the exact one-loop running the block from any coupling to the edge `11/25` of the proved gap has one
physical size, and at that edge the root at `q = 2` is proved (`ricci_root_two`). If the blocked theory were the theory at `11/25`
up to a bounded loss, the root would come back to every `β` at one physical time, which is the gap. The Migdal–Kadanoff step loses:
it takes `3%` more doublings than the running, and its block outgrows every physical length (`mk_block_unbounded`). So the root frame,
the Ricci flow and the block step all put the open input in one place: the way back from `11/25`, one doubling at a time, at the
rate of the running (`RH.WeakCoupling.OneStepAbove`, `RH.WeakCoupling.blockRateAbove_of_oneStep`). The thermal comparisons of the same
day do not touch it.

**Triviality check.** `rootTwo_of_time` and `rootTime_bounded_iff` are `blocked_root_two` and a reciprocal rewritten; `flow_block` and
`running_block_fixed` are algebra of the linear flow and of `exp`/`log`; `mk_block_unbounded` is `blocked_length_unbounded` times a
constant; `running_fewer_doublings` is `drop_lt_running` divided out. The content is in the theorems used. The Migdal–Kadanoff count
`32(β − β*)/C` is the hand expansion of `BlockedLength`'s docstring (checked numerically, `4β − 1` measured for `SU(2)` in ym_gap
`scratch_mkflow`), taken here as the hypothesis `hn`; the identification of the blocked theory with the theory at the flowed coupling
is not claimed.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh9

open Real Filter Topology RH.PastExtremal RH.TransferOperator

/-- The `q = 2` threshold is positive: `2√2 < 3`. -/
theorem threshold_pos : 0 < log (3 / (2 * √2)) := by
  apply log_pos
  rw [one_lt_div (by positivity)]
  nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg 2]

/-- **The `q = 2` threshold is the log cosh of the AdS₅ rapidity** `η₂ = ½ log 2`. -/
theorem threshold_eq_logCosh : log (3 / (2 * √2)) = log (cosh (log 2 / 2)) := by
  congr 1
  have h1 : exp (log 2 / 2) = √2 := by rw [exp_half, exp_log (by norm_num)]
  have h2 : (0 : ℝ) < √2 := by positivity
  rw [cosh_eq, exp_neg, h1]
  field_simp
  rw [sq_sqrt (by norm_num)]
  norm_num

/-- **The root at `q = 2` in physical time.** With spacing `a` and gap `δ` in lattice units, so physical gap `m = δ/a`, every block
of `b` time steps whose physical length `b a` exceeds `log(3/(2√2))/m` is a strict root at `q = 2` in every large volume. -/
theorem rootTwo_of_time {N : ℕ} {β δ a : ℝ} {L₀ : ℕ} (ha : 0 < a) (hδ : 0 < δ)
    (hgap : ∀ (L : ℕ) [NeZero L], L₀ ≤ L → HasRatio (transfer N L β) (exp (-δ)))
    {b : ℕ} (hb : log (3 / (2 * √2)) / (δ / a) < b * a) :
    ∀ (L : ℕ) [NeZero L], L₀ ≤ L → StrictRootAt 2 (transfer N L β ^ b) := by
  refine blocked_root_two hgap ?_
  rw [div_lt_iff₀ (div_pos hδ ha)] at hb
  have h : (b : ℝ) * a * (δ / a) = b * δ := by field_simp
  linarith

/-- The physical time at which the transfer operator's blocks become roots at `q = 2`: `log(3/(2√2))/m`, `m = δ/a`. -/
def rootTime (a δ : ℝ) : ℝ := log (3 / (2 * √2)) / (δ / a)

/-- **The `q = 2` root time is bounded exactly when the physical gap is.** Along any family with a positive physical gap at each
member, the root time stays bounded iff the physical gap stays above a positive number. -/
theorem rootTime_bounded_iff {X : Type*} {l : Filter X} {a δ : X → ℝ} (hpos : ∀ᶠ x in l, 0 < δ x / a x) :
    (∃ T : ℝ, ∀ᶠ x in l, rootTime (a x) (δ x) ≤ T) ↔ ∃ m : ℝ, 0 < m ∧ ∀ᶠ x in l, m ≤ δ x / a x := by
  have hc := threshold_pos
  constructor
  · rintro ⟨T, hT⟩
    have hT1 : (0 : ℝ) < max T 1 := lt_max_of_lt_right one_pos
    refine ⟨log (3 / (2 * √2)) / max T 1, div_pos hc hT1, ?_⟩
    filter_upwards [hT, hpos] with x hx hp
    unfold rootTime at hx
    rw [div_le_iff₀ hp] at hx
    rw [div_le_iff₀ hT1]
    nlinarith [le_max_left T 1]
  · rintro ⟨m, hm, hx⟩
    refine ⟨log (3 / (2 * √2)) / m, ?_⟩
    filter_upwards [hx] with x hx
    exact div_le_div_of_nonneg_left hc.le hm hx

/-- **The two Ricci flows of the tree are one clock.** The flow of `SU(2) = S³` (rate `4`) run for ym_gap's
`flowTime (log b) = 11/(12π²) · log b` lowers the coupling by `11 · 8/(24π²) · log b`, the one-loop running of `SU(2)` over a factor
`b` of length. -/
theorem flow_block (β b : ℝ) :
    RH.FiveProved.flowCoupling β (11 / (12 * π ^ 2) * log b) = β - 11 * 8 / (24 * π ^ 2) * log b := by
  unfold RH.FiveProved.flowCoupling
  ring

/-- **The running is a homothety: the block to a fixed coupling has a fixed physical size.** Along the exact one-loop running
`β = bar + s log(1/a)`, the block `b` with `β − s log b = β*` has `b a = e^{−(β* − bar)/s}`, whatever `β`. -/
theorem running_block_fixed {s bar βs a b β : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (hrun : β = bar + s * log (1 / a)) (hflow : β - s * log b = βs) :
    b * a = exp (-(βs - bar) / s) := by
  rw [← exp_log (mul_pos hb ha), log_mul hb.ne' ha.ne']
  congr 1
  rw [one_div, log_inv] at hrun
  rw [eq_div_iff hs.ne']
  linear_combination (-1 : ℝ) * hflow + hrun

/-- **The Ricci flow lands on the root at `q = 2`.** From every `β₀` the flow of `SU(2) = S³` reaches the coupling `11/25` at flow
time `(β₀ − 11/25)/4`, and there a block of time steps of the 4D transfer operator is a strict root at `q = 2` in every large
volume. -/
theorem ricci_root_two (β₀ : ℝ) :
    RH.FiveProved.flowCoupling β₀ ((β₀ - 11 / 25) / 4) = 11 / 25 ∧
      ∃ b : ℕ, 1 ≤ b ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
        StrictRootAt 2 (transfer 2 L (RH.FiveProved.flowCoupling β₀ ((β₀ - 11 / 25) / 4)) ^ b) := by
  refine ⟨by unfold RH.FiveProved.flowCoupling; ring, exists_block_two (RH.FiveProved.flow_gap le_rfl ?_)⟩
  linarith

/-- **The Migdal–Kadanoff block outgrows every physical length.** Along a family with the running of OpenAI's submission, any
schedule that spends at least `32(β − β*)/C` doublings between `β` and `β*` has a block `a · 2^n` that tends to infinity. -/
theorem mk_block_unbounded {X : Type*} {l : Filter X} {C bar βs : ℝ} (hC : 0 < C) {a β n : X → ℝ}
    (ha : ∀ᶠ x in l, 0 < a x) (ha0 : Tendsto (fun x => -log (a x)) l atTop)
    (hrun : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, |β x - (bar + 11 * C / (24 * π ^ 2) * -log (a x))| ≤ ε * -log (a x))
    (hn : ∀ᶠ x in l, 32 * (β x - βs) / C ≤ n x) :
    Tendsto (fun x => a x * (2 : ℝ) ^ n x) l atTop := by
  have hlim := (RH.YmChainJoins.blocked_length_unbounded hC ha ha0 hrun).atTop_mul_const
    (rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(32 * βs / C)))
  refine tendsto_atTop_mono' l ?_ hlim
  filter_upwards [ha, hn] with x hx hnx
  rw [mul_assoc, ← rpow_add (by norm_num : (0 : ℝ) < 2)]
  refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by norm_num) ?_) hx.le
  have : 32 * β x / C + -(32 * βs / C) = 32 * (β x - βs) / C := by ring
  linarith

/-- **The running needs fewer doublings than the block step**: `(β − β*)/(s log 2) < 32(β − β*)/C` with `s = 11C/(24π²)`. -/
theorem running_fewer_doublings {C β βs : ℝ} (hC : 0 < C) (hβ : βs < β) :
    (β - βs) / (11 * C / (24 * π ^ 2) * log 2) < 32 * (β - βs) / C := by
  have h := RH.YmChainJoins.drop_lt_running hC
  have e : C * (1 - 1 / 2 ^ 2) / 24 = C / 32 := by ring
  rw [e] at h
  have hD : 0 < 11 * C / (24 * π ^ 2) * log 2 := lt_trans (by positivity) h
  rw [div_lt_iff₀ hD]
  have hk : 0 < 32 * (β - βs) / C := div_pos (by linarith) hC
  calc β - βs = 32 * (β - βs) / C * (C / 32) := by field_simp
    _ < 32 * (β - βs) / C * (11 * C / (24 * π ^ 2) * log 2) := mul_lt_mul_of_pos_left h hk

end RH.ThesisCh9
