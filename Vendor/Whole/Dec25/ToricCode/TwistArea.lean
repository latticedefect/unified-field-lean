import Vendor.Whole.Dec25.ToricCode.TwistDeletion
import Vendor.Whole.Dec25.ToricCode.OddSheets

/-!
# The twist costs area on the 4D box at strong coupling

Tom, 2026-12-25: "Bound the other sheets. Aim at VortexArea's shape for the box: weight bound and sheet count."

The 4D `SU(2)` Wilson lattice on the periodic box `(ℤ/L)⁴`, `β ≥ 0`. Write `ε = 1 − e^{−2β}` and `sheetBase = 576`.
`PlaneWitness.lean` and `SheetTension.lean` have one term of the flux sum, the flat sheet, equal to `κ₁^{L²}`. Here every
sheet is bounded at once.

* **`word_deficit_area`**: for the seam of any pair of directions at any place, if `576 ε ≤ ½` then
  `Z − Z_seam ≤ Z · L² (576 ε)^{L²}`. `twist_deficit_area`: the same for `RH.CentreFlux.seamZ`, the seam of the pair
  `(0, 1)`.
* `fluxZ_div_boxZ_eq`: the weight of the odd flux sector is half the twist deficit,
  `fluxZ / boxZ = (Z − Z_seam) / (2 Z)` (the step inside `RH.CentreFlux.fluxZ_eq_oddWrap`, with no condition on `β`).
* **`fluxZ_div_boxZ_le`**: `fluxZ / boxZ ≤ (L² / 2) (576 ε)^{L²}`. `fluxZ_div_boxZ_le_pow`: `≤ ½ (1152 ε)^{L²}`.
  `fluxZ_div_boxZ_le_beta`: `≤ ½ (2304 β)^{L²}` when `2304 β ≤ 1`. `fluxZ_div_boxZ_le_exp`: `≤ ½ e^{−log 2 · L²}` when
  `576 ε ≤ ¼`.
* **`vortexArea_box`**: there are `ρ, K, β₀ > 0` with `fluxZ / boxZ ≤ K e^{−ρ L²}` for every `0 ≤ β ≤ β₀` and every side
  `L` (`ρ = log 2`, `K = ½`, `β₀ = 1/4608`).

How it goes. The weight half is `word_deficit_le` (`TwistDeletion.lean`): the deficit is at most `Z` times the sum of
`ε^{|A|}` over a family of sets of faces that meets every set on which link signs cannot undo the seam. The sheet half is
`OddSheets.lean`: the odd sheets are such a family (`exists_oddSheetOf_subset`, from the code's duality `perp_perp`), each
has at least `L²` faces (`sq_le_weight`), and at most `L² · 576^{n−1}` of them have `n` faces
(`YangMills.Animals.card_conn_le`, rooted at the `L²` faces of the seam), so the sum is at most `L² (576 ε)^{L²}`
(`sum_oddSheetsOf_plane_le`).

What is not here. The bound is at strong coupling only: it needs `576 (1 − e^{−2β}) ≤ ½`. ym_gap's
`VortexDecay.VortexArea` is the same shape along a family whose coupling grows, and that is open. There is no lower bound
here: the flat sheet's term is `κ₁^{L²}` (`planeFlux_term`), but the terms of the flux sum are not all known to be
nonnegative, so the sum is not shown to be at least that term.

On the proof path: `LIVE_PROOF.md` §2 lists as open "on the four-dimensional lattice a bound that falls with the
cross-section". This is that bound for `β ≤ 1/4608`; `SheetBridge.lean` carries it to the stiffness of the sheet on the
lattice of OpenAI's statement.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open MeasureTheory StatementsV3 RH.TransferOperator RH.OneBox RH.CubeGlue RH.CentreFlux

variable {L : ℕ} [NeZero L]

/-- The share of a face's weight above `e^{−β}` is nonnegative. -/
theorem eps_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ 1 - Real.exp (-(2 * β)) := by
  have : Real.exp (-(2 * β)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  linarith

/-- `1 − e^{−2β} ≤ 2β`. -/
theorem eps_le (β : ℝ) : 1 - Real.exp (-(2 * β)) ≤ 2 * β := by
  have := Real.add_one_le_exp (-(2 * β))
  linarith

/-! ## The deficit -/

/-- **The twist of any plane at any place costs area.** For the seam of the pair `q` at `(a, b)`, `β ≥ 0` and
`576 (1 − e^{−2β}) ≤ ½`: `Z − Z_seam ≤ Z · L² (576 (1 − e^{−2β}))^{L²}`. -/
theorem word_deficit_area (q : Pair) (a b : ZMod L) {β : ℝ} (hβ : 0 ≤ β)
    (h : (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) ≤ 1 / 2) :
    wilsonPartitionFunction 2 L β - wordZ (planeSeam q a b) β ≤
      wilsonPartitionFunction 2 L β *
        ((L : ℝ) ^ 2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β)))) ^ (L ^ 2)) :=
  (word_deficit_le (planeSeam q a b) hβ (oddSheetsOf (planeSeam q a b)) fun S hS =>
      exists_oddSheetOf_subset _ S hS).trans
    (mul_le_mul_of_nonneg_left (sum_oddSheetsOf_plane_le q a b (eps_nonneg hβ) h)
      (wilsonPartitionFunction_pos 2 L β).le)

/-- The same for the twisted partition function `RH.CentreFlux.seamZ`. -/
theorem twist_deficit_area {β : ℝ} (hβ : 0 ≤ β) (h : (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) ≤ 1 / 2) :
    wilsonPartitionFunction 2 L β - seamZ 2 L negOne β ≤
      wilsonPartitionFunction 2 L β *
        ((L : ℝ) ^ 2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β)))) ^ (L ^ 2)) := by
  rw [← wordZ_seamWord, seamWord_eq_planeSeam]
  exact word_deficit_area _ _ _ hβ h

/-! ## The odd flux sector -/

/-- The weight of the odd flux sector is half the twist deficit, at every `β`. -/
theorem fluxZ_div_boxZ_eq (β : ℝ) :
    fluxZ 2 negOne_central negOne_sq β L L L L / boxZ 2 β L L L L =
      (wilsonPartitionFunction 2 L β - seamZ 2 L negOne β) / (2 * wilsonPartitionFunction 2 L β) := by
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
  have hbox : boxZ 2 β (l + 1) (l + 1) (l + 1) (l + 1) = wilsonPartitionFunction 2 (l + 1) β :=
    boxZ_wilson 2 (l + 1) β
  have hflux : fluxZ 2 negOne_central negOne_sq β (l + 1) (l + 1) (l + 1) (l + 1) =
      (wilsonPartitionFunction 2 (l + 1) β - seamZ 2 (l + 1) negOne β) / 2 := by
    unfold fluxZ
    rw [Twist.sec_eq _ (by norm_num), ← boxZ_eq_trZ, hbox, tw_box_eq]
    ring
  rw [hflux, hbox, div_div]

/-- **The odd flux sector of the box is at most `(L²/2) (576 (1 − e^{−2β}))^{L²}`.** -/
theorem fluxZ_div_boxZ_le {β : ℝ} (hβ : 0 ≤ β) (h : (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) ≤ 1 / 2) :
    fluxZ 2 negOne_central negOne_sq β L L L L / boxZ 2 β L L L L ≤
      (L : ℝ) ^ 2 / 2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β)))) ^ (L ^ 2) := by
  have hZ := wilsonPartitionFunction_pos 2 L β
  rw [fluxZ_div_boxZ_eq, div_le_iff₀ (by positivity)]
  refine (twist_deficit_area (L := L) hβ h).trans_eq ?_
  ring

/-- With the count of places folded into the base: at most `½ (1152 (1 − e^{−2β}))^{L²}`. -/
theorem fluxZ_div_boxZ_le_pow {β : ℝ} (hβ : 0 ≤ β) (h : (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) ≤ 1 / 2) :
    fluxZ 2 negOne_central negOne_sq β L L L L / boxZ 2 β L L L L ≤
      1 / 2 * (2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β))))) ^ (L ^ 2) := by
  have hX : 0 ≤ (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) := mul_nonneg (Nat.cast_nonneg _) (eps_nonneg hβ)
  have h2 : (L : ℝ) ^ 2 ≤ 2 ^ (L ^ 2) := by exact_mod_cast (Nat.lt_two_pow_self (n := L ^ 2)).le
  refine (fluxZ_div_boxZ_le hβ h).trans ?_
  have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hX (L ^ 2))
  rw [mul_pow (2 : ℝ)]
  linarith

/-- `(½)^n = e^{−log 2 · n}`. -/
theorem half_pow_eq_exp (n : ℕ) : ((1 : ℝ) / 2) ^ n = Real.exp (-(Real.log 2 * (n : ℝ))) := by
  rw [show -(Real.log 2 * (n : ℝ)) = (n : ℝ) * (-Real.log 2) by ring, Real.exp_nat_mul, Real.exp_neg,
    Real.exp_log (by norm_num), one_div]

/-- When `576 (1 − e^{−2β}) ≤ ¼` the odd flux sector is at most `½ e^{−log 2 · L²}`. -/
theorem fluxZ_div_boxZ_le_exp {β : ℝ} (hβ : 0 ≤ β) (h : (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) ≤ 1 / 4) :
    fluxZ 2 negOne_central negOne_sq β L L L L / boxZ 2 β L L L L ≤
      1 / 2 * Real.exp (-(Real.log 2 * (L : ℝ) ^ 2)) := by
  have hX : 0 ≤ (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) := mul_nonneg (Nat.cast_nonneg _) (eps_nonneg hβ)
  refine (fluxZ_div_boxZ_le_pow hβ (h.trans (by norm_num))).trans ?_
  have h1 : (2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β))))) ^ (L ^ 2) ≤ ((1 : ℝ) / 2) ^ (L ^ 2) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [half_pow_eq_exp] at h1
  push_cast at h1
  linarith

/-- In the coupling itself: at most `½ (2304 β)^{L²}` when `2304 β ≤ 1`. The cost of a face grows like `log (1/β)`. -/
theorem fluxZ_div_boxZ_le_beta {β : ℝ} (hβ : 0 ≤ β) (h : 4 * (sheetBase : ℝ) * β ≤ 1) :
    fluxZ 2 negOne_central negOne_sq β L L L L / boxZ 2 β L L L L ≤ 1 / 2 * (4 * (sheetBase : ℝ) * β) ^ (L ^ 2) := by
  have hs : (0 : ℝ) ≤ sheetBase := Nat.cast_nonneg _
  have hX : 0 ≤ (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) := mul_nonneg hs (eps_nonneg hβ)
  have hle : (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) ≤ (sheetBase : ℝ) * (2 * β) :=
    mul_le_mul_of_nonneg_left (eps_le β) hs
  refine (fluxZ_div_boxZ_le_pow hβ (hle.trans (by linarith))).trans ?_
  have h1 : (2 * ((sheetBase : ℝ) * (1 - Real.exp (-(2 * β))))) ^ (L ^ 2) ≤ (4 * (sheetBase : ℝ) * β) ^ (L ^ 2) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  linarith

/-- **The shape of `VortexArea` on the box**: one rate `ρ`, one constant `K` and one coupling `β₀`, all positive, with
`fluxZ / boxZ ≤ K e^{−ρ L²}` for every `0 ≤ β ≤ β₀` and every side `L`. -/
theorem vortexArea_box : ∃ ρ K β₀ : ℝ, 0 < ρ ∧ 0 < K ∧ 0 < β₀ ∧ ∀ β : ℝ, 0 ≤ β → β ≤ β₀ → ∀ (L : ℕ) [NeZero L],
    fluxZ 2 negOne_central negOne_sq β L L L L / boxZ 2 β L L L L ≤ K * Real.exp (-(ρ * (L : ℝ) ^ 2)) := by
  have hs : (0 : ℝ) < sheetBase := by norm_num [sheetBase]
  refine ⟨Real.log 2, 1 / 2, 1 / (8 * (sheetBase : ℝ)), Real.log_pos (by norm_num), by norm_num, by positivity, ?_⟩
  intro β hβ hβ₀ L _
  refine fluxZ_div_boxZ_le_exp hβ ?_
  have hle : (sheetBase : ℝ) * (1 - Real.exp (-(2 * β))) ≤ (sheetBase : ℝ) * (2 * β) :=
    mul_le_mul_of_nonneg_left (eps_le β) hs.le
  have : (sheetBase : ℝ) * β ≤ 1 / 8 := by
    rw [le_div_iff₀ (by positivity)] at hβ₀
    linarith
  linarith

end RH.ToricCode
