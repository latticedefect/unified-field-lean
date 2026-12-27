import Vendor.Whole.Dec27.OwnTorus.SliceLaw

/-!
# The gap of a torus from that torus alone

Tom, 2026-12-27: "go please", to one coupling for two volumes.

**The obstruction.** The one-box criterion compares two volumes at one coupling. OpenAI's renormalisation group is exact on each cube of its family, but tunes the bare coupling of each volume by itself (`YM.RG.History.Selected.reaches`), so the exact identity ym_gap has for two of its cubes
(`FamilyDoubling.nativeDefect_eq_level0`) is at two couplings. And the doubled torus `2L × L³` is not a cube of the family at all (ym_gap, `PeriodRate.lean`).

**The way round it.** The second volume is not needed. By Seth Schultz's mid-slice identity (`kernel_midSlice_hellinger_identity`) the ratio `Z(2L, L³)/Z(L⁴)²` is an average over the torus `L⁴` itself. So:

* **`own_defect_le`**: `1 − Z(2L, L³)/Z(L⁴)² ≤ 2ε`, if on the one torus `L⁴`, at its own coupling, the slices at the times `0` and `L/2` are within `ε` of independent (`Mixed`).
* **`own_period_log`**: so `2 log Z(L⁴) − log Z(2L, L³) ≤ 4ε`, the quantity of ym_gap's `PeriodRateConnected` door.
* **`own_torus_gap`**: then, for `ε < 1/4`, the transfer operator of that torus has the ratio `r`, `r^L = 2ε/(1 − 2ε)`. `SU(N)`, every `β ≥ 0`, every even `L`.
* **`own_torus_rate`**: with `ε = C e^{−ΔP}` on the torus of side `L = b P` the gap is at least `(Δ − log(4C)/P)/b`: in units of the block `b` it does not depend on `b`.
* **`gap_from_bottom`**: down a chain of blockings of the one torus, `ε` at the top is `ε₀` at the bottom plus three times the leaks of the steps. The coupling at the bottom is the one of that volume's own history, which for OpenAI's family is `bar` for every volume and every cutoff
  (`History.reference_coupling` in ym_gap).

**What is asked now.** Two things, each of one volume at one coupling: `ε₀`, that two far slabs of the blocked field at the reference level are nearly independent; and the leaks `δ`, that given the blocked field the fine slices far apart are nearly independent and see only the blocked field near them. Neither is
proved here for Wilson's theory at weak coupling, so the mass gap is **not proved**. They are close to the two inputs of ym_gap's line B (`ReferenceGap`, and the conditional and projected decays), read in total variation on whole slices.

**Triviality check.** Two rows of the chain are bookkeeping (`gap_from_bottom`, `own_torus_rate`). What is not: `purity_ge` (the identity) and `pair_mean` (the law of two slices of the Wilson torus as the square of a kernel). At `β = 0` the slices are independent and `ε` is `0`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OwnTorus

open MeasureTheory ProbabilityTheory StatementsV3 RH.TransferOperator RH.OneBox

variable {N L : ℕ} [NeZero L] {β : ℝ}

/-- **The defect of the torus at its own period, from the torus alone.** -/
theorem own_defect_le {m : ℕ} (hL : L = 2 * m) (hm : 1 ≤ m) {ε : ℝ} (h : Mixed (pairLaw N L β m) ε) :
    1 - boxZ N β (2 * L) L L L / boxZ N β L L L L ^ 2 ≤ 2 * ε := by
  have : NeZero (2 * L) := ⟨by have := NeZero.ne L; omega⟩
  have h1 := purity_ge (sliceHaar N L) (transferKernel_pos β) (transferKernel_symm β) m hm
  have h2 := dep_le β hL hm h
  rw [← hL, trZ_eq_cyclic, trZ_eq_cyclic, boxZ_cube, boxZ_cube] at h1
  linarith

/-- The same as a logarithm: `2 log Z(L⁴) − log Z(2L, L³) ≤ 4ε`. This is the quantity of ym_gap's door `PeriodRateConnected.jointExistenceWithGapAt_of_periodRateAt`, the time defect of a torus at its own period. -/
theorem own_period_log {m : ℕ} (hL : L = 2 * m) (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4) (h : Mixed (pairLaw N L β m) ε) :
    2 * Real.log (boxZ N β L L L L) - Real.log (boxZ N β (2 * L) L L L) ≤ 4 * ε := by
  have h1 := own_defect_le hL hm h
  have p1 : 0 < boxZ N β L L L L := siteZ_pos _ β
  have p2 : 0 < boxZ N β (2 * L) L L L := siteZ_pos _ β
  set x := boxZ N β (2 * L) L L L / boxZ N β L L L L ^ 2 with hx
  have hx0 : 1 / 2 ≤ x := by linarith
  have e : 2 * Real.log (boxZ N β L L L L) - Real.log (boxZ N β (2 * L) L L L) = Real.log x⁻¹ := by
    rw [hx, inv_div, Real.log_div (by positivity) p2.ne', Real.log_pow]; norm_num
  rw [e]
  refine (Real.log_le_sub_one_of_pos (inv_pos.2 (by linarith))).trans ?_
  have h2 : x⁻¹ ≤ 1 + 4 * ε := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  linarith

/-- **The gap of a torus from two opposite slices of the same torus.** -/
theorem own_torus_gap (hβ : 0 ≤ β) {m : ℕ} (hL : L = 2 * m) (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 4) (h : Mixed (pairLaw N L β m) ε) :
    HasRatio (transfer N L β) (Real.exp (-(Real.log ((1 - 2 * ε) / (2 * ε)) / L))) := by
  have h1 := purity_ge (sliceHaar N L) (transferKernel_pos β) (transferKernel_symm β) m hm
  have h2 := dep_le β hL hm h
  rw [← hL] at h1
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  refine ratio_of_purity (transferKernel_symm β) (fun f => transfer_nonneg N L hβ f) (n := L) (by omega) (u := 2 * ε) (trZ_pos' _ (transferKernel_pos β) L) (by linarith) (by linarith) (Real.exp_pos _).le ?_
  rw [← Real.exp_nat_mul, show (L : ℝ) * -(Real.log ((1 - 2 * ε) / (2 * ε)) / L) = -Real.log ((1 - 2 * ε) / (2 * ε)) by field_simp, Real.exp_neg, Real.exp_log (div_pos (by linarith) (by linarith)), inv_div]

/-- **A rate that does not see the lattice spacing.** On the torus of side `L = b P`: a dependence `C e^{−ΔP}` of the opposite slices gives the gap `(Δ − log (4C)/P)/b`. -/
theorem own_torus_rate (hβ : 0 ≤ β) {m b P : ℕ} (hL : L = 2 * m) (hm : 1 ≤ m) (hbP : L = b * P) {C Δ : ℝ} (hC : 0 < C) (hsmall : 4 * (C * Real.exp (-(Δ * P))) < 1)
    (h : Mixed (pairLaw N L β m) (C * Real.exp (-(Δ * P)))) : HasRatio (transfer N L β) (Real.exp (-((Δ - Real.log (4 * C) / P) / b))) := by
  have hε0 : 0 < C * Real.exp (-(Δ * P)) := by positivity
  have hb : (b : ℝ) ≠ 0 := by rintro h0; have : b = 0 := by exact_mod_cast h0
                              subst this; exact NeZero.ne L (by simpa using hbP)
  have hP : (P : ℝ) ≠ 0 := by rintro h0; have : P = 0 := by exact_mod_cast h0
                              subst this; exact NeZero.ne L (by simpa using hbP)
  have hb0 : (0 : ℝ) < b := lt_of_le_of_ne (Nat.cast_nonneg b) (Ne.symm hb)
  have hP0 : (0 : ℝ) < P := lt_of_le_of_ne (Nat.cast_nonneg P) (Ne.symm hP)
  refine (own_torus_gap hβ hL hm hε0 (by linarith) h).mono (Real.exp_le_exp.2 (neg_le_neg ?_))
  have hLr : (L : ℝ) = b * P := by rw [hbP]; push_cast; ring
  have hlog : Δ * P - Real.log (4 * C) ≤ Real.log ((1 - 2 * (C * Real.exp (-(Δ * P)))) / (2 * (C * Real.exp (-(Δ * P))))) := by
    rw [Real.le_log_iff_exp_le (div_pos (by linarith) (by linarith)), le_div_iff₀ (by linarith), Real.exp_sub, Real.exp_log (by positivity)]
    have e : Real.exp (Δ * P) * Real.exp (-(Δ * P)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have e2 : Real.exp (Δ * P) / (4 * C) * (2 * (C * Real.exp (-(Δ * P)))) = 1 / 2 := by
      rw [show Real.exp (Δ * P) / (4 * C) * (2 * (C * Real.exp (-(Δ * P)))) = (Real.exp (Δ * P) * Real.exp (-(Δ * P))) * (C / C) / 2 by ring, e, div_self hC.ne']; norm_num
    rw [e2]; linarith
  rw [hLr, show (Δ - Real.log (4 * C) / P) / b = (Δ * P - Real.log (4 * C)) / (b * P) by field_simp]
  exact div_le_div_of_nonneg_right hlog (by positivity)

/-- **From the bottom of a chain of blockings of one torus to its gap at the top.** `π 0` is the law of the two far regions at the coarsest level, `π n` at the last blocked level; `κ'`, `η'` make the two slices of the lattice from it. -/
theorem gap_from_bottom (hβ : 0 ≤ β) {m : ℕ} (hL : L = 2 * m) (hm : 1 ≤ m) {A B : ℕ → Type*} [∀ k, MeasurableSpace (A k)] [∀ k, MeasurableSpace (B k)]
    (π : ∀ k, Measure (A k × B k)) [∀ k, IsProbabilityMeasure (π k)] (κ : ∀ k, Kernel (A k) (A (k + 1))) (η : ∀ k, Kernel (B k) (B (k + 1))) [∀ k, IsMarkovKernel (κ k)] [∀ k, IsMarkovKernel (η k)] (n : ℕ)
    (κ' : Kernel (A n) (SliceConfig N L)) (η' : Kernel (B n) (SliceConfig N L)) [IsMarkovKernel κ'] [IsMarkovKernel η'] {ε₀ δ' : ℝ} {δ : ℕ → ℝ} (h0 : Mixed (π 0) ε₀)
    (hstep : ∀ k < n, ∀ f : A (k + 1) × B (k + 1) → ℝ, Measurable f → (∀ p, |f p| ≤ 1) → |∫ p, f p ∂π (k + 1) - ∫ q, pull (κ k) (η k) f q ∂π k| ≤ δ k)
    (hlast : ∀ f : SliceConfig N L × SliceConfig N L → ℝ, Measurable f → (∀ p, |f p| ≤ 1) → |∫ p, f p ∂(pairLaw N L β m) - ∫ q, pull κ' η' f q ∂π n| ≤ δ')
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 4) (hsum : ε₀ + 3 * (∑ k ∈ Finset.range n, δ k + δ') ≤ ε) :
    HasRatio (transfer N L β) (Real.exp (-(Real.log ((1 - 2 * ε) / (2 * ε)) / L))) :=
  own_torus_gap hβ hL hm hε0 hε ((mixed_of_blocked κ' η' (mixed_chain π κ η h0 n hstep) hlast).mono (by linarith))

end RH.OwnTorus

end
