import Vendor.Whole.Dec24.RankCircuitsRH.XiZeta
import Vendor.Whole.Dec12.VonKoch.VonKoch

/-!
# Von Koch's converse, from OpenAI's explicit formula at `ℚ`

OpenAI's RankCircuits proves, under their `RH ℚ`, the bound `|ψ_ℚ(t) − eᵗ| ≤ C e^{t/2} (1 + t)²` for their prime-power
sum `ψ_ℚ(t) = ∑_{k log p ≤ t} log p` (`Zeta.psi_effective`) and the effective prime number theorem for
`W(t) = ∑_{log p ≤ t} log p` (`Zeta.effective`). With `RH ℚ` from `RiemannHypothesis` (`rh_rat_of`), and their sums read
as Mathlib's Chebyshev functions (`psi_rat_log`, `W_log`), these are von Koch's bounds
`|ψ(x) − x| ≤ C √x (log x)²` (`psiBound_of_rh`) and `|θ(x) − x| ≤ C √x (1 + log x)²` (`theta_effective_of`). With
the von Koch door `RH.VonKoch.riemannHypothesis_of_psiBound`, the other direction, they make
`RiemannHypothesis ↔ PsiBound ↔ LcmBound` (`rh_iff_psiBound`, `rh_iff_lcmBound`) and OpenAI's `RH ℚ ↔ RiemannHypothesis`
(`zetaRH_rat_iff`). The root `RH.riemann_hypothesis` proves all of them (`psiBound`, `lcmBound`, `pnt_effective`).
-/

set_option autoImplicit false

namespace RH.RankCircuitsRH

open OAI.NumberTheory.RankCircuits
open scoped ArithmeticFunction

attribute [local instance] OAI.NumberTheory.RankCircuits.Zeta.ratGal

/-- Mathlib's `RiemannHypothesis` gives OpenAI's effective prime number theorem `PNT.Effective`:
`|W(x) − eˣ| ≤ C e^{x/2} (1 + x)²` for `x ≥ 0`, `W(x) = ∑_{log p ≤ x} log p`. On the path it is their `Zeta.effective`
with its hypothesis `RH ℚ` supplied by `rh_rat_of`. -/
theorem pnt_effective_of (h : RiemannHypothesis) : PNT.Effective := Zeta.effective (rh_rat_of h)

/-- OpenAI's effective prime number theorem `PNT.Effective`, from the root `RH.riemann_hypothesis`. -/
theorem pnt_effective : PNT.Effective := Zeta.effective rh_rat

/-- OpenAI's `W(log y) = ∑_{p ≤ y} log p` is Mathlib's `θ(y)` for `y > 0`. On the path it reads `PNT.Effective` as a bound
on Mathlib's Chebyshev `θ`. -/
theorem W_log {y : ℝ} (hy : 0 < y) : PNT.W (Real.log y) = Chebyshev.theta y := by
  rw [PNT.W_eq_sum, Chebyshev.theta]
  have hmem (p : Nat.Primes) : PNT.logp p ≤ Real.log y ↔ (p : ℕ) ≤ ⌊y⌋₊ := by
    rw [PNT.logp, Nat.le_floor_iff hy.le,
      Real.log_le_log_iff (by exact_mod_cast p.property.pos) hy]
  refine Finset.sum_bij (fun p _ ↦ (p : ℕ)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨p.property.pos, (hmem p).mp (PNT.mem_primesLE.mp hp)⟩, p.property⟩
  · intro p₁ _ p₂ _ h
    exact Subtype.ext h
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Ioc] at hn
    exact ⟨⟨n, hn.2⟩, PNT.mem_primesLE.mpr ((hmem ⟨n, hn.2⟩).mpr hn.1.2), rfl⟩
  · intro p _
    rfl

/-- `RiemannHypothesis` gives `|θ(y) − y| ≤ C √y (1 + log y)²` for `y ≥ 1`, `θ` Mathlib's Chebyshev function. On the
path it is OpenAI's `PNT.Effective` (`pnt_effective_of`) at `x = log y`, read through `W_log`. -/
theorem theta_effective_of (h : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 ≤ y →
      |Chebyshev.theta y - y| ≤ C * Real.sqrt y * (1 + Real.log y) ^ 2 := by
  obtain ⟨C, hC, hb⟩ := pnt_effective_of h
  refine ⟨C, hC, fun y hy ↦ ?_⟩
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
  have hb' := hb (Real.log y) (Real.log_nonneg hy)
  rw [W_log hy0, Real.exp_log hy0] at hb'
  have hs : Real.exp (Real.log y / 2) = Real.sqrt y := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy0]
    ring_nf
  rwa [hs] at hb'

/-- `|θ(y) − y| ≤ C √y (1 + log y)²` for `y ≥ 1`, from the root `RH.riemann_hypothesis`. -/
theorem theta_effective :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 1 ≤ y →
      |Chebyshev.theta y - y| ≤ C * Real.sqrt y * (1 + Real.log y) ^ 2 :=
  theta_effective_of RH.riemann_hypothesis

/-- OpenAI's prime-power sum at `ℚ`, `ψ_ℚ(log x) = ∑_{p^k ≤ x} log p`, is Mathlib's Chebyshev `ψ(x)` for `x > 0`. On the
path it reads their `psi_effective ℚ` as a bound on Mathlib's `ψ`, the function of the von Koch door. -/
theorem psi_rat_log {x : ℝ} (hx : 0 < x) : Zeta.psi ℚ (Real.log x) = Chebyshev.psi x := by
  rw [Zeta.psi, Chebyshev.psi]
  have hv (q : DirSeries.PP) : Zeta.von ℚ q = Real.log (q.1 : ℕ) := by
    simp [Zeta.von, Zeta.coeff_rat, PNT.logp]
  have hmem (q : DirSeries.PP) :
      q ∈ DirSeries.through (Real.log x) ↔ (q.1 : ℕ) ^ (q.2 : ℕ) ≤ ⌊x⌋₊ := by
    have hp : (0 : ℝ) < (q.1 : ℕ) := by exact_mod_cast q.1.property.pos
    rw [DirSeries.mem_through, DirSeries.PP.y, Nat.le_floor_iff hx.le, PNT.logp, ← Real.log_pow,
      Real.log_le_log_iff (by positivity) hx]
    push_cast
    rfl
  refine Finset.sum_bij_ne_zero (fun q _ _ ↦ (q.1 : ℕ) ^ (q.2 : ℕ)) ?_ ?_ ?_ ?_
  · intro q hq _
    rw [Finset.mem_Ioc]
    exact ⟨pow_pos q.1.property.pos _, (hmem q).mp hq⟩
  · intro q₁ _ _ q₂ _ _ h
    obtain ⟨hp, hk⟩ := Nat.Prime.pow_inj' q₁.1.property q₂.1.property q₁.2.ne_zero q₂.2.ne_zero h
    exact Prod.ext (Subtype.ext hp) (PNat.coe_injective hk)
  · intro n hn hΛ
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ)
    refine ⟨(⟨p, hp⟩, ⟨k, hk⟩), (hmem _).mpr (Finset.mem_Ioc.mp hn).2, ?_, rfl⟩
    rw [hv]
    exact (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  · intro q _ _
    rw [hv, ArithmeticFunction.vonMangoldt_apply_pow q.2.ne_zero,
      ArithmeticFunction.vonMangoldt_apply_prime q.1.property]

/-- OpenAI's `RH ℚ` gives von Koch's bound `|ψ(x) − x| ≤ C √x (log x)²` for all large `x` (`RH.VonKoch.PsiBound`). On the
path it is their `psi_effective ℚ` at `t = log x`, read through `psi_rat_log`, with `(1 + log x)² ≤ 4 (log x)²` for
`x ≥ e`. -/
theorem psiBound_of_zetaRH (h : OAI.NumberTheory.RankCircuits.Zeta.RH ℚ) : RH.VonKoch.PsiBound := by
  obtain ⟨C, hC, hb⟩ := Zeta.psi_effective ℚ h
  refine ⟨4 * C, Real.exp 1, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have ht : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact hx
  have hb' := hb (Real.log x) (by linarith)
  rw [psi_rat_log hx0, Real.exp_log hx0] at hb'
  have hs : Real.exp (Real.log x / 2) = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]
    ring_nf
  rw [hs] at hb'
  have hsq : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have h4 : (1 + Real.log x) ^ 2 ≤ 4 * Real.log x ^ 2 := by nlinarith
  calc |Chebyshev.psi x - x| ≤ C * Real.sqrt x * (1 + Real.log x) ^ 2 := hb'
    _ ≤ C * Real.sqrt x * (4 * Real.log x ^ 2) := by gcongr
    _ = 4 * C * Real.sqrt x * Real.log x ^ 2 := by ring

/-- Von Koch's converse: `RiemannHypothesis` gives `|ψ(x) − x| ≤ C √x (log x)²` for all large `x`. On the path it joins
Mathlib's root statement, through OpenAI's `ξ_ℚ` (`rh_rat_of`) and their explicit formula (`Zeta.psi_effective`), to the
record's von Koch bound. -/
theorem psiBound_of_rh (h : RiemannHypothesis) : RH.VonKoch.PsiBound := psiBound_of_zetaRH (rh_rat_of h)

/-- Von Koch's bound `|ψ(x) − x| ≤ C √x (log x)²`, from the root `RH.riemann_hypothesis`. -/
theorem psiBound : RH.VonKoch.PsiBound := psiBound_of_rh RH.riemann_hypothesis

/-- Von Koch's bound in the `lcm` form, `|log lcm(1, …, N) − N| ≤ C √N (log N)²`, from the root, through
`RH.VonKoch.lcmBound_iff_psiBound`. -/
theorem lcmBound : RH.VonKoch.LcmBound := RH.VonKoch.lcmBound_iff_psiBound.2 psiBound

/-- `RiemannHypothesis ↔ PsiBound`, von Koch's theorem both ways: the record's door `riemannHypothesis_of_psiBound` and
its converse `psiBound_of_rh`. -/
theorem rh_iff_psiBound : RiemannHypothesis ↔ RH.VonKoch.PsiBound :=
  ⟨psiBound_of_rh, RH.VonKoch.riemannHypothesis_of_psiBound⟩

/-- `RiemannHypothesis ↔ LcmBound`, von Koch's theorem in the `lcm` form both ways. -/
theorem rh_iff_lcmBound : RiemannHypothesis ↔ RH.VonKoch.LcmBound :=
  rh_iff_psiBound.trans RH.VonKoch.lcmBound_iff_psiBound.symm

/-- OpenAI's `RH ℚ` (every zero of their `normxi ℚ` on `Re s = ½`) is Mathlib's `RiemannHypothesis`. One way is
`rh_rat_of`; the other is their `psi_effective ℚ` (`psiBound_of_zetaRH`) followed by the von Koch door
`riemannHypothesis_of_psiBound`. -/
theorem zetaRH_rat_iff : OAI.NumberTheory.RankCircuits.Zeta.RH ℚ ↔ RiemannHypothesis :=
  ⟨fun h ↦ RH.VonKoch.riemannHypothesis_of_psiBound (psiBound_of_zetaRH h), rh_rat_of⟩

end RH.RankCircuitsRH
