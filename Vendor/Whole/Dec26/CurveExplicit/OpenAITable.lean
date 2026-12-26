import Vendor.Whole.Dec26.CurveExplicit.Lower
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.EulerLog

/-!
# OpenAI's prime-power table of an elliptic curve is `Λ_E(n)/√n` (2026-12-26)

OpenAI's `BSD.RADCOM.C09.Energy.Elliptic.logarithm` (`Ports/OpenaiErh/OAI/NumberTheory/BSD/RADCOM/C09/Energy/EulerLog.lean`, the
analytic input of their integrated explicit formula `RampLaw.elliptic`, in which the rank of `E(ℚ)` is the coefficient of `x²/2`)
gives, for an atlas of `E`, a `Table` `T` over the prime powers `(p, k)` with `|T.a(p, k)| ≤ 2` and
`L′/L(E, s + 1) = −Σ_{(p,k)} T.a(p, k) log p · p^{−k(s + ½)}` on `Re s > ½`. The table it builds is private to its module; only
`logarithm` is exported, so from outside `T` is known only through that identity and through `Agrees` (its values at `k ≤ 2` off
finitely many primes).

* **`tableVM T`**: the table on `ℕ`, `T.a(p, k) log p` at `p^k` (`Function.extend` along the injective `(p, k) ↦ p^k`,
  `ppNat_injective`, `Nat.Prime.pow_inj'`); `hasSum_tableVM`: `Σ tableVM(n) n^{−u} = T.tone(u − ½)` on `Re u > 1`.
* **`tableVM_eq_curveC`**: every table with OpenAI's identity has `tableVM T n = c(n) = Λ_E(n)/√n` for every `n ≠ 0`
  (Mathlib's `LSeries.eq_of_LSeries_eventually_eq`, with `logDeriv_curveL`, `Lower.lean`, and `LSeries_curveC`,
  `Coefficients.lean`). **`table_eq`**: `T.a(p, k) log p = Λ_E(p^k)/p^{k/2}` at every prime power, bad primes included.
* **`openai_table`**: OpenAI's table of `E` (from `logarithm` with the atlas of `XL.Reef.Pier.exists_atlas` and
  `RH.DensityFunctional.isLFunction_curveL`) is that one.

So OpenAI's integrated explicit formula and `curve_primeSum_bound` (`CurvePrimeSum.lean`) are about the same coefficients: theirs
weights `c(p^k)`, `k ≤ 2`, by ramps in `log x`, ours sums `c(n)` sharply up to `x`.

**Triviality check.** `tableVM_eq_curveC` is not a definition unfolded: `T` is arbitrary, constrained only by the identity for
`L′/L`, and `c` is defined from Mathlib's local polynomials; the equality is uniqueness of Dirichlet coefficients.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurveExplicit

open Complex Filter
open OAI.NumberTheory.RankCircuits.HW OAI.NumberTheory.RankCircuits.DirSeries

/-- The prime power `p^k` of `(p, k)`. -/
def ppNat (q : PP) : ℕ := (q.p : ℕ) ^ q.k

theorem ppNat_pos (q : PP) : 0 < ppNat q := pow_pos q.p.2.pos _

theorem ppNat_injective : Function.Injective ppNat := by
  rintro ⟨p₁, k₁⟩ ⟨p₂, k₂⟩ h
  obtain ⟨hp, hk⟩ := Nat.Prime.pow_inj' p₁.2 p₂.2 k₁.pos.ne' k₂.pos.ne' h
  exact Prod.ext (Subtype.ext hp) (PNat.eq hk)

/-- A table on `ℕ`: `T.a(p, k) log p` at `p^k`, `0` off the prime powers. -/
def tableVM (T : Table) : ℕ → ℂ := Function.extend ppNat (diff T.coeff) 0

theorem tableVM_ppNat (T : Table) (q : PP) : tableVM T (ppNat q) = diff T.coeff q :=
  ppNat_injective.extend_apply _ _ q

/-- `(p^k)^u = e^{u k log p}`. -/
theorem ppNat_cpow (q : PP) (u : ℂ) : ((ppNat q : ℕ) : ℂ) ^ u = Complex.exp ((q.y : ℂ) * u) := by
  have hne : ((ppNat q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (ppNat_pos q).ne'
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.natCast_log]
  congr 2
  simp [ppNat, PP.y, Real.log_pow, OAI.NumberTheory.RankCircuits.PNT.logp]

/-- **`Σ tableVM(n) n^{−u} = T.tone(u − ½)`** on `Re u > 1`. -/
theorem hasSum_tableVM (T : Table) {u : ℂ} (hu : 1 < u.re) :
    HasSum (LSeries.term (tableVM T) u) (T.tone (u - 1 / 2)) := by
  have hs : 1 / 2 < (u - 1 / 2).re := by simp; linarith
  have h := (T.tone_abs hs).hasSum
  rw [sub_add_cancel] at h
  have hT : T.tone (u - 1 / 2) = total (diff T.coeff) u := by rw [Table.tone, sub_add_cancel]
  rw [hT, ← ppNat_injective.hasSum_iff]
  · convert h using 1
    funext q
    rw [Function.comp_apply, LSeries.term_of_ne_zero (ppNat_pos q).ne', tableVM_ppNat, ppNat_cpow,
      OAI.NumberTheory.RankCircuits.DirSeries.term, div_eq_mul_inv, ← Complex.exp_neg]
    ring_nf
  · intro n hn
    have h0 : tableVM T n = 0 := by
      rw [tableVM, Function.extend_apply' _ _ _ (fun ⟨q, hq⟩ => hn ⟨q, hq⟩)]
      rfl
    rw [LSeries.term_def, h0, zero_div, ite_self]

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- **Every table with OpenAI's identity for `L′/L(E, s)` is `c(n) = Λ_E(n)/√n`.** -/
theorem tableVM_eq_curveC {T : Table}
    (hT : ∀ s : ℂ, 1 / 2 < s.re → logDeriv (RH.DensityFunctional.curveL E) (s + 1) = -T.tone s)
    {n : ℕ} (hn : n ≠ 0) : tableVM T n = curveC E n := by
  have heq : ∀ u : ℂ, 1 < u.re → LSeries (tableVM T) u = LSeries (curveC E) u := by
    intro u hu
    have h1 := hT (u - 1 / 2) (by simp; linarith)
    rw [show u - 1 / 2 + 1 = u + 1 / 2 by ring, logDeriv_curveL E (by simp; linarith)] at h1
    have h2 : LSeries (tableVM T) u = T.tone (u - 1 / 2) := (hasSum_tableVM T hu).tsum_eq
    rw [h2, LSeries_curveC]
    linear_combination h1
  have hf : LSeries.abscissaOfAbsConv (tableVM T) < ⊤ :=
    (LSeriesSummable.abscissaOfAbsConv_le (f := tableVM T) (s := (2 : ℂ))
      (hasSum_tableVM T (u := 2) (by norm_num)).summable).trans_lt (EReal.coe_lt_top _)
  have hg : LSeries.abscissaOfAbsConv (curveC E) < ⊤ :=
    (lseriesSummable_curveC E (u := 2) (by norm_num)).abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  refine LSeries.eq_of_LSeries_eventually_eq hf hg ?_ hn
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact heq x (by simpa using hx)

/-- **At every prime power**: `T.a(p, k) log p = Λ_E(p^k)/p^{k/2}`. -/
theorem table_eq {T : Table}
    (hT : ∀ s : ℂ, 1 / 2 < s.re → logDeriv (RH.DensityFunctional.curveL E) (s + 1) = -T.tone s)
    (p : Nat.Primes) (k : ℕ+) : (T.a (p, k) : ℂ) * (Real.log p : ℂ) = curveC E ((p : ℕ) ^ (k : ℕ)) := by
  have h := tableVM_eq_curveC E hT (n := ppNat (p, k)) (ppNat_pos _).ne'
  rw [tableVM_ppNat, Table.coeff_diff] at h
  exact h

/-- **OpenAI's table of `E` is `Λ_E(n)/√n`**: the table of `Elliptic.logarithm`, for the atlas of `exists_atlas`, has
`T.a(p, k) log p = Λ_E(p^k)/p^{k/2}` at every prime power. -/
theorem openai_table : ∃ T : Table,
    (∀ s : ℂ, 1 / 2 < s.re → logDeriv (RH.DensityFunctional.curveL E) (s + 1) = -T.tone s) ∧
      ∀ (p : Nat.Primes) (k : ℕ+), (T.a (p, k) : ℂ) * (Real.log p : ℂ) = curveC E ((p : ℕ) ^ (k : ℕ)) := by
  obtain ⟨A, -, hA⟩ := OAI.NumberTheory.RankCircuits.XL.Reef.Pier.exists_atlas E
  obtain ⟨T, -, hT⟩ := OAI.NumberTheory.BSD.RADCOM.C09.Energy.Elliptic.logarithm (A := A) (E := E)
    (fun p => hA p) (RH.DensityFunctional.isLFunction_curveL E).2 (tr := A.trace) EventuallyEq.rfl
  have hT' : ∀ s : ℂ, 1 / 2 < s.re → logDeriv (RH.DensityFunctional.curveL E) (s + 1) = -T.tone s :=
    fun s hs => (hT s hs).2
  exact ⟨T, hT', table_eq E hT'⟩

end RH.CurveExplicit

end

#print axioms RH.CurveExplicit.hasSum_tableVM
#print axioms RH.CurveExplicit.tableVM_eq_curveC
#print axioms RH.CurveExplicit.table_eq
#print axioms RH.CurveExplicit.openai_table
