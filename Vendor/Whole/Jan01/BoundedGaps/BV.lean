import Vendor.Whole.Jan01.BoundedGaps.PiBound

/-!
# Bombieri–Vinogradov, in AxiomMath's words, from the tree's primes in progressions

`pi_AP_bound` summed over `q ≤ x^θ`: at most `x^θ · C (1 + log(x+1))² √x log² x`, and for `θ < ½` the factor
`x^{θ − ½} (1 + log(x+1))² log^{2+A} x` is bounded on `[3, ∞)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.BoundedGaps

open Finset in
/-- **Bombieri–Vinogradov** (AxiomMath's statement), from the tree's GRH. -/
theorem bombieriVinogradov : BombieriVinogradov := by
  obtain ⟨C, hC0, hC⟩ := pi_AP_bound
  intro θ hθ A hA
  set θ' : ℝ := max θ 0 with hθ'
  set δ : ℝ := 1 / 2 - θ' with hδ
  have hδ0 : 0 < δ := by rw [hδ, hθ']; rcases le_total θ 0 with h | h <;> simp [h] <;> linarith
  set ε : ℝ := δ / (A + 4) with hε
  have hε0 : 0 < ε := div_pos hδ0 (by linarith)
  refine ⟨9 * C / ε ^ (A + 4) + 1, by positivity, ?_⟩
  intro x hx
  have hx0 : 0 < x := by linarith
  set L := Real.log x with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hx0]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 < L := by linarith
  -- each summand
  have hterm : ∀ q ∈ Icc (1 : ℕ) ⌊x ^ θ⌋₊, (⨆ a : (ZMod q)ˣ,
      |((primeCountingZMod x q (a : ZMod q) : ℝ) - (⌊x⌋₊.primeCounting : ℝ) / (Nat.totient q : ℝ))|)
        ≤ 9 * C * Real.sqrt x * L ^ 4 := by
    intro q hq
    rw [mem_Icc] at hq
    have : NeZero q := ⟨by omega⟩
    apply ciSup_le
    intro a
    refine (hC q (a : ZMod q) a.isUnit x hx).trans ?_
    have hqx : (q : ℝ) ≤ x := by
      have h1 : (q : ℝ) ≤ x ^ θ :=
        (Nat.cast_le.mpr hq.2).trans (Nat.floor_le (Real.rpow_nonneg hx0.le _))
      have h2 : x ^ θ ≤ x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      rw [Real.rpow_one] at h2
      linarith
    have hlogq : Real.log (q + 1) ≤ 2 * L := by
      have : Real.log ((q : ℝ) + 1) ≤ Real.log (x ^ 2) :=
        Real.log_le_log (by positivity) (by nlinarith)
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hlq0 : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith [q.cast_nonneg (α := ℝ)])
    have hsq : (1 + Real.log ((q : ℝ) + 1)) ^ 2 ≤ 9 * L ^ 2 := by nlinarith
    have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    calc C * (1 + Real.log ((q : ℝ) + 1)) ^ 2 * Real.sqrt x * L ^ 2
        ≤ C * (9 * L ^ 2) * Real.sqrt x * L ^ 2 := by gcongr
      _ = 9 * C * Real.sqrt x * L ^ 4 := by ring
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
  have hn : ((⌊x ^ θ⌋₊ + 1 - 1 : ℕ) : ℝ) ≤ x ^ θ' := by
    rw [Nat.add_sub_cancel]
    exact (Nat.floor_le (Real.rpow_nonneg hx0.le _)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _))
  have hB0 : 0 ≤ 9 * C * Real.sqrt x * L ^ 4 := by positivity
  refine hsum.trans ?_
  refine (mul_le_mul_of_nonneg_right hn hB0).trans ?_
  -- x^θ' · 9C √x L^4 ≤ c x / L^A
  have hlog : L ≤ x ^ ε / ε := Real.log_le_rpow_div hx0.le hε0
  have hLA : L ^ (A + 4) ≤ x ^ δ / ε ^ (A + 4) := by
    calc L ^ (A + 4) ≤ (x ^ ε / ε) ^ (A + 4) :=
          Real.rpow_le_rpow hL0.le hlog (by linarith)
      _ = x ^ δ / ε ^ (A + 4) := by
          rw [Real.div_rpow (Real.rpow_nonneg hx0.le _) hε0.le, ← Real.rpow_mul hx0.le]
          congr 2
          rw [hε]; field_simp
  have hsplit : L ^ (A + 4) = L ^ A * L ^ 4 := by
    rw [Real.rpow_add hL0]; norm_cast
  have hxsplit : x = x ^ θ' * Real.sqrt x * x ^ δ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0, ← Real.rpow_add hx0, hδ]
    rw [show θ' + 1 / 2 + (1 / 2 - θ') = (1 : ℝ) by ring, Real.rpow_one]
  have hLApos : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
  rw [le_div_iff₀ hLApos]
  have hP : 0 ≤ x ^ θ' * Real.sqrt x := by positivity
  have hxd : 0 < x ^ δ := Real.rpow_pos_of_pos hx0 δ
  have hεp : 0 < ε ^ (A + 4) := Real.rpow_pos_of_pos hε0 _
  have key : 9 * C * (L ^ A * L ^ 4) ≤ (9 * C / ε ^ (A + 4) + 1) * x ^ δ := by
    rw [← hsplit]
    calc 9 * C * L ^ (A + 4) ≤ 9 * C * (x ^ δ / ε ^ (A + 4)) := by gcongr
      _ = 9 * C / ε ^ (A + 4) * x ^ δ := by ring
      _ ≤ (9 * C / ε ^ (A + 4) + 1) * x ^ δ := by nlinarith
  calc x ^ θ' * (9 * C * Real.sqrt x * L ^ 4) * L ^ A
      = (x ^ θ' * Real.sqrt x) * (9 * C * (L ^ A * L ^ 4)) := by ring
    _ ≤ (x ^ θ' * Real.sqrt x) * ((9 * C / ε ^ (A + 4) + 1) * x ^ δ) :=
        mul_le_mul_of_nonneg_left key hP
    _ = (9 * C / ε ^ (A + 4) + 1) * (x ^ θ' * Real.sqrt x * x ^ δ) := by ring
    _ = (9 * C / ε ^ (A + 4) + 1) * x := by rw [← hxsplit]

#print axioms bombieriVinogradov

end RH.BoundedGaps
