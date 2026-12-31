import Vendor.Whole.Dec31.SpinningTop.EraEnd
import Vendor.Whole.Dec25.CongruentNumbers.Local

/-!
# The Euler factor at an odd power of the denominator is `1`

Tom, 2026-12-31: "prove the additive factor at the odd powers".

At an odd prime `ℓ` with `ℓ^v ∥ Q`, `v = 2k + 1` odd, `Q = ℓ^v Q'`, measure the roots `0, 1, −P/Q` of the epoch curve in units of `ℓ^{−(k+1)}`: they become `0, ℓ^{2k+2}, −ℓ P/Q'`. Over `ℚ_ℓ` the epoch curve is the change by the unit `ℓ^{k+1}` of
the Frey curve `y² = x(x − ℓ^{2k+2})(x + ℓ b)`, `b = P/Q'` a unit of `ℤ_ℓ` (`epoch_rescaled_odd`). All three roots are `0` modulo `ℓ`.

* **`economical_of_c₄`**: an integral model with `c₄ = π² ε`, `ε` a unit, is economical (every integral model isomorphic to it has `u⁻¹` integral): a smaller model would have `c₄ = π^{−2} ε`.
* That model has `c₄ = 16(A² + AB + B²) = ℓ² ε`, `ε = 16(b² + ℓ^{2k+1} b + ℓ^{4k+2})` a unit, so it is a model in OpenAI's sense (`isModel_odd`), and its reduction has `Δ ≡ c₄ ≡ 0`.
* **`epoch_ap_odd`**: so Mathlib's `localPolynomial` of the epoch curve over `ℚ_ℓ` is `1`, and `a_ℓ = 0`: additive reduction.
* **`era_end_cusps`**: with `EraEnd.lean`: at the end of an era the primes of `Q` to an odd power go from `a_ℓ = 0` (cusp) to `a_ℓ = (−1/ℓ)` (node), and those of `P − Q` to an odd power from no node to `a_ℓ = 0`.

**Triviality check.** The method is `RH.CongruentNumber.localPolynomial_cn_bad`'s, with `c₄` in place of `Δ` for the minimality, since here `Δ` has valuation `4k + 8`, at least `12` once `k ≥ 1`.

**Not here.** The prime `2`. The local root number `(−1/ℓ)` at these primes (Rohrlich) stays named in `EpochRootSign`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

open RH.FreyStitch (freyAB)
open WeierstrassCurve OAI.NumberTheory.Transcendence.Modularity.EC IsLocalRing Polynomial

section Economical

variable {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- **A model with `c₄ = π² ε` is economical**, `π` a uniformizer and `ε` a unit. -/
theorem economical_of_c₄ {M : WeierstrassCurve R} {π ε : R} (hπ : maximalIdeal R = Ideal.span {π})
    (hε : IsUnit ε) (hc : M.c₄ = π ^ 2 * ε) : Economical K M := by
  intro v N e
  set y : K := ((v.u⁻¹ : Kˣ) : K)
  have hy0 : y ≠ 0 := Units.ne_zero _
  have hN : algebraMap R K N.c₄ = y ^ 4 * (algebraMap R K π ^ 2 * algebraMap R K ε) := by
    rw [← map_c₄, ← e, variableChange_c₄, map_c₄, hc, map_mul, map_pow]
  rcases ValuationRing.isInteger_or_isInteger R y with ⟨b, hb⟩ | ⟨c, hc⟩
  · exact ⟨b, hb⟩
  · by_cases hcu : IsUnit c
    · refine ⟨(hcu.unit⁻¹ : Rˣ), ?_⟩
      rw [map_units_inv, IsUnit.unit_spec, hc, inv_inv]
    · have hcm : c ∈ maximalIdeal R := (mem_maximalIdeal _).2 hcu
      rw [hπ, Ideal.mem_span_singleton] at hcm
      obtain ⟨w, rfl⟩ := hcm
      have hπ0 : π ≠ 0 := by
        rintro rfl
        rw [Ideal.span_singleton_eq_bot.2 rfl] at hπ
        exact (IsDiscreteValuationRing.not_a_field R) hπ
      have key : N.c₄ * (π * w) ^ 4 = π ^ 2 * ε := by
        apply IsFractionRing.injective R K
        rw [map_mul, map_pow, hN, hc, map_mul, map_pow]
        field_simp
      have key2 : π ^ 2 * (N.c₄ * π ^ 2 * w ^ 4 - ε) = 0 := by linear_combination key
      have h3 : N.c₄ * π ^ 2 * w ^ 4 = ε := by
        have := (mul_eq_zero.1 key2).resolve_left (pow_ne_zero 2 hπ0)
        linear_combination this
      have hπu : ¬ IsUnit π := by
        intro hu
        have : π ∈ maximalIdeal R := by rw [hπ]; exact Ideal.mem_span_singleton_self π
        exact (mem_maximalIdeal _).1 this hu
      have : IsUnit (π * (N.c₄ * π * w ^ 4)) := by
        rw [show π * (N.c₄ * π * w ^ 4) = N.c₄ * π ^ 2 * w ^ 4 by ring, h3]; exact hε
      exact absurd (isUnit_of_mul_isUnit_left this) hπu

end Economical

section Odd

variable {p : ℕ} [hp : Fact p.Prime] {P Q : ℤ}

/-- **The rescaled model at an odd power.** With `Q = p^{2k+1} Q'` and `b Q' = P` in `ℤ_p`, the epoch curve over `ℚ_p` is the change by the unit `p^{k+1}` of the Frey curve `y² = x(x − p^{2k+2})(x + p b)`. -/
theorem epoch_rescaled_odd {k : ℕ} {Q' : ℤ} (hQe : Q = (p : ℤ) ^ (k + k + 1) * Q') (hQ' : Q' ≠ 0) {b : ℤ_[p]} (hb : b * (Q' : ℤ_[p]) = P) :
    (epochCurve ((P : ℚ) / Q)).baseChange ℚ_[p] =
      (⟨Units.mk0 ((p : ℚ_[p]) ^ (k + 1)) (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)), 0, 0, 0⟩ : VariableChange ℚ_[p]) •
        freyAB (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ ((k + 1) + (k + 1)))) (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) * b)) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hQ'0 : (Q' : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.2 hQ'
  have hbv : algebraMap ℤ_[p] ℚ_[p] b = (P : ℚ_[p]) / Q' := by
    have := congrArg (algebraMap ℤ_[p] ℚ_[p]) hb
    rw [map_mul, map_intCast, map_intCast] at this
    rw [← this]; field_simp
  have hQv : (Q : ℚ_[p]) = (p : ℚ_[p]) ^ (k + k + 1) * Q' := by rw [hQe]; push_cast; ring
  rw [epoch_baseChange, map_mul, hbv, map_pow, map_natCast]
  have hx : algebraMap ℚ ℚ_[p] ((P : ℚ) / Q) = (P : ℚ_[p]) / ((p : ℚ_[p]) ^ (k + k + 1) * Q') := by
    rw [map_div₀, map_intCast, map_intCast, hQv]
  rw [hx]
  ext <;> simp [variableChange_def, freyAB] <;> field_simp <;> ring

theorem add_unit_of_mem {x y : ℤ_[p]} (hx : IsUnit x) (hy : y ∈ maximalIdeal ℤ_[p]) : IsUnit (x + y) := by
  by_contra h
  have h1 : x + y ∈ maximalIdeal ℤ_[p] := (mem_maximalIdeal _).2 h
  have : x ∈ maximalIdeal ℤ_[p] := by simpa using Ideal.sub_mem _ h1 hy
  exact (mem_maximalIdeal _).1 this hx

theorem p_mem : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := by
  rw [PadicInt.maximalIdeal_eq_span_p]; exact Ideal.mem_span_singleton_self _

/-- **At a prime of `Q` to an odd power the Euler factor of the epoch curve is `1`**: additive reduction, `a_p = 0`. -/
theorem epoch_ap_odd (hp2 : p ≠ 2) (hc : IsCoprime P Q) (hP : P ≠ 0) (hQ : Q ≠ 0) (h1 : P + Q ≠ 0) (hd : (p : ℤ) ∣ Q)
    (hodd : Odd (qVal p Q)) :
    ((epochCurve ((P : ℚ) / Q)).baseChange ℚ_[p]).localPolynomial ℤ_[p] = 1 ∧ apAt (epochCurve ((P : ℚ) / Q)) p = 0 := by
  obtain ⟨k, hk⟩ := hodd
  set Q' := qRest p Q with hQ'def
  have hQe : Q = (p : ℤ) ^ (k + k + 1) * Q' := by
    rw [show k + k + 1 = 2 * k + 1 by ring, ← hk]; exact (Int.mul_ediv_cancel' (pow_qVal_dvd p Q)).symm
  have hPp : ¬ (p : ℤ) ∣ P := fun h => not_both hp.out hc h hd
  have hQ'p : ¬ (p : ℤ) ∣ Q' := not_dvd_qRest hp.out hQ
  have hQ'0 : Q' ≠ 0 := fun h => hQ'p (h ▸ dvd_zero _)
  obtain ⟨w, hw⟩ := (padic_isUnit hQ'p).exists_left_inv
  set b : ℤ_[p] := (P : ℤ_[p]) * w with hbd
  have hb : b * (Q' : ℤ_[p]) = P := by rw [hbd, mul_assoc, hw, mul_one]
  have hbu : IsUnit b := (padic_isUnit hPp).mul (isUnit_iff_exists_inv.2 ⟨(Q' : ℤ_[p]), hw⟩)
  set A : ℤ_[p] := (p : ℤ_[p]) ^ ((k + 1) + (k + 1))
  set B : ℤ_[p] := (p : ℤ_[p]) * b
  set M := freyAB A B
  -- `c₄ = p² ε`
  set ε : ℤ_[p] := 16 * (b ^ 2 + ((p : ℤ_[p]) ^ (2 * k + 1) * b + (p : ℤ_[p]) ^ (4 * k + 2))) with hεd
  have hc₄ : M.c₄ = (p : ℤ_[p]) ^ 2 * ε := by
    rw [RH.FreyStitch.freyAB_c₄]; simp only [A, B, hεd]; ring
  have h16 : IsUnit (16 : ℤ_[p]) := by
    have := (RH.CongruentNumber.isUnit_intCast_iff p 16).2 (by
      intro h
      have h2 : (p : ℤ) ∣ 2 ^ 4 := by simpa using h
      have := (Nat.prime_iff_prime_int.1 hp.out).dvd_of_dvd_pow h2
      have := Int.le_of_dvd (by norm_num) this
      have := hp.out.two_le
      omega)
    simpa using this
  have hε : IsUnit ε := by
    refine h16.mul (add_unit_of_mem (hbu.pow 2) (Ideal.add_mem _ ?_ ?_))
    · exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ p_mem _ (by omega))
    · exact Ideal.pow_mem_of_mem _ p_mem _ (by omega)
  have hiso : IsModel ((epochCurve ((P : ℚ) / Q)).baseChange ℚ_[p]) M := by
    refine ⟨⟨(⟨Units.mk0 ((p : ℚ_[p]) ^ (k + 1)) (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)), 0, 0, 0⟩ : VariableChange ℚ_[p])⁻¹, ?_⟩,
      economical_of_c₄ PadicInt.maximalIdeal_eq_span_p hε hc₄⟩
    rw [epoch_rescaled_odd hQe hQ'0 hb, inv_smul_smul, RH.FreyCollapse.freyAB_map]
  have hE : (epochCurve ((P : ℚ) / Q)).IsElliptic := epoch_elliptic hP hQ h1
  have hE' : ((epochCurve ((P : ℚ) / Q)).baseChange ℚ_[p]).IsElliptic := by unfold WeierstrassCurve.baseChange; infer_instance
  have hres : ∀ z : ℤ_[p], z ∈ maximalIdeal ℤ_[p] → residue ℤ_[p] z = 0 := fun z hz => (residue_eq_zero_iff z).2 hz
  have hΔ0 : (M.map (residue ℤ_[p])).Δ = 0 := by
    rw [map_Δ, RH.FreyStitch.freyAB_Δ]
    exact hres _ (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
      (Ideal.pow_mem_of_mem _ p_mem _ (by omega)))) _ two_pos))
  have hc0 : (M.map (residue ℤ_[p])).c₄ = 0 := by
    rw [map_c₄, hc₄]; exact hres _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ p_mem _ two_pos))
  have hpoly : ((epochCurve ((P : ℚ) / Q)).baseChange ℚ_[p]).localPolynomial ℤ_[p] = 1 := by
    rw [localPolynomial_eq, hiso.localPair_eq, redPair, if_neg (not_not.2 hΔ0), if_neg (not_not.2 hc0)]
    simp
  refine ⟨hpoly, ?_⟩
  rw [apAt, dif_pos hp.out]
  simp [hpoly, Polynomial.coeff_one]

end Odd

/-- **The end of an era at the odd powers**: the old cusps (primes of `Q` to an odd power, `a_ℓ = 0`) become nodes `(−1/ℓ)`, and the primes of `P − Q` to an odd power, with no node before, become cusps (`a_ℓ = 0`). -/
theorem era_end_cusps {P Q : ℤ} (hc : IsCoprime P Q) (hQ : 0 < Q) (hQP : Q < P) (hP2 : P < 2 * Q)
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) :
    ((ℓ : ℤ) ∣ Q → Odd (qVal ℓ Q) → apAt (epochCurve ((P : ℚ) / Q)) ℓ = 0 ∧ apAt (epochCurve ((Q : ℚ) / ((P - Q : ℤ) : ℚ))) ℓ = jacobiSym (-1) ℓ) ∧
      ((ℓ : ℤ) ∣ P - Q → Odd (qVal ℓ (P - Q)) → ¬ (ℓ : ℤ) ∣ Q * P * (P + Q) ∧ apAt (epochCurve ((Q : ℚ) / ((P - Q : ℤ) : ℚ))) ℓ = 0) := by
  have hP : P ≠ 0 := by omega
  have h1 : P + Q ≠ 0 := by omega
  have hR : P - Q ≠ 0 := by omega
  have hc' : IsCoprime Q (P - Q) := by rw [show P - Q = P + Q * (-1) by ring]; exact hc.symm.add_mul_left_right (-1)
  have h1' : Q + (P - Q) ≠ 0 := by omega
  obtain ⟨-, -, -, hQd, hRd⟩ := era_end_moves_holes hc hQ hQP hP2 hℓ2
  exact ⟨fun hd hodd => ⟨(epoch_ap_odd hℓ2 hc hP hQ.ne' h1 hd hodd).2, (hQd hd).1⟩,
    fun hd hodd => ⟨(hRd hd).1, (epoch_ap_odd hℓ2 hc' hQ.ne' hR h1' hd hodd).2⟩⟩

end RH.SpinningTop
