import Vendor.Whole.Dec31.SpinningTop.LocalSigns

/-!
# `w_p = −a_p` at the primes of `Q` that divide it an even number of times: the rescaled model

Tom, 2026-12-31: "Primes of Q: Prove a_p at the even-exponent primes of Q via the rescaled model".

At an odd prime `p` with `p^v ∥ Q`, `v = 2k` even, `Q = p^v Q'`, the epoch curve `y² = x(x − 1)(x + P/Q)` is not integral at `p`. Measured in units of `p^{−k}` its roots `0, 1, −P/Q` become `0, p^v, −P/Q'`, so over `ℚ_p` it is a change of
variables of the Frey curve `y² = x(x − p^v)(x + P/Q')`, integral, with `p^v ≡ 0` and `P/Q'` a unit: a node, whose sign is that of `P Q'`.

* **`frey_localPolynomial_smul`**: Mathlib's `localPolynomial` of any change of variables `C • E_{a,b}` of a Frey curve with a node is that of `E_{a,b}`: `1 − X` split, `1 + X` non-split (`RH.FreyCollapse.frey_localPolynomial`, with
  Mathlib's minimal model of `C • E_{a,b}` written as a change of variables of `E_{a,b}`).
* **`epoch_rescaled`**: the epoch curve over `ℚ_p` is `C • E_{p^v, P/Q'}`, `C` the change of the unit by `p^k`.
* **`epoch_ap_even`**: so the Euler factor's `a_p` of the epoch curve is `(P Q'/p)` there. The local sign `−((P Q/p^v)/p)` of `qSign` is `−a_p`.
* **`EpochRootSignNodes`**, **`epochRootSignNodes_iff`**: `EpochRootSign` is equivalent to the form in which every odd node, at the primes of `P`, of `P + Q`, and of `Q` to an even power, contributes literally `−a_p`, `a_p` the Euler factor's
  of the epoch curve; what remains of the odd primes is `(−1/p)` at the primes of `Q` to an odd power, where the reduction is additive.

**What stays named.** The factorisation of the root number (Deligne), `w_p = −a_p` at a node (Atkin–Lehner–Li), `w_p = (−1/p)` at an additive prime of this kind (Rohrlich), and the factor at `2`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

section Rescaled

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing Polynomial WeierstrassCurve RH.FreyCollapse

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

local notation "𝓋" => IsDedekindDomain.HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)

open Classical in
/-- **The local polynomial of any change of variables of a Frey curve with a node.** `RH.FreyCollapse.frey_localPolynomial` for a curve `W₀ = C • E_{a,b}`: the same proof, with Mathlib's minimal model of `W₀` written as a
change of variables of `E_{a,b}`. -/
theorem frey_localPolynomial_smul (a b : R) (hab : ¬(algebraMap R (ResidueField R) a = 0 ∧ algebraMap R (ResidueField R) b = 0))
    (h : algebraMap R (ResidueField R) a * algebraMap R (ResidueField R) b * (algebraMap R (ResidueField R) a + algebraMap R (ResidueField R) b) = 0)
    (hk : ringChar (ResidueField R) ≠ 2) (hΔ : a * b * (a + b) ≠ 0) (C : VariableChange K) (W₀ : WeierstrassCurve K)
    (hW : W₀ = C • RH.FreyStitch.freyAB (algebraMap R K a) (algebraMap R K b)) :
    W₀.localPolynomial R =
      if IsSquare (freyC (algebraMap R (ResidueField R) a) (algebraMap R (ResidueField R) b)) then (1 - X : ℤ[X]) else 1 + X := by
  set W := RH.FreyStitch.freyAB (algebraMap R K a) (algebraMap R K b) with hWdef
  have := frey_isIntegral (K := K) a b
  have hc := frey_val_c₄ (K := K) a b hab h hk
  have hΔv := frey_val_Δ (K := K) a b hab h
  set C₀ := (W₀.exists_isMinimal R).choose * C with hC₀
  have hminEq : W₀.minimal R = C₀ • W := by rw [WeierstrassCurve.minimal, hC₀, mul_smul, ← hW]
  have hmin' : IsMinimal R (C₀ • W) := by rw [← hminEq]; infer_instance
  have hint' : IsIntegral R (C₀ • W) := inferInstance
  have hu1 : 𝓋 (↑C₀.u⁻¹ : K) ≤ 1 := val_u_le_one R W hc C₀ hint'
  have hWΔ : W.Δ ≠ 0 := by
    rw [hWdef, ← freyAB_map, map_Δ, RH.FreyStitch.freyAB_Δ]
    have : (16 * (a * b * (a + b)) ^ 2 : R) ≠ 0 := by
      refine mul_ne_zero ?_ (pow_ne_zero 2 hΔ)
      intro h16
      apply Ring.two_ne_zero hk
      have : algebraMap R (ResidueField R) 16 = 0 := by rw [h16, map_zero]
      rw [map_ofNat, show (16 : ResidueField R) = 2 ^ 4 by norm_num] at this
      exact pow_eq_zero_iff (n := 4) (by norm_num) |>.mp this
    exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr this
  have hvΔ : 𝓋 W.Δ ≠ 0 := (Valuation.ne_zero_iff _).mpr hWΔ
  -- `|u₀| = 1`: test the minimality of `C₀ • W` at `C₀⁻¹`
  have hu : 𝓋 (↑C₀.u⁻¹ : K) = 1 := by
    have hP : IsIntegral R (C₀⁻¹ • C₀ • W) := by rw [inv_smul_smul]; infer_instance
    have hle := hmin'.val_Δ_maximal.2 hP (by
      beta_reduce
      rw [one_smul, inv_smul_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral R (C₀ • W),
        valuation_Δ_aux_eq_of_isIntegral R W, variableChange_Δ, map_mul, map_pow]
      exact mul_le_of_le_one_left' (pow_le_one' hu1 12))
    beta_reduce at hle
    rw [one_smul, inv_smul_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral R (C₀ • W),
      valuation_Δ_aux_eq_of_isIntegral R W, variableChange_Δ, map_mul, map_pow] at hle
    have h12 : 1 ≤ 𝓋 (↑C₀.u⁻¹ : K) ^ 12 := by
      by_contra hlt
      push Not at hlt
      have := mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr hvΔ)
      rw [one_mul] at this
      exact absurd hle (not_le.mpr this)
    exact le_antisymm hu1 ((one_le_pow_iff (by norm_num)).mp h12)
  have hc' : 𝓋 (C₀ • W).c₄ = 1 := by rw [variableChange_c₄, map_mul, map_pow, hu, hc]; simp
  have hΔ' : 𝓋 (C₀ • W).Δ < 1 := by rw [variableChange_Δ, map_mul, map_pow, hu, one_pow, one_mul]; exact hΔv
  have hmult' : HasMultiplicativeReduction R (C₀ • W) :=
    { toIsMinimal := hmin', badReduction := hΔ', multiplicativeReduction := hc' }
  have hngood : ¬ HasGoodReduction R (C₀ • W) := hmult'.not_hasGoodReduction
  -- the split test for the minimal model: `−c₄c₆` changes by `u⁻¹⁰`, a unit square
  obtain ⟨w, hw⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hu1
  have hwres : algebraMap R (ResidueField R) w ≠ 0 :=
    (val_algebraMap_eq_one_iff (K := K) R w).mp (by rw [hw, hu])
  have hWc₄ : W.c₄ = algebraMap R K (RH.FreyStitch.freyAB a b).c₄ := by rw [hWdef, ← freyAB_map, map_c₄]
  have hWc₆ : W.c₆ = algebraMap R K (RH.FreyStitch.freyAB a b).c₆ := by rw [hWdef, ← freyAB_map, map_c₆]
  have hI' : (integralModel R (C₀ • W)).c₄ * (integralModel R (C₀ • W)).c₆ =
      w ^ 10 * ((RH.FreyStitch.freyAB a b).c₄ * (RH.FreyStitch.freyAB a b).c₆) := by
    apply IsFractionRing.injective R K
    rw [map_mul, integralModel_c₄_eq, integralModel_c₆_eq, variableChange_c₄, variableChange_c₆, map_mul,
      map_pow, map_mul, hw, hWc₄, hWc₆]
    ring
  have hc₄res : ((integralModel R (C₀ • W)).map (algebraMap R (ResidueField R))).c₄ ≠ 0 := by
    rw [map_c₄]
    apply (val_algebraMap_eq_one_iff (K := K) R _).mp
    rw [integralModel_c₄_eq]
    exact hc'
  have hsplit' : HasSplitMultiplicativeReduction R (C₀ • W) ↔
      IsSquare (freyC (algebraMap R (ResidueField R) a) (algebraMap R (ResidueField R) b)) := by
    have key : Splits ((tangentPoly (integralModel R (C₀ • W))).map (algebraMap R (ResidueField R))) ↔
        IsSquare (freyC (algebraMap R (ResidueField R) a) (algebraMap R (ResidueField R) b)) := by
      rw [tangentPoly_map, splits_tangentPoly_iff hk _ hc₄res, map_c₄, map_c₆, ← map_mul, hI', map_mul,
        map_pow, map_mul, ← map_c₄, ← map_c₆, freyAB_map,
        show ∀ x y : ResidueField R, -(x ^ 10 * y) = (x ^ 5) ^ 2 * -y from fun x y => by ring,
        isSquare_mul_sq_iff (pow_ne_zero 5 hwres)]
      exact (splits_tangentPoly_iff hk _ (freyAB_c₄_ne_zero hab h hk)).symm.trans (frey_splits_iff hab h hk)
    rw [hasSplitMultiplicativeReduction_iff]
    exact ⟨fun ⟨_, hs⟩ => key.mp hs, fun hsq => ⟨hmult', key.mpr hsq⟩⟩
  have hngood' : ¬ HasGoodReduction R (W₀.minimal R) := by rw [hminEq]; exact hngood
  have hmult'' : HasMultiplicativeReduction R (W₀.minimal R) := by rw [hminEq]; exact hmult'
  have hsplit'' : HasSplitMultiplicativeReduction R (W₀.minimal R) ↔
      IsSquare (freyC (algebraMap R (ResidueField R) a) (algebraMap R (ResidueField R) b)) := by rw [hminEq]; exact hsplit'
  simp only [localPolynomial]
  rw [if_neg hngood']
  by_cases hsq : IsSquare (freyC (algebraMap R (ResidueField R) a) (algebraMap R (ResidueField R) b))
  · rw [if_pos (hsplit''.mpr hsq), if_pos hsq]
  · rw [if_neg (mt hsplit''.mp hsq), if_pos hmult'', if_neg hsq]


end Rescaled

open RH.FreyStitch (freyAB)
open Polynomial IsLocalRing WeierstrassCurve
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW

/-! ## The epoch curve at a prime of `Q` to an even power -/

section Even

variable {p : ℕ} [hp : Fact p.Prime] {P Q : ℤ}

theorem qVal_pos (hQ : Q ≠ 0) (hd : (p : ℤ) ∣ Q) : 0 < qVal p Q :=
  Nat.Prime.factorization_pos_of_dvd hp.out (Int.natAbs_ne_zero.2 hQ) (Int.natCast_dvd.1 hd)

theorem padic_isUnit {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) : IsUnit (n : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  exact le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => hn ((PadicInt.norm_int_lt_one_iff_dvd n).1 h))

/-- **The rescaled model.** With `Q = p^{2k} Q'` and `b Q' = P` in `ℤ_p`, the epoch curve over `ℚ_p` is the change by the unit `p^k` of the Frey curve `y² = x(x − p^{2k})(x + b)`. -/
theorem epoch_rescaled {k : ℕ} {Q' : ℤ} (hQe : Q = (p : ℤ) ^ (k + k) * Q') (hQ' : Q' ≠ 0) {b : ℤ_[p]} (hb : b * (Q' : ℤ_[p]) = P) :
    (epochCurve ((P : ℚ) / Q)).baseChange ℚ_[p] =
      (⟨Units.mk0 ((p : ℚ_[p]) ^ k) (pow_ne_zero k (Nat.cast_ne_zero.2 hp.out.ne_zero)), 0, 0, 0⟩ : VariableChange ℚ_[p]) •
        freyAB (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ (k + k))) (algebraMap ℤ_[p] ℚ_[p] b) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hQ'0 : (Q' : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.2 hQ'
  have hbv : algebraMap ℤ_[p] ℚ_[p] b = (P : ℚ_[p]) / Q' := by
    have := congrArg (algebraMap ℤ_[p] ℚ_[p]) hb
    rw [map_mul, map_intCast, map_intCast] at this
    rw [← this]; field_simp
  have hQv : (Q : ℚ_[p]) = (p : ℚ_[p]) ^ (k + k) * Q' := by rw [hQe]; push_cast; ring
  rw [epoch_baseChange, hbv, map_pow, map_natCast]
  have hx : algebraMap ℚ ℚ_[p] ((P : ℚ) / Q) = (P : ℚ_[p]) / ((p : ℚ_[p]) ^ (k + k) * Q') := by
    rw [map_div₀, map_intCast, map_intCast, hQv]
  rw [hx]
  ext <;> simp [variableChange_def, freyAB] <;> field_simp <;> ring

/-- **At a prime of `Q` to an even power the epoch curve has a node**, and the Euler factor's `a_p` is `(P Q'/p)`, `Q' = Q/p^v`. -/
theorem epoch_ap_even (hp2 : p ≠ 2) (hc : IsCoprime P Q) (hP : P ≠ 0) (hQ : Q ≠ 0) (h1 : P + Q ≠ 0) (hd : (p : ℤ) ∣ Q)
    (hev : Even (qVal p Q)) : apAt (epochCurve ((P : ℚ) / Q)) p = jacobiSym (P * qRest p Q) p := by
  obtain ⟨k, hk⟩ := hev
  set Q' := qRest p Q with hQ'def
  have hQe : Q = (p : ℤ) ^ (k + k) * Q' := by rw [← hk]; exact (Int.mul_ediv_cancel' (pow_qVal_dvd p Q)).symm
  have hPp : ¬ (p : ℤ) ∣ P := fun h => not_both hp.out hc h hd
  have hQ'p : ¬ (p : ℤ) ∣ Q' := not_dvd_qRest hp.out hQ
  have hQ'0 : Q' ≠ 0 := fun h => hQ'p (h ▸ dvd_zero _)
  have hk1 : 0 < k := by have := qVal_pos (p := p) hQ hd; omega
  set e := PadicInt.residueField (p := p)
  set ρ := algebraMap ℤ_[p] (ResidueField ℤ_[p])
  set f : ℤ_[p] →+* ZMod p := e.toRingHom.comp ρ with hf
  have hfn : ∀ n : ℤ, f (n : ℤ_[p]) = (n : ZMod p) := fun n => by simp only [map_intCast]
  obtain ⟨w, hw⟩ := (padic_isUnit hQ'p).exists_left_inv
  obtain ⟨b, hb⟩ : ∃ b : ℤ_[p], b * (Q' : ℤ_[p]) = P := ⟨(P : ℤ_[p]) * w, by rw [mul_assoc, hw, mul_one]⟩
  set a : ℤ_[p] := (p : ℤ_[p]) ^ (k + k) with ha
  have hQ'z : (Q' : ZMod p) ≠ 0 := fun h => hQ'p ((ZMod.intCast_zmod_eq_zero_iff_dvd Q' p).1 h)
  have hPz : (P : ZMod p) ≠ 0 := fun h => hPp ((ZMod.intCast_zmod_eq_zero_iff_dvd P p).1 h)
  have hfb : f b * (Q' : ZMod p) = (P : ZMod p) := by rw [← hfn, ← hfn, ← map_mul, hb]
  have hρa : ρ a = 0 := by
    apply e.injective
    have : f a = 0 := by rw [ha, map_pow, show (p : ℤ_[p]) = ((p : ℤ) : ℤ_[p]) by push_cast; rfl, hfn]; simp; omega
    rw [map_zero]; exact this
  have hρb : ρ b ≠ 0 := fun h => hPz (by rw [← hfb]; simp [f, h])
  have hk2 : ringChar (ResidueField ℤ_[p]) ≠ 2 := by
    apply RH.FreyCollapse.ringChar_ne_two_of
    intro h2
    apply Ring.two_ne_zero (RH.FreyCollapse.ringChar_zmod_ne_two hp2)
    have := congrArg e h2
    rwa [map_ofNat, map_zero] at this
  have hab : ¬(ρ a = 0 ∧ ρ b = 0) := fun h => hρb h.2
  have h0 : ρ a * ρ b * (ρ a + ρ b) = 0 := by rw [hρa]; ring
  have ha0 : a ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have hb0 : b ≠ 0 := fun h => hP (by have := hb; rw [h, zero_mul] at this; exact_mod_cast this.symm)
  have hab0 : a + b ≠ 0 := fun h => h1 (by
    have : (a + b) * Q' = (Q + P : ℤ) := by rw [add_mul, hb, ha, hQe]; push_cast; ring
    rw [h, zero_mul] at this
    have := (Int.cast_eq_zero (α := ℤ_[p])).1 this.symm
    linarith)
  have hΔ : a * b * (a + b) ≠ 0 := mul_ne_zero (mul_ne_zero ha0 hb0) hab0
  have hpoly := frey_localPolynomial_smul (K := ℚ_[p]) a b hab h0 hk2 hΔ _ _ (epoch_rescaled hQe hQ'0 hb)
  have hfc : RH.FreyCollapse.freyC (ρ a) (ρ b) = ρ b := by simp [RH.FreyCollapse.freyC, hρa]
  have hPQ' : (((P * Q' : ℤ)) : ZMod p) ≠ 0 := by push_cast; exact mul_ne_zero hPz hQ'z
  have hsq : IsSquare (RH.FreyCollapse.freyC (ρ a) (ρ b)) ↔ legendreSym p (P * Q') = 1 := by
    rw [hfc, legendreSym.eq_one_iff p hPQ', ← RH.FreyCollapse.isSquare_map_equiv e]
    have e1 : e (ρ b) = ((P * Q' : ℤ) : ZMod p) * ((Q' : ZMod p)⁻¹) ^ 2 := by
      have : e (ρ b) = f b := rfl
      rw [this, show f b = (P : ZMod p) * (Q' : ZMod p)⁻¹ by rw [← hfb]; field_simp]
      push_cast; field_simp
    rw [e1, mul_comm, RH.FreyCollapse.isSquare_mul_sq_iff (inv_ne_zero hQ'z)]
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  rcases legendreSym.eq_one_or_neg_one p hPQ' with hl | hl
  · rw [hl]; exact apAt_eq (by rw [hpoly, if_pos (hsq.2 hl)]; simp)
  · rw [hl]; exact apAt_eq (by rw [hpoly, if_neg (fun hs => by have := hsq.1 hs; omega)]; simp)

end Even

/-! ## The named statement with every odd node read off the Euler factor -/

/-- **`EpochRootSign` with `w_p = −a_p` at every odd node**: at the primes of `P`, of `P + Q`, and of `Q` to an even power; `(−1/p)` at the primes of `Q` to an odd power, where the reduction is additive. -/
def EpochRootSignNodes : Prop :=
  ∀ P Q : ℤ, IsCoprime P Q → ∀ (hQ : 0 < Q) (hP : P ≠ 0) (h1 : P + Q ≠ 0),
    haveI := epoch_elliptic hP hQ.ne' h1
    ∀ Λ : ℂ → ℂ, IsCompletion (epochCurve ((P : ℚ) / Q)) (RH.DensityFunctional.curveL (epochCurve ((P : ℚ) / Q))) Λ →
      ∀ w : ℂ, (∀ s, Λ (2 - s) = w * Λ s) →
        w = ((-(w₂E P Q) * ((∏ p ∈ oddPrimes P.natAbs, -apAt (epochCurve ((P : ℚ) / Q)) p) *
          (∏ p ∈ oddPrimes (P + Q).natAbs, -apAt (epochCurve ((P : ℚ) / Q)) p) *
            ∏ p ∈ oddPrimes Q.natAbs, (if Odd (qVal p Q) then jacobiSym (-1) p else -apAt (epochCurve ((P : ℚ) / Q)) p)) : ℤ) : ℂ)

theorem qProd_eq_ap {P Q : ℤ} (hc : IsCoprime P Q) (hP : P ≠ 0) (hQ : Q ≠ 0) (h1 : P + Q ≠ 0) :
    ∏ p ∈ oddPrimes Q.natAbs, qSign p P Q =
      ∏ p ∈ oddPrimes Q.natAbs, (if Odd (qVal p Q) then jacobiSym (-1) p else -apAt (epochCurve ((P : ℚ) / Q)) p) := by
  refine Finset.prod_congr rfl fun p hp => ?_
  obtain ⟨hp, hd, -, hp2⟩ := mem_oddPrimes.1 hp
  have := Fact.mk hp
  unfold qSign
  split_ifs with ho
  · rfl
  · rw [epoch_ap_even hp2 hc hP hQ h1 (Int.natCast_dvd.2 hd) (Nat.not_odd_iff_even.1 ho)]

/-- **The two forms agree.** -/
theorem epochRootSignNodes_iff : EpochRootSignNodes ↔ EpochRootSign := by
  rw [← epochRootSignAp_iff]
  unfold EpochRootSignNodes EpochRootSignAp
  refine forall₂_congr fun P Q => forall_congr' fun hc => forall_congr' fun hQ => forall_congr' fun hP => forall_congr' fun h1 => ?_
  rw [qProd_eq_ap hc hP hQ.ne' h1]

end RH.SpinningTop
