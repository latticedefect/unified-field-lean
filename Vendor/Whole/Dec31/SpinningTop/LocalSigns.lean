import Vendor.Whole.Dec31.SpinningTop.TwinEpochs

/-!
# `w_p = −a_p` at the nodes: the `a_p` is the Euler factor's, proved; what stays named is the factorisation

Tom, 2026-12-31: "Prove the local signs: Push EpochRootSign toward Lean, starting with w_p = −a_p at nodes".

The `L`-function of the tree's curves is OpenAI's `IsLFunction`: an Euler product whose factor at `p` is Mathlib's `localPolynomial` of the curve over `ℚ_p` (`OAI.NumberTheory.RankCircuits.HW.localFactor`). At a node that polynomial is
`1 − a_p X`, with `a_p = +1` split and `−1` non-split. `apAt E p` is that `a_p`, read off the polynomial.

**Proved.**
* **`frey_ap`**: at an odd prime of `AB(A + B)`, for coprime `A, B`, the Euler factor's `a_p` of `y² = x(x − A)(x + B)` is the node's sign `(nodeC/p)`, Frobenius's sign (`RH.FreyCollapse.frey_padic`).
* **`epoch_ap`**: for the tree's epoch curve `y² = x(x − 1)(x + P/Q)`, at an odd prime `p ∤ Q`: `a_p = (−1/p)` if `p ∣ P`, `a_p = +1` if `p ∣ P + Q`. Over `ℤ_p` the epoch curve is the Frey curve of `1 + P/Q` (`integer_epoch_curve`) with `P/Q` a `p`-adic
  integer, and Mathlib's minimal model is handled by `RH.FreyCollapse.frey_localPolynomial`.
* **`freyRootSignAp_iff`**, **`epochRootSignAp_iff`**: the named statements `FreyRootSign` and `EpochRootSign` are equivalent to `FreyRootSignAp` and `EpochRootSignAp`, in which the term at every node is literally `−a_p`, with `a_p` the
  coefficient of the Euler factor of the `L`-function whose sign is the rank parity.

**What stays named.** That the sign of the functional equation is `w_∞ · w₂ · ∏_{nodes} (−a_p) · ∏_{additive} (−1/p)`: Deligne's factorisation of the root number into local constants, and the values of those constants (Rohrlich). At a node the
value `w_p = −a_p` is the Atkin–Lehner–Li theorem `a_p = −λ_p` for the newform (`w_p = λ_p`, the eigenvalue of the Atkin–Lehner involution at `p`). The geometric half of it is in the tree in P2M's modular curves,
`ModularCurve.heckeDivBar_self_add_atkinLehner_smul` (on `X₀(Nq)`, `T_q + W_q` is the pull-back of the push-forward through the degeneracy maps); a bridge from P2M's modular curves to OpenAI's newform `E.form` and its Fricke
sign is not in the tree.

**Not here.** The terms at the primes of `Q` (additive where `p` divides `Q` an odd number of times, a node again where an even number, which needs the local polynomial of a non-minimal model), and at `2`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

open RH.FreyStitch (freyAB)
open Polynomial IsLocalRing WeierstrassCurve
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW

/-- The coefficient `a_p` of the Euler factor at `p` of a curve over `ℚ`: minus the coefficient of `X` in Mathlib's `localPolynomial` over `ℚ_p`, the polynomial of OpenAI's `localFactor`. -/
def apAt (E : WeierstrassCurve ℚ) (p : ℕ) : ℤ :=
  if hp : p.Prime then haveI : Fact p.Prime := ⟨hp⟩; -(((E.baseChange ℚ_[p]).localPolynomial ℤ_[p]).coeff 1) else 0

theorem apAt_eq {E : WeierstrassCurve ℚ} {p : ℕ} [hp : Fact p.Prime] {e : ℤ}
    (h : (E.baseChange ℚ_[p]).localPolynomial ℤ_[p] = 1 - C e * X) : apAt E p = e := by
  rw [apAt, dif_pos hp.out]
  simp [h, Polynomial.coeff_one]

/-! ## 1. The Frey curve of a coprime sum -/

theorem frey_baseChange (A B : ℤ) (p : ℕ) [Fact p.Prime] : (freyAB (A : ℚ) (B : ℚ)).baseChange ℚ_[p] = freyAB (A : ℚ_[p]) (B : ℚ_[p]) := by
  rw [WeierstrassCurve.baseChange, RH.FreyCollapse.freyAB_map]; simp

/-- **At the odd nodes of the Frey curve of a coprime sum the Euler factor's `a_p` is the node's sign.** -/
theorem frey_ap {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {A B : ℤ} (hAB : IsCoprime A B) (hdvd : (p : ℤ) ∣ A * B * (A + B))
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : A + B ≠ 0) : apAt (freyAB (A : ℚ) (B : ℚ)) p = jacobiSym (nodeC p A B) p := by
  rw [apAt_eq (by rw [frey_baseChange]; exact (RH.FreyCollapse.frey_padic hp2 hAB hdvd hA hB hC).2.2), node_frob]

theorem nodeSign_eq_ap {A B : ℤ} (hAB : IsCoprime A B) (h : A * B * (A + B) ≠ 0) :
    nodeSign A B = ∏ p ∈ oddPrimes (A * B * (A + B)).natAbs, -apAt (freyAB (A : ℚ) (B : ℚ)) p := by
  unfold nodeSign
  refine Finset.prod_congr rfl fun p hp => ?_
  obtain ⟨hp, hd, -, hp2⟩ := mem_oddPrimes.1 hp
  have := Fact.mk hp
  have hA : A ≠ 0 := fun e => h (by rw [e]; ring)
  have hB : B ≠ 0 := fun e => h (by rw [e]; ring)
  have hC : A + B ≠ 0 := fun e => h (by rw [e]; ring)
  rw [frey_ap hp2 hAB (Int.natCast_dvd.2 hd) hA hB hC]

/-- **`FreyRootSign` with `w_p = −a_p` at the nodes**, `a_p` the Euler factor's. -/
def FreyRootSignAp : Prop :=
  ∀ A B : ℤ, IsCoprime A B → ∀ h : A * B * (A + B) ≠ 0,
    haveI := freyQ_elliptic h
    ∀ Λ : ℂ → ℂ, IsCompletion (freyAB (A : ℚ) (B : ℚ)) (RH.DensityFunctional.curveL (freyAB (A : ℚ) (B : ℚ))) Λ →
      ∀ w : ℂ, (∀ s, Λ (2 - s) = w * Λ s) →
        w = ((-(w₂ A B) * ∏ p ∈ oddPrimes (A * B * (A + B)).natAbs, -apAt (freyAB (A : ℚ) (B : ℚ)) p : ℤ) : ℂ)

/-- **The two forms agree**: the Legendre symbols of `FreyRootSign` are the Euler factors' `a_p`. -/
theorem freyRootSignAp_iff : FreyRootSignAp ↔ FreyRootSign := by
  unfold FreyRootSignAp FreyRootSign
  refine forall₂_congr fun A B => forall_congr' fun hAB => forall_congr' fun h => ?_
  rw [nodeSign_eq_ap hAB h]

/-! ## 2. The tree's epoch curve -/

theorem epoch_baseChange (x : ℚ) (p : ℕ) [Fact p.Prime] : (epochCurve x).baseChange ℚ_[p] = freyAB 1 (algebraMap ℚ ℚ_[p] x) := by
  rw [integer_epoch_curve, WeierstrassCurve.baseChange, RH.FreyCollapse.freyAB_map, map_one]

/-- **At the odd nodes of the epoch curve the Euler factor's `a_p` is `(−1/p)` at the primes of `P` and `+1` at the primes of `P + Q`.** -/
theorem epoch_ap {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {P Q : ℤ} (hc : IsCoprime P Q) (hP : P ≠ 0) (h1 : P + Q ≠ 0)
    (hQp : ¬ (p : ℤ) ∣ Q) :
    ((p : ℤ) ∣ P → apAt (epochCurve ((P : ℚ) / Q)) p = jacobiSym (-1) p) ∧ ((p : ℤ) ∣ P + Q → apAt (epochCurve ((P : ℚ) / Q)) p = 1) := by
  set e := PadicInt.residueField (p := p)
  set ρ := algebraMap ℤ_[p] (ResidueField ℤ_[p])
  set f : ℤ_[p] →+* ZMod p := e.toRingHom.comp ρ with hf
  have hfn : ∀ n : ℤ, f (n : ℤ_[p]) = (n : ZMod p) := fun n => by simp only [map_intCast]
  have hQ0 : Q ≠ 0 := fun h => hQp (h ▸ dvd_zero _)
  have hQu : IsUnit (Q : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => hQp ((PadicInt.norm_int_lt_one_iff_dvd Q).1 h))
  obtain ⟨v, hv⟩ := hQu.exists_left_inv
  obtain ⟨b, hbQ⟩ : ∃ b : ℤ_[p], b * (Q : ℤ_[p]) = P := ⟨(P : ℤ_[p]) * v, by rw [mul_assoc, hv, mul_one]⟩
  have hQz : (Q : ZMod p) ≠ 0 := fun h => hQp ((ZMod.intCast_zmod_eq_zero_iff_dvd Q p).1 h)
  have hfb : f b * (Q : ZMod p) = (P : ZMod p) := by rw [← hfn, ← hfn, ← map_mul, hbQ]
  -- the curve over `ℚ_p` is the Frey curve of `1 + b`
  have hcurve : (epochCurve ((P : ℚ) / Q)).baseChange ℚ_[p] = freyAB (algebraMap ℤ_[p] ℚ_[p] 1) (algebraMap ℤ_[p] ℚ_[p] b) := by
    rw [epoch_baseChange, map_one]
    congr 1
    have hQq : (Q : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.2 hQ0
    have := congrArg (algebraMap ℤ_[p] ℚ_[p]) hbQ
    rw [map_mul, map_intCast, map_intCast] at this
    rw [map_div₀, map_intCast, map_intCast, ← this]
    field_simp
  have hk : ringChar (ResidueField ℤ_[p]) ≠ 2 := by
    apply RH.FreyCollapse.ringChar_ne_two_of
    intro h2
    apply Ring.two_ne_zero (RH.FreyCollapse.ringChar_zmod_ne_two hp2)
    have := congrArg e h2
    rwa [map_ofNat, map_zero] at this
  have hab : ¬(ρ 1 = 0 ∧ ρ b = 0) := fun h => one_ne_zero (α := ResidueField ℤ_[p]) (by rw [← map_one ρ]; exact h.1)
  have hb0 : b ≠ 0 := fun h => hP (by have := hbQ; rw [h, zero_mul] at this; exact_mod_cast this.symm)
  have hb1 : (1 : ℤ_[p]) + b ≠ 0 := fun h => h1 (by
    have : ((1 : ℤ_[p]) + b) * Q = (Q + P : ℤ) := by rw [add_mul, one_mul, hbQ]; push_cast; ring
    rw [h, zero_mul] at this
    have := (Int.cast_eq_zero (α := ℤ_[p])).1 this.symm
    linarith)
  have hΔ : (1 : ℤ_[p]) * b * (1 + b) ≠ 0 := mul_ne_zero (by simpa using hb0) hb1
  have hneg1 : (((-1 : ℤ) : ZMod p)) ≠ 0 := by push_cast; exact neg_ne_zero.2 one_ne_zero
  constructor
  · intro hd
    have hPz : (P : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd P p).2 hd
    have hρb : ρ b = 0 := by
      have : f b = 0 := by rw [hPz] at hfb; exact (mul_eq_zero.1 hfb).resolve_right hQz
      exact e.injective (by rw [map_zero]; exact this)
    have h0 : ρ 1 * ρ b * (ρ 1 + ρ b) = 0 := by rw [hρb]; ring
    have hpoly := RH.FreyCollapse.frey_localPolynomial (K := ℚ_[p]) 1 b hab h0 hk hΔ
    rw [← hcurve] at hpoly
    have hfc : RH.FreyCollapse.freyC (ρ 1) (ρ b) = -1 := by simp [RH.FreyCollapse.freyC, hρb]
    have hsq : IsSquare (RH.FreyCollapse.freyC (ρ 1) (ρ b)) ↔ legendreSym p (-1) = 1 := by
      rw [hfc, legendreSym.eq_one_iff p hneg1, ← RH.FreyCollapse.isSquare_map_equiv e, map_neg, map_one]; push_cast; rfl
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    rcases legendreSym.eq_one_or_neg_one p hneg1 with hl | hl
    · rw [hl]; exact apAt_eq (by rw [hpoly, if_pos (hsq.2 hl)]; simp)
    · rw [hl]; exact apAt_eq (by rw [hpoly, if_neg (fun hs => by have := hsq.1 hs; omega)]; simp)
  · intro hd
    have hPz : (P : ZMod p) ≠ 0 := fun h => hQp (by
      have hP' := (ZMod.intCast_zmod_eq_zero_iff_dvd P p).1 h
      have : (p : ℤ) ∣ (P + Q) - P := dvd_sub hd hP'
      simpa using this)
    have hρb : ρ b ≠ 0 := fun h => hPz (by rw [← hfb]; simp [f, h])
    have hsum : ρ 1 + ρ b = 0 := by
      apply e.injective
      rw [map_zero, map_add, map_one, map_one]
      have : (1 + f b) * (Q : ZMod p) = ((P + Q : ℤ) : ZMod p) := by rw [add_mul, one_mul, hfb]; push_cast; ring
      rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd] at this
      exact (mul_eq_zero.1 this).resolve_right hQz
    have h0 : ρ 1 * ρ b * (ρ 1 + ρ b) = 0 := by rw [hsum]; ring
    have hpoly := RH.FreyCollapse.frey_localPolynomial (K := ℚ_[p]) 1 b hab h0 hk hΔ
    rw [← hcurve] at hpoly
    have hfc : RH.FreyCollapse.freyC (ρ 1) (ρ b) = 1 := by simp [RH.FreyCollapse.freyC, hρb]
    exact apAt_eq (by rw [hpoly, if_pos (by rw [hfc]; exact ⟨1, by ring⟩)]; simp)

/-- **`EpochRootSign` with `w_p = −a_p` at the nodes**, `a_p` the Euler factor's of the epoch curve itself. -/
def EpochRootSignAp : Prop :=
  ∀ P Q : ℤ, IsCoprime P Q → ∀ (hQ : 0 < Q) (hP : P ≠ 0) (h1 : P + Q ≠ 0),
    haveI := epoch_elliptic hP hQ.ne' h1
    ∀ Λ : ℂ → ℂ, IsCompletion (epochCurve ((P : ℚ) / Q)) (RH.DensityFunctional.curveL (epochCurve ((P : ℚ) / Q))) Λ →
      ∀ w : ℂ, (∀ s, Λ (2 - s) = w * Λ s) →
        w = ((-(w₂E P Q) * ((∏ p ∈ oddPrimes P.natAbs, -apAt (epochCurve ((P : ℚ) / Q)) p) *
          (∏ p ∈ oddPrimes (P + Q).natAbs, -apAt (epochCurve ((P : ℚ) / Q)) p) * ∏ p ∈ oddPrimes Q.natAbs, qSign p P Q) : ℤ) : ℂ)

theorem epochSign_eq_ap {P Q : ℤ} (hc : IsCoprime P Q) (hP : P ≠ 0) (h1 : P + Q ≠ 0) :
    epochSign P Q = (∏ p ∈ oddPrimes P.natAbs, -apAt (epochCurve ((P : ℚ) / Q)) p) *
      (∏ p ∈ oddPrimes (P + Q).natAbs, -apAt (epochCurve ((P : ℚ) / Q)) p) * ∏ p ∈ oddPrimes Q.natAbs, qSign p P Q := by
  unfold epochSign
  congr 2
  · refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hp, hd, -, hp2⟩ := mem_oddPrimes.1 hp
    have := Fact.mk hp
    have hd' : (p : ℤ) ∣ P := Int.natCast_dvd.2 hd
    rw [(epoch_ap hp2 hc hP h1 fun hq => not_both hp hc hd' hq).1 hd']
  · refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hp, hd, -, hp2⟩ := mem_oddPrimes.1 hp
    have := Fact.mk hp
    have hd' : (p : ℤ) ∣ P + Q := Int.natCast_dvd.2 hd
    rw [(epoch_ap hp2 hc hP h1 fun hq => not_both hp hc ((dvd_add_left hq).1 hd') hq).2 hd']

/-- **The two forms agree** for the epoch curve. -/
theorem epochRootSignAp_iff : EpochRootSignAp ↔ EpochRootSign := by
  unfold EpochRootSignAp EpochRootSign
  refine forall₂_congr fun P Q => forall_congr' fun hc => forall_congr' fun hQ => forall_congr' fun hP => forall_congr' fun h1 => ?_
  rw [epochSign_eq_ap hc hP h1]

end RH.SpinningTop
