import Mathlib
import OAI.NumberTheory.Transcendence.Modularity.GalEC.Model
import Vendor.Whole.Dec25.CongruentNumbers.PointCount

/-!
# The local factors of `y² = x³ − d²x` at every prime

For `d ≠ 0` and a prime `p`, the model `y² = x³ − d²x` over `ℤ_p` (`cnModel`, `Δ = 64d⁶`, `c₄ = 48d²`) is a model of the curve
in OpenAI's sense (`IsModel`, from `OAI.NumberTheory.Transcendence.Modularity.GalEC.Model`), so the local polynomial is read off its
reduction (`IsModel.localPair_eq`, `localPolynomial_eq`):

* at `p ∤ 2d`, `Δ` is a unit (`economical_of_semistable`), and the local polynomial is `1 − aX + pX²` with `a` the trace of
  the reduction (`localPolynomial_cn_good`);
* at `p ∣ 2d`, `d` odd and squarefree, `Δ = p⁶ m` with `p ∤ m` (`exists_Δ_eq`), so no integral model has a smaller
  discriminant (`economical_of_Δ`, a valuation-ring argument), `Δ ≡ c₄ ≡ 0 mod p`, and the local polynomial is `1`
  (`localPolynomial_cn_bad`).

The traces at `p ∤ 2d` twist: `a_p(y² = x³ − d²x) = (d/p) a_p(y² = x³ − x)` (`traceOf_cnModel`), from `trace_twist` over the
residue field of `ℤ_p`, which is `ZMod p` (`PadicInt.residueField`).
-/

set_option autoImplicit false

open WeierstrassCurve OAI.NumberTheory.Transcendence.Modularity.EC IsLocalRing Polynomial

namespace RH.CongruentNumber

section Economical

variable {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- **A model with `Δ = π⁶ ε` is economical**, `π` a uniformizer and `ε` a unit: every integral model it is isomorphic to has
`u⁻¹` integral. -/
theorem economical_of_Δ {M : WeierstrassCurve R} {π ε : R} (hπ : maximalIdeal R = Ideal.span {π})
    (hε : IsUnit ε) (hΔ : M.Δ = π ^ 6 * ε) : Economical K M := by
  intro v N e
  set y : K := ((v.u⁻¹ : Kˣ) : K)
  have hy0 : y ≠ 0 := Units.ne_zero _
  have hN : algebraMap R K N.Δ = y ^ 12 * (algebraMap R K π ^ 6 * algebraMap R K ε) := by
    rw [← map_Δ, ← e, variableChange_Δ, map_Δ, hΔ, map_mul, map_pow]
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
      have key : N.Δ * (π * w) ^ 12 = π ^ 6 * ε := by
        apply IsFractionRing.injective R K
        rw [map_mul, map_pow, hN, hc, map_mul, map_pow]
        field_simp
      have key2 : π ^ 6 * (N.Δ * π ^ 6 * w ^ 12 - ε) = 0 := by linear_combination key
      have h3 : N.Δ * π ^ 6 * w ^ 12 = ε := by
        have := (mul_eq_zero.1 key2).resolve_left (pow_ne_zero 6 hπ0)
        linear_combination this
      have hπu : ¬ IsUnit π := by
        intro hu
        have : π ∈ maximalIdeal R := by rw [hπ]; exact Ideal.mem_span_singleton_self π
        exact (mem_maximalIdeal _).1 this hu
      have : IsUnit (π * (N.Δ * π ^ 5 * w ^ 12)) := by
        rw [show π * (N.Δ * π ^ 5 * w ^ 12) = N.Δ * π ^ 6 * w ^ 12 by ring, h3]; exact hε
      exact absurd (isUnit_of_mul_isUnit_left this) hπu

end Economical

/-- `y² = x³ − d²x` over `ℚ`. -/
def cn (d : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, -(d : ℚ) ^ 2, 0⟩

theorem cn_isElliptic {d : ℤ} (hd : d ≠ 0) : (cn d).IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero]
  simp only [cn, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  have : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  ring_nf
  positivity

/-- The trace `q + 1 − #E(k)` of a curve over a field. -/
noncomputable def traceOf {k : Type*} [Field k] (W : WeierstrassCurve k) : ℤ :=
  Nat.card k + 1 - Nat.card W.toAffine.Point

variable (p : ℕ) [Fact p.Prime]

/-- The integral model of `y² = x³ − d²x` over `ℤ_p`. -/
noncomputable def cnModel (d : ℤ) : WeierstrassCurve ℤ_[p] := ⟨0, 0, 0, -(d : ℤ_[p]) ^ 2, 0⟩

theorem cnModel_Δ (d : ℤ) : (cnModel p d).Δ = ((64 * d ^ 6 : ℤ) : ℤ_[p]) := by
  simp only [cnModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  push_cast; ring

theorem cnModel_c₄ (d : ℤ) : (cnModel p d).c₄ = ((48 * d ^ 2 : ℤ) : ℤ_[p]) := by
  simp only [cnModel, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  push_cast; ring

theorem cn_baseChange (d : ℤ) :
    (cn d).baseChange ℚ_[p] = (cnModel p d).map (algebraMap ℤ_[p] ℚ_[p]) := by
  ext <;> simp [cn, cnModel, WeierstrassCurve.baseChange, WeierstrassCurve.map]

theorem isElliptic_baseChange {d : ℤ} (hd : d ≠ 0) : ((cn d).baseChange ℚ_[p]).IsElliptic := by
  have := cn_isElliptic hd
  unfold WeierstrassCurve.baseChange; infer_instance

theorem isUnit_intCast_iff (k : ℤ) : IsUnit (k : ℤ_[p]) ↔ ¬ (p : ℤ) ∣ k := by
  rw [PadicInt.isUnit_iff, ← PadicInt.norm_int_lt_one_iff_dvd]
  constructor
  · intro h; rw [h]; exact lt_irrefl _
  · intro h; exact le_antisymm (PadicInt.norm_le_one _) (not_lt.1 h)

theorem residue_intCast_eq_zero_iff (k : ℤ) : residue ℤ_[p] (k : ℤ_[p]) = 0 ↔ (p : ℤ) ∣ k := by
  rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff, isUnit_intCast_iff, not_not]

/-- At a prime dividing `2d`, `d` odd and squarefree, `Δ = p⁶ m` with `p ∤ m`. -/
theorem exists_Δ_eq {d : ℤ} (hodd : Odd d) (hsq : Squarefree d) (hp : (p : ℤ) ∣ 2 * d) :
    ∃ m : ℤ, 64 * d ^ 6 = (p : ℤ) ^ 6 * m ∧ ¬ (p : ℤ) ∣ m := by
  have hp' := Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)
  by_cases h2 : p = 2
  · subst h2
    refine ⟨d ^ 6, by ring, fun h => ?_⟩
    have := hp'.dvd_of_dvd_pow h
    exact (Int.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 (by exact_mod_cast this))
  · have hpd : (p : ℤ) ∣ d := by
      rcases hp'.dvd_or_dvd hp with h | h
      · exfalso
        have : p ∣ 2 := by exact_mod_cast h
        exact h2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)
      · exact h
    obtain ⟨e, rfl⟩ := hpd
    refine ⟨64 * e ^ 6, by ring, fun h => ?_⟩
    rcases hp'.dvd_or_dvd h with h | h
    · have : (p : ℤ) ∣ 2 := hp'.dvd_of_dvd_pow (n := 6) (by norm_num at h ⊢; exact h)
      have : p ∣ 2 := by exact_mod_cast this
      exact h2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 this)
    · obtain ⟨e', rfl⟩ := hp'.dvd_of_dvd_pow h
      exact hp'.not_isUnit (hsq (p : ℤ) ⟨e', by ring⟩)

/-- At a prime not dividing `2d` the model has good reduction, and is a model in OpenAI's sense. -/
theorem isModel_good {d : ℤ} (hp : ¬ (p : ℤ) ∣ 2 * d) :
    IsModel ((cn d).baseChange ℚ_[p]) (cnModel p d) where
  iso := ⟨1, by rw [one_smul, cn_baseChange]⟩
  eco := by
    refine economical_of_semistable ℚ_[p] (Or.inl ?_)
    rw [cnModel_Δ, isUnit_intCast_iff]
    intro h
    have hp' := (Nat.prime_iff_prime_int.1 (Fact.out : p.Prime))
    rcases hp'.dvd_or_dvd h with h64 | hd6
    · apply hp
      have : (p : ℤ) ∣ 2 := hp'.dvd_of_dvd_pow (n := 6) (by norm_num at h64 ⊢; exact h64)
      exact dvd_mul_of_dvd_left this d
    · exact hp (dvd_mul_of_dvd_right (hp'.dvd_of_dvd_pow hd6) 2)

/-- At a prime dividing `2d`, `d` odd and squarefree, the model is a model in OpenAI's sense (`Δ = p⁶ m`). -/
theorem isModel_bad {d : ℤ} (hodd : Odd d) (hsq : Squarefree d) (hp : (p : ℤ) ∣ 2 * d) :
    IsModel ((cn d).baseChange ℚ_[p]) (cnModel p d) where
  iso := ⟨1, by rw [one_smul, cn_baseChange]⟩
  eco := by
    obtain ⟨m, hm, hpm⟩ := exists_Δ_eq p hodd hsq hp
    refine economical_of_Δ (PadicInt.maximalIdeal_eq_span_p) ((isUnit_intCast_iff p m).2 hpm) ?_
    rw [cnModel_Δ, hm]; push_cast; ring

/-- **The local polynomial of `y² = x³ − d²x` at a prime dividing `2d` is `1`** (additive reduction). -/
theorem localPolynomial_cn_bad {d : ℤ} (hd : d ≠ 0) (hodd : Odd d) (hsq : Squarefree d)
    (hp : (p : ℤ) ∣ 2 * d) : ((cn d).baseChange ℚ_[p]).localPolynomial ℤ_[p] = 1 := by
  have := isElliptic_baseChange p hd
  rw [localPolynomial_eq, (isModel_bad p hodd hsq hp).localPair_eq]
  have hΔ0 : ((cnModel p d).map (residue ℤ_[p])).Δ = 0 := by
    rw [map_Δ, cnModel_Δ, residue_intCast_eq_zero_iff]
    exact dvd_trans hp ⟨32 * d ^ 5, by ring⟩
  have hc0 : ((cnModel p d).map (residue ℤ_[p])).c₄ = 0 := by
    rw [map_c₄, cnModel_c₄, residue_intCast_eq_zero_iff]
    exact dvd_trans hp ⟨24 * d, by ring⟩
  rw [redPair, if_neg (not_not.2 hΔ0), if_neg (not_not.2 hc0)]
  simp

/-- **The local polynomial of `y² = x³ − d²x` at a prime not dividing `2d`**: `1 − aX + pX²`, `a` the trace of the
reduction. -/
theorem localPolynomial_cn_good {d : ℤ} (hd : d ≠ 0) (hp : ¬ (p : ℤ) ∣ 2 * d) :
    ((cn d).baseChange ℚ_[p]).localPolynomial ℤ_[p] =
      1 - C (traceOf ((cnModel p d).map (residue ℤ_[p]))) * X + C (p : ℤ) * X ^ 2 := by
  have := isElliptic_baseChange p hd
  rw [localPolynomial_eq, (isModel_good p hp).localPair_eq]
  have hΔ : ((cnModel p d).map (residue ℤ_[p])).Δ ≠ 0 := by
    rw [map_Δ, cnModel_Δ, Ne, residue_intCast_eq_zero_iff]
    intro h
    have hp' := Nat.prime_iff_prime_int.1 (Fact.out : p.Prime)
    rcases hp'.dvd_or_dvd h with h64 | hd6
    · apply hp
      have : (p : ℤ) ∣ 2 := hp'.dvd_of_dvd_pow (n := 6) (by norm_num at h64 ⊢; exact h64)
      exact dvd_mul_of_dvd_left this d
    · exact hp (dvd_mul_of_dvd_right (hp'.dvd_of_dvd_pow hd6) 2)
  have hcard : (Nat.card (ResidueField ℤ_[p]) : ℤ) = p := by
    rw [show Nat.card (ResidueField ℤ_[p]) = p from
      (Nat.card_congr PadicInt.residueField.toEquiv).trans (Nat.card_zmod _)]
  rw [redPair, if_pos hΔ, traceOf, hcard]

/-- **The twist on the reductions mod `p`**: `a_p(y² = x³ − d²x) = (d/p) a_p(y² = x³ − x)` for `p ∤ 2d`. -/
theorem traceOf_cnModel (d : ℤ) (hp : ¬ (p : ℤ) ∣ 2 * d) :
    traceOf ((cnModel p d).map (residue ℤ_[p])) =
      legendreSym p d * traceOf ((cnModel p 1).map (residue ℤ_[p])) := by
  classical
  let φ : ResidueField ℤ_[p] ≃+* ZMod p := PadicInt.residueField
  let _ : Fintype (ResidueField ℤ_[p]) := Fintype.ofEquiv (ZMod p) φ.symm.toEquiv
  have hchar : CharP (ResidueField ℤ_[p]) p :=
    (RingHom.charP_iff φ.symm.toRingHom φ.symm.injective p).1 (ZMod.charP p)
  have hp2 : p ≠ 2 := by
    rintro rfl; exact hp (dvd_mul_right 2 d)
  have hF : ringChar (ResidueField ℤ_[p]) ≠ 2 := by rw [ringChar.eq _ p]; exact hp2
  have hd0 : (d : ResidueField ℤ_[p]) ≠ 0 := by
    rw [show (d : ResidueField ℤ_[p]) = residue ℤ_[p] (d : ℤ_[p]) by simp, Ne, residue_intCast_eq_zero_iff]
    exact fun h => hp (dvd_mul_of_dvd_right h 2)
  have h2 : (2 : ResidueField ℤ_[p]) ≠ 0 := Ring.two_ne_zero hF
  have e1 : (cnModel p d).map (residue ℤ_[p]) = shortCurve (-(d : ResidueField ℤ_[p]) ^ 2) 0 := by
    ext <;> simp [cnModel, shortCurve, WeierstrassCurve.map]
  have e2 : (cnModel p 1).map (residue ℤ_[p]) = shortCurve (-1 : ResidueField ℤ_[p]) 0 := by
    ext <;> simp [cnModel, shortCurve, WeierstrassCurve.map]
  have h64 : (64 : ResidueField ℤ_[p]) ≠ 0 := by
    rw [show (64 : ResidueField ℤ_[p]) = 2 ^ 6 by norm_num]; exact pow_ne_zero _ h2
  have hE1 : (shortCurve (-(d : ResidueField ℤ_[p]) ^ 2) 0).IsElliptic := by
    constructor; rw [isUnit_iff_ne_zero]
    simp only [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring_nf
    exact mul_ne_zero (pow_ne_zero _ hd0) h64
  have hE2 : (shortCurve (-1 : ResidueField ℤ_[p]) 0).IsElliptic := by
    constructor; rw [isUnit_iff_ne_zero]
    simp only [shortCurve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring_nf
    exact h64
  have ht : ∀ W : WeierstrassCurve (ResidueField ℤ_[p]), traceOf W = trace W := fun W => by
    rw [traceOf, trace, Nat.card_eq_fintype_card]
  rw [e1, e2, ht, ht, trace_twist hF hd0, ← quadraticChar_map φ, map_intCast]
  rfl

end RH.CongruentNumber
