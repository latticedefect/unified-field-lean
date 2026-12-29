import Vendor.Whole.Dec29.DeuringCount.FixedLift
import Vendor.Whole.Dec29.DeuringCount.Upper
import Vendor.Whole.Dec28.FrobeniusCount.Joins

/-!
# Every curve over `𝔽_p` lifted at one place

Tom, 2026-12-29: "Deuring injection — Put FLT's Deuring lifts at one fixed place, closing Deuring's count".

Fix `p ≥ 5`, `k = 𝔽̄_p`, `Ω` an algebraic closure of `Frac W(k)`, and one place `(V, φ)` of `Ω` over `W(k)`
(`place p`, from `exists_fixedPlace`). For `t² < 4p` fix `n = nOf p t` (`exists_good_n`): `n` even,
`p ∤ n(n + t)`, `t + 2n` prime to every odd prime dividing `4p − t²`, and `t + 2n > 4p − t²`. Put `s = t + 2n`,
`m = n² + tn + p`, so `4m = s² + (4p − t²)`.

* `isRationallyRepresented_baseChange`, `mem_rationalHomSet_baseChange`: a map rational over `F` is rational over `k`
  for the base-changed curves;
* `frobShift p x n = π + n` on `E(k)`, `E = curve p x`, `π` the `p`-power Frobenius (`WeilPos.frobeniusPoint`);
  `frobShift_mem_rationalHomSet`; **`frobShift_charPoly`**: `(π + n)² + m = s(π + n)`, from
  `RH.FrobeniusCount.frobenius_charPoly_ap` (`π² − a_p π + p = 0`);
* `exists_good_n` and the side conditions of FLT's lifting theorem at `m`: `m` odd, `p ∤ m`, `m` not a square, no prime
  `ℓ` with `ℓ ∣ s` and `ℓ² ∣ m`, and `x² − sx + m ≠ 0` for every integer `x`;
* **`exists_lift`**: for every short model `x` over `𝔽_p` with trace `t`, FLT's Deuring lifting of `(E_k, π + n)` at the
  one place `(V, φ)`: `E'/V` with good reduction, `v' • Ē' = E_k` (through `φ`), and `β' ∈ End(E'_Ω)` rational, reducing to
  `π + n`. Every lift lives over the same `V` with the same reduction map.
-/

set_option autoImplicit false

noncomputable section

open WeierstrassCurve Polynomial RH.LefschetzTau RH.WeilES
open scoped Polynomial.Bivariate

namespace RH.DeuringCount

/-! ## Rational over `F` is rational over `k` -/

section BaseChange

variable {F : Type*} [Field F] {k : Type*} [Field k] [Algebra F k] [DecidableEq k]

theorem evalEvalBC_map (q : F[X][Y]) (x y : k) :
    evalEvalBC k (q.map (mapRingHom (algebraMap F k))) x y = evalEvalBC k q x y := by
  simp only [evalEvalBC, Algebra.algebraMap_self, mapRingHom_id, Polynomial.map_id]

theorem isRationallyRepresented_baseChange (W₁ W₂ : WeierstrassCurve F)
    {α : (W₁.baseChange k).toAffine.Point →+ (W₂.baseChange k).toAffine.Point}
    (h : IsRationallyRepresented k W₁ W₂ α) :
    IsRationallyRepresented k (W₁.baseChange k) (W₂.baseChange k) α := by
  obtain ⟨nX, dX, nY, dY, B, hB, H⟩ := h
  refine ⟨nX.map (mapRingHom (algebraMap F k)), dX.map (mapRingHom (algebraMap F k)),
    nY.map (mapRingHom (algebraMap F k)), dY.map (mapRingHom (algebraMap F k)), B, hB, fun x y hxy hx => ?_⟩
  rw [evalEvalBC_map, evalEvalBC_map, evalEvalBC_map, evalEvalBC_map]
  exact H x y hxy hx

theorem mem_rationalHomSet_baseChange (W₁ W₂ : WeierstrassCurve F)
    {α : (W₁.baseChange k).toAffine.Point →+ (W₂.baseChange k).toAffine.Point}
    (h : α ∈ rationalHomSet k W₁ W₂) : α ∈ rationalHomSet k (W₁.baseChange k) (W₂.baseChange k) :=
  h.imp id (isRationallyRepresented_baseChange W₁ W₂)

end BaseChange

/-! ## The fields and the place -/

section Setup

variable (p : ℕ) [hp : Fact p.Prime]

/-- `𝔽̄_p`. -/
abbrev kbar : Type := AlgebraicClosure (ZMod p)

/-- `Frac W(𝔽̄_p)`. -/
abbrev K0 : Type := FractionRing (WittVector p (kbar p))

/-- `Ω`, an algebraic closure of `Frac W(𝔽̄_p)`. -/
abbrev Omega : Type := AlgebraicClosure (K0 p)

instance charZero_witt : CharZero (WittVector p (kbar p)) :=
  P2MW.S_WeierstrassCurve_exists_valuationSubring_lift_variableChange_veluQuotient_apply_twoTorsion_eq_of_smul_eq_veluQuotient.WeierstrassCurve.DeuringMarkedLift.charZero_wittVector
    p _

instance charZero_omega : CharZero (Omega p) := inferInstance

/-- A place of `Ω` over `W(𝔽̄_p)`, in the form FLT's lifting uses. -/
structure Place where
  /-- The valuation ring. -/
  V : ValuationSubring (Omega p)
  hV : ∀ a, wittToΩ p (kbar p) (Omega p) a ∈ V
  /-- The residue field is `𝔽̄_p`. -/
  φ : kbar p ≃+* IsLocalRing.ResidueField V
  hdom : ∀ a ∈ IsLocalRing.maximalIdeal (WittVector p (kbar p)), wittToΩ p (kbar p) (Omega p) a ∈ V.nonunits
  hφ : ∀ a, φ (a.coeff 0) = IsLocalRing.residue V ⟨wittToΩ p (kbar p) (Omega p) a, hV a⟩

theorem nonempty_place : Nonempty (Place p) := by
  obtain ⟨V, hV, φ, hdom, hφ⟩ := exists_fixedPlace p (kbar p) (Omega p)
  exact ⟨⟨V, hV, φ, hdom, hφ⟩⟩

/-- **The one place** at which every curve is lifted. -/
def place : Place p := Classical.choice (nonempty_place p)

end Setup

/-! ## Frobenius plus `n` -/

section Frob

variable (p : ℕ) [hp : Fact p.Prime]

theorem isElliptic_curve (h5 : 5 ≤ p) (x : Model p) : (curve p x).IsElliptic :=
  RH.RankinPower.isElliptic_shortW (two_ne_zero_zmod p h5) _ _ x.2

/-- `π + n` on `E(𝔽̄_p)`, `π` the `p`-power Frobenius. -/
def frobShift (x : Model p) (n : ℤ) :
    ((curve p x).baseChange (kbar p)).toAffine.Point →+ ((curve p x).baseChange (kbar p)).toAffine.Point :=
  Affine.Point.map (W' := curve p x) (FiniteField.frobeniusAlgHom (ZMod p) (kbar p)) + n • AddMonoidHom.id _

theorem frobShift_mem_rationalHomSet (h5 : 5 ≤ p) (x : Model p) (n : ℤ) :
    frobShift p x n ∈ rationalHomSet (kbar p) ((curve p x).baseChange (kbar p)) ((curve p x).baseChange (kbar p)) := by
  haveI := isElliptic_curve p h5 x
  have hπ := mem_rationalHomSet_baseChange (k := kbar p) (curve p x) (curve p x)
    (WeilPos.frobeniusPoint_mem_rationalHomSet (kbar p) (curve p x))
  have hn := P2MW.S_WeierstrassCurve_exists_valuationSubring_residueField_equiv_and_reduceHom_comp_eq_of_isAlgClosed_of_comp_self_add_smul_eq_smul.WeierstrassCurve.DeuringLocal.zsmul_id_mem_rationalHomSet
    (k := kbar p) ((curve p x).baseChange (kbar p)) n
  exact WeierstrassCurve.add_mem_rationalHomSet (kbar p) _ _ hπ hn

/-- `m = n² + tn + p`. -/
def mOf (t n : ℤ) : ℤ := n ^ 2 + t * n + p

/-- **`(π + n)² + m = s (π + n)`** with `s = t + 2n`, `m = n² + tn + p`, `t = a_p`. -/
theorem frobShift_charPoly (h5 : 5 ≤ p) (x : Model p) (n : ℤ) :
    (frobShift p x n).comp (frobShift p x n) + mOf p (trace p x) n • AddMonoidHom.id _ =
      (trace p x + 2 * n) • frobShift p x n := by
  haveI := isElliptic_curve p h5 x
  have h := RH.FrobeniusCount.frobenius_charPoly_ap (k := kbar p) (curve p x)
  set π : AddMonoid.End ((curve p x).baseChange (kbar p)).toAffine.Point := WeilPos.frobeniusPoint (kbar p) (curve p x)
  have hfP : ∀ Q, frobShift p x n Q = π Q + n • Q := fun Q => rfl
  ext P
  have hP := congrArg (fun f : AddMonoid.End _ => f P) h
  change π (π P) - (curve p x).traceOfFrobenius • π P + (p : ℤ) • P = 0 at hP
  change frobShift p x n (frobShift p x n P) + mOf p (trace p x) n • P = (trace p x + 2 * n) • frobShift p x n P
  rw [hfP, hfP, map_add, map_zsmul]
  simp only [mOf, trace] at *
  linear_combination (norm := module) hP

end Frob

/-! ## The choice of `n` -/

section Choice

/-- **A good `n`**: even, `p ∤ n(n + t)`, `t + 2n` prime to every odd prime dividing `4p − t²`, and
`t + 2n > 4p − t²`. -/
theorem exists_good_n {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {t : ℤ} (ht : t ^ 2 < 4 * p) :
    ∃ n : ℤ, 0 ≤ n ∧ Even n ∧ ¬ (p : ℤ) ∣ n * (n + t) ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → (ℓ : ℤ) ∣ 4 * p - t ^ 2 → ¬ (ℓ : ℤ) ∣ t + 2 * n) ∧
      4 * p - t ^ 2 < t + 2 * n := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  set D : ℤ := 4 * p - t ^ 2 with hD
  have hD0 : 0 < D := by omega
  have htp : |t| < p := by
    have : t ^ 2 < (p : ℤ) ^ 2 := by nlinarith
    exact abs_lt_of_sq_lt_sq this (by positivity)
  -- a prime dividing `D` and `t` is `p`, and then `t = 0`
  have hdvdt : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → (ℓ : ℤ) ∣ D → (ℓ : ℤ) ∣ t → ℓ = p := by
    intro ℓ hℓ hℓ2 hD' ht'
    have h4p : (ℓ : ℤ) ∣ 4 * p := by
      have : (4 : ℤ) * p = D + t * t := by rw [hD]; ring
      rw [this]; exact dvd_add hD' (dvd_mul_of_dvd_left ht' t)
    have hℓZ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
    rcases hℓZ.dvd_or_dvd h4p with h | h
    · exfalso
      have h4 : (ℓ : ℤ) ∣ 2 * 2 := by norm_num; exact h
      rcases hℓZ.dvd_or_dvd h4 with h2 | h2 <;>
      · have := Int.le_of_dvd (by norm_num) h2
        have := hℓ.two_le
        have hℓ' : (ℓ : ℤ) = 2 := by omega
        exact hℓ2 (by exact_mod_cast hℓ')
    · exact (Nat.prime_dvd_prime_iff_eq hℓ hp).1 (by exact_mod_cast h)
  by_cases ht0 : t = 0
  · subst ht0
    refine ⟨2 + 2 * p * D, by positivity, ⟨1 + p * D, by ring⟩, ?_, ?_, ?_⟩
    · intro h
      have h' : (p : ℤ) ∣ (2 + 2 * p * D) := by
        rcases hpZ.dvd_or_dvd (by simpa using h) with h | h <;> exact h
      have h2 : (p : ℤ) ∣ 2 := by
        have := dvd_sub h' (dvd_mul_of_dvd_left (dvd_mul_left (p : ℤ) 2) D)
        simpa using this
      have := Int.le_of_dvd (by norm_num) h2
      omega
    · intro ℓ hℓ hℓ2 hD' hs
      have hℓp : ℓ = p := by
        refine hdvdt ℓ hℓ hℓ2 hD' ?_
        simp
      subst hℓp
      have hs' : (ℓ : ℤ) ∣ 2 * (2 + 2 * ℓ * D) := by simpa using hs
      rcases hpZ.dvd_or_dvd hs' with h | h
      · have := Int.le_of_dvd (by norm_num) h; omega
      · have h2 : (ℓ : ℤ) ∣ 2 := by
          have := dvd_sub h (dvd_mul_of_dvd_left (dvd_mul_left (ℓ : ℤ) 2) D)
          simpa using this
        have := Int.le_of_dvd (by norm_num) h2; omega
    · nlinarith
  · -- `t ≠ 0`, so `p ∤ t` and `p ∤ D`
    have hpt : ¬ (p : ℤ) ∣ t := by
      intro h
      obtain ⟨c, hc⟩ := h
      have : c = 0 := by
        by_contra hc0
        have : (p : ℤ) ≤ |t| := by
          rw [hc, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < p)]
          have : 1 ≤ |c| := Int.one_le_abs hc0
          nlinarith
        omega
      exact ht0 (by rw [hc, this, mul_zero])
    have hpD : ¬ (p : ℤ) ∣ D := by
      intro h
      apply hpt
      have : (p : ℤ) ∣ t * t := by
        have e : t * t = 4 * p - D := by rw [hD]; ring
        rw [e]; exact dvd_sub (dvd_mul_left _ _) h
      rcases hpZ.dvd_or_dvd this with h | h <;> exact h
    -- one of `c = 2, 4` has `p ∤ 1 − c t`
    obtain ⟨c, hc24, hc⟩ : ∃ c : ℤ, (c = 2 ∨ c = 4) ∧ ¬ (p : ℤ) ∣ 1 - c * t := by
      by_contra hcon
      push Not at hcon
      have h2 := hcon 2 (Or.inl rfl)
      have h4 := hcon 4 (Or.inr rfl)
      have : (p : ℤ) ∣ 2 * t := by
        have := dvd_sub h2 h4
        have e : 1 - 2 * t - (1 - 4 * t) = 2 * t := by ring
        rwa [e] at this
      rcases hpZ.dvd_or_dvd this with h | h
      · have := Int.le_of_dvd (by norm_num) h; omega
      · exact hpt h
    refine ⟨D * (c + 2 * p), by rcases hc24 with rfl | rfl <;> positivity, ?_, ?_, ?_, ?_⟩
    · rcases hc24 with rfl | rfl
      · exact ⟨D * (1 + p), by ring⟩
      · exact ⟨D * (2 + p), by ring⟩
    · intro h
      rcases hpZ.dvd_or_dvd h with h | h
      · rcases hpZ.dvd_or_dvd h with h | h
        · exact hpD h
        · have hc' : (p : ℤ) ∣ c := by
            have := dvd_sub h (dvd_mul_left (p : ℤ) 2)
            simpa using this
          rcases hc24 with rfl | rfl
          · have := Int.le_of_dvd (by norm_num) hc'; omega
          · have := Int.le_of_dvd (by norm_num) hc'; omega
      · apply hc
        -- `D(c + 2p) + t ≡ −c t² + t = t(1 − ct)`
        have e : D * (c + 2 * p) + t = t * (1 - c * t) + p * (4 * c + 2 * D) := by rw [hD]; ring
        rw [e] at h
        have h' : (p : ℤ) ∣ t * (1 - c * t) := by
          have := dvd_sub h (dvd_mul_right (p : ℤ) (4 * c + 2 * D))
          simpa using this
        rcases hpZ.dvd_or_dvd h' with h | h
        · exact absurd h hpt
        · exact h
    · intro ℓ hℓ hℓ2 hD' hs
      have hℓt : (ℓ : ℤ) ∣ t := by
        have := dvd_sub hs (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hD' (c + 2 * p)) 2)
        simpa using this
      have := hdvdt ℓ hℓ hℓ2 hD' hℓt
      subst this
      exact hpD hD'
    · have hc2 : 2 ≤ c := by rcases hc24 with rfl | rfl <;> norm_num
      have h1 : D * (c + 2 * p) ≥ c + 2 * p := by nlinarith
      have h2 : t ≤ t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
      have h3 : -t ≤ t ^ 2 := by nlinarith [sq_nonneg (t + 1)]
      nlinarith

/-- The chosen `n` for the trace `t`. -/
def nOf (p : ℕ) (t : ℤ) : ℤ := if h : p.Prime ∧ 5 ≤ p ∧ t ^ 2 < 4 * p then
  Classical.choose (exists_good_n h.1 h.2.1 h.2.2) else 0

theorem nOf_spec {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {t : ℤ} (ht : t ^ 2 < 4 * p) :
    0 ≤ nOf p t ∧ Even (nOf p t) ∧ ¬ (p : ℤ) ∣ nOf p t * (nOf p t + t) ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → (ℓ : ℤ) ∣ 4 * p - t ^ 2 → ¬ (ℓ : ℤ) ∣ t + 2 * nOf p t) ∧
      4 * p - t ^ 2 < t + 2 * nOf p t := by
  have h : p.Prime ∧ 5 ≤ p ∧ t ^ 2 < 4 * p := ⟨hp, h5, ht⟩
  unfold nOf
  rw [dif_pos h]
  exact Classical.choose_spec (exists_good_n h.1 h.2.1 h.2.2)

/-- The side conditions of FLT's lifting theorem at `m = n² + tn + p`, `s = t + 2n`. -/
theorem side_conditions {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {t : ℤ} (ht : t ^ 2 < 4 * p) :
    let n := nOf p t
    let m := mOf p t n
    0 < m ∧ Odd m.toNat ∧ ¬ (p : ℤ) ∣ m ∧ ¬ IsSquare m.toNat ∧
      (∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ t + 2 * n → ¬ (ℓ : ℤ) ^ 2 ∣ m) ∧
      (∀ x : ℤ, x ^ 2 - (t + 2 * n) * x + m ≠ 0) := by
  intro n m
  obtain ⟨hn0, ⟨r, hr⟩, hpn, hodd, hbig⟩ := nOf_spec hp h5 ht
  change 0 ≤ n at hn0
  change n = r + r at hr
  change ¬ (p : ℤ) ∣ n * (n + t) at hpn
  change ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → (ℓ : ℤ) ∣ 4 * p - t ^ 2 → ¬ (ℓ : ℤ) ∣ t + 2 * n at hodd
  change 4 * p - t ^ 2 < t + 2 * n at hbig
  have h4m : 4 * m = (t + 2 * n) ^ 2 + (4 * p - t ^ 2) := by show 4 * (n ^ 2 + t * n + p) = _; ring
  have hm0 : 0 < m := by nlinarith [sq_nonneg (t + 2 * n)]
  have hmZ : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm0.le
  -- `m = 2(2r² + tr) + p` is odd
  have hmodd : Odd m := by
    refine ⟨2 * r ^ 2 + t * r + (p - 1) / 2, ?_⟩
    have hpodd : (p : ℤ) % 2 = 1 := by
      have := hp.eq_one_or_self_of_dvd 2
      have h2 : p % 2 = 1 := by
        rcases Nat.even_or_odd p with h | h
        · exfalso
          have h2p : 2 ∣ p := even_iff_two_dvd.1 h
          have := hp.eq_one_or_self_of_dvd 2 h2p
          omega
        · exact Nat.odd_iff.1 h
      omega
    show n ^ 2 + t * n + p = _
    rw [hr]
    have : (p : ℤ) = 2 * ((p - 1) / 2) + 1 := by omega
    linear_combination this
  refine ⟨hm0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Int.odd_coe_nat, hmZ]; exact hmodd
  · intro h
    apply hpn
    have e : n * (n + t) = m - p := by show _ = n ^ 2 + t * n + p - p; ring
    rw [e]; exact dvd_sub h (dvd_refl _)
  · rintro ⟨y, hy⟩
    have hy' : m = (y : ℤ) * y := by rw [← hmZ, hy]; push_cast; ring
    have hD0 : 0 < 4 * (p : ℤ) - t ^ 2 := by omega
    have hs : 0 < t + 2 * n := by omega
    have key : (2 * (y : ℤ) - (t + 2 * n)) * (2 * y + (t + 2 * n)) = 4 * p - t ^ 2 := by
      linear_combination 4 * hy'.symm + h4m
    have hpos : 0 < 2 * (y : ℤ) + (t + 2 * n) := by positivity
    have h1 : 0 < 2 * (y : ℤ) - (t + 2 * n) := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have : 2 * (y : ℤ) + (t + 2 * n) ≤ 4 * p - t ^ 2 := by nlinarith
    omega
  · intro ℓ hℓ hs hsq
    have hℓ2 : ℓ ≠ 2 := by
      rintro rfl
      obtain ⟨c, hc⟩ := hmodd
      obtain ⟨d, hd⟩ := hsq
      omega
    apply hodd ℓ hℓ hℓ2 _ hs
    have h1 : (ℓ : ℤ) ^ 2 ∣ (t + 2 * n) ^ 2 := pow_dvd_pow_of_dvd hs 2
    have h2 : (ℓ : ℤ) ^ 2 ∣ 4 * m := dvd_mul_of_dvd_right hsq 4
    have h3 : (ℓ : ℤ) ^ 2 ∣ 4 * p - t ^ 2 := by
      have := dvd_sub h2 h1
      rwa [h4m, add_sub_cancel_left] at this
    exact dvd_trans (dvd_pow_self _ (by norm_num)) h3
  · intro x hx
    have : 4 * (x ^ 2 - (t + 2 * n) * x + m) = (2 * x - (t + 2 * n)) ^ 2 + (4 * p - t ^ 2) := by
      linear_combination h4m
    rw [hx] at this
    nlinarith [sq_nonneg (2 * x - (t + 2 * n))]

end Choice

/-! ## Every curve lifted at the one place -/

section Lift

variable (p : ℕ) [hp : Fact p.Prime]

theorem two_ne_zero_kbar (h5 : 5 ≤ p) : (2 : kbar p) ≠ 0 := by
  have h := two_ne_zero_zmod p h5
  have e : algebraMap (ZMod p) (kbar p) 2 = 2 := map_ofNat _ 2
  rw [← e]
  exact (map_ne_zero (algebraMap (ZMod p) (kbar p))).2 h

open scoped Classical in
/-- **Every curve over `𝔽_p` of trace `t`, lifted at the one place.** For a short model `x` with trace `t`, FLT's
Deuring lifting of `(E_k, π + n)`, `n = nOf p t`, at the place `place p`: `E'` over `V` with good reduction, its reduction
`v'`-isomorphic to `E_k` through `φ`, and a rational `β'` on `E'_Ω` reducing to `π + n`. -/
theorem exists_lift (h5 : 5 ≤ p) {t : ℤ} (ht : t ∈ hasseRange p) (x : Model p) (hx : trace p x = t) :
    ∃ (E' : WeierstrassCurve (place p).V) (_ : E'.IsElliptic)
      (hΔ' : (E'.map (IsLocalRing.residue (place p).V)).Δ ≠ 0)
      (_ : IsAlgebraic ℚ (E'.map (place p).V.subtype).j)
      (v' : VariableChange (IsLocalRing.ResidueField (place p).V))
      (hv' : v' • E'.map (IsLocalRing.residue (place p).V) =
        ((curve p x).baseChange (kbar p)).map (place p).φ.toRingHom),
      ∃ β' ∈ rationalHomSet (Omega p) (E'.map (place p).V.subtype) (E'.map (place p).V.subtype),
        ∀ (Q : (E'.map (place p).V.subtype).toAffine.Point)
          (P₀ : ((curve p x).baseChange (kbar p)).toAffine.Point),
          ratPointHom (place p).φ.toRingHom P₀ =
            (Affine.Point.equivOfVariableChangeEq hv').symm (reduceHom hΔ' Q) →
          ratPointHom (place p).φ.toRingHom (frobShift p x (nOf p t) P₀) =
            (Affine.Point.equivOfVariableChangeEq hv').symm (reduceHom hΔ' (β' Q)) := by
  have hpt : t ^ 2 < 4 * p := (mem_hasseRange p t).1 ht
  obtain ⟨hm0, hodd, hpm, hsq, hprim, hirr⟩ := side_conditions hp.out h5 hpt
  haveI := isElliptic_curve p h5 x
  have hmZ : (((mOf p t (nOf p t)).toNat : ℕ) : ℤ) = mOf p t (nOf p t) := Int.toNat_of_nonneg hm0.le
  have hchar : (frobShift p x (nOf p t)).comp (frobShift p x (nOf p t)) +
      (((mOf p t (nOf p t)).toNat : ℕ) : ℤ) • AddMonoidHom.id _ = (t + 2 * nOf p t) • frobShift p x (nOf p t) := by
    have h := frobShift_charPoly p h5 x (nOf p t)
    rw [hx] at h
    rw [hmZ]
    exact h
  have hmk : (((mOf p t (nOf p t)).toNat : ℕ) : kbar p) ≠ 0 := by
    intro h0
    rw [CharP.cast_eq_zero_iff (kbar p) p] at h0
    apply hpm
    rw [← hmZ]
    exact_mod_cast h0
  exact P2MW.S_WeierstrassCurve_exists_valuationSubring_residueField_equiv_and_reduceHom_comp_eq_of_isAlgClosed_of_comp_self_add_smul_eq_smul.WeierstrassCurve.DeuringLocal.main_at
    p (two_ne_zero_kbar p h5) ((curve p x).baseChange (kbar p)) (frobShift_mem_rationalHomSet p h5 x (nOf p t))
    (t + 2 * nOf p t) (mOf p t (nOf p t)).toNat hchar (fun y => by rw [hmZ]; exact hirr y)
    (fun ℓ hℓ hs => by rw [hmZ]; exact hprim ℓ hℓ hs) hmk hodd hsq (Omega p)
    (place p).V (place p).hV (place p).φ (place p).hdom (place p).hφ

end Lift

end RH.DeuringCount
