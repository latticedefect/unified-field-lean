import Vendor.Whole.Dec29.DeuringQ.Classes
import Vendor.Whole.Dec29.DeuringCount.Descent
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_trace_frobenius_tateModule_eq_card_add_one_sub

/-!
# Every curve over `F` lifted at the one place, through `π_q + n`

Tom, 2026-12-29: "Prove TowerShape". Plan: `dag/plans/2026-12-29_towershape_deuringq_found.md`.

`RH.DeuringCount.LiftAll` over a finite field `F` of characteristic `p ≥ 5`, `q = #F`, embedded in `k = 𝔽̄_p`
(`RH.DeuringCount.kbar p`) by an algebra map `F → k`. The fields `k`, `Ω` and the one place `(V, φ)` are those of
`LiftAll`; only the base field changes.

* `frobShiftF p F x n = π_q + n` on `E(k)`, `π_q` the `q`-power Frobenius; `frobShiftF_mem_rationalHomSet`;
* **`frobShiftF_charPoly`**: `(π_q + n)² + m = s(π_q + n)`, `s = t + 2n`, `m = n² + tn + q`, from FLT's
  `TraceFrobeniusTateModuleAux.frobCharEqOnPoints` (`σ² − aσ + q = 0` on points, `a = q + 1 − #E(F)`, any finite field);
* **`exists_good_nQ`**: for `q = pᵏ`, `t² < 4q`, `p ∤ t` there is `n` even with `p ∤ n(n + t)`, `t + 2n` prime to every odd
  prime dividing `4q − t²`, and `t + 2n > 4q − t²`. The choice is `n = D(c + 2q)`, `D = 4q − t²`, `c ∈ {2, 4}` with
  `p ∤ 1 − ct` (the 𝔽_p choice `D(c + 2p)` fails the size condition at `q = 5⁷`, `t = −559`);
* `side_conditionsQ`: FLT's side conditions at `m = n² + tn + q`;
* **`exists_liftQ`**, **`exists_liftAtF`**: FLT's Deuring lifting of `(E_k, π_q + n)` at the one place
  (`DeuringLocal.main_at`, field-agnostic).
-/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open WeierstrassCurve Polynomial RH.TowerCancellation
open RH.DeuringCount (kbar Omega place mem_rationalHomSet_baseChange two_ne_zero_kbar LiftAt)
open scoped Polynomial.Bivariate

namespace RH.DeuringQ

/-! ## The choice of `n` -/

section Choice

/-- `m = n² + tn + q`. -/
def mOfQ (q : ℕ) (t n : ℤ) : ℤ := n ^ 2 + t * n + q

/-- **A good `n` at `q = pᵏ`**: even, `p ∤ n(n + t)`, `t + 2n` prime to every odd prime dividing `4q − t²`, and
`t + 2n > 4q − t²`. -/
theorem exists_good_nQ {p q : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hq : ∃ k, 0 < k ∧ q = p ^ k) {t : ℤ}
    (ht : t ^ 2 < 4 * (q : ℤ)) (hpt : ¬ (p : ℤ) ∣ t) :
    ∃ n : ℤ, 0 ≤ n ∧ Even n ∧ ¬ (p : ℤ) ∣ n * (n + t) ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → (ℓ : ℤ) ∣ 4 * q - t ^ 2 → ¬ (ℓ : ℤ) ∣ t + 2 * n) ∧
      4 * (q : ℤ) - t ^ 2 < t + 2 * n := by
  obtain ⟨k, hk, hqk⟩ := hq
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpq : (p : ℤ) ∣ (q : ℤ) := by
    rw [hqk]; push_cast; exact dvd_pow_self _ hk.ne'
  have hq0 : 0 < q := by rw [hqk]; exact pow_pos hp.pos k
  set D : ℤ := 4 * q - t ^ 2 with hD
  have hD0 : 0 < D := by rw [hD]; linarith
  -- a prime `ℓ ≠ 2` dividing `D` and `t` divides `q = pᵏ`, so it is `p`
  have hdvdt : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → (ℓ : ℤ) ∣ D → (ℓ : ℤ) ∣ t → ℓ = p := by
    intro ℓ hℓ hℓ2 hD' ht'
    have h4q : (ℓ : ℤ) ∣ 4 * q := by
      have : (4 : ℤ) * q = D + t * t := by rw [hD]; ring
      rw [this]; exact dvd_add hD' (dvd_mul_of_dvd_left ht' t)
    have hℓZ : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
    rcases hℓZ.dvd_or_dvd h4q with h | h
    · exfalso
      have h4 : (ℓ : ℤ) ∣ 2 * 2 := by norm_num; exact h
      rcases hℓZ.dvd_or_dvd h4 with h2 | h2 <;>
      · have := Int.le_of_dvd (by norm_num) h2
        have := hℓ.two_le
        have hℓ' : (ℓ : ℤ) = 2 := by omega
        exact hℓ2 (by exact_mod_cast hℓ')
    · have h' : ℓ ∣ q := Int.natCast_dvd_natCast.mp h
      rw [hqk] at h'
      exact (Nat.prime_dvd_prime_iff_eq hℓ hp).1 (hℓ.dvd_of_dvd_pow h')
  have hpD : ¬ (p : ℤ) ∣ D := by
    intro h
    apply hpt
    have : (p : ℤ) ∣ t * t := by
      have e : t * t = 4 * q - D := by rw [hD]; ring
      rw [e]; exact dvd_sub (dvd_mul_of_dvd_right hpq 4) h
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
  refine ⟨D * (c + 2 * q), by rcases hc24 with rfl | rfl <;> positivity, ?_, ?_, ?_, ?_⟩
  · rcases hc24 with rfl | rfl
    · exact ⟨D * (1 + q), by ring⟩
    · exact ⟨D * (2 + q), by ring⟩
  · intro h
    rcases hpZ.dvd_or_dvd h with h | h
    · rcases hpZ.dvd_or_dvd h with h | h
      · exact hpD h
      · have hc' : (p : ℤ) ∣ c := by
          have := dvd_sub h (dvd_mul_of_dvd_right hpq 2)
          simpa using this
        rcases hc24 with rfl | rfl
        · have := Int.le_of_dvd (by norm_num) hc'; omega
        · have := Int.le_of_dvd (by norm_num) hc'; omega
    · apply hc
      -- `D(c + 2q) + t = t(1 − ct) + q(4c + 2D)`
      have e : D * (c + 2 * q) + t = t * (1 - c * t) + q * (4 * c + 2 * D) := by rw [hD]; ring
      rw [e] at h
      have h' : (p : ℤ) ∣ t * (1 - c * t) := by
        have := dvd_sub h (dvd_mul_of_dvd_left hpq (4 * c + 2 * D))
        simpa using this
      rcases hpZ.dvd_or_dvd h' with h | h
      · exact absurd h hpt
      · exact h
  · intro ℓ hℓ hℓ2 hD' hs
    have hℓt : (ℓ : ℤ) ∣ t := by
      have := dvd_sub hs (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hD' (c + 2 * q)) 2)
      simpa using this
    have := hdvdt ℓ hℓ hℓ2 hD' hℓt
    subst this
    exact hpD hD'
  · have hc2 : 2 ≤ c := by rcases hc24 with rfl | rfl <;> norm_num
    have hq1 : (1 : ℤ) ≤ q := by exact_mod_cast hq0
    have h1 : D * (2 * c + 4 * q - 1) ≥ 2 * c + 4 * q - 1 := by nlinarith
    have h3 : -t ≤ t ^ 2 := by nlinarith [sq_nonneg (t + 1)]
    nlinarith

open scoped Classical in
/-- The chosen `n` for the trace `t` at `q`. -/
def nOfQ (p q : ℕ) (t : ℤ) : ℤ :=
  if h : p.Prime ∧ 5 ≤ p ∧ (∃ k, 0 < k ∧ q = p ^ k) ∧ t ^ 2 < 4 * (q : ℤ) ∧ ¬ (p : ℤ) ∣ t then
    Classical.choose (exists_good_nQ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) else 0

theorem nOfQ_spec {p q : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hq : ∃ k, 0 < k ∧ q = p ^ k) {t : ℤ}
    (ht : t ^ 2 < 4 * (q : ℤ)) (hpt : ¬ (p : ℤ) ∣ t) :
    0 ≤ nOfQ p q t ∧ Even (nOfQ p q t) ∧ ¬ (p : ℤ) ∣ nOfQ p q t * (nOfQ p q t + t) ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → (ℓ : ℤ) ∣ 4 * q - t ^ 2 → ¬ (ℓ : ℤ) ∣ t + 2 * nOfQ p q t) ∧
      4 * (q : ℤ) - t ^ 2 < t + 2 * nOfQ p q t := by
  have h : p.Prime ∧ 5 ≤ p ∧ (∃ k, 0 < k ∧ q = p ^ k) ∧ t ^ 2 < 4 * (q : ℤ) ∧ ¬ (p : ℤ) ∣ t := ⟨hp, h5, hq, ht, hpt⟩
  unfold nOfQ
  rw [dif_pos h]
  exact Classical.choose_spec (exists_good_nQ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)

/-- The side conditions of FLT's lifting theorem at `m = n² + tn + q`, `s = t + 2n`. -/
theorem side_conditionsQ {p q : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (hq : ∃ k, 0 < k ∧ q = p ^ k) {t : ℤ}
    (ht : t ^ 2 < 4 * (q : ℤ)) (hpt : ¬ (p : ℤ) ∣ t) :
    let n := nOfQ p q t
    let m := mOfQ q t n
    0 < m ∧ Odd m.toNat ∧ ¬ (p : ℤ) ∣ m ∧ ¬ IsSquare m.toNat ∧
      (∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ t + 2 * n → ¬ (ℓ : ℤ) ^ 2 ∣ m) ∧
      (∀ x : ℤ, x ^ 2 - (t + 2 * n) * x + m ≠ 0) := by
  intro n m
  obtain ⟨hn0, ⟨r, hr⟩, hpn, hodd, hbig⟩ := nOfQ_spec hp h5 hq ht hpt
  change 0 ≤ n at hn0
  change n = r + r at hr
  change ¬ (p : ℤ) ∣ n * (n + t) at hpn
  change ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ 2 → (ℓ : ℤ) ∣ 4 * q - t ^ 2 → ¬ (ℓ : ℤ) ∣ t + 2 * n at hodd
  change 4 * (q : ℤ) - t ^ 2 < t + 2 * n at hbig
  obtain ⟨k, hk, hqk⟩ := hq
  have hpq : (p : ℤ) ∣ (q : ℤ) := by
    rw [hqk]; push_cast; exact dvd_pow_self _ hk.ne'
  have h4m : 4 * m = (t + 2 * n) ^ 2 + (4 * q - t ^ 2) := by show 4 * (n ^ 2 + t * n + q) = _; ring
  have hm0 : 0 < m := by nlinarith [sq_nonneg (t + 2 * n)]
  have hmZ : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm0.le
  -- `q = pᵏ` is odd
  have hqodd : (q : ℤ) % 2 = 1 := by
    have h2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have : q % 2 = 1 := by rw [hqk, Nat.pow_mod, h2]; simp
    omega
  -- `m = 2(2r² + tr) + q` is odd
  have hmodd : Odd m := by
    refine ⟨2 * r ^ 2 + t * r + ((q : ℤ) - 1) / 2, ?_⟩
    show n ^ 2 + t * n + q = _
    rw [hr]
    have : (q : ℤ) = 2 * (((q : ℤ) - 1) / 2) + 1 := by omega
    linear_combination this
  refine ⟨hm0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Int.odd_coe_nat, hmZ]; exact hmodd
  · intro h
    apply hpn
    have e : n * (n + t) = m - q := by show _ = n ^ 2 + t * n + q - q; ring
    rw [e]; exact dvd_sub h hpq
  · rintro ⟨y, hy⟩
    have hy' : m = (y : ℤ) * y := by rw [← hmZ, hy]; push_cast; ring
    have hD0 : 0 < 4 * (q : ℤ) - t ^ 2 := by linarith
    have hs : 0 < t + 2 * n := by linarith
    have key : (2 * (y : ℤ) - (t + 2 * n)) * (2 * y + (t + 2 * n)) = 4 * q - t ^ 2 := by
      linear_combination 4 * hy'.symm + h4m
    have hpos : 0 < 2 * (y : ℤ) + (t + 2 * n) := by positivity
    have h1 : 0 < 2 * (y : ℤ) - (t + 2 * n) := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have : 2 * (y : ℤ) + (t + 2 * n) ≤ 4 * q - t ^ 2 := by nlinarith
    have hy0 : (0 : ℤ) ≤ y := Nat.cast_nonneg y
    linarith
  · intro ℓ hℓ hs hsq
    have hℓ2 : ℓ ≠ 2 := by
      rintro rfl
      obtain ⟨c, hc⟩ := hmodd
      obtain ⟨d, hd⟩ := hsq
      omega
    apply hodd ℓ hℓ hℓ2 _ hs
    have h1 : (ℓ : ℤ) ^ 2 ∣ (t + 2 * n) ^ 2 := pow_dvd_pow_of_dvd hs 2
    have h2 : (ℓ : ℤ) ^ 2 ∣ 4 * m := dvd_mul_of_dvd_right hsq 4
    have h3 : (ℓ : ℤ) ^ 2 ∣ 4 * q - t ^ 2 := by
      have := dvd_sub h2 h1
      rwa [h4m, add_sub_cancel_left] at this
    exact dvd_trans (dvd_pow_self _ (by norm_num)) h3
  · intro x hx
    have : 4 * (x ^ 2 - (t + 2 * n) * x + m) = (2 * x - (t + 2 * n)) ^ 2 + (4 * q - t ^ 2) := by
      linear_combination h4m
    rw [hx] at this
    nlinarith [sq_nonneg (2 * x - (t + 2 * n))]

end Choice

/-! ## Frobenius of `F` plus `n` -/

section Frob

variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p]

/-- `q = #F` is a power of `p`. -/
theorem exists_card_eq_pow : ∃ k, 0 < k ∧ Fintype.card F = p ^ k := by
  obtain ⟨n, -, hn⟩ := FiniteField.card F p
  exact ⟨n, n.pos, hn⟩

theorem isElliptic_curveF (h5 : 5 ≤ p) (x : ModelF F) : (curveF F x).IsElliptic :=
  RH.RankinPower.isElliptic_shortW (two_ne_zero_F p F h5) _ _ x.2

variable [Algebra F (kbar p)]

/-- `π_q + n` on `E(𝔽̄_p)`, `π_q` the `q`-power Frobenius, `q = #F`. -/
def frobShiftF (x : ModelF F) (n : ℤ) :
    ((curveF F x).baseChange (kbar p)).toAffine.Point →+ ((curveF F x).baseChange (kbar p)).toAffine.Point :=
  Affine.Point.map (W' := curveF F x) (FiniteField.frobeniusAlgHom F (kbar p)) + n • AddMonoidHom.id _

theorem frobShiftF_mem_rationalHomSet (h5 : 5 ≤ p) (x : ModelF F) (n : ℤ) :
    frobShiftF p F x n ∈
      rationalHomSet (kbar p) ((curveF F x).baseChange (kbar p)) ((curveF F x).baseChange (kbar p)) := by
  haveI := isElliptic_curveF p F h5 x
  have hπ := mem_rationalHomSet_baseChange (k := kbar p) (curveF F x) (curveF F x)
    (WeilPos.frobeniusPoint_mem_rationalHomSet (kbar p) (curveF F x))
  have hn := P2MW.S_WeierstrassCurve_exists_valuationSubring_residueField_equiv_and_reduceHom_comp_eq_of_isAlgClosed_of_comp_self_add_smul_eq_smul.WeierstrassCurve.DeuringLocal.zsmul_id_mem_rationalHomSet
    (k := kbar p) ((curveF F x).baseChange (kbar p)) n
  exact WeierstrassCurve.add_mem_rationalHomSet (kbar p) _ _ hπ hn

variable [Algebra.IsAlgebraic F (kbar p)]

/-- The Frobenius of `𝔽̄_p` over `F`, `y ↦ y^q`. -/
abbrev frobKF : kbar p ≃ₐ[F] kbar p := FiniteField.frobeniusAlgEquivOfAlgebraic F (kbar p)

theorem frobKF_smul (W : WeierstrassCurve F) (P : (W.baseChange (kbar p)).toAffine.Point) :
    frobKF p F • P = Affine.Point.map (W' := W) (FiniteField.frobeniusAlgHom F (kbar p)) P := by
  rw [WeierstrassCurve.Affine.Point.algEquiv_smul_def]
  congr 1

/-- **`(π_q + n)² + m = s(π_q + n)`** with `s = t + 2n`, `m = n² + tn + q`, `t = q + 1 − #E(F)`. -/
theorem frobShiftF_charPoly (x : ModelF F) [(curveF F x).IsElliptic] (n : ℤ) :
    (frobShiftF p F x n).comp (frobShiftF p F x n) + mOfQ (Fintype.card F) (traceF F x) n • AddMonoidHom.id _ =
      (traceF F x + 2 * n) • frobShiftF p F x n := by
  have h := P2MW.S_WeierstrassCurve_trace_frobenius_tateModule_eq_card_add_one_sub.TraceFrobeniusTateModuleAux.frobCharEqOnPoints
    (curveF F x) (frobKF p F) (fun _ => rfl)
  have ha : ((Fintype.card F : ℤ) + 1 - (Nat.card (curveF F x).toAffine.Point : ℤ)) = traceF F x := by
    simp only [traceF, WeierstrassCurve.traceOfFrobenius, WeierstrassCurve.card, Nat.card_eq_fintype_card]
  rw [ha] at h
  set π : AddMonoid.End ((curveF F x).baseChange (kbar p)).toAffine.Point :=
    WeilPos.frobeniusPoint (kbar p) (curveF F x)
  have hfP : ∀ Q, frobShiftF p F x n Q = π Q + n • Q := fun Q => rfl
  ext P
  have hP := h P
  rw [frobKF_smul, frobKF_smul] at hP
  change π (π P) - traceF F x • π P + ((Fintype.card F : ℕ) : ℤ) • P = 0 at hP
  change frobShiftF p F x n (frobShiftF p F x n P) + mOfQ (Fintype.card F) (traceF F x) n • P =
    (traceF F x + 2 * n) • frobShiftF p F x n P
  rw [hfP, hfP, map_add, map_zsmul]
  simp only [mOfQ]
  linear_combination (norm := module) hP

/-! ## Every curve over `F` lifted at the one place -/

open scoped Classical in
/-- **Every curve over `F` with trace `t`, `p ∤ t`, lifted at the one place**: FLT's Deuring lifting of
`(E_k, π_q + n)`, `n = nOfQ p q t`. -/
theorem exists_liftQ (h5 : 5 ≤ p) {t : ℤ} (ht : t ^ 2 < 4 * (Fintype.card F : ℤ)) (hpt : ¬ (p : ℤ) ∣ t)
    (x : ModelF F) (hx : traceF F x = t) :
    ∃ (E' : WeierstrassCurve (place p).V) (_ : E'.IsElliptic)
      (hΔ' : (E'.map (IsLocalRing.residue (place p).V)).Δ ≠ 0)
      (_ : IsAlgebraic ℚ (E'.map (place p).V.subtype).j)
      (v' : VariableChange (IsLocalRing.ResidueField (place p).V))
      (hv' : v' • E'.map (IsLocalRing.residue (place p).V) =
        ((curveF F x).baseChange (kbar p)).map (place p).φ.toRingHom),
      ∃ β' ∈ rationalHomSet (Omega p) (E'.map (place p).V.subtype) (E'.map (place p).V.subtype),
        ∀ (Q : (E'.map (place p).V.subtype).toAffine.Point)
          (P₀ : ((curveF F x).baseChange (kbar p)).toAffine.Point),
          ratPointHom (place p).φ.toRingHom P₀ =
            (Affine.Point.equivOfVariableChangeEq hv').symm (reduceHom hΔ' Q) →
          ratPointHom (place p).φ.toRingHom (frobShiftF p F x (nOfQ p (Fintype.card F) t) P₀) =
            (Affine.Point.equivOfVariableChangeEq hv').symm (reduceHom hΔ' (β' Q)) := by
  obtain ⟨hm0, hodd, hpm, hsq, hprim, hirr⟩ :=
    side_conditionsQ (Fact.out : p.Prime) h5 (exists_card_eq_pow p F) ht hpt
  haveI := isElliptic_curveF p F h5 x
  have hmZ : (((mOfQ (Fintype.card F) t (nOfQ p (Fintype.card F) t)).toNat : ℕ) : ℤ) =
      mOfQ (Fintype.card F) t (nOfQ p (Fintype.card F) t) := Int.toNat_of_nonneg hm0.le
  have hchar : (frobShiftF p F x (nOfQ p (Fintype.card F) t)).comp (frobShiftF p F x (nOfQ p (Fintype.card F) t)) +
      (((mOfQ (Fintype.card F) t (nOfQ p (Fintype.card F) t)).toNat : ℕ) : ℤ) • AddMonoidHom.id _ =
        (t + 2 * nOfQ p (Fintype.card F) t) • frobShiftF p F x (nOfQ p (Fintype.card F) t) := by
    have h := frobShiftF_charPoly p F x (nOfQ p (Fintype.card F) t)
    rw [hx] at h
    rw [hmZ]
    exact h
  have hmk : (((mOfQ (Fintype.card F) t (nOfQ p (Fintype.card F) t)).toNat : ℕ) : kbar p) ≠ 0 := by
    intro h0
    rw [CharP.cast_eq_zero_iff (kbar p) p] at h0
    apply hpm
    rw [← hmZ]
    exact_mod_cast h0
  exact P2MW.S_WeierstrassCurve_exists_valuationSubring_residueField_equiv_and_reduceHom_comp_eq_of_isAlgClosed_of_comp_self_add_smul_eq_smul.WeierstrassCurve.DeuringLocal.main_at
    p (two_ne_zero_kbar p h5) ((curveF F x).baseChange (kbar p))
    (frobShiftF_mem_rationalHomSet p F h5 x (nOfQ p (Fintype.card F) t))
    (t + 2 * nOfQ p (Fintype.card F) t) (mOfQ (Fintype.card F) t (nOfQ p (Fintype.card F) t)).toNat hchar
    (fun y => by rw [hmZ]; exact hirr y) (fun ℓ hℓ hs => by rw [hmZ]; exact hprim ℓ hℓ hs) hmk hodd hsq (Omega p)
    (place p).V (place p).hV (place p).φ (place p).hdom (place p).hφ

/-- **Every curve over `F` of trace `t`, `p ∤ t`, has a lift of `(E_k, π_q + n)` at the one place.** -/
theorem exists_liftAtF (h5 : 5 ≤ p) {t : ℤ} (ht : t ^ 2 < 4 * (Fintype.card F : ℤ)) (hpt : ¬ (p : ℤ) ∣ t)
    (x : ModelF F) (hx : traceF F x = t) :
    Nonempty (LiftAt p ((curveF F x).baseChange (kbar p)) (frobShiftF p F x (nOfQ p (Fintype.card F) t))) := by
  obtain ⟨E', -, hΔ', -, v', hv', β', hβ', H⟩ := exists_liftQ p F h5 ht hpt x hx
  exact ⟨⟨E', hΔ', v', hv', β', hβ', H⟩⟩

end Frob

end RH.DeuringQ
