import Vendor.Whole.Dec29.SupersingularQ.Hasse
import Vendor.Whole.Dec25.CurveZeta.PointCounts
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_exists_iterate_frobenius_eq_smul_of_forall_nsmul_char_eq_zero

/-!
# The supersingular traces over `𝔽_q`: `a² ∈ {0, q, 2q, 3q, 4q}`, hence `{0, q, 4q}` for `q` a square and `0` otherwise

Tom, 2026-12-29: "Prove TowerShape". Plan: `dag/plans/2026-12-29_towershape_supersingular_found.md`, parts (d), (e).

One argument for every `j`. Let `W` be elliptic over a finite field `F` with `q` elements, supersingular (no point of
order `p` over `F̄`), `a` its trace and `σ` the `q`-power Frobenius of `F̄`.

* A power of Frobenius is an integer: `σ^N = [c]` on the points over `F̄` (the Fermat tree's
  `exists_iterate_frobenius_eq_smul_of_forall_nsmul_char_eq_zero`).
* On the `ℓ`-adic Tate module `T` of `σ` has trace `a` (`trace_frobenius_tateModule_eq_card_add_one_sub`) and
  `T² = aT − q` (`TraceFrobeniusTateModuleAux.rep_sq_sub_smul_add_eq_zero`), so `tr Tᵐ = sₘ`, the power sums of the roots
  of `X² − aX + q` (`trace_rep_pow`, the induction of `RH.CurveZeta.count_eq` for every finite field), and `T^N = c`
  (`rep_pow_eq_smul_one`): `s_N = 2c`, `s_{2N} = 2c²` (`exists_powerSum_eq`).
* Then the roots have `α^N = β^N` (`pow_eq_pow_of_powerSum`), `ζ = α/β` is a root of unity, and
  `ζ + ζ⁻¹ = (a² − 2q)/q` is a rational algebraic integer of absolute value at most `2` (Mathlib's
  `IsIntegral.exists_int_iff_exists_rat`): **`a² = (k + 2) q`, `|k| ≤ 2`** (`sq_eq_of_pow_eq_pow`, `trace_sq_of_noTorsion`).
* **`trace_sq_of_even`**: for `q = p^{2m}`, `p ≥ 5`, and `p ∣ a`: `a² ∈ {0, q, 4q}` (`2q`, `3q` are not squares).
* **`trace_eq_zero_of_odd`**: for `q = p^{2m+1}`, `p ≥ 5`, and `p ∣ a`: `a = 0`.
-/

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

noncomputable section

open WeierstrassCurve RH.CurveZeta

namespace RH.SupersingularQ

/-! ## Integer arithmetic -/

theorem sq_ne_two_mul_sq {a b : ℤ} (hb : Odd b) : a ^ 2 ≠ 2 * b ^ 2 := by
  intro h
  have ha : Even a := by
    have : Even (a ^ 2) := ⟨b ^ 2, by rw [h]; ring⟩
    exact (Int.even_pow.1 this).1
  obtain ⟨c, rfl⟩ := ha
  have hbc : b ^ 2 = 2 * c ^ 2 := by linarith [h, show (c + c) ^ 2 = 4 * c ^ 2 by ring]
  have hbe : Even (b ^ 2) := ⟨c ^ 2, by rw [hbc]; ring⟩
  exact (Int.not_even_iff_odd.2 hb) (Int.even_pow.1 hbe).1

theorem sq_ne_three_mul_sq {a b : ℤ} (hb : ¬ (3 : ℤ) ∣ b) : a ^ 2 ≠ 3 * b ^ 2 := by
  intro h
  have ha : (3 : ℤ) ∣ a := Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨b ^ 2, h⟩
  obtain ⟨c, rfl⟩ := ha
  have hbc : b ^ 2 = 3 * c ^ 2 := by linarith [h, show (3 * c) ^ 2 = 9 * c ^ 2 by ring]
  exact hb (Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨c ^ 2, hbc⟩)

/-- `a² ≠ u p^{2m+1}` for `p ∤ u`. -/
theorem sq_ne_mul_pow_odd {p : ℕ} (hp : p.Prime) {u : ℤ} (hu : ¬ (p : ℤ) ∣ u) :
    ∀ (m : ℕ) (a : ℤ), a ^ 2 ≠ u * (p : ℤ) ^ (2 * m + 1)
  | 0, a, h => by
    have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    have ha : (p : ℤ) ∣ a := hP.dvd_of_dvd_pow (n := 2) ⟨u, by rw [h]; ring⟩
    obtain ⟨c, rfl⟩ := ha
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have h' : (p : ℤ) * ((p : ℤ) * c ^ 2) = (p : ℤ) * u := by linear_combination h
    exact hu ⟨c ^ 2, (mul_left_cancel₀ hp0 h').symm⟩
  | m + 1, a, h => by
    have hP : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
    have ha : (p : ℤ) ∣ a := hP.dvd_of_dvd_pow (n := 2) ⟨u * (p : ℤ) ^ (2 * m + 2), by rw [h]; ring⟩
    obtain ⟨c, rfl⟩ := ha
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have h' : (p : ℤ) ^ 2 * c ^ 2 = (p : ℤ) ^ 2 * (u * (p : ℤ) ^ (2 * m + 1)) := by linear_combination h
    exact sq_ne_mul_pow_odd hp hu m c (mul_left_cancel₀ (pow_ne_zero 2 hp0) h')

/-! ## Roots of `X² − aX + q` with equal `N`-th powers -/

/-- **`s_N = 2c`, `s_{2N} = 2c²` force `α^N = β^N`.** -/
theorem pow_eq_pow_of_powerSum {a q c : ℤ} {N : ℕ} (h1 : powerSum a q N = 2 * c)
    (h2 : powerSum a q (2 * N) = 2 * c ^ 2) {α β : ℂ} (hs : α + β = a) (hm : α * β = q) :
    α ^ N = β ^ N := by
  have e1 := powerSum_eq hs hm N
  have e2 := powerSum_eq hs hm (2 * N)
  rw [h1] at e1
  rw [h2] at e2
  push_cast at e1 e2
  have hsq : (α ^ N - β ^ N) ^ 2 = 0 := by
    linear_combination (2 * (c : ℂ) + α ^ N + β ^ N) * e1 - 2 * e2
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hsq)

/-- **`α^N = β^N` gives `a² = (k + 2) q`, `|k| ≤ 2`**: `ζ = α/β` is a root of unity and `ζ + ζ⁻¹ = (a² − 2q)/q` is a
rational algebraic integer. -/
theorem sq_eq_of_pow_eq_pow {a q : ℤ} (hq : q ≠ 0) {α β : ℂ} (hs : α + β = a) (hm : α * β = q) {N : ℕ}
    (hN : 0 < N) (h : α ^ N = β ^ N) : ∃ k : ℤ, |k| ≤ 2 ∧ a ^ 2 = (k + 2) * q := by
  have hq' : (q : ℂ) ≠ 0 := Int.cast_ne_zero.2 hq
  have hα : α ≠ 0 := by rintro rfl; rw [zero_mul] at hm; exact hq' hm.symm
  have hβ : β ≠ 0 := by rintro rfl; rw [mul_zero] at hm; exact hq' hm.symm
  set ζ : ℂ := α / β with hζ
  have hζN : ζ ^ N = 1 := by rw [hζ, div_pow, h, div_self (pow_ne_zero _ hβ)]
  have hζ0 : ζ ≠ 0 := div_ne_zero hα hβ
  have hint : IsIntegral ℤ ζ := IsIntegral.of_pow hN (by rw [hζN]; exact isIntegral_one)
  have hinv : ζ⁻¹ = ζ ^ (N - 1) :=
    (eq_inv_of_mul_eq_one_right (by rw [← pow_succ', Nat.sub_add_cancel hN, hζN])).symm
  have hx : IsIntegral ℤ (ζ + ζ⁻¹) := hint.add (by rw [hinv]; exact hint.pow _)
  have hxq : ζ + ζ⁻¹ = (((a ^ 2 - 2 * q : ℤ) : ℚ) / (q : ℚ) : ℚ) := by
    push_cast
    rw [hζ, inv_div, ← hs, ← hm]
    field_simp
    ring
  obtain ⟨k, hk⟩ := (IsIntegral.exists_int_iff_exists_rat hx).1 ⟨_, hxq⟩
  have hnorm : ‖ζ‖ = 1 := by
    have : ‖ζ‖ ^ N = 1 := by rw [← norm_pow, hζN, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').1 this
  have hb : ‖ζ + ζ⁻¹‖ ≤ 2 := by
    calc ‖ζ + ζ⁻¹‖ ≤ ‖ζ‖ + ‖ζ⁻¹‖ := norm_add_le _ _
      _ = 2 := by rw [norm_inv, hnorm]; norm_num
  rw [hk, Complex.norm_intCast] at hb
  have hk2 : |k| ≤ 2 := by exact_mod_cast hb
  refine ⟨k, hk2, ?_⟩
  have hkq : ((k : ℚ) : ℂ) = ((((a ^ 2 - 2 * q : ℤ) : ℚ) / (q : ℚ) : ℚ) : ℂ) := by
    rw [← hxq, hk]; push_cast; rfl
  have hkq' : (k : ℚ) = ((a ^ 2 - 2 * q : ℤ) : ℚ) / (q : ℚ) := by exact_mod_cast hkq
  have hqQ : (q : ℚ) ≠ 0 := Int.cast_ne_zero.2 hq
  rw [eq_div_iff hqQ] at hkq'
  have : ((a ^ 2 : ℤ) : ℚ) = (((k + 2) * q : ℤ) : ℚ) := by push_cast at hkq' ⊢; linarith
  exact_mod_cast this

/-! ## The Tate module -/

section Tate

variable {F : Type} [Field F] [Fintype F] [DecidableEq (AlgebraicClosure F)]

/-- The `#F`-power Frobenius of `F̄`. -/
abbrev frob (F : Type) [Field F] [Fintype F] : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F :=
  FiniteField.frobeniusAlgEquivOfAlgebraic F (AlgebraicClosure F)

theorem frob_apply (x : AlgebraicClosure F) : frob F x = x ^ Fintype.card F :=
  FiniteField.frobeniusAlgEquivOfAlgebraic_apply F (AlgebraicClosure F) x

theorem card_torsion_tate (W : WeierstrassCurve F) [W.IsElliptic] (ℓ : ℕ) (hℓ : (ℓ : F) ≠ 0) (m : ℕ) :
    Nat.card (Submodule.torsionBy ℤ (Affine.baseChange W (AlgebraicClosure F)).Point ((ℓ ^ m : ℕ) : ℤ)) =
      (ℓ ^ m) ^ 2 := by
  have hℓK : (ℓ : AlgebraicClosure F) ≠ 0 := by
    rw [← map_natCast (algebraMap F (AlgebraicClosure F))]
    exact (map_ne_zero _).2 hℓ
  exact WeierstrassCurve.card_torsion_of_isAlgClosed (K := AlgebraicClosure F) W
    (by rw [Nat.cast_pow]; exact pow_ne_zero _ hℓK)

theorem trace_one_tate (W : WeierstrassCurve F) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : F) ≠ 0) :
    LinearMap.trace ℤ_[ℓ] (TateModule ℓ (Affine.baseChange W (AlgebraicClosure F)).Point) 1 = 2 := by
  have hcard := card_torsion_tate W ℓ hℓ
  haveI := TateModule.free hcard
  haveI := TateModule.finite hcard
  rw [LinearMap.trace_one, TateModule.finrank_eq_two hcard]
  norm_num

/-- **The traces of the powers of Frobenius on the Tate module are the power sums**: `tr Tᵐ = sₘ(a, q)`. -/
theorem trace_rep_pow (W : WeierstrassCurve F) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : F) ≠ 0) (m : ℕ) :
    LinearMap.trace ℤ_[ℓ] _ ((TateModule.rep ℓ (Affine.baseChange W (AlgebraicClosure F)).Point
        (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (frob F)) ^ m) =
      ((powerSum W.traceOfFrobenius (Fintype.card F) m : ℤ) : ℤ_[ℓ]) := by
  have hσ : ∀ x : AlgebraicClosure F, frob F x = x ^ Fintype.card F := frob_apply
  have hcard := card_torsion_tate W ℓ hℓ
  haveI := TateModule.free hcard
  haveI := TateModule.finite hcard
  have hrank := TateModule.finrank_eq_two hcard
  have hrel :=
    P2MW.S_WeierstrassCurve_trace_frobenius_tateModule_eq_card_add_one_sub.TraceFrobeniusTateModuleAux.rep_sq_sub_smul_add_eq_zero
      W (frob F) ℓ _ _
      (P2MW.S_WeierstrassCurve_trace_frobenius_tateModule_eq_card_add_one_sub.TraceFrobeniusTateModuleAux.frobCharEqOnPoints
        W (frob F) hσ)
  have htr1 := WeierstrassCurve.trace_frobenius_tateModule_eq_card_add_one_sub W (frob F) hσ ℓ hℓ
  have ha : W.traceOfFrobenius = (Fintype.card F : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ) := by
    unfold WeierstrassCurve.traceOfFrobenius WeierstrassCurve.card
    rw [Nat.card_eq_fintype_card (α := F)]
  set T := TateModule.rep ℓ (Affine.baseChange W (AlgebraicClosure F)).Point
    (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (frob F) with hT
  have h2 : T * T = (W.traceOfFrobenius : ℤ_[ℓ]) • T - ((Fintype.card F : ℕ) : ℤ_[ℓ]) • 1 := by
    rw [← sub_eq_zero, ha, ← hrel]
    push_cast
    abel
  have key : ∀ m, LinearMap.trace ℤ_[ℓ] _ (T ^ m) =
      ((powerSum W.traceOfFrobenius (Fintype.card F) m : ℤ) : ℤ_[ℓ]) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      match m, ih with
      | 0, _ => rw [pow_zero, LinearMap.trace_one, hrank]; simp [powerSum]
      | 1, _ => rw [pow_one, htr1, ha]; simp [powerSum]
      | m + 2, ih =>
        have hm : T ^ (m + 2) = (W.traceOfFrobenius : ℤ_[ℓ]) • T ^ (m + 1) -
            ((Fintype.card F : ℕ) : ℤ_[ℓ]) • T ^ m := by
          rw [show m + 2 = m + 1 + 1 by ring, pow_succ, show m + 1 = m + 1 from rfl, pow_succ, mul_assoc, h2,
            mul_sub, mul_smul_comm, mul_smul_comm, mul_one, ← pow_succ]
        rw [hm, map_sub, map_smul, map_smul, ih (m + 1) (by omega), ih m (by omega)]
        simp only [powerSum, smul_eq_mul]
        push_cast
        ring
  exact key m

/-- The Galois action is the iterate of `Point.map`. -/
theorem smul_eq_iterate (W : WeierstrassCurve F) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    ∀ (N : ℕ) (P : (Affine.baseChange W (AlgebraicClosure F)).Point),
      (σ ^ N) • P = (Affine.Point.map (W' := W) σ.toAlgHom)^[N] P
  | 0, P => by rw [pow_zero, one_smul]; rfl
  | N + 1, P => by
    rw [pow_succ, mul_smul, smul_eq_iterate W σ N, Function.iterate_succ_apply]
    rfl

/-- **`σ^N = [c]` on the points gives `T^N = c` on the Tate module.** -/
theorem rep_pow_eq_smul_one (W : WeierstrassCurve F) (ℓ : ℕ) [Fact ℓ.Prime]
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) {N : ℕ} {c : ℤ}
    (hN : ∀ P : (Affine.baseChange W (AlgebraicClosure F)).Point,
      (Affine.Point.map (W' := W) σ.toAlgHom)^[N] P = c • P) :
    (TateModule.rep ℓ (Affine.baseChange W (AlgebraicClosure F)).Point
        (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) σ) ^ N =
      (c : ℤ_[ℓ]) • (1 : Module.End ℤ_[ℓ] (TateModule ℓ (Affine.baseChange W (AlgebraicClosure F)).Point)) := by
  rw [← map_pow]
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext i
  rw [TateModule.rep_apply, LinearMap.smul_apply, Module.End.one_apply,
    P2MW.S_WeierstrassCurve_trace_frobenius_tateModule_eq_card_add_one_sub.TraceFrobeniusTateModuleAux.intCast_padicInt_smul_apply,
    smul_eq_iterate, hN]

/-- **A supersingular curve has `s_N = 2c` and `s_{2N} = 2c²`** for some `N > 0`, `c ∈ ℤ`. -/
theorem exists_powerSum_eq {p : ℕ} [Fact p.Prime] [CharP F p] (W : WeierstrassCurve F) [W.IsElliptic]
    (hss : ∀ P : (W.baseChange (AlgebraicClosure F)).toAffine.Point, p • P = 0 → P = 0) :
    ∃ N : ℕ, 0 < N ∧ ∃ c : ℤ, powerSum W.traceOfFrobenius (Fintype.card F) N = 2 * c ∧
      powerSum W.traceOfFrobenius (Fintype.card F) (2 * N) = 2 * c ^ 2 := by
  obtain ⟨N, hN0, c, hN⟩ := WeierstrassCurve.exists_iterate_frobenius_eq_smul_of_forall_nsmul_char_eq_zero
    (AlgebraicClosure F) p W (frob F).toAlgHom (fun x => frob_apply x) hss
  obtain ⟨ℓ, hpℓ, hℓ⟩ := Nat.exists_infinite_primes (p + 1)
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓF : (ℓ : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p]
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hℓ).1 h
    omega
  have hT := rep_pow_eq_smul_one W ℓ (frob F) hN
  have t1 := trace_rep_pow W ℓ hℓF N
  have t2 := trace_rep_pow W ℓ hℓF (2 * N)
  have hone := trace_one_tate W ℓ hℓF
  rw [hT, map_smul, hone, smul_eq_mul] at t1
  rw [pow_mul', hT, smul_pow, one_pow, map_smul, hone, smul_eq_mul] at t2
  refine ⟨N, hN0, c, ?_, ?_⟩
  · apply Int.cast_injective (α := ℤ_[ℓ])
    rw [← t1]
    push_cast
    ring
  · apply Int.cast_injective (α := ℤ_[ℓ])
    rw [← t2]
    push_cast
    ring

/-- **A supersingular curve over `𝔽_q` has `a² = (k + 2) q`, `|k| ≤ 2`.** -/
theorem trace_sq_of_noTorsion {p : ℕ} [Fact p.Prime] [CharP F p] (W : WeierstrassCurve F) [W.IsElliptic]
    (hss : ∀ P : (W.baseChange (AlgebraicClosure F)).toAffine.Point, p • P = 0 → P = 0) :
    ∃ k : ℤ, |k| ≤ 2 ∧ W.traceOfFrobenius ^ 2 = (k + 2) * Fintype.card F := by
  obtain ⟨N, hN, c, h1, h2⟩ := exists_powerSum_eq W hss
  obtain ⟨α, β, hs, hm⟩ := exists_roots W.traceOfFrobenius (Fintype.card F)
  exact sq_eq_of_pow_eq_pow (by exact_mod_cast Fintype.card_ne_zero) hs hm hN (pow_eq_pow_of_powerSum h1 h2 hs hm)

/-- **`p ∣ a(W)` gives `a² = (k + 2) q`, `|k| ≤ 2`.** -/
theorem trace_sq_of_dvd {p : ℕ} [Fact p.Prime] [CharP F p] (hp2 : p ≠ 2) (W : WeierstrassCurve F) [W.IsElliptic]
    (h : (p : ℤ) ∣ W.traceOfFrobenius) :
    ∃ k : ℤ, |k| ≤ 2 ∧ W.traceOfFrobenius ^ 2 = (k + 2) * Fintype.card F :=
  trace_sq_of_noTorsion W ((hasse_eq_zero_iff_noTorsion hp2 W).1 ((dvd_traceOfFrobenius_iff hp2 W).1 h))

/-- **The supersingular traces over `𝔽_{p^{2m}}`, `p ≥ 5`: `a² ∈ {0, q, 4q}`.** -/
theorem trace_sq_of_even {p : ℕ} [hp : Fact p.Prime] [CharP F p] (hp5 : 5 ≤ p) {n : ℕ}
    (hF : Fintype.card F = p ^ n) (hn : Even n) (W : WeierstrassCurve F) [W.IsElliptic]
    (h : (p : ℤ) ∣ W.traceOfFrobenius) :
    W.traceOfFrobenius ^ 2 = 0 ∨ W.traceOfFrobenius ^ 2 = (p : ℤ) ^ n ∨
      W.traceOfFrobenius ^ 2 = 4 * (p : ℤ) ^ n := by
  obtain ⟨k, hk, ha⟩ := trace_sq_of_dvd (by omega) W h
  rw [hF] at ha
  push_cast at ha
  obtain ⟨m, rfl⟩ := hn
  have hb : (p : ℤ) ^ (m + m) = ((p : ℤ) ^ m) ^ 2 := by ring
  have hodd : Odd ((p : ℤ) ^ m) := ((Int.odd_coe_nat p).2 (hp.out.odd_of_ne_two (by omega))).pow
  have h3 : ¬ (3 : ℤ) ∣ (p : ℤ) ^ m := by
    intro h3
    have h3' : (3 : ℤ) ∣ (p : ℤ) := Int.prime_three.dvd_of_dvd_pow h3
    have h3'' : 3 ∣ p := by exact_mod_cast h3'
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).1 h3''
    omega
  rcases abs_le.1 hk with ⟨hk1, hk2⟩
  interval_cases k
  · left; rw [ha]; ring
  · right; left; rw [ha]; ring
  · exact (sq_ne_two_mul_sq (a := W.traceOfFrobenius) hodd (by rw [ha, hb]; ring)).elim
  · exact (sq_ne_three_mul_sq (a := W.traceOfFrobenius) h3 (by rw [ha, hb]; ring)).elim
  · right; right; rw [ha]; ring

/-- **The supersingular traces over `𝔽_{p^{2m+1}}`, `p ≥ 5`, are `0`.** -/
theorem trace_eq_zero_of_odd {p : ℕ} [hp : Fact p.Prime] [CharP F p] (hp5 : 5 ≤ p) {n : ℕ}
    (hF : Fintype.card F = p ^ n) (hn : Odd n) (W : WeierstrassCurve F) [W.IsElliptic]
    (h : (p : ℤ) ∣ W.traceOfFrobenius) : W.traceOfFrobenius = 0 := by
  obtain ⟨k, hk, ha⟩ := trace_sq_of_dvd (by omega) W h
  rw [hF] at ha
  push_cast at ha
  obtain ⟨m, rfl⟩ := hn
  have hnd : ∀ u : ℤ, 0 < u → u < 5 → ¬ (p : ℤ) ∣ u := by
    intro u hu0 hu5 hd
    have := Int.le_of_dvd hu0 hd
    omega
  rcases abs_le.1 hk with ⟨hk1, hk2⟩
  interval_cases k
  · exact pow_eq_zero_iff (two_ne_zero) |>.1 (by rw [ha]; ring)
  · exact (sq_ne_mul_pow_odd hp.out (hnd 1 (by norm_num) (by norm_num)) m _ (by rw [ha]; ring)).elim
  · exact (sq_ne_mul_pow_odd hp.out (hnd 2 (by norm_num) (by norm_num)) m _ (by rw [ha]; ring)).elim
  · exact (sq_ne_mul_pow_odd hp.out (hnd 3 (by norm_num) (by norm_num)) m _ (by rw [ha]; ring)).elim
  · exact (sq_ne_mul_pow_odd hp.out (hnd 4 (by norm_num) (by norm_num)) m _ (by rw [ha]; ring)).elim

end Tate

end RH.SupersingularQ
