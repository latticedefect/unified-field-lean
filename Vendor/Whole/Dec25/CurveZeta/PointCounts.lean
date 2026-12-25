import Vendor.FLT.Theorems.Thm_WeierstrassCurve_trace_frobenius_tateModule_eq_card_add_one_sub
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_card_torsion_of_isAlgClosed

/-!
# The points of an elliptic curve over every `𝔽_{pⁿ}`

Tom, 2026-12-25: "Build the join. State ζ(s)ζ(s−1)/L(E,s) from point counts; zeros on ½, 3/2, poles on 1". This file is the
point-count half: for an elliptic curve `W` over `𝔽_p` and every `n ≥ 1`,

  `#W(𝔽_{pⁿ}) = pⁿ + 1 − (αⁿ + βⁿ)`,  `α + β = a_p = p + 1 − #W(𝔽_p)`,  `αβ = p`

(`count_eq`, `count_eq_complex`). This is the rationality of the zeta function of `W` over `𝔽_p` with numerator
`1 − a_p T + p T²`, the genus-one case of the Weil conjectures; the exponent of `p` in `pⁿ + 1` is the line `Re s = 1` of
`H¹`, `pⁿ` the line of `H²`, `1` the line of `H⁰`.

What is used, by name, from the Fermat tree (`Vendor/FLT`):
* `WeierstrassCurve.trace_frobenius_tateModule_eq_card_add_one_sub`: for `W` over a finite field `F` and the `#F`-power
  Frobenius `σ` of an algebraically closed `k ⊇ F`, the trace of `σ` on the `ℓ`-adic Tate module is `#F + 1 − #W(F)`.
* `TraceFrobeniusTateModuleAux.rep_sq_sub_smul_add_eq_zero`, `frobCharEqOnPoints` (in its solution file): on the Tate module
  `σ² − a σ + #F = 0` with `a = #F + 1 − #W(F)`.
* `WeierstrassCurve.card_torsion_of_isAlgClosed` (`#W[m] = m²` for `m` prime to the characteristic), `TateModule.free`,
  `TateModule.finite`, `TateModule.finrank_eq_two`.

What is new here.
* The Frobenius of `𝔽_{pⁿ}` on the Tate module of `W` over the algebraic closure `K` of `𝔽_{pⁿ}` is the `n`-th power of the
  Frobenius of `𝔽_p` (`rep_frobN`). Both curves, `W` over `𝔽_p` and its base change to `𝔽_{pⁿ}`, give one curve over `K`
  definitionally, so the two Tate modules are one module, and the two actions agree point by point (`frobN_smul`).
* So the trace of `σ₁ⁿ` is `pⁿ + 1 − #W(𝔽_{pⁿ})` (`trace_rep_pow`), and by `σ₁² = a σ₁ − p` the traces of the powers of `σ₁`
  follow the recursion `s_{m+2} = a s_{m+1} − p s_m`, `s_0 = 2` (rank two), `s_1 = a` (`powerSum`), whose terms are
  `αᵐ + βᵐ` (`powerSum_eq`).
-/

set_option autoImplicit false

open WeierstrassCurve

noncomputable section

namespace RH.CurveZeta

open scoped Classical

variable (p : ℕ) [Fact p.Prime]

/-- The power sums of the roots of `X² − a X + q`, by their recursion: `s₀ = 2`, `s₁ = a`, `s_{m+2} = a s_{m+1} − q s_m`. -/
def powerSum (a q : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => a
  | m + 2 => a * powerSum a q (m + 1) - q * powerSum a q m

/-- **`powerSum a q m = αᵐ + βᵐ`** for any `α, β` with `α + β = a`, `αβ = q`. -/
theorem powerSum_eq {a q : ℤ} {α β : ℂ} (hs : α + β = a) (hm : α * β = q) (m : ℕ) :
    (powerSum a q m : ℂ) = α ^ m + β ^ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ => norm_num [powerSum]
    | 1, _ => simp [powerSum, hs]
    | m + 2, ih =>
      rw [powerSum]; push_cast
      rw [ih (m + 1) (by omega), ih m (by omega), ← hs, ← hm]; ring

/-- `X² − a X + q` has two complex roots. -/
theorem exists_roots (a q : ℤ) : ∃ α β : ℂ, α + β = a ∧ α * β = q := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self ((a : ℂ) ^ 2 - 4 * q)
  refine ⟨((a : ℂ) + z) / 2, ((a : ℂ) - z) / 2, by ring, ?_⟩
  linear_combination (1 / 4 : ℂ) * hz

scoped instance instFintypeGaloisField (n : ℕ) : Fintype (GaloisField p n) := Fintype.ofFinite _

/-- The trace of Frobenius read off the count over `𝔽_p`: `a_p = p + 1 − #W(𝔽_p)`. -/
def trace (W : WeierstrassCurve (ZMod p)) : ℤ := p + 1 - Nat.card W.toAffine.Point

/-- The number of points of `W` over `𝔽_{pⁿ}`, the point at infinity included. -/
def count (W : WeierstrassCurve (ZMod p)) (n : ℕ) : ℕ :=
  Nat.card (W.baseChange (GaloisField p n)).toAffine.Point

section Frobenius

variable (n : ℕ)

local notation "Fq" => GaloisField p n
local notation "K" => AlgebraicClosure (GaloisField p n)

/-- The Frobenius `x ↦ xᵖ` of `K = 𝔽̄_{pⁿ}` over `𝔽_p`. -/
def frob₁ : Gal(K/ZMod p) := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K

/-- The Frobenius `x ↦ x^{pⁿ}` of `K` over `𝔽_{pⁿ}`. -/
def frobN : Gal(K/Fq) := FiniteField.frobeniusAlgEquivOfAlgebraic Fq K

theorem frob₁_pow_apply (m : ℕ) (x : K) : ((frob₁ p n) ^ m) x = x ^ (p ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, frob₁, FiniteField.frobeniusAlgEquivOfAlgebraic_apply, ZMod.card,
      ← pow_mul, pow_succ]

variable {n}

theorem frobN_apply (hn : n ≠ 0) (x : K) : (frobN p n) x = ((frob₁ p n) ^ n) x := by
  rw [frob₁_pow_apply, frobN, FiniteField.frobeniusAlgEquivOfAlgebraic_apply, Fintype.card_eq_nat_card,
    GaloisField.card p n hn]

/-- The Frobenius of `𝔽_{pⁿ}` moves every point of `W` over `K` as the `n`-th power of the Frobenius of `𝔽_p` does. -/
theorem frobN_smul (hn : n ≠ 0) (W : WeierstrassCurve (ZMod p))
    (P : (Affine.baseChange (W.baseChange Fq) K).Point) :
    frobN p n • P = ((frob₁ p n ^ n) • (show (Affine.baseChange W K).Point from P)) := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    congr 1
    · exact frobN_apply p hn x
    · exact frobN_apply p hn y

/-- **On the Tate module the Frobenius of `𝔽_{pⁿ}` is the `n`-th power of the Frobenius of `𝔽_p`.** -/
theorem rep_frobN (hn : n ≠ 0) (W : WeierstrassCurve (ZMod p)) (ℓ : ℕ) [Fact ℓ.Prime] :
    TateModule.rep ℓ (Affine.baseChange (W.baseChange Fq) K).Point Gal(K/Fq) (frobN p n) =
      (TateModule.rep ℓ (Affine.baseChange W K).Point Gal(K/ZMod p) (frob₁ p n)) ^ n := by
  rw [← map_pow]
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  funext i
  exact frobN_smul p hn W (x.1 i)

/-- The trace of the `n`-th power of the Frobenius of `𝔽_p` is `pⁿ + 1 − #W(𝔽_{pⁿ})`: the Fermat tree's trace formula over
`𝔽_{pⁿ}`, carried by `rep_frobN`. -/
theorem trace_rep_pow (hn : n ≠ 0) (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : (ℓ : ZMod p) ≠ 0) :
    LinearMap.trace ℤ_[ℓ] _ ((TateModule.rep ℓ (Affine.baseChange W K).Point Gal(K/ZMod p) (frob₁ p n)) ^ n) =
      (((p : ℤ) ^ n + 1 - (count p W n : ℤ) : ℤ) : ℤ_[ℓ]) := by
  have hℓ' : (ℓ : Fq) ≠ 0 := by
    rw [← map_natCast (algebraMap (ZMod p) Fq)]
    exact (map_ne_zero _).2 hℓ
  have := WeierstrassCurve.trace_frobenius_tateModule_eq_card_add_one_sub (F := Fq) (k := K) (W.baseChange Fq)
    (frobN p n) (fun x => FiniteField.frobeniusAlgEquivOfAlgebraic_apply Fq K x) ℓ hℓ'
  rw [Fintype.card_eq_nat_card, GaloisField.card p n hn] at this
  rw [← rep_frobN p hn W ℓ]
  push_cast at this ⊢
  exact this

end Frobenius

/-- **The points of an elliptic curve over every `𝔽_{pⁿ}`**: `#W(𝔽_{pⁿ}) = pⁿ + 1 − sₙ`, with `sₙ` the `n`-th power sum
of the roots of `X² − a_p X + p`, `a_p = p + 1 − #W(𝔽_p)`. -/
theorem count_eq (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] {n : ℕ} (hn : n ≠ 0) :
    (count p W n : ℤ) = (p : ℤ) ^ n + 1 - powerSum (trace p W) p n := by
  obtain ⟨ℓ, hpℓ, hℓ⟩ := Nat.exists_infinite_primes (p + 1)
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓp : (ℓ : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hℓ).1 h
    omega
  have hσ : ∀ x : AlgebraicClosure (GaloisField p n), frob₁ p n x = x ^ Fintype.card (ZMod p) :=
    fun x => FiniteField.frobeniusAlgEquivOfAlgebraic_apply _ _ x
  have hrel :=
    P2MW.S_WeierstrassCurve_trace_frobenius_tateModule_eq_card_add_one_sub.TraceFrobeniusTateModuleAux.rep_sq_sub_smul_add_eq_zero
      W (frob₁ p n) ℓ _ _
      (P2MW.S_WeierstrassCurve_trace_frobenius_tateModule_eq_card_add_one_sub.TraceFrobeniusTateModuleAux.frobCharEqOnPoints
        W (frob₁ p n) hσ)
  have hℓK : (ℓ : AlgebraicClosure (GaloisField p n)) ≠ 0 := by
    rw [← map_natCast (algebraMap (ZMod p) (AlgebraicClosure (GaloisField p n)))]
    exact (map_ne_zero _).2 hℓp
  have hcard : ∀ m : ℕ, Nat.card (Submodule.torsionBy ℤ (Affine.baseChange W (AlgebraicClosure (GaloisField p n))).Point
      ((ℓ ^ m : ℕ) : ℤ)) = (ℓ ^ m) ^ 2 := fun m =>
    WeierstrassCurve.card_torsion_of_isAlgClosed (K := AlgebraicClosure (GaloisField p n)) W
      (by rw [Nat.cast_pow]; exact pow_ne_zero _ hℓK)
  have := TateModule.free hcard
  have := TateModule.finite hcard
  have hrank := TateModule.finrank_eq_two hcard
  have htr1 := WeierstrassCurve.trace_frobenius_tateModule_eq_card_add_one_sub W (frob₁ p n) hσ ℓ hℓp
  set T := TateModule.rep ℓ (Affine.baseChange W (AlgebraicClosure (GaloisField p n))).Point
    Gal(AlgebraicClosure (GaloisField p n)/ZMod p) (frob₁ p n) with hT
  rw [ZMod.card] at hrel htr1
  have h2 : T * T = ((trace p W : ℤ) : ℤ_[ℓ]) • T - ((p : ℕ) : ℤ_[ℓ]) • 1 := by
    rw [← sub_eq_zero, trace]
    rw [← hrel]
    push_cast
    abel
  have key : ∀ m, LinearMap.trace ℤ_[ℓ] _ (T ^ m) = ((powerSum (trace p W) p m : ℤ) : ℤ_[ℓ]) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      match m, ih with
      | 0, _ => rw [pow_zero, LinearMap.trace_one, hrank]; simp [powerSum]
      | 1, _ => rw [pow_one, htr1, trace]; simp [powerSum]
      | m + 2, ih =>
        have hm : T ^ (m + 2) = ((trace p W : ℤ) : ℤ_[ℓ]) • T ^ (m + 1) - ((p : ℕ) : ℤ_[ℓ]) • T ^ m := by
          rw [show m + 2 = m + 1 + 1 by ring, pow_succ, show m + 1 = m + 1 from rfl, pow_succ, mul_assoc, h2,
            mul_sub, mul_smul_comm, mul_smul_comm, mul_one, ← pow_succ]
        rw [hm, map_sub, map_smul, map_smul, ih (m + 1) (by omega), ih m (by omega)]
        simp only [powerSum, smul_eq_mul]
        push_cast
        ring
  have htrn := trace_rep_pow p hn W ℓ hℓp
  rw [← hT, key n] at htrn
  have := Int.cast_injective (α := ℤ_[ℓ]) htrn
  omega

/-- **The same over `ℂ`**: `#W(𝔽_{pⁿ}) = pⁿ + 1 − αⁿ − βⁿ` for the two roots `α, β` of `X² − a_p X + p`. -/
theorem count_eq_complex (W : WeierstrassCurve (ZMod p)) [W.IsElliptic] {α β : ℂ} (hs : α + β = trace p W)
    (hm : α * β = p) {n : ℕ} (hn : n ≠ 0) :
    (count p W n : ℂ) = (p : ℂ) ^ n + 1 - (α ^ n + β ^ n) := by
  have h := congrArg (fun z : ℤ => (z : ℂ)) (count_eq p W hn)
  push_cast at h
  rw [h, powerSum_eq hs (by exact_mod_cast hm)]

end RH.CurveZeta
