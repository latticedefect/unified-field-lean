import Vendor.Whole.Dec24.RankCircuitsRH.GaloisRH
import Vendor.Whole.Dec12.VonKoch.NFVonKoch

/-!
# Von Koch's converse over a Galois number field, from OpenAI's explicit formula

The record's von Mangoldt function of a number field, `Λ_K(n) = ∑ log N(P)` over the nonzero primes `P` with
`N(P)^k = n` (`RH.NFIdeals.vonMangoldtK`), is OpenAI's RankCircuits weight at prime powers: for Galois `K` and
`n = p^m`, `Λ_K(p^m) = von K (p, m) = [f_p ∣ m] f_p g_p log p` (`vonMangoldtK_pow`), and `Λ_K` vanishes off prime powers
(`vonMangoldtK_prime_pow`). So the record's `ψ_K(x)` is their `ψ_K(log x)` (`psi_galois_log`), and their bound
`|ψ_K(t) − eᵗ| ≤ C e^{t/2} (1 + t)²` under their `RH K` (`Zeta.psi_effective`) is the record's von Koch bound
`PsiBoundK K` (`psiBoundK_of_zetaRH`). With `RH K` from OpenAI's ERH (`rh_galois`) this proves `PsiBoundK K` and
`LcmBoundK K` for every Galois `K` (`psiBoundK_galois`, `lcmBoundK_galois`), the converse of the von Koch door
`RH.NFVonKoch.ne_zero_of_psiBoundK`. That door with an entire continuation of `(s − 1) ζ_K` gives back their `RH K`
(`zetaRH_of_psiBoundK`).
-/

set_option autoImplicit false

namespace RH.RankCircuitsRH

open OAI.NumberTheory.RankCircuits

variable (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]

/-- Every nonzero prime `P` of `𝓞_K` lies over a rational prime `p`, with `N(P) = p^{f_p}`, `f_p = ffac K p` the
common inertia degree of the primes above `p`. On the path it locates each term of `Λ_K` at one rational prime. -/
theorem prime_over {P : Ideal (NumberField.RingOfIntegers K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    ∃ p : Nat.Primes, P ∈ Zeta.Over K p ∧ Ideal.absNorm P = (p : ℕ) ^ Zeta.ffac K p := by
  obtain ⟨⟨p, Q⟩, hQ⟩ := Zeta.Pr.of_max P (hP.isMaximal h0)
  have hQ' : Q.val = P := hQ
  refine ⟨p, hQ' ▸ Q.property, ?_⟩
  rw [← hQ']
  exact Zeta.norm_over K p Q

/-- For a rational prime `p` and `m ≥ 1`, the record's `Λ_K(p^m)` is OpenAI's `von K (p, m)`: `f_p g_p log p` when
`f_p ∣ m`, and `0` otherwise. On the path it identifies the record's `ψ_K` with OpenAI's `ψ_K`. -/
theorem vonMangoldtK_pow (p : Nat.Primes) (m : ℕ+) :
    RH.NFIdeals.vonMangoldtK K ((p : ℕ) ^ (m : ℕ)) = Zeta.von K (p, m) := by
  have hiff (P : Ideal (NumberField.RingOfIntegers K)) :
      (P.IsPrime ∧ P ≠ ⊥ ∧ ∃ k, 1 ≤ k ∧ Ideal.absNorm P ^ k = (p : ℕ) ^ (m : ℕ)) ↔
        (P ∈ Zeta.Over K p ∧ Zeta.ffac K p ∣ (m : ℕ)) := by
    constructor
    · rintro ⟨hP, h0, k, hk, hn⟩
      obtain ⟨q, hq, hN⟩ := prime_over K hP h0
      rw [hN, ← pow_mul] at hn
      obtain ⟨hqp, hfk⟩ := Nat.Prime.pow_inj' q.property p.property
        (Nat.mul_ne_zero (Zeta.ffac_pos K q).ne' (by omega)) m.ne_zero hn
      have hqp' : q = p := Subtype.ext hqp
      subst hqp'
      exact ⟨hq, ⟨k, hfk.symm⟩⟩
    · rintro ⟨hP, k, hk⟩
      refine ⟨hP.1, Zeta.Pr.nz (⟨p, ⟨P, hP⟩⟩ : Zeta.Pr K), k, ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos k with h | h
        · rw [h, mul_zero] at hk
          exact absurd hk m.ne_zero
        · exact h
      · rw [Zeta.norm_over K p ⟨P, hP⟩, ← pow_mul, ← hk]
  unfold RH.NFIdeals.vonMangoldtK
  by_cases hd : Zeta.ffac K p ∣ (m : ℕ)
  · let e : Zeta.Over K p ≃ {P : Ideal (NumberField.RingOfIntegers K) //
        P.IsPrime ∧ P ≠ ⊥ ∧ ∃ k, 1 ≤ k ∧ Ideal.absNorm P ^ k = (p : ℕ) ^ (m : ℕ)} :=
      Equiv.subtypeEquivRight fun P ↦ ((hiff P).trans (and_iff_left hd)).symm
    rw [← finsum_comp_equiv e]
    have hterm (P : Zeta.Over K p) :
        Real.log (Ideal.absNorm (e P).1) = Zeta.ffac K p * Real.log (p : ℕ) := by
      change Real.log (Ideal.absNorm P.1) = _
      rw [Zeta.norm_over K p P, Nat.cast_pow, Real.log_pow]
    rw [finsum_congr hterm]
    have := Zeta.finite_over K p
    have := Fintype.ofFinite (Zeta.Over K p)
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card,
      Nat.card_coe_set_eq]
    simp only [Zeta.von, Zeta.coeff, DirSeries.PP.p, DirSeries.PP.k, if_pos hd, PNT.logp, Zeta.gfac]
    ring
  · have : IsEmpty {P : Ideal (NumberField.RingOfIntegers K) //
        P.IsPrime ∧ P ≠ ⊥ ∧ ∃ k, 1 ≤ k ∧ Ideal.absNorm P ^ k = (p : ℕ) ^ (m : ℕ)} :=
      ⟨fun P ↦ hd ((hiff P.1).mp P.2).2⟩
    rw [finsum_of_isEmpty]
    simp only [Zeta.von, Zeta.coeff, DirSeries.PP.p, DirSeries.PP.k, if_neg hd, zero_mul]

/-- The record's `Λ_K(n)` vanishes unless `n = p^m` with `p` prime and `m ≥ 1`. On the path it is the support half of
`psi_galois_log`. -/
theorem vonMangoldtK_prime_pow {n : ℕ} (h : RH.NFIdeals.vonMangoldtK K n ≠ 0) :
    ∃ (p : Nat.Primes) (m : ℕ+), (p : ℕ) ^ (m : ℕ) = n := by
  unfold RH.NFIdeals.vonMangoldtK at h
  by_contra hn
  push Not at hn
  apply h
  have : IsEmpty {P : Ideal (NumberField.RingOfIntegers K) //
      P.IsPrime ∧ P ≠ ⊥ ∧ ∃ k, 1 ≤ k ∧ Ideal.absNorm P ^ k = n} := by
    refine ⟨fun ⟨P, hP, h0, k, hk, hPn⟩ ↦ ?_⟩
    obtain ⟨q, -, hN⟩ := prime_over K hP h0
    rw [hN, ← pow_mul] at hPn
    exact hn q ⟨_, Nat.mul_pos (Zeta.ffac_pos K q) hk⟩ hPn
  exact finsum_of_isEmpty _

/-- `(p, k)` is in OpenAI's window `k log p ≤ log x` exactly when `p^k ≤ ⌊x⌋₊`. On the path it matches their prime-power
window with the record's `n ≤ x`. -/
theorem mem_through_log {x : ℝ} (hx : 0 < x) (q : DirSeries.PP) :
    q ∈ DirSeries.through (Real.log x) ↔ (q.1 : ℕ) ^ (q.2 : ℕ) ≤ ⌊x⌋₊ := by
  have hp : (0 : ℝ) < (q.1 : ℕ) := by exact_mod_cast q.1.property.pos
  rw [DirSeries.mem_through, DirSeries.PP.y, Nat.le_floor_iff hx.le, PNT.logp, ← Real.log_pow,
    Real.log_le_log_iff (by positivity) hx]
  push_cast
  rfl

/-- For Galois `K` and `x > 0`, OpenAI's `ψ_K(log x)` is the record's `ψ_K(x) = ∑_{n ≤ x} Λ_K(n)`
(`RH.NFIdeals.psiK`). On the path it reads `Zeta.psi_effective` as the record's von Koch bound for `K`. -/
theorem psi_galois_log {x : ℝ} (hx : 0 < x) : Zeta.psi K (Real.log x) = RH.NFIdeals.psiK K x := by
  rw [Zeta.psi, RH.NFIdeals.psiK]
  refine Finset.sum_bij_ne_zero (fun q _ _ ↦ (q.1 : ℕ) ^ (q.2 : ℕ)) ?_ ?_ ?_ ?_
  · intro q hq _
    rw [Finset.mem_Icc]
    exact ⟨Nat.one_le_iff_ne_zero.mpr (pow_pos q.1.property.pos _).ne', (mem_through_log hx q).mp hq⟩
  · intro q₁ _ _ q₂ _ _ h
    obtain ⟨hp, hk⟩ := Nat.Prime.pow_inj' q₁.1.property q₂.1.property q₁.2.ne_zero q₂.2.ne_zero h
    exact Prod.ext (Subtype.ext hp) (PNat.coe_injective hk)
  · intro n hn hΛ
    obtain ⟨p, m, rfl⟩ := vonMangoldtK_prime_pow K hΛ
    refine ⟨(p, m), (mem_through_log hx _).mpr (Finset.mem_Icc.mp hn).2, ?_, rfl⟩
    rw [← vonMangoldtK_pow K p m]
    exact hΛ
  · intro q _ _
    exact (vonMangoldtK_pow K q.1 q.2).symm

/-- OpenAI's `RH K` gives the record's von Koch bound for `K`: `|ψ_K(x) − x| ≤ C √x (log x)²` for all large `x`
(`RH.NFVonKoch.PsiBoundK`). On the path it is their `psi_effective K` at `t = log x`, read through `psi_galois_log`. -/
theorem psiBoundK_of_zetaRH (h : OAI.NumberTheory.RankCircuits.Zeta.RH K) : RH.NFVonKoch.PsiBoundK K := by
  obtain ⟨C, hC, hb⟩ := Zeta.psi_effective K h
  refine ⟨4 * C, Real.exp 1, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have ht : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact hx
  have hb' := hb (Real.log x) (by linarith)
  rw [psi_galois_log K hx0, Real.exp_log hx0] at hb'
  have hs : Real.exp (Real.log x / 2) = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]
    ring_nf
  rw [hs] at hb'
  have hsq : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have h4 : (1 + Real.log x) ^ 2 ≤ 4 * Real.log x ^ 2 := by nlinarith
  calc |RH.NFIdeals.psiK K x - x| ≤ C * Real.sqrt x * (1 + Real.log x) ^ 2 := hb'
    _ ≤ C * Real.sqrt x * (4 * Real.log x ^ 2) := by gcongr
    _ = 4 * C * Real.sqrt x * Real.log x ^ 2 := by ring

/-- Von Koch's bound for every Galois number field `K`, `|ψ_K(x) − x| ≤ C √x (log x)²`, from OpenAI's ERH through their
RankCircuits explicit formula. -/
theorem psiBoundK_galois : RH.NFVonKoch.PsiBoundK K := psiBoundK_of_zetaRH K (rh_galois K)

/-- Von Koch's bound in the `lcm` form for every Galois number field `K`: `|log N(lcm of the ideals of norm ≤ x) − x|
≤ C √x (log x)²`, through `RH.NFVonKoch.lcmBoundK_iff_psiBoundK`. -/
theorem lcmBoundK_galois : RH.NFVonKoch.LcmBoundK K :=
  (RH.NFVonKoch.lcmBoundK_iff_psiBoundK K).mpr (psiBoundK_galois K)

/-- The record's von Koch door for `K` with an entire continuation `g` of `(s − 1) ζ_K` (`g 1 ≠ 0`) gives OpenAI's
`RH K`: `g` has no zero on `Re s > ½` (`RH.NFVonKoch.ne_zero_of_psiBoundK`), `ξ_K = regular K · g` on `Re s > 0`
(`xi_eq_regular_mul`) and `ξ_K(1 − s) = ξ_K(s)`. On the path it is the converse of `psiBoundK_of_zetaRH`. -/
theorem zetaRH_of_psiBoundK (h : RH.NFVonKoch.PsiBoundK K) {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hg1 : g 1 ≠ 0)
    (hgz : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) :
    OAI.NumberTheory.RankCircuits.Zeta.RH K := fun w ↦ by
  obtain ⟨h0, h1⟩ := w.strip
  have hzero (z : ℂ) (hz : 1 / 2 < z.re) (hx : Zeta.xi K z = 0) : False := by
    have hz0 : 0 < z.re := by linarith
    rw [xi_eq_regular_mul K hg hgz hz0] at hx
    exact RH.NFVonKoch.ne_zero_of_psiBoundK K h g hg hg1 hgz z hz
      ((mul_eq_zero.mp hx).resolve_left (Zeta.regular_jet K hz0).nz)
  rcases lt_trichotomy w.z.re (1 / 2) with hl | he | hg'
  · exfalso
    refine hzero (1 - w.z) (by rw [Complex.sub_re, Complex.one_re]; linarith) ?_
    rw [Zeta.xi_symm]
    exact w.root
  · exact he
  · exact (hzero w.z hg' w.root).elim

end RH.RankCircuitsRH
