import Vendor.Whole.Dec25.SymSqEntire.Shimura.GaussInterface
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Shimura's integral, the `n = 0` coefficient (piece 5 of `GaussInterface.lean`)

`zeroSeries : ZeroSeries`, that is `GaussTwist → OddValues → TwoPart → EisArithZero`: from the local data of the sums
`K(0, c)`, `ζ(4u) Z(0, u) = (1 + i)/4 · 2^{1−4u}/(1 − 2^{−4u}) · ζ(4u − 1)` on `Re u > 1`. The three local statements are
hypotheses inside the piece's own statement; nothing else is assumed.

## The route

* `g(0, m) = φ(m)` for `m` an odd square and `0` for every other odd `m` (`oddG_zero`), by induction on coprime prime powers.
* So for every `c > 0` with `4 ∣ c`, `K(0, c) = (1 + i)/2 · φ(c)` if `c` is a square and `0` if not (`gaussK_zero`): the
  `n = 0` sum sees only the squares, and there it counts the units.
* `c = (2M)²` and `φ(N²) = N φ(N)` give `Z(0, u) = (1 + i)/2 · E`, `E = ∑_M φ(2M) (2M)^{−4u}` (`eisZ_zero`).
* With `L = ∑ φ(n) n^{−s}`: `φ(2M) = φ(M)` or `2 φ(M)` as `M` is odd or even, so `E = 2^{−s}(L + E)` (`evenPart_eq`), and
  `ζ(s) L = ζ(s − 1)` from `∑_{d ∣ n} φ(d) = n` (`zeta_mul_totientSeries`). No Euler product is used.

## Numerical check (to stdout, 2026-12-25)

`K(0, c)` against `gaussK_zero` for all `c < 1300` with `4 ∣ c`: no failure. Both sides of `EisArithZero`, with `eisZ` in the
form of `eisZ_zero`, at `u = 1.2, 1.7, 1.3 + 0.4i`: differences `≤ 5·10⁻¹⁴`.

**Used by name.** `oddG`, `GaussTwist`, `OddValues`, `TwoPart`, `ZeroSeries`
(`Vendor/Whole/Dec25/SymSqEntire/Shimura/GaussInterface.lean`), `EisArithZero`, `one_sub_pcpow_ne_zero` (`EisArith.lean`,
same folder), `gaussK`, `eisZ` (`Interface.lean`, same folder); Mathlib's `Nat.sum_totient`,
`Nat.totient_gcd_mul_totient_mul`, `Nat.totient_two_mul_of_even`, `Nat.totient_two_mul_of_odd`, `LSeries_convolution'`,
`LSeries_one_eq_riemannZeta`, `Nat.recOnPosPrimePosCoprime`. **New**: the lemmas above and `zeroSeries`.
-/

set_option autoImplicit false
noncomputable section

namespace RH.GravityLaw.SymSqEntireProof.Shimura

open Complex Finset

namespace ZeroSeriesAux

/-! ## Squares -/

lemma isSquare_prime_pow_iff {p : ℕ} (hp : p.Prime) (k : ℕ) : IsSquare (p ^ k) ↔ Even k := by
  refine ⟨fun ⟨r, hr⟩ => ?_, fun h => h.isSquare_pow p⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact pow_ne_zero k hp.ne_zero (by simpa using hr)
  have h := congrArg (fun n => n.factorization p) hr
  simp only [Nat.factorization_mul hr0 hr0, hp.factorization_pow, Finsupp.add_apply, Finsupp.single_eq_same] at h
  exact ⟨_, h⟩

lemma isSquare_mul_iff_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    IsSquare (a * b) ↔ IsSquare a ∧ IsSquare b := by
  refine ⟨fun ⟨r, hr⟩ => ?_, fun ⟨ha, hb⟩ => ha.mul hb⟩
  have h1 : a * b = r ^ 2 := by rw [hr, sq]
  have h2 : b * a = r ^ 2 := by rw [mul_comm, h1]
  obtain ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 h) h1
  obtain ⟨e, he⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 h.symm) h2
  exact ⟨⟨d, by rw [hd, sq]⟩, ⟨e, by rw [he, sq]⟩⟩

lemma totient_mul_self (N : ℕ) : (N * N).totient = N * N.totient := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Nat.totient_gcd_mul_totient_mul N N
  rw [Nat.gcd_self] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.2 hN) (by rw [h]; ring)

/-! ## The local sums at `n = 0` -/

/-- `g(0, m) = φ(m)` if the odd `m` is a square, else `0`. -/
theorem oddG_zero (h1 : GaussTwist) (h2 : OddValues) (m : ℕ) (hm : Odd m) :
    oddG 0 m = if IsSquare m then (m.totient : ℂ) else 0 := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd hm (by decide)
  | one => simp [oddG, epsD]
  | prime_pow p k hp hk =>
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_odd_iff_even.2 ((Nat.even_pow.2 ⟨even_two, hk.ne'⟩))) hm
    rw [if_congr (isSquare_prime_pow_iff hp k) rfl rfl]
    rcases Nat.even_or_odd k with he | ho
    · obtain ⟨i, rfl⟩ : ∃ i, k = 2 * i + 2 := by
        obtain ⟨j, hj⟩ := he
        exact ⟨j - 1, by omega⟩
      rw [if_pos he, (h2 p hp hp2 0 i).2, if_pos (dvd_zero _), Nat.totient_prime_pow_succ hp]
      push_cast [hp.one_le]
      ring
    · obtain ⟨i, rfl⟩ := ho
      have hne : ¬ Even (2 * i + 1) := by simp
      rw [if_neg hne, (h2 p hp hp2 0 i).1, if_pos (dvd_zero _), Int.zero_ediv,
        jacobiSym.zero_left hp.one_lt]
      simp
  | coprime a b ha hb hab iha ihb =>
    obtain ⟨hao, hbo⟩ := Nat.odd_mul.1 hm
    rw [h1.2 0 a b hao hbo hab, iha hao, ihb hbo, if_congr (isSquare_mul_iff_of_coprime hab) rfl rfl,
      Nat.totient_mul hab]
    by_cases hA : IsSquare a <;> by_cases hB : IsSquare b <;> simp [hA, hB]

/-- `K(0, c) = (1 + i)/2 · φ(c)` if `c` is a square, else `0`, for `c > 0`, `4 ∣ c`. -/
theorem gaussK_zero (h1 : GaussTwist) (h2 : OddValues) (h3 : TwoPart) {c : ℕ} (hc : 0 < c) (h4 : 4 ∣ c) :
    gaussK 0 c = if IsSquare c then (1 + I) / 2 * (c.totient : ℂ) else 0 := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hc.ne'
  have ha : 2 ≤ a := by
    have hcop : Nat.Coprime (2 ^ 2) m := (Nat.coprime_two_left.2 hm).pow_left 2
    have : 2 ^ 2 ∣ 2 ^ a := hcop.dvd_of_dvd_mul_right (by simpa using h4)
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 this
  have hcop : Nat.Coprime (2 ^ a) m := (Nat.coprime_two_left.2 hm).pow_left a
  rw [h1.1 0 a m ha hm, h3.1 a ha, oddG_zero h1 h2 m hm, Nat.totient_mul hcop,
    Nat.totient_prime_pow Nat.prime_two (by omega)]
  have hiff : IsSquare (2 ^ a * m) ↔ Even a ∧ IsSquare m := by
    rw [isSquare_mul_iff_of_coprime hcop, isSquare_prime_pow_iff Nat.prime_two]
  by_cases hA : Even a <;> by_cases hB : IsSquare m <;> simp [hiff, hA, hB, mul_assoc]

/-! ## The series -/

/-- The even part of the totient series, `E(s) = ∑_M φ(2M) (2M)^{−s}`. -/
def evenPart (s : ℂ) : ℂ := ∑' M : ℕ, ((2 * M).totient : ℂ) * ((2 * M : ℕ) : ℂ) ^ (-s)

/-- `Z(0, u) = (1 + i)/2 · E(4u)`. -/
theorem eisZ_zero (h1 : GaussTwist) (h2 : OddValues) (h3 : TwoPart) (u : ℂ) :
    eisZ 0 u = (1 + I) / 2 * evenPart (4 * u) := by
  have hinj : Function.Injective (fun M : ℕ => (2 * M) * (2 * M)) := by
    intro a b hab
    have := Nat.mul_self_inj.1 hab
    omega
  unfold eisZ evenPart
  rw [← hinj.tsum_eq, ← tsum_mul_left]
  · refine tsum_congr fun M => ?_
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    have hN : ((2 * M : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * M ≠ 0)
    have h4 : 4 ∣ (2 * M) * (2 * M) := ⟨M * M, by ring⟩
    have hpos : 0 < (2 * M) * (2 * M) := by positivity
    rw [if_pos ⟨hpos, h4⟩, gaussK_zero h1 h2 h3 hpos h4, if_pos ⟨2 * M, rfl⟩, totient_mul_self]
    have hpow : (((2 * M) * (2 * M) : ℕ) : ℂ) ^ (-(1 / 2 + 2 * u)) * ((2 * M : ℕ) : ℂ) =
        ((2 * M : ℕ) : ℂ) ^ (-(4 * u)) := by
      rw [Nat.cast_mul (2 * M) (2 * M), natCast_mul_natCast_cpow, ← cpow_add _ _ hN]
      nth_rewrite 2 [← cpow_one ((2 * M : ℕ) : ℂ)]
      rw [← cpow_add _ _ hN]
      congr 1
      ring
    rw [← hpow, Nat.cast_mul (2 * M) (Nat.totient _)]
    ring
  · intro c hc
    rw [Function.mem_support] at hc
    by_cases h : 0 < c ∧ 4 ∣ c
    · rw [if_pos h, gaussK_zero h1 h2 h3 h.1 h.2] at hc
      by_cases hs : IsSquare c
      · obtain ⟨r, rfl⟩ := hs
        have h2r : 2 ∣ r := by
          have : 2 ∣ r * r := (by norm_num : 2 ∣ 4).trans h.2
          exact (Nat.prime_two.dvd_mul.1 this).elim id id
        obtain ⟨M, rfl⟩ := h2r
        exact ⟨M, rfl⟩
      · simp [hs] at hc
    · simp [h] at hc

/-- The totient series `L(s) = ∑ φ(n) n^{−s}`. -/
def totC (n : ℕ) : ℂ := (n.totient : ℂ)

lemma summable_totC {s : ℂ} (hs : 2 < s.re) : LSeriesSummable totC s := by
  refine LSeriesSummable_of_le_const_mul_rpow hs ⟨1, fun n _ => ?_⟩
  rw [totC, Complex.norm_natCast, show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one, one_mul]
  exact_mod_cast Nat.totient_le n

lemma summable_totC' {s : ℂ} (hs : 2 < s.re) : Summable fun n : ℕ => totC n * (n : ℂ) ^ (-s) :=
  (summable_totC hs).congr fun n => (LSeries.term_def₀ (by simp [totC]) s n)

lemma LSeries_totC (s : ℂ) : LSeries totC s = ∑' n : ℕ, totC n * (n : ℂ) ^ (-s) :=
  tsum_congr fun n => LSeries.term_def₀ (by simp [totC]) s n

/-- `ζ(s) ∑ φ(n) n^{−s} = ζ(s − 1)` for `Re s > 2`. -/
theorem zeta_mul_totientSeries {s : ℂ} (hs : 2 < s.re) :
    riemannZeta s * LSeries totC s = riemannZeta (s - 1) := by
  have hs1 : 1 < s.re := by linarith
  have hs2 : 1 < (s - 1).re := by simp; linarith
  rw [← LSeries_one_eq_riemannZeta hs1, ← LSeries_one_eq_riemannZeta hs2,
    ← LSeries_convolution' (LSeriesSummable_one_iff.2 hs1) (summable_totC hs)]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hconv : LSeries.convolution 1 totC n = (n : ℂ) := by
    rw [LSeries.convolution_def]
    simp only [Pi.one_apply, one_mul]
    rw [Nat.sum_divisorsAntidiagonal' (f := fun _ j => totC j)]
    unfold totC
    exact_mod_cast Nat.sum_totient n
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, hconv, cpow_sub _ _ hnC, cpow_one, Pi.one_apply]
  have : (n : ℂ) ^ s ≠ 0 := by simp [cpow_eq_zero_iff, hnC]
  field_simp

/-- `E(s) = 2^{−s} (L(s) + E(s))` for `Re s > 2`. -/
theorem evenPart_eq {s : ℂ} (hs : 2 < s.re) :
    evenPart s = (2 : ℂ) ^ (-s) * (LSeries totC s + evenPart s) := by
  have hinj : Function.Injective (fun M : ℕ => 2 * M) := fun a b h => by
    have : 2 * a = 2 * b := h
    omega
  have hS := summable_totC' hs
  -- the even part as a sum over all `n`
  have hev : evenPart s = ∑' n : ℕ, if Even n then totC n * (n : ℂ) ^ (-s) else 0 := by
    rw [← hinj.tsum_eq]
    · exact tsum_congr fun M => by simp [totC]
    · intro n hn
      rw [Function.mem_support] at hn
      by_cases h : Even n
      · obtain ⟨M, rfl⟩ := h
        exact ⟨M, by simp; ring⟩
      · simp [h] at hn
  have hSe : Summable fun n : ℕ => if Even n then totC n * (n : ℂ) ^ (-s) else 0 := by
    refine Summable.of_norm_bounded hS.norm fun n => ?_
    split_ifs
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  conv_rhs => rw [hev, LSeries_totC, ← hS.tsum_add hSe, ← tsum_mul_left]
  unfold evenPart
  refine tsum_congr fun M => ?_
  have hc : ((2 * M : ℕ) : ℂ) ^ (-s) = (2 : ℂ) ^ (-s) * (M : ℂ) ^ (-s) := by
    rw [Nat.cast_mul, natCast_mul_natCast_cpow, Nat.cast_ofNat]
  rw [hc]
  by_cases h : Even M
  · rw [if_pos h, Nat.totient_two_mul_of_even h]
    push_cast [totC]
    ring
  · rw [if_neg h, Nat.totient_two_mul_of_odd (Nat.not_even_iff_odd.1 h)]
    simp only [totC]
    ring

end ZeroSeriesAux

open ZeroSeriesAux in
/-- **Piece 5.** The `n = 0` coefficient from the local data. -/
theorem zeroSeries : ZeroSeries := by
  intro h1 h2 h3 u hu
  have hs : 2 < (4 * u).re := by simp; linarith
  have hden : 1 - (2 : ℂ) ^ (-(4 * u)) ≠ 0 := by
    simpa using one_sub_pcpow_ne_zero (p := 2) le_rfl (u := u) (by linarith)
  have hE : evenPart (4 * u) = (2 : ℂ) ^ (-(4 * u)) * LSeries totC (4 * u) / (1 - (2 : ℂ) ^ (-(4 * u))) := by
    rw [eq_div_iff hden]
    linear_combination evenPart_eq hs
  have h2p : (2 : ℂ) ^ (1 - 4 * u) = 2 * (2 : ℂ) ^ (-(4 * u)) := by
    rw [sub_eq_add_neg, cpow_add _ _ two_ne_zero, cpow_one]
  rw [eisZ_zero h1 h2 h3, hE, h2p, ← zeta_mul_totientSeries hs]
  ring

end RH.GravityLaw.SymSqEntireProof.Shimura

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.ZeroSeriesAux.gaussK_zero
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.ZeroSeriesAux.zeta_mul_totientSeries
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.zeroSeries
