import Vendor.FLT.Theorems.Thm_ModularCurve_ssJSetHasse_eq_image_legendreJ
import Vendor.FLT.Theorems.Thm_ModularCurve_ssJSet_eq_ssJSetHasse
import Vendor.Whole.Dec14.FreyStitch.FrobeniusTrace
import Vendor.Whole.Dec23.FltInputs.OggFrobenius

/-!
# Ogg on the curves, the `→` direction, by certificates

`RH.OggShtuka.OggCurves` says: over an algebraically closed field `κ` algebraic over `𝔽_p`, every supersingular curve
has `j^p = j` exactly when `p ∈ monsterPrimes`. Its `→` direction says that off the Monster primes some supersingular
curve over `κ` has `j^p ≠ j`. This file gives it at every prime `p ≤ 10000`, and at every prime given the certificate
statement `OggCertAbove 10000`.

* `SsCert p s t`: a computation in natural numbers mod `p`. Write `u` for a root of `X² − sX − t` and every element of
  `𝔽_p[u]` as `a u + b`. It checks that `X² − sX − t` has no root in `𝔽_p` (`certNoRoot`), that `u` is a root of the
  Deuring polynomial `∑ C(m, i)² X^i`, `m = (p − 1)/2` (`certDeuringZero`), and that the numerator
  `2⁸ (u² − u + 1)³` and the denominator `u² (u − 1)²` of `legendreJ u` are not proportional over `𝔽_p`
  (`certJNotFp`).
* `exists_supersingular_pow_ne_of_cert`: from `SsCert p s t`, over every algebraically closed `κ` of characteristic
  `p`, the curve `ofJ (legendreJ u)` is supersingular (the Fermat tree's `ssJSetHasse_eq_image_legendreJ` and
  `ssJSet_eq_ssJSetHasse`) and its `j` is not fixed by `x ↦ x^p` (the fixed points are `𝔽_p`, the record's
  `RH.FreyStitch.exists_algebraMap_eq_of_pow_eq`).
* `ogg_count_dir_of_cert`: so the `→` direction of `OggCurves` holds at `p`.
* `ssCert_37`, …, `ssCert_9973`: a certificate for each of the 1214 primes `p ≤ 10000` off the Monster list, each
  checked by the kernel (`decide +kernel`); `rowScan_certRows0`, …, `rowScan_certRows4`: every such prime has its row.
* `ogg_count_dir_of_le`: the `→` direction at every prime `p ≤ 10000`; `monster_of_containsSqrtNeg_of_le`: its reading
  in the rings, through Deuring.
* `OggCertAbove N`: a certificate exists at every prime `p > N` off the Monster list. With `OggCertAbove 10000`:
  `ogg_count_dir_of_certAbove` (the `→` direction at every prime), `oggCountDir_of_certAbove`,
  `monster_of_containsSqrtNeg_of_certAbove`, and `oggCurves_of_certAbove` (with the `←` direction, `OggCurves`).

On the proof path: `OggCurves` carries `OggRings` and its doors (`RH.HeckeMatchLevelOne.oggRings_of_curves`,
`RH.FltInputs.OggShtuka.oggRings_of_flt_of_curves`); the door from the rings to the Monster list,
`RH.OggShtuka.monster_of_containsSqrtNeg`, uses only the `→` direction (`monster_of_containsSqrtNeg_of_le`,
`monster_of_containsSqrtNeg_of_certAbove`).
-/

set_option autoImplicit false

open Polynomial ModularCurve
open scoped Quaternion
open QuaternionAlgebra

namespace RH.OggTheorem

/-! ## The certificate, in natural numbers mod `p` -/

/-- With `u² = s u + t`: the pair `(a, b)` stands for `a u + b`, and this is `u · (a u + b) = (a s + b) u + a t`,
coefficients reduced mod `p`. On the proof path: the step of the Deuring polynomial's evaluation at `u`. -/
def certMulX (p s t : ℕ) (z : ℕ × ℕ) : ℕ × ℕ :=
  ((z.1 * s + z.2) % p, (z.1 * t) % p)

/-- With `u² = s u + t`: the product `(a u + b)(c u + d) = (a c s + a d + b c) u + (a c t + b d)`, coefficients
reduced mod `p`. On the proof path: the numerator and denominator of `legendreJ u` as `a u + b`. -/
def certMul (p s t : ℕ) (z w : ℕ × ℕ) : ℕ × ℕ :=
  ((z.1 * w.1 % p * s + z.1 * w.2 + z.2 * w.1) % p, (z.1 * w.1 % p * t + z.2 * w.2) % p)

/-- The running sum `∑_{i < k} C(m, i)² u^i`: at step `k`, `c` is `C(m, k)`, `P` is `u^k` and `S` the sum so far; the
next binomial coefficient is `C(m, k) (m − k)/(k + 1)`. On the proof path: the Deuring polynomial at `u`. -/
def certDeuringLoop (p s t m : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, _, _, S => S
  | n + 1, k, c, P, S =>
      certDeuringLoop p s t m n (k + 1) (c * (m - k) / (k + 1)) (certMulX p s t P)
        ((S.1 + (c % p) ^ 2 % p * P.1) % p, (S.2 + (c % p) ^ 2 % p * P.2) % p)

/-- `X² − sX − t` has no root among `0, …, p − 1` mod `p`. On the proof path: `u ∉ 𝔽_p`. -/
def certNoRoot (p s t : ℕ) : Bool :=
  (List.range p).all fun r => (r * r) % p != (s * r + t) % p

/-- The Deuring polynomial `∑_{i ≤ m} C(m, i)² X^i`, `m = (p − 1)/2`, vanishes at `u`. On the proof path: `legendreJ u`
is a supersingular `j`. -/
def certDeuringZero (p s t : ℕ) : Bool :=
  certDeuringLoop p s t ((p - 1) / 2) ((p - 1) / 2 + 1) 0 1 (0, 1) (0, 0) == (0, 0)

/-- `(u² − u + 1)³` as `a u + b`. On the proof path: the numerator of `legendreJ u`, up to `2⁸`. -/
def certJNum (p s t : ℕ) : ℕ × ℕ :=
  certMul p s t ((s + (p - 1)) % p, (t + 1) % p)
    (certMul p s t ((s + (p - 1)) % p, (t + 1) % p) ((s + (p - 1)) % p, (t + 1) % p))

/-- `u² (u − 1)²` as `a u + b`. On the proof path: the denominator of `legendreJ u`. -/
def certJDen (p s t : ℕ) : ℕ × ℕ :=
  certMul p s t (certMul p s t (1, 0) (1, 0)) (certMul p s t (1, p - 1) (1, p - 1))

/-- `2⁸ (u² − u + 1)³ = a u + b` and `u² (u − 1)² = c u + d` with `a d ≢ b c` mod `p`. On the proof path: since
`u ∉ 𝔽_p`, it says `legendreJ u ∉ 𝔽_p`. -/
def certJNotFp (p s t : ℕ) : Bool :=
  (256 * (certJNum p s t).1 * (certJDen p s t).2) % p !=
    (256 * (certJNum p s t).2 * (certJDen p s t).1) % p

/-- **The certificate at `p`.** `X² − sX − t` has no root in `𝔽_p`, its root `u` is a root of the Deuring polynomial,
and `legendreJ u ∉ 𝔽_p`. On the proof path: it gives a supersingular curve with `j^p ≠ j`
(`exists_supersingular_pow_ne_of_cert`), the `→` direction of `OggCurves` at `p`. -/
def SsCert (p s t : ℕ) : Bool :=
  certNoRoot p s t && certDeuringZero p s t && certJNotFp p s t

/-! ## The certificate read in a field of characteristic `p` -/

section Field

variable {κ : Type*} [Field κ] {p : ℕ} [CharP κ p] {s t : ℕ} {u : κ}

/-- The pair `(a, b)` read as `a u + b`. On the proof path: it carries the certificate's arithmetic into `κ`. -/
def certEval (u : κ) (z : ℕ × ℕ) : κ :=
  (z.1 : κ) * u + z.2

/-- In characteristic `p`, `((n mod p : ℕ) : κ) = n`. On the proof path: the certificate reduces mod `p`. -/
theorem natCast_mod_char (n : ℕ) : ((n % p : ℕ) : κ) = n :=
  (CharP.cast_eq_mod κ p n).symm

/-- `certMulX` is multiplication by `u`. On the proof path: the Deuring polynomial at `u`. -/
theorem certEval_mulX (hu : u ^ 2 = s * u + t) (z : ℕ × ℕ) :
    certEval u (certMulX p s t z) = u * certEval u z := by
  simp only [certEval, certMulX, natCast_mod_char, Nat.cast_add, Nat.cast_mul]
  linear_combination (-(z.1 : κ)) * hu

/-- `certMul` is multiplication in `κ`. On the proof path: `legendreJ u` as `a u + b`. -/
theorem certEval_mul (hu : u ^ 2 = s * u + t) (z w : ℕ × ℕ) :
    certEval u (certMul p s t z w) = certEval u z * certEval u w := by
  simp only [certEval, certMul, natCast_mod_char, Nat.cast_add, Nat.cast_mul]
  linear_combination (-((z.1 : κ) * w.1)) * hu

/-- **The loop computes the sum.** From `c = C(m, k)`, `P = u^k` and `S = ∑_{i < k} C(m, i)² u^i`, `n` more steps give
`∑_{i < k + n} C(m, i)² u^i`. On the proof path: the Deuring polynomial at `u`. -/
theorem certEval_deuringLoop (hu : u ^ 2 = s * u + t) (m : ℕ) :
    ∀ (n k c : ℕ) (P S : ℕ × ℕ), c = m.choose k → certEval u P = u ^ k →
      certEval u S = ∑ i ∈ Finset.range k, ((m.choose i : ℕ) : κ) ^ 2 * u ^ i →
      certEval u (certDeuringLoop p s t m n k c P S) =
        ∑ i ∈ Finset.range (k + n), ((m.choose i : ℕ) : κ) ^ 2 * u ^ i := by
  intro n
  induction n with
  | zero => intro k c P S _ _ hS; simpa [certDeuringLoop] using hS
  | succ n ih =>
    intro k c P S hc hP hS
    rw [certDeuringLoop, show k + (n + 1) = (k + 1) + n by omega]
    apply ih
    · rw [hc]
      exact Nat.div_eq_of_eq_mul_left (Nat.succ_pos k) (Nat.choose_succ_right_eq m k).symm
    · rw [certEval_mulX hu, hP, pow_succ']
    · rw [Finset.sum_range_succ, ← hS, ← hP, hc]
      simp only [certEval, natCast_mod_char, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
      ring

omit [CharP κ p] in
/-- The Deuring polynomial mapped to `κ`, at `u`: `∑_{i ≤ m} C(m, i)² u^i`, `m = (q − 1)/2`. On the proof path: the
polynomial whose roots give the supersingular `j` through `legendreJ`. -/
theorem eval_map_deuringPolynomial (q : ℕ) (u : κ) :
    ((deuringPolynomial q).map (Int.castRingHom κ)).eval u =
      ∑ i ∈ Finset.range ((q - 1) / 2 + 1), ((((q - 1) / 2).choose i : ℕ) : κ) ^ 2 * u ^ i := by
  simp [deuringPolynomial, Polynomial.map_sum, Polynomial.eval_finsetSum]

/-- **The Deuring polynomial vanishes at `u`.** From `certDeuringZero p s t` and `u² = s u + t`. On the proof path:
`legendreJ u` is a supersingular `j`. -/
theorem eval_deuringPolynomial_eq_zero_of_cert (hu : u ^ 2 = s * u + t)
    (h : certDeuringZero p s t = true) :
    ((deuringPolynomial p).map (Int.castRingHom κ)).eval u = 0 := by
  rw [eval_map_deuringPolynomial]
  have hz : certDeuringLoop p s t ((p - 1) / 2) ((p - 1) / 2 + 1) 0 1 (0, 1) (0, 0) = (0, 0) := by
    simpa [certDeuringZero] using h
  have := certEval_deuringLoop (p := p) hu ((p - 1) / 2) ((p - 1) / 2 + 1) 0 1 (0, 1) (0, 0)
    (by simp) (by simp [certEval]) (by simp [certEval])
  rw [hz, zero_add] at this
  simpa [certEval] using this.symm

/-- **No root in `𝔽_p`.** From `certNoRoot p s t`: no `r : ℕ` has `(r : κ)² = s r + t`. On the proof path: `u ∉ 𝔽_p`. -/
theorem natCast_sq_ne_of_certNoRoot (h : certNoRoot p s t = true) (hp : 0 < p) (r : ℕ) :
    (r : κ) ^ 2 ≠ s * r + t := by
  intro hr
  have hlt : r % p < p := Nat.mod_lt r hp
  have hall := List.all_eq_true.1 h (r % p) (List.mem_range.2 hlt)
  have hc : ((r % p * (r % p) : ℕ) : κ) = ((s * (r % p) + t : ℕ) : κ) := by
    push_cast [natCast_mod_char]
    rw [← sq, hr]
  rw [CharP.natCast_eq_natCast κ p] at hc
  exact (bne_iff_ne.1 hall) hc

omit [CharP κ p] in
/-- The image of `z : ZMod p` in `κ` is the natural number `z.val`. On the proof path: elements of `𝔽_p` in `κ` are
natural numbers, which the certificate tests. -/
theorem algebraMap_zmod_eq_natCast [NeZero p] [Algebra (ZMod p) κ] (z : ZMod p) :
    algebraMap (ZMod p) κ z = ((z.val : ℕ) : κ) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z]
  exact map_natCast _ _

/-- **`legendreJ u` is not fixed by `x ↦ x^p`.** From `u² = s u + t`, `certNoRoot` and `certJNotFp`. If `legendreJ u`
were in `𝔽_p`, `2⁸ (u² − u + 1)³ = c u² (u − 1)²` would put `u` in `𝔽_p` or make the two pairs proportional. On the proof
path: the supersingular curve of `exists_supersingular_pow_ne_of_cert` has `j^p ≠ j`. -/
theorem legendreJ_pow_ne_of_cert [Fact p.Prime] [Algebra (ZMod p) κ] (hu : u ^ 2 = s * u + t)
    (hroot : certNoRoot p s t = true) (hj : certJNotFp p s t = true) :
    legendreJ u ^ p ≠ legendreJ u := by
  intro hfix
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hnr := natCast_sq_ne_of_certNoRoot (κ := κ) hroot hp0
  have hu_not : ∀ z : ZMod p, algebraMap (ZMod p) κ z ≠ u := by
    intro z hz
    apply hnr z.val
    rw [← algebraMap_zmod_eq_natCast, hz]
    exact hu
  have hu0 : u ≠ 0 := fun h => hu_not 0 (by rw [map_zero, h])
  have hu1 : u ≠ 1 := fun h => hu_not 1 (by rw [map_one, h])
  obtain ⟨c, hc⟩ := RH.FreyStitch.exists_algebraMap_eq_of_pow_eq (p := p) _ hfix
  set C := algebraMap (ZMod p) κ c with hC
  have hden : u ^ 2 * (u - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hu0) (pow_ne_zero _ (sub_ne_zero.2 hu1))
  have heq : 2 ^ 8 * (u ^ 2 - u + 1) ^ 3 = C * (u ^ 2 * (u - 1) ^ 2) := by
    rw [hc, legendreJ, div_mul_cancel₀ _ hden]
  have hp1 : 1 ≤ p := hp0
  have hQ : certEval u (((s + (p - 1)) % p, (t + 1) % p) : ℕ × ℕ) = u ^ 2 - u + 1 := by
    simp only [certEval, natCast_mod_char, Nat.cast_add, Nat.cast_sub hp1, CharP.cast_eq_zero,
      Nat.cast_one]
    linear_combination (-1 : κ) * hu
  have hL : certEval u ((1, 0) : ℕ × ℕ) = u := by simp [certEval]
  have hL1 : certEval u ((1, p - 1) : ℕ × ℕ) = u - 1 := by
    simp only [certEval, Nat.cast_one, Nat.cast_sub hp1, CharP.cast_eq_zero, one_mul]
    ring
  have hN : certEval u (certJNum p s t) = (u ^ 2 - u + 1) ^ 3 := by
    rw [certJNum, certEval_mul hu, certEval_mul hu, hQ]
    ring
  have hD : certEval u (certJDen p s t) = u ^ 2 * (u - 1) ^ 2 := by
    rw [certJDen, certEval_mul hu, certEval_mul hu, certEval_mul hu, hL, hL1]
    ring
  set N := certJNum p s t with hNdef
  set D := certJDen p s t with hDdef
  rw [certEval] at hN hD
  have key : (256 * (N.1 : κ) - C * D.1) * u = C * D.2 - 256 * N.2 := by
    linear_combination 256 * hN - C * hD + heq
  by_cases hA : 256 * (N.1 : κ) - C * D.1 = 0
  · have hB : C * D.2 - 256 * (N.2 : κ) = 0 := by rw [← key, hA, zero_mul]
    have h2 : ((256 * N.1 * D.2 : ℕ) : κ) = ((256 * N.2 * D.1 : ℕ) : κ) := by
      push_cast
      linear_combination (D.2 : κ) * hA + (D.1 : κ) * hB
    rw [CharP.natCast_eq_natCast κ p] at h2
    exact (bne_iff_ne.1 hj) h2
  · have hu_eq : u = (C * D.2 - 256 * N.2) / (256 * (N.1 : κ) - C * D.1) := by
      rw [eq_div_iff hA, mul_comm]
      exact key
    apply hu_not ((c * (D.2 : ZMod p) - 256 * (N.2 : ZMod p)) /
      (256 * (N.1 : ZMod p) - c * (D.1 : ZMod p)))
    rw [hu_eq, map_div₀, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, map_natCast,
      map_natCast, map_natCast, map_natCast, map_ofNat]

end Field

/-! ## A supersingular curve with `j^p ≠ j` from a certificate -/

/-- **A supersingular curve off `𝔽_p`.** From `SsCert p s t` (`p ≠ 2`), over every algebraically closed `κ` of
characteristic `p` there is an elliptic curve `X` with no nonzero point killed by `p` and `X.j ^ p ≠ X.j`: `X` is
`ofJ (legendreJ u)` for a root `u` of `X² − sX − t`. On the proof path: it is the `→` direction of `OggCurves` at `p`. -/
theorem exists_supersingular_pow_ne_of_cert (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (κ : Type*) [Field κ]
    [IsAlgClosed κ] [DecidableEq κ] [CharP κ p] [Algebra (ZMod p) κ] {s t : ℕ}
    (hc : SsCert p s t = true) :
    ∃ (X : WeierstrassCurve κ) (_ : X.IsElliptic), (∀ P : X.toAffine.Point, p • P = 0 → P = 0) ∧
      X.j ^ p ≠ X.j := by
  simp only [SsCert, Bool.and_eq_true] at hc
  obtain ⟨⟨hroot, hdeu⟩, hj⟩ := hc
  have hdeg : (X ^ 2 - C (s : κ) * X - C (t : κ)).degree = 2 := by compute_degree!
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root (X ^ 2 - C (s : κ) * X - C (t : κ)) (by rw [hdeg]; decide)
  have hu' : u ^ 2 = s * u + t := by
    simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at hu
    linear_combination hu
  have hH := eval_deuringPolynomial_eq_zero_of_cert hu' hdeu
  have hmem : legendreJ u ∈ ssJSet p κ := by
    rw [ssJSet_eq_ssJSetHasse p hp2 κ, ssJSetHasse_eq_image_legendreJ p hp2 κ]
    exact ⟨u, hH, rfl⟩
  refine ⟨WeierstrassCurve.ofJ (legendreJ u), inferInstance, ?_, ?_⟩
  · exact mem_ssJSet_iff.1 hmem _ (WeierstrassCurve.ofJ_j _)
  · rw [WeierstrassCurve.ofJ_j]
    exact legendreJ_pow_ne_of_cert hu' hroot hj

/-- **The `→` direction of Ogg at a prime with a certificate.** If every supersingular curve over `κ` has `j^p = j` and
`SsCert p s t` holds, then `p ∈ monsterPrimes`. On the proof path: the `→` direction of `RH.OggShtuka.OggCurves` at `p`. -/
theorem ogg_count_dir_of_cert (p : ℕ) [Fact p.Prime] (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    [CharP κ p] [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ] {s t : ℕ}
    (hc : SsCert p s t = true)
    (h : ∀ (X : WeierstrassCurve κ) [X.IsElliptic], (∀ P : X.toAffine.Point, p • P = 0 → P = 0) →
      X.j ^ p = X.j) :
    p ∈ RH.Thesis.PackingMass.monsterPrimes := by
  by_cases hp2 : p = 2
  · subst hp2
    simp [RH.Thesis.PackingMass.monsterPrimes]
  obtain ⟨X, hX, hss, hne⟩ := exists_supersingular_pow_ne_of_cert p hp2 κ hc
  exact absurd (h X hss) hne

/-! ## The certificates up to 10000 -/

/-- The fifteen Monster primes as a list. On the proof path: the scan skips them. -/
def monsterList : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71]

/-- `monsterPrimes` and `monsterList` have the same members. On the proof path: the scan reads `monsterPrimes`. -/
theorem mem_monsterPrimes_iff_mem_monsterList (n : ℕ) :
    n ∈ RH.Thesis.PackingMass.monsterPrimes ↔ n ∈ monsterList := by
  simp [RH.Thesis.PackingMass.monsterPrimes, monsterList]

/-- The primes below 100. On the proof path: trial division by them decides primality up to `10000`. -/
def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

/-- Trial division of `n` by the members `q` of a list, in order: `true` at the first `q` with `n < q²`, `false` at the
first `q` dividing `n`. On the proof path: the scan's test of primality. -/
def trialAux (n : ℕ) : List ℕ → Bool
  | [] => true
  | q :: qs => bif Nat.blt n (q * q) then true else bif Nat.beq (n % q) 0 then false else trialAux n qs

/-- `2 ≤ n` and trial division by `smallPrimes` finds no factor. For `n ≤ 10000` it is primality. On the proof path:
the scan asks for a certificate at every `n ≤ 10000` that passes. -/
def trialPrime (n : ℕ) : Bool :=
  Nat.ble 2 n && trialAux n smallPrimes

/-- A prime passes trial division by any list of numbers `≥ 2`. On the proof path: the scan asks for a certificate at
every prime. -/
theorem trialAux_of_prime {n : ℕ} (hn : n.Prime) :
    ∀ qs : List ℕ, (∀ q ∈ qs, 2 ≤ q) → trialAux n qs = true
  | [], _ => rfl
  | q :: qs, h => by
    have hq : 2 ≤ q := h q List.mem_cons_self
    rw [trialAux]
    cases hlt : Nat.blt n (q * q) with
    | true => rfl
    | false =>
      have hle : q * q ≤ n := Nat.not_lt.1 fun hc => by rw [Nat.blt_eq.mpr hc] at hlt; cases hlt
      cases hb : Nat.beq (n % q) 0 with
      | true =>
        exfalso
        have hdvd : q ∣ n := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)
        rcases hn.eq_one_or_self_of_dvd q hdvd with h1 | h1
        · omega
        · subst h1
          have := Nat.mul_le_mul_right q hq
          omega
      | false =>
        simpa using trialAux_of_prime hn qs fun q' hq' => h q' (List.mem_cons_of_mem _ hq')

/-- A prime passes `trialPrime`. On the proof path: the scan asks for a certificate at every prime. -/
theorem trialPrime_of_prime {n : ℕ} (hn : n.Prime) : trialPrime n = true := by
  simp only [trialPrime, Bool.and_eq_true, Nat.ble_eq]
  exact ⟨hn.two_le, trialAux_of_prime hn smallPrimes (by decide)⟩

/-- A row of the certificate table: `p`, `s`, `t` and the kernel's check of `SsCert p s t`. On the proof path: the
certificate at one prime. -/
structure CertRow where
  /-- The prime. -/
  p : ℕ
  /-- The trace `u + u^p` of the root `u`. -/
  s : ℕ
  /-- The negated norm `−u^{p+1}` of the root `u`. -/
  t : ℕ
  /-- The certificate at `p`. -/
  ok : SsCert p s t = true

/-- The scan from `n`, for `fuel` steps: at each `n` that passes `trialPrime` and is off the Monster list, the next row
of the table is the row of `n`. On the proof path: every prime off the Monster list has its row. -/
def rowScan : ℕ → ℕ → List CertRow → Bool
  | 0, _, _ => true
  | fuel + 1, n, rows =>
    bif trialPrime n && !(monsterList.contains n) then
      match rows with
      | r :: rest => r.p == n && rowScan fuel (n + 1) rest
      | [] => false
    else rowScan fuel (n + 1) rows

/-- **A passing scan gives a certificate at every prime it covers off the Monster list.** On the proof path: from the
kernel's checks to `SsCert` at each prime `p ≤ 10000`. -/
theorem exists_cert_of_rowScan : ∀ (fuel n : ℕ) (rows : List CertRow), rowScan fuel n rows = true →
    ∀ q, n ≤ q → q < n + fuel → q.Prime → q ∉ RH.Thesis.PackingMass.monsterPrimes →
      ∃ s t, SsCert q s t = true := by
  intro fuel
  induction fuel with
  | zero => intro n rows _ q h1 h2; omega
  | succ fuel ih =>
    intro n rows h q hnq hq hqp hqm
    rw [rowScan.eq_def] at h
    cases hb : (trialPrime n && !(monsterList.contains n)) with
    | false =>
      simp only [hb, cond_false] at h
      rcases Nat.eq_or_lt_of_le hnq with rfl | hlt
      · exfalso
        simp only [trialPrime_of_prime hqp, Bool.true_and, Bool.not_eq_false', List.contains_iff_mem] at hb
        exact hqm ((mem_monsterPrimes_iff_mem_monsterList _).2 hb)
      · exact ih (n + 1) rows h q hlt (by omega) hqp hqm
    | true =>
      simp only [hb, cond_true] at h
      match rows, h with
      | r :: rest, h =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hr, hrest⟩ := h
        rcases Nat.eq_or_lt_of_le hnq with rfl | hlt
        · exact ⟨r.s, r.t, hr ▸ r.ok⟩
        · exact ih (n + 1) rest hrest q hlt (by omega) hqp hqm
      | [], h => exact absurd h (by simp)

set_option Elab.async false

/-! ### The certificate at each prime off the Monster list up to 10000

`ssCert_p : SsCert p s t = true`, one theorem for each of the 1214 primes `37 ≤ p ≤ 10000` off the Monster list, each
checked by the kernel (`decide +kernel`). `X² − sX − t` is the minimal polynomial over `𝔽_p` of a root `u ∈ 𝔽_{p²}` of
the Deuring polynomial with `legendreJ u ∉ 𝔽_p`, computed with Sage as `s = u + u^p`, `t = −u^{p+1}`. On the proof path:
`SsCert` at every prime `p ≤ 10000` off the Monster list. -/

theorem ssCert_37 : SsCert 37 14 27 = true := by decide +kernel
theorem ssCert_43 : SsCert 43 42 7 = true := by decide +kernel
theorem ssCert_53 : SsCert 53 52 11 = true := by decide +kernel
theorem ssCert_61 : SsCert 61 39 27 = true := by decide +kernel
theorem ssCert_67 : SsCert 67 61 34 = true := by decide +kernel
theorem ssCert_73 : SsCert 73 28 9 = true := by decide +kernel
theorem ssCert_79 : SsCert 79 2 69 = true := by decide +kernel
theorem ssCert_83 : SsCert 83 74 55 = true := by decide +kernel
theorem ssCert_89 : SsCert 89 25 87 = true := by decide +kernel
theorem ssCert_97 : SsCert 97 6 1 = true := by decide +kernel
theorem ssCert_101 : SsCert 101 38 77 = true := by decide +kernel
theorem ssCert_103 : SsCert 103 95 57 = true := by decide +kernel
theorem ssCert_107 : SsCert 107 57 82 = true := by decide +kernel
theorem ssCert_109 : SsCert 109 72 31 = true := by decide +kernel
theorem ssCert_113 : SsCert 113 37 28 = true := by decide +kernel
theorem ssCert_127 : SsCert 127 38 59 = true := by decide +kernel
theorem ssCert_131 : SsCert 131 42 47 = true := by decide +kernel
theorem ssCert_137 : SsCert 137 14 65 = true := by decide +kernel
theorem ssCert_139 : SsCert 139 121 101 = true := by decide +kernel
theorem ssCert_149 : SsCert 149 16 53 = true := by decide +kernel
theorem ssCert_151 : SsCert 151 73 130 = true := by decide +kernel
theorem ssCert_157 : SsCert 157 111 36 = true := by decide +kernel
theorem ssCert_163 : SsCert 163 102 70 = true := by decide +kernel
theorem ssCert_167 : SsCert 167 130 5 = true := by decide +kernel
theorem ssCert_173 : SsCert 173 12 78 = true := by decide +kernel
theorem ssCert_179 : SsCert 179 162 102 = true := by decide +kernel
theorem ssCert_181 : SsCert 181 20 60 = true := by decide +kernel
theorem ssCert_191 : SsCert 191 144 83 = true := by decide +kernel
theorem ssCert_193 : SsCert 193 155 55 = true := by decide +kernel
theorem ssCert_197 : SsCert 197 23 116 = true := by decide +kernel
theorem ssCert_199 : SsCert 199 106 84 = true := by decide +kernel
theorem ssCert_211 : SsCert 211 142 17 = true := by decide +kernel
theorem ssCert_223 : SsCert 223 71 114 = true := by decide +kernel
theorem ssCert_227 : SsCert 227 18 106 = true := by decide +kernel
theorem ssCert_229 : SsCert 229 108 71 = true := by decide +kernel
theorem ssCert_233 : SsCert 233 110 231 = true := by decide +kernel
theorem ssCert_239 : SsCert 239 225 158 = true := by decide +kernel
theorem ssCert_241 : SsCert 241 51 100 = true := by decide +kernel
theorem ssCert_251 : SsCert 251 10 203 = true := by decide +kernel
theorem ssCert_257 : SsCert 257 173 68 = true := by decide +kernel
theorem ssCert_263 : SsCert 263 176 247 = true := by decide +kernel
theorem ssCert_269 : SsCert 269 90 55 = true := by decide +kernel
theorem ssCert_271 : SsCert 271 199 261 = true := by decide +kernel
theorem ssCert_277 : SsCert 277 136 189 = true := by decide +kernel
theorem ssCert_281 : SsCert 281 165 32 = true := by decide +kernel
theorem ssCert_283 : SsCert 283 279 178 = true := by decide +kernel
theorem ssCert_293 : SsCert 293 94 271 = true := by decide +kernel
theorem ssCert_307 : SsCert 307 143 247 = true := by decide +kernel
theorem ssCert_311 : SsCert 311 252 176 = true := by decide +kernel
theorem ssCert_313 : SsCert 313 252 36 = true := by decide +kernel
theorem ssCert_317 : SsCert 317 201 4 = true := by decide +kernel
theorem ssCert_331 : SsCert 331 181 57 = true := by decide +kernel
theorem ssCert_337 : SsCert 337 25 104 = true := by decide +kernel
theorem ssCert_347 : SsCert 347 290 221 = true := by decide +kernel
theorem ssCert_349 : SsCert 349 223 164 = true := by decide +kernel
theorem ssCert_353 : SsCert 353 192 16 = true := by decide +kernel
theorem ssCert_359 : SsCert 359 84 315 = true := by decide +kernel
theorem ssCert_367 : SsCert 367 2 68 = true := by decide +kernel
theorem ssCert_373 : SsCert 373 368 37 = true := by decide +kernel
theorem ssCert_379 : SsCert 379 37 32 = true := by decide +kernel
theorem ssCert_383 : SsCert 383 80 287 = true := by decide +kernel
theorem ssCert_389 : SsCert 389 275 202 = true := by decide +kernel
theorem ssCert_397 : SsCert 397 114 265 = true := by decide +kernel
theorem ssCert_401 : SsCert 401 96 83 = true := by decide +kernel
theorem ssCert_409 : SsCert 409 163 384 = true := by decide +kernel
theorem ssCert_419 : SsCert 419 245 271 = true := by decide +kernel
theorem ssCert_421 : SsCert 421 274 388 = true := by decide +kernel
theorem ssCert_431 : SsCert 431 211 181 = true := by decide +kernel
theorem ssCert_433 : SsCert 433 196 48 = true := by decide +kernel
theorem ssCert_439 : SsCert 439 109 329 = true := by decide +kernel
theorem ssCert_443 : SsCert 443 278 377 = true := by decide +kernel
theorem ssCert_449 : SsCert 449 40 382 = true := by decide +kernel
theorem ssCert_457 : SsCert 457 190 341 = true := by decide +kernel
theorem ssCert_461 : SsCert 461 414 384 = true := by decide +kernel
theorem ssCert_463 : SsCert 463 81 19 = true := by decide +kernel
theorem ssCert_467 : SsCert 467 432 184 = true := by decide +kernel
theorem ssCert_479 : SsCert 479 52 316 = true := by decide +kernel
theorem ssCert_487 : SsCert 487 66 94 = true := by decide +kernel
theorem ssCert_491 : SsCert 491 453 398 = true := by decide +kernel
theorem ssCert_499 : SsCert 499 377 485 = true := by decide +kernel
theorem ssCert_503 : SsCert 503 19 142 = true := by decide +kernel
theorem ssCert_509 : SsCert 509 441 125 = true := by decide +kernel
theorem ssCert_521 : SsCert 521 307 219 = true := by decide +kernel
theorem ssCert_523 : SsCert 523 5 132 = true := by decide +kernel
theorem ssCert_541 : SsCert 541 115 347 = true := by decide +kernel
theorem ssCert_547 : SsCert 547 536 95 = true := by decide +kernel
theorem ssCert_557 : SsCert 557 5 490 = true := by decide +kernel
theorem ssCert_563 : SsCert 563 317 42 = true := by decide +kernel
theorem ssCert_569 : SsCert 569 393 458 = true := by decide +kernel
theorem ssCert_571 : SsCert 571 98 151 = true := by decide +kernel
theorem ssCert_577 : SsCert 577 253 553 = true := by decide +kernel
theorem ssCert_587 : SsCert 587 497 126 = true := by decide +kernel
theorem ssCert_593 : SsCert 593 512 4 = true := by decide +kernel
theorem ssCert_599 : SsCert 599 210 482 = true := by decide +kernel
theorem ssCert_601 : SsCert 601 235 111 = true := by decide +kernel
theorem ssCert_607 : SsCert 607 161 90 = true := by decide +kernel
theorem ssCert_613 : SsCert 613 204 40 = true := by decide +kernel
theorem ssCert_617 : SsCert 617 274 67 = true := by decide +kernel
theorem ssCert_619 : SsCert 619 289 213 = true := by decide +kernel
theorem ssCert_631 : SsCert 631 304 287 = true := by decide +kernel
theorem ssCert_641 : SsCert 641 453 234 = true := by decide +kernel
theorem ssCert_643 : SsCert 643 290 265 = true := by decide +kernel
theorem ssCert_647 : SsCert 647 613 315 = true := by decide +kernel
theorem ssCert_653 : SsCert 653 195 536 = true := by decide +kernel
theorem ssCert_659 : SsCert 659 216 291 = true := by decide +kernel
theorem ssCert_661 : SsCert 661 455 243 = true := by decide +kernel
theorem ssCert_673 : SsCert 673 43 13 = true := by decide +kernel
theorem ssCert_677 : SsCert 677 61 324 = true := by decide +kernel
theorem ssCert_683 : SsCert 683 644 98 = true := by decide +kernel
theorem ssCert_691 : SsCert 691 341 115 = true := by decide +kernel
theorem ssCert_701 : SsCert 701 570 196 = true := by decide +kernel
theorem ssCert_709 : SsCert 709 331 178 = true := by decide +kernel
theorem ssCert_719 : SsCert 719 564 258 = true := by decide +kernel
theorem ssCert_727 : SsCert 727 188 291 = true := by decide +kernel
theorem ssCert_733 : SsCert 733 720 173 = true := by decide +kernel
theorem ssCert_739 : SsCert 739 618 193 = true := by decide +kernel
theorem ssCert_743 : SsCert 743 597 397 = true := by decide +kernel
theorem ssCert_751 : SsCert 751 707 57 = true := by decide +kernel
theorem ssCert_757 : SsCert 757 73 12 = true := by decide +kernel
theorem ssCert_761 : SsCert 761 63 376 = true := by decide +kernel
theorem ssCert_769 : SsCert 769 97 625 = true := by decide +kernel
theorem ssCert_773 : SsCert 773 387 351 = true := by decide +kernel
theorem ssCert_787 : SsCert 787 268 32 = true := by decide +kernel
theorem ssCert_797 : SsCert 797 160 228 = true := by decide +kernel
theorem ssCert_809 : SsCert 809 529 79 = true := by decide +kernel
theorem ssCert_811 : SsCert 811 547 702 = true := by decide +kernel
theorem ssCert_821 : SsCert 821 247 778 = true := by decide +kernel
theorem ssCert_823 : SsCert 823 777 146 = true := by decide +kernel
theorem ssCert_827 : SsCert 827 804 369 = true := by decide +kernel
theorem ssCert_829 : SsCert 829 161 653 = true := by decide +kernel
theorem ssCert_839 : SsCert 839 483 818 = true := by decide +kernel
theorem ssCert_853 : SsCert 853 305 74 = true := by decide +kernel
theorem ssCert_857 : SsCert 857 494 762 = true := by decide +kernel
theorem ssCert_859 : SsCert 859 554 372 = true := by decide +kernel
theorem ssCert_863 : SsCert 863 774 789 = true := by decide +kernel
theorem ssCert_877 : SsCert 877 501 506 = true := by decide +kernel
theorem ssCert_881 : SsCert 881 490 572 = true := by decide +kernel
theorem ssCert_883 : SsCert 883 449 366 = true := by decide +kernel
theorem ssCert_887 : SsCert 887 64 268 = true := by decide +kernel
theorem ssCert_907 : SsCert 907 826 125 = true := by decide +kernel
theorem ssCert_911 : SsCert 911 863 532 = true := by decide +kernel
theorem ssCert_919 : SsCert 919 504 326 = true := by decide +kernel
theorem ssCert_929 : SsCert 929 398 185 = true := by decide +kernel
theorem ssCert_937 : SsCert 937 663 864 = true := by decide +kernel
theorem ssCert_941 : SsCert 941 148 163 = true := by decide +kernel
theorem ssCert_947 : SsCert 947 175 154 = true := by decide +kernel
theorem ssCert_953 : SsCert 953 692 767 = true := by decide +kernel
theorem ssCert_967 : SsCert 967 44 852 = true := by decide +kernel
theorem ssCert_971 : SsCert 971 162 775 = true := by decide +kernel
theorem ssCert_977 : SsCert 977 776 269 = true := by decide +kernel
theorem ssCert_983 : SsCert 983 679 693 = true := by decide +kernel
theorem ssCert_991 : SsCert 991 892 303 = true := by decide +kernel
theorem ssCert_997 : SsCert 997 472 790 = true := by decide +kernel
theorem ssCert_1009 : SsCert 1009 878 90 = true := by decide +kernel
theorem ssCert_1013 : SsCert 1013 535 784 = true := by decide +kernel
theorem ssCert_1019 : SsCert 1019 670 384 = true := by decide +kernel
theorem ssCert_1021 : SsCert 1021 780 562 = true := by decide +kernel
theorem ssCert_1031 : SsCert 1031 183 21 = true := by decide +kernel
theorem ssCert_1033 : SsCert 1033 648 37 = true := by decide +kernel
theorem ssCert_1039 : SsCert 1039 604 758 = true := by decide +kernel
theorem ssCert_1049 : SsCert 1049 757 689 = true := by decide +kernel
theorem ssCert_1051 : SsCert 1051 757 408 = true := by decide +kernel
theorem ssCert_1061 : SsCert 1061 360 1022 = true := by decide +kernel
theorem ssCert_1063 : SsCert 1063 172 718 = true := by decide +kernel
theorem ssCert_1069 : SsCert 1069 659 1023 = true := by decide +kernel
theorem ssCert_1087 : SsCert 1087 1048 363 = true := by decide +kernel
theorem ssCert_1091 : SsCert 1091 492 561 = true := by decide +kernel
theorem ssCert_1093 : SsCert 1093 647 478 = true := by decide +kernel
theorem ssCert_1097 : SsCert 1097 1042 841 = true := by decide +kernel
theorem ssCert_1103 : SsCert 1103 1081 686 = true := by decide +kernel
theorem ssCert_1109 : SsCert 1109 101 926 = true := by decide +kernel
theorem ssCert_1117 : SsCert 1117 762 189 = true := by decide +kernel
theorem ssCert_1123 : SsCert 1123 997 873 = true := by decide +kernel
theorem ssCert_1129 : SsCert 1129 467 318 = true := by decide +kernel
theorem ssCert_1151 : SsCert 1151 1000 213 = true := by decide +kernel
theorem ssCert_1153 : SsCert 1153 1117 739 = true := by decide +kernel
theorem ssCert_1163 : SsCert 1163 949 612 = true := by decide +kernel
theorem ssCert_1171 : SsCert 1171 597 947 = true := by decide +kernel
theorem ssCert_1181 : SsCert 1181 60 231 = true := by decide +kernel
theorem ssCert_1187 : SsCert 1187 918 2 = true := by decide +kernel
theorem ssCert_1193 : SsCert 1193 620 589 = true := by decide +kernel
theorem ssCert_1201 : SsCert 1201 305 326 = true := by decide +kernel
theorem ssCert_1213 : SsCert 1213 1026 310 = true := by decide +kernel
theorem ssCert_1217 : SsCert 1217 1047 152 = true := by decide +kernel
theorem ssCert_1223 : SsCert 1223 1054 765 = true := by decide +kernel
theorem ssCert_1229 : SsCert 1229 1212 801 = true := by decide +kernel
theorem ssCert_1231 : SsCert 1231 897 300 = true := by decide +kernel
theorem ssCert_1237 : SsCert 1237 523 1186 = true := by decide +kernel
theorem ssCert_1249 : SsCert 1249 1057 505 = true := by decide +kernel
theorem ssCert_1259 : SsCert 1259 1188 486 = true := by decide +kernel
theorem ssCert_1277 : SsCert 1277 173 1258 = true := by decide +kernel
theorem ssCert_1279 : SsCert 1279 1156 1115 = true := by decide +kernel
theorem ssCert_1283 : SsCert 1283 1265 812 = true := by decide +kernel
theorem ssCert_1289 : SsCert 1289 957 733 = true := by decide +kernel
theorem ssCert_1291 : SsCert 1291 275 691 = true := by decide +kernel
theorem ssCert_1297 : SsCert 1297 208 986 = true := by decide +kernel
theorem ssCert_1301 : SsCert 1301 917 996 = true := by decide +kernel
theorem ssCert_1303 : SsCert 1303 482 337 = true := by decide +kernel
theorem ssCert_1307 : SsCert 1307 469 255 = true := by decide +kernel
theorem ssCert_1319 : SsCert 1319 701 13 = true := by decide +kernel
theorem ssCert_1321 : SsCert 1321 817 1173 = true := by decide +kernel
theorem ssCert_1327 : SsCert 1327 165 603 = true := by decide +kernel
theorem ssCert_1361 : SsCert 1361 770 836 = true := by decide +kernel
theorem ssCert_1367 : SsCert 1367 339 1000 = true := by decide +kernel
theorem ssCert_1373 : SsCert 1373 649 138 = true := by decide +kernel
theorem ssCert_1381 : SsCert 1381 730 1092 = true := by decide +kernel
theorem ssCert_1399 : SsCert 1399 1150 629 = true := by decide +kernel
theorem ssCert_1409 : SsCert 1409 874 1087 = true := by decide +kernel
theorem ssCert_1423 : SsCert 1423 137 309 = true := by decide +kernel
theorem ssCert_1427 : SsCert 1427 218 1241 = true := by decide +kernel
theorem ssCert_1429 : SsCert 1429 1271 744 = true := by decide +kernel
theorem ssCert_1433 : SsCert 1433 1337 1168 = true := by decide +kernel
theorem ssCert_1439 : SsCert 1439 417 951 = true := by decide +kernel
theorem ssCert_1447 : SsCert 1447 971 1366 = true := by decide +kernel
theorem ssCert_1451 : SsCert 1451 13 1447 = true := by decide +kernel
theorem ssCert_1453 : SsCert 1453 865 149 = true := by decide +kernel
theorem ssCert_1459 : SsCert 1459 310 134 = true := by decide +kernel
theorem ssCert_1471 : SsCert 1471 1349 946 = true := by decide +kernel
theorem ssCert_1481 : SsCert 1481 695 1392 = true := by decide +kernel
theorem ssCert_1483 : SsCert 1483 1328 1275 = true := by decide +kernel
theorem ssCert_1487 : SsCert 1487 339 771 = true := by decide +kernel
theorem ssCert_1489 : SsCert 1489 1281 1465 = true := by decide +kernel
theorem ssCert_1493 : SsCert 1493 1340 385 = true := by decide +kernel
theorem ssCert_1499 : SsCert 1499 731 217 = true := by decide +kernel
theorem ssCert_1511 : SsCert 1511 1042 1036 = true := by decide +kernel
theorem ssCert_1523 : SsCert 1523 1199 1267 = true := by decide +kernel
theorem ssCert_1531 : SsCert 1531 1405 1341 = true := by decide +kernel
theorem ssCert_1543 : SsCert 1543 742 1506 = true := by decide +kernel
theorem ssCert_1549 : SsCert 1549 54 343 = true := by decide +kernel
theorem ssCert_1553 : SsCert 1553 466 959 = true := by decide +kernel
theorem ssCert_1559 : SsCert 1559 1392 403 = true := by decide +kernel
theorem ssCert_1567 : SsCert 1567 1414 160 = true := by decide +kernel
theorem ssCert_1571 : SsCert 1571 317 563 = true := by decide +kernel
theorem ssCert_1579 : SsCert 1579 857 707 = true := by decide +kernel
theorem ssCert_1583 : SsCert 1583 1095 85 = true := by decide +kernel
theorem ssCert_1597 : SsCert 1597 1068 890 = true := by decide +kernel
theorem ssCert_1601 : SsCert 1601 185 69 = true := by decide +kernel
theorem ssCert_1607 : SsCert 1607 399 974 = true := by decide +kernel
theorem ssCert_1609 : SsCert 1609 89 1557 = true := by decide +kernel
theorem ssCert_1613 : SsCert 1613 822 31 = true := by decide +kernel
theorem ssCert_1619 : SsCert 1619 1576 163 = true := by decide +kernel
theorem ssCert_1621 : SsCert 1621 71 1093 = true := by decide +kernel
theorem ssCert_1627 : SsCert 1627 1057 1293 = true := by decide +kernel
theorem ssCert_1637 : SsCert 1637 1095 315 = true := by decide +kernel
theorem ssCert_1657 : SsCert 1657 70 1592 = true := by decide +kernel
theorem ssCert_1663 : SsCert 1663 309 1244 = true := by decide +kernel
theorem ssCert_1667 : SsCert 1667 1293 26 = true := by decide +kernel
theorem ssCert_1669 : SsCert 1669 56 382 = true := by decide +kernel
theorem ssCert_1693 : SsCert 1693 901 306 = true := by decide +kernel
theorem ssCert_1697 : SsCert 1697 1253 446 = true := by decide +kernel
theorem ssCert_1699 : SsCert 1699 464 473 = true := by decide +kernel
theorem ssCert_1709 : SsCert 1709 853 1133 = true := by decide +kernel
theorem ssCert_1721 : SsCert 1721 1225 747 = true := by decide +kernel
theorem ssCert_1723 : SsCert 1723 488 590 = true := by decide +kernel
theorem ssCert_1733 : SsCert 1733 1142 101 = true := by decide +kernel
theorem ssCert_1741 : SsCert 1741 1123 1151 = true := by decide +kernel
theorem ssCert_1747 : SsCert 1747 1031 157 = true := by decide +kernel
theorem ssCert_1753 : SsCert 1753 59 638 = true := by decide +kernel
theorem ssCert_1759 : SsCert 1759 1474 1062 = true := by decide +kernel
theorem ssCert_1777 : SsCert 1777 655 852 = true := by decide +kernel
theorem ssCert_1783 : SsCert 1783 495 1138 = true := by decide +kernel
theorem ssCert_1787 : SsCert 1787 860 267 = true := by decide +kernel
theorem ssCert_1789 : SsCert 1789 5 1340 = true := by decide +kernel
theorem ssCert_1801 : SsCert 1801 1513 225 = true := by decide +kernel
theorem ssCert_1811 : SsCert 1811 381 1244 = true := by decide +kernel
theorem ssCert_1823 : SsCert 1823 396 443 = true := by decide +kernel
theorem ssCert_1831 : SsCert 1831 1095 691 = true := by decide +kernel
theorem ssCert_1847 : SsCert 1847 1578 1293 = true := by decide +kernel
theorem ssCert_1861 : SsCert 1861 218 1760 = true := by decide +kernel
theorem ssCert_1867 : SsCert 1867 1187 1513 = true := by decide +kernel
theorem ssCert_1871 : SsCert 1871 474 513 = true := by decide +kernel
theorem ssCert_1873 : SsCert 1873 66 1824 = true := by decide +kernel
theorem ssCert_1877 : SsCert 1877 995 1771 = true := by decide +kernel
theorem ssCert_1879 : SsCert 1879 1634 516 = true := by decide +kernel
theorem ssCert_1889 : SsCert 1889 1065 17 = true := by decide +kernel
theorem ssCert_1901 : SsCert 1901 1872 1341 = true := by decide +kernel
theorem ssCert_1907 : SsCert 1907 1017 754 = true := by decide +kernel
theorem ssCert_1913 : SsCert 1913 6 1656 = true := by decide +kernel
theorem ssCert_1931 : SsCert 1931 672 950 = true := by decide +kernel
theorem ssCert_1933 : SsCert 1933 280 1867 = true := by decide +kernel
theorem ssCert_1949 : SsCert 1949 954 1856 = true := by decide +kernel
theorem ssCert_1951 : SsCert 1951 1762 1546 = true := by decide +kernel
theorem ssCert_1973 : SsCert 1973 1548 1870 = true := by decide +kernel
theorem ssCert_1979 : SsCert 1979 1778 1633 = true := by decide +kernel
theorem ssCert_1987 : SsCert 1987 990 1454 = true := by decide +kernel
theorem ssCert_1993 : SsCert 1993 830 1967 = true := by decide +kernel
theorem ssCert_1997 : SsCert 1997 393 905 = true := by decide +kernel
theorem ssCert_1999 : SsCert 1999 1329 1950 = true := by decide +kernel
theorem ssCert_2003 : SsCert 2003 829 1135 = true := by decide +kernel
theorem ssCert_2011 : SsCert 2011 1707 587 = true := by decide +kernel
theorem ssCert_2017 : SsCert 2017 1740 294 = true := by decide +kernel
theorem ssCert_2027 : SsCert 2027 735 651 = true := by decide +kernel
theorem ssCert_2029 : SsCert 2029 1894 872 = true := by decide +kernel
theorem ssCert_2039 : SsCert 2039 1260 743 = true := by decide +kernel
theorem ssCert_2053 : SsCert 2053 2037 884 = true := by decide +kernel
theorem ssCert_2063 : SsCert 2063 1325 553 = true := by decide +kernel
theorem ssCert_2069 : SsCert 2069 1661 1876 = true := by decide +kernel
theorem ssCert_2081 : SsCert 2081 1198 214 = true := by decide +kernel
theorem ssCert_2083 : SsCert 2083 40 869 = true := by decide +kernel
theorem ssCert_2087 : SsCert 2087 1645 375 = true := by decide +kernel
theorem ssCert_2089 : SsCert 2089 1030 1409 = true := by decide +kernel
theorem ssCert_2099 : SsCert 2099 2018 1697 = true := by decide +kernel
theorem ssCert_2111 : SsCert 2111 610 1530 = true := by decide +kernel
theorem ssCert_2113 : SsCert 2113 1760 278 = true := by decide +kernel
theorem ssCert_2129 : SsCert 2129 1816 2077 = true := by decide +kernel
theorem ssCert_2131 : SsCert 2131 267 347 = true := by decide +kernel
theorem ssCert_2137 : SsCert 2137 376 1829 = true := by decide +kernel
theorem ssCert_2141 : SsCert 2141 928 1801 = true := by decide +kernel
theorem ssCert_2143 : SsCert 2143 1757 20 = true := by decide +kernel
theorem ssCert_2153 : SsCert 2153 478 581 = true := by decide +kernel
theorem ssCert_2161 : SsCert 2161 1520 1002 = true := by decide +kernel
theorem ssCert_2179 : SsCert 2179 1557 1723 = true := by decide +kernel
theorem ssCert_2203 : SsCert 2203 1329 1422 = true := by decide +kernel
theorem ssCert_2207 : SsCert 2207 1428 808 = true := by decide +kernel
theorem ssCert_2213 : SsCert 2213 1512 2059 = true := by decide +kernel
theorem ssCert_2221 : SsCert 2221 967 2077 = true := by decide +kernel
theorem ssCert_2237 : SsCert 2237 67 900 = true := by decide +kernel
theorem ssCert_2239 : SsCert 2239 903 270 = true := by decide +kernel
theorem ssCert_2243 : SsCert 2243 139 264 = true := by decide +kernel
theorem ssCert_2251 : SsCert 2251 2034 1546 = true := by decide +kernel
theorem ssCert_2267 : SsCert 2267 1382 2083 = true := by decide +kernel
theorem ssCert_2269 : SsCert 2269 64 1640 = true := by decide +kernel
theorem ssCert_2273 : SsCert 2273 963 524 = true := by decide +kernel
theorem ssCert_2281 : SsCert 2281 1118 1362 = true := by decide +kernel
theorem ssCert_2287 : SsCert 2287 934 1570 = true := by decide +kernel
theorem ssCert_2293 : SsCert 2293 222 2082 = true := by decide +kernel
theorem ssCert_2297 : SsCert 2297 1118 2162 = true := by decide +kernel
theorem ssCert_2309 : SsCert 2309 1601 1898 = true := by decide +kernel
theorem ssCert_2311 : SsCert 2311 2281 1525 = true := by decide +kernel
theorem ssCert_2333 : SsCert 2333 2261 291 = true := by decide +kernel
theorem ssCert_2339 : SsCert 2339 1650 2282 = true := by decide +kernel
theorem ssCert_2341 : SsCert 2341 992 987 = true := by decide +kernel
theorem ssCert_2347 : SsCert 2347 845 463 = true := by decide +kernel
theorem ssCert_2351 : SsCert 2351 2105 1585 = true := by decide +kernel
theorem ssCert_2357 : SsCert 2357 948 921 = true := by decide +kernel
theorem ssCert_2371 : SsCert 2371 1183 2221 = true := by decide +kernel
theorem ssCert_2377 : SsCert 2377 738 596 = true := by decide +kernel
theorem ssCert_2381 : SsCert 2381 834 125 = true := by decide +kernel
theorem ssCert_2383 : SsCert 2383 594 689 = true := by decide +kernel
theorem ssCert_2389 : SsCert 2389 812 542 = true := by decide +kernel
theorem ssCert_2393 : SsCert 2393 1339 2279 = true := by decide +kernel
theorem ssCert_2399 : SsCert 2399 1319 185 = true := by decide +kernel
theorem ssCert_2411 : SsCert 2411 2127 230 = true := by decide +kernel
theorem ssCert_2417 : SsCert 2417 1964 1060 = true := by decide +kernel
theorem ssCert_2423 : SsCert 2423 2243 2040 = true := by decide +kernel
theorem ssCert_2437 : SsCert 2437 807 2356 = true := by decide +kernel
theorem ssCert_2441 : SsCert 2441 242 1398 = true := by decide +kernel
theorem ssCert_2447 : SsCert 2447 960 1857 = true := by decide +kernel
theorem ssCert_2459 : SsCert 2459 2379 525 = true := by decide +kernel
theorem ssCert_2467 : SsCert 2467 1344 559 = true := by decide +kernel
theorem ssCert_2473 : SsCert 2473 1697 383 = true := by decide +kernel
theorem ssCert_2477 : SsCert 2477 2255 999 = true := by decide +kernel
theorem ssCert_2503 : SsCert 2503 1013 2387 = true := by decide +kernel
theorem ssCert_2521 : SsCert 2521 1747 1890 = true := by decide +kernel
theorem ssCert_2531 : SsCert 2531 1214 458 = true := by decide +kernel
theorem ssCert_2539 : SsCert 2539 2179 1088 = true := by decide +kernel
theorem ssCert_2543 : SsCert 2543 1757 135 = true := by decide +kernel
theorem ssCert_2549 : SsCert 2549 1205 1950 = true := by decide +kernel
theorem ssCert_2551 : SsCert 2551 704 2158 = true := by decide +kernel
theorem ssCert_2557 : SsCert 2557 2218 683 = true := by decide +kernel
theorem ssCert_2579 : SsCert 2579 79 1878 = true := by decide +kernel
theorem ssCert_2591 : SsCert 2591 885 2294 = true := by decide +kernel
theorem ssCert_2593 : SsCert 2593 1319 1337 = true := by decide +kernel
theorem ssCert_2609 : SsCert 2609 511 2065 = true := by decide +kernel
theorem ssCert_2617 : SsCert 2617 2233 177 = true := by decide +kernel
theorem ssCert_2621 : SsCert 2621 543 219 = true := by decide +kernel
theorem ssCert_2633 : SsCert 2633 2347 1281 = true := by decide +kernel
theorem ssCert_2647 : SsCert 2647 2143 1832 = true := by decide +kernel
theorem ssCert_2657 : SsCert 2657 1583 1879 = true := by decide +kernel
theorem ssCert_2659 : SsCert 2659 753 2503 = true := by decide +kernel
theorem ssCert_2663 : SsCert 2663 23 1535 = true := by decide +kernel
theorem ssCert_2671 : SsCert 2671 1260 573 = true := by decide +kernel
theorem ssCert_2677 : SsCert 2677 799 2442 = true := by decide +kernel
theorem ssCert_2683 : SsCert 2683 1159 577 = true := by decide +kernel
theorem ssCert_2687 : SsCert 2687 1312 796 = true := by decide +kernel
theorem ssCert_2689 : SsCert 2689 864 1284 = true := by decide +kernel
theorem ssCert_2693 : SsCert 2693 457 1747 = true := by decide +kernel
theorem ssCert_2699 : SsCert 2699 2535 2197 = true := by decide +kernel
theorem ssCert_2707 : SsCert 2707 1537 1723 = true := by decide +kernel
theorem ssCert_2711 : SsCert 2711 597 1977 = true := by decide +kernel
theorem ssCert_2713 : SsCert 2713 289 1774 = true := by decide +kernel
theorem ssCert_2719 : SsCert 2719 603 2453 = true := by decide +kernel
theorem ssCert_2729 : SsCert 2729 2598 1263 = true := by decide +kernel
theorem ssCert_2731 : SsCert 2731 772 1022 = true := by decide +kernel
theorem ssCert_2741 : SsCert 2741 839 1592 = true := by decide +kernel
theorem ssCert_2749 : SsCert 2749 2477 2380 = true := by decide +kernel
theorem ssCert_2753 : SsCert 2753 659 126 = true := by decide +kernel
theorem ssCert_2767 : SsCert 2767 1400 447 = true := by decide +kernel
theorem ssCert_2777 : SsCert 2777 285 2451 = true := by decide +kernel
theorem ssCert_2789 : SsCert 2789 789 144 = true := by decide +kernel
theorem ssCert_2791 : SsCert 2791 952 363 = true := by decide +kernel
theorem ssCert_2797 : SsCert 2797 1234 873 = true := by decide +kernel
theorem ssCert_2801 : SsCert 2801 1442 2268 = true := by decide +kernel
theorem ssCert_2803 : SsCert 2803 1832 2519 = true := by decide +kernel
theorem ssCert_2819 : SsCert 2819 1778 1451 = true := by decide +kernel
theorem ssCert_2833 : SsCert 2833 778 1810 = true := by decide +kernel
theorem ssCert_2837 : SsCert 2837 345 1290 = true := by decide +kernel
theorem ssCert_2843 : SsCert 2843 1161 1968 = true := by decide +kernel
theorem ssCert_2851 : SsCert 2851 1736 2131 = true := by decide +kernel
theorem ssCert_2857 : SsCert 2857 1735 2580 = true := by decide +kernel
theorem ssCert_2861 : SsCert 2861 2597 881 = true := by decide +kernel
theorem ssCert_2879 : SsCert 2879 2129 319 = true := by decide +kernel
theorem ssCert_2887 : SsCert 2887 1329 490 = true := by decide +kernel
theorem ssCert_2897 : SsCert 2897 2578 728 = true := by decide +kernel
theorem ssCert_2903 : SsCert 2903 2896 2022 = true := by decide +kernel
theorem ssCert_2909 : SsCert 2909 2033 1256 = true := by decide +kernel
theorem ssCert_2917 : SsCert 2917 2253 2277 = true := by decide +kernel
theorem ssCert_2927 : SsCert 2927 428 1747 = true := by decide +kernel
theorem ssCert_2939 : SsCert 2939 2181 534 = true := by decide +kernel
theorem ssCert_2953 : SsCert 2953 814 89 = true := by decide +kernel
theorem ssCert_2957 : SsCert 2957 848 2656 = true := by decide +kernel
theorem ssCert_2963 : SsCert 2963 2188 51 = true := by decide +kernel
theorem ssCert_2969 : SsCert 2969 388 2937 = true := by decide +kernel
theorem ssCert_2971 : SsCert 2971 386 1149 = true := by decide +kernel
theorem ssCert_2999 : SsCert 2999 2528 788 = true := by decide +kernel
theorem ssCert_3001 : SsCert 3001 2014 2046 = true := by decide +kernel
theorem ssCert_3011 : SsCert 3011 859 1935 = true := by decide +kernel
theorem ssCert_3019 : SsCert 3019 1791 1064 = true := by decide +kernel
theorem ssCert_3023 : SsCert 3023 1568 774 = true := by decide +kernel
theorem ssCert_3037 : SsCert 3037 1913 2962 = true := by decide +kernel
theorem ssCert_3041 : SsCert 3041 808 1628 = true := by decide +kernel
theorem ssCert_3049 : SsCert 3049 2485 1423 = true := by decide +kernel
theorem ssCert_3061 : SsCert 3061 3025 2953 = true := by decide +kernel
theorem ssCert_3067 : SsCert 3067 2876 1601 = true := by decide +kernel
theorem ssCert_3079 : SsCert 3079 919 1587 = true := by decide +kernel
theorem ssCert_3083 : SsCert 3083 1391 945 = true := by decide +kernel
theorem ssCert_3089 : SsCert 3089 1907 1218 = true := by decide +kernel
theorem ssCert_3109 : SsCert 3109 1584 257 = true := by decide +kernel
theorem ssCert_3119 : SsCert 3119 2430 2678 = true := by decide +kernel
theorem ssCert_3121 : SsCert 3121 292 2748 = true := by decide +kernel
theorem ssCert_3137 : SsCert 3137 2427 1825 = true := by decide +kernel
theorem ssCert_3163 : SsCert 3163 1811 2266 = true := by decide +kernel
theorem ssCert_3167 : SsCert 3167 2863 1385 = true := by decide +kernel
theorem ssCert_3169 : SsCert 3169 1341 2458 = true := by decide +kernel
theorem ssCert_3181 : SsCert 3181 2718 627 = true := by decide +kernel
theorem ssCert_3187 : SsCert 3187 2202 497 = true := by decide +kernel
theorem ssCert_3191 : SsCert 3191 934 129 = true := by decide +kernel
theorem ssCert_3203 : SsCert 3203 2415 2785 = true := by decide +kernel
theorem ssCert_3209 : SsCert 3209 864 1708 = true := by decide +kernel
theorem ssCert_3217 : SsCert 3217 1898 602 = true := by decide +kernel
theorem ssCert_3221 : SsCert 3221 2177 187 = true := by decide +kernel
theorem ssCert_3229 : SsCert 3229 737 1294 = true := by decide +kernel
theorem ssCert_3251 : SsCert 3251 2104 2670 = true := by decide +kernel
theorem ssCert_3253 : SsCert 3253 2916 13 = true := by decide +kernel
theorem ssCert_3257 : SsCert 3257 900 2955 = true := by decide +kernel
theorem ssCert_3259 : SsCert 3259 264 63 = true := by decide +kernel
theorem ssCert_3271 : SsCert 3271 820 3122 = true := by decide +kernel
theorem ssCert_3299 : SsCert 3299 569 2166 = true := by decide +kernel
theorem ssCert_3301 : SsCert 3301 400 2506 = true := by decide +kernel
theorem ssCert_3307 : SsCert 3307 408 757 = true := by decide +kernel
theorem ssCert_3313 : SsCert 3313 846 2617 = true := by decide +kernel
theorem ssCert_3319 : SsCert 3319 1459 3080 = true := by decide +kernel
theorem ssCert_3323 : SsCert 3323 2640 2 = true := by decide +kernel
theorem ssCert_3329 : SsCert 3329 2174 2122 = true := by decide +kernel
theorem ssCert_3331 : SsCert 3331 2860 3106 = true := by decide +kernel
theorem ssCert_3343 : SsCert 3343 366 57 = true := by decide +kernel
theorem ssCert_3347 : SsCert 3347 1153 2048 = true := by decide +kernel
theorem ssCert_3359 : SsCert 3359 1356 2694 = true := by decide +kernel
theorem ssCert_3361 : SsCert 3361 1140 1690 = true := by decide +kernel
theorem ssCert_3371 : SsCert 3371 539 3071 = true := by decide +kernel
theorem ssCert_3373 : SsCert 3373 177 1163 = true := by decide +kernel
theorem ssCert_3389 : SsCert 3389 205 2391 = true := by decide +kernel
theorem ssCert_3391 : SsCert 3391 2209 1861 = true := by decide +kernel
theorem ssCert_3407 : SsCert 3407 1336 2820 = true := by decide +kernel
theorem ssCert_3413 : SsCert 3413 729 2044 = true := by decide +kernel
theorem ssCert_3433 : SsCert 3433 1374 1115 = true := by decide +kernel
theorem ssCert_3449 : SsCert 3449 2600 105 = true := by decide +kernel
theorem ssCert_3457 : SsCert 3457 1157 109 = true := by decide +kernel
theorem ssCert_3461 : SsCert 3461 1429 2165 = true := by decide +kernel
theorem ssCert_3463 : SsCert 3463 203 2820 = true := by decide +kernel
theorem ssCert_3467 : SsCert 3467 2936 183 = true := by decide +kernel
theorem ssCert_3469 : SsCert 3469 271 669 = true := by decide +kernel
theorem ssCert_3491 : SsCert 3491 3060 2498 = true := by decide +kernel
theorem ssCert_3499 : SsCert 3499 325 714 = true := by decide +kernel
theorem ssCert_3511 : SsCert 3511 1609 3238 = true := by decide +kernel
theorem ssCert_3517 : SsCert 3517 3398 786 = true := by decide +kernel
theorem ssCert_3527 : SsCert 3527 1031 2090 = true := by decide +kernel
theorem ssCert_3529 : SsCert 3529 3036 1471 = true := by decide +kernel
theorem ssCert_3533 : SsCert 3533 2738 1494 = true := by decide +kernel
theorem ssCert_3539 : SsCert 3539 2795 2580 = true := by decide +kernel
theorem ssCert_3541 : SsCert 3541 2344 1018 = true := by decide +kernel
theorem ssCert_3547 : SsCert 3547 3514 3053 = true := by decide +kernel
theorem ssCert_3557 : SsCert 3557 2628 53 = true := by decide +kernel
theorem ssCert_3559 : SsCert 3559 575 2350 = true := by decide +kernel
theorem ssCert_3571 : SsCert 3571 59 185 = true := by decide +kernel
theorem ssCert_3581 : SsCert 3581 933 2953 = true := by decide +kernel
theorem ssCert_3583 : SsCert 3583 1531 1631 = true := by decide +kernel
theorem ssCert_3593 : SsCert 3593 2918 380 = true := by decide +kernel
theorem ssCert_3607 : SsCert 3607 2373 2288 = true := by decide +kernel
theorem ssCert_3613 : SsCert 3613 2028 2782 = true := by decide +kernel
theorem ssCert_3617 : SsCert 3617 17 2116 = true := by decide +kernel
theorem ssCert_3623 : SsCert 3623 770 3106 = true := by decide +kernel
theorem ssCert_3631 : SsCert 3631 1567 2857 = true := by decide +kernel
theorem ssCert_3637 : SsCert 3637 1249 124 = true := by decide +kernel
theorem ssCert_3643 : SsCert 3643 2804 3338 = true := by decide +kernel
theorem ssCert_3659 : SsCert 3659 1330 606 = true := by decide +kernel
theorem ssCert_3671 : SsCert 3671 1407 3414 = true := by decide +kernel
theorem ssCert_3673 : SsCert 3673 1766 820 = true := by decide +kernel
theorem ssCert_3677 : SsCert 3677 916 412 = true := by decide +kernel
theorem ssCert_3691 : SsCert 3691 2520 162 = true := by decide +kernel
theorem ssCert_3697 : SsCert 3697 1616 1247 = true := by decide +kernel
theorem ssCert_3701 : SsCert 3701 2036 596 = true := by decide +kernel
theorem ssCert_3709 : SsCert 3709 2296 2754 = true := by decide +kernel
theorem ssCert_3719 : SsCert 3719 2767 1750 = true := by decide +kernel
theorem ssCert_3727 : SsCert 3727 3267 395 = true := by decide +kernel
theorem ssCert_3733 : SsCert 3733 1552 3398 = true := by decide +kernel
theorem ssCert_3739 : SsCert 3739 3141 2329 = true := by decide +kernel
theorem ssCert_3761 : SsCert 3761 1727 1832 = true := by decide +kernel
theorem ssCert_3767 : SsCert 3767 1293 1044 = true := by decide +kernel
theorem ssCert_3769 : SsCert 3769 882 2827 = true := by decide +kernel
theorem ssCert_3779 : SsCert 3779 839 1009 = true := by decide +kernel
theorem ssCert_3793 : SsCert 3793 327 781 = true := by decide +kernel
theorem ssCert_3797 : SsCert 3797 2573 400 = true := by decide +kernel
theorem ssCert_3803 : SsCert 3803 110 3160 = true := by decide +kernel
theorem ssCert_3821 : SsCert 3821 2636 368 = true := by decide +kernel
theorem ssCert_3823 : SsCert 3823 1449 984 = true := by decide +kernel
theorem ssCert_3833 : SsCert 3833 809 373 = true := by decide +kernel
theorem ssCert_3847 : SsCert 3847 1956 2749 = true := by decide +kernel
theorem ssCert_3851 : SsCert 3851 103 151 = true := by decide +kernel
theorem ssCert_3853 : SsCert 3853 1499 3096 = true := by decide +kernel
theorem ssCert_3863 : SsCert 3863 3372 2631 = true := by decide +kernel
theorem ssCert_3877 : SsCert 3877 850 3533 = true := by decide +kernel
theorem ssCert_3881 : SsCert 3881 3713 2134 = true := by decide +kernel
theorem ssCert_3889 : SsCert 3889 2487 2236 = true := by decide +kernel
theorem ssCert_3907 : SsCert 3907 290 2972 = true := by decide +kernel
theorem ssCert_3911 : SsCert 3911 2841 3275 = true := by decide +kernel
theorem ssCert_3917 : SsCert 3917 2448 473 = true := by decide +kernel
theorem ssCert_3919 : SsCert 3919 3905 3294 = true := by decide +kernel
theorem ssCert_3923 : SsCert 3923 468 2555 = true := by decide +kernel
theorem ssCert_3929 : SsCert 3929 2246 3430 = true := by decide +kernel
theorem ssCert_3931 : SsCert 3931 2962 2032 = true := by decide +kernel
theorem ssCert_3943 : SsCert 3943 2126 102 = true := by decide +kernel
theorem ssCert_3947 : SsCert 3947 2030 2290 = true := by decide +kernel
theorem ssCert_3967 : SsCert 3967 3420 760 = true := by decide +kernel
theorem ssCert_3989 : SsCert 3989 3621 3236 = true := by decide +kernel
theorem ssCert_4001 : SsCert 4001 3152 1712 = true := by decide +kernel
theorem ssCert_4003 : SsCert 4003 2806 2969 = true := by decide +kernel
theorem ssCert_4007 : SsCert 4007 149 15 = true := by decide +kernel
theorem ssCert_4013 : SsCert 4013 1544 348 = true := by decide +kernel
theorem ssCert_4019 : SsCert 4019 3550 3026 = true := by decide +kernel
theorem ssCert_4021 : SsCert 4021 24 1647 = true := by decide +kernel
theorem ssCert_4027 : SsCert 4027 1101 605 = true := by decide +kernel
theorem ssCert_4049 : SsCert 4049 2344 1078 = true := by decide +kernel
theorem ssCert_4051 : SsCert 4051 2525 1337 = true := by decide +kernel
theorem ssCert_4057 : SsCert 4057 3185 3605 = true := by decide +kernel
theorem ssCert_4073 : SsCert 4073 1510 3906 = true := by decide +kernel
theorem ssCert_4079 : SsCert 4079 1469 848 = true := by decide +kernel
theorem ssCert_4091 : SsCert 4091 3920 3860 = true := by decide +kernel
theorem ssCert_4093 : SsCert 4093 178 795 = true := by decide +kernel
theorem ssCert_4099 : SsCert 4099 2152 1317 = true := by decide +kernel
theorem ssCert_4111 : SsCert 4111 1385 2502 = true := by decide +kernel
theorem ssCert_4127 : SsCert 4127 26 1886 = true := by decide +kernel
theorem ssCert_4129 : SsCert 4129 3482 3939 = true := by decide +kernel
theorem ssCert_4133 : SsCert 4133 3303 3120 = true := by decide +kernel
theorem ssCert_4139 : SsCert 4139 3704 1158 = true := by decide +kernel
theorem ssCert_4153 : SsCert 4153 1440 4137 = true := by decide +kernel
theorem ssCert_4157 : SsCert 4157 1335 3339 = true := by decide +kernel
theorem ssCert_4159 : SsCert 4159 3739 1332 = true := by decide +kernel
theorem ssCert_4177 : SsCert 4177 2612 2328 = true := by decide +kernel
theorem ssCert_4201 : SsCert 4201 1877 469 = true := by decide +kernel
theorem ssCert_4211 : SsCert 4211 1406 820 = true := by decide +kernel
theorem ssCert_4217 : SsCert 4217 2580 290 = true := by decide +kernel
theorem ssCert_4219 : SsCert 4219 507 3788 = true := by decide +kernel
theorem ssCert_4229 : SsCert 4229 3816 3436 = true := by decide +kernel
theorem ssCert_4231 : SsCert 4231 1262 1213 = true := by decide +kernel
theorem ssCert_4241 : SsCert 4241 4133 3152 = true := by decide +kernel
theorem ssCert_4243 : SsCert 4243 3141 1963 = true := by decide +kernel
theorem ssCert_4253 : SsCert 4253 856 1634 = true := by decide +kernel
theorem ssCert_4259 : SsCert 4259 1963 2358 = true := by decide +kernel
theorem ssCert_4261 : SsCert 4261 120 956 = true := by decide +kernel
theorem ssCert_4271 : SsCert 4271 4132 3908 = true := by decide +kernel
theorem ssCert_4273 : SsCert 4273 394 4011 = true := by decide +kernel
theorem ssCert_4283 : SsCert 4283 1447 3981 = true := by decide +kernel
theorem ssCert_4289 : SsCert 4289 2614 4031 = true := by decide +kernel
theorem ssCert_4297 : SsCert 4297 1534 1803 = true := by decide +kernel
theorem ssCert_4327 : SsCert 4327 1346 4259 = true := by decide +kernel
theorem ssCert_4337 : SsCert 4337 251 3966 = true := by decide +kernel
theorem ssCert_4339 : SsCert 4339 390 1921 = true := by decide +kernel
theorem ssCert_4349 : SsCert 4349 151 207 = true := by decide +kernel
theorem ssCert_4357 : SsCert 4357 3304 2503 = true := by decide +kernel
theorem ssCert_4363 : SsCert 4363 208 1613 = true := by decide +kernel
theorem ssCert_4373 : SsCert 4373 2078 3373 = true := by decide +kernel
theorem ssCert_4391 : SsCert 4391 1641 3087 = true := by decide +kernel
theorem ssCert_4397 : SsCert 4397 3897 1982 = true := by decide +kernel
theorem ssCert_4409 : SsCert 4409 1380 3243 = true := by decide +kernel
theorem ssCert_4421 : SsCert 4421 3267 969 = true := by decide +kernel
theorem ssCert_4423 : SsCert 4423 956 1462 = true := by decide +kernel
theorem ssCert_4441 : SsCert 4441 1656 3094 = true := by decide +kernel
theorem ssCert_4447 : SsCert 4447 2802 4438 = true := by decide +kernel
theorem ssCert_4451 : SsCert 4451 789 2375 = true := by decide +kernel
theorem ssCert_4457 : SsCert 4457 2973 2613 = true := by decide +kernel
theorem ssCert_4463 : SsCert 4463 4200 658 = true := by decide +kernel
theorem ssCert_4481 : SsCert 4481 727 2076 = true := by decide +kernel
theorem ssCert_4483 : SsCert 4483 773 690 = true := by decide +kernel
theorem ssCert_4493 : SsCert 4493 677 2895 = true := by decide +kernel
theorem ssCert_4507 : SsCert 4507 811 470 = true := by decide +kernel
theorem ssCert_4513 : SsCert 4513 3943 549 = true := by decide +kernel
theorem ssCert_4517 : SsCert 4517 461 604 = true := by decide +kernel
theorem ssCert_4519 : SsCert 4519 2255 534 = true := by decide +kernel
theorem ssCert_4523 : SsCert 4523 2692 2114 = true := by decide +kernel
theorem ssCert_4547 : SsCert 4547 665 4223 = true := by decide +kernel
theorem ssCert_4549 : SsCert 4549 3854 1448 = true := by decide +kernel
theorem ssCert_4561 : SsCert 4561 552 729 = true := by decide +kernel
theorem ssCert_4567 : SsCert 4567 1107 3263 = true := by decide +kernel
theorem ssCert_4583 : SsCert 4583 1886 774 = true := by decide +kernel
theorem ssCert_4591 : SsCert 4591 1316 3161 = true := by decide +kernel
theorem ssCert_4597 : SsCert 4597 675 3542 = true := by decide +kernel
theorem ssCert_4603 : SsCert 4603 2273 1685 = true := by decide +kernel
theorem ssCert_4621 : SsCert 4621 475 243 = true := by decide +kernel
theorem ssCert_4637 : SsCert 4637 3368 438 = true := by decide +kernel
theorem ssCert_4639 : SsCert 4639 3538 4239 = true := by decide +kernel
theorem ssCert_4643 : SsCert 4643 819 2874 = true := by decide +kernel
theorem ssCert_4649 : SsCert 4649 3901 1582 = true := by decide +kernel
theorem ssCert_4651 : SsCert 4651 2853 3432 = true := by decide +kernel
theorem ssCert_4657 : SsCert 4657 1000 1642 = true := by decide +kernel
theorem ssCert_4663 : SsCert 4663 4319 3645 = true := by decide +kernel
theorem ssCert_4673 : SsCert 4673 2258 601 = true := by decide +kernel
theorem ssCert_4679 : SsCert 4679 1630 2331 = true := by decide +kernel
theorem ssCert_4691 : SsCert 4691 1519 1785 = true := by decide +kernel
theorem ssCert_4703 : SsCert 4703 3347 3446 = true := by decide +kernel
theorem ssCert_4721 : SsCert 4721 4066 1746 = true := by decide +kernel
theorem ssCert_4723 : SsCert 4723 2691 1848 = true := by decide +kernel
theorem ssCert_4729 : SsCert 4729 4070 3396 = true := by decide +kernel
theorem ssCert_4733 : SsCert 4733 3392 4647 = true := by decide +kernel
theorem ssCert_4751 : SsCert 4751 3562 1140 = true := by decide +kernel
theorem ssCert_4759 : SsCert 4759 677 3371 = true := by decide +kernel
theorem ssCert_4783 : SsCert 4783 4099 1081 = true := by decide +kernel
theorem ssCert_4787 : SsCert 4787 2692 497 = true := by decide +kernel
theorem ssCert_4789 : SsCert 4789 2125 2056 = true := by decide +kernel
theorem ssCert_4793 : SsCert 4793 3765 2928 = true := by decide +kernel
theorem ssCert_4799 : SsCert 4799 4484 4795 = true := by decide +kernel
theorem ssCert_4801 : SsCert 4801 3113 1245 = true := by decide +kernel
theorem ssCert_4813 : SsCert 4813 547 2033 = true := by decide +kernel
theorem ssCert_4817 : SsCert 4817 1186 3683 = true := by decide +kernel
theorem ssCert_4831 : SsCert 4831 3202 567 = true := by decide +kernel
theorem ssCert_4861 : SsCert 4861 2574 3927 = true := by decide +kernel
theorem ssCert_4871 : SsCert 4871 2128 2664 = true := by decide +kernel
theorem ssCert_4877 : SsCert 4877 4611 1641 = true := by decide +kernel
theorem ssCert_4889 : SsCert 4889 1706 379 = true := by decide +kernel
theorem ssCert_4903 : SsCert 4903 3568 615 = true := by decide +kernel
theorem ssCert_4909 : SsCert 4909 1826 2408 = true := by decide +kernel
theorem ssCert_4919 : SsCert 4919 2377 3208 = true := by decide +kernel
theorem ssCert_4931 : SsCert 4931 4325 4240 = true := by decide +kernel
theorem ssCert_4933 : SsCert 4933 4054 4728 = true := by decide +kernel
theorem ssCert_4937 : SsCert 4937 4575 607 = true := by decide +kernel
theorem ssCert_4943 : SsCert 4943 2000 2639 = true := by decide +kernel
theorem ssCert_4951 : SsCert 4951 3629 4751 = true := by decide +kernel
theorem ssCert_4957 : SsCert 4957 1661 1592 = true := by decide +kernel
theorem ssCert_4967 : SsCert 4967 961 322 = true := by decide +kernel
theorem ssCert_4969 : SsCert 4969 49 3647 = true := by decide +kernel
theorem ssCert_4973 : SsCert 4973 1130 2858 = true := by decide +kernel
theorem ssCert_4987 : SsCert 4987 4433 1932 = true := by decide +kernel
theorem ssCert_4993 : SsCert 4993 2537 4815 = true := by decide +kernel
theorem ssCert_4999 : SsCert 4999 2665 1223 = true := by decide +kernel
theorem ssCert_5003 : SsCert 5003 3295 2096 = true := by decide +kernel
theorem ssCert_5009 : SsCert 5009 4497 1122 = true := by decide +kernel
theorem ssCert_5011 : SsCert 5011 1937 3510 = true := by decide +kernel
theorem ssCert_5021 : SsCert 5021 1453 1353 = true := by decide +kernel
theorem ssCert_5023 : SsCert 5023 3407 4466 = true := by decide +kernel
theorem ssCert_5039 : SsCert 5039 439 2956 = true := by decide +kernel
theorem ssCert_5051 : SsCert 5051 1834 1128 = true := by decide +kernel
theorem ssCert_5059 : SsCert 5059 4883 4415 = true := by decide +kernel
theorem ssCert_5077 : SsCert 5077 2437 1367 = true := by decide +kernel
theorem ssCert_5081 : SsCert 5081 4263 3140 = true := by decide +kernel
theorem ssCert_5087 : SsCert 5087 4433 3912 = true := by decide +kernel
theorem ssCert_5099 : SsCert 5099 1590 1373 = true := by decide +kernel
theorem ssCert_5101 : SsCert 5101 1578 2431 = true := by decide +kernel
theorem ssCert_5107 : SsCert 5107 2725 1177 = true := by decide +kernel
theorem ssCert_5113 : SsCert 5113 843 128 = true := by decide +kernel
theorem ssCert_5119 : SsCert 5119 4214 2089 = true := by decide +kernel
theorem ssCert_5147 : SsCert 5147 3015 1525 = true := by decide +kernel
theorem ssCert_5153 : SsCert 5153 4690 1408 = true := by decide +kernel
theorem ssCert_5167 : SsCert 5167 2942 193 = true := by decide +kernel
theorem ssCert_5171 : SsCert 5171 3240 4893 = true := by decide +kernel
theorem ssCert_5179 : SsCert 5179 4775 3175 = true := by decide +kernel
theorem ssCert_5189 : SsCert 5189 2834 1110 = true := by decide +kernel
theorem ssCert_5197 : SsCert 5197 1528 2632 = true := by decide +kernel
theorem ssCert_5209 : SsCert 5209 3453 3988 = true := by decide +kernel
theorem ssCert_5227 : SsCert 5227 4638 1410 = true := by decide +kernel
theorem ssCert_5231 : SsCert 5231 4288 4685 = true := by decide +kernel
theorem ssCert_5233 : SsCert 5233 1678 3190 = true := by decide +kernel
theorem ssCert_5237 : SsCert 5237 1839 5155 = true := by decide +kernel
theorem ssCert_5261 : SsCert 5261 4442 549 = true := by decide +kernel
theorem ssCert_5273 : SsCert 5273 1574 4318 = true := by decide +kernel
theorem ssCert_5279 : SsCert 5279 1992 527 = true := by decide +kernel
theorem ssCert_5281 : SsCert 5281 1044 1339 = true := by decide +kernel
theorem ssCert_5297 : SsCert 5297 4529 1214 = true := by decide +kernel
theorem ssCert_5303 : SsCert 5303 1136 1704 = true := by decide +kernel
theorem ssCert_5309 : SsCert 5309 1682 5225 = true := by decide +kernel
theorem ssCert_5323 : SsCert 5323 2617 2954 = true := by decide +kernel
theorem ssCert_5333 : SsCert 5333 3993 4598 = true := by decide +kernel
theorem ssCert_5347 : SsCert 5347 4591 4629 = true := by decide +kernel
theorem ssCert_5351 : SsCert 5351 805 3660 = true := by decide +kernel
theorem ssCert_5381 : SsCert 5381 1765 1891 = true := by decide +kernel
theorem ssCert_5387 : SsCert 5387 2241 3834 = true := by decide +kernel
theorem ssCert_5393 : SsCert 5393 75 256 = true := by decide +kernel
theorem ssCert_5399 : SsCert 5399 3991 1290 = true := by decide +kernel
theorem ssCert_5407 : SsCert 5407 2601 1919 = true := by decide +kernel
theorem ssCert_5413 : SsCert 5413 2488 5103 = true := by decide +kernel
theorem ssCert_5417 : SsCert 5417 2102 3485 = true := by decide +kernel
theorem ssCert_5419 : SsCert 5419 2149 5009 = true := by decide +kernel
theorem ssCert_5431 : SsCert 5431 270 1216 = true := by decide +kernel
theorem ssCert_5437 : SsCert 5437 2185 1676 = true := by decide +kernel
theorem ssCert_5441 : SsCert 5441 838 4909 = true := by decide +kernel
theorem ssCert_5443 : SsCert 5443 1755 2982 = true := by decide +kernel
theorem ssCert_5449 : SsCert 5449 612 4730 = true := by decide +kernel
theorem ssCert_5471 : SsCert 5471 2955 807 = true := by decide +kernel
theorem ssCert_5477 : SsCert 5477 35 359 = true := by decide +kernel
theorem ssCert_5479 : SsCert 5479 2224 1997 = true := by decide +kernel
theorem ssCert_5483 : SsCert 5483 1888 4641 = true := by decide +kernel
theorem ssCert_5501 : SsCert 5501 3436 752 = true := by decide +kernel
theorem ssCert_5503 : SsCert 5503 5294 3087 = true := by decide +kernel
theorem ssCert_5507 : SsCert 5507 1920 4518 = true := by decide +kernel
theorem ssCert_5519 : SsCert 5519 3013 905 = true := by decide +kernel
theorem ssCert_5521 : SsCert 5521 1201 3791 = true := by decide +kernel
theorem ssCert_5527 : SsCert 5527 5417 292 = true := by decide +kernel
theorem ssCert_5531 : SsCert 5531 3013 847 = true := by decide +kernel
theorem ssCert_5557 : SsCert 5557 3692 1943 = true := by decide +kernel
theorem ssCert_5563 : SsCert 5563 1967 58 = true := by decide +kernel
theorem ssCert_5569 : SsCert 5569 665 5168 = true := by decide +kernel
theorem ssCert_5573 : SsCert 5573 4969 3219 = true := by decide +kernel
theorem ssCert_5581 : SsCert 5581 2849 2163 = true := by decide +kernel
theorem ssCert_5591 : SsCert 5591 2680 1956 = true := by decide +kernel
theorem ssCert_5623 : SsCert 5623 4432 4942 = true := by decide +kernel
theorem ssCert_5639 : SsCert 5639 3603 5247 = true := by decide +kernel
theorem ssCert_5641 : SsCert 5641 1864 2467 = true := by decide +kernel
theorem ssCert_5647 : SsCert 5647 3223 2978 = true := by decide +kernel
theorem ssCert_5651 : SsCert 5651 4665 4319 = true := by decide +kernel
theorem ssCert_5653 : SsCert 5653 3445 4694 = true := by decide +kernel
theorem ssCert_5657 : SsCert 5657 66 778 = true := by decide +kernel
theorem ssCert_5659 : SsCert 5659 2745 5017 = true := by decide +kernel
theorem ssCert_5669 : SsCert 5669 790 997 = true := by decide +kernel
theorem ssCert_5683 : SsCert 5683 663 5518 = true := by decide +kernel
theorem ssCert_5689 : SsCert 5689 4121 3685 = true := by decide +kernel
theorem ssCert_5693 : SsCert 5693 2527 4904 = true := by decide +kernel
theorem ssCert_5701 : SsCert 5701 4632 3682 = true := by decide +kernel
theorem ssCert_5711 : SsCert 5711 2834 836 = true := by decide +kernel
theorem ssCert_5717 : SsCert 5717 5477 4392 = true := by decide +kernel
theorem ssCert_5737 : SsCert 5737 788 2075 = true := by decide +kernel
theorem ssCert_5741 : SsCert 5741 3266 3550 = true := by decide +kernel
theorem ssCert_5743 : SsCert 5743 2221 5406 = true := by decide +kernel
theorem ssCert_5749 : SsCert 5749 2258 2757 = true := by decide +kernel
theorem ssCert_5779 : SsCert 5779 1633 4608 = true := by decide +kernel
theorem ssCert_5783 : SsCert 5783 336 312 = true := by decide +kernel
theorem ssCert_5791 : SsCert 5791 1716 3613 = true := by decide +kernel
theorem ssCert_5801 : SsCert 5801 3007 2231 = true := by decide +kernel
theorem ssCert_5807 : SsCert 5807 1198 1695 = true := by decide +kernel
theorem ssCert_5813 : SsCert 5813 4970 1522 = true := by decide +kernel
theorem ssCert_5821 : SsCert 5821 3883 569 = true := by decide +kernel
theorem ssCert_5827 : SsCert 5827 3069 237 = true := by decide +kernel
theorem ssCert_5839 : SsCert 5839 4660 4359 = true := by decide +kernel
theorem ssCert_5843 : SsCert 5843 4790 3874 = true := by decide +kernel
theorem ssCert_5849 : SsCert 5849 5562 4791 = true := by decide +kernel
theorem ssCert_5851 : SsCert 5851 3032 2053 = true := by decide +kernel
theorem ssCert_5857 : SsCert 5857 1254 2136 = true := by decide +kernel
theorem ssCert_5861 : SsCert 5861 2396 2018 = true := by decide +kernel
theorem ssCert_5867 : SsCert 5867 2670 5046 = true := by decide +kernel
theorem ssCert_5869 : SsCert 5869 4164 4463 = true := by decide +kernel
theorem ssCert_5879 : SsCert 5879 2003 3825 = true := by decide +kernel
theorem ssCert_5881 : SsCert 5881 2859 1273 = true := by decide +kernel
theorem ssCert_5897 : SsCert 5897 5649 842 = true := by decide +kernel
theorem ssCert_5903 : SsCert 5903 5006 307 = true := by decide +kernel
theorem ssCert_5923 : SsCert 5923 1983 1380 = true := by decide +kernel
theorem ssCert_5927 : SsCert 5927 256 245 = true := by decide +kernel
theorem ssCert_5939 : SsCert 5939 5486 3591 = true := by decide +kernel
theorem ssCert_5953 : SsCert 5953 278 2801 = true := by decide +kernel
theorem ssCert_5981 : SsCert 5981 650 3774 = true := by decide +kernel
theorem ssCert_5987 : SsCert 5987 1937 1070 = true := by decide +kernel
theorem ssCert_6007 : SsCert 6007 1128 5829 = true := by decide +kernel
theorem ssCert_6011 : SsCert 6011 1234 3118 = true := by decide +kernel
theorem ssCert_6029 : SsCert 6029 4814 1102 = true := by decide +kernel
theorem ssCert_6037 : SsCert 6037 5905 2017 = true := by decide +kernel
theorem ssCert_6043 : SsCert 6043 4650 760 = true := by decide +kernel
theorem ssCert_6047 : SsCert 6047 629 5477 = true := by decide +kernel
theorem ssCert_6053 : SsCert 6053 361 1464 = true := by decide +kernel
theorem ssCert_6067 : SsCert 6067 3786 5321 = true := by decide +kernel
theorem ssCert_6073 : SsCert 6073 1233 3885 = true := by decide +kernel
theorem ssCert_6079 : SsCert 6079 5416 455 = true := by decide +kernel
theorem ssCert_6089 : SsCert 6089 2574 1113 = true := by decide +kernel
theorem ssCert_6091 : SsCert 6091 5810 3890 = true := by decide +kernel
theorem ssCert_6101 : SsCert 6101 601 4436 = true := by decide +kernel
theorem ssCert_6113 : SsCert 6113 1036 1238 = true := by decide +kernel
theorem ssCert_6121 : SsCert 6121 4966 5939 = true := by decide +kernel
theorem ssCert_6131 : SsCert 6131 51 3134 = true := by decide +kernel
theorem ssCert_6133 : SsCert 6133 835 4304 = true := by decide +kernel
theorem ssCert_6143 : SsCert 6143 1887 5078 = true := by decide +kernel
theorem ssCert_6151 : SsCert 6151 886 3891 = true := by decide +kernel
theorem ssCert_6163 : SsCert 6163 2079 5143 = true := by decide +kernel
theorem ssCert_6173 : SsCert 6173 3728 4791 = true := by decide +kernel
theorem ssCert_6197 : SsCert 6197 615 1265 = true := by decide +kernel
theorem ssCert_6199 : SsCert 6199 3087 802 = true := by decide +kernel
theorem ssCert_6203 : SsCert 6203 2103 1434 = true := by decide +kernel
theorem ssCert_6211 : SsCert 6211 2362 4207 = true := by decide +kernel
theorem ssCert_6217 : SsCert 6217 1934 592 = true := by decide +kernel
theorem ssCert_6221 : SsCert 6221 396 2786 = true := by decide +kernel
theorem ssCert_6229 : SsCert 6229 4130 4088 = true := by decide +kernel
theorem ssCert_6247 : SsCert 6247 2581 2573 = true := by decide +kernel
theorem ssCert_6257 : SsCert 6257 3169 3591 = true := by decide +kernel
theorem ssCert_6263 : SsCert 6263 4140 750 = true := by decide +kernel
theorem ssCert_6269 : SsCert 6269 3771 297 = true := by decide +kernel
theorem ssCert_6271 : SsCert 6271 3577 1446 = true := by decide +kernel
theorem ssCert_6277 : SsCert 6277 3355 3833 = true := by decide +kernel
theorem ssCert_6287 : SsCert 6287 1970 2454 = true := by decide +kernel
theorem ssCert_6299 : SsCert 6299 2629 1571 = true := by decide +kernel
theorem ssCert_6301 : SsCert 6301 5861 4268 = true := by decide +kernel
theorem ssCert_6311 : SsCert 6311 218 2552 = true := by decide +kernel
theorem ssCert_6317 : SsCert 6317 1768 3610 = true := by decide +kernel
theorem ssCert_6323 : SsCert 6323 3641 4299 = true := by decide +kernel
theorem ssCert_6329 : SsCert 6329 404 2614 = true := by decide +kernel
theorem ssCert_6337 : SsCert 6337 1462 3408 = true := by decide +kernel
theorem ssCert_6343 : SsCert 6343 3038 1752 = true := by decide +kernel
theorem ssCert_6353 : SsCert 6353 2264 1374 = true := by decide +kernel
theorem ssCert_6359 : SsCert 6359 1134 198 = true := by decide +kernel
theorem ssCert_6361 : SsCert 6361 1587 1668 = true := by decide +kernel
theorem ssCert_6367 : SsCert 6367 4528 1359 = true := by decide +kernel
theorem ssCert_6373 : SsCert 6373 3800 1346 = true := by decide +kernel
theorem ssCert_6379 : SsCert 6379 5236 1186 = true := by decide +kernel
theorem ssCert_6389 : SsCert 6389 2721 2196 = true := by decide +kernel
theorem ssCert_6397 : SsCert 6397 3811 225 = true := by decide +kernel
theorem ssCert_6421 : SsCert 6421 5667 3722 = true := by decide +kernel
theorem ssCert_6427 : SsCert 6427 4959 432 = true := by decide +kernel
theorem ssCert_6449 : SsCert 6449 5161 3778 = true := by decide +kernel
theorem ssCert_6451 : SsCert 6451 5214 4788 = true := by decide +kernel
theorem ssCert_6469 : SsCert 6469 2433 913 = true := by decide +kernel
theorem ssCert_6473 : SsCert 6473 4722 1501 = true := by decide +kernel
theorem ssCert_6481 : SsCert 6481 4594 5302 = true := by decide +kernel
theorem ssCert_6491 : SsCert 6491 1980 6462 = true := by decide +kernel
theorem ssCert_6521 : SsCert 6521 2527 2608 = true := by decide +kernel
theorem ssCert_6529 : SsCert 6529 991 5135 = true := by decide +kernel
theorem ssCert_6547 : SsCert 6547 5855 3515 = true := by decide +kernel
theorem ssCert_6551 : SsCert 6551 2145 4134 = true := by decide +kernel
theorem ssCert_6553 : SsCert 6553 2839 3679 = true := by decide +kernel
theorem ssCert_6563 : SsCert 6563 4640 4345 = true := by decide +kernel
theorem ssCert_6569 : SsCert 6569 2966 3635 = true := by decide +kernel
theorem ssCert_6571 : SsCert 6571 3467 6247 = true := by decide +kernel
theorem ssCert_6577 : SsCert 6577 2638 2334 = true := by decide +kernel
theorem ssCert_6581 : SsCert 6581 3785 2093 = true := by decide +kernel
theorem ssCert_6599 : SsCert 6599 6128 918 = true := by decide +kernel
theorem ssCert_6607 : SsCert 6607 2373 5221 = true := by decide +kernel
theorem ssCert_6619 : SsCert 6619 1381 4325 = true := by decide +kernel
theorem ssCert_6637 : SsCert 6637 5549 1710 = true := by decide +kernel
theorem ssCert_6653 : SsCert 6653 2994 834 = true := by decide +kernel
theorem ssCert_6659 : SsCert 6659 5812 4152 = true := by decide +kernel
theorem ssCert_6661 : SsCert 6661 5781 5076 = true := by decide +kernel
theorem ssCert_6673 : SsCert 6673 2081 2715 = true := by decide +kernel
theorem ssCert_6679 : SsCert 6679 5783 2366 = true := by decide +kernel
theorem ssCert_6689 : SsCert 6689 1709 1434 = true := by decide +kernel
theorem ssCert_6691 : SsCert 6691 2382 520 = true := by decide +kernel
theorem ssCert_6701 : SsCert 6701 3292 1793 = true := by decide +kernel
theorem ssCert_6703 : SsCert 6703 4250 5428 = true := by decide +kernel
theorem ssCert_6709 : SsCert 6709 3556 5280 = true := by decide +kernel
theorem ssCert_6719 : SsCert 6719 1082 3128 = true := by decide +kernel
theorem ssCert_6733 : SsCert 6733 3377 2843 = true := by decide +kernel
theorem ssCert_6737 : SsCert 6737 5880 3897 = true := by decide +kernel
theorem ssCert_6761 : SsCert 6761 5270 2497 = true := by decide +kernel
theorem ssCert_6763 : SsCert 6763 3559 1023 = true := by decide +kernel
theorem ssCert_6779 : SsCert 6779 3339 4237 = true := by decide +kernel
theorem ssCert_6781 : SsCert 6781 4230 925 = true := by decide +kernel
theorem ssCert_6791 : SsCert 6791 2772 5159 = true := by decide +kernel
theorem ssCert_6793 : SsCert 6793 2739 6284 = true := by decide +kernel
theorem ssCert_6803 : SsCert 6803 2693 5328 = true := by decide +kernel
theorem ssCert_6823 : SsCert 6823 4980 1624 = true := by decide +kernel
theorem ssCert_6827 : SsCert 6827 1048 6216 = true := by decide +kernel
theorem ssCert_6829 : SsCert 6829 6601 6653 = true := by decide +kernel
theorem ssCert_6833 : SsCert 6833 5993 3642 = true := by decide +kernel
theorem ssCert_6841 : SsCert 6841 5555 6451 = true := by decide +kernel
theorem ssCert_6857 : SsCert 6857 3130 3600 = true := by decide +kernel
theorem ssCert_6863 : SsCert 6863 2892 4430 = true := by decide +kernel
theorem ssCert_6869 : SsCert 6869 907 3261 = true := by decide +kernel
theorem ssCert_6871 : SsCert 6871 132 3426 = true := by decide +kernel
theorem ssCert_6883 : SsCert 6883 1004 3034 = true := by decide +kernel
theorem ssCert_6899 : SsCert 6899 4686 3486 = true := by decide +kernel
theorem ssCert_6907 : SsCert 6907 2297 5258 = true := by decide +kernel
theorem ssCert_6911 : SsCert 6911 1650 4084 = true := by decide +kernel
theorem ssCert_6917 : SsCert 6917 6147 1574 = true := by decide +kernel
theorem ssCert_6947 : SsCert 6947 4187 309 = true := by decide +kernel
theorem ssCert_6949 : SsCert 6949 4686 6706 = true := by decide +kernel
theorem ssCert_6959 : SsCert 6959 1355 4270 = true := by decide +kernel
theorem ssCert_6961 : SsCert 6961 6362 934 = true := by decide +kernel
theorem ssCert_6967 : SsCert 6967 5064 17 = true := by decide +kernel
theorem ssCert_6971 : SsCert 6971 6493 568 = true := by decide +kernel
theorem ssCert_6977 : SsCert 6977 6254 102 = true := by decide +kernel
theorem ssCert_6983 : SsCert 6983 3680 5715 = true := by decide +kernel
theorem ssCert_6991 : SsCert 6991 2292 2930 = true := by decide +kernel
theorem ssCert_6997 : SsCert 6997 4795 708 = true := by decide +kernel
theorem ssCert_7001 : SsCert 7001 5926 1961 = true := by decide +kernel
theorem ssCert_7013 : SsCert 7013 3857 6723 = true := by decide +kernel
theorem ssCert_7019 : SsCert 7019 1001 6970 = true := by decide +kernel
theorem ssCert_7027 : SsCert 7027 2618 562 = true := by decide +kernel
theorem ssCert_7039 : SsCert 7039 4412 3169 = true := by decide +kernel
theorem ssCert_7043 : SsCert 7043 6789 1613 = true := by decide +kernel
theorem ssCert_7057 : SsCert 7057 5791 6021 = true := by decide +kernel
theorem ssCert_7069 : SsCert 7069 1209 2376 = true := by decide +kernel
theorem ssCert_7079 : SsCert 7079 6276 2162 = true := by decide +kernel
theorem ssCert_7103 : SsCert 7103 2 6186 = true := by decide +kernel
theorem ssCert_7109 : SsCert 7109 583 4717 = true := by decide +kernel
theorem ssCert_7121 : SsCert 7121 6608 2213 = true := by decide +kernel
theorem ssCert_7127 : SsCert 7127 1237 4919 = true := by decide +kernel
theorem ssCert_7129 : SsCert 7129 4224 970 = true := by decide +kernel
theorem ssCert_7151 : SsCert 7151 452 19 = true := by decide +kernel
theorem ssCert_7159 : SsCert 7159 2365 1917 = true := by decide +kernel
theorem ssCert_7177 : SsCert 7177 1238 1998 = true := by decide +kernel
theorem ssCert_7187 : SsCert 7187 7031 1536 = true := by decide +kernel
theorem ssCert_7193 : SsCert 7193 1837 945 = true := by decide +kernel
theorem ssCert_7207 : SsCert 7207 6199 6450 = true := by decide +kernel
theorem ssCert_7211 : SsCert 7211 4154 3853 = true := by decide +kernel
theorem ssCert_7213 : SsCert 7213 2403 2595 = true := by decide +kernel
theorem ssCert_7219 : SsCert 7219 4079 6374 = true := by decide +kernel
theorem ssCert_7229 : SsCert 7229 5320 3007 = true := by decide +kernel
theorem ssCert_7237 : SsCert 7237 3991 2733 = true := by decide +kernel
theorem ssCert_7243 : SsCert 7243 7125 5686 = true := by decide +kernel
theorem ssCert_7247 : SsCert 7247 3241 1172 = true := by decide +kernel
theorem ssCert_7253 : SsCert 7253 3588 1970 = true := by decide +kernel
theorem ssCert_7283 : SsCert 7283 2972 6464 = true := by decide +kernel
theorem ssCert_7297 : SsCert 7297 5053 6238 = true := by decide +kernel
theorem ssCert_7307 : SsCert 7307 6490 6174 = true := by decide +kernel
theorem ssCert_7309 : SsCert 7309 187 1603 = true := by decide +kernel
theorem ssCert_7321 : SsCert 7321 358 1550 = true := by decide +kernel
theorem ssCert_7331 : SsCert 7331 2325 600 = true := by decide +kernel
theorem ssCert_7333 : SsCert 7333 5563 3131 = true := by decide +kernel
theorem ssCert_7349 : SsCert 7349 4870 1196 = true := by decide +kernel
theorem ssCert_7351 : SsCert 7351 1345 4863 = true := by decide +kernel
theorem ssCert_7369 : SsCert 7369 5228 4913 = true := by decide +kernel
theorem ssCert_7393 : SsCert 7393 4395 1468 = true := by decide +kernel
theorem ssCert_7411 : SsCert 7411 5554 4608 = true := by decide +kernel
theorem ssCert_7417 : SsCert 7417 5039 5983 = true := by decide +kernel
theorem ssCert_7433 : SsCert 7433 6619 7378 = true := by decide +kernel
theorem ssCert_7451 : SsCert 7451 7387 5804 = true := by decide +kernel
theorem ssCert_7457 : SsCert 7457 4846 5941 = true := by decide +kernel
theorem ssCert_7459 : SsCert 7459 503 4921 = true := by decide +kernel
theorem ssCert_7477 : SsCert 7477 4497 175 = true := by decide +kernel
theorem ssCert_7481 : SsCert 7481 2311 925 = true := by decide +kernel
theorem ssCert_7487 : SsCert 7487 4275 1269 = true := by decide +kernel
theorem ssCert_7489 : SsCert 7489 6456 4778 = true := by decide +kernel
theorem ssCert_7499 : SsCert 7499 118 2097 = true := by decide +kernel
theorem ssCert_7507 : SsCert 7507 1276 6621 = true := by decide +kernel
theorem ssCert_7517 : SsCert 7517 6976 3054 = true := by decide +kernel
theorem ssCert_7523 : SsCert 7523 7220 4236 = true := by decide +kernel
theorem ssCert_7529 : SsCert 7529 4965 5095 = true := by decide +kernel
theorem ssCert_7537 : SsCert 7537 3535 3041 = true := by decide +kernel
theorem ssCert_7541 : SsCert 7541 4765 772 = true := by decide +kernel
theorem ssCert_7547 : SsCert 7547 2866 4478 = true := by decide +kernel
theorem ssCert_7549 : SsCert 7549 194 1424 = true := by decide +kernel
theorem ssCert_7559 : SsCert 7559 2874 469 = true := by decide +kernel
theorem ssCert_7561 : SsCert 7561 2719 2780 = true := by decide +kernel
theorem ssCert_7573 : SsCert 7573 2742 6512 = true := by decide +kernel
theorem ssCert_7577 : SsCert 7577 6592 2317 = true := by decide +kernel
theorem ssCert_7583 : SsCert 7583 6921 6646 = true := by decide +kernel
theorem ssCert_7589 : SsCert 7589 4627 749 = true := by decide +kernel
theorem ssCert_7591 : SsCert 7591 5556 3991 = true := by decide +kernel
theorem ssCert_7603 : SsCert 7603 2907 5542 = true := by decide +kernel
theorem ssCert_7607 : SsCert 7607 2130 2927 = true := by decide +kernel
theorem ssCert_7621 : SsCert 7621 3205 3896 = true := by decide +kernel
theorem ssCert_7639 : SsCert 7639 3511 6457 = true := by decide +kernel
theorem ssCert_7643 : SsCert 7643 4021 7272 = true := by decide +kernel
theorem ssCert_7649 : SsCert 7649 5259 2786 = true := by decide +kernel
theorem ssCert_7669 : SsCert 7669 6930 2706 = true := by decide +kernel
theorem ssCert_7673 : SsCert 7673 5386 1931 = true := by decide +kernel
theorem ssCert_7681 : SsCert 7681 1773 7240 = true := by decide +kernel
theorem ssCert_7687 : SsCert 7687 4717 716 = true := by decide +kernel
theorem ssCert_7691 : SsCert 7691 94 1776 = true := by decide +kernel
theorem ssCert_7699 : SsCert 7699 96 2857 = true := by decide +kernel
theorem ssCert_7703 : SsCert 7703 3953 5371 = true := by decide +kernel
theorem ssCert_7717 : SsCert 7717 7096 3210 = true := by decide +kernel
theorem ssCert_7723 : SsCert 7723 3803 4526 = true := by decide +kernel
theorem ssCert_7727 : SsCert 7727 3409 415 = true := by decide +kernel
theorem ssCert_7741 : SsCert 7741 1592 5004 = true := by decide +kernel
theorem ssCert_7753 : SsCert 7753 1650 113 = true := by decide +kernel
theorem ssCert_7757 : SsCert 7757 7020 2425 = true := by decide +kernel
theorem ssCert_7759 : SsCert 7759 2175 6390 = true := by decide +kernel
theorem ssCert_7789 : SsCert 7789 2354 210 = true := by decide +kernel
theorem ssCert_7793 : SsCert 7793 5793 2777 = true := by decide +kernel
theorem ssCert_7817 : SsCert 7817 5247 1716 = true := by decide +kernel
theorem ssCert_7823 : SsCert 7823 6233 217 = true := by decide +kernel
theorem ssCert_7829 : SsCert 7829 7408 2821 = true := by decide +kernel
theorem ssCert_7841 : SsCert 7841 4154 3514 = true := by decide +kernel
theorem ssCert_7853 : SsCert 7853 3860 2481 = true := by decide +kernel
theorem ssCert_7867 : SsCert 7867 2421 5529 = true := by decide +kernel
theorem ssCert_7873 : SsCert 7873 3943 981 = true := by decide +kernel
theorem ssCert_7877 : SsCert 7877 5527 5298 = true := by decide +kernel
theorem ssCert_7879 : SsCert 7879 2839 156 = true := by decide +kernel
theorem ssCert_7883 : SsCert 7883 1014 1098 = true := by decide +kernel
theorem ssCert_7901 : SsCert 7901 5198 1638 = true := by decide +kernel
theorem ssCert_7907 : SsCert 7907 4698 3751 = true := by decide +kernel
theorem ssCert_7919 : SsCert 7919 3675 4636 = true := by decide +kernel
theorem ssCert_7927 : SsCert 7927 7464 4224 = true := by decide +kernel
theorem ssCert_7933 : SsCert 7933 5329 329 = true := by decide +kernel
theorem ssCert_7937 : SsCert 7937 4524 3956 = true := by decide +kernel
theorem ssCert_7949 : SsCert 7949 176 7124 = true := by decide +kernel
theorem ssCert_7951 : SsCert 7951 6195 2576 = true := by decide +kernel
theorem ssCert_7963 : SsCert 7963 2963 4063 = true := by decide +kernel
theorem ssCert_7993 : SsCert 7993 3219 7023 = true := by decide +kernel
theorem ssCert_8009 : SsCert 8009 7538 3362 = true := by decide +kernel
theorem ssCert_8011 : SsCert 8011 3808 3522 = true := by decide +kernel
theorem ssCert_8017 : SsCert 8017 4618 4655 = true := by decide +kernel
theorem ssCert_8039 : SsCert 8039 6669 4738 = true := by decide +kernel
theorem ssCert_8053 : SsCert 8053 4111 2973 = true := by decide +kernel
theorem ssCert_8059 : SsCert 8059 992 6120 = true := by decide +kernel
theorem ssCert_8069 : SsCert 8069 482 2396 = true := by decide +kernel
theorem ssCert_8081 : SsCert 8081 1687 4231 = true := by decide +kernel
theorem ssCert_8087 : SsCert 8087 3287 4513 = true := by decide +kernel
theorem ssCert_8089 : SsCert 8089 4117 6491 = true := by decide +kernel
theorem ssCert_8093 : SsCert 8093 3378 2035 = true := by decide +kernel
theorem ssCert_8101 : SsCert 8101 5461 4733 = true := by decide +kernel
theorem ssCert_8111 : SsCert 8111 7016 5875 = true := by decide +kernel
theorem ssCert_8117 : SsCert 8117 498 2239 = true := by decide +kernel
theorem ssCert_8123 : SsCert 8123 732 8049 = true := by decide +kernel
theorem ssCert_8147 : SsCert 8147 2371 5028 = true := by decide +kernel
theorem ssCert_8161 : SsCert 8161 7623 1848 = true := by decide +kernel
theorem ssCert_8167 : SsCert 8167 5583 3038 = true := by decide +kernel
theorem ssCert_8171 : SsCert 8171 1589 7913 = true := by decide +kernel
theorem ssCert_8179 : SsCert 8179 5064 831 = true := by decide +kernel
theorem ssCert_8191 : SsCert 8191 4789 3656 = true := by decide +kernel
theorem ssCert_8209 : SsCert 8209 1250 6924 = true := by decide +kernel
theorem ssCert_8219 : SsCert 8219 4307 602 = true := by decide +kernel
theorem ssCert_8221 : SsCert 8221 6704 5199 = true := by decide +kernel
theorem ssCert_8231 : SsCert 8231 2945 7954 = true := by decide +kernel
theorem ssCert_8233 : SsCert 8233 7110 6048 = true := by decide +kernel
theorem ssCert_8237 : SsCert 8237 7530 5951 = true := by decide +kernel
theorem ssCert_8243 : SsCert 8243 8217 1566 = true := by decide +kernel
theorem ssCert_8263 : SsCert 8263 6774 5901 = true := by decide +kernel
theorem ssCert_8269 : SsCert 8269 4999 1729 = true := by decide +kernel
theorem ssCert_8273 : SsCert 8273 1211 5813 = true := by decide +kernel
theorem ssCert_8287 : SsCert 8287 3852 2337 = true := by decide +kernel
theorem ssCert_8291 : SsCert 8291 6457 6713 = true := by decide +kernel
theorem ssCert_8293 : SsCert 8293 3916 351 = true := by decide +kernel
theorem ssCert_8297 : SsCert 8297 5037 8064 = true := by decide +kernel
theorem ssCert_8311 : SsCert 8311 2114 2438 = true := by decide +kernel
theorem ssCert_8317 : SsCert 8317 6132 6365 = true := by decide +kernel
theorem ssCert_8329 : SsCert 8329 6481 5019 = true := by decide +kernel
theorem ssCert_8353 : SsCert 8353 7961 837 = true := by decide +kernel
theorem ssCert_8363 : SsCert 8363 212 1093 = true := by decide +kernel
theorem ssCert_8369 : SsCert 8369 4042 3956 = true := by decide +kernel
theorem ssCert_8377 : SsCert 8377 1171 2991 = true := by decide +kernel
theorem ssCert_8387 : SsCert 8387 7670 6787 = true := by decide +kernel
theorem ssCert_8389 : SsCert 8389 5323 588 = true := by decide +kernel
theorem ssCert_8419 : SsCert 8419 2442 4963 = true := by decide +kernel
theorem ssCert_8423 : SsCert 8423 2504 2772 = true := by decide +kernel
theorem ssCert_8429 : SsCert 8429 7122 5017 = true := by decide +kernel
theorem ssCert_8431 : SsCert 8431 7620 6897 = true := by decide +kernel
theorem ssCert_8443 : SsCert 8443 3317 3446 = true := by decide +kernel
theorem ssCert_8447 : SsCert 8447 8055 1979 = true := by decide +kernel
theorem ssCert_8461 : SsCert 8461 7267 4325 = true := by decide +kernel
theorem ssCert_8467 : SsCert 8467 8106 5506 = true := by decide +kernel
theorem ssCert_8501 : SsCert 8501 5546 7723 = true := by decide +kernel
theorem ssCert_8513 : SsCert 8513 2186 4204 = true := by decide +kernel
theorem ssCert_8521 : SsCert 8521 280 36 = true := by decide +kernel
theorem ssCert_8527 : SsCert 8527 6880 4928 = true := by decide +kernel
theorem ssCert_8537 : SsCert 8537 3229 169 = true := by decide +kernel
theorem ssCert_8539 : SsCert 8539 4815 612 = true := by decide +kernel
theorem ssCert_8543 : SsCert 8543 2992 3611 = true := by decide +kernel
theorem ssCert_8563 : SsCert 8563 1493 7141 = true := by decide +kernel
theorem ssCert_8573 : SsCert 8573 8489 8500 = true := by decide +kernel
theorem ssCert_8581 : SsCert 8581 4576 7415 = true := by decide +kernel
theorem ssCert_8597 : SsCert 8597 5169 3507 = true := by decide +kernel
theorem ssCert_8599 : SsCert 8599 7526 8190 = true := by decide +kernel
theorem ssCert_8609 : SsCert 8609 3060 5080 = true := by decide +kernel
theorem ssCert_8623 : SsCert 8623 2292 3691 = true := by decide +kernel
theorem ssCert_8627 : SsCert 8627 4030 29 = true := by decide +kernel
theorem ssCert_8629 : SsCert 8629 7382 3591 = true := by decide +kernel
theorem ssCert_8641 : SsCert 8641 2272 4246 = true := by decide +kernel
theorem ssCert_8647 : SsCert 8647 7362 5804 = true := by decide +kernel
theorem ssCert_8663 : SsCert 8663 6311 5861 = true := by decide +kernel
theorem ssCert_8669 : SsCert 8669 3996 4333 = true := by decide +kernel
theorem ssCert_8677 : SsCert 8677 1401 2593 = true := by decide +kernel
theorem ssCert_8681 : SsCert 8681 2052 4461 = true := by decide +kernel
theorem ssCert_8689 : SsCert 8689 1806 1415 = true := by decide +kernel
theorem ssCert_8693 : SsCert 8693 7292 7547 = true := by decide +kernel
theorem ssCert_8699 : SsCert 8699 6552 5388 = true := by decide +kernel
theorem ssCert_8707 : SsCert 8707 5638 6881 = true := by decide +kernel
theorem ssCert_8713 : SsCert 8713 7487 6161 = true := by decide +kernel
theorem ssCert_8719 : SsCert 8719 157 4176 = true := by decide +kernel
theorem ssCert_8731 : SsCert 8731 6838 1448 = true := by decide +kernel
theorem ssCert_8737 : SsCert 8737 260 3972 = true := by decide +kernel
theorem ssCert_8741 : SsCert 8741 2962 1813 = true := by decide +kernel
theorem ssCert_8747 : SsCert 8747 8609 4266 = true := by decide +kernel
theorem ssCert_8753 : SsCert 8753 4756 4664 = true := by decide +kernel
theorem ssCert_8761 : SsCert 8761 3097 3584 = true := by decide +kernel
theorem ssCert_8779 : SsCert 8779 6612 1513 = true := by decide +kernel
theorem ssCert_8783 : SsCert 8783 1378 6299 = true := by decide +kernel
theorem ssCert_8803 : SsCert 8803 197 7763 = true := by decide +kernel
theorem ssCert_8807 : SsCert 8807 7417 971 = true := by decide +kernel
theorem ssCert_8819 : SsCert 8819 264 5332 = true := by decide +kernel
theorem ssCert_8821 : SsCert 8821 2000 3781 = true := by decide +kernel
theorem ssCert_8831 : SsCert 8831 3391 1901 = true := by decide +kernel
theorem ssCert_8837 : SsCert 8837 3593 3471 = true := by decide +kernel
theorem ssCert_8839 : SsCert 8839 1157 5014 = true := by decide +kernel
theorem ssCert_8849 : SsCert 8849 6477 8561 = true := by decide +kernel
theorem ssCert_8861 : SsCert 8861 616 647 = true := by decide +kernel
theorem ssCert_8863 : SsCert 8863 2841 355 = true := by decide +kernel
theorem ssCert_8867 : SsCert 8867 3090 6405 = true := by decide +kernel
theorem ssCert_8887 : SsCert 8887 1989 2846 = true := by decide +kernel
theorem ssCert_8893 : SsCert 8893 1776 3268 = true := by decide +kernel
theorem ssCert_8923 : SsCert 8923 7339 7645 = true := by decide +kernel
theorem ssCert_8929 : SsCert 8929 10 6442 = true := by decide +kernel
theorem ssCert_8933 : SsCert 8933 8795 4334 = true := by decide +kernel
theorem ssCert_8941 : SsCert 8941 4722 684 = true := by decide +kernel
theorem ssCert_8951 : SsCert 8951 6036 5001 = true := by decide +kernel
theorem ssCert_8963 : SsCert 8963 6518 1250 = true := by decide +kernel
theorem ssCert_8969 : SsCert 8969 3249 2528 = true := by decide +kernel
theorem ssCert_8971 : SsCert 8971 7638 6788 = true := by decide +kernel
theorem ssCert_8999 : SsCert 8999 5473 8682 = true := by decide +kernel
theorem ssCert_9001 : SsCert 9001 1020 6891 = true := by decide +kernel
theorem ssCert_9007 : SsCert 9007 2033 3663 = true := by decide +kernel
theorem ssCert_9011 : SsCert 9011 729 577 = true := by decide +kernel
theorem ssCert_9013 : SsCert 9013 8415 676 = true := by decide +kernel
theorem ssCert_9029 : SsCert 9029 2645 2130 = true := by decide +kernel
theorem ssCert_9041 : SsCert 9041 7829 6250 = true := by decide +kernel
theorem ssCert_9043 : SsCert 9043 7460 4143 = true := by decide +kernel
theorem ssCert_9049 : SsCert 9049 4849 4640 = true := by decide +kernel
theorem ssCert_9059 : SsCert 9059 1331 5290 = true := by decide +kernel
theorem ssCert_9067 : SsCert 9067 7910 7280 = true := by decide +kernel
theorem ssCert_9091 : SsCert 9091 1869 4344 = true := by decide +kernel
theorem ssCert_9103 : SsCert 9103 8008 1003 = true := by decide +kernel
theorem ssCert_9109 : SsCert 9109 5620 5169 = true := by decide +kernel
theorem ssCert_9127 : SsCert 9127 1427 4028 = true := by decide +kernel
theorem ssCert_9133 : SsCert 9133 2868 1676 = true := by decide +kernel
theorem ssCert_9137 : SsCert 9137 1710 5658 = true := by decide +kernel
theorem ssCert_9151 : SsCert 9151 8766 1185 = true := by decide +kernel
theorem ssCert_9157 : SsCert 9157 2017 3051 = true := by decide +kernel
theorem ssCert_9161 : SsCert 9161 1503 7927 = true := by decide +kernel
theorem ssCert_9173 : SsCert 9173 3540 7828 = true := by decide +kernel
theorem ssCert_9181 : SsCert 9181 3370 1116 = true := by decide +kernel
theorem ssCert_9187 : SsCert 9187 6668 4612 = true := by decide +kernel
theorem ssCert_9199 : SsCert 9199 1690 1394 = true := by decide +kernel
theorem ssCert_9203 : SsCert 9203 3348 6811 = true := by decide +kernel
theorem ssCert_9209 : SsCert 9209 5038 1662 = true := by decide +kernel
theorem ssCert_9221 : SsCert 9221 6860 4200 = true := by decide +kernel
theorem ssCert_9227 : SsCert 9227 3190 7431 = true := by decide +kernel
theorem ssCert_9239 : SsCert 9239 3414 4708 = true := by decide +kernel
theorem ssCert_9241 : SsCert 9241 6588 3208 = true := by decide +kernel
theorem ssCert_9257 : SsCert 9257 5084 3500 = true := by decide +kernel
theorem ssCert_9277 : SsCert 9277 3781 9200 = true := by decide +kernel
theorem ssCert_9281 : SsCert 9281 3565 7224 = true := by decide +kernel
theorem ssCert_9283 : SsCert 9283 7122 420 = true := by decide +kernel
theorem ssCert_9293 : SsCert 9293 1525 6910 = true := by decide +kernel
theorem ssCert_9311 : SsCert 9311 8141 4985 = true := by decide +kernel
theorem ssCert_9319 : SsCert 9319 8365 6058 = true := by decide +kernel
theorem ssCert_9323 : SsCert 9323 6384 3326 = true := by decide +kernel
theorem ssCert_9337 : SsCert 9337 6221 7870 = true := by decide +kernel
theorem ssCert_9341 : SsCert 9341 8583 2886 = true := by decide +kernel
theorem ssCert_9343 : SsCert 9343 6911 5464 = true := by decide +kernel
theorem ssCert_9349 : SsCert 9349 6217 7021 = true := by decide +kernel
theorem ssCert_9371 : SsCert 9371 4021 758 = true := by decide +kernel
theorem ssCert_9377 : SsCert 9377 3450 660 = true := by decide +kernel
theorem ssCert_9391 : SsCert 9391 6837 4075 = true := by decide +kernel
theorem ssCert_9397 : SsCert 9397 6966 3724 = true := by decide +kernel
theorem ssCert_9403 : SsCert 9403 4735 3319 = true := by decide +kernel
theorem ssCert_9413 : SsCert 9413 1203 5244 = true := by decide +kernel
theorem ssCert_9419 : SsCert 9419 9040 3235 = true := by decide +kernel
theorem ssCert_9421 : SsCert 9421 128 6953 = true := by decide +kernel
theorem ssCert_9431 : SsCert 9431 8885 4363 = true := by decide +kernel
theorem ssCert_9433 : SsCert 9433 5151 4416 = true := by decide +kernel
theorem ssCert_9437 : SsCert 9437 8891 4439 = true := by decide +kernel
theorem ssCert_9439 : SsCert 9439 4544 6673 = true := by decide +kernel
theorem ssCert_9461 : SsCert 9461 6664 2802 = true := by decide +kernel
theorem ssCert_9463 : SsCert 9463 6844 7413 = true := by decide +kernel
theorem ssCert_9467 : SsCert 9467 1855 5893 = true := by decide +kernel
theorem ssCert_9473 : SsCert 9473 5125 1409 = true := by decide +kernel
theorem ssCert_9479 : SsCert 9479 9163 9122 = true := by decide +kernel
theorem ssCert_9491 : SsCert 9491 9235 6430 = true := by decide +kernel
theorem ssCert_9497 : SsCert 9497 4156 1507 = true := by decide +kernel
theorem ssCert_9511 : SsCert 9511 8194 1466 = true := by decide +kernel
theorem ssCert_9521 : SsCert 9521 2724 7964 = true := by decide +kernel
theorem ssCert_9533 : SsCert 9533 454 8999 = true := by decide +kernel
theorem ssCert_9539 : SsCert 9539 8727 5720 = true := by decide +kernel
theorem ssCert_9547 : SsCert 9547 6054 3645 = true := by decide +kernel
theorem ssCert_9551 : SsCert 9551 5544 272 = true := by decide +kernel
theorem ssCert_9587 : SsCert 9587 4709 5327 = true := by decide +kernel
theorem ssCert_9601 : SsCert 9601 9013 8872 = true := by decide +kernel
theorem ssCert_9613 : SsCert 9613 7206 677 = true := by decide +kernel
theorem ssCert_9619 : SsCert 9619 7810 5101 = true := by decide +kernel
theorem ssCert_9623 : SsCert 9623 413 6674 = true := by decide +kernel
theorem ssCert_9629 : SsCert 9629 3522 8265 = true := by decide +kernel
theorem ssCert_9631 : SsCert 9631 7955 1022 = true := by decide +kernel
theorem ssCert_9643 : SsCert 9643 3358 120 = true := by decide +kernel
theorem ssCert_9649 : SsCert 9649 6183 935 = true := by decide +kernel
theorem ssCert_9661 : SsCert 9661 8621 3853 = true := by decide +kernel
theorem ssCert_9677 : SsCert 9677 528 1371 = true := by decide +kernel
theorem ssCert_9679 : SsCert 9679 3436 8294 = true := by decide +kernel
theorem ssCert_9689 : SsCert 9689 3574 9062 = true := by decide +kernel
theorem ssCert_9697 : SsCert 9697 7215 5111 = true := by decide +kernel
theorem ssCert_9719 : SsCert 9719 7929 7937 = true := by decide +kernel
theorem ssCert_9721 : SsCert 9721 232 2137 = true := by decide +kernel
theorem ssCert_9733 : SsCert 9733 1982 9435 = true := by decide +kernel
theorem ssCert_9739 : SsCert 9739 8844 5828 = true := by decide +kernel
theorem ssCert_9743 : SsCert 9743 535 8141 = true := by decide +kernel
theorem ssCert_9749 : SsCert 9749 8798 8154 = true := by decide +kernel
theorem ssCert_9767 : SsCert 9767 6961 2757 = true := by decide +kernel
theorem ssCert_9769 : SsCert 9769 6341 2955 = true := by decide +kernel
theorem ssCert_9781 : SsCert 9781 1531 2625 = true := by decide +kernel
theorem ssCert_9787 : SsCert 9787 7975 2396 = true := by decide +kernel
theorem ssCert_9791 : SsCert 9791 5798 3904 = true := by decide +kernel
theorem ssCert_9803 : SsCert 9803 9366 4760 = true := by decide +kernel
theorem ssCert_9811 : SsCert 9811 3428 6026 = true := by decide +kernel
theorem ssCert_9817 : SsCert 9817 7444 2338 = true := by decide +kernel
theorem ssCert_9829 : SsCert 9829 852 2272 = true := by decide +kernel
theorem ssCert_9833 : SsCert 9833 7949 2330 = true := by decide +kernel
theorem ssCert_9839 : SsCert 9839 1214 6460 = true := by decide +kernel
theorem ssCert_9851 : SsCert 9851 9515 9596 = true := by decide +kernel
theorem ssCert_9857 : SsCert 9857 4795 6178 = true := by decide +kernel
theorem ssCert_9859 : SsCert 9859 4300 8104 = true := by decide +kernel
theorem ssCert_9871 : SsCert 9871 1442 4931 = true := by decide +kernel
theorem ssCert_9883 : SsCert 9883 482 5816 = true := by decide +kernel
theorem ssCert_9887 : SsCert 9887 9300 1196 = true := by decide +kernel
theorem ssCert_9901 : SsCert 9901 3673 9896 = true := by decide +kernel
theorem ssCert_9907 : SsCert 9907 5087 9522 = true := by decide +kernel
theorem ssCert_9923 : SsCert 9923 1585 7941 = true := by decide +kernel
theorem ssCert_9929 : SsCert 9929 1614 1255 = true := by decide +kernel
theorem ssCert_9931 : SsCert 9931 4298 47 = true := by decide +kernel
theorem ssCert_9941 : SsCert 9941 1275 8645 = true := by decide +kernel
theorem ssCert_9949 : SsCert 9949 3689 9297 = true := by decide +kernel
theorem ssCert_9967 : SsCert 9967 8975 8801 = true := by decide +kernel
theorem ssCert_9973 : SsCert 9973 7703 6453 = true := by decide +kernel

/-- The rows of the primes `0 ≤ p ≤ 1999` off the Monster list, in increasing order. On the proof path: the
certificates on that range. -/
def certRows0 : List CertRow := [
  ⟨37, 14, 27, ssCert_37⟩, ⟨43, 42, 7, ssCert_43⟩, ⟨53, 52, 11, ssCert_53⟩, ⟨61, 39, 27, ssCert_61⟩,
  ⟨67, 61, 34, ssCert_67⟩, ⟨73, 28, 9, ssCert_73⟩, ⟨79, 2, 69, ssCert_79⟩, ⟨83, 74, 55, ssCert_83⟩,
  ⟨89, 25, 87, ssCert_89⟩, ⟨97, 6, 1, ssCert_97⟩, ⟨101, 38, 77, ssCert_101⟩, ⟨103, 95, 57, ssCert_103⟩,
  ⟨107, 57, 82, ssCert_107⟩, ⟨109, 72, 31, ssCert_109⟩, ⟨113, 37, 28, ssCert_113⟩, ⟨127, 38, 59, ssCert_127⟩,
  ⟨131, 42, 47, ssCert_131⟩, ⟨137, 14, 65, ssCert_137⟩, ⟨139, 121, 101, ssCert_139⟩, ⟨149, 16, 53, ssCert_149⟩,
  ⟨151, 73, 130, ssCert_151⟩, ⟨157, 111, 36, ssCert_157⟩, ⟨163, 102, 70, ssCert_163⟩, ⟨167, 130, 5, ssCert_167⟩,
  ⟨173, 12, 78, ssCert_173⟩, ⟨179, 162, 102, ssCert_179⟩, ⟨181, 20, 60, ssCert_181⟩, ⟨191, 144, 83, ssCert_191⟩,
  ⟨193, 155, 55, ssCert_193⟩, ⟨197, 23, 116, ssCert_197⟩, ⟨199, 106, 84, ssCert_199⟩, ⟨211, 142, 17, ssCert_211⟩,
  ⟨223, 71, 114, ssCert_223⟩, ⟨227, 18, 106, ssCert_227⟩, ⟨229, 108, 71, ssCert_229⟩, ⟨233, 110, 231, ssCert_233⟩,
  ⟨239, 225, 158, ssCert_239⟩, ⟨241, 51, 100, ssCert_241⟩, ⟨251, 10, 203, ssCert_251⟩, ⟨257, 173, 68, ssCert_257⟩,
  ⟨263, 176, 247, ssCert_263⟩, ⟨269, 90, 55, ssCert_269⟩, ⟨271, 199, 261, ssCert_271⟩, ⟨277, 136, 189, ssCert_277⟩,
  ⟨281, 165, 32, ssCert_281⟩, ⟨283, 279, 178, ssCert_283⟩, ⟨293, 94, 271, ssCert_293⟩, ⟨307, 143, 247, ssCert_307⟩,
  ⟨311, 252, 176, ssCert_311⟩, ⟨313, 252, 36, ssCert_313⟩, ⟨317, 201, 4, ssCert_317⟩, ⟨331, 181, 57, ssCert_331⟩,
  ⟨337, 25, 104, ssCert_337⟩, ⟨347, 290, 221, ssCert_347⟩, ⟨349, 223, 164, ssCert_349⟩, ⟨353, 192, 16, ssCert_353⟩,
  ⟨359, 84, 315, ssCert_359⟩, ⟨367, 2, 68, ssCert_367⟩, ⟨373, 368, 37, ssCert_373⟩, ⟨379, 37, 32, ssCert_379⟩,
  ⟨383, 80, 287, ssCert_383⟩, ⟨389, 275, 202, ssCert_389⟩, ⟨397, 114, 265, ssCert_397⟩, ⟨401, 96, 83, ssCert_401⟩,
  ⟨409, 163, 384, ssCert_409⟩, ⟨419, 245, 271, ssCert_419⟩, ⟨421, 274, 388, ssCert_421⟩, ⟨431, 211, 181, ssCert_431⟩,
  ⟨433, 196, 48, ssCert_433⟩, ⟨439, 109, 329, ssCert_439⟩, ⟨443, 278, 377, ssCert_443⟩, ⟨449, 40, 382, ssCert_449⟩,
  ⟨457, 190, 341, ssCert_457⟩, ⟨461, 414, 384, ssCert_461⟩, ⟨463, 81, 19, ssCert_463⟩, ⟨467, 432, 184, ssCert_467⟩,
  ⟨479, 52, 316, ssCert_479⟩, ⟨487, 66, 94, ssCert_487⟩, ⟨491, 453, 398, ssCert_491⟩, ⟨499, 377, 485, ssCert_499⟩,
  ⟨503, 19, 142, ssCert_503⟩, ⟨509, 441, 125, ssCert_509⟩, ⟨521, 307, 219, ssCert_521⟩, ⟨523, 5, 132, ssCert_523⟩,
  ⟨541, 115, 347, ssCert_541⟩, ⟨547, 536, 95, ssCert_547⟩, ⟨557, 5, 490, ssCert_557⟩, ⟨563, 317, 42, ssCert_563⟩,
  ⟨569, 393, 458, ssCert_569⟩, ⟨571, 98, 151, ssCert_571⟩, ⟨577, 253, 553, ssCert_577⟩, ⟨587, 497, 126, ssCert_587⟩,
  ⟨593, 512, 4, ssCert_593⟩, ⟨599, 210, 482, ssCert_599⟩, ⟨601, 235, 111, ssCert_601⟩, ⟨607, 161, 90, ssCert_607⟩,
  ⟨613, 204, 40, ssCert_613⟩, ⟨617, 274, 67, ssCert_617⟩, ⟨619, 289, 213, ssCert_619⟩, ⟨631, 304, 287, ssCert_631⟩,
  ⟨641, 453, 234, ssCert_641⟩, ⟨643, 290, 265, ssCert_643⟩, ⟨647, 613, 315, ssCert_647⟩, ⟨653, 195, 536, ssCert_653⟩,
  ⟨659, 216, 291, ssCert_659⟩, ⟨661, 455, 243, ssCert_661⟩, ⟨673, 43, 13, ssCert_673⟩, ⟨677, 61, 324, ssCert_677⟩,
  ⟨683, 644, 98, ssCert_683⟩, ⟨691, 341, 115, ssCert_691⟩, ⟨701, 570, 196, ssCert_701⟩, ⟨709, 331, 178, ssCert_709⟩,
  ⟨719, 564, 258, ssCert_719⟩, ⟨727, 188, 291, ssCert_727⟩, ⟨733, 720, 173, ssCert_733⟩, ⟨739, 618, 193, ssCert_739⟩,
  ⟨743, 597, 397, ssCert_743⟩, ⟨751, 707, 57, ssCert_751⟩, ⟨757, 73, 12, ssCert_757⟩, ⟨761, 63, 376, ssCert_761⟩,
  ⟨769, 97, 625, ssCert_769⟩, ⟨773, 387, 351, ssCert_773⟩, ⟨787, 268, 32, ssCert_787⟩, ⟨797, 160, 228, ssCert_797⟩,
  ⟨809, 529, 79, ssCert_809⟩, ⟨811, 547, 702, ssCert_811⟩, ⟨821, 247, 778, ssCert_821⟩, ⟨823, 777, 146, ssCert_823⟩,
  ⟨827, 804, 369, ssCert_827⟩, ⟨829, 161, 653, ssCert_829⟩, ⟨839, 483, 818, ssCert_839⟩, ⟨853, 305, 74, ssCert_853⟩,
  ⟨857, 494, 762, ssCert_857⟩, ⟨859, 554, 372, ssCert_859⟩, ⟨863, 774, 789, ssCert_863⟩, ⟨877, 501, 506, ssCert_877⟩,
  ⟨881, 490, 572, ssCert_881⟩, ⟨883, 449, 366, ssCert_883⟩, ⟨887, 64, 268, ssCert_887⟩, ⟨907, 826, 125, ssCert_907⟩,
  ⟨911, 863, 532, ssCert_911⟩, ⟨919, 504, 326, ssCert_919⟩, ⟨929, 398, 185, ssCert_929⟩, ⟨937, 663, 864, ssCert_937⟩,
  ⟨941, 148, 163, ssCert_941⟩, ⟨947, 175, 154, ssCert_947⟩, ⟨953, 692, 767, ssCert_953⟩, ⟨967, 44, 852, ssCert_967⟩,
  ⟨971, 162, 775, ssCert_971⟩, ⟨977, 776, 269, ssCert_977⟩, ⟨983, 679, 693, ssCert_983⟩, ⟨991, 892, 303, ssCert_991⟩,
  ⟨997, 472, 790, ssCert_997⟩, ⟨1009, 878, 90, ssCert_1009⟩, ⟨1013, 535, 784, ssCert_1013⟩, ⟨1019, 670, 384, ssCert_1019⟩,
  ⟨1021, 780, 562, ssCert_1021⟩, ⟨1031, 183, 21, ssCert_1031⟩, ⟨1033, 648, 37, ssCert_1033⟩, ⟨1039, 604, 758, ssCert_1039⟩,
  ⟨1049, 757, 689, ssCert_1049⟩, ⟨1051, 757, 408, ssCert_1051⟩, ⟨1061, 360, 1022, ssCert_1061⟩, ⟨1063, 172, 718, ssCert_1063⟩,
  ⟨1069, 659, 1023, ssCert_1069⟩, ⟨1087, 1048, 363, ssCert_1087⟩, ⟨1091, 492, 561, ssCert_1091⟩, ⟨1093, 647, 478, ssCert_1093⟩,
  ⟨1097, 1042, 841, ssCert_1097⟩, ⟨1103, 1081, 686, ssCert_1103⟩, ⟨1109, 101, 926, ssCert_1109⟩, ⟨1117, 762, 189, ssCert_1117⟩,
  ⟨1123, 997, 873, ssCert_1123⟩, ⟨1129, 467, 318, ssCert_1129⟩, ⟨1151, 1000, 213, ssCert_1151⟩, ⟨1153, 1117, 739, ssCert_1153⟩,
  ⟨1163, 949, 612, ssCert_1163⟩, ⟨1171, 597, 947, ssCert_1171⟩, ⟨1181, 60, 231, ssCert_1181⟩, ⟨1187, 918, 2, ssCert_1187⟩,
  ⟨1193, 620, 589, ssCert_1193⟩, ⟨1201, 305, 326, ssCert_1201⟩, ⟨1213, 1026, 310, ssCert_1213⟩, ⟨1217, 1047, 152, ssCert_1217⟩,
  ⟨1223, 1054, 765, ssCert_1223⟩, ⟨1229, 1212, 801, ssCert_1229⟩, ⟨1231, 897, 300, ssCert_1231⟩, ⟨1237, 523, 1186, ssCert_1237⟩,
  ⟨1249, 1057, 505, ssCert_1249⟩, ⟨1259, 1188, 486, ssCert_1259⟩, ⟨1277, 173, 1258, ssCert_1277⟩, ⟨1279, 1156, 1115, ssCert_1279⟩,
  ⟨1283, 1265, 812, ssCert_1283⟩, ⟨1289, 957, 733, ssCert_1289⟩, ⟨1291, 275, 691, ssCert_1291⟩, ⟨1297, 208, 986, ssCert_1297⟩,
  ⟨1301, 917, 996, ssCert_1301⟩, ⟨1303, 482, 337, ssCert_1303⟩, ⟨1307, 469, 255, ssCert_1307⟩, ⟨1319, 701, 13, ssCert_1319⟩,
  ⟨1321, 817, 1173, ssCert_1321⟩, ⟨1327, 165, 603, ssCert_1327⟩, ⟨1361, 770, 836, ssCert_1361⟩, ⟨1367, 339, 1000, ssCert_1367⟩,
  ⟨1373, 649, 138, ssCert_1373⟩, ⟨1381, 730, 1092, ssCert_1381⟩, ⟨1399, 1150, 629, ssCert_1399⟩, ⟨1409, 874, 1087, ssCert_1409⟩,
  ⟨1423, 137, 309, ssCert_1423⟩, ⟨1427, 218, 1241, ssCert_1427⟩, ⟨1429, 1271, 744, ssCert_1429⟩, ⟨1433, 1337, 1168, ssCert_1433⟩,
  ⟨1439, 417, 951, ssCert_1439⟩, ⟨1447, 971, 1366, ssCert_1447⟩, ⟨1451, 13, 1447, ssCert_1451⟩, ⟨1453, 865, 149, ssCert_1453⟩,
  ⟨1459, 310, 134, ssCert_1459⟩, ⟨1471, 1349, 946, ssCert_1471⟩, ⟨1481, 695, 1392, ssCert_1481⟩, ⟨1483, 1328, 1275, ssCert_1483⟩,
  ⟨1487, 339, 771, ssCert_1487⟩, ⟨1489, 1281, 1465, ssCert_1489⟩, ⟨1493, 1340, 385, ssCert_1493⟩, ⟨1499, 731, 217, ssCert_1499⟩,
  ⟨1511, 1042, 1036, ssCert_1511⟩, ⟨1523, 1199, 1267, ssCert_1523⟩, ⟨1531, 1405, 1341, ssCert_1531⟩, ⟨1543, 742, 1506, ssCert_1543⟩,
  ⟨1549, 54, 343, ssCert_1549⟩, ⟨1553, 466, 959, ssCert_1553⟩, ⟨1559, 1392, 403, ssCert_1559⟩, ⟨1567, 1414, 160, ssCert_1567⟩,
  ⟨1571, 317, 563, ssCert_1571⟩, ⟨1579, 857, 707, ssCert_1579⟩, ⟨1583, 1095, 85, ssCert_1583⟩, ⟨1597, 1068, 890, ssCert_1597⟩,
  ⟨1601, 185, 69, ssCert_1601⟩, ⟨1607, 399, 974, ssCert_1607⟩, ⟨1609, 89, 1557, ssCert_1609⟩, ⟨1613, 822, 31, ssCert_1613⟩,
  ⟨1619, 1576, 163, ssCert_1619⟩, ⟨1621, 71, 1093, ssCert_1621⟩, ⟨1627, 1057, 1293, ssCert_1627⟩, ⟨1637, 1095, 315, ssCert_1637⟩,
  ⟨1657, 70, 1592, ssCert_1657⟩, ⟨1663, 309, 1244, ssCert_1663⟩, ⟨1667, 1293, 26, ssCert_1667⟩, ⟨1669, 56, 382, ssCert_1669⟩,
  ⟨1693, 901, 306, ssCert_1693⟩, ⟨1697, 1253, 446, ssCert_1697⟩, ⟨1699, 464, 473, ssCert_1699⟩, ⟨1709, 853, 1133, ssCert_1709⟩,
  ⟨1721, 1225, 747, ssCert_1721⟩, ⟨1723, 488, 590, ssCert_1723⟩, ⟨1733, 1142, 101, ssCert_1733⟩, ⟨1741, 1123, 1151, ssCert_1741⟩,
  ⟨1747, 1031, 157, ssCert_1747⟩, ⟨1753, 59, 638, ssCert_1753⟩, ⟨1759, 1474, 1062, ssCert_1759⟩, ⟨1777, 655, 852, ssCert_1777⟩,
  ⟨1783, 495, 1138, ssCert_1783⟩, ⟨1787, 860, 267, ssCert_1787⟩, ⟨1789, 5, 1340, ssCert_1789⟩, ⟨1801, 1513, 225, ssCert_1801⟩,
  ⟨1811, 381, 1244, ssCert_1811⟩, ⟨1823, 396, 443, ssCert_1823⟩, ⟨1831, 1095, 691, ssCert_1831⟩, ⟨1847, 1578, 1293, ssCert_1847⟩,
  ⟨1861, 218, 1760, ssCert_1861⟩, ⟨1867, 1187, 1513, ssCert_1867⟩, ⟨1871, 474, 513, ssCert_1871⟩, ⟨1873, 66, 1824, ssCert_1873⟩,
  ⟨1877, 995, 1771, ssCert_1877⟩, ⟨1879, 1634, 516, ssCert_1879⟩, ⟨1889, 1065, 17, ssCert_1889⟩, ⟨1901, 1872, 1341, ssCert_1901⟩,
  ⟨1907, 1017, 754, ssCert_1907⟩, ⟨1913, 6, 1656, ssCert_1913⟩, ⟨1931, 672, 950, ssCert_1931⟩, ⟨1933, 280, 1867, ssCert_1933⟩,
  ⟨1949, 954, 1856, ssCert_1949⟩, ⟨1951, 1762, 1546, ssCert_1951⟩, ⟨1973, 1548, 1870, ssCert_1973⟩, ⟨1979, 1778, 1633, ssCert_1979⟩,
  ⟨1987, 990, 1454, ssCert_1987⟩, ⟨1993, 830, 1967, ssCert_1993⟩, ⟨1997, 393, 905, ssCert_1997⟩, ⟨1999, 1329, 1950, ssCert_1999⟩
]

/-- **The scan over `0 ≤ n ≤ 1999` passes**, checked by the kernel. On the proof path: `SsCert` at every prime of
that range off the Monster list. -/
theorem rowScan_certRows0 : rowScan 2000 0 certRows0 = true := by
  decide +kernel

/-- The rows of the primes `2000 ≤ p ≤ 3999` off the Monster list, in increasing order. On the proof path: the
certificates on that range. -/
def certRows1 : List CertRow := [
  ⟨2003, 829, 1135, ssCert_2003⟩, ⟨2011, 1707, 587, ssCert_2011⟩, ⟨2017, 1740, 294, ssCert_2017⟩, ⟨2027, 735, 651, ssCert_2027⟩,
  ⟨2029, 1894, 872, ssCert_2029⟩, ⟨2039, 1260, 743, ssCert_2039⟩, ⟨2053, 2037, 884, ssCert_2053⟩, ⟨2063, 1325, 553, ssCert_2063⟩,
  ⟨2069, 1661, 1876, ssCert_2069⟩, ⟨2081, 1198, 214, ssCert_2081⟩, ⟨2083, 40, 869, ssCert_2083⟩, ⟨2087, 1645, 375, ssCert_2087⟩,
  ⟨2089, 1030, 1409, ssCert_2089⟩, ⟨2099, 2018, 1697, ssCert_2099⟩, ⟨2111, 610, 1530, ssCert_2111⟩, ⟨2113, 1760, 278, ssCert_2113⟩,
  ⟨2129, 1816, 2077, ssCert_2129⟩, ⟨2131, 267, 347, ssCert_2131⟩, ⟨2137, 376, 1829, ssCert_2137⟩, ⟨2141, 928, 1801, ssCert_2141⟩,
  ⟨2143, 1757, 20, ssCert_2143⟩, ⟨2153, 478, 581, ssCert_2153⟩, ⟨2161, 1520, 1002, ssCert_2161⟩, ⟨2179, 1557, 1723, ssCert_2179⟩,
  ⟨2203, 1329, 1422, ssCert_2203⟩, ⟨2207, 1428, 808, ssCert_2207⟩, ⟨2213, 1512, 2059, ssCert_2213⟩, ⟨2221, 967, 2077, ssCert_2221⟩,
  ⟨2237, 67, 900, ssCert_2237⟩, ⟨2239, 903, 270, ssCert_2239⟩, ⟨2243, 139, 264, ssCert_2243⟩, ⟨2251, 2034, 1546, ssCert_2251⟩,
  ⟨2267, 1382, 2083, ssCert_2267⟩, ⟨2269, 64, 1640, ssCert_2269⟩, ⟨2273, 963, 524, ssCert_2273⟩, ⟨2281, 1118, 1362, ssCert_2281⟩,
  ⟨2287, 934, 1570, ssCert_2287⟩, ⟨2293, 222, 2082, ssCert_2293⟩, ⟨2297, 1118, 2162, ssCert_2297⟩, ⟨2309, 1601, 1898, ssCert_2309⟩,
  ⟨2311, 2281, 1525, ssCert_2311⟩, ⟨2333, 2261, 291, ssCert_2333⟩, ⟨2339, 1650, 2282, ssCert_2339⟩, ⟨2341, 992, 987, ssCert_2341⟩,
  ⟨2347, 845, 463, ssCert_2347⟩, ⟨2351, 2105, 1585, ssCert_2351⟩, ⟨2357, 948, 921, ssCert_2357⟩, ⟨2371, 1183, 2221, ssCert_2371⟩,
  ⟨2377, 738, 596, ssCert_2377⟩, ⟨2381, 834, 125, ssCert_2381⟩, ⟨2383, 594, 689, ssCert_2383⟩, ⟨2389, 812, 542, ssCert_2389⟩,
  ⟨2393, 1339, 2279, ssCert_2393⟩, ⟨2399, 1319, 185, ssCert_2399⟩, ⟨2411, 2127, 230, ssCert_2411⟩, ⟨2417, 1964, 1060, ssCert_2417⟩,
  ⟨2423, 2243, 2040, ssCert_2423⟩, ⟨2437, 807, 2356, ssCert_2437⟩, ⟨2441, 242, 1398, ssCert_2441⟩, ⟨2447, 960, 1857, ssCert_2447⟩,
  ⟨2459, 2379, 525, ssCert_2459⟩, ⟨2467, 1344, 559, ssCert_2467⟩, ⟨2473, 1697, 383, ssCert_2473⟩, ⟨2477, 2255, 999, ssCert_2477⟩,
  ⟨2503, 1013, 2387, ssCert_2503⟩, ⟨2521, 1747, 1890, ssCert_2521⟩, ⟨2531, 1214, 458, ssCert_2531⟩, ⟨2539, 2179, 1088, ssCert_2539⟩,
  ⟨2543, 1757, 135, ssCert_2543⟩, ⟨2549, 1205, 1950, ssCert_2549⟩, ⟨2551, 704, 2158, ssCert_2551⟩, ⟨2557, 2218, 683, ssCert_2557⟩,
  ⟨2579, 79, 1878, ssCert_2579⟩, ⟨2591, 885, 2294, ssCert_2591⟩, ⟨2593, 1319, 1337, ssCert_2593⟩, ⟨2609, 511, 2065, ssCert_2609⟩,
  ⟨2617, 2233, 177, ssCert_2617⟩, ⟨2621, 543, 219, ssCert_2621⟩, ⟨2633, 2347, 1281, ssCert_2633⟩, ⟨2647, 2143, 1832, ssCert_2647⟩,
  ⟨2657, 1583, 1879, ssCert_2657⟩, ⟨2659, 753, 2503, ssCert_2659⟩, ⟨2663, 23, 1535, ssCert_2663⟩, ⟨2671, 1260, 573, ssCert_2671⟩,
  ⟨2677, 799, 2442, ssCert_2677⟩, ⟨2683, 1159, 577, ssCert_2683⟩, ⟨2687, 1312, 796, ssCert_2687⟩, ⟨2689, 864, 1284, ssCert_2689⟩,
  ⟨2693, 457, 1747, ssCert_2693⟩, ⟨2699, 2535, 2197, ssCert_2699⟩, ⟨2707, 1537, 1723, ssCert_2707⟩, ⟨2711, 597, 1977, ssCert_2711⟩,
  ⟨2713, 289, 1774, ssCert_2713⟩, ⟨2719, 603, 2453, ssCert_2719⟩, ⟨2729, 2598, 1263, ssCert_2729⟩, ⟨2731, 772, 1022, ssCert_2731⟩,
  ⟨2741, 839, 1592, ssCert_2741⟩, ⟨2749, 2477, 2380, ssCert_2749⟩, ⟨2753, 659, 126, ssCert_2753⟩, ⟨2767, 1400, 447, ssCert_2767⟩,
  ⟨2777, 285, 2451, ssCert_2777⟩, ⟨2789, 789, 144, ssCert_2789⟩, ⟨2791, 952, 363, ssCert_2791⟩, ⟨2797, 1234, 873, ssCert_2797⟩,
  ⟨2801, 1442, 2268, ssCert_2801⟩, ⟨2803, 1832, 2519, ssCert_2803⟩, ⟨2819, 1778, 1451, ssCert_2819⟩, ⟨2833, 778, 1810, ssCert_2833⟩,
  ⟨2837, 345, 1290, ssCert_2837⟩, ⟨2843, 1161, 1968, ssCert_2843⟩, ⟨2851, 1736, 2131, ssCert_2851⟩, ⟨2857, 1735, 2580, ssCert_2857⟩,
  ⟨2861, 2597, 881, ssCert_2861⟩, ⟨2879, 2129, 319, ssCert_2879⟩, ⟨2887, 1329, 490, ssCert_2887⟩, ⟨2897, 2578, 728, ssCert_2897⟩,
  ⟨2903, 2896, 2022, ssCert_2903⟩, ⟨2909, 2033, 1256, ssCert_2909⟩, ⟨2917, 2253, 2277, ssCert_2917⟩, ⟨2927, 428, 1747, ssCert_2927⟩,
  ⟨2939, 2181, 534, ssCert_2939⟩, ⟨2953, 814, 89, ssCert_2953⟩, ⟨2957, 848, 2656, ssCert_2957⟩, ⟨2963, 2188, 51, ssCert_2963⟩,
  ⟨2969, 388, 2937, ssCert_2969⟩, ⟨2971, 386, 1149, ssCert_2971⟩, ⟨2999, 2528, 788, ssCert_2999⟩, ⟨3001, 2014, 2046, ssCert_3001⟩,
  ⟨3011, 859, 1935, ssCert_3011⟩, ⟨3019, 1791, 1064, ssCert_3019⟩, ⟨3023, 1568, 774, ssCert_3023⟩, ⟨3037, 1913, 2962, ssCert_3037⟩,
  ⟨3041, 808, 1628, ssCert_3041⟩, ⟨3049, 2485, 1423, ssCert_3049⟩, ⟨3061, 3025, 2953, ssCert_3061⟩, ⟨3067, 2876, 1601, ssCert_3067⟩,
  ⟨3079, 919, 1587, ssCert_3079⟩, ⟨3083, 1391, 945, ssCert_3083⟩, ⟨3089, 1907, 1218, ssCert_3089⟩, ⟨3109, 1584, 257, ssCert_3109⟩,
  ⟨3119, 2430, 2678, ssCert_3119⟩, ⟨3121, 292, 2748, ssCert_3121⟩, ⟨3137, 2427, 1825, ssCert_3137⟩, ⟨3163, 1811, 2266, ssCert_3163⟩,
  ⟨3167, 2863, 1385, ssCert_3167⟩, ⟨3169, 1341, 2458, ssCert_3169⟩, ⟨3181, 2718, 627, ssCert_3181⟩, ⟨3187, 2202, 497, ssCert_3187⟩,
  ⟨3191, 934, 129, ssCert_3191⟩, ⟨3203, 2415, 2785, ssCert_3203⟩, ⟨3209, 864, 1708, ssCert_3209⟩, ⟨3217, 1898, 602, ssCert_3217⟩,
  ⟨3221, 2177, 187, ssCert_3221⟩, ⟨3229, 737, 1294, ssCert_3229⟩, ⟨3251, 2104, 2670, ssCert_3251⟩, ⟨3253, 2916, 13, ssCert_3253⟩,
  ⟨3257, 900, 2955, ssCert_3257⟩, ⟨3259, 264, 63, ssCert_3259⟩, ⟨3271, 820, 3122, ssCert_3271⟩, ⟨3299, 569, 2166, ssCert_3299⟩,
  ⟨3301, 400, 2506, ssCert_3301⟩, ⟨3307, 408, 757, ssCert_3307⟩, ⟨3313, 846, 2617, ssCert_3313⟩, ⟨3319, 1459, 3080, ssCert_3319⟩,
  ⟨3323, 2640, 2, ssCert_3323⟩, ⟨3329, 2174, 2122, ssCert_3329⟩, ⟨3331, 2860, 3106, ssCert_3331⟩, ⟨3343, 366, 57, ssCert_3343⟩,
  ⟨3347, 1153, 2048, ssCert_3347⟩, ⟨3359, 1356, 2694, ssCert_3359⟩, ⟨3361, 1140, 1690, ssCert_3361⟩, ⟨3371, 539, 3071, ssCert_3371⟩,
  ⟨3373, 177, 1163, ssCert_3373⟩, ⟨3389, 205, 2391, ssCert_3389⟩, ⟨3391, 2209, 1861, ssCert_3391⟩, ⟨3407, 1336, 2820, ssCert_3407⟩,
  ⟨3413, 729, 2044, ssCert_3413⟩, ⟨3433, 1374, 1115, ssCert_3433⟩, ⟨3449, 2600, 105, ssCert_3449⟩, ⟨3457, 1157, 109, ssCert_3457⟩,
  ⟨3461, 1429, 2165, ssCert_3461⟩, ⟨3463, 203, 2820, ssCert_3463⟩, ⟨3467, 2936, 183, ssCert_3467⟩, ⟨3469, 271, 669, ssCert_3469⟩,
  ⟨3491, 3060, 2498, ssCert_3491⟩, ⟨3499, 325, 714, ssCert_3499⟩, ⟨3511, 1609, 3238, ssCert_3511⟩, ⟨3517, 3398, 786, ssCert_3517⟩,
  ⟨3527, 1031, 2090, ssCert_3527⟩, ⟨3529, 3036, 1471, ssCert_3529⟩, ⟨3533, 2738, 1494, ssCert_3533⟩, ⟨3539, 2795, 2580, ssCert_3539⟩,
  ⟨3541, 2344, 1018, ssCert_3541⟩, ⟨3547, 3514, 3053, ssCert_3547⟩, ⟨3557, 2628, 53, ssCert_3557⟩, ⟨3559, 575, 2350, ssCert_3559⟩,
  ⟨3571, 59, 185, ssCert_3571⟩, ⟨3581, 933, 2953, ssCert_3581⟩, ⟨3583, 1531, 1631, ssCert_3583⟩, ⟨3593, 2918, 380, ssCert_3593⟩,
  ⟨3607, 2373, 2288, ssCert_3607⟩, ⟨3613, 2028, 2782, ssCert_3613⟩, ⟨3617, 17, 2116, ssCert_3617⟩, ⟨3623, 770, 3106, ssCert_3623⟩,
  ⟨3631, 1567, 2857, ssCert_3631⟩, ⟨3637, 1249, 124, ssCert_3637⟩, ⟨3643, 2804, 3338, ssCert_3643⟩, ⟨3659, 1330, 606, ssCert_3659⟩,
  ⟨3671, 1407, 3414, ssCert_3671⟩, ⟨3673, 1766, 820, ssCert_3673⟩, ⟨3677, 916, 412, ssCert_3677⟩, ⟨3691, 2520, 162, ssCert_3691⟩,
  ⟨3697, 1616, 1247, ssCert_3697⟩, ⟨3701, 2036, 596, ssCert_3701⟩, ⟨3709, 2296, 2754, ssCert_3709⟩, ⟨3719, 2767, 1750, ssCert_3719⟩,
  ⟨3727, 3267, 395, ssCert_3727⟩, ⟨3733, 1552, 3398, ssCert_3733⟩, ⟨3739, 3141, 2329, ssCert_3739⟩, ⟨3761, 1727, 1832, ssCert_3761⟩,
  ⟨3767, 1293, 1044, ssCert_3767⟩, ⟨3769, 882, 2827, ssCert_3769⟩, ⟨3779, 839, 1009, ssCert_3779⟩, ⟨3793, 327, 781, ssCert_3793⟩,
  ⟨3797, 2573, 400, ssCert_3797⟩, ⟨3803, 110, 3160, ssCert_3803⟩, ⟨3821, 2636, 368, ssCert_3821⟩, ⟨3823, 1449, 984, ssCert_3823⟩,
  ⟨3833, 809, 373, ssCert_3833⟩, ⟨3847, 1956, 2749, ssCert_3847⟩, ⟨3851, 103, 151, ssCert_3851⟩, ⟨3853, 1499, 3096, ssCert_3853⟩,
  ⟨3863, 3372, 2631, ssCert_3863⟩, ⟨3877, 850, 3533, ssCert_3877⟩, ⟨3881, 3713, 2134, ssCert_3881⟩, ⟨3889, 2487, 2236, ssCert_3889⟩,
  ⟨3907, 290, 2972, ssCert_3907⟩, ⟨3911, 2841, 3275, ssCert_3911⟩, ⟨3917, 2448, 473, ssCert_3917⟩, ⟨3919, 3905, 3294, ssCert_3919⟩,
  ⟨3923, 468, 2555, ssCert_3923⟩, ⟨3929, 2246, 3430, ssCert_3929⟩, ⟨3931, 2962, 2032, ssCert_3931⟩, ⟨3943, 2126, 102, ssCert_3943⟩,
  ⟨3947, 2030, 2290, ssCert_3947⟩, ⟨3967, 3420, 760, ssCert_3967⟩, ⟨3989, 3621, 3236, ssCert_3989⟩
]

/-- **The scan over `2000 ≤ n ≤ 3999` passes**, checked by the kernel. On the proof path: `SsCert` at every prime of
that range off the Monster list. -/
theorem rowScan_certRows1 : rowScan 2000 2000 certRows1 = true := by
  decide +kernel

/-- The rows of the primes `4000 ≤ p ≤ 5999` off the Monster list, in increasing order. On the proof path: the
certificates on that range. -/
def certRows2 : List CertRow := [
  ⟨4001, 3152, 1712, ssCert_4001⟩, ⟨4003, 2806, 2969, ssCert_4003⟩, ⟨4007, 149, 15, ssCert_4007⟩, ⟨4013, 1544, 348, ssCert_4013⟩,
  ⟨4019, 3550, 3026, ssCert_4019⟩, ⟨4021, 24, 1647, ssCert_4021⟩, ⟨4027, 1101, 605, ssCert_4027⟩, ⟨4049, 2344, 1078, ssCert_4049⟩,
  ⟨4051, 2525, 1337, ssCert_4051⟩, ⟨4057, 3185, 3605, ssCert_4057⟩, ⟨4073, 1510, 3906, ssCert_4073⟩, ⟨4079, 1469, 848, ssCert_4079⟩,
  ⟨4091, 3920, 3860, ssCert_4091⟩, ⟨4093, 178, 795, ssCert_4093⟩, ⟨4099, 2152, 1317, ssCert_4099⟩, ⟨4111, 1385, 2502, ssCert_4111⟩,
  ⟨4127, 26, 1886, ssCert_4127⟩, ⟨4129, 3482, 3939, ssCert_4129⟩, ⟨4133, 3303, 3120, ssCert_4133⟩, ⟨4139, 3704, 1158, ssCert_4139⟩,
  ⟨4153, 1440, 4137, ssCert_4153⟩, ⟨4157, 1335, 3339, ssCert_4157⟩, ⟨4159, 3739, 1332, ssCert_4159⟩, ⟨4177, 2612, 2328, ssCert_4177⟩,
  ⟨4201, 1877, 469, ssCert_4201⟩, ⟨4211, 1406, 820, ssCert_4211⟩, ⟨4217, 2580, 290, ssCert_4217⟩, ⟨4219, 507, 3788, ssCert_4219⟩,
  ⟨4229, 3816, 3436, ssCert_4229⟩, ⟨4231, 1262, 1213, ssCert_4231⟩, ⟨4241, 4133, 3152, ssCert_4241⟩, ⟨4243, 3141, 1963, ssCert_4243⟩,
  ⟨4253, 856, 1634, ssCert_4253⟩, ⟨4259, 1963, 2358, ssCert_4259⟩, ⟨4261, 120, 956, ssCert_4261⟩, ⟨4271, 4132, 3908, ssCert_4271⟩,
  ⟨4273, 394, 4011, ssCert_4273⟩, ⟨4283, 1447, 3981, ssCert_4283⟩, ⟨4289, 2614, 4031, ssCert_4289⟩, ⟨4297, 1534, 1803, ssCert_4297⟩,
  ⟨4327, 1346, 4259, ssCert_4327⟩, ⟨4337, 251, 3966, ssCert_4337⟩, ⟨4339, 390, 1921, ssCert_4339⟩, ⟨4349, 151, 207, ssCert_4349⟩,
  ⟨4357, 3304, 2503, ssCert_4357⟩, ⟨4363, 208, 1613, ssCert_4363⟩, ⟨4373, 2078, 3373, ssCert_4373⟩, ⟨4391, 1641, 3087, ssCert_4391⟩,
  ⟨4397, 3897, 1982, ssCert_4397⟩, ⟨4409, 1380, 3243, ssCert_4409⟩, ⟨4421, 3267, 969, ssCert_4421⟩, ⟨4423, 956, 1462, ssCert_4423⟩,
  ⟨4441, 1656, 3094, ssCert_4441⟩, ⟨4447, 2802, 4438, ssCert_4447⟩, ⟨4451, 789, 2375, ssCert_4451⟩, ⟨4457, 2973, 2613, ssCert_4457⟩,
  ⟨4463, 4200, 658, ssCert_4463⟩, ⟨4481, 727, 2076, ssCert_4481⟩, ⟨4483, 773, 690, ssCert_4483⟩, ⟨4493, 677, 2895, ssCert_4493⟩,
  ⟨4507, 811, 470, ssCert_4507⟩, ⟨4513, 3943, 549, ssCert_4513⟩, ⟨4517, 461, 604, ssCert_4517⟩, ⟨4519, 2255, 534, ssCert_4519⟩,
  ⟨4523, 2692, 2114, ssCert_4523⟩, ⟨4547, 665, 4223, ssCert_4547⟩, ⟨4549, 3854, 1448, ssCert_4549⟩, ⟨4561, 552, 729, ssCert_4561⟩,
  ⟨4567, 1107, 3263, ssCert_4567⟩, ⟨4583, 1886, 774, ssCert_4583⟩, ⟨4591, 1316, 3161, ssCert_4591⟩, ⟨4597, 675, 3542, ssCert_4597⟩,
  ⟨4603, 2273, 1685, ssCert_4603⟩, ⟨4621, 475, 243, ssCert_4621⟩, ⟨4637, 3368, 438, ssCert_4637⟩, ⟨4639, 3538, 4239, ssCert_4639⟩,
  ⟨4643, 819, 2874, ssCert_4643⟩, ⟨4649, 3901, 1582, ssCert_4649⟩, ⟨4651, 2853, 3432, ssCert_4651⟩, ⟨4657, 1000, 1642, ssCert_4657⟩,
  ⟨4663, 4319, 3645, ssCert_4663⟩, ⟨4673, 2258, 601, ssCert_4673⟩, ⟨4679, 1630, 2331, ssCert_4679⟩, ⟨4691, 1519, 1785, ssCert_4691⟩,
  ⟨4703, 3347, 3446, ssCert_4703⟩, ⟨4721, 4066, 1746, ssCert_4721⟩, ⟨4723, 2691, 1848, ssCert_4723⟩, ⟨4729, 4070, 3396, ssCert_4729⟩,
  ⟨4733, 3392, 4647, ssCert_4733⟩, ⟨4751, 3562, 1140, ssCert_4751⟩, ⟨4759, 677, 3371, ssCert_4759⟩, ⟨4783, 4099, 1081, ssCert_4783⟩,
  ⟨4787, 2692, 497, ssCert_4787⟩, ⟨4789, 2125, 2056, ssCert_4789⟩, ⟨4793, 3765, 2928, ssCert_4793⟩, ⟨4799, 4484, 4795, ssCert_4799⟩,
  ⟨4801, 3113, 1245, ssCert_4801⟩, ⟨4813, 547, 2033, ssCert_4813⟩, ⟨4817, 1186, 3683, ssCert_4817⟩, ⟨4831, 3202, 567, ssCert_4831⟩,
  ⟨4861, 2574, 3927, ssCert_4861⟩, ⟨4871, 2128, 2664, ssCert_4871⟩, ⟨4877, 4611, 1641, ssCert_4877⟩, ⟨4889, 1706, 379, ssCert_4889⟩,
  ⟨4903, 3568, 615, ssCert_4903⟩, ⟨4909, 1826, 2408, ssCert_4909⟩, ⟨4919, 2377, 3208, ssCert_4919⟩, ⟨4931, 4325, 4240, ssCert_4931⟩,
  ⟨4933, 4054, 4728, ssCert_4933⟩, ⟨4937, 4575, 607, ssCert_4937⟩, ⟨4943, 2000, 2639, ssCert_4943⟩, ⟨4951, 3629, 4751, ssCert_4951⟩,
  ⟨4957, 1661, 1592, ssCert_4957⟩, ⟨4967, 961, 322, ssCert_4967⟩, ⟨4969, 49, 3647, ssCert_4969⟩, ⟨4973, 1130, 2858, ssCert_4973⟩,
  ⟨4987, 4433, 1932, ssCert_4987⟩, ⟨4993, 2537, 4815, ssCert_4993⟩, ⟨4999, 2665, 1223, ssCert_4999⟩, ⟨5003, 3295, 2096, ssCert_5003⟩,
  ⟨5009, 4497, 1122, ssCert_5009⟩, ⟨5011, 1937, 3510, ssCert_5011⟩, ⟨5021, 1453, 1353, ssCert_5021⟩, ⟨5023, 3407, 4466, ssCert_5023⟩,
  ⟨5039, 439, 2956, ssCert_5039⟩, ⟨5051, 1834, 1128, ssCert_5051⟩, ⟨5059, 4883, 4415, ssCert_5059⟩, ⟨5077, 2437, 1367, ssCert_5077⟩,
  ⟨5081, 4263, 3140, ssCert_5081⟩, ⟨5087, 4433, 3912, ssCert_5087⟩, ⟨5099, 1590, 1373, ssCert_5099⟩, ⟨5101, 1578, 2431, ssCert_5101⟩,
  ⟨5107, 2725, 1177, ssCert_5107⟩, ⟨5113, 843, 128, ssCert_5113⟩, ⟨5119, 4214, 2089, ssCert_5119⟩, ⟨5147, 3015, 1525, ssCert_5147⟩,
  ⟨5153, 4690, 1408, ssCert_5153⟩, ⟨5167, 2942, 193, ssCert_5167⟩, ⟨5171, 3240, 4893, ssCert_5171⟩, ⟨5179, 4775, 3175, ssCert_5179⟩,
  ⟨5189, 2834, 1110, ssCert_5189⟩, ⟨5197, 1528, 2632, ssCert_5197⟩, ⟨5209, 3453, 3988, ssCert_5209⟩, ⟨5227, 4638, 1410, ssCert_5227⟩,
  ⟨5231, 4288, 4685, ssCert_5231⟩, ⟨5233, 1678, 3190, ssCert_5233⟩, ⟨5237, 1839, 5155, ssCert_5237⟩, ⟨5261, 4442, 549, ssCert_5261⟩,
  ⟨5273, 1574, 4318, ssCert_5273⟩, ⟨5279, 1992, 527, ssCert_5279⟩, ⟨5281, 1044, 1339, ssCert_5281⟩, ⟨5297, 4529, 1214, ssCert_5297⟩,
  ⟨5303, 1136, 1704, ssCert_5303⟩, ⟨5309, 1682, 5225, ssCert_5309⟩, ⟨5323, 2617, 2954, ssCert_5323⟩, ⟨5333, 3993, 4598, ssCert_5333⟩,
  ⟨5347, 4591, 4629, ssCert_5347⟩, ⟨5351, 805, 3660, ssCert_5351⟩, ⟨5381, 1765, 1891, ssCert_5381⟩, ⟨5387, 2241, 3834, ssCert_5387⟩,
  ⟨5393, 75, 256, ssCert_5393⟩, ⟨5399, 3991, 1290, ssCert_5399⟩, ⟨5407, 2601, 1919, ssCert_5407⟩, ⟨5413, 2488, 5103, ssCert_5413⟩,
  ⟨5417, 2102, 3485, ssCert_5417⟩, ⟨5419, 2149, 5009, ssCert_5419⟩, ⟨5431, 270, 1216, ssCert_5431⟩, ⟨5437, 2185, 1676, ssCert_5437⟩,
  ⟨5441, 838, 4909, ssCert_5441⟩, ⟨5443, 1755, 2982, ssCert_5443⟩, ⟨5449, 612, 4730, ssCert_5449⟩, ⟨5471, 2955, 807, ssCert_5471⟩,
  ⟨5477, 35, 359, ssCert_5477⟩, ⟨5479, 2224, 1997, ssCert_5479⟩, ⟨5483, 1888, 4641, ssCert_5483⟩, ⟨5501, 3436, 752, ssCert_5501⟩,
  ⟨5503, 5294, 3087, ssCert_5503⟩, ⟨5507, 1920, 4518, ssCert_5507⟩, ⟨5519, 3013, 905, ssCert_5519⟩, ⟨5521, 1201, 3791, ssCert_5521⟩,
  ⟨5527, 5417, 292, ssCert_5527⟩, ⟨5531, 3013, 847, ssCert_5531⟩, ⟨5557, 3692, 1943, ssCert_5557⟩, ⟨5563, 1967, 58, ssCert_5563⟩,
  ⟨5569, 665, 5168, ssCert_5569⟩, ⟨5573, 4969, 3219, ssCert_5573⟩, ⟨5581, 2849, 2163, ssCert_5581⟩, ⟨5591, 2680, 1956, ssCert_5591⟩,
  ⟨5623, 4432, 4942, ssCert_5623⟩, ⟨5639, 3603, 5247, ssCert_5639⟩, ⟨5641, 1864, 2467, ssCert_5641⟩, ⟨5647, 3223, 2978, ssCert_5647⟩,
  ⟨5651, 4665, 4319, ssCert_5651⟩, ⟨5653, 3445, 4694, ssCert_5653⟩, ⟨5657, 66, 778, ssCert_5657⟩, ⟨5659, 2745, 5017, ssCert_5659⟩,
  ⟨5669, 790, 997, ssCert_5669⟩, ⟨5683, 663, 5518, ssCert_5683⟩, ⟨5689, 4121, 3685, ssCert_5689⟩, ⟨5693, 2527, 4904, ssCert_5693⟩,
  ⟨5701, 4632, 3682, ssCert_5701⟩, ⟨5711, 2834, 836, ssCert_5711⟩, ⟨5717, 5477, 4392, ssCert_5717⟩, ⟨5737, 788, 2075, ssCert_5737⟩,
  ⟨5741, 3266, 3550, ssCert_5741⟩, ⟨5743, 2221, 5406, ssCert_5743⟩, ⟨5749, 2258, 2757, ssCert_5749⟩, ⟨5779, 1633, 4608, ssCert_5779⟩,
  ⟨5783, 336, 312, ssCert_5783⟩, ⟨5791, 1716, 3613, ssCert_5791⟩, ⟨5801, 3007, 2231, ssCert_5801⟩, ⟨5807, 1198, 1695, ssCert_5807⟩,
  ⟨5813, 4970, 1522, ssCert_5813⟩, ⟨5821, 3883, 569, ssCert_5821⟩, ⟨5827, 3069, 237, ssCert_5827⟩, ⟨5839, 4660, 4359, ssCert_5839⟩,
  ⟨5843, 4790, 3874, ssCert_5843⟩, ⟨5849, 5562, 4791, ssCert_5849⟩, ⟨5851, 3032, 2053, ssCert_5851⟩, ⟨5857, 1254, 2136, ssCert_5857⟩,
  ⟨5861, 2396, 2018, ssCert_5861⟩, ⟨5867, 2670, 5046, ssCert_5867⟩, ⟨5869, 4164, 4463, ssCert_5869⟩, ⟨5879, 2003, 3825, ssCert_5879⟩,
  ⟨5881, 2859, 1273, ssCert_5881⟩, ⟨5897, 5649, 842, ssCert_5897⟩, ⟨5903, 5006, 307, ssCert_5903⟩, ⟨5923, 1983, 1380, ssCert_5923⟩,
  ⟨5927, 256, 245, ssCert_5927⟩, ⟨5939, 5486, 3591, ssCert_5939⟩, ⟨5953, 278, 2801, ssCert_5953⟩, ⟨5981, 650, 3774, ssCert_5981⟩,
  ⟨5987, 1937, 1070, ssCert_5987⟩
]

/-- **The scan over `4000 ≤ n ≤ 5999` passes**, checked by the kernel. On the proof path: `SsCert` at every prime of
that range off the Monster list. -/
theorem rowScan_certRows2 : rowScan 2000 4000 certRows2 = true := by
  decide +kernel

/-- The rows of the primes `6000 ≤ p ≤ 7999` off the Monster list, in increasing order. On the proof path: the
certificates on that range. -/
def certRows3 : List CertRow := [
  ⟨6007, 1128, 5829, ssCert_6007⟩, ⟨6011, 1234, 3118, ssCert_6011⟩, ⟨6029, 4814, 1102, ssCert_6029⟩, ⟨6037, 5905, 2017, ssCert_6037⟩,
  ⟨6043, 4650, 760, ssCert_6043⟩, ⟨6047, 629, 5477, ssCert_6047⟩, ⟨6053, 361, 1464, ssCert_6053⟩, ⟨6067, 3786, 5321, ssCert_6067⟩,
  ⟨6073, 1233, 3885, ssCert_6073⟩, ⟨6079, 5416, 455, ssCert_6079⟩, ⟨6089, 2574, 1113, ssCert_6089⟩, ⟨6091, 5810, 3890, ssCert_6091⟩,
  ⟨6101, 601, 4436, ssCert_6101⟩, ⟨6113, 1036, 1238, ssCert_6113⟩, ⟨6121, 4966, 5939, ssCert_6121⟩, ⟨6131, 51, 3134, ssCert_6131⟩,
  ⟨6133, 835, 4304, ssCert_6133⟩, ⟨6143, 1887, 5078, ssCert_6143⟩, ⟨6151, 886, 3891, ssCert_6151⟩, ⟨6163, 2079, 5143, ssCert_6163⟩,
  ⟨6173, 3728, 4791, ssCert_6173⟩, ⟨6197, 615, 1265, ssCert_6197⟩, ⟨6199, 3087, 802, ssCert_6199⟩, ⟨6203, 2103, 1434, ssCert_6203⟩,
  ⟨6211, 2362, 4207, ssCert_6211⟩, ⟨6217, 1934, 592, ssCert_6217⟩, ⟨6221, 396, 2786, ssCert_6221⟩, ⟨6229, 4130, 4088, ssCert_6229⟩,
  ⟨6247, 2581, 2573, ssCert_6247⟩, ⟨6257, 3169, 3591, ssCert_6257⟩, ⟨6263, 4140, 750, ssCert_6263⟩, ⟨6269, 3771, 297, ssCert_6269⟩,
  ⟨6271, 3577, 1446, ssCert_6271⟩, ⟨6277, 3355, 3833, ssCert_6277⟩, ⟨6287, 1970, 2454, ssCert_6287⟩, ⟨6299, 2629, 1571, ssCert_6299⟩,
  ⟨6301, 5861, 4268, ssCert_6301⟩, ⟨6311, 218, 2552, ssCert_6311⟩, ⟨6317, 1768, 3610, ssCert_6317⟩, ⟨6323, 3641, 4299, ssCert_6323⟩,
  ⟨6329, 404, 2614, ssCert_6329⟩, ⟨6337, 1462, 3408, ssCert_6337⟩, ⟨6343, 3038, 1752, ssCert_6343⟩, ⟨6353, 2264, 1374, ssCert_6353⟩,
  ⟨6359, 1134, 198, ssCert_6359⟩, ⟨6361, 1587, 1668, ssCert_6361⟩, ⟨6367, 4528, 1359, ssCert_6367⟩, ⟨6373, 3800, 1346, ssCert_6373⟩,
  ⟨6379, 5236, 1186, ssCert_6379⟩, ⟨6389, 2721, 2196, ssCert_6389⟩, ⟨6397, 3811, 225, ssCert_6397⟩, ⟨6421, 5667, 3722, ssCert_6421⟩,
  ⟨6427, 4959, 432, ssCert_6427⟩, ⟨6449, 5161, 3778, ssCert_6449⟩, ⟨6451, 5214, 4788, ssCert_6451⟩, ⟨6469, 2433, 913, ssCert_6469⟩,
  ⟨6473, 4722, 1501, ssCert_6473⟩, ⟨6481, 4594, 5302, ssCert_6481⟩, ⟨6491, 1980, 6462, ssCert_6491⟩, ⟨6521, 2527, 2608, ssCert_6521⟩,
  ⟨6529, 991, 5135, ssCert_6529⟩, ⟨6547, 5855, 3515, ssCert_6547⟩, ⟨6551, 2145, 4134, ssCert_6551⟩, ⟨6553, 2839, 3679, ssCert_6553⟩,
  ⟨6563, 4640, 4345, ssCert_6563⟩, ⟨6569, 2966, 3635, ssCert_6569⟩, ⟨6571, 3467, 6247, ssCert_6571⟩, ⟨6577, 2638, 2334, ssCert_6577⟩,
  ⟨6581, 3785, 2093, ssCert_6581⟩, ⟨6599, 6128, 918, ssCert_6599⟩, ⟨6607, 2373, 5221, ssCert_6607⟩, ⟨6619, 1381, 4325, ssCert_6619⟩,
  ⟨6637, 5549, 1710, ssCert_6637⟩, ⟨6653, 2994, 834, ssCert_6653⟩, ⟨6659, 5812, 4152, ssCert_6659⟩, ⟨6661, 5781, 5076, ssCert_6661⟩,
  ⟨6673, 2081, 2715, ssCert_6673⟩, ⟨6679, 5783, 2366, ssCert_6679⟩, ⟨6689, 1709, 1434, ssCert_6689⟩, ⟨6691, 2382, 520, ssCert_6691⟩,
  ⟨6701, 3292, 1793, ssCert_6701⟩, ⟨6703, 4250, 5428, ssCert_6703⟩, ⟨6709, 3556, 5280, ssCert_6709⟩, ⟨6719, 1082, 3128, ssCert_6719⟩,
  ⟨6733, 3377, 2843, ssCert_6733⟩, ⟨6737, 5880, 3897, ssCert_6737⟩, ⟨6761, 5270, 2497, ssCert_6761⟩, ⟨6763, 3559, 1023, ssCert_6763⟩,
  ⟨6779, 3339, 4237, ssCert_6779⟩, ⟨6781, 4230, 925, ssCert_6781⟩, ⟨6791, 2772, 5159, ssCert_6791⟩, ⟨6793, 2739, 6284, ssCert_6793⟩,
  ⟨6803, 2693, 5328, ssCert_6803⟩, ⟨6823, 4980, 1624, ssCert_6823⟩, ⟨6827, 1048, 6216, ssCert_6827⟩, ⟨6829, 6601, 6653, ssCert_6829⟩,
  ⟨6833, 5993, 3642, ssCert_6833⟩, ⟨6841, 5555, 6451, ssCert_6841⟩, ⟨6857, 3130, 3600, ssCert_6857⟩, ⟨6863, 2892, 4430, ssCert_6863⟩,
  ⟨6869, 907, 3261, ssCert_6869⟩, ⟨6871, 132, 3426, ssCert_6871⟩, ⟨6883, 1004, 3034, ssCert_6883⟩, ⟨6899, 4686, 3486, ssCert_6899⟩,
  ⟨6907, 2297, 5258, ssCert_6907⟩, ⟨6911, 1650, 4084, ssCert_6911⟩, ⟨6917, 6147, 1574, ssCert_6917⟩, ⟨6947, 4187, 309, ssCert_6947⟩,
  ⟨6949, 4686, 6706, ssCert_6949⟩, ⟨6959, 1355, 4270, ssCert_6959⟩, ⟨6961, 6362, 934, ssCert_6961⟩, ⟨6967, 5064, 17, ssCert_6967⟩,
  ⟨6971, 6493, 568, ssCert_6971⟩, ⟨6977, 6254, 102, ssCert_6977⟩, ⟨6983, 3680, 5715, ssCert_6983⟩, ⟨6991, 2292, 2930, ssCert_6991⟩,
  ⟨6997, 4795, 708, ssCert_6997⟩, ⟨7001, 5926, 1961, ssCert_7001⟩, ⟨7013, 3857, 6723, ssCert_7013⟩, ⟨7019, 1001, 6970, ssCert_7019⟩,
  ⟨7027, 2618, 562, ssCert_7027⟩, ⟨7039, 4412, 3169, ssCert_7039⟩, ⟨7043, 6789, 1613, ssCert_7043⟩, ⟨7057, 5791, 6021, ssCert_7057⟩,
  ⟨7069, 1209, 2376, ssCert_7069⟩, ⟨7079, 6276, 2162, ssCert_7079⟩, ⟨7103, 2, 6186, ssCert_7103⟩, ⟨7109, 583, 4717, ssCert_7109⟩,
  ⟨7121, 6608, 2213, ssCert_7121⟩, ⟨7127, 1237, 4919, ssCert_7127⟩, ⟨7129, 4224, 970, ssCert_7129⟩, ⟨7151, 452, 19, ssCert_7151⟩,
  ⟨7159, 2365, 1917, ssCert_7159⟩, ⟨7177, 1238, 1998, ssCert_7177⟩, ⟨7187, 7031, 1536, ssCert_7187⟩, ⟨7193, 1837, 945, ssCert_7193⟩,
  ⟨7207, 6199, 6450, ssCert_7207⟩, ⟨7211, 4154, 3853, ssCert_7211⟩, ⟨7213, 2403, 2595, ssCert_7213⟩, ⟨7219, 4079, 6374, ssCert_7219⟩,
  ⟨7229, 5320, 3007, ssCert_7229⟩, ⟨7237, 3991, 2733, ssCert_7237⟩, ⟨7243, 7125, 5686, ssCert_7243⟩, ⟨7247, 3241, 1172, ssCert_7247⟩,
  ⟨7253, 3588, 1970, ssCert_7253⟩, ⟨7283, 2972, 6464, ssCert_7283⟩, ⟨7297, 5053, 6238, ssCert_7297⟩, ⟨7307, 6490, 6174, ssCert_7307⟩,
  ⟨7309, 187, 1603, ssCert_7309⟩, ⟨7321, 358, 1550, ssCert_7321⟩, ⟨7331, 2325, 600, ssCert_7331⟩, ⟨7333, 5563, 3131, ssCert_7333⟩,
  ⟨7349, 4870, 1196, ssCert_7349⟩, ⟨7351, 1345, 4863, ssCert_7351⟩, ⟨7369, 5228, 4913, ssCert_7369⟩, ⟨7393, 4395, 1468, ssCert_7393⟩,
  ⟨7411, 5554, 4608, ssCert_7411⟩, ⟨7417, 5039, 5983, ssCert_7417⟩, ⟨7433, 6619, 7378, ssCert_7433⟩, ⟨7451, 7387, 5804, ssCert_7451⟩,
  ⟨7457, 4846, 5941, ssCert_7457⟩, ⟨7459, 503, 4921, ssCert_7459⟩, ⟨7477, 4497, 175, ssCert_7477⟩, ⟨7481, 2311, 925, ssCert_7481⟩,
  ⟨7487, 4275, 1269, ssCert_7487⟩, ⟨7489, 6456, 4778, ssCert_7489⟩, ⟨7499, 118, 2097, ssCert_7499⟩, ⟨7507, 1276, 6621, ssCert_7507⟩,
  ⟨7517, 6976, 3054, ssCert_7517⟩, ⟨7523, 7220, 4236, ssCert_7523⟩, ⟨7529, 4965, 5095, ssCert_7529⟩, ⟨7537, 3535, 3041, ssCert_7537⟩,
  ⟨7541, 4765, 772, ssCert_7541⟩, ⟨7547, 2866, 4478, ssCert_7547⟩, ⟨7549, 194, 1424, ssCert_7549⟩, ⟨7559, 2874, 469, ssCert_7559⟩,
  ⟨7561, 2719, 2780, ssCert_7561⟩, ⟨7573, 2742, 6512, ssCert_7573⟩, ⟨7577, 6592, 2317, ssCert_7577⟩, ⟨7583, 6921, 6646, ssCert_7583⟩,
  ⟨7589, 4627, 749, ssCert_7589⟩, ⟨7591, 5556, 3991, ssCert_7591⟩, ⟨7603, 2907, 5542, ssCert_7603⟩, ⟨7607, 2130, 2927, ssCert_7607⟩,
  ⟨7621, 3205, 3896, ssCert_7621⟩, ⟨7639, 3511, 6457, ssCert_7639⟩, ⟨7643, 4021, 7272, ssCert_7643⟩, ⟨7649, 5259, 2786, ssCert_7649⟩,
  ⟨7669, 6930, 2706, ssCert_7669⟩, ⟨7673, 5386, 1931, ssCert_7673⟩, ⟨7681, 1773, 7240, ssCert_7681⟩, ⟨7687, 4717, 716, ssCert_7687⟩,
  ⟨7691, 94, 1776, ssCert_7691⟩, ⟨7699, 96, 2857, ssCert_7699⟩, ⟨7703, 3953, 5371, ssCert_7703⟩, ⟨7717, 7096, 3210, ssCert_7717⟩,
  ⟨7723, 3803, 4526, ssCert_7723⟩, ⟨7727, 3409, 415, ssCert_7727⟩, ⟨7741, 1592, 5004, ssCert_7741⟩, ⟨7753, 1650, 113, ssCert_7753⟩,
  ⟨7757, 7020, 2425, ssCert_7757⟩, ⟨7759, 2175, 6390, ssCert_7759⟩, ⟨7789, 2354, 210, ssCert_7789⟩, ⟨7793, 5793, 2777, ssCert_7793⟩,
  ⟨7817, 5247, 1716, ssCert_7817⟩, ⟨7823, 6233, 217, ssCert_7823⟩, ⟨7829, 7408, 2821, ssCert_7829⟩, ⟨7841, 4154, 3514, ssCert_7841⟩,
  ⟨7853, 3860, 2481, ssCert_7853⟩, ⟨7867, 2421, 5529, ssCert_7867⟩, ⟨7873, 3943, 981, ssCert_7873⟩, ⟨7877, 5527, 5298, ssCert_7877⟩,
  ⟨7879, 2839, 156, ssCert_7879⟩, ⟨7883, 1014, 1098, ssCert_7883⟩, ⟨7901, 5198, 1638, ssCert_7901⟩, ⟨7907, 4698, 3751, ssCert_7907⟩,
  ⟨7919, 3675, 4636, ssCert_7919⟩, ⟨7927, 7464, 4224, ssCert_7927⟩, ⟨7933, 5329, 329, ssCert_7933⟩, ⟨7937, 4524, 3956, ssCert_7937⟩,
  ⟨7949, 176, 7124, ssCert_7949⟩, ⟨7951, 6195, 2576, ssCert_7951⟩, ⟨7963, 2963, 4063, ssCert_7963⟩, ⟨7993, 3219, 7023, ssCert_7993⟩
]

/-- **The scan over `6000 ≤ n ≤ 7999` passes**, checked by the kernel. On the proof path: `SsCert` at every prime of
that range off the Monster list. -/
theorem rowScan_certRows3 : rowScan 2000 6000 certRows3 = true := by
  decide +kernel

/-- The rows of the primes `8000 ≤ p ≤ 10000` off the Monster list, in increasing order. On the proof path: the
certificates on that range. -/
def certRows4 : List CertRow := [
  ⟨8009, 7538, 3362, ssCert_8009⟩, ⟨8011, 3808, 3522, ssCert_8011⟩, ⟨8017, 4618, 4655, ssCert_8017⟩, ⟨8039, 6669, 4738, ssCert_8039⟩,
  ⟨8053, 4111, 2973, ssCert_8053⟩, ⟨8059, 992, 6120, ssCert_8059⟩, ⟨8069, 482, 2396, ssCert_8069⟩, ⟨8081, 1687, 4231, ssCert_8081⟩,
  ⟨8087, 3287, 4513, ssCert_8087⟩, ⟨8089, 4117, 6491, ssCert_8089⟩, ⟨8093, 3378, 2035, ssCert_8093⟩, ⟨8101, 5461, 4733, ssCert_8101⟩,
  ⟨8111, 7016, 5875, ssCert_8111⟩, ⟨8117, 498, 2239, ssCert_8117⟩, ⟨8123, 732, 8049, ssCert_8123⟩, ⟨8147, 2371, 5028, ssCert_8147⟩,
  ⟨8161, 7623, 1848, ssCert_8161⟩, ⟨8167, 5583, 3038, ssCert_8167⟩, ⟨8171, 1589, 7913, ssCert_8171⟩, ⟨8179, 5064, 831, ssCert_8179⟩,
  ⟨8191, 4789, 3656, ssCert_8191⟩, ⟨8209, 1250, 6924, ssCert_8209⟩, ⟨8219, 4307, 602, ssCert_8219⟩, ⟨8221, 6704, 5199, ssCert_8221⟩,
  ⟨8231, 2945, 7954, ssCert_8231⟩, ⟨8233, 7110, 6048, ssCert_8233⟩, ⟨8237, 7530, 5951, ssCert_8237⟩, ⟨8243, 8217, 1566, ssCert_8243⟩,
  ⟨8263, 6774, 5901, ssCert_8263⟩, ⟨8269, 4999, 1729, ssCert_8269⟩, ⟨8273, 1211, 5813, ssCert_8273⟩, ⟨8287, 3852, 2337, ssCert_8287⟩,
  ⟨8291, 6457, 6713, ssCert_8291⟩, ⟨8293, 3916, 351, ssCert_8293⟩, ⟨8297, 5037, 8064, ssCert_8297⟩, ⟨8311, 2114, 2438, ssCert_8311⟩,
  ⟨8317, 6132, 6365, ssCert_8317⟩, ⟨8329, 6481, 5019, ssCert_8329⟩, ⟨8353, 7961, 837, ssCert_8353⟩, ⟨8363, 212, 1093, ssCert_8363⟩,
  ⟨8369, 4042, 3956, ssCert_8369⟩, ⟨8377, 1171, 2991, ssCert_8377⟩, ⟨8387, 7670, 6787, ssCert_8387⟩, ⟨8389, 5323, 588, ssCert_8389⟩,
  ⟨8419, 2442, 4963, ssCert_8419⟩, ⟨8423, 2504, 2772, ssCert_8423⟩, ⟨8429, 7122, 5017, ssCert_8429⟩, ⟨8431, 7620, 6897, ssCert_8431⟩,
  ⟨8443, 3317, 3446, ssCert_8443⟩, ⟨8447, 8055, 1979, ssCert_8447⟩, ⟨8461, 7267, 4325, ssCert_8461⟩, ⟨8467, 8106, 5506, ssCert_8467⟩,
  ⟨8501, 5546, 7723, ssCert_8501⟩, ⟨8513, 2186, 4204, ssCert_8513⟩, ⟨8521, 280, 36, ssCert_8521⟩, ⟨8527, 6880, 4928, ssCert_8527⟩,
  ⟨8537, 3229, 169, ssCert_8537⟩, ⟨8539, 4815, 612, ssCert_8539⟩, ⟨8543, 2992, 3611, ssCert_8543⟩, ⟨8563, 1493, 7141, ssCert_8563⟩,
  ⟨8573, 8489, 8500, ssCert_8573⟩, ⟨8581, 4576, 7415, ssCert_8581⟩, ⟨8597, 5169, 3507, ssCert_8597⟩, ⟨8599, 7526, 8190, ssCert_8599⟩,
  ⟨8609, 3060, 5080, ssCert_8609⟩, ⟨8623, 2292, 3691, ssCert_8623⟩, ⟨8627, 4030, 29, ssCert_8627⟩, ⟨8629, 7382, 3591, ssCert_8629⟩,
  ⟨8641, 2272, 4246, ssCert_8641⟩, ⟨8647, 7362, 5804, ssCert_8647⟩, ⟨8663, 6311, 5861, ssCert_8663⟩, ⟨8669, 3996, 4333, ssCert_8669⟩,
  ⟨8677, 1401, 2593, ssCert_8677⟩, ⟨8681, 2052, 4461, ssCert_8681⟩, ⟨8689, 1806, 1415, ssCert_8689⟩, ⟨8693, 7292, 7547, ssCert_8693⟩,
  ⟨8699, 6552, 5388, ssCert_8699⟩, ⟨8707, 5638, 6881, ssCert_8707⟩, ⟨8713, 7487, 6161, ssCert_8713⟩, ⟨8719, 157, 4176, ssCert_8719⟩,
  ⟨8731, 6838, 1448, ssCert_8731⟩, ⟨8737, 260, 3972, ssCert_8737⟩, ⟨8741, 2962, 1813, ssCert_8741⟩, ⟨8747, 8609, 4266, ssCert_8747⟩,
  ⟨8753, 4756, 4664, ssCert_8753⟩, ⟨8761, 3097, 3584, ssCert_8761⟩, ⟨8779, 6612, 1513, ssCert_8779⟩, ⟨8783, 1378, 6299, ssCert_8783⟩,
  ⟨8803, 197, 7763, ssCert_8803⟩, ⟨8807, 7417, 971, ssCert_8807⟩, ⟨8819, 264, 5332, ssCert_8819⟩, ⟨8821, 2000, 3781, ssCert_8821⟩,
  ⟨8831, 3391, 1901, ssCert_8831⟩, ⟨8837, 3593, 3471, ssCert_8837⟩, ⟨8839, 1157, 5014, ssCert_8839⟩, ⟨8849, 6477, 8561, ssCert_8849⟩,
  ⟨8861, 616, 647, ssCert_8861⟩, ⟨8863, 2841, 355, ssCert_8863⟩, ⟨8867, 3090, 6405, ssCert_8867⟩, ⟨8887, 1989, 2846, ssCert_8887⟩,
  ⟨8893, 1776, 3268, ssCert_8893⟩, ⟨8923, 7339, 7645, ssCert_8923⟩, ⟨8929, 10, 6442, ssCert_8929⟩, ⟨8933, 8795, 4334, ssCert_8933⟩,
  ⟨8941, 4722, 684, ssCert_8941⟩, ⟨8951, 6036, 5001, ssCert_8951⟩, ⟨8963, 6518, 1250, ssCert_8963⟩, ⟨8969, 3249, 2528, ssCert_8969⟩,
  ⟨8971, 7638, 6788, ssCert_8971⟩, ⟨8999, 5473, 8682, ssCert_8999⟩, ⟨9001, 1020, 6891, ssCert_9001⟩, ⟨9007, 2033, 3663, ssCert_9007⟩,
  ⟨9011, 729, 577, ssCert_9011⟩, ⟨9013, 8415, 676, ssCert_9013⟩, ⟨9029, 2645, 2130, ssCert_9029⟩, ⟨9041, 7829, 6250, ssCert_9041⟩,
  ⟨9043, 7460, 4143, ssCert_9043⟩, ⟨9049, 4849, 4640, ssCert_9049⟩, ⟨9059, 1331, 5290, ssCert_9059⟩, ⟨9067, 7910, 7280, ssCert_9067⟩,
  ⟨9091, 1869, 4344, ssCert_9091⟩, ⟨9103, 8008, 1003, ssCert_9103⟩, ⟨9109, 5620, 5169, ssCert_9109⟩, ⟨9127, 1427, 4028, ssCert_9127⟩,
  ⟨9133, 2868, 1676, ssCert_9133⟩, ⟨9137, 1710, 5658, ssCert_9137⟩, ⟨9151, 8766, 1185, ssCert_9151⟩, ⟨9157, 2017, 3051, ssCert_9157⟩,
  ⟨9161, 1503, 7927, ssCert_9161⟩, ⟨9173, 3540, 7828, ssCert_9173⟩, ⟨9181, 3370, 1116, ssCert_9181⟩, ⟨9187, 6668, 4612, ssCert_9187⟩,
  ⟨9199, 1690, 1394, ssCert_9199⟩, ⟨9203, 3348, 6811, ssCert_9203⟩, ⟨9209, 5038, 1662, ssCert_9209⟩, ⟨9221, 6860, 4200, ssCert_9221⟩,
  ⟨9227, 3190, 7431, ssCert_9227⟩, ⟨9239, 3414, 4708, ssCert_9239⟩, ⟨9241, 6588, 3208, ssCert_9241⟩, ⟨9257, 5084, 3500, ssCert_9257⟩,
  ⟨9277, 3781, 9200, ssCert_9277⟩, ⟨9281, 3565, 7224, ssCert_9281⟩, ⟨9283, 7122, 420, ssCert_9283⟩, ⟨9293, 1525, 6910, ssCert_9293⟩,
  ⟨9311, 8141, 4985, ssCert_9311⟩, ⟨9319, 8365, 6058, ssCert_9319⟩, ⟨9323, 6384, 3326, ssCert_9323⟩, ⟨9337, 6221, 7870, ssCert_9337⟩,
  ⟨9341, 8583, 2886, ssCert_9341⟩, ⟨9343, 6911, 5464, ssCert_9343⟩, ⟨9349, 6217, 7021, ssCert_9349⟩, ⟨9371, 4021, 758, ssCert_9371⟩,
  ⟨9377, 3450, 660, ssCert_9377⟩, ⟨9391, 6837, 4075, ssCert_9391⟩, ⟨9397, 6966, 3724, ssCert_9397⟩, ⟨9403, 4735, 3319, ssCert_9403⟩,
  ⟨9413, 1203, 5244, ssCert_9413⟩, ⟨9419, 9040, 3235, ssCert_9419⟩, ⟨9421, 128, 6953, ssCert_9421⟩, ⟨9431, 8885, 4363, ssCert_9431⟩,
  ⟨9433, 5151, 4416, ssCert_9433⟩, ⟨9437, 8891, 4439, ssCert_9437⟩, ⟨9439, 4544, 6673, ssCert_9439⟩, ⟨9461, 6664, 2802, ssCert_9461⟩,
  ⟨9463, 6844, 7413, ssCert_9463⟩, ⟨9467, 1855, 5893, ssCert_9467⟩, ⟨9473, 5125, 1409, ssCert_9473⟩, ⟨9479, 9163, 9122, ssCert_9479⟩,
  ⟨9491, 9235, 6430, ssCert_9491⟩, ⟨9497, 4156, 1507, ssCert_9497⟩, ⟨9511, 8194, 1466, ssCert_9511⟩, ⟨9521, 2724, 7964, ssCert_9521⟩,
  ⟨9533, 454, 8999, ssCert_9533⟩, ⟨9539, 8727, 5720, ssCert_9539⟩, ⟨9547, 6054, 3645, ssCert_9547⟩, ⟨9551, 5544, 272, ssCert_9551⟩,
  ⟨9587, 4709, 5327, ssCert_9587⟩, ⟨9601, 9013, 8872, ssCert_9601⟩, ⟨9613, 7206, 677, ssCert_9613⟩, ⟨9619, 7810, 5101, ssCert_9619⟩,
  ⟨9623, 413, 6674, ssCert_9623⟩, ⟨9629, 3522, 8265, ssCert_9629⟩, ⟨9631, 7955, 1022, ssCert_9631⟩, ⟨9643, 3358, 120, ssCert_9643⟩,
  ⟨9649, 6183, 935, ssCert_9649⟩, ⟨9661, 8621, 3853, ssCert_9661⟩, ⟨9677, 528, 1371, ssCert_9677⟩, ⟨9679, 3436, 8294, ssCert_9679⟩,
  ⟨9689, 3574, 9062, ssCert_9689⟩, ⟨9697, 7215, 5111, ssCert_9697⟩, ⟨9719, 7929, 7937, ssCert_9719⟩, ⟨9721, 232, 2137, ssCert_9721⟩,
  ⟨9733, 1982, 9435, ssCert_9733⟩, ⟨9739, 8844, 5828, ssCert_9739⟩, ⟨9743, 535, 8141, ssCert_9743⟩, ⟨9749, 8798, 8154, ssCert_9749⟩,
  ⟨9767, 6961, 2757, ssCert_9767⟩, ⟨9769, 6341, 2955, ssCert_9769⟩, ⟨9781, 1531, 2625, ssCert_9781⟩, ⟨9787, 7975, 2396, ssCert_9787⟩,
  ⟨9791, 5798, 3904, ssCert_9791⟩, ⟨9803, 9366, 4760, ssCert_9803⟩, ⟨9811, 3428, 6026, ssCert_9811⟩, ⟨9817, 7444, 2338, ssCert_9817⟩,
  ⟨9829, 852, 2272, ssCert_9829⟩, ⟨9833, 7949, 2330, ssCert_9833⟩, ⟨9839, 1214, 6460, ssCert_9839⟩, ⟨9851, 9515, 9596, ssCert_9851⟩,
  ⟨9857, 4795, 6178, ssCert_9857⟩, ⟨9859, 4300, 8104, ssCert_9859⟩, ⟨9871, 1442, 4931, ssCert_9871⟩, ⟨9883, 482, 5816, ssCert_9883⟩,
  ⟨9887, 9300, 1196, ssCert_9887⟩, ⟨9901, 3673, 9896, ssCert_9901⟩, ⟨9907, 5087, 9522, ssCert_9907⟩, ⟨9923, 1585, 7941, ssCert_9923⟩,
  ⟨9929, 1614, 1255, ssCert_9929⟩, ⟨9931, 4298, 47, ssCert_9931⟩, ⟨9941, 1275, 8645, ssCert_9941⟩, ⟨9949, 3689, 9297, ssCert_9949⟩,
  ⟨9967, 8975, 8801, ssCert_9967⟩, ⟨9973, 7703, 6453, ssCert_9973⟩
]

/-- **The scan over `8000 ≤ n ≤ 10000` passes**, checked by the kernel. On the proof path: `SsCert` at every prime of
that range off the Monster list. -/
theorem rowScan_certRows4 : rowScan 2001 8000 certRows4 = true := by
  decide +kernel

/-- **A certificate at every prime `p ≤ 10000` off the Monster list.** On the proof path: the `→` direction of
`OggCurves` at those primes. -/
theorem exists_cert_of_le {p : ℕ} (hp : p ≤ 10000) (hpr : p.Prime)
    (hm : p ∉ RH.Thesis.PackingMass.monsterPrimes) : ∃ s t, SsCert p s t = true := by
  rcases (by omega : p < 2000 ∨ (2000 ≤ p ∧ p < 4000) ∨ (4000 ≤ p ∧ p < 6000) ∨ (6000 ≤ p ∧ p < 8000) ∨
      8000 ≤ p) with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
  · exact exists_cert_of_rowScan 2000 0 certRows0 rowScan_certRows0 p (Nat.zero_le p) (by omega) hpr hm
  · exact exists_cert_of_rowScan 2000 2000 certRows1 rowScan_certRows1 p h1 (by omega) hpr hm
  · exact exists_cert_of_rowScan 2000 4000 certRows2 rowScan_certRows2 p h1 (by omega) hpr hm
  · exact exists_cert_of_rowScan 2000 6000 certRows3 rowScan_certRows3 p h1 (by omega) hpr hm
  · exact exists_cert_of_rowScan 2001 8000 certRows4 rowScan_certRows4 p h (by omega) hpr hm

/-- **Ogg on the curves, the `→` direction, at every prime `p ≤ 10000`.** Over an algebraically closed `κ` algebraic over
`𝔽_p`, if every supersingular curve has `j^p = j` then `p ∈ monsterPrimes`. On the proof path: the `→` direction of
`RH.OggShtuka.OggCurves` at every prime up to 10000. -/
theorem ogg_count_dir_of_le (p : ℕ) [Fact p.Prime] (hp : p ≤ 10000) (κ : Type) [Field κ] [IsAlgClosed κ]
    [DecidableEq κ] [CharP κ p] [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ]
    (h : ∀ (X : WeierstrassCurve κ) [X.IsElliptic], (∀ P : X.toAffine.Point, p • P = 0 → P = 0) →
      X.j ^ p = X.j) :
    p ∈ RH.Thesis.PackingMass.monsterPrimes := by
  by_contra hm
  obtain ⟨s, t, hc⟩ := exists_cert_of_le hp Fact.out hm
  exact hm (ogg_count_dir_of_cert p κ hc h)

/-- **The rings' door at every prime `p ≤ 10000`.** If every maximal order of the definite algebra `ℍ[ℚ, a, b]` ramified
exactly at `p` contains a square root of `−p`, then `p ∈ monsterPrimes`. Deuring's matching
(`RH.FltInputs.OggShtuka.deuringEnd_of_flt`) and Frobenius criterion (`RH.FltInputs.OggShtuka.j_frob_iff_containsSqrtNeg`)
give `j^p = j` on every supersingular curve over `𝔽̄_p`. On the proof path: the door
`RH.OggShtuka.monster_of_containsSqrtNeg` of `OggRings` at those primes, with no `OggCurves` hypothesis. -/
theorem monster_of_containsSqrtNeg_of_le {p : ℕ} [Fact p.Prime] (hp : p ≤ 10000) {a b : ℚ}
    (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (h : ∀ Λ : Submodule ℤ ℍ[ℚ, a, b], IsMaximalOrder Λ → RH.OggShtuka.ContainsSqrtNeg Λ p) :
    p ∈ RH.Thesis.PackingMass.monsterPrimes := by
  classical
  refine ogg_count_dir_of_le p hp (AlgebraicClosure (ZMod p)) fun X _ hss => ?_
  obtain ⟨Λ, θ, hΛ, hθ, hθΛ⟩ :=
    RH.FltInputs.OggShtuka.deuringEnd_of_flt p (AlgebraicClosure (ZMod p)) a b hdef X hss
  exact (RH.FltInputs.OggShtuka.j_frob_iff_containsSqrtNeg X hss Λ θ hθ hθΛ).2 (h Λ hΛ)

/-! ## Every prime, from certificates above 10000 -/

/-- **Certificates above `N` (node).** At every prime `p > N` off the Monster list some `s, t` have `SsCert p s t`. It is
a statement about arithmetic mod `p` only. On the proof path: with `N = 10000` it gives the `→` direction of
`OggCurves` at every prime (`oggCountDir_of_certAbove`). -/
def OggCertAbove (N : ℕ) : Prop :=
  ∀ p : ℕ, N < p → p.Prime → p ∉ RH.Thesis.PackingMass.monsterPrimes → ∃ s t : ℕ, SsCert p s t = true

/-- **The `→` direction of Ogg on the curves.** At every prime `p`, over every algebraically closed `κ` algebraic over
`𝔽_p`, if every supersingular curve has `j^p = j` then `p ∈ monsterPrimes`. On the proof path: the `→` half of
`RH.OggShtuka.OggCurves`. -/
def OggCountDir : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p]
    [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ],
    (∀ (X : WeierstrassCurve κ) [X.IsElliptic], (∀ P : X.toAffine.Point, p • P = 0 → P = 0) →
      X.j ^ p = X.j) → p ∈ RH.Thesis.PackingMass.monsterPrimes

/-- **Ogg on the curves, the `→` direction, at every prime, from `OggCertAbove 10000`.** Up to 10000 by the table
(`ogg_count_dir_of_le`), above it by the certificates of the hypothesis. On the proof path: the `→` direction of
`RH.OggShtuka.OggCurves`. -/
theorem ogg_count_dir_of_certAbove (H : OggCertAbove 10000) (p : ℕ) [Fact p.Prime] (κ : Type) [Field κ]
    [IsAlgClosed κ] [DecidableEq κ] [CharP κ p] [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ]
    (h : ∀ (X : WeierstrassCurve κ) [X.IsElliptic], (∀ P : X.toAffine.Point, p • P = 0 → P = 0) →
      X.j ^ p = X.j) :
    p ∈ RH.Thesis.PackingMass.monsterPrimes := by
  rcases le_or_gt p 10000 with hp | hp
  · exact ogg_count_dir_of_le p hp κ h
  · by_contra hm
    obtain ⟨s, t, hc⟩ := H p hp Fact.out hm
    exact hm (ogg_count_dir_of_cert p κ hc h)

/-- `OggCountDir` from `OggCertAbove 10000`. On the proof path: the `→` half of `RH.OggShtuka.OggCurves`. -/
theorem oggCountDir_of_certAbove (H : OggCertAbove 10000) : OggCountDir :=
  fun p _ κ _ _ _ _ _ _ h => ogg_count_dir_of_certAbove H p κ h

/-- **The rings' door at every prime, from `OggCertAbove 10000`.** If every maximal order of the definite algebra ramified
exactly at `p` contains a square root of `−p`, then `p ∈ monsterPrimes`. On the proof path: the door
`RH.OggShtuka.monster_of_containsSqrtNeg` of `OggRings`, with `OggCertAbove 10000` in place of `OggCurves`. -/
theorem monster_of_containsSqrtNeg_of_certAbove (H : OggCertAbove 10000) {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (hdef : IsDefiniteRamifiedExactlyAt a b p)
    (h : ∀ Λ : Submodule ℤ ℍ[ℚ, a, b], IsMaximalOrder Λ → RH.OggShtuka.ContainsSqrtNeg Λ p) :
    p ∈ RH.Thesis.PackingMass.monsterPrimes := by
  classical
  refine ogg_count_dir_of_certAbove H p (AlgebraicClosure (ZMod p)) fun X _ hss => ?_
  obtain ⟨Λ, θ, hΛ, hθ, hθΛ⟩ :=
    RH.FltInputs.OggShtuka.deuringEnd_of_flt p (AlgebraicClosure (ZMod p)) a b hdef X hss
  exact (RH.FltInputs.OggShtuka.j_frob_iff_containsSqrtNeg X hss Λ θ hθ hθΛ).2 (h Λ hΛ)

/-- **Ogg on the curves from `OggCertAbove 10000` and the `←` direction.** On the proof path: `RH.OggShtuka.OggCurves`,
on which `OggRings` and its doors rest. -/
theorem oggCurves_of_certAbove (H : OggCertAbove 10000)
    (hM : ∀ (p : ℕ) [Fact p.Prime] (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ p]
      [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ], p ∈ RH.Thesis.PackingMass.monsterPrimes →
      ∀ (X : WeierstrassCurve κ) [X.IsElliptic], (∀ P : X.toAffine.Point, p • P = 0 → P = 0) →
        X.j ^ p = X.j) :
    RH.OggShtuka.OggCurves :=
  fun p _ κ _ _ _ _ _ _ => ⟨ogg_count_dir_of_certAbove H p κ, hM p κ⟩

end RH.OggTheorem
