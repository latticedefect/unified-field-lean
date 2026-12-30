import Vendor.Whole.Dec30.TwinPrime.QuadraticCount
import Vendor.Whole.Dec30.TwinLink.LevelHoles

/-!
# The parity input: proved over `𝔽_q[t]` in degree 2, and over `ℤ` the Fricke sign at the twin levels

Tom, 2026-12-30: "go after the parity input over ℤ".

A proof of the twin prime conjecture needs one input that no sieve has: an estimate that sees whether a number has an even or an odd
number of prime factors (`TwinPrime.lean`, the header; `pairhole.html#path-s`). Over `𝔽_q[t]` that input is a theorem, and its
mechanism is Pellet's formula `μ(f) = (−1)^{deg f} χ(disc f)` (`RH.TwinPrime.pellet`): the parity is a character of a polynomial in
the coefficients of `f`, so a parity correlation becomes a character sum, which the Weil bound controls.

**1. Over `𝔽_q[t]`: two-point Chowla in degree 2, exactly.** **`chowla_quadratic`**: for `q` odd and every shift `h ≠ 0`,
`Σ_f μ(f) μ(f + h) = −q` over the `q²` monic quadratics `f`. The proof is the mechanism in one line: `μ(f) = χ(b² − 4c)`
(**`polyMoebius_quad`**, from `pellet`), `μ(f + h) = χ(b² − 4c − 4h)`, and for each `b` the sum over `c` is the Jacobsthal sum
`Σ_d χ(d) χ(d − 4h) = −1` (**`jacobsthal_shift`**, from `RH.PlaneJoins.jacobsthal`). The correlation is `−1/q` of the trivial bound:
parity is cancelled, at every odd `q`, with nothing left over but one point per line.

**2. Over `ℤ`: `μ(N)` is a Fricke sign on the holes of the level.** The holes of a level `N` are its splits `d · (N/d)`
(`RH.TwinLink.level_hole`), and Fricke's involution swaps `d ↔ N/d` (`RH.TwinLink.level_swap`). **`moebius_fricke`**: for squarefree
`N`, the Möbius vector `d ↦ μ(d)` on the holes is an eigenvector of that swap, with eigenvalue `μ(N)`: `μ(N/d) = μ(N) μ(d)`. In the
normalised basis `d^{k/2} E_k(dτ)` of the Eisenstein space of level `N` the Fricke matrix acts as exactly this swap, so `μ(N)` is the
Fricke eigenvalue of `Σ_{d∣N} μ(d) d^{k/2} E_k(dτ)` (classical; the slash computation is not in this file). **`level_fricke_moebius`**:
the swap of `RH.TwinLink.level_swap` and the sign together. **`holes_moebius_trace`**: the Möbius-weighted trace over the holes,
`Σ_{d∣N} μ(d)(d + N/d)`, is `(1 + μ(N)) Σ_{d∣N} μ(d) d`: it vanishes when `N` has an odd number of prime factors.

**3. The parity input over `ℤ`, at the twin levels.** **`twin_parity_level`**: for odd `n`, `μ(n) μ(n + 2) = μ((n + 1)² − 1)`, the
Fricke sign of the level `m² − 1`, `m = n + 1`: the same level at which every table wave reads the twin pair (`RH.TwinLink.twin_link`,
`b(p) b(p + 2) = b((p + 1)² − 1)`). So the parity input over `ℤ` is the cancellation of the Fricke signs at the twin levels,
**`TwinParityZ`**: `(1/x) Σ_{m < x} μ(m² − 1) → 0` (stated, not assumed). It is two-point Chowla for `μ`, and the integer form of
`chowla_quadratic`'s `Σ_f χ(disc f · disc(f + h))`.

**Computed, not Lean** (to stdout, 2026-12-30): `S(x) = Σ_{m ≤ x} μ(m² − 1)` is `−31, −17, 95, −383, 109, −992` at `x = 10³ … 10⁸`;
`|S(x)|/√x` stays below 1 throughout: square-root cancellation, which no theorem gives over `ℤ`.

**What it teaches.** Over `𝔽_q[t]` parity is the sign of Frobenius on the roots, and that sign is a character of the discriminant, a
polynomial in `f`; so `μ(f) μ(f + h)` is a character of `disc f · disc(f + h)` and sums to `−q`. Over `ℤ` parity is also a sign: the
Fricke sign of the level's Möbius vector, the swap of its holes. What `ℤ` lacks is the discriminant: no known function of `n`, polynomial
in `n`, of which the Fricke sign at level `n` is a character. The twin levels `m² − 1` are where that function would have to be found.

**Triviality check.** `jacobsthal_shift` is `jacobsthal` at `a`; `chowla_quadratic` is `pellet`, the bijection `c ↦ b² − 4c` and the
Jacobsthal sum; `moebius_fricke` is multiplicativity of `μ` with `μ(d)² = 1`; `holes_moebius_trace` is the swap applied to the sum;
`twin_parity_level` is multiplicativity on the coprime `n, n + 2`. The content is the reading of parity as a Fricke sign on the holes, and
the exact degree-2 parity correlation over `𝔽_q[t]`. Not here: `TwinParityZ`, which is the parity input itself.
-/

set_option autoImplicit false

noncomputable section

open Polynomial Finset

namespace RH.TwinPrime

/-! ## 1. Over `𝔽_q[t]`: two-point Chowla in degree 2 -/

section FiniteField

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F ≠ 2)
include hF

/-- **Jacobsthal at every nonzero shift**: `Σ_d χ(d) χ(d − a) = −1` for `a ≠ 0`. -/
theorem jacobsthal_shift {a : F} (ha : a ≠ 0) : ∑ d : F, quadraticChar F d * quadraticChar F (d - a) = -1 := by
  have hj := RH.PlaneJoins.jacobsthal hF a
  rw [RH.PlaneJoins.nuQ, if_neg ha] at hj
  have e : ∀ d : F, quadraticChar F d * quadraticChar F (d - a) =
      quadraticChar F (-1) * quadraticChar F (d * (a - d)) := by
    intro d; rw [← map_mul, ← map_mul]; congr 1; ring
  rw [Finset.sum_congr rfl fun d _ => e d, ← Finset.mul_sum, hj, ← mul_assoc, ← map_mul]
  norm_num

/-- **Möbius of a monic quadratic is the character of its discriminant**: `μ(X² + bX + c) = χ(b² − 4c)` (`pellet`). -/
theorem polyMoebius_quad (b c : F) : polyMoebius (X ^ 2 + C b * X + C c : F[X]) = quadraticChar F (b ^ 2 - 4 * c) := by
  obtain ⟨hm, hd⟩ := quad_monic_natDegree b c
  rw [pellet hF hm, hd, discr_quad]
  norm_num

/-- **Two-point Chowla over `𝔽_q[t]` in degree 2**: for `q` odd and every `h ≠ 0`, `Σ_f μ(f) μ(f + h) = −q`, the sum over the `q²` monic
quadratics `f = X² + bX + c`. -/
theorem chowla_quadratic {h : F} (hh : h ≠ 0) :
    ∑ bc : F × F, polyMoebius (X ^ 2 + C bc.1 * X + C bc.2 : F[X]) *
      polyMoebius (X ^ 2 + C bc.1 * X + C bc.2 + C h : F[X]) = -(Fintype.card F : ℤ) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
  have hshift : ∀ b c : F, (X ^ 2 + C b * X + C c + C h : F[X]) = X ^ 2 + C b * X + C (c + h) := by
    intro b c; rw [C_add]; ring
  simp only [hshift, polyMoebius_quad hF]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ b : F, ∑ c : F, quadraticChar F (b ^ 2 - 4 * c) * quadraticChar F (b ^ 2 - 4 * (c + h)) = -1 := by
    intro b
    have hb : Function.Bijective fun c : F => b ^ 2 - 4 * c :=
      Finite.injective_iff_bijective.1 fun c c' hc => mul_left_cancel₀ h4 (by linear_combination -hc)
    have hsum : ∑ c : F, quadraticChar F (b ^ 2 - 4 * c) * quadraticChar F (b ^ 2 - 4 * (c + h)) =
        ∑ d : F, quadraticChar F d * quadraticChar F (d - 4 * h) :=
      Fintype.sum_bijective _ hb _ _ fun c => by rw [show b ^ 2 - 4 * (c + h) = b ^ 2 - 4 * c - 4 * h by ring]
    rw [hsum]
    exact jacobsthal_shift hF (mul_ne_zero h4 hh)
  rw [Finset.sum_congr rfl fun b _ => hinner b]
  simp

end FiniteField

/-! ## 2. Over `ℤ`: `μ(N)` is a Fricke sign on the holes of the level -/

/-- **The Möbius vector of the holes is a Fricke eigenvector**: for squarefree `N` and `d ∣ N`, `μ(N/d) = μ(N) μ(d)`. The swap `d ↔ N/d`
is Fricke's involution on the holes of the level (`RH.TwinLink.level_swap`), and its eigenvalue on `d ↦ μ(d)` is `μ(N)`. -/
theorem moebius_fricke {N d : ℕ} (hN : Squarefree N) (hd : d ∣ N) :
    ArithmeticFunction.moebius (N / d) = ArithmeticFunction.moebius N * ArithmeticFunction.moebius d := by
  obtain ⟨e, rfl⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h => by subst h; simp at hN)
  rw [Nat.mul_div_cancel_left e hd0]
  have hcop : Nat.Coprime d e := Nat.coprime_of_squarefree_mul hN
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
  have hsq : Squarefree d := Squarefree.of_mul_left hN
  have hdd : ArithmeticFunction.moebius d * ArithmeticFunction.moebius d = 1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, ← pow_add]
    exact Even.neg_one_pow ⟨_, rfl⟩
  linear_combination (-ArithmeticFunction.moebius e) * hdd

/-- **Fricke on the holes, and its sign on the Möbius vector**: for squarefree `N > 0` and `d ∣ N`, Fricke's involution takes the hole's point
`i d/N` to `i (N/d)/N` (`RH.TwinLink.level_swap`), and the Möbius vector picks up `μ(N)`. -/
theorem level_fricke_moebius {N d : ℕ} (hN0 : 0 < N) (hN : Squarefree N) (hd : d ∣ N) :
    RH.PenroseSky.sky (RH.HalfTurns.frickeM (N : ℂ)) (Complex.I * (d : ℂ) / (N : ℂ)) = Complex.I * ((N / d : ℕ) : ℂ) / (N : ℂ) ∧
      ArithmeticFunction.moebius (N / d) = ArithmeticFunction.moebius N * ArithmeticFunction.moebius d :=
  ⟨(RH.TwinLink.level_swap hN0 hd).2.2.2, moebius_fricke hN hd⟩

/-- **The Möbius-weighted trace of the holes**: for squarefree `N`, `Σ_{d∣N} μ(d)(d + N/d) = (1 + μ(N)) Σ_{d∣N} μ(d) d`. It vanishes when
`μ(N) = −1`. -/
theorem holes_moebius_trace {N : ℕ} (hN : Squarefree N) :
    ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℤ) * ((d : ℤ) + ((N / d : ℕ) : ℤ)) =
      (1 + ArithmeticFunction.moebius N) * ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℤ) * (d : ℤ) := by
  have hN0 : N ≠ 0 := fun h => by subst h; simp at hN
  have hswap : ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℤ) * ((N / d : ℕ) : ℤ) =
      ∑ d ∈ N.divisors, (ArithmeticFunction.moebius (N / d) : ℤ) * (d : ℤ) := by
    rw [← Nat.sum_div_divisors N (fun e => (ArithmeticFunction.moebius (N / e) : ℤ) * (e : ℤ))]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hN0]
  have hsign : ∑ d ∈ N.divisors, (ArithmeticFunction.moebius (N / d) : ℤ) * (d : ℤ) =
      ArithmeticFunction.moebius N * ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℤ) * (d : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [moebius_fricke hN (Nat.dvd_of_mem_divisors hd)]
    ring
  rw [show (∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℤ) * ((d : ℤ) + ((N / d : ℕ) : ℤ))) =
      ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℤ) * (d : ℤ) +
        ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℤ) * ((N / d : ℕ) : ℤ) by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun d _ => ?_; ring, hswap, hsign]
  ring

/-! ## 3. The parity input over `ℤ`, at the twin levels -/

/-- **The parity of a pair is the Fricke sign at its twin level**: for odd `n`, `μ(n) μ(n + 2) = μ((n + 1)² − 1)`. -/
theorem twin_parity_level {n : ℕ} (hn : Odd n) :
    ArithmeticFunction.moebius n * ArithmeticFunction.moebius (n + 2) = ArithmeticFunction.moebius ((n + 1) ^ 2 - 1) := by
  have h2 : Nat.Coprime n 2 := Nat.coprime_two_right.2 hn
  have hcop : Nat.Coprime n (n + 2) := by
    simpa [Nat.coprime_add_self_right] using h2
  rw [← ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
  congr 1
  rw [show (n + 1) ^ 2 = n * (n + 2) + 1 by ring]
  simp

/-- **The parity input over `ℤ`** (stated, not assumed): the Fricke signs at the twin levels cancel, `(1/x) Σ_{m < x} μ(m² − 1) → 0`. It is
two-point Chowla for `μ`. -/
def TwinParityZ : Prop :=
  Filter.Tendsto (fun x : ℕ => (∑ m ∈ Finset.range x, (ArithmeticFunction.moebius (m ^ 2 - 1) : ℝ)) / x) Filter.atTop (nhds 0)

/-! ## The parity input, start to finish -/

/-- **The parity input.** Over `𝔽_q[t]`, `q` odd: `μ(f) = χ(disc f)` for monic quadratics, and `Σ_f μ(f) μ(f + h) = −q` for every `h ≠ 0`.
Over `ℤ`: the Möbius vector of the holes of a squarefree level is an eigenvector of Fricke's swap `d ↔ N/d` with eigenvalue `μ(N)`; its
Möbius-weighted trace is `(1 + μ(N)) Σ μ(d) d`; and the parity of an odd pair `n, n + 2` is the sign at its twin level `(n + 1)² − 1`, the
level at which every table wave reads the pair. -/
theorem parity_input_chain :
    (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 →
      (∀ b c : F, polyMoebius (X ^ 2 + C b * X + C c : F[X]) = quadraticChar F (b ^ 2 - 4 * c)) ∧
      ∀ h : F, h ≠ 0 → ∑ bc : F × F, polyMoebius (X ^ 2 + C bc.1 * X + C bc.2 : F[X]) *
        polyMoebius (X ^ 2 + C bc.1 * X + C bc.2 + C h : F[X]) = -(Fintype.card F : ℤ)) ∧
    (∀ N d : ℕ, Squarefree N → d ∣ N →
      ArithmeticFunction.moebius (N / d) = ArithmeticFunction.moebius N * ArithmeticFunction.moebius d) ∧
    (∀ N : ℕ, Squarefree N → ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℤ) * ((d : ℤ) + ((N / d : ℕ) : ℤ)) =
      (1 + ArithmeticFunction.moebius N) * ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℤ) * (d : ℤ)) ∧
    (∀ n : ℕ, Odd n →
      ArithmeticFunction.moebius n * ArithmeticFunction.moebius (n + 2) = ArithmeticFunction.moebius ((n + 1) ^ 2 - 1)) :=
  ⟨fun F _ _ _ hF => ⟨fun b c => polyMoebius_quad hF b c, fun _ hh => chowla_quadratic hF hh⟩,
    fun _ _ hN hd => moebius_fricke hN hd, fun _ hN => holes_moebius_trace hN, fun _ hn => twin_parity_level hn⟩

end RH.TwinPrime
