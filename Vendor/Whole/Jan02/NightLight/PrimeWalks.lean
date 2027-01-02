import Vendor.Whole.Dec31.ThesisCh5.FlipOrbits

/-!
# The determinant of a network is a product over its prime closed walks, as Euler's is over the primes

Tom's chapter 5, §5.3.8 and §5.5.5: the zeta function of the network of supersingular curves "counts the prime directed flip-orbits" (Bowen and Lanford, after Artin and Mazur): `1/det(I − uB) = ∏_d (1 − u^d)^{−π_d}`.

**What the tree had**, used by name. The walks `tr Bⁿ` and their Möbius inversion `N_d` (`RH.ThesisCh5.FlipOrbits.walks`, `orbitWeight`, `walks_are_orbit_sums`), and `det(1 − zM) = exp(−∑ zⁿ tr Mⁿ/n)` (`RH.GravityLaw.ClassicalLimit.det_one_sub_eq_exp`); with both, the exponent as a sum over orbits at 167 (`det_as_orbits`).
That `N_d = d π_d`, with `π_d` the number of closed orbits of length `d`, for every matrix of whole numbers that are not negative: `RH.ThesisCh5.BowenLanford.orbitWeight_eq_orbits_of`. The product itself was not there.

* **`walk_product`**: for every matrix `B` of whole numbers and every `z` with `|z| ‖B‖ < 1`, the product of `(1 − z^d)^(N_d/d)` over `d ≥ 1` converges to `det(1 − zB)`. No order of the factors is chosen: it converges in every order.
* **`prime_walk_product`**: so where `N_d = d π_d` with whole `π_d`, it is `∏_d (1 − z^d)^{π_d} = det(1 − zB)`.
* `norm_le_rows`, **`network_product`**: for the network at 167, with three ways out of each place, this holds for every `|z| < ⅓`.

**What it teaches.** A network has primes: its closed walks that are no repetition of a shorter one. Its determinant is made from them as `ζ` is from the primes, with `z^d` for `p^{−s}`: the length of a prime walk is its number of steps.

**Beside the other products over closed orbits in the tree.** `RH.MeetIntegers.scaling_product`: the closed orbits of the scaling flow are the primes, of length `log p`, and the product is `ζ`. Selberg's product (`RH.GravityLaw.ClassicalLimit`, `mayer_selberg`): the closed orbits of the billiard, of length `len`, with a second product over `k`.
Here the orbits are those of a finite network and all lengths are whole numbers, so the product is a polynomial in `z`. Nothing carries one of the three to another.

**Triviality check.** It is the logarithm of each factor and one exchange of two sums; the exchange needs the bound `|N_d| ≤ d k ‖B‖^d` (`weight_bound`). Bowen and Lanford's theorem is classical.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.PrimeWalks

open RH.ThesisCh5.FlipOrbits ArithmeticFunction Finset
open RH.Thesis.Framework.Brandt (B167)

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ)

/-- The matrix over the complex numbers. -/
abbrev cx : Matrix (Fin k) (Fin k) ℂ := B.map (Int.cast : ℤ → ℂ)

theorem walks_cx (n : ℕ) : ((walks B n : ℤ) : ℂ) = (cx B ^ n).trace := by
  have e : cx B = B.map (Int.castRingHom ℂ) := rfl
  rw [e, ← Matrix.map_pow]
  simp [walks, Matrix.trace]

theorem entry_le (M : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k) : ‖M i j‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def, ← coe_nnnorm, NNReal.coe_le_coe]
  exact (single_le_sum (f := fun j => ‖M i j‖₊) (fun _ _ => bot_le) (mem_univ j)).trans (le_sup (f := fun i => ∑ j, ‖M i j‖₊) (mem_univ i))

/-- The weights grow no faster than the walks: `|N_d| ≤ d k ‖B‖^d`. -/
theorem weight_bound (h1 : 1 ≤ ‖cx B‖) {d : ℕ} (hd : 0 < d) : ‖((orbitWeight B d : ℤ) : ℂ)‖ ≤ d * (k * ‖cx B‖ ^ d) := by
  rw [orbitWeight]
  push_cast
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ x ∈ d.divisorsAntidiagonal, ‖((moebius x.1 : ℤ) : ℂ) * ((walks B x.2 : ℤ) : ℂ)‖ ≤ k * ‖cx B‖ ^ d := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Nat.mem_divisorsAntidiagonal.1 hx
    have h2 : 0 < x.2 := Nat.pos_of_ne_zero fun h0 => hx2 (by rw [← hx1, h0, mul_zero])
    have hle : x.2 ≤ d := Nat.le_of_dvd hd ⟨x.1, by rw [← hx1, mul_comm]⟩
    have hm : ‖((moebius x.1 : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
    rw [norm_mul, walks_cx]
    calc _ ≤ 1 * (k * ‖cx B‖ ^ x.2) := by
          refine mul_le_mul hm ((RH.GravityLaw.ClassicalLimit.norm_trace_le_card _).trans ?_) (norm_nonneg _) zero_le_one
          exact mul_le_mul_of_nonneg_left (norm_pow_le' _ h2) (Nat.cast_nonneg k)
      _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hle) (Nat.cast_nonneg k)
  refine (sum_le_card_nsmul _ _ _ h).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← Nat.map_div_right_divisors, card_map]
  exact_mod_cast Nat.card_divisors_le_self d

/-- The double series: the walk `d` gone round `m` times. -/
def term (z : ℂ) (c : ℕ+ × ℕ+) : ℂ := ((orbitWeight B c.1 : ℤ) : ℂ) * z ^ ((c.1 : ℕ) * (c.2 : ℕ)) / (((c.1 : ℕ) : ℂ) * ((c.2 : ℕ) : ℂ))

theorem term_summable (h1 : 1 ≤ ‖cx B‖) {z : ℂ} (hz : ‖z‖ * ‖cx B‖ < 1) : Summable (term B z) := by
  have hr : ‖z‖ < 1 := lt_of_le_of_lt (le_mul_of_one_le_right (norm_nonneg z) h1) hz
  have hp : 0 ≤ ‖z‖ * ‖cx B‖ := by positivity
  have s1 : Summable fun d : ℕ+ => (k : ℝ) * (‖z‖ * ‖cx B‖) ^ (d : ℕ) :=
    ((summable_geometric_of_lt_one hp hz).comp_injective PNat.coe_injective).mul_left _
  have s2 : Summable fun m : ℕ+ => ‖z‖ ^ m.natPred :=
    (summable_geometric_of_lt_one (norm_nonneg z) hr).comp_injective PNat.natPred_injective
  refine Summable.of_norm_bounded (s1.mul_of_nonneg s2 (fun d => by positivity) fun m => by positivity) ?_
  rintro ⟨d, m⟩
  have hd : (0 : ℝ) < (d : ℕ) := by exact_mod_cast d.pos
  have hm : (1 : ℝ) ≤ (m : ℕ) := by exact_mod_cast m.pos
  have hw := weight_bound B h1 d.pos
  have he : ‖z‖ ^ ((d : ℕ) * (m : ℕ)) ≤ ‖z‖ ^ (d : ℕ) * ‖z‖ ^ m.natPred := by
    rw [← pow_add]
    refine pow_le_pow_of_le_one (norm_nonneg z) hr.le ?_
    have h3 : m.natPred + 1 = (m : ℕ) := PNat.natPred_add_one m
    have h4 : 1 ≤ (d : ℕ) := d.pos
    nlinarith
  simp only [term, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ ((d : ℕ) * (k * ‖cx B‖ ^ (d : ℕ))) * (‖z‖ ^ (d : ℕ) * ‖z‖ ^ m.natPred) := mul_le_mul hw he (by positivity) (by positivity)
    _ = (k * (‖z‖ * ‖cx B‖) ^ (d : ℕ) * ‖z‖ ^ m.natPred) * ((d : ℕ) * 1) := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr

/-- Summed over the times round: the logarithm of a factor. -/
theorem round_sum {z : ℂ} (hz : ‖z‖ < 1) (d : ℕ+) :
    HasSum (fun m : ℕ+ => term B z (d, m)) (-(Complex.log (1 - z ^ (d : ℕ)) * (((orbitWeight B d : ℤ) : ℂ) / ((d : ℕ) : ℂ)))) := by
  have hzd : ‖z ^ (d : ℕ)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz d.pos.ne'
  have h := Complex.hasSum_taylorSeries_neg_log hzd
  rw [← PNat.coe_injective.hasSum_iff (fun n hn => by
    have : n = 0 := by
      by_contra h0
      exact hn ⟨⟨n, Nat.pos_of_ne_zero h0⟩, rfl⟩
    simp [this])] at h
  have h2 := h.mul_right (((orbitWeight B d : ℤ) : ℂ) / ((d : ℕ) : ℂ))
  rw [neg_mul] at h2
  refine h2.congr_fun fun m => ?_
  have hd : ((d : ℕ) : ℂ) ≠ 0 := by exact_mod_cast d.ne_zero
  have hm : ((m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast m.ne_zero
  simp only [term, Function.comp_apply, pow_mul]
  field_simp

/-- Summed over the prime walks that go into `n` steps: the walks of length `n`. -/
theorem length_sum (z : ℂ) (n : ℕ+) :
    HasSum (fun x : Nat.divisorsAntidiagonal n => term B z (sigmaAntidiagonalEquivProd ⟨n, x⟩)) (z ^ (n : ℕ) * (cx B ^ (n : ℕ)).trace / ((n : ℕ) : ℂ)) := by
  have h := hasSum_fintype fun x : Nat.divisorsAntidiagonal n => term B z (sigmaAntidiagonalEquivProd ⟨n, x⟩)
  have e : ∑ x : Nat.divisorsAntidiagonal n, term B z (sigmaAntidiagonalEquivProd ⟨n, x⟩) = z ^ (n : ℕ) * (cx B ^ (n : ℕ)).trace / ((n : ℕ) : ℂ) := by
    have e1 : ∀ x : Nat.divisorsAntidiagonal n, term B z (sigmaAntidiagonalEquivProd ⟨n, x⟩) = (fun y : ℕ × ℕ => ((orbitWeight B y.1 : ℤ) : ℂ) * (z ^ (n : ℕ) / ((n : ℕ) : ℂ))) x.1 := by
      rintro ⟨⟨a, b⟩, hx⟩
      have hab : a * b = n := (Nat.mem_divisorsAntidiagonal.1 hx).1
      show ((orbitWeight B a : ℤ) : ℂ) * z ^ (a * b) / ((a : ℂ) * (b : ℂ)) = _
      rw [← Nat.cast_mul, hab, mul_div_assoc]
    rw [sum_congr rfl fun x _ => e1 x, sum_coe_sort (Nat.divisorsAntidiagonal n) fun y : ℕ × ℕ => ((orbitWeight B y.1 : ℤ) : ℂ) * (z ^ (n : ℕ) / ((n : ℕ) : ℂ)),
      Nat.sum_divisorsAntidiagonal (fun a _ => ((orbitWeight B a : ℤ) : ℂ) * (z ^ (n : ℕ) / ((n : ℕ) : ℂ))), ← sum_mul, ← Int.cast_sum, walks_are_orbit_sums B n n.pos, walks_cx]
    ring
  rwa [e] at h

/-- **The determinant is the product over the walks that are no repetition**, for every matrix of whole numbers and `|z| ‖B‖ < 1`. -/
theorem walk_product {z : ℂ} (hz : ‖z‖ * ‖cx B‖ < 1) :
    HasProd (fun d : ℕ+ => (1 - z ^ (d : ℕ)) ^ (((orbitWeight B d : ℤ) : ℂ) / ((d : ℕ) : ℂ))) (1 - z • cx B).det := by
  by_cases h0 : B = 0
  · subst h0
    have hw : ∀ d : ℕ+, orbitWeight (0 : Matrix (Fin k) (Fin k) ℤ) d = 0 := by
      intro d
      refine sum_eq_zero fun x hx => ?_
      obtain ⟨hx1, hx2⟩ := Nat.mem_divisorsAntidiagonal.1 hx
      have h2 : x.2 ≠ 0 := fun h0 => hx2 (by rw [← hx1, h0, mul_zero])
      simp [walks, zero_pow h2]
    have e : (1 - z • cx (0 : Matrix (Fin k) (Fin k) ℤ)).det = 1 := by simp [cx]
    rw [e]
    exact hasProd_one.congr_fun fun d => by simp [hw d]
  · have h1 : 1 ≤ ‖cx B‖ := by
      obtain ⟨i, j, hij⟩ : ∃ i j, B i j ≠ 0 := by
        by_contra h; push Not at h; exact h0 (Matrix.ext h)
      refine le_trans ?_ (entry_le (cx B) i j)
      simp only [cx, Matrix.map_apply, Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hij
    have hr : ‖z‖ < 1 := lt_of_le_of_lt (le_mul_of_one_le_right (norm_nonneg z) h1) hz
    have hs := (term_summable B h1 hz).hasSum
    have a1 := hs.prod_fiberwise fun d => round_sum B hr d
    have a2 := ((sigmaAntidiagonalEquivProd.hasSum_iff (f := term B z)).2 hs).sigma fun n => length_sum B z n
    have a3 := (Equiv.hasSum_iff Equiv.pnatEquivNat.symm).2 a2
    have hdet : (1 - z • cx B).det = Complex.exp (-∑' c, term B z c) := by
      rw [RH.GravityLaw.ClassicalLimit.det_one_sub_eq_exp _ hz, ← a3.tsum_eq]
      congr 2
      refine tsum_congr fun n => ?_
      simp [Equiv.pnatEquivNat]
    rw [hdet]
    refine a1.neg.cexp.congr_fun fun d => ?_
    have hne : (1 : ℂ) - z ^ (d : ℕ) ≠ 0 := by
      intro h
      have : ‖z ^ (d : ℕ)‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
      rw [norm_pow] at this
      exact (pow_lt_one₀ (norm_nonneg z) hr d.pos.ne').ne this
    rw [Function.comp_apply, neg_neg, Complex.cpow_def_of_ne_zero hne]

/-- **The product over the prime walks**: with `π_d` prime closed walks of length `d`, `N_d = d π_d`, it is `∏_d (1 − z^d)^{π_d} = det(1 − zB)`. -/
theorem prime_walk_product {pr : ℕ → ℕ} (hpr : ∀ d : ℕ, 0 < d → orbitWeight B d = d * pr d) {z : ℂ} (hz : ‖z‖ * ‖cx B‖ < 1) :
    HasProd (fun d : ℕ+ => (1 - z ^ (d : ℕ)) ^ pr d) (1 - z • cx B).det := by
  refine (walk_product B hz).congr_fun fun d => ?_
  have hd : ((d : ℕ) : ℂ) ≠ 0 := by exact_mod_cast d.ne_zero
  rw [hpr d d.pos]
  push_cast
  rw [mul_div_cancel_left₀ _ hd, Complex.cpow_natCast]

/-! ## The network at 167 -/

/-- The size of a matrix is at most the greatest sum of a row. -/
theorem norm_le_rows {q : ℕ} (h : ∀ i, ∑ j, |B i j| ≤ q) : ‖cx B‖ ≤ q := by
  rw [Matrix.linfty_opNorm_def, ← NNReal.coe_natCast, NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ => ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_natCast]
  have e : ∀ j, ((‖cx B i j‖₊ : NNReal) : ℝ) = ((|B i j| : ℤ) : ℝ) := fun j => by
    rw [coe_nnnorm]; simp [cx, Complex.norm_intCast]
  rw [sum_congr rfl fun j _ => e j, ← Int.cast_sum]
  exact_mod_cast h i

/-- **The network at 167**, three ways out of each place: for `|z| < ⅓` its determinant is the product over its prime walks. -/
theorem network_product {z : ℂ} (hz : ‖z‖ < 1 / 3) :
    HasProd (fun d : ℕ+ => (1 - z ^ (d : ℕ)) ^ (((orbitWeight B167 d : ℤ) : ℂ) / ((d : ℕ) : ℂ))) (1 - z • cx B167).det := by
  refine walk_product B167 ?_
  have h3 : ‖cx B167‖ ≤ ((3 : ℕ) : ℝ) := norm_le_rows B167 (by decide +kernel)
  push_cast at h3
  nlinarith [norm_nonneg z]

end RH.NightLight.PrimeWalks

#print axioms RH.NightLight.PrimeWalks.weight_bound
#print axioms RH.NightLight.PrimeWalks.walk_product
#print axioms RH.NightLight.PrimeWalks.prime_walk_product
#print axioms RH.NightLight.PrimeWalks.network_product
