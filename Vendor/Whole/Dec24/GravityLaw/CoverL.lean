import Vendor.Whole.Dec24.GravityLaw.CoverAll
import Vendor.Whole.Dec22.HartnollAdelic.WaveLOne
import Vendor.Nov03.FoldOrbits

/-!
# The sum over the covers of every degree is the `L`-function

`coverAll n F z` (`CoverAll.lean`) is the sum of `F` over the shapes of all covers of degree `n` of the symmetry torus. A cover of
degree `n` weighs `coverWeight u n = n^(−u)/√n`.

* **`wave_coverAll`**: for an odd Hecke wave `ψ` and any `b` with Hecke's recursion (`RH.BilliardBound.HeckeRec`) and
  `b(p) = λ_p/√p`: `coverAll n ψ z = √n · b(n) · ψ z` for every `n ≥ 1`. The sum of the wave over the covers of degree `n` is the
  wave times its `n`-th Dirichlet coefficient.
* `wave_coverAll_mul`: for coprime `m`, `n`: `coverAll (m n) ψ z · ψ z = coverAll m ψ z · coverAll n ψ z`.
* **`wave_cover_sum`**: with the `b` of `RH.BilliardBound.HeckeWave.euler_one` (the wave's Hecke-normalised Fourier coefficients),
  for `Re u > 1`: `Σ_n coverAll n ψ z · coverWeight u n = ψ z · Σ_n b(n) n^(−u)`, and `Σ_n b(n) n^(−u)` is the product over the
  primes of `(1 − b(p) p^(−u) + p^(−2u))⁻¹`. The sum of the wave over all covers of the torus is the wave times its `L`-function.
* `cover_local`: the covers of degree `pᵏ`, `k ≥ 0`, sum to the wave times the factor at `p` (`cover_euler_wave`).
* **`cover_product`**: where `ψ z ≠ 0`, the sum over the covers of every degree, divided by `ψ z`, is the product over the primes
  of the sums over the covers of `p`-power degree, each divided by `ψ z`.
* `cover_count_all`: for the constant, `coverAll n 1 z = σ₁(n)`, the number of covers of degree `n`.
* **`vacuum_cover_sum`**: for `Re w > 2`, `Σ_n σ₁(n) n^(−w) = ζ(w) ζ(w − 1)` read on the covers
  (`RH.FoldOrbits.eis_dirichlet_vendored`): the sum over all covers of the torus of the constant is `ζ(w) ζ(w − 1)`.

On the proof path: it puts the wave's `L`-function, its Euler product and the covers of the symmetry torus in one identity; the
poles of each factor are the horizons of the wave's hole (`euler_pole_iff_horizon`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.HoleLattice

open Finset RH.BilliardBound

/-! ## 1. The wave on the covers of degree `n` -/

theorem coverOp_congr_mul {G H : ℂ → ℂ} {c : ℂ} (hG : ∀ w : ℂ, 0 < w.im → G w = c * H w) {p : ℕ} (hp : 0 < p) {z : ℂ}
    (hz : 0 < z.im) : coverOp p G z = c * coverOp p H z := by
  unfold coverOp
  rw [hG _ (im_nat_mul hz hp), Finset.sum_congr rfl fun j _ => hG _ (im_div_nat (im_add_nat hz j) hp), ← Finset.mul_sum]
  ring

theorem sqrt_mul_cast (a b : ℕ) :
    ((√((a * b : ℕ) : ℝ) : ℝ) : ℂ) = ((√(a : ℝ) : ℝ) : ℂ) * ((√(b : ℝ) : ℝ) : ℂ) := by
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a), Complex.ofReal_mul]

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- **The wave on the covers of degree `n`.** For an odd Hecke wave and `b` with Hecke's recursion and `b(p) = λ_p/√p`:
`coverAll n ψ z = √n · b(n) · ψ z`. -/
theorem wave_coverAll (h : HeckeWave ψ s lam) {b : ℕ → ℂ} (hb : HeckeRec b)
    (hbp : ∀ p : ℕ, p.Prime → b p = lam p / ((√(p : ℝ) : ℝ) : ℂ)) :
    ∀ n : ℕ, 0 < n → ∀ z : ℂ, 0 < z.im → coverAll n ψ z = ((√(n : ℝ) : ℝ) : ℂ) * b n * ψ z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn z hz
    obtain rfl | h1 : n = 1 ∨ 1 < n := by omega
    · rw [coverAll_one, hb.one]
      simp
    · obtain ⟨p, hp, m, rfl⟩ : ∃ p : ℕ, p.Prime ∧ ∃ m : ℕ, n = p * m :=
        ⟨n.minFac, Nat.minFac_prime h1.ne', Nat.minFac_dvd n⟩
      have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      have hmn : m < p * m := lt_mul_of_one_lt_left hm0 hp.one_lt
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hspc : ((√(p : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hp0).ne'
      have hss : ((√(p : ℝ) : ℝ) : ℂ) * ((√(p : ℝ) : ℝ) : ℂ) = (p : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hp0.le]
        simp
      have hlam : lam p = ((√(p : ℝ) : ℝ) : ℂ) * b p := by
        rw [hbp p hp]
        field_simp
      have hrec := coverOp_coverAll (wave_per h) hp hm0 hz
      have hop : coverOp p (coverAll m ψ) z = ((√(m : ℝ) : ℝ) : ℂ) * b m * coverOp p ψ z :=
        coverOp_congr_mul (fun w hw => ih m hmn hm0 w hw) hp.pos hz
      have hw := wave_coverOp h hp hz
      have hH := hb.hecke p hp m hm0
      rw [sqrt_mul_cast]
      by_cases hpm : p ∣ m
      · rw [if_pos hpm] at hrec hH
        have hq0 : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm0 hpm) hp.pos
        have hqn : m / p < p * m := lt_of_le_of_lt (Nat.div_le_self m p) hmn
        have ih2 := ih (m / p) hqn hq0 z hz
        have hsq2 : ((√(m : ℝ) : ℝ) : ℂ) = ((√(p : ℝ) : ℝ) : ℂ) * ((√((m / p : ℕ) : ℝ) : ℝ) : ℂ) := by
          rw [← sqrt_mul_cast, Nat.mul_div_cancel' hpm]
        rw [hop, hw, ih2, hlam] at hrec
        generalize ((√((m / p : ℕ) : ℝ) : ℝ) : ℂ) = sq at hrec hsq2 ⊢
        generalize ((√(m : ℝ) : ℝ) : ℂ) = sm at hrec hsq2 ⊢
        generalize ((√(p : ℝ) : ℝ) : ℂ) = sp at hrec hsq2 hss ⊢
        linear_combination -hrec + (sp * sm * ψ z) * hH + (b (m / p) * ψ z * sp) * hsq2 + (b (m / p) * ψ z * sq) * hss
      · rw [if_neg hpm, add_zero] at hrec hH
        rw [hop, hw, hlam] at hrec
        linear_combination -hrec + (((√(p : ℝ) : ℝ) : ℂ) * ((√(m : ℝ) : ℝ) : ℂ) * ψ z) * hH

/-- For coprime `m`, `n`: `coverAll (m n) ψ z · ψ z = coverAll m ψ z · coverAll n ψ z`. -/
theorem wave_coverAll_mul (h : HeckeWave ψ s lam) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : Nat.Coprime m n) {z : ℂ}
    (hz : 0 < z.im) : coverAll (m * n) ψ z * ψ z = coverAll m ψ z * coverAll n ψ z := by
  obtain ⟨C₁, b, -, hHR, -, -, hbp, -⟩ := h.euler_one
  have hall := wave_coverAll h hHR hbp
  rw [hall (m * n) (Nat.mul_pos hm hn) z hz, hall m hm z hz, hall n hn z hz, hHR.mul m n hmn, sqrt_mul_cast]
  ring

/-! ## 2. The sum over the covers of every degree -/

/-- The weight of a cover of degree `n`: `n^(−u)/√n`. -/
def coverWeight (u : ℂ) (n : ℕ) : ℂ := (n : ℂ) ^ (-u) / ((√(n : ℝ) : ℝ) : ℂ)

theorem coverWeight_pow (u : ℂ) (p k : ℕ) :
    coverWeight u (p ^ k) = ((p : ℂ) ^ (-u) / ((√(p : ℝ) : ℝ) : ℂ)) ^ k := by
  unfold coverWeight
  have h1 : (((p ^ k : ℕ) : ℂ)) ^ (-u) = ((p : ℂ) ^ (-u)) ^ k := by
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have h2 : √(((p ^ k : ℕ) : ℝ)) = √(p : ℝ) ^ k := by
    rw [Nat.cast_pow]
    exact (Real.sqrt_eq_iff_mul_self_eq (pow_nonneg hp0 k) (pow_nonneg (Real.sqrt_nonneg _) k)).2
      (by rw [← mul_pow, Real.mul_self_sqrt hp0])
  rw [h1, h2, Complex.ofReal_pow, div_pow]

/-- **The sum of the wave over all covers of the torus is the wave times its `L`-function.** With the `b` of
`HeckeWave.euler_one`: `coverAll n ψ z = √n b(n) ψ z`; for `Re u > 1` the product over the primes of
`(1 − b(p) p^(−u) + p^(−2u))⁻¹` is `Σ b(n) n^(−u)`, and `Σ_n coverAll n ψ z · n^(−u)/√n = ψ z · Σ b(n) n^(−u)`. -/
theorem wave_cover_sum (h : HeckeWave ψ s lam) :
    ∃ b : ℕ → ℂ, HeckeRec b ∧ b 0 = 0 ∧ (∀ p : ℕ, p.Prime → b p = lam p / ((√(p : ℝ) : ℝ) : ℂ)) ∧
      (∀ n : ℕ, 0 < n → ∀ z : ℂ, 0 < z.im → coverAll n ψ z = ((√(n : ℝ) : ℝ) : ℂ) * b n * ψ z) ∧
      (∀ u : ℂ, 1 < u.re →
        HasProd (fun p : Nat.Primes => (1 - b p * (p : ℂ) ^ (-u) + ((p : ℂ) ^ (-u)) ^ 2)⁻¹)
          (∑' n : ℕ, b n * (n : ℂ) ^ (-u))) ∧
      ∀ u : ℂ, 1 < u.re → ∀ z : ℂ, 0 < z.im →
        HasSum (fun n : ℕ => coverAll n ψ z * coverWeight u n) (ψ z * ∑' n : ℕ, b n * (n : ℂ) ^ (-u)) := by
  obtain ⟨C₁, b, -, hHR, hb0, -, hbp, hsum, hprod, -⟩ := h.euler_one
  have hall := wave_coverAll h hHR hbp
  refine ⟨b, hHR, hb0, hbp, hall, hprod, fun u hu z hz => ?_⟩
  have hS : Summable fun n : ℕ => b n * (n : ℂ) ^ (-u) := by
    refine Summable.of_norm ?_
    refine (hsum u hu).congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hb0]
    · rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re]
  have h1 := hS.hasSum.mul_left (ψ z)
  convert h1 using 1
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [coverAll, hb0]
  · have hn0 : ((√(n : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hn : (0 : ℝ) < n)).ne'
    rw [hall n hn z hz]
    unfold coverWeight
    field_simp

/-- The covers of degree `pᵏ`, `k ≥ 0`, sum to the wave times the factor at `p`. -/
theorem cover_local (h : HeckeWave ψ s lam) {p : ℕ} (hp : p.Prime) {u : ℂ} (hu : 1 < u.re) {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun k : ℕ => coverAll (p ^ k) ψ z * coverWeight u (p ^ k))
      (ψ z * (1 - lam p / ((√(p : ℝ) : ℝ) : ℂ) * (p : ℂ) ^ (-u) + ((p : ℂ) ^ (-u)) ^ 2)⁻¹) := by
  have h1 := cover_euler_wave h hp hu hz
  convert h1 using 1
  funext k
  rw [coverAll_prime_pow (wave_per h) hp k z hz, coverWeight_pow]

/-- **The sum over the covers of every degree is the product over the primes of the sums over the covers of `p`-power degree**,
each divided by the value of the wave, where that value is not zero. -/
theorem cover_product (h : HeckeWave ψ s lam) {u : ℂ} (hu : 1 < u.re) {z : ℂ} (hz : 0 < z.im) (hψ : ψ z ≠ 0) :
    HasProd (fun p : Nat.Primes => (∑' k : ℕ, coverAll ((p : ℕ) ^ k) ψ z * coverWeight u ((p : ℕ) ^ k)) / ψ z)
      ((∑' n : ℕ, coverAll n ψ z * coverWeight u n) / ψ z) := by
  obtain ⟨b, -, -, hbp, -, hprod, hsumall⟩ := wave_cover_sum h
  have e1 : (fun p : Nat.Primes => (∑' k : ℕ, coverAll ((p : ℕ) ^ k) ψ z * coverWeight u ((p : ℕ) ^ k)) / ψ z) =
      fun p : Nat.Primes => (1 - b p * (p : ℂ) ^ (-u) + ((p : ℂ) ^ (-u)) ^ 2)⁻¹ := by
    funext p
    rw [(cover_local h p.2 hu hz).tsum_eq, hbp p p.2, mul_div_cancel_left₀ _ hψ]
  rw [e1, (hsumall u hu z hz).tsum_eq, mul_div_cancel_left₀ _ hψ]
  exact hprod u hu

/-! ## 3. The constant: the number of covers -/

/-- The number of covers of degree `n` is `σ₁(n)`. -/
theorem cover_count_all (n : ℕ) (z : ℂ) :
    coverAll n (fun _ => 1) z = ((ArithmeticFunction.sigma 1 n : ℕ) : ℂ) := by
  unfold coverAll blk
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [ArithmeticFunction.sigma_one_apply]
  push_cast
  exact Nat.sum_divisorsAntidiagonal' (fun _ d => (d : ℂ))

/-- **The sum over all covers of the torus of the constant is `ζ(w) ζ(w − 1)`**, a cover of degree `n` weighing `n^(−w)`,
for `Re w > 2`. -/
theorem vacuum_cover_sum {w : ℂ} (hw : 2 < w.re) (z : ℂ) :
    LSeries (fun n : ℕ => coverAll n (fun _ => 1) z) w = riemannZeta w * riemannZeta (w - 1) := by
  have h := RH.FoldOrbits.eis_dirichlet_vendored 1 (w := w) (by push_cast; linarith)
  have e : (fun n : ℕ => coverAll n (fun _ => 1) z) = fun n : ℕ => ((ArithmeticFunction.sigma 1 n : ℕ) : ℂ) :=
    funext fun n => cover_count_all n z
  rw [e, h]
  simp

end RH.GravityLaw.HoleLattice
