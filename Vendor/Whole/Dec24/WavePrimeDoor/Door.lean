import Vendor.Whole.Dec24.WavePrimeDoor.Satake
import Vendor.Whole.Dec24.WavePrimeDoor.Continuation
import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.ZeroFree
import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan.Zeros
import Vendor.Whole.Dec22.HartnollAdelic.WaveLOne

/-!
# The prime-sum door to the Riemann hypothesis for the odd Hecke waves

For an odd Hecke wave `ψ` with eigenvalues `λ_p` (`RH.BilliardBound.HeckeWave ψ s lam`) the completed `L`-function is
`Λ(w) = mellin (gx ψ) w`, and on `Re w > 3/2` it is `c(w) L(w − ½)` with `L(u) = ∑ b(n) n^{−u}`, `b(p) = λ_p/√p`
(`HeckeWave.euler_one`). The wave's von Mangoldt coefficients are `Λ_ψ = satakeVM b`: `(α_p^k + β_p^k) log p` at `p^k`.

* `WavePrimeSum lam`: for every `ε > 0`, `∑_{n ≤ x} Λ_ψ(n) = O(x^{½+ε})`.
* `lambda_ne_zero_of_primeSum`: under it, `Λ(w) ≠ 0` for `Re w > 1`: the series `∑ Λ_ψ(n) n^{−u}` continues to `Re u > ½`
  (`exists_continuation`), it is `−L′/L` on `Re u > 5` (`deriv_LSeries_eq`), so `L` has no zero on `Re u > ½`
  (`ne_zero_of_logDeriv`).
* `zeros_on_line_of_primeSum`: with `Λ(w) = −Λ(2 − w)`, every zero of `Λ` has `Re w = 1`.
* `waveZerosOnLine_of_primeSum`: `WaveZerosOnLine` from `WavePrimeSum` for every wave.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WavePrimeDoor

open RH.BilliardBound RH.GravityLaw.WaveRamanujan Filter

/-- **The prime-sum bound for a Hecke wave.** With `b(n) = λ_n/√n` (only its values at primes enter `satakeVM`): for every
`ε > 0`, `∑_{k=1}^{n} Λ_ψ(k) = O(n^{½+ε})`. On the proof path: the one input of `waveZerosOnLine_of_primeSum`. -/
def WavePrimeSum (lam : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, satakeVM (fun m => lam m / (√(m : ℝ) : ℂ)) k)
    =O[atTop] fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 + ε)

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

open Complex Real in
/-- The factor `4πi C₁ (2π)^{−(z+½)} M(z + ½)` of `HeckeWave.euler_one` at `z = u + ½` is holomorphic and nonzero on
`Re u > −1` when `Re (s − ½) = 0`. -/
theorem factor_diff_ne {s C₁ : ℂ} (hC1 : C₁ ≠ 0) (hν : (s - 1 / 2).re = 0) {u : ℂ} (hu : -1 < u.re) :
    DifferentiableAt ℂ (fun u : ℂ => 4 * π * I * C₁ * ((2 * π : ℝ) : ℂ) ^ (-(u + 1 / 2 + 1 / 2)) *
        besselMellin (s - 1 / 2) (u + 1 / 2 + 1 / 2)) u ∧
      4 * π * I * C₁ * ((2 * π : ℝ) : ℂ) ^ (-(u + 1 / 2 + 1 / 2)) *
        besselMellin (s - 1 / 2) (u + 1 / 2 + 1 / 2) ≠ 0 := by
  have h2pi : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  have hre1 : 0 < ((u + 1 / 2 + 1 / 2 + (s - 1 / 2)) / 2).re := by
    simp only [Complex.div_ofNat_re, Complex.add_re] at hν ⊢
    rw [hν]
    norm_num
    linarith
  have hre2 : 0 < ((u + 1 / 2 + 1 / 2 - (s - 1 / 2)) / 2).re := by
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.sub_re] at hν ⊢
    rw [hν]
    norm_num
    linarith
  have hnot : ∀ z : ℂ, 0 < z.re → ∀ m : ℕ, z ≠ -m := fun z hz m hm => by
    rw [hm] at hz
    simp only [Complex.neg_re, Complex.natCast_re] at hz
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  unfold besselMellin
  constructor
  · have hg1 : DifferentiableAt ℂ (fun u : ℂ => Complex.Gamma ((u + 1 / 2 + 1 / 2 + (s - 1 / 2)) / 2)) u :=
      (Complex.differentiableAt_Gamma _ (hnot _ hre1)).comp u (by fun_prop)
    have hg2 : DifferentiableAt ℂ (fun u : ℂ => Complex.Gamma ((u + 1 / 2 + 1 / 2 - (s - 1 / 2)) / 2)) u :=
      (Complex.differentiableAt_Gamma _ (hnot _ hre2)).comp u (by fun_prop)
    have hc1 : DifferentiableAt ℂ (fun u : ℂ => ((2 * π : ℝ) : ℂ) ^ (-(u + 1 / 2 + 1 / 2))) u :=
      (by fun_prop : DifferentiableAt ℂ (fun u : ℂ => -(u + 1 / 2 + 1 / 2)) u).const_cpow (Or.inl h2pi)
    have hc2 : DifferentiableAt ℂ (fun u : ℂ => (2 : ℂ) ^ (u + 1 / 2 + 1 / 2 - 1)) u :=
      (by fun_prop : DifferentiableAt ℂ (fun u : ℂ => u + 1 / 2 + 1 / 2 - 1) u).const_cpow (Or.inl two_ne_zero)
    exact ((differentiableAt_const _).mul hc1).mul ((hc2.mul hg1).mul hg2)
  · have hk : (4 : ℂ) * π * I * C₁ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
        Complex.I_ne_zero) hC1
    have hc1 : ((2 * π : ℝ) : ℂ) ^ (-(u + 1 / 2 + 1 / 2)) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      rintro ⟨h0, -⟩
      exact h2pi h0
    have hc2 : (2 : ℂ) ^ (u + 1 / 2 + 1 / 2 - 1) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      rintro ⟨h0, -⟩
      exact two_ne_zero h0
    exact mul_ne_zero (mul_ne_zero hk hc1) (mul_ne_zero (mul_ne_zero hc2 (Complex.Gamma_ne_zero_of_re_pos hre1))
      (Complex.Gamma_ne_zero_of_re_pos hre2))

open Complex Real in
/-- **No zero of `Λ` right of `Re w = 1`, from the prime-sum bound.** On the proof path: the half of `WaveZerosOnLine` that
the functional equation completes. -/
theorem lambda_ne_zero_of_primeSum (h : HeckeWave ψ s lam) (hP : WavePrimeSum lam) {w : ℂ} (hw : 1 < w.re) :
    mellin (gx ψ) w ≠ 0 := by
  obtain ⟨C₁, b, hC1, hHR, hb0, -, hbp, hsum, hprod, hmel⟩ := h.euler_one
  have hν : (s - 1 / 2).re = 0 := by simp [h.half]
  -- Hecke's trivial bound `‖b(p)‖ ≤ 2√p`
  have hb2 : ∀ p : ℕ, p.Prime → ‖b p‖ ≤ 2 * √(p : ℝ) := fun p hp => by
    have hl : ‖lam p‖ ≤ p + 1 := h.lam_le hp
    have hs : 0 < √(p : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hp.pos)
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [hbp p hp, norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le, div_le_iff₀ hs]
    nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) p)]
  -- `L̃(u) = Λ(u + ½)/c(u + ½)` continues `L` to `Re u > −1`
  set Lt : ℂ → ℂ := fun u => mellin (gx ψ) (u + 1 / 2) /
    (4 * π * I * C₁ * ((2 * π : ℝ) : ℂ) ^ (-(u + 1 / 2 + 1 / 2)) * besselMellin (s - 1 / 2) (u + 1 / 2 + 1 / 2))
    with hLt
  have hΛd := (wave_L_inputs h).1
  have hLtd : DifferentiableOn ℂ Lt {u : ℂ | -1 < u.re} := fun u hu => by
    obtain ⟨hd, hne⟩ := factor_diff_ne hC1 hν (u := u) hu
    exact (((hΛd (u + 1 / 2)).comp u (differentiableAt_id.add_const _)).div hd hne).differentiableWithinAt
  have hLtL : ∀ u : ℂ, 1 < u.re → Lt u = LSeries b u := fun u hu => by
    have hu' : 3 / 2 < (u + 1 / 2).re := by simp; linarith
    have hne := (factor_diff_ne hC1 hν (u := u) (by linarith)).2
    simp only [hLt]
    rw [hmel (u + 1 / 2) hu', mul_div_cancel_left₀ _ hne, show u + 1 / 2 - 1 / 2 = u by ring]
    simp only [LSeries, LSeries.term_def₀ hb0]
  -- the prime-sum bound continues `∑ Λ_ψ(n) n^{−u}` to `Re u > ½ + ε`
  set ε : ℝ := min ((w.re - 1) / 2) 1 with hεdef
  have hε : 0 < ε := lt_min (by linarith) one_pos
  have hε1 : ε ≤ (w.re - 1) / 2 := min_le_left _ _
  have hε2 : ε ≤ 1 := min_le_right _ _
  have hvm : satakeVM b = satakeVM (fun m => lam m / (√(m : ℝ) : ℂ)) := satakeVM_congr fun p hp => hbp p hp
  have hO := hP ε hε
  rw [← hvm] at hO
  obtain ⟨D, hDd, hDeq⟩ := exists_continuation (f := satakeVM b) (r := 1 / 2 + ε) (by linarith) hO
  -- `L̃′ = −D L̃` on `Re u > 5`
  have hrel : ∀ u : ℂ, 5 < u.re → deriv Lt u = -(D u * Lt u) := fun u hu => by
    have hev : Lt =ᶠ[nhds u] LSeries b := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℝ) < u.re by linarith)] with z hz
      exact hLtL z hz
    have hsumm : LSeriesSummable (satakeVM b) u :=
      LSeriesSummable_of_le_const_mul_rpow (x := 5) hu ⟨2, fun n _ => by
        rw [show (5 : ℝ) - 1 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact norm_satakeVM_le hb2 n⟩
    rw [hev.deriv_eq, deriv_LSeries_eq hHR hb0 hb2 hu, hDeq u (by linarith) hsumm, hLtL u (by linarith)]
  have hne : ∃ u : ℂ, 5 < u.re ∧ Lt u ≠ 0 := ⟨6, by norm_num, by
    rw [hLtL 6 (by norm_num)]
    have := L_ne_zero h hbp hsum hprod (u := 6) (by norm_num)
    simpa [LSeries, LSeries.term_def₀ hb0] using this⟩
  have hu0 : 1 / 2 + ε < (w - 1 / 2).re := by simp; linarith
  have hL0 := ne_zero_of_logDeriv (L := Lt) (D := D) (a := 1 / 2 + ε) (σ₀ := 5) (by linarith)
    (hLtd.mono fun u (hu : 1 / 2 + ε < u.re) => show -1 < u.re by linarith) hDd hrel hne (w - 1 / 2) hu0
  intro h0
  apply hL0
  simp only [hLt]
  rw [show w - 1 / 2 + 1 / 2 = w by ring, h0, zero_div]

/-- **Every zero of the wave's `Λ` is on `Re w = 1`, from the prime-sum bound.** -/
theorem zeros_on_line_of_primeSum (h : HeckeWave ψ s lam) (hP : WavePrimeSum lam) :
    ∀ w : ℂ, mellin (gx ψ) w = 0 → w.re = 1 := by
  intro w h0
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h0' : mellin (gx ψ) (2 - w) = 0 := by rw [← neg_eq_zero, ← h.fe w]; exact h0
    exact lambda_ne_zero_of_primeSum h hP (w := 2 - w) (by simp; linarith) h0'
  · exact lambda_ne_zero_of_primeSum h hP hgt h0

/-- **The prime-sum door.** `WaveZerosOnLine` from `WavePrimeSum` for every odd Hecke wave. On the proof path: the
Riemann hypothesis for the waves' `L`-functions, with its open input stated about primes. -/
theorem waveZerosOnLine_of_primeSum (hP : ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → WavePrimeSum lam) :
    WaveZerosOnLine :=
  fun ψ s lam h w _ _ h0 => zeros_on_line_of_primeSum h (hP ψ s lam h) w h0

end RH.WavePrimeDoor
