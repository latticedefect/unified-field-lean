import Vendor.Whole.Dec22.HartnollAdelic.WaveLOne
import Vendor.Whole.Dec22.HartnollAdelic.SymPowerDoor
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# The zero-free half planes of an odd Hecke wave's completed `L`-function

`Λ(w) = mellin (gx ψ) w`. On `Re w > 3/2` it is `4πi C₁ (2π)^{−(w+½)} M(w + ½) L(w − ½)` (`HeckeWave.euler_one`), with
`M(z) = 2^{z−1}Γ((z+ν)/2)Γ((z−ν)/2)` and `L(u) = ∑ b(n) n^{−u} = ∏_p (1 − b(p)p^{−u} + p^{−2u})⁻¹` absolutely convergent on
`Re u > 1`.

* `euler_factor_ne_zero`: every Euler factor `1 − b(p)p^{−u} + p^{−2u}` is nonzero on `Re u > 1`: it is
  `(1 − αp^{−u})(1 − βp^{−u})` with Satake parameters `|α|, |β| ≤ √p` (`symTrivial_one`, from Hecke's `|λ_p| ≤ p + 1`).
* `L_ne_zero`: `L(u) ≠ 0` on `Re u > 1` (an absolutely convergent product of nonzero factors,
  `tprod_one_add_ne_zero_of_summable`).
* `lambda_ne_zero_right`, `lambda_ne_zero_left`: `Λ(w) ≠ 0` for `Re w > 3/2` and, by `Λ(w) = −Λ(2 − w)`, for `Re w < ½`.
* `zeros_in_strip`: every zero of `Λ` has `½ ≤ Re w ≤ 3/2`.
* `zeros_on_line_of_edge`: `WaveZerosOnLine`'s open strip together with no zero on `Re w = 3/2` puts every zero of `Λ` on
  `Re w = 1`.
-/

set_option autoImplicit false

namespace RH.GravityLaw.WaveRamanujan

open RH.BilliardBound Complex Filter

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- `√p · p^{−σ} < 1` for a prime `p` and `σ > 1`. -/
theorem sqrt_mul_rpow_neg_lt_one {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 1 < σ) :
    √(p : ℝ) * (p : ℝ) ^ (-σ) < 1 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hs : √(p : ℝ) ≤ p := Real.sqrt_le_left (by linarith) |>.mpr (by nlinarith)
  have hlt : (p : ℝ) < (p : ℝ) ^ σ := by
    have := Real.rpow_lt_rpow_of_exponent_lt (by linarith : (1 : ℝ) < p) hσ
    rwa [Real.rpow_one] at this
  have hpos : 0 < (p : ℝ) ^ σ := Real.rpow_pos_of_pos hp0 σ
  rw [Real.rpow_neg hp0.le, ← div_eq_mul_inv, div_lt_one hpos]
  linarith

/-- **The Euler factors of an odd Hecke wave do not vanish on `Re u > 1`**: with `b(p) = λ_p/√p`,
`1 − b(p)p^{−u} + p^{−2u} = (1 − αp^{−u})(1 − βp^{−u})` with `|α|, |β| ≤ √p`. On the path: the Euler product of the
wave's `L` has no zero factor, the first input of `L_ne_zero`. -/
theorem euler_factor_ne_zero (h : HeckeWave ψ s lam) {b : ℕ → ℂ}
    (hbp : ∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) {p : ℕ} (hp : p.Prime) {u : ℂ} (hu : 1 < u.re) :
    1 - b p * (p : ℂ) ^ (-u) + ((p : ℂ) ^ (-u)) ^ 2 ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨α, β, hs, hm⟩ := exists_satake ((lam p).re / √(p : ℝ))
  have hlr : lam p = ((lam p).re : ℂ) := Complex.ext rfl (by simp [h.lam_real hp])
  have hb : b p = ((((lam p).re / √(p : ℝ) : ℝ)) : ℂ) := by
    rw [hbp p hp, Complex.ofReal_div, ← hlr]
  have habs : |(lam p).re| ≤ p + 1 := (Complex.abs_re_le_norm _).trans (h.lam_le hp)
  have hT := symTrivial_one p hs hm habs
  have hα : ‖α‖ ≤ √(p : ℝ) := by simpa using hT 0 (Nat.zero_le _)
  have hβ : ‖β‖ ≤ √(p : ℝ) := by simpa using hT 1 le_rfl
  set q : ℂ := (p : ℂ) ^ (-u) with hqdef
  have hq : ‖q‖ = (p : ℝ) ^ (-u.re) := by
    rw [hqdef, Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
  have hkey := sqrt_mul_rpow_neg_lt_one hp hu
  have e : 1 - b p * q + q ^ 2 = (1 - α * q) * (1 - β * q) := by
    linear_combination q * hs - q * hb - q ^ 2 * hm
  rw [e]
  have hq0 : 0 ≤ ‖q‖ := norm_nonneg _
  refine mul_ne_zero ?_ ?_ <;> intro h0
  · have h1 : α * q = 1 := by linear_combination -h0
    have := congrArg norm h1
    rw [norm_mul, norm_one, hq] at this
    have : ‖α‖ * (p : ℝ) ^ (-u.re) ≤ √(p : ℝ) * (p : ℝ) ^ (-u.re) :=
      mul_le_mul_of_nonneg_right hα (by rw [← hq]; exact hq0)
    linarith
  · have h1 : β * q = 1 := by linear_combination -h0
    have := congrArg norm h1
    rw [norm_mul, norm_one, hq] at this
    have : ‖β‖ * (p : ℝ) ^ (-u.re) ≤ √(p : ℝ) * (p : ℝ) ^ (-u.re) :=
      mul_le_mul_of_nonneg_right hβ (by rw [← hq]; exact hq0)
    linarith

/-- **The wave's `L` does not vanish on `Re u > 1`**: `∑ b(n) n^{−u} = ∏_p (1 − b(p)p^{−u} + p^{−2u})⁻¹` is an absolutely
convergent product of nonzero factors. On the path: the zero-free half plane of `L`, the right edge of the critical strip
of `WaveZerosOnLine`. -/
theorem L_ne_zero (h : HeckeWave ψ s lam) {b : ℕ → ℂ}
    (hbp : ∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ))
    (hsum : ∀ w : ℂ, 1 < w.re → Summable fun n : ℕ => ‖b n‖ * (n : ℝ) ^ (-w.re))
    (hprod : ∀ w : ℂ, 1 < w.re →
      HasProd (fun p : Nat.Primes => (1 - b p * (p : ℂ) ^ (-w) + ((p : ℂ) ^ (-w)) ^ 2)⁻¹)
        (∑' n : ℕ, b n * (n : ℂ) ^ (-w)))
    {u : ℂ} (hu : 1 < u.re) : ∑' n : ℕ, b n * (n : ℂ) ^ (-u) ≠ 0 := by
  set f : Nat.Primes → ℂ := fun p => (1 - b p * (p : ℂ) ^ (-u) + ((p : ℂ) ^ (-u)) ^ 2)⁻¹ with hf
  set X : Nat.Primes → ℂ := fun p => b p * (p : ℂ) ^ (-u) - ((p : ℂ) ^ (-u)) ^ 2 with hX
  have hfX : ∀ p, f p = (1 - X p)⁻¹ := fun p => by
    simp only [hf, hX]
    congr 1
    ring
  have hf0 : ∀ p : Nat.Primes, f p ≠ 0 := fun p => inv_ne_zero (euler_factor_ne_zero h hbp p.2 hu)
  have hX1 : ∀ p : Nat.Primes, 1 - X p ≠ 0 := fun p h0 => hf0 p (by rw [hfX, h0, inv_zero])
  -- `‖X p‖ ≤ ‖b p‖ p^{−σ} + p^{−σ}`, summable over the primes
  have hqn : ∀ p : Nat.Primes, ‖((p : ℕ) : ℂ) ^ (-u)‖ = ((p : ℕ) : ℝ) ^ (-u.re) := fun p => by
    rw [Complex.norm_natCast_cpow_of_pos p.2.pos, Complex.neg_re]
  have hqle : ∀ p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-u.re) ≤ 1 := fun p =>
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast p.2.one_lt.le) (by linarith)
  have hXle : ∀ p : Nat.Primes, ‖X p‖ ≤ ‖b p‖ * ((p : ℕ) : ℝ) ^ (-u.re) + ((p : ℕ) : ℝ) ^ (-u.re) := by
    intro p
    have h0 : 0 ≤ ((p : ℕ) : ℝ) ^ (-u.re) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc ‖X p‖ ≤ ‖b p * ((p : ℕ) : ℂ) ^ (-u)‖ + ‖(((p : ℕ) : ℂ) ^ (-u)) ^ 2‖ := norm_sub_le _ _
      _ = ‖b p‖ * ((p : ℕ) : ℝ) ^ (-u.re) + (((p : ℕ) : ℝ) ^ (-u.re)) ^ 2 := by
          rw [norm_mul, norm_pow, hqn]
      _ ≤ _ := by
          have : (((p : ℕ) : ℝ) ^ (-u.re)) ^ 2 ≤ ((p : ℕ) : ℝ) ^ (-u.re) := by
            nlinarith [hqle p]
          linarith
  have hS1 : Summable fun p : Nat.Primes => ‖b p‖ * ((p : ℕ) : ℝ) ^ (-u.re) :=
    (hsum u hu).comp_injective Subtype.val_injective
  have hS2 : Summable fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-u.re) :=
    (Real.summable_nat_rpow.2 (by linarith)).comp_injective Subtype.val_injective
  have hsX : Summable fun p : Nat.Primes => ‖X p‖ :=
    (hS1.add hS2).of_nonneg_of_le (fun _ => norm_nonneg _) hXle
  -- eventually `‖X p‖ < ½`, and there `‖f p − 1‖ ≤ 2‖X p‖`
  have hev : ∀ᶠ p in cofinite, ‖X p‖ < 1 / 2 :=
    hsX.tendsto_cofinite_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hsg : Summable fun p : Nat.Primes => ‖f p - 1‖ := by
    refine Summable.of_norm_bounded_eventually (g := fun p => 2 * ‖X p‖) (hsX.mul_left 2) ?_
    filter_upwards [hev] with p hp
    rw [norm_norm]
    have hlow : 1 / 2 ≤ ‖1 - X p‖ := by
      have := norm_sub_norm_le (1 : ℂ) (X p)
      rw [norm_one] at this
      linarith
    have e : f p - 1 = X p / (1 - X p) := by
      rw [hfX]
      field_simp [hX1 p]
      ring
    rw [e, norm_div, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (X p)]
  have hne : ∏' p : Nat.Primes, (1 + (f p - 1)) ≠ 0 :=
    tprod_one_add_ne_zero_of_summable (fun p => by rw [add_sub_cancel]; exact hf0 p) hsg
  simp only [add_sub_cancel] at hne
  rwa [(hprod u hu).tprod_eq] at hne

/-- **No zero of `Λ` right of `Re w = 3/2`**: for every odd Hecke wave, `Λ(w) ≠ 0` when `Re w > 3/2`. On the path: the
right boundary of the strip in which `WaveZerosOnLine` places the zeros. -/
theorem lambda_ne_zero_right (h : HeckeWave ψ s lam) {w : ℂ} (hw : 3 / 2 < w.re) : mellin (gx ψ) w ≠ 0 := by
  obtain ⟨C₁, b, hC1, -, -, -, hbp, hsum, hprod, hmel⟩ := h.euler_one
  rw [hmel w hw]
  have hνre : (s - 1 / 2).re = 0 := by simp [h.half]
  have hL := L_ne_zero h hbp hsum hprod (u := w - 1 / 2) (by simp; linarith)
  have hpi : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hc : ((2 * Real.pi : ℝ) : ℂ) ^ (-(w + 1 / 2)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    rintro ⟨h0, -⟩
    exact (Complex.ofReal_ne_zero.2 (by positivity : (2 * Real.pi : ℝ) ≠ 0)) h0
  have hM : besselMellin (s - 1 / 2) (w + 1 / 2) ≠ 0 := by
    unfold besselMellin
    refine mul_ne_zero (mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos ?_)) (Complex.Gamma_ne_zero_of_re_pos ?_)
    · rw [Ne, Complex.cpow_eq_zero_iff]
      rintro ⟨h0, -⟩
      exact two_ne_zero h0
    · simp only [Complex.div_ofNat_re, Complex.add_re] at hνre ⊢
      rw [hνre]
      norm_num
      linarith
    · simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.add_re] at hνre ⊢
      rw [hνre]
      norm_num
      linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hpi) I_ne_zero)
    hC1) hc) hM) hL

/-- **No zero of `Λ` left of `Re w = ½`**: `Λ(w) = −Λ(2 − w)` and `Re (2 − w) > 3/2`. -/
theorem lambda_ne_zero_left (h : HeckeWave ψ s lam) {w : ℂ} (hw : w.re < 1 / 2) : mellin (gx ψ) w ≠ 0 := by
  rw [h.fe w, neg_ne_zero]
  exact lambda_ne_zero_right h (by simp; linarith)

/-- **Every zero of an odd Hecke wave's `Λ` lies in the closed strip `½ ≤ Re w ≤ 3/2`.** On the path: with
`WaveZerosOnLine` (the open strip) and the two edges, the location of every zero of the wave's `L`-function. -/
theorem zeros_in_strip (h : HeckeWave ψ s lam) {w : ℂ} (h0 : mellin (gx ψ) w = 0) : 1 / 2 ≤ w.re ∧ w.re ≤ 3 / 2 :=
  ⟨not_lt.1 fun hw => lambda_ne_zero_left h hw h0, not_lt.1 fun hw => lambda_ne_zero_right h hw h0⟩

/-- **The open strip and the edge give every zero on the centre line**: if every zero in `½ < Re w < 3/2` has
`Re w = 1` and `Λ` has no zero on `Re w = 3/2`, then every zero of `Λ` has `Re w = 1` (the edge `Re w = ½` by
`Λ(w) = −Λ(2 − w)`). -/
theorem zeros_on_line_of_edge (h : HeckeWave ψ s lam)
    (hopen : ∀ w : ℂ, 1 / 2 < w.re → w.re < 3 / 2 → mellin (gx ψ) w = 0 → w.re = 1)
    (hedge : ∀ w : ℂ, w.re = 3 / 2 → mellin (gx ψ) w ≠ 0) :
    ∀ w : ℂ, mellin (gx ψ) w = 0 → w.re = 1 := by
  intro w h0
  obtain ⟨h1, h2⟩ := zeros_in_strip h h0
  rcases h1.lt_or_eq with h1 | h1
  · rcases h2.lt_or_eq with h2 | h2
    · exact hopen w h1 h2 h0
    · exact absurd h0 (hedge w h2)
  · have h0' : mellin (gx ψ) (2 - w) = 0 := by rw [← neg_eq_zero, ← h.fe w]; exact h0
    exact absurd h0' (hedge (2 - w) (by simp; linarith))

end RH.GravityLaw.WaveRamanujan
