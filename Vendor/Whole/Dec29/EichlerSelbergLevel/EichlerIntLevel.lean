import Vendor.Whole.Dec29.EichlerSelbergLevel.SlashLevel
import Vendor.Whole.Dec29.EichlerSelbergLevel.TauHecke
import Vendor.Whole.Dec29.EichlerSelberg.EichlerInt

/-!
# The Eichler integral of `Δ` is a `T_n` eigenfunction at every `n`

`Δ̃(z) = K Σ τ(m) m⁻¹¹ e^{2πimz}` (`RH.EichlerSelberg.eichlerΔ`). For every `n ≥ 1` and `z ∈ ℍ`:

**`gsumN_eichlerΔ`**: `Σ_{ad = n} Σ_{0 ≤ b < d} d¹⁰ Δ̃((az + b)/d) = τ(n) Δ̃(z)`.

The `b`-sum keeps the terms `d ∣ m` (`sum_roots_pow_nat`), so the left side is `K Σ_N (Σ_{a ∣ (n, N)} (n/a)¹¹ c_{(n/a)(N/a)}) q^N`
with `c_m = τ(m)/m¹¹`; the inner sum is `N⁻¹¹ Σ_{a ∣ (n, N)} a¹¹ τ(nN/a²) = τ(n) c_N` by the Hecke relation `tau_hecke`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerSelbergLevel

open Complex RH.EichlerSelberg
open scoped Real

/-- `Σ_{j < d} (ζ_d^m)^j = d [d ∣ m]`, every `d ≥ 1`. -/
theorem sum_roots_pow_nat {d : ℕ} (hd : d ≠ 0) (m : ℕ) :
    ∑ j ∈ Finset.range d, (cexp (2 * π * I / d) ^ m) ^ j = if d ∣ m then (d : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp d hd
  set ζ := cexp (2 * π * I / d)
  split_ifs with h
  · have : ζ ^ m = 1 := (hζ.pow_eq_one_iff_dvd m).mpr h
    simp [this]
  · have hne : ζ ^ m ≠ 1 := fun h1 ↦ h ((hζ.pow_eq_one_iff_dvd m).mp h1)
    have hpow : (ζ ^ m) ^ d = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [geom_sum_eq hne, hpow, sub_self, zero_div]

/-- **The coefficient identity**: `Σ_{a ∣ n, a ∣ N} (n/a)¹¹ c_{(n/a)(N/a)} = τ(n) c_N`. -/
theorem cE_hecke_level {n : ℕ} (hn : 0 < n) (N : ℕ) :
    ∑ a ∈ n.divisors, (if a ∣ N then ((n / a : ℕ) : ℂ) ^ 11 * cE ((n / a) * (N / a)) else 0) = aΔ n * cE N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [cE, aΔ_zero]
  rw [← Finset.sum_filter]
  have hfilt : n.divisors.filter (fun a => a ∣ N) = (Nat.gcd n N).divisors := by
    ext a
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨han, -⟩, haN⟩
      exact ⟨Nat.dvd_gcd han haN, (Nat.gcd_pos_of_pos_left N hn).ne'⟩
    · rintro ⟨hag, -⟩
      exact ⟨⟨hag.trans (Nat.gcd_dvd_left n N), hn.ne'⟩, hag.trans (Nat.gcd_dvd_right n N)⟩
  rw [hfilt]
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hterm : ∀ a ∈ (Nat.gcd n N).divisors, ((n / a : ℕ) : ℂ) ^ 11 * cE ((n / a) * (N / a)) =
      ((a : ℂ) ^ 11 * aΔ (n * N / a ^ 2)) / (N : ℂ) ^ 11 := by
    intro a ha
    have hag := Nat.dvd_of_mem_divisors ha
    have han : a ∣ n := hag.trans (Nat.gcd_dvd_left n N)
    have haN : a ∣ N := hag.trans (Nat.gcd_dvd_right n N)
    have ha0 : 0 < a := Nat.pos_of_mem_divisors ha
    have hmul : (n / a) * (N / a) = n * N / a ^ 2 := by rw [sq, Nat.div_mul_div_comm han haN]
    have hNa : ((N / a : ℕ) : ℂ) * a = N := by exact_mod_cast Nat.div_mul_cancel haN
    have hna : ((n / a : ℕ) : ℂ) ≠ 0 := by
      have : 0 < n / a := Nat.div_pos (Nat.le_of_dvd hn han) ha0
      exact_mod_cast this.ne'
    have hNa0 : ((N / a : ℕ) : ℂ) ≠ 0 := by
      have : 0 < N / a := Nat.div_pos (Nat.le_of_dvd hN haN) ha0
      exact_mod_cast this.ne'
    unfold cE
    have hcast : ((n * N / a ^ 2 : ℕ) : ℂ) = ((n / a : ℕ) : ℂ) * ((N / a : ℕ) : ℂ) := by
      rw [← hmul]; push_cast; ring
    have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
    rw [hmul, hcast, ← hNa]
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hH := tau_hecke n N hn hN
  unfold cE
  simp only [aΔ] at *
  rw [← hH]
  ring

/-- **`T_n` in weight `−10` fixes the Eichler integral up to `τ(n)`**: `Δ̃|T^∞_n = τ(n) Δ̃` on `ℍ`, every `n ≥ 1`. -/
theorem gsumN_eichlerΔ {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : 0 < z.im) :
    GsumN 10 n eichlerΔ z = aΔ n * eichlerΔ z := by
  set q := cexp (2 * π * I * z) with hq
  -- one divisor `a`, `d = n / a`
  have hA : ∀ a ∈ n.divisors, HasSum (fun N : ℕ => if a ∣ N then ((n / a : ℕ) : ℂ) ^ 11 *
      cE ((n / a) * (N / a)) * q ^ N else 0)
      (((n / a : ℕ) : ℂ) ^ 10 * ∑ b ∈ Finset.range (n / a), eser (((a : ℂ) * z + b) / (n / a : ℕ))) := by
    intro a ha
    have ha0 : 0 < a := Nat.pos_of_mem_divisors ha
    have han : a ∣ n := Nat.dvd_of_mem_divisors ha
    set d := n / a with hd
    have hd0 : 0 < d := Nat.div_pos (Nat.le_of_dvd hn han) ha0
    have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
    set r := cexp (2 * π * I * (a * z) / d) with hr
    have hrd : r ^ d = q ^ a := by
      rw [hr, hq, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]; congr 1; field_simp
    have hzb : ∀ b : ℕ, 0 ≤ (((a : ℂ) * z + b) / d).im := fun b => by
      rw [show ((a : ℂ) * z + b) / d = ((d : ℝ)⁻¹ : ℝ) * (a * z + b) by push_cast; ring, Complex.im_ofReal_mul]
      simp only [Complex.add_im, Complex.natCast_im, add_zero, Complex.mul_im, Complex.natCast_re, zero_mul]
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) hz.le)
    have h0 := hasSum_sum (s := Finset.range d) fun b _ => hasSum_eser (hzb b)
    have hterm : ∀ m : ℕ, ∑ b ∈ Finset.range d, cE m * cexp (2 * π * I * (((a : ℂ) * z + b) / d)) ^ m =
        cE m * r ^ m * (if d ∣ m then (d : ℂ) else 0) := by
      intro m
      rw [← sum_roots_pow_nat hd0.ne' m, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have : cexp (2 * π * I * (((a : ℂ) * z + b) / d)) = r * cexp (2 * π * I / d) ^ b := by
        rw [hr, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; field_simp
      rw [this, mul_pow, ← pow_mul, ← pow_mul, mul_comm b m]
      ring
    have h1 := h0.congr_fun fun m => (hterm m).symm
    have hdinj : Function.Injective (fun k : ℕ => d * k) := fun x y h => Nat.eq_of_mul_eq_mul_left hd0 h
    rw [← hdinj.hasSum_iff (fun m hm => by
      rw [if_neg (fun hdm => hm (by obtain ⟨c, rfl⟩ := hdm; exact ⟨c, rfl⟩)), mul_zero])] at h1
    -- `k ↦ d¹¹ c_{dk} q^{ak}`
    have h2 : HasSum (fun k : ℕ => (d : ℂ) ^ 11 * cE (d * k) * q ^ (a * k))
        ((d : ℂ) ^ 10 * ∑ b ∈ Finset.range d, eser (((a : ℂ) * z + b) / d)) := by
      have := h1.mul_left ((d : ℂ) ^ 10)
      refine this.congr_fun fun k => ?_
      simp only [Function.comp_apply, dvd_mul_right, if_true, pow_mul, hrd]
      ring
    have hainj : Function.Injective (fun k : ℕ => a * k) := fun x y h => Nat.eq_of_mul_eq_mul_left ha0 h
    rw [← hainj.hasSum_iff (fun N hN => by
      rw [if_neg (fun haN => hN (by obtain ⟨c, rfl⟩ := haN; exact ⟨c, rfl⟩))])]
    refine h2.congr_fun fun k => ?_
    simp only [Function.comp_apply, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ ha0]
  have hS := hasSum_sum hA
  -- the coefficients
  have hcoef : ∀ N : ℕ, ∑ a ∈ n.divisors, (if a ∣ N then ((n / a : ℕ) : ℂ) ^ 11 * cE ((n / a) * (N / a)) * q ^ N
      else 0) = (aΔ n * cE N) * q ^ N := by
    intro N
    rw [← cE_hecke_level hn N, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  have hS' := (hS.congr_fun fun N => (hcoef N).symm).mul_left KE
  have hE := ((hasSum_eser hz.le).mul_left (KE * aΔ n))
  have hG : GsumN 10 n eichlerΔ z = KE * ∑ a ∈ n.divisors, ((n / a : ℕ) : ℂ) ^ 10 *
      ∑ b ∈ Finset.range (n / a), eser (((a : ℂ) * z + b) / (n / a : ℕ)) := by
    unfold GsumN slashF eichlerΔ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_natCast]
    ring
  rw [hG, hS'.unique (hE.congr_fun fun m => by rw [hq]; ring)]
  unfold eichlerΔ
  ring

end RH.EichlerSelbergLevel
