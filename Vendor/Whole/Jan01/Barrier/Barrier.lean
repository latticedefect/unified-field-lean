import Vendor.Whole.Dec31.OneLoop.Propagator
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Scattering through a barrier on the lattice: unitarity, and tunnelling as the boost of the transfer matrix

Tom, 2027-01-01: "what about scattering qed qcd", "stuff that supprots mechanism tunneling", "Prove it".

A wave on the line obeys `ψ(j + 1) = a(j) ψ(j) − ψ(j − 1)` (the tight-binding equation, `a = E − V`), one step of the transfer matrix
`T_a = [[a, −1], [1, 0]]` of `RH.OneLoop.Tm`. It comes in from the left as `u^j + r u^{−j}`, `|u| = 1`, and leaves on the right as `t u^j`.

* `current_step`, `current_const`: for a real potential the current `Im(ψ̄(j) ψ(j + 1))` is the same at every link.
* **`unitarity`**: so `|r|² + |t|² = 1`, for every real potential between the leads: what is not reflected is transmitted.
* `chi_rec`, `barrier_solution`: on a barrier with `a = y + y⁻¹` the wave is `P yʲ + Q y⁻ʲ` at every site, matched at the right end.
* **`barrier_amplitude`**: `(1 + r)(y − y⁻¹) = t uⁿ ((y − u) yⁿ + (u − y⁻¹) y⁻ⁿ)`, exactly, for every `y ≠ 0, ±1`: above the band (`y > 1`, a boost) and
  inside it (`|y| = 1`, a rotation).
* **`tunnel_bound`**, **`tunnel_rate`**: for a barrier above the band, `a = y + y⁻¹ > 2`, the transmitted amplitude is at most `4(y − y⁻¹)/(y − 1) · y⁻ⁿ`:
  it falls like `e^{−nθ}`, `y = e^θ`. **`tunnelling`**: with unitarity, for every scattering wave.
* `barrier_is_boost`: the barrier's transfer matrix is the boost `tr T_aⁿ = yⁿ + y⁻ⁿ` of `RH.OneLoop.trace_boost`, and `θ` is its rapidity, the energy of the
  Osterwalder–Schrader state of `RH.Propagator.os_mass`: the tunnelling exponent of a barrier of `n` sites is `n` times the mass of the propagator across it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Barrier

open Complex

open scoped ComplexConjugate

/-! ## The current and unitarity -/

/-- The current through the link `(j, j + 1)`. -/
def current (ψ : ℤ → ℂ) (j : ℤ) : ℝ := (conj (ψ j) * ψ (j + 1)).im

/-- For a real step the current does not change. -/
theorem current_step {ψ : ℤ → ℂ} {a : ℝ} {j : ℤ} (h : ψ (j + 1) = a * ψ j - ψ (j - 1)) :
    current ψ j = current ψ (j - 1) := by
  unfold current
  rw [h, show j - 1 + 1 = j by ring]
  have h1 : (conj (ψ j) * ((a : ℂ) * ψ j)).im = 0 := by
    rw [show conj (ψ j) * ((a : ℂ) * ψ j) = ((a * Complex.normSq (ψ j) : ℝ) : ℂ) by
      push_cast; rw [Complex.normSq_eq_conj_mul_self]; ring]
    exact Complex.ofReal_im _
  have h2 : conj (ψ j) * ψ (j - 1) = conj (conj (ψ (j - 1)) * ψ j) := by
    simp [map_mul, mul_comm]
  rw [mul_sub, Complex.sub_im, h1, h2, Complex.conj_im]
  ring

theorem current_const {ψ : ℤ → ℂ} {a : ℤ → ℝ} {n : ℕ} (hrec : ∀ j : ℤ, 0 ≤ j → j ≤ n → ψ (j + 1) = a j * ψ j - ψ (j - 1)) :
    ∀ k : ℕ, k ≤ n + 1 → current ψ ((k : ℤ) - 1) = current ψ (-1) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h := current_step (hrec k (by positivity) (by exact_mod_cast (by omega : k ≤ n)))
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = k by push_cast; ring, h]
    exact ih (by omega)

/-- **Unitarity**: what is not reflected is transmitted, `|r|² + |t|² = 1`, for every real potential between the leads. -/
theorem unitarity {ψ : ℤ → ℂ} {a : ℤ → ℝ} {n : ℕ} {u r t : ℂ} (hu : ‖u‖ = 1) (hu2 : u.im ≠ 0)
    (hrec : ∀ j : ℤ, 0 ≤ j → j ≤ n → ψ (j + 1) = a j * ψ j - ψ (j - 1))
    (hm1 : ψ (-1) = u⁻¹ + r * u) (h0 : ψ 0 = 1 + r) (hn : ψ n = t * u ^ n) (hn1 : ψ (n + 1) = t * u ^ (n + 1)) :
    Complex.normSq r + Complex.normSq t = 1 := by
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu
  have hcu : u⁻¹ = conj u := by
    rw [Complex.inv_def, show Complex.normSq u = 1 by rw [Complex.normSq_eq_norm_sq, hu]; norm_num]; simp
  have hc := current_const hrec (n + 1) le_rfl
  rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by push_cast; ring] at hc
  have hL : current ψ (-1) = (1 - Complex.normSq r) * u.im := by
    unfold current
    rw [show (-1 : ℤ) + 1 = 0 by norm_num, hm1, h0, hcu]
    simp only [map_add, map_mul, Complex.conj_conj, Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re,
      Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im, Complex.normSq_apply]
    ring
  have hR : current ψ n = Complex.normSq t * u.im := by
    unfold current
    rw [hn, hn1]
    have hcu1 : conj u * u = 1 := by rw [← hcu, inv_mul_cancel₀ hu0]
    have e : conj (t * u ^ n) * (t * u ^ (n + 1)) = ((Complex.normSq t : ℝ) : ℂ) * u := by
      rw [map_mul, map_pow, Complex.normSq_eq_conj_mul_self]
      calc conj t * conj u ^ n * (t * u ^ (n + 1)) = conj t * t * (conj u * u) ^ n * u := by ring
        _ = _ := by rw [hcu1, one_pow, mul_one]
    rw [e]
    simp
  rw [hL, hR] at hc
  have := mul_right_cancel₀ hu2 hc
  linarith

/-! ## The barrier -/

/-- The two waves of a barrier with `a = y + y⁻¹`. -/
def chi (P Q y : ℂ) (j : ℤ) : ℂ := P * y ^ j + Q * y ^ (-j)

theorem chi_rec {P Q y : ℂ} (hy : y ≠ 0) (j : ℤ) : chi P Q y (j + 1) = (y + y⁻¹) * chi P Q y j - chi P Q y (j - 1) := by
  unfold chi
  rw [zpow_add_one₀ hy, zpow_sub_one₀ hy, show -(j + 1) = -j - 1 by ring, show -(j - 1) = -j + 1 by ring,
    zpow_sub_one₀ hy, zpow_add_one₀ hy]
  field_simp
  ring

/-- On the barrier the wave is `P yʲ + Q y⁻ʲ`, once it is at the two right-hand sites. -/
theorem barrier_solution {ψ : ℤ → ℂ} {y P Q : ℂ} {n : ℕ} (hy : y ≠ 0)
    (hrec : ∀ j : ℤ, 1 ≤ j → j ≤ n → ψ (j + 1) = (y + y⁻¹) * ψ j - ψ (j - 1))
    (hn : ψ n = chi P Q y n) (hn1 : ψ (n + 1) = chi P Q y (n + 1)) :
    ∀ m : ℕ, m ≤ n → ψ ((n : ℤ) - m) = chi P Q y ((n : ℤ) - m) ∧ ψ ((n : ℤ) + 1 - m) = chi P Q y ((n : ℤ) + 1 - m) := by
  intro m
  induction m with
  | zero => intro _; simpa using ⟨hn, hn1⟩
  | succ m ih =>
    intro hm
    obtain ⟨h1, h2⟩ := ih (by omega)
    set j : ℤ := (n : ℤ) - m with hj
    have e1 : (n : ℤ) - ((m + 1 : ℕ) : ℤ) = j - 1 := by push_cast; ring
    have e2 : (n : ℤ) + 1 - ((m + 1 : ℕ) : ℤ) = j := by push_cast; ring
    have hj1 : j + 1 = (n : ℤ) + 1 - m := by rw [hj]; ring
    have hpsi : ψ (j + 1) = chi P Q y (j + 1) := by rw [hj1]; exact h2
    have hc2 := chi_rec (P := P) (Q := Q) hy j
    have hr := hrec j (by omega) (by omega)
    rw [hpsi, h1] at hr
    rw [e1, e2]
    exact ⟨by linear_combination hr - hc2, h1⟩

/-- **The amplitude through a barrier, exactly**: `(1 + r)(y − y⁻¹) = t uⁿ ((y − u) yⁿ + (u − y⁻¹) y⁻ⁿ)`, above the band and inside it. -/
theorem barrier_amplitude {ψ : ℤ → ℂ} {y u r t : ℂ} {n : ℕ} (hy : y ≠ 0) (hD : y - y⁻¹ ≠ 0)
    (hrec : ∀ j : ℤ, 1 ≤ j → j ≤ n → ψ (j + 1) = (y + y⁻¹) * ψ j - ψ (j - 1))
    (h0 : ψ 0 = 1 + r) (hn : ψ n = t * u ^ n) (hn1 : ψ (n + 1) = t * u ^ (n + 1)) :
    (1 + r) * (y - y⁻¹) = t * u ^ n * ((y - u) * y ^ n + (u - y⁻¹) * (y ^ n)⁻¹) := by
  set P := t * u ^ n * (u - y⁻¹) * (y ^ n)⁻¹ / (y - y⁻¹) with hP
  set Q := t * u ^ n * (y - u) * y ^ n / (y - y⁻¹) with hQ
  have hyn : y ^ n ≠ 0 := pow_ne_zero _ hy
  have h21 : y ^ 2 - 1 ≠ 0 := by
    intro h; apply hD; field_simp; linear_combination h
  have h21' : -1 + y ^ 2 ≠ 0 := by intro h; apply h21; linear_combination h
  have cn : chi P Q y n = t * u ^ n := by
    unfold chi; rw [zpow_neg, zpow_natCast, hP, hQ]; field_simp; ring
  have cn1 : chi P Q y (n + 1) = t * u ^ (n + 1) := by
    unfold chi
    rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, hP, hQ]
    field_simp; ring
  have h := (barrier_solution hy hrec (hn.trans cn.symm) (hn1.trans cn1.symm) n le_rfl).1
  rw [sub_self, h0] at h
  rw [h]
  unfold chi; simp only [zpow_zero, neg_zero, mul_one]
  rw [hP, hQ]; field_simp; ring

/-- **Tunnelling**: above the band, `a = y + y⁻¹ > 2`, the transmitted amplitude through `n` sites obeys
`|t| ((y − 1) yⁿ − (1 + y⁻¹) y⁻ⁿ) ≤ 2 (y − y⁻¹)` for every wave with `|r| ≤ 1`. -/
theorem tunnel_bound {ψ : ℤ → ℂ} {y : ℝ} {u r t : ℂ} {n : ℕ} (hy : 1 < y) (hu : ‖u‖ = 1) (hr : ‖r‖ ≤ 1)
    (hrec : ∀ j : ℤ, 1 ≤ j → j ≤ n → ψ (j + 1) = ((y + y⁻¹ : ℝ) : ℂ) * ψ j - ψ (j - 1))
    (h0 : ψ 0 = 1 + r) (hn : ψ n = t * u ^ n) (hn1 : ψ (n + 1) = t * u ^ (n + 1)) :
    ‖t‖ * ((y - 1) * y ^ n - (1 + y⁻¹) * (y ^ n)⁻¹) ≤ 2 * (y - y⁻¹) := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast (by linarith : y ≠ 0)
  have hyi : y⁻¹ < 1 := inv_lt_one_of_one_lt₀ hy
  have hDr : 0 < y - y⁻¹ := by linarith
  have hD : (y : ℂ) - (y : ℂ)⁻¹ ≠ 0 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_sub]; exact_mod_cast hDr.ne'
  have hrec' : ∀ j : ℤ, 1 ≤ j → j ≤ n → ψ (j + 1) = ((y : ℂ) + (y : ℂ)⁻¹) * ψ j - ψ (j - 1) := fun j h1 h2 => by
    rw [hrec j h1 h2]; push_cast; ring
  have h := barrier_amplitude hy0 hD hrec' h0 hn hn1
  have hn' := congrArg norm h
  rw [norm_mul, norm_mul, norm_mul, norm_pow, hu, one_pow, mul_one,
    show (y : ℂ) - (y : ℂ)⁻¹ = ((y - y⁻¹ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hDr] at hn'
  set X := ((y : ℂ) - u) * (y : ℂ) ^ n + (u - (y : ℂ)⁻¹) * ((y : ℂ) ^ n)⁻¹ with hX
  have hyn : 0 < y ^ n := pow_pos (by linarith) n
  have hA : (y - 1) * y ^ n ≤ ‖((y : ℂ) - u) * (y : ℂ) ^ n‖ := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < y)]
    refine mul_le_mul_of_nonneg_right ?_ hyn.le
    have := norm_sub_norm_le (y : ℂ) u
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < y), hu] at this
    linarith
  have hB : ‖(u - (y : ℂ)⁻¹) * ((y : ℂ) ^ n)⁻¹‖ ≤ (1 + y⁻¹) * (y ^ n)⁻¹ := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < y)]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hyn.le)
    have := norm_sub_le u (y : ℂ)⁻¹
    rw [hu, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : (0 : ℝ) < y)] at this
    exact this
  have hXge : (y - 1) * y ^ n - (1 + y⁻¹) * (y ^ n)⁻¹ ≤ ‖X‖ := by
    have := norm_sub_le (X) ((u - (y : ℂ)⁻¹) * ((y : ℂ) ^ n)⁻¹)
    rw [show X - (u - (y : ℂ)⁻¹) * ((y : ℂ) ^ n)⁻¹ = ((y : ℂ) - u) * (y : ℂ) ^ n by rw [hX]; ring] at this
    linarith
  have h1r : ‖1 + r‖ ≤ 2 := by have := norm_add_le (1 : ℂ) r; rw [norm_one] at this; linarith
  calc ‖t‖ * ((y - 1) * y ^ n - (1 + y⁻¹) * (y ^ n)⁻¹) ≤ ‖t‖ * ‖X‖ := mul_le_mul_of_nonneg_left hXge (norm_nonneg _)
    _ = ‖1 + r‖ * (y - y⁻¹) := hn'.symm
    _ ≤ 2 * (y - y⁻¹) := mul_le_mul_of_nonneg_right h1r hDr.le

/-- **The rate**: once `(y − 1) yⁿ ≥ 2 (1 + y⁻¹) y⁻ⁿ`, `|t| ≤ 4 (y − y⁻¹)/(y − 1) · y⁻ⁿ`: the transmission falls like `e^{−nθ}`, `y = e^θ`. -/
theorem tunnel_rate {ψ : ℤ → ℂ} {y : ℝ} {u r t : ℂ} {n : ℕ} (hy : 1 < y) (hu : ‖u‖ = 1) (hr : ‖r‖ ≤ 1)
    (hrec : ∀ j : ℤ, 1 ≤ j → j ≤ n → ψ (j + 1) = ((y + y⁻¹ : ℝ) : ℂ) * ψ j - ψ (j - 1))
    (h0 : ψ 0 = 1 + r) (hn : ψ n = t * u ^ n) (hn1 : ψ (n + 1) = t * u ^ (n + 1))
    (hbig : 2 * ((1 + y⁻¹) * (y ^ n)⁻¹) ≤ (y - 1) * y ^ n) :
    ‖t‖ ≤ 4 * (y - y⁻¹) / (y - 1) * (y ^ n)⁻¹ := by
  have hb := tunnel_bound hy hu hr hrec h0 hn hn1
  have hyn : 0 < y ^ n := pow_pos (by linarith) n
  have hy1 : 0 < y - 1 := by linarith
  have hL : (y - 1) * y ^ n / 2 ≤ (y - 1) * y ^ n - (1 + y⁻¹) * (y ^ n)⁻¹ := by linarith
  have hLpos : 0 < (y - 1) * y ^ n / 2 := by positivity
  have h2 : ‖t‖ * ((y - 1) * y ^ n / 2) ≤ 2 * (y - y⁻¹) :=
    (mul_le_mul_of_nonneg_left hL (norm_nonneg t)).trans hb
  rw [show 4 * (y - y⁻¹) / (y - 1) * (y ^ n)⁻¹ = 2 * (y - y⁻¹) / ((y - 1) * y ^ n / 2) by field_simp; ring]
  rw [le_div_iff₀ hLpos]; exact h2

/-- **Tunnelling for every scattering wave**: with the leads' unitarity, the transmitted amplitude through a barrier above the band falls like `y⁻ⁿ`. -/
theorem tunnelling {ψ : ℤ → ℂ} {y a0 : ℝ} {u r t : ℂ} {n : ℕ} (hy : 1 < y) (hu : ‖u‖ = 1) (hu2 : u.im ≠ 0)
    (hrec0 : ψ 1 = a0 * ψ 0 - ψ (-1))
    (hrec : ∀ j : ℤ, 1 ≤ j → j ≤ n → ψ (j + 1) = ((y + y⁻¹ : ℝ) : ℂ) * ψ j - ψ (j - 1))
    (hm1 : ψ (-1) = u⁻¹ + r * u) (h0 : ψ 0 = 1 + r) (hn : ψ n = t * u ^ n) (hn1 : ψ (n + 1) = t * u ^ (n + 1)) :
    Complex.normSq r + Complex.normSq t = 1 ∧ ‖t‖ * ((y - 1) * y ^ n - (1 + y⁻¹) * (y ^ n)⁻¹) ≤ 2 * (y - y⁻¹) := by
  have hU := unitarity (a := fun j => if j = 0 then a0 else y + y⁻¹) hu hu2 (fun j h1 h2 => by
    rcases eq_or_lt_of_le h1 with h | h
    · subst h; simpa using hrec0
    · have := hrec j (by omega) h2; simpa [show j ≠ 0 by omega] using this) hm1 h0 hn hn1
  refine ⟨hU, tunnel_bound hy hu ?_ hrec h0 hn hn1⟩
  have : Complex.normSq r ≤ 1 := by linarith [Complex.normSq_nonneg t]
  rw [Complex.normSq_eq_norm_sq] at this
  nlinarith [norm_nonneg r]

/-- **The barrier is the boost**: its transfer matrix has `tr T_aⁿ = yⁿ + y⁻ⁿ` (`RH.OneLoop.trace_boost`), and with `y = e^θ`, `a = 2 cosh θ`
and `y⁻ⁿ = e^{−nθ}`: the tunnelling exponent of `n` sites is `n` times the rapidity, the energy of `RH.Propagator.os_mass`'s state. -/
theorem barrier_is_boost (θ : ℝ) (n : ℕ) :
    (RH.OneLoop.Tm (Real.exp θ + (Real.exp θ)⁻¹) ^ n).trace = Real.exp θ ^ n + (Real.exp θ)⁻¹ ^ n ∧
      Real.exp θ + (Real.exp θ)⁻¹ = 2 * Real.cosh θ ∧ ((Real.exp θ) ^ n)⁻¹ = Real.exp (-(n * θ)) := by
  refine ⟨RH.OneLoop.trace_boost (Real.exp_pos θ).ne' n, ?_, ?_⟩
  · rw [Real.cosh_eq, ← Real.exp_neg]; ring
  · rw [← Real.exp_nat_mul, ← Real.exp_neg]

end RH.Barrier
