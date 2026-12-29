import Vendor.Whole.Dec29.DedekindSum.Reciprocity
import Vendor.Whole.Dec29.GhysLink.Ghys

/-!
# Dedekind's formula: the linking number of a cycle from its matrix alone

Tom, 2026-12-29: "Get the linking number from a cycle's matrix alone, by Dedekind's formula".

* `turnsOf M = (a + d)/c − 12 s(d, c) − 3`, for `M = (a b; c d)` with `c > 0`: Rademacher's function, with Dedekind's sum `s = ded`. `turnsOf_T`, `turnsOf_R`: one more shear at the end adds one, or takes one away (`ded_period`, `ded_shift`).
* **`pos_word`**: every matrix without negative entries and of determinant one is a word in the two shears; so it has a number of turns (`Turns`) and a linking number with the trefoil (`Links`), the same one, and it is `turnsOf`.
* **`dedekind_log`**: Dedekind's transformation of `log Δ = 24 log η`, with the sum in it. **`turnsOf_whole`**: `(a + d)/c − 12 s(d, c)` is a whole number.
* **`ghys_dedekind`**: the linking number of a cycle of the billiard with the trefoil is `turnsOf` of its matrix; the eras need not be known.
* **`ghys_length`**: in it `a + d = λ + 1/λ`, `2 log λ` the length of the cycle.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DedekindSum

open Finset RH.EraKnot RH.GhysLink RH.GravityLaw.ClassicalLimit RH.HopfLink Matrix

/-- **Rademacher's function**, from the entries of the matrix. -/
def turnsOf (M : M2) : ℚ := ((M 0 0 : ℚ) + M 1 1) / M 1 0 - 12 * ded (M 1 1) (M 1 0) - 3

/-- The two shears. -/
def shT : M2 := !![1, 1; 0, 1]
def shR : M2 := !![1, 0; 1, 1]

theorem mul_T (M : M2) : M * shT = !![M 0 0, M 0 0 + M 0 1; M 1 0, M 1 0 + M 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [shT, Matrix.mul_apply, Fin.sum_univ_two]
theorem mul_R (M : M2) : M * shR = !![M 0 0 + M 0 1, M 0 1; M 1 0 + M 1 1, M 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [shR, Matrix.mul_apply, Fin.sum_univ_two]

theorem turnsOf_T {M : M2} (hc : 0 < M 1 0) : turnsOf (M * shT) = turnsOf M + 1 := by
  have c0 : (M 1 0 : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [mul_T]
  simp only [turnsOf, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  rw [add_comm (M 1 0) (M 1 1), ded_period]; push_cast; field_simp; ring

theorem turnsOf_R {M : M2} (hc : 0 < M 1 0) (hd : 0 < M 1 1) (det : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1) : turnsOf (M * shR) = turnsOf M - 1 := by
  have c0 : (0 : ℚ) < M 1 0 := by exact_mod_cast hc
  have d0 : (0 : ℚ) < M 1 1 := by exact_mod_cast hd
  have dt : (M 0 0 : ℚ) * M 1 1 - M 0 1 * M 1 0 = 1 := by exact_mod_cast det
  have co : IsCoprime (M 1 0) (M 1 1) := ⟨-M 0 1, M 0 0, by linear_combination det⟩
  rw [mul_R]
  simp only [turnsOf, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  rw [ded_shift hc hd co]; push_cast
  have e : ((M 0 0 : ℚ) + M 0 1) / (M 1 0 + M 1 1) + 1 / (M 1 0 * (M 1 0 + M 1 1)) = M 0 0 / M 1 0 := by field_simp; linear_combination -dt
  have s : ((M 0 0 : ℚ) + M 0 1 + M 1 1) / (M 1 0 + M 1 1) = ((M 0 0 : ℚ) + M 0 1) / (M 1 0 + M 1 1) + M 1 1 / (M 1 0 + M 1 1) := by rw [← add_div]
  have t : ((M 0 0 : ℚ) + M 1 1) / M 1 0 = M 0 0 / M 1 0 + M 1 1 / M 1 0 := by rw [← add_div]
  rw [s, t]; linear_combination e

theorem links_T₁' : Turns shT 1 ∧ Links shT 1 := ⟨by rw [shT]; simpa using turns_T 1, links_T₁⟩
theorem links_R₁' : Turns shR (-1) ∧ Links shR (-1) := ⟨turns_R₁, links_R₁⟩

theorem Pos.a_pos {M : M2} (h : Pos M) : 0 < M 0 0 := by
  rcases h.a.lt_or_eq with k | k
  · exact k
  · have := h.det; rw [← k] at this; nlinarith [mul_nonneg h.b h.c]
theorem Pos.d_pos {M : M2} (h : Pos M) : 0 < M 1 1 := by
  rcases h.d.lt_or_eq with k | k
  · exact k
  · have := h.det; rw [← k] at this; nlinarith [mul_nonneg h.b h.c]

/-- **Every matrix without negative entries is a word in the two shears**, and has the number of turns and the linking number that Dedekind's formula gives. -/
theorem pos_word (n : ℕ) : ∀ M : M2, Pos M → M 0 0 + M 0 1 + M 1 0 + M 1 1 ≤ n → ∃ k : ℤ, Turns M k ∧ Links M k ∧ (M 1 0 = 0 → k = M 0 1) ∧ (0 < M 1 0 → (k : ℚ) = turnsOf M) := by
  induction n with
  | zero => intro M h hn; have := Pos.a_pos h; have := h.b; have := h.c; have := h.d; push_cast at hn; omega
  | succ n ih =>
    intro M h hn
    have a := Pos.a_pos h; have d := Pos.d_pos h; have b := h.b; have c := h.c; have det := h.det
    push_cast at hn
    by_cases h1 : M 0 0 ≤ M 0 1 ∧ M 1 0 ≤ M 1 1
    · -- the last shear is `T`
      let N : M2 := !![M 0 0, M 0 1 - M 0 0; M 1 0, M 1 1 - M 1 0]
      have hN : Pos N := ⟨h.a, sub_nonneg.2 h1.1, h.c, sub_nonneg.2 h1.2, by change M 0 0 * (M 1 1 - M 1 0) - (M 0 1 - M 0 0) * M 1 0 = 1; linear_combination det⟩
      have e : N * shT = M := by rw [mul_T]; ext i j; fin_cases i <;> fin_cases j <;> simp [N]
      obtain ⟨k, t, l, z, f⟩ := ih N hN (by change M 0 0 + (M 0 1 - M 0 0) + M 1 0 + (M 1 1 - M 1 0) ≤ n; omega)
      refine ⟨k + 1, by rw [← e]; exact t.mul links_T₁'.1, by rw [← e]; exact l.mul links_T₁'.2, fun h0 => ?_, fun h0 => ?_⟩
      · have : k = M 0 1 - M 0 0 := z h0
        have : M 0 0 = 1 := by rw [h0, mul_zero, sub_zero] at det; exact Int.eq_one_of_mul_eq_one_right h.a det
        omega
      · rw [← e, turnsOf_T (show 0 < N 1 0 from h0), ← f h0]; push_cast; ring
    by_cases h2 : M 0 1 ≤ M 0 0 ∧ M 1 1 ≤ M 1 0
    · -- the last shear is `R`
      let N : M2 := !![M 0 0 - M 0 1, M 0 1; M 1 0 - M 1 1, M 1 1]
      have hN : Pos N := ⟨sub_nonneg.2 h2.1, h.b, sub_nonneg.2 h2.2, h.d, by change (M 0 0 - M 0 1) * M 1 1 - M 0 1 * (M 1 0 - M 1 1) = 1; linear_combination det⟩
      have e : N * shR = M := by rw [mul_R]; ext i j; fin_cases i <;> fin_cases j <;> simp [N]
      obtain ⟨k, t, l, z, f⟩ := ih N hN (by change (M 0 0 - M 0 1) + M 0 1 + (M 1 0 - M 1 1) + M 1 1 ≤ n; omega)
      refine ⟨k + -1, by rw [← e]; exact t.mul links_R₁'.1, by rw [← e]; exact l.mul links_R₁'.2, fun h0 => ?_, fun _ => ?_⟩
      · omega
      · rcases (sub_nonneg.2 h2.2).lt_or_eq with p | p
        · rw [← e, turnsOf_R (show 0 < N 1 0 from p) (show 0 < N 1 1 from d) hN.det, ← f p]; push_cast; ring
        · -- the word was a power of `T`
          have cd : M 1 0 = M 1 1 := by omega
          have d1 : M 1 1 = 1 := by
            have : (M 0 0 - M 0 1) * M 1 1 = 1 := by rw [cd] at det; linear_combination det
            exact Int.eq_one_of_mul_eq_one_left h.d this
          have a1 : M 0 0 = M 0 1 + 1 := by rw [cd, d1] at det; linarith
          have k1 : k = M 0 1 := z p.symm
          rw [turnsOf, cd, d1, a1, k1, ded_one]; push_cast; ring
    · -- otherwise it is the identity
      have key : (M 0 1 < M 0 0 ∧ M 1 0 < M 1 1) ∨ (M 0 0 < M 0 1 ∧ M 1 1 < M 1 0) := by omega
      rcases key with ⟨p, q⟩ | ⟨p, q⟩
      · have b0 : M 0 1 = 0 := by nlinarith
        have c0 : M 1 0 = 0 := by nlinarith
        have a1 : M 0 0 = 1 := by rw [c0, mul_zero, sub_zero] at det; exact Int.eq_one_of_mul_eq_one_right h.a det
        have d1 : M 1 1 = 1 := by rw [c0, a1] at det; linarith
        have e : M = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [a1, b0, c0, d1]
        exact ⟨0, by rw [e]; exact turns_one, by rw [e]; exact links_one, fun _ => b0.symm, fun h0 => by omega⟩
      · exfalso; nlinarith

/-! ## The formula -/

section
variable {M : M2} (h : Pos M) (hc : 0 < M 1 0)
include h hc

theorem word_of : ∃ k : ℤ, Turns M k ∧ Links M k ∧ (k : ℚ) = turnsOf M := by
  obtain ⟨k, t, l, -, f⟩ := pos_word (M 0 0 + M 0 1 + M 1 0 + M 1 1).toNat M h (Int.self_le_toNat _)
  exact ⟨k, t, l, f hc⟩

/-- **`(a + d)/c − 12 s(d, c)` is a whole number.** -/
theorem turnsOf_whole : ∃ k : ℤ, ((M 0 0 : ℚ) + M 1 1) / M 1 0 - 12 * ded (M 1 1) (M 1 0) = k := by
  obtain ⟨k, -, -, f⟩ := word_of h hc
  exact ⟨k + 3, by push_cast; rw [f, turnsOf]; ring⟩

omit h in
/-- **Rademacher's function is the number of turns of `log Δ`.** -/
theorem rademacher {k : ℤ} (t : Turns M k) : (k : ℚ) = turnsOf M := by
  obtain ⟨k', t', -, f⟩ := word_of t.1 hc
  rw [t.unique t', f]

/-- **Dedekind's transformation of `log Δ = 24 log η`.** -/
theorem dedekind_log {τ : ℂ} (hτ : 0 < τ.im) : logD (mobC M τ) = logD τ + 12 * Complex.log (jC M τ) + 2 * Real.pi * Complex.I * (turnsOf M : ℂ) := by
  obtain ⟨k, t, -, f⟩ := word_of h hc
  rw [t.2 τ hτ, ← f]; push_cast; ring
end

/-! ## The cycles of the billiard -/

section
variable {x : ℝ} (hx : x ∈ PerT) {m : ℕ} (hm : 0 < m) (h : RH.BilliardBound.gaussMap^[2 * m] x = x)
include hx hm h

/-- The alternating sum of the epochs, from the matrix. -/
theorem era_dedekind : ((∑ i ∈ range m, (eraLen x (2 * i) - eraLen x (2 * i + 1)) : ℤ) : ℚ) = turnsOf (Pm x⁻¹ (2 * m)) := by
  simp only [eraLen_eq hx]
  exact rademacher (axis_of_cycle hx hm h).low (turns_Pm (inv_pos.2 hx.1.1) m)

/-- **The linking number of a cycle with the trefoil, from its matrix `(a b; c d)` alone**: `(a + d)/c − 12 s(d, c) − 3`. -/
theorem ghys_dedekind (p : Sph) (h₁ : ∀ t, eraLoop x m t ≠ p.1) (h₂ : ∀ u, knot u ≠ p.1) :
    gaussLink (fun t => st (spin p.1 (eraLoop x m t))) (fun u => st (spin p.1 (knot u))) = (turnsOf (Pm x⁻¹ (2 * m)) : ℚ) := by
  rw [ghys hx hm h p h₁ h₂, ← era_dedekind hx hm h]; push_cast; rfl

/-- **With the length of the cycle**: `a + d = λ + 1/λ`, `2 log λ` the length. -/
theorem ghys_length (p : Sph) (h₁ : ∀ t, eraLoop x m t ≠ p.1) (h₂ : ∀ u, knot u ≠ p.1) :
    gaussLink (fun t => st (spin p.1 (eraLoop x m t))) (fun u => st (spin p.1 (knot u))) =
      (dn (Pm x⁻¹ (2 * m)) x⁻¹ + (dn (Pm x⁻¹ (2 * m)) x⁻¹)⁻¹) / (Pm x⁻¹ (2 * m) 1 0 : ℝ) - 12 * (ded (Pm x⁻¹ (2 * m) 1 1) (Pm x⁻¹ (2 * m) 1 0) : ℝ) - 3 := by
  rw [ghys_dedekind hx hm h p h₁ h₂, ← (axis_of_cycle hx hm h).trace_eq, turnsOf]; push_cast; ring
end

/-- A test with a sum that is not zero: eras of two and three epochs, the matrix `(7 2; 3 1)`, `s(1, 3) = 1/18`. -/
theorem two_three : Am 2 * Am 3 = !![7, 2; 3, 1] ∧ ded 1 3 = 1 / 18 ∧ turnsOf (Am 2 * Am 3) = 2 - 3 := by
  have e : Am 2 * Am 3 = !![7, 2; 3, 1] := by ext i j; fin_cases i <;> fin_cases j <;> simp [Am, Matrix.mul_apply, Fin.sum_univ_two]
  have d : ded 1 3 = 1 / 18 := by decide +kernel
  refine ⟨e, d, ?_⟩
  rw [e, turnsOf]
  change ((7 : ℤ) + (1 : ℤ) : ℚ) / (3 : ℤ) - 12 * ded 1 3 - 3 = 2 - 3
  rw [d]; norm_num

end RH.DedekindSum
