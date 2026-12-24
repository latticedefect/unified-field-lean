import OAI.NumberTheory.Beal.Main
import Mathlib.Tactic

/-- 2, 3, 5 is the only dimension where all three numbers of the extremal hole are prime. -/
theorem triple_prime_iff (k : ℕ) : (k.Prime ∧ (k + 1).Prime ∧ (2 * k + 1).Prime) ↔ k = 2 := by
  constructor
  · rintro ⟨h1, h2, -⟩
    rcases h1.eq_two_or_odd' with h | h
    · exact h
    · have h3 : Even (k + 1) := h.add_one
      have := (h2.even_iff).1 h3
      have := h1.two_le
      omega
  · rintro rfl; norm_num

/-- the triple is spherical exactly up to the 8D cell -/
theorem triple_spherical_iff {k : ℕ} (hk : 1 ≤ k) : (1 : ℚ) < 1 / k + 1 / (k + 1) + 1 / (2 * k + 1) ↔ k ≤ 2 := by
  constructor
  · intro h
    by_contra hc
    have h3 : (3 : ℚ) ≤ k := by exact_mod_cast (by omega : 3 ≤ k)
    have a1 : 1 / (k : ℚ) ≤ 1 / 3 := by gcongr
    have a2 : 1 / ((k : ℚ) + 1) ≤ 1 / 3 := by gcongr; linarith
    have a3 : 1 / (2 * (k : ℚ) + 1) ≤ 1 / 3 := by gcongr; linarith
    linarith
  · intro h
    interval_cases k <;> norm_num

/-- coprime solutions exist exactly up to the 8D cell; above it Beal forbids them -/
theorem triple_solution_iff {k : ℕ} (hk : 1 ≤ k) :
    (∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ Nat.Coprime a b ∧ a ^ k + b ^ (k + 1) = c ^ (2 * k + 1)) ↔ k ≤ 2 := by
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hab, h⟩
    by_contra hk2
    obtain ⟨p, hp, h1, h2, -⟩ := OAI.NumberTheory.Beal.conjecture a b c k (k + 1) (2 * k + 1) ha hb hc (by omega) (by omega)
      (by omega) h
    exact hp.one_lt.ne' (Nat.dvd_one.1 (hab ▸ Nat.dvd_gcd h1 h2))
  · intro h
    interval_cases k
    · exact ⟨7, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨654, 127, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
#print axioms triple_prime_iff
#print axioms triple_spherical_iff
#print axioms triple_solution_iff
