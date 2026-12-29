import Vendor.Whole.Dec29.EichlerSelbergLevel.TraceLevel
import Vendor.Whole.Dec29.EichlerSelbergLevel.SlashLevel

/-!
# The divisor terms of the trace formula at level `n`

`λ_k(n) = Σ_{d ∣ n} min(d, n/d)^k`, `σ_k(n) = Σ_{d ∣ n} d^k`, `[□] = 1` if `n` is a square. The hyperbolic term
`Σ_{ad = n, a < d}(d^k − a^k)` of `trace_V_level` is `σ_k(n) − λ_k(n)` (**`hypC_eq`**), and the scalar term
`[n = a²] a^{2j}` is `[□] n^j` (**`sqC_eq`**).
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerSelbergLevel

/-- `λ_k(n) = Σ_{d ∣ n} min(d, n/d)^k`. -/
def lamQ (k n : ℕ) : ℚ := ∑ d ∈ n.divisors, ((min d (n / d) : ℕ) : ℚ) ^ k

/-- `σ_k(n) = Σ_{d ∣ n} d^k`. -/
def sigQ (k n : ℕ) : ℚ := ∑ d ∈ n.divisors, (d : ℚ) ^ k

/-- `[□]`: `1` if `n` is a perfect square, else `0`. -/
def sqInd (n : ℕ) : ℚ := if IsSquare n then 1 else 0

theorem sigmaC_eq (w n : ℕ) : sigmaC w n = ((sigQ (w + 1) n : ℚ) : ℂ) := by
  unfold sigmaC sigQ; push_cast; rfl

/-- **The hyperbolic term is `σ − λ`**: `Σ_{ad = n, a < d}(d^{w+1} − a^{w+1}) = σ_{w+1}(n) − λ_{w+1}(n)`. -/
theorem hypC_eq (w n : ℕ) : hypC w n = ((sigQ (w + 1) n - lamQ (w + 1) n : ℚ) : ℂ) := by
  unfold hypC sigQ lamQ
  have e : (∑ d ∈ n.divisors, ((min d (n / d) : ℕ) : ℚ) ^ (w + 1)) =
      ∑ d ∈ n.divisors, (if n / d < d then ((n / d : ℕ) : ℚ) ^ (w + 1) else (d : ℚ) ^ (w + 1)) :=
    Finset.sum_congr rfl fun d _ => by
      split_ifs with h
      · rw [min_eq_right h.le]
      · rw [min_eq_left (not_lt.1 h)]
  rw [e, ← Finset.sum_sub_distrib]
  push_cast
  rw [Finset.sum_filter, ← Nat.sum_div_divisors n]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hn0 : n ≠ 0 := (Nat.mem_divisors.1 hd).2
  have hq : n / (n / d) = d := Nat.div_div_self hdn hn0
  rw [hq]
  by_cases h : n / d < d
  · rw [if_pos h, if_pos h]; push_cast; ring
  · rw [if_neg h, if_neg h]; push_cast; ring

/-- **The scalar term**: `[n = a²] a^{2j} = [□] n^j`. -/
theorem sqC_eq (j : ℕ) {n : ℕ} (hn : 0 < n) : sqC (2 * j) n = ((sqInd n * (n : ℚ) ^ j : ℚ) : ℂ) := by
  unfold sqC sqInd
  by_cases h : IsSquare n
  · obtain ⟨r, rfl⟩ := h
    rw [if_pos ⟨r, rfl⟩]
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr; simp at hn
    · have e : (r * r).divisors.filter (fun a => a * a = r * r) = {r} := by
        ext a
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
        constructor
        · rintro ⟨-, ha⟩
          exact Nat.mul_self_inj.1 ha
        · intro ha
          rw [ha]
          exact ⟨⟨⟨r, rfl⟩, by positivity⟩, rfl⟩
      rw [e, Finset.sum_singleton]
      push_cast
      rw [one_mul, pow_mul, sq]
  · rw [if_neg h]
    have e : n.divisors.filter (fun a => a * a = n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a _ ha
      exact h ⟨a, ha.symm⟩
    rw [e, Finset.sum_empty]
    simp

end RH.EichlerSelbergLevel
