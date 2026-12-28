import Mathlib

/-!
# Composing the cosets of the Hecke relation

Tom, 2026-12-27: "Build them" (the Hecke relation).

The roots of `Φ_N(j(τ), Y)` are `j((aτ + b)/d)` over the cosets `a d = N`, `0 ≤ b < d`, `gcd(a, b, d) = 1`, which in the
FLT body's coset factorization (`ModularCurve.minpoly_jqN_map_eq_prod_slots`, `q ↦ q^N`, `ζ` a primitive `N`-th root of
unity) are the Laurent series `j(ζ^{ab} q^{a²})`. The Hecke relation `T_ℓ T_{ℓ^m} = T_{ℓ^{m+1}} + ℓ T_{ℓ^{m−1}}` is the
statement that a level-`ℓ` coset followed by a level-`ℓ^m` coset is a level-`ℓ^{m+1}` coset, or `ℓ` times a
level-`ℓ^{m−1}` coset. On the series, with `N = ℓ^{m+1}`: the composite of `(a₁, b₁)` and `(a₂, b₂)` is
`j(ζ^{b₁a₁a₂² + ℓ b₂ a₂} q^{a₁²a₂²})`, and

* **`compose`**: it is a level-`ℓ^{m+1}` coset `(a, b)` (`a² = a₁²a₂²`, `ba ≡ b₁a₁a₂² + ℓ b₂ a₂ mod ℓ^{m+1}`), or a
  level-`ℓ^{m−1}` coset `(a, b)` seen at `q ↦ q^{ℓ²}` (`ℓ²a² = a₁²a₂²`, `ℓ² b a ≡ b₁a₁a₂² + ℓ b₂ a₂ mod ℓ^{m+1}`).

The three cases: `a₁ = a₂ = 1` is cyclic with `b = b₁ + ℓ b₂`; `a₁ = 1`, `a₂ = ℓ^i` with `i ≥ 1` backtracks to
`a = ℓ^{i−1}`; `a₁ = ℓ`, `a₂ = ℓ^i` is cyclic with `a = ℓ^{i+1}`, `b = b₂`, unless `i = 0` and `ℓ ∣ b₂`, which backtracks to
`a = 1`, `b = b₂/ℓ`. Pure arithmetic, Mathlib only.
-/

set_option autoImplicit false

namespace RH.PastExtremal.HeckeCoset

/-- A coset of level `N`, in the FLT body's indexing: `a ∣ N`, `b < N/a`, `gcd(gcd(a, b), N/a) = 1`. -/
def IsCoset (N a b : ℕ) : Prop :=
  a ∈ N.divisors ∧ b ∈ (Finset.range (N / a)).filter (fun b => Nat.gcd (Nat.gcd a b) (N / a) = 1)

theorem isCoset_iff (N a b : ℕ) :
    IsCoset N a b ↔ a ∈ N.divisors ∧ b < N / a ∧ Nat.gcd (Nat.gcd a b) (N / a) = 1 := by
  simp [IsCoset, Finset.mem_filter, Finset.mem_range]

theorem not_dvd_of_gcd {ℓ i k b : ℕ} (hℓ : ℓ.Prime) (hi : 1 ≤ i) (hk : 1 ≤ k)
    (hg : Nat.gcd (Nat.gcd (ℓ ^ i) b) (ℓ ^ k) = 1) : ¬ ℓ ∣ b := by
  intro h
  have h1 : ℓ ∣ Nat.gcd (Nat.gcd (ℓ ^ i) b) (ℓ ^ k) :=
    Nat.dvd_gcd (Nat.dvd_gcd (dvd_pow_self ℓ (by omega)) h) (dvd_pow_self ℓ (by omega))
  rw [hg] at h1
  exact hℓ.one_lt.ne' (Nat.dvd_one.1 h1)

theorem gcd_eq_one_of_not_dvd {ℓ i k b : ℕ} (hℓ : ℓ.Prime) (h : ¬ ℓ ∣ b) :
    Nat.gcd (Nat.gcd (ℓ ^ i) b) k = 1 := by
  have : Nat.Coprime (ℓ ^ i) b := Nat.Coprime.pow_left i ((Nat.Prime.coprime_iff_not_dvd hℓ).2 h)
  rw [this.gcd_eq_one, Nat.gcd_one_left]

theorem pow_div_pow {ℓ i m : ℕ} (hℓ : ℓ.Prime) (h : i ≤ m) : ℓ ^ m / ℓ ^ i = ℓ ^ (m - i) :=
  Nat.pow_div h hℓ.pos

/-- **Composing a level-`ℓ` coset with a level-`ℓ^m` coset**: the result is a level-`ℓ^{m+1}` coset, or a level-`ℓ^{m−1}`
coset at `q ↦ q^{ℓ²}`. -/
theorem compose {ℓ m : ℕ} (hℓ : ℓ.Prime) (hm : 1 ≤ m) {a₁ b₁ a₂ b₂ : ℕ}
    (h₁ : IsCoset ℓ a₁ b₁) (h₂ : IsCoset (ℓ ^ m) a₂ b₂) :
    (∃ a b, IsCoset (ℓ ^ (m + 1)) a b ∧ a * a = a₁ * a₁ * (a₂ * a₂) ∧
        b * a ≡ b₁ * a₁ * (a₂ * a₂) + ℓ * (b₂ * a₂) [MOD ℓ ^ (m + 1)]) ∨
    (∃ a b, IsCoset (ℓ ^ (m - 1)) a b ∧ ℓ * ℓ * (a * a) = a₁ * a₁ * (a₂ * a₂) ∧
        ℓ * ℓ * (b * a) ≡ b₁ * a₁ * (a₂ * a₂) + ℓ * (b₂ * a₂) [MOD ℓ ^ (m + 1)]) := by
  rw [isCoset_iff] at h₁ h₂
  obtain ⟨ha₁, hb₁, -⟩ := h₁
  obtain ⟨ha₂, hb₂, hg₂⟩ := h₂
  have hℓ0 : 0 < ℓ := hℓ.pos
  have hℓ1 : 1 < ℓ := hℓ.one_lt
  rw [Nat.Prime.divisors hℓ, Finset.mem_insert, Finset.mem_singleton] at ha₁
  obtain ⟨i, hi, rfl⟩ := (Nat.mem_divisors_prime_pow hℓ m).1 ha₂
  rw [pow_div_pow hℓ hi] at hb₂ hg₂
  rcases ha₁ with rfl | ha₁
  · -- `a₁ = 1`
    rw [Nat.div_one] at hb₁
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · -- cyclic: `a = 1`, `b = b₁ + ℓ b₂`
      left
      refine ⟨1, b₁ + ℓ * b₂, ?_, by simp, by simp [Nat.ModEq]⟩
      rw [isCoset_iff, Nat.div_one]
      refine ⟨Nat.one_mem_divisors.2 (pow_ne_zero _ hℓ.ne_zero), ?_, by simp⟩
      rw [Nat.sub_zero] at hb₂
      have : ℓ * (b₂ + 1) ≤ ℓ * ℓ ^ m := Nat.mul_le_mul_left ℓ hb₂
      rw [pow_succ']
      nlinarith
    · -- backtrack: `a = ℓ^{i−1}`
      right
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      set b := (b₁ * ℓ ^ k + b₂) % ℓ ^ (m - (k + 1)) with hb
      refine ⟨ℓ ^ k, b, ?_, by ring, ?_⟩
      · rw [isCoset_iff, pow_div_pow hℓ (by omega : k ≤ m - 1)]
        have e : m - 1 - k = m - (k + 1) := by omega
        rw [e]
        refine ⟨(Nat.mem_divisors_prime_pow hℓ (m - 1)).2 ⟨k, by omega, rfl⟩,
          Nat.mod_lt _ (pow_pos hℓ0 _), ?_⟩
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp
        rcases Nat.lt_or_ge (k + 1) m with hkm | hkm
        · apply gcd_eq_one_of_not_dvd hℓ
          intro hdvd
          have hb2 : ¬ ℓ ∣ b₂ := not_dvd_of_gcd hℓ (by omega) (by omega) hg₂
          apply hb2
          have hX : ℓ ∣ b₁ * ℓ ^ k + b₂ := by
            have h1 := Nat.mod_add_div (b₁ * ℓ ^ k + b₂) (ℓ ^ (m - (k + 1)))
            rw [← h1]
            exact dvd_add hdvd (dvd_mul_of_dvd_left (dvd_pow_self ℓ (by omega)) _)
          exact (Nat.dvd_add_right (dvd_mul_of_dvd_right (dvd_pow_self ℓ (by omega)) _)).1 hX
        · have : m - (k + 1) = 0 := by omega
          rw [this, pow_zero, Nat.gcd_one_right]
      · have h1 : b ≡ b₁ * ℓ ^ k + b₂ [MOD ℓ ^ (m - (k + 1))] := Nat.mod_modEq _ _
        have h2 := Nat.ModEq.mul_left' (ℓ ^ (k + 2)) h1
        have e1 : ℓ ^ (k + 2) * ℓ ^ (m - (k + 1)) = ℓ ^ (m + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [e1] at h2
        have e2 : ℓ * ℓ * (b * ℓ ^ k) = ℓ ^ (k + 2) * b := by ring
        have e3 : b₁ * 1 * (ℓ ^ (k + 1) * ℓ ^ (k + 1)) + ℓ * (b₂ * ℓ ^ (k + 1)) =
            ℓ ^ (k + 2) * (b₁ * ℓ ^ k + b₂) := by ring
        rw [e2, e3]
        exact h2
  · -- `a₁ = ℓ`, so `b₁ = 0`
    subst a₁
    rw [Nat.div_self hℓ0] at hb₁
    have hb₁0 : b₁ = 0 := by omega
    subst hb₁0
    by_cases hc : 1 ≤ i ∨ ¬ ℓ ∣ b₂
    · -- cyclic: `a = ℓ^{i+1}`, `b = b₂`
      left
      refine ⟨ℓ ^ (i + 1), b₂, ?_, by ring,
        by rw [show b₂ * ℓ ^ (i + 1) = 0 * ℓ * (ℓ ^ i * ℓ ^ i) + ℓ * (b₂ * ℓ ^ i) by ring]⟩
      rw [isCoset_iff, pow_div_pow hℓ (by omega : i + 1 ≤ m + 1)]
      have e : m + 1 - (i + 1) = m - i := by omega
      rw [e]
      refine ⟨(Nat.mem_divisors_prime_pow hℓ (m + 1)).2 ⟨i + 1, by omega, rfl⟩, hb₂, ?_⟩
      rcases Nat.lt_or_ge i m with him | him
      · apply gcd_eq_one_of_not_dvd hℓ
        rcases hc with hc | hc
        · exact not_dvd_of_gcd hℓ hc (by omega) hg₂
        · exact hc
      · have : m - i = 0 := by omega
        rw [this, pow_zero, Nat.gcd_one_right]
    · -- backtrack: `i = 0`, `ℓ ∣ b₂`, `a = 1`, `b = b₂/ℓ`
      right
      push Not at hc
      obtain ⟨hi0, hdvd⟩ := hc
      have hi0' : i = 0 := by omega
      subst hi0'
      refine ⟨1, b₂ / ℓ, ?_, by ring, ?_⟩
      · rw [isCoset_iff, Nat.div_one]
        refine ⟨Nat.one_mem_divisors.2 (pow_ne_zero _ hℓ.ne_zero), ?_, by simp⟩
        rw [Nat.sub_zero] at hb₂
        rw [Nat.div_lt_iff_lt_mul hℓ0]
        have e : ℓ ^ (m - 1) * ℓ = ℓ ^ m := by rw [← pow_succ]; congr 1; omega
        rw [e]
        exact hb₂
      · have e : ℓ * ℓ * (b₂ / ℓ * 1) = ℓ * b₂ := by
          rw [mul_one, mul_assoc, Nat.mul_div_cancel' hdvd]
        rw [e, show 0 * ℓ * (ℓ ^ 0 * ℓ ^ 0) + ℓ * (b₂ * ℓ ^ 0) = ℓ * b₂ by simp]

end RH.PastExtremal.HeckeCoset

#print axioms RH.PastExtremal.HeckeCoset.compose
