import Vendor.Whole.Dec22.HartnollAdelic.SymPowerDoor

/-!
# The symmetric square of Hartnoll–Yang's wave

At a prime `p` the wave has Satake parameters `α, β`, `αβ = 1` (`RH.BilliardBound.exists_satake`). Its symmetric square has
the parameters `α², αβ = 1, β²` and the local factor `1/((1 − α²X)(1 − X)(1 − β²X))`, `X = p^{−s}`.

* `sym2Coef α β k = ∑_{i ≤ k} h_i(α², β²)`: the coefficients of that factor (`h_i = symTrace (α²) (β²) i` are those of
  `1/((1 − α²X)(1 − β²X))`, and `1/(1 − X)` sums them).
* `symTrace_even`: the wave's tower at even levels is `c_{2k+2} = h_{k+1}(α², β²) + h_k(α², β²)`.
* `shimura_local`: so `c_{2k+4} = e_{k+2} − e_k`, `c_2 = e_1`, `c_0 = e_0` with `e = sym2Coef α β`: the local form of
  `L(s, Sym² ψ) = ζ(2s) ∑ λ(n²) n^{−s}` (Shimura), the wave's Hecke eigenvalues at the squares being the symmetric square
  divided by `ζ(2s)`.
* `symTrivial_two_iff`: the trivial bound on the symmetric square, `SymTrivial p α β 2`, is `|α|⁴ ≤ p` and `|β|⁴ ≤ p`.
* `tower_le_of_symTrivial_two`: it gives `|c_k|⁴ ≤ (k + 1)⁴ p^k` at every `k`, so `|a_k|⁴ ≤ (k + 1)⁴ p^{3k}` for the Hecke
  tower and `|λ_p|⁴ ≤ 16 p³`: the exponent `¼` (Gelbart–Jacquet with Jacquet–Shalika), against `½` proved and `0` for
  Ramanujan.
* `wave_sym2`: all of it on Hartnoll–Yang's wave.

The input `SymTrivial p α β 2` at every prime is what the symmetric square being a cusp form on `GL₃` gives by
Jacquet–Shalika; the lift itself (Gelbart–Jacquet) is not in this Lean.

On the proof path: the second rung of `RH.BilliardBound.ramanujan_iff_symTrivial`, between the first (proved,
`symTrivial_one`) and the finite places of `RH.Glue.wave_adelic`.
-/

set_option autoImplicit false

namespace RH.BilliardBound

/-! ## 1. The local factor of the symmetric square -/

/-- The coefficients of the local factor of the symmetric square, `1/((1 − α²X)(1 − X)(1 − β²X))`. -/
noncomputable def sym2Coef (α β : ℂ) (k : ℕ) : ℂ := ∑ i ∈ Finset.range (k + 1), symTrace (α ^ 2) (β ^ 2) i

theorem sym2Coef_succ (α β : ℂ) (k : ℕ) :
    sym2Coef α β (k + 1) = sym2Coef α β k + symTrace (α ^ 2) (β ^ 2) (k + 1) :=
  Finset.sum_range_succ _ (k + 1)

theorem symTrace_zero (α β : ℂ) : symTrace α β 0 = 1 := by simp [symTrace]

theorem symTrace_one (α β : ℂ) : symTrace α β 1 = α + β := by simp [symTrace, Finset.sum_range_succ]

/-- The even recursion of the tower: `c_{m+4} = (μ² − 2) c_{m+2} − c_m`, `μ = α + β`. -/
theorem symTrace_add_four (α β : ℂ) (hm : α * β = 1) (m : ℕ) :
    symTrace α β (m + 4) = ((α + β) ^ 2 - 2) * symTrace α β (m + 2) - symTrace α β m := by
  have h4 := symTrace_succ_succ α β (m + 2)
  have h3 := symTrace_succ_succ α β (m + 1)
  have h2 := symTrace_succ_succ α β m
  rw [hm] at h4 h3 h2
  simp only [show m + 2 + 2 = m + 4 from rfl, show m + 2 + 1 = m + 3 from rfl,
    show m + 1 + 1 = m + 2 from rfl] at h4 h3 h2
  linear_combination h4 + (α + β) * h3 + h2

/-- **The tower at even levels**: `c_{2k+2} = h_{k+1}(α², β²) + h_k(α², β²)`. -/
theorem symTrace_even (α β : ℂ) (hm : α * β = 1) (k : ℕ) :
    symTrace α β (2 * k + 2) = symTrace (α ^ 2) (β ^ 2) (k + 1) + symTrace (α ^ 2) (β ^ 2) k := by
  have hm2 : α ^ 2 * β ^ 2 = 1 := by rw [← mul_pow, hm, one_pow]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ =>
      simp only [symTrace, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
      linear_combination hm
    | 1, _ =>
      simp only [symTrace, Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
      linear_combination (α ^ 2 + β ^ 2) * hm
    | k + 2, ih =>
      have e1 := ih (k + 1) (by omega)
      have e0 := ih k (by omega)
      have hG := symTrace_succ_succ (α ^ 2) (β ^ 2) (k + 1)
      have hG' := symTrace_succ_succ (α ^ 2) (β ^ 2) k
      have h4 := symTrace_add_four α β hm (2 * k + 2)
      rw [hm2] at hG hG'
      have hsq : (α + β) ^ 2 - 2 = α ^ 2 + β ^ 2 := by linear_combination 2 * hm
      rw [hsq] at h4
      simp only [(by ring : 2 * (k + 1) + 2 = 2 * k + 2 + 2), show k + 1 + 1 = k + 2 from rfl,
        show k + 1 + 2 = k + 3 from rfl,
        (by ring : 2 * (k + 2) + 2 = 2 * k + 2 + 4)] at e1 e0 hG hG' h4 ⊢
      rw [h4, e1, e0]
      linear_combination -hG - hG'

/-- **Shimura's identity at `p`**: with `e = sym2Coef α β`, `c_{2k+4} = e_{k+2} − e_k`. -/
theorem shimura_local (α β : ℂ) (hm : α * β = 1) (k : ℕ) :
    symTrace α β (2 * k + 4) = sym2Coef α β (k + 2) - sym2Coef α β k := by
  rw [show 2 * k + 4 = 2 * (k + 1) + 2 by ring, symTrace_even α β hm]
  show _ = sym2Coef α β (k + 1 + 1) - _
  rw [sym2Coef_succ, sym2Coef_succ]
  ring

theorem shimura_low (α β : ℂ) (hm : α * β = 1) :
    symTrace α β 0 = sym2Coef α β 0 ∧ symTrace α β 2 = sym2Coef α β 1 := by
  refine ⟨by simp [sym2Coef, symTrace], ?_⟩
  have := symTrace_even α β hm 0
  simp only [show 2 * 0 + 2 = 2 from rfl, show 0 + 1 = 1 from rfl] at this
  rw [this, show (1 : ℕ) = 0 + 1 from rfl, sym2Coef_succ]
  simp [sym2Coef]
  ring

/-! ## 2. The trivial bound on the symmetric square -/

/-- **The trivial bound on the symmetric square** is `|α|⁴ ≤ p` and `|β|⁴ ≤ p`. -/
theorem symTrivial_two_iff (p : ℕ) [Fact p.Prime] {α β : ℂ} (hm : α * β = 1) :
    SymTrivial p α β 2 ↔ ‖α‖ ^ 4 ≤ p ∧ ‖β‖ ^ 4 ≤ p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hss : √(p : ℝ) ^ 2 = p := Real.sq_sqrt hp0.le
  have hs1 : 1 ≤ √(p : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hsq : ∀ x : ℝ, 0 ≤ x → (x ≤ √(p : ℝ) ↔ x ^ 2 ≤ p) := fun x hx => Real.le_sqrt hx hp0.le
  constructor
  · intro h
    have h0 := h 0 (by norm_num)
    have h2 := h 2 le_rfl
    simp only [Nat.sub_zero, pow_zero, mul_one, Nat.sub_self, one_mul, norm_pow] at h0 h2
    refine ⟨?_, ?_⟩
    · have := (hsq _ (by positivity)).1 h0; rw [← pow_mul] at this; exact this
    · have := (hsq _ (by positivity)).1 h2; rw [← pow_mul] at this; exact this
  · rintro ⟨ha, hb⟩ j hj
    interval_cases j
    · simp only [Nat.sub_zero, pow_zero, mul_one, norm_pow]
      exact (hsq _ (by positivity)).2 (by rw [← pow_mul]; exact ha)
    · simp only [show 2 - 1 = 1 by rfl, pow_one]
      rw [hm, norm_one]; exact hs1
    · simp only [Nat.sub_self, pow_zero, one_mul, norm_pow]
      exact (hsq _ (by positivity)).2 (by rw [← pow_mul]; exact hb)

/-- **The exponent `¼`**: the trivial bound on the symmetric square gives `|c_k|⁴ ≤ (k + 1)⁴ p^k` at every `k`. -/
theorem tower_le_of_symTrivial_two (p : ℕ) [Fact p.Prime] {α β : ℂ} (hm : α * β = 1) (h : SymTrivial p α β 2)
    (k : ℕ) : ‖symTrace α β k‖ ^ 4 ≤ ((k : ℝ) + 1) ^ 4 * (p : ℝ) ^ k := by
  obtain ⟨ha, hb⟩ := (symTrivial_two_iff p hm).1 h
  set t : ℕ → ℝ := fun j => ‖α ^ (k - j) * β ^ j‖ with ht
  have ht4 : ∀ j ∈ Finset.range (k + 1), t j ^ 4 ≤ (p : ℝ) ^ k := by
    intro j hj
    rw [Finset.mem_range] at hj
    simp only [ht, norm_mul, norm_pow]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (k - j) 4, mul_comm j 4, pow_mul, pow_mul]
    calc (‖α‖ ^ 4) ^ (k - j) * (‖β‖ ^ 4) ^ j ≤ (p : ℝ) ^ (k - j) * (p : ℝ) ^ j :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) ha _) (pow_le_pow_left₀ (by positivity) hb _)
            (by positivity) (by positivity)
      _ = (p : ℝ) ^ k := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hsum : ‖symTrace α β k‖ ≤ ∑ j ∈ Finset.range (k + 1), t j := norm_sum_le _ _
  have hpow := pow_sum_le_card_mul_sum_pow (s := Finset.range (k + 1)) (f := t)
    (fun j _ => norm_nonneg _) 3
  rw [Finset.card_range] at hpow
  calc ‖symTrace α β k‖ ^ 4 ≤ (∑ j ∈ Finset.range (k + 1), t j) ^ 4 :=
        pow_le_pow_left₀ (norm_nonneg _) hsum 4
    _ ≤ ((k + 1 : ℕ) : ℝ) ^ 3 * ∑ j ∈ Finset.range (k + 1), t j ^ 4 := hpow
    _ ≤ ((k + 1 : ℕ) : ℝ) ^ 3 * ∑ _j ∈ Finset.range (k + 1), (p : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum ht4) (by positivity)
    _ = ((k : ℝ) + 1) ^ 4 * (p : ℝ) ^ k := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-! ## 3. On the wave -/

/-- **The symmetric square of Hartnoll–Yang's wave**: at every prime its Satake parameters give the local factor of the
symmetric square, whose coefficients are tied to the wave's tower at even levels by Shimura's identity; and the trivial
bound on the symmetric square gives the Hecke tower `|a_k|⁴ ≤ (k + 1)⁴ p^{3k}`, in particular `|λ_p|⁴ ≤ 16 p³`. -/
theorem wave_sym2 : ∃ (ψ : ℂ → ℂ) (lam : ℕ → ℂ),
    (∀ p : ℕ, p.Prime → ∀ z : UpperHalfPlane,
      ψ (p * z) + ∑ j ∈ Finset.range p, ψ ((z + j) / p) = lam p * ψ z) ∧
    (∀ p : ℕ, p.Prime → (lam p).im = 0) ∧
    ∀ (p : ℕ) [Fact p.Prime], ∃ α β : ℂ, α + β = (((lam p).re / √(p : ℝ) : ℝ) : ℂ) ∧ α * β = 1 ∧
      (∀ k, ((towerC p (lam p).re (2 * k + 4) : ℝ) : ℂ) = sym2Coef α β (k + 2) - sym2Coef α β k) ∧
      (SymTrivial p α β 2 ↔ ‖α‖ ^ 4 ≤ p ∧ ‖β‖ ^ 4 ≤ p) ∧
      (SymTrivial p α β 2 → ∀ k,
        |RH.BoostRotation.heckePow p (lam p).re k| ^ 4 ≤ ((k : ℝ) + 1) ^ 4 * (p : ℝ) ^ (3 * k)) := by
  obtain ⟨ψ, -, lam, -, -, -, -, -, -, -, -, -, hp, hreal, -⟩ := exists_hecke_wave_bound
  refine ⟨ψ, lam, hp, hreal, fun p _ => ?_⟩
  obtain ⟨α, β, hs, hm⟩ := exists_satake ((lam p).re / √(p : ℝ))
  have hT := towerC_eq_symTrace p (lam p).re hs hm
  refine ⟨α, β, hs, hm, fun k => by rw [hT]; exact shimura_local α β hm k, symTrivial_two_iff p hm, ?_⟩
  intro h k
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs0 : 0 < √(p : ℝ) := Real.sqrt_pos.2 hp0
  have hc := tower_le_of_symTrivial_two p hm h k
  rw [← hT, Complex.norm_real, Real.norm_eq_abs] at hc
  have ha : RH.BoostRotation.heckePow p (lam p).re k = √(p : ℝ) ^ k * towerC p (lam p).re k := by
    unfold towerC; field_simp
  have hs4 : √(p : ℝ) ^ 4 = (p : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hp0.le]
  rw [ha, abs_mul, abs_pow, abs_of_pos hs0, mul_pow, ← pow_mul, mul_comm k 4, pow_mul, hs4]
  calc ((p : ℝ) ^ 2) ^ k * |towerC p (lam p).re k| ^ 4
      ≤ ((p : ℝ) ^ 2) ^ k * (((k : ℝ) + 1) ^ 4 * (p : ℝ) ^ k) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = ((k : ℝ) + 1) ^ 4 * ((p : ℝ) ^ (2 * k) * (p : ℝ) ^ k) := by rw [pow_mul]; ring
    _ = ((k : ℝ) + 1) ^ 4 * (p : ℝ) ^ (3 * k) := by rw [← pow_add, show 2 * k + k = 3 * k by ring]

end RH.BilliardBound
