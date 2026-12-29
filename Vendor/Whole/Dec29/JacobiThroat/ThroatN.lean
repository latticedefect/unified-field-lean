import Vendor.Whole.Dec29.JacobiThroat.JacobiThroat

/-!
# The throat tower up the ladder of number systems: integers, Gaussian integers, quaternions, octonions

Tom, 2026-12-29: "intergrater, gausian, quaterions, octonaians". `JacobiThroat.lean` closes the bridge's `jacobi_throat`: the Jacobi
tower `b_m = √(m(m − ½))` converges to the throat `1/√cosh u = ⟨ξ|U_u|ξ⟩` of the one-dimensional Gaussian. The tree has the throat of
the `n`-dimensional Gaussian too, `⟨ξ_n|U_u|ξ_n⟩ = (1/√cosh u)^n` (`RH.Thesis.Throat.throatN_vendored`), and the ladder of number
systems of rank `1, 2, 4, 8` (`docs/record/the-step.md`: the integers, the Gaussian integers, the Hurwitz quaternions, the octavians).

* `bR n m = √(m(m − 1 + n/2))`, `jacobiR n N`, `towerR n`: the Jacobi tower of rank `n`, the discrete series of `su(1,1)` of Bargmann
  index `n/4`. `jacobiR_one`: at rank 1 it is the bridge's tower.
* `FR n m u = c_m i^m tanh(u)^m (1/√cosh u)^n` solves `F' = i J F` (**`hasDerivAt_FR`**); `cR_sq_le`: `c_m² ≤ (m + 1)^n`, by Bernoulli.
* **`norm_evolutionR_sub_le`**: `‖e^{iuJ_N} e₀ − F^N(u)‖ ≤ |u| (n + 1) 2^n (N + 1)^{n+1} tanh(|u|)^{N+1}`.
* **`jacobi_throatR`**: for every rank `n ≥ 1`, `⟨e₀, e^{iuJ_N} e₀⟩ → ⟨ξ_n|U_u|ξ_n⟩ = (1/√cosh u)^n`.
* **The four rungs.** `throat_integers` (`b_m = √(m(m − ½))`, limit `sech(u)^{1/2}`), **`throat_gaussian`** (`b_m = m`, limit `sech u`),
  **`throat_hurwitz`** (`b_m = √(m(m + 1))`, limit `sech² u`), **`throat_octavian`** (`b_m = √(m(m + 3))`, limit `sech⁴ u`).

**What it says.** The rank of the number system is the dimension of the Gaussian whose dilation the tower carries, and twice the
Bargmann index: `n/2 = ½, 1, 2, 4` is the weight of the rung's theta series (`θ`, `θ²`, `θ⁴`, and `E₄` for `E₈`, `thetaE8MF_eq_E4`).
That coincidence of weights is the oscillator representation: the `n`-dimensional Gaussian is its lowest vector of weight `n/4`, and it
is the same vector whose lattice sum is the theta series. Not a Lean statement here; the Lean is the towers.

**Triviality check.** `jacobiR n N` is defined from `bR n` alone; `(1/√cosh)^n` enters only as the `0`-th coordinate of a vector whose
derivative is checked against `J_N`. At rank 2 the tower is the Jacobi matrix of the weight `sech(πt/2)`, at rank 4 of `t/sinh(πt/2)`-type
weights; neither identification is proved here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.JacobiThroat

open scoped InnerProductSpace
open Filter Topology RH.HilbertPolya

attribute [local instance] ratAlg

/-! ## 1. The tower of rank `n` -/

/-- The off-diagonal of rank `n`: `b_m = √(m(m − 1 + n/2))`, the discrete series of `su(1,1)` of Bargmann index `n/4`. -/
def bR (n m : ℕ) : ℝ := √((m : ℝ) * ((m : ℝ) - 1 + (n : ℝ) / 2))

/-- The Jacobi matrix of rank `n`, cut at `N`. -/
def jacobiR (n N : ℕ) : E →L[ℂ] E :=
  ∑ k ∈ Finset.range N, ((bR n (k + 1) : ℝ) : ℂ) • (shiftUp k + star (shiftUp k))

theorem jacobiR_selfAdjoint (n N : ℕ) : IsSelfAdjoint (jacobiR n N) :=
  combo_selfAdjoint shiftUp (fun k => bR n (k + 1)) N

/-- The tower of rank `n`. -/
def towerR (n : ℕ) : Tower E := ⟨jacobiR n, jacobiR_selfAdjoint n⟩

theorem evolutionR_coe (n N : ℕ) (t : ℝ) :
    ((towerR n).evolution N t : E →L[ℂ] E) = NormedSpace.exp (Complex.I • ((t : ℂ) • jacobiR n N)) :=
  selfAdjoint.expUnitary_coe _

theorem bR_one (m : ℕ) : bR 1 m = b m := by
  rw [bR, b]
  congr 1
  push_cast
  ring

/-- **At rank 1 the tower is the bridge's.** -/
theorem jacobiR_one : jacobiR 1 = jacobi := by
  funext N
  simp only [jacobiR, jacobi, bR_one]

theorem bR_zero (n : ℕ) : bR n 0 = 0 := by simp [bR]

theorem bR_nonneg (n m : ℕ) : 0 ≤ bR n m := Real.sqrt_nonneg _

theorem bR_succ_sq (n m : ℕ) : bR n (m + 1) ^ 2 = (m + 1) * (m + n / 2) := by
  rw [bR, show (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1 + (n : ℝ) / 2)) = ((m : ℝ) + 1) * ((m : ℝ) + n / 2) by push_cast; ring,
    Real.sq_sqrt (by positivity)]

theorem bR_succ_le (n m : ℕ) : bR n (m + 1) ≤ (n + 1) * (m + 1) := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hsq : bR n (m + 1) ^ 2 ≤ (((n : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2 := by
    rw [bR_succ_sq]
    nlinarith [mul_nonneg hm hn, mul_nonneg (mul_nonneg hm hn) hn, sq_nonneg (n : ℝ), mul_nonneg hm (sq_nonneg (n : ℝ))]
  exact (pow_le_pow_iff_left₀ (bR_nonneg n (m + 1)) (by positivity) two_ne_zero).1 hsq

/-- The rank-2 tower is the integers: `b_m = m`. -/
theorem bR_two (m : ℕ) : bR 2 m = m := by
  rw [bR, show ((m : ℝ) * ((m : ℝ) - 1 + ((2 : ℕ) : ℝ) / 2)) = (m : ℝ) ^ 2 by push_cast; ring, Real.sqrt_sq m.cast_nonneg]

theorem bR_four (m : ℕ) : bR 4 m = √((m : ℝ) * (m + 1)) := by
  rw [bR]; congr 1; push_cast; ring

theorem bR_eight (m : ℕ) : bR 8 m = √((m : ℝ) * (m + 3)) := by
  rw [bR]; congr 1; push_cast; ring

/-! ## 2. Coordinates -/

theorem jacobiR_apply (n N : ℕ) (x : E) (j : ℕ) :
    (jacobiR n N x : ℕ → ℂ) j = (if j < N then (bR n (j + 1) : ℂ) * (x : ℕ → ℂ) (j + 1) else 0) +
      (if 1 ≤ j ∧ j ≤ N then (bR n j : ℂ) * (x : ℕ → ℂ) (j - 1) else 0) := by
  have h1 : ∀ k, ((bR n (k + 1) : ℝ) : ℂ) * ((x : ℕ → ℂ) (k + 1) * (if j = k then 1 else 0) + (x : ℕ → ℂ) k * (if j = k + 1 then 1 else 0)) =
      (if j = k then (bR n (j + 1) : ℂ) * (x : ℕ → ℂ) (j + 1) else 0) + (if j + 1 = k + 1 + 1 - 1 + 1 - 1 then 0 else 0) +
        (if j = k + 1 then (bR n j : ℂ) * (x : ℕ → ℂ) (j - 1) else 0) := by
    intro k
    rcases eq_or_ne j k with rfl | h
    · simp
    · rcases eq_or_ne j (k + 1) with rfl | h'
      · simp
      · simp [h, h']
  simp only [jacobiR, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, shiftUp_apply,
    star_shiftUp_apply, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, lp.coeFn_add, Pi.add_apply, Pi.smul_apply, e_apply,
    smul_eq_mul]
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [ite_self, Finset.sum_const_zero, add_zero]
  congr 1
  · rw [Finset.sum_ite_eq]
    simp [Finset.mem_range]
  · rcases j with _ | j
    · simp
    · have : (∑ k ∈ Finset.range N, if j + 1 = k + 1 then (bR n (j + 1) : ℂ) * (x : ℕ → ℂ) (j + 1 - 1) else 0) =
          if j < N then (bR n (j + 1) : ℂ) * (x : ℕ → ℂ) j else 0 := by
        simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq, Finset.mem_range, Nat.add_sub_cancel]
      rw [this]
      by_cases hj : j < N
      · rw [if_pos hj, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel]
      · rw [if_neg hj, if_neg (by omega)]


/-! ## 3. The coherent state of rank `n` -/

/-- `c_m = b₁ ⋯ b_m / m!` at rank `n`. -/
def cR (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => cR n m * bR n (m + 1) / (m + 1)

/-- `tanh(u)^m (1/√cosh u)^n`. -/
def gR (n m : ℕ) (u : ℝ) : ℝ := Real.tanh u ^ m * (√(Real.cosh u))⁻¹ ^ n

/-- The `m`-th coordinate of the coherent state of rank `n`. -/
def FR (n m : ℕ) (u : ℝ) : ℂ := (cR n m : ℂ) * Complex.I ^ m * (gR n m u : ℂ)

theorem cR_nonneg (n : ℕ) : ∀ m, 0 ≤ cR n m
  | 0 => zero_le_one
  | m + 1 => div_nonneg (mul_nonneg (cR_nonneg n m) (bR_nonneg _ _)) (by positivity)

theorem cR_succ (n m : ℕ) : bR n (m + 1) * cR n m = cR n (m + 1) * (m + 1) := by
  show _ = cR n m * bR n (m + 1) / (m + 1) * (m + 1)
  field_simp

theorem cR_succ_succ (n m : ℕ) : 2 * (bR n (m + 1 + 1) * cR n (m + 1 + 1)) = cR n (m + 1) * (2 * m + 2 + n) := by
  show 2 * (bR n (m + 1 + 1) * (cR n (m + 1) * bR n (m + 1 + 1) / ((m + 1 : ℕ) + 1))) = _
  have h := bR_succ_sq n (m + 1)
  push_cast at h ⊢
  field_simp
  rw [h]
  ring

/-- **`c_m² ≤ (m + 1)^n`**, by Bernoulli's inequality. -/
theorem cR_sq_le (n : ℕ) : ∀ m, cR n m ^ 2 ≤ ((m : ℝ) + 1) ^ n
  | 0 => by simp [cR]
  | m + 1 => by
      have ih := cR_sq_le n m
      have hA : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hn : (0 : ℝ) ≤ n := n.cast_nonneg
      have hc : cR n (m + 1) ^ 2 = cR n m ^ 2 * (((m : ℝ) + n / 2) / ((m : ℝ) + 1)) := by
        show (cR n m * bR n (m + 1) / (m + 1)) ^ 2 = _
        rw [div_pow, mul_pow, bR_succ_sq]
        field_simp
      have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / ((m : ℝ) + 1) by
        have : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
        linarith) n
      have hpow : ((m : ℝ) + 1) ^ n * (1 + 1 / ((m : ℝ) + 1)) ^ n = ((m : ℝ) + 1 + 1) ^ n := by
        rw [← mul_pow]
        congr 1
        field_simp
      have hfrac : ((m : ℝ) + n / 2) / ((m : ℝ) + 1) ≤ 1 + n * (1 / ((m : ℝ) + 1)) := by
        rw [show 1 + (n : ℝ) * (1 / ((m : ℝ) + 1)) = ((m : ℝ) + 1 + n) / ((m : ℝ) + 1) by field_simp]
        gcongr <;> linarith
      push_cast
      rw [hc]
      calc cR n m ^ 2 * (((m : ℝ) + n / 2) / ((m : ℝ) + 1)) ≤ ((m : ℝ) + 1) ^ n * (((m : ℝ) + n / 2) / ((m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right ih (by positivity)
        _ ≤ ((m : ℝ) + 1) ^ n * (1 + n * (1 / ((m : ℝ) + 1))) := mul_le_mul_of_nonneg_left hfrac (by positivity)
        _ ≤ ((m : ℝ) + 1) ^ n * (1 + 1 / ((m : ℝ) + 1)) ^ n := mul_le_mul_of_nonneg_left hbern (by positivity)
        _ = _ := hpow

theorem cR_le (n m : ℕ) : cR n m ≤ ((m : ℝ) + 1) ^ n := by
  have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ n := one_le_pow₀ (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
  have h2 := cR_sq_le n m
  have h3 := cR_nonneg n m
  nlinarith

theorem hasDerivAt_gR (n m : ℕ) (u : ℝ) :
    HasDerivAt (gR n m) ((m * Real.tanh u ^ (m - 1) - (m + n / 2) * Real.tanh u ^ (m + 1)) * (√(Real.cosh u))⁻¹ ^ n) u := by
  have hc := Real.cosh_pos u
  have hs : 0 < √(Real.cosh u) := Real.sqrt_pos.2 hc
  have hsq : HasDerivAt (fun x => √(Real.cosh x)) (Real.sinh u / (2 * √(Real.cosh u))) u :=
    (Real.hasDerivAt_cosh u).sqrt hc.ne'
  have h := ((hasDerivAt_tanh u).pow m).mul ((hsq.inv hs.ne').pow n)
  have hsinh : Real.sinh u = Real.tanh u * Real.cosh u := by rw [Real.tanh_eq_sinh_div_cosh]; field_simp
  have hss : Real.cosh u = √(Real.cosh u) ^ 2 := (Real.sq_sqrt hc.le).symm
  have e : gR n m = fun x => Real.tanh x ^ m * (√(Real.cosh x))⁻¹ ^ n := rfl
  rw [e]
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply, Pi.inv_apply]
  rw [hsinh]
  generalize Real.tanh u = t at *
  generalize hS : √(Real.cosh u) = S at *
  rw [hss]
  have hS0 : S ≠ 0 := hs.ne'
  rcases m with _ | k <;> rcases n with _ | l
  · simp
  · simp only [Nat.add_sub_cancel]
    push_cast
    simp only [inv_pow]
    field_simp
    ring
  · simp only [Nat.add_sub_cancel]
    push_cast
    simp only [inv_pow]
    field_simp
    ring
  · simp only [Nat.add_sub_cancel]
    push_cast
    simp only [inv_pow]
    field_simp
    ring

/-- **The coherent state of rank `n` solves the evolution equation.** -/
theorem hasDerivAt_FR (n m : ℕ) (u : ℝ) :
    HasDerivAt (FR n m) (Complex.I * ((bR n m : ℂ) * FR n (m - 1) u + (bR n (m + 1) : ℂ) * FR n (m + 1) u)) u := by
  have h := ((hasDerivAt_gR n m u).ofReal_comp).const_mul ((cR n m : ℂ) * Complex.I ^ m)
  refine h.congr_deriv ?_
  symm
  rcases m with _ | k
  · have hc0 : cR n 0 = 1 := rfl
    have hc1 : cR n 1 = bR n 1 := by simp [cR]
    have e1 : 2 * (bR n 1 * cR n 1) = n := by
      have h1 := bR_succ_sq n 0
      simp only [Nat.cast_zero, zero_add, one_mul] at h1
      rw [hc1, ← sq, h1]
      ring
    have h0 : 2 * ((bR n 1 : ℂ) * (cR n 1 : ℂ)) = n := by exact_mod_cast e1
    simp only [FR, gR, bR_zero, hc0, Nat.zero_sub, zero_add, pow_zero, pow_one, Nat.cast_zero]
    push_cast
    linear_combination (Complex.I ^ 2 * (Complex.tanh (u : ℂ) * ((√(Real.cosh u) : ℂ))⁻¹ ^ n) / 2) * h0 +
      ((n : ℂ) * (Complex.tanh (u : ℂ) * ((√(Real.cosh u) : ℂ))⁻¹ ^ n) / 2) * Complex.I_sq
  · have h1 : ((bR n (k + 1) : ℝ) : ℂ) * (cR n k : ℂ) = (cR n (k + 1) : ℂ) * ((k : ℂ) + 1) := by exact_mod_cast cR_succ n k
    have h2 : 2 * (((bR n (k + 1 + 1) : ℝ) : ℂ) * (cR n (k + 1 + 1) : ℂ)) = (cR n (k + 1) : ℂ) * (2 * (k : ℂ) + 2 + n) := by
      exact_mod_cast cR_succ_succ n k
    simp only [FR, gR, Nat.add_sub_cancel]
    push_cast
    linear_combination (Complex.I * Complex.I ^ k * (Complex.tanh (u : ℂ) ^ k * ((√(Real.cosh u) : ℂ))⁻¹ ^ n)) * h1 +
      (Complex.I * Complex.I ^ k * (Complex.tanh (u : ℂ) ^ (k + 1 + 1) * ((√(Real.cosh u) : ℂ))⁻¹ ^ n) * Complex.I ^ 2 / 2) * h2 +
      (Complex.I * Complex.I ^ k * (Complex.tanh (u : ℂ) ^ (k + 1 + 1) * ((√(Real.cosh u) : ℂ))⁻¹ ^ n) * (cR n (k + 1) : ℂ) *
        ((k : ℂ) + 1 + n / 2)) * Complex.I_sq

/-! ## 4. The cut coherent state -/

/-- The coherent state of rank `n` cut at `N`. -/
def FNR (n N : ℕ) (u : ℝ) : E := ∑ m ∈ Finset.range (N + 1), FR n m u • e m

theorem FNR_apply (n N : ℕ) (u : ℝ) (j : ℕ) : (FNR n N u : ℕ → ℂ) j = if j ≤ N then FR n j u else 0 := by
  simp only [FNR, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, e_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem FNR_zero (n N : ℕ) : FNR n N 0 = e 0 := by
  apply lp.ext
  funext j
  rw [FNR_apply, e_apply]
  rcases j with _ | j
  · simp [FR, gR, cR]
  · simp [FR, gR]

theorem hasDerivAt_FNR (n N : ℕ) (u : ℝ) :
    HasDerivAt (FNR n N) (Complex.I • jacobiR n N (FNR n N u) + (Complex.I * (bR n (N + 1) : ℂ) * FR n (N + 1) u) • e N) u := by
  have h : HasDerivAt (FNR n N) (∑ m ∈ Finset.range (N + 1),
      (Complex.I * ((bR n m : ℂ) * FR n (m - 1) u + (bR n (m + 1) : ℂ) * FR n (m + 1) u)) • e m) u := by
    unfold FNR
    exact HasDerivAt.fun_sum fun m _ => (hasDerivAt_FR n m u).smul_const (e m)
  convert h using 1
  apply lp.ext
  funext j
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, lp.coeFn_add, Pi.add_apply, Pi.smul_apply, e_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, jacobiR_apply, FNR_apply]
  by_cases hjN : j < N
  · rw [if_pos hjN, if_pos (show j + 1 ≤ N by omega), if_neg (show j ≠ N by omega), if_pos (show j < N + 1 by omega)]
    rcases j with _ | j
    · rw [if_neg (by omega), bR_zero]
      push_cast
      ring
    · rw [if_pos ⟨by omega, by omega⟩, if_pos (show j + 1 - 1 ≤ N by omega)]
      ring
  · rw [if_neg hjN]
    by_cases hj : j = N
    · subst hj
      rw [if_pos rfl, if_pos (show j < j + 1 by omega)]
      rcases j with _ | j
      · rw [if_neg (by omega), bR_zero]
        push_cast
        ring
      · rw [if_pos ⟨by omega, le_rfl⟩, if_pos (show j + 1 - 1 ≤ j + 1 by omega)]
        ring
    · rw [if_neg (by omega), if_neg hj, if_neg (show ¬ j < N + 1 by omega)]
      simp


/-! ## 5. Duhamel -/

theorem expR_eq_evolution (n N : ℕ) (s : ℝ) :
    NormedSpace.exp ((s : ℂ) • ((-Complex.I) • jacobiR n N)) = ((towerR n).evolution N (-s) : E →L[ℂ] E) := by
  rw [evolutionR_coe, smul_smul, smul_smul]
  congr 2
  push_cast
  ring

theorem expR_evolution (n N : ℕ) (u : ℝ) (v : E) :
    NormedSpace.exp ((u : ℂ) • ((-Complex.I) • jacobiR n N)) (((towerR n).evolution N u : E →L[ℂ] E) v) = v := by
  have hc : Commute ((u : ℂ) • ((-Complex.I) • jacobiR n N)) (Complex.I • ((u : ℂ) • jacobiR n N)) :=
    ((((Commute.refl (jacobiR n N)).smul_left (-Complex.I)).smul_left (u : ℂ)).smul_right (u : ℂ)).smul_right Complex.I
  rw [evolutionR_coe, ← ContinuousLinearMap.mul_apply, ← NormedSpace.exp_add_of_commute hc]
  have h0 : (u : ℂ) • ((-Complex.I) • jacobiR n N) + Complex.I • ((u : ℂ) • jacobiR n N) = 0 := by
    rw [smul_smul, smul_smul, ← add_smul]
    simp [mul_comm]
  rw [h0, NormedSpace.exp_zero, ContinuousLinearMap.one_apply]

theorem hasDerivAt_WR (n N : ℕ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • ((-Complex.I) • jacobiR n N)) (FNR n N s))
      (NormedSpace.exp ((s : ℂ) • ((-Complex.I) • jacobiR n N)) ((Complex.I * (bR n (N + 1) : ℂ) * FR n (N + 1) s) • e N)) s := by
  have hA : HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • ((-Complex.I) • jacobiR n N)))
      (NormedSpace.exp ((s : ℂ) • ((-Complex.I) • jacobiR n N)) * ((-Complex.I) • jacobiR n N)) s := by
    have hof : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 s := by
      have h0 := (hasDerivAt_id s).ofReal_comp
      rwa [Complex.ofReal_one] at h0
    have h1 := (hasDerivAt_exp_smul_const ((-Complex.I) • jacobiR n N) (s : ℂ)).scomp s hof
    rw [one_smul] at h1
    exact h1
  have hR : HasDerivAt (fun s : ℝ => (NormedSpace.exp ((s : ℂ) • ((-Complex.I) • jacobiR n N))).restrictScalars ℝ)
      ((NormedSpace.exp ((s : ℂ) • ((-Complex.I) • jacobiR n N)) * ((-Complex.I) • jacobiR n N)).restrictScalars ℝ) s :=
    (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hA
  have h := hR.clm_apply (hasDerivAt_FNR n N s)
  refine h.congr_deriv ?_
  simp only [ContinuousLinearMap.coe_restrictScalars']
  rw [ContinuousLinearMap.mul_apply, ← map_add]
  congr 1
  rw [ContinuousLinearMap.smul_apply, neg_smul, neg_add_cancel_left]

/-- **Duhamel's bound at rank `n`**: `‖e^{iuJ_N} e₀ − F^N(u)‖ ≤ |u| (n + 1) 2^n (N + 1)^{n+1} tanh(|u|)^{N+1}`. -/
theorem norm_evolutionR_sub_le (n N : ℕ) (u : ℝ) :
    ‖((towerR n).evolution N u : E →L[ℂ] E) (e 0) - FNR n N u‖ ≤
      |u| * ((n + 1) * 2 ^ n * (((N : ℝ) + 1) ^ (n + 1) * Real.tanh |u| ^ (N + 1))) := by
  set C := ((n : ℝ) + 1) * 2 ^ n * (((N : ℝ) + 1) ^ (n + 1) * Real.tanh |u| ^ (N + 1)) with hC
  have hN0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have hcN : cR n (N + 1) ≤ 2 ^ n * ((N : ℝ) + 1) ^ n := by
    refine (cR_le n (N + 1)).trans ?_
    rw [← mul_pow]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) n
  have bound : ∀ x ∈ Set.uIcc 0 u,
      ‖NormedSpace.exp ((x : ℂ) • ((-Complex.I) • jacobiR n N)) ((Complex.I * (bR n (N + 1) : ℂ) * FR n (N + 1) x) • e N)‖ ≤ C := by
    intro x hx
    have hxu : |x| ≤ |u| := by
      rcases Set.mem_uIcc.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact abs_le.2 ⟨by linarith [neg_abs_le u, abs_nonneg u], by linarith [le_abs_self u, abs_nonneg u]⟩
    rw [expR_eq_evolution, Unitary.norm_map, norm_smul, norm_e, mul_one, FR, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I,
      norm_pow, Complex.norm_I, one_pow, one_mul, mul_one, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (bR_nonneg _ _), abs_of_nonneg (cR_nonneg _ _), gR, abs_mul, abs_pow,
      abs_pow, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    have hs1 : 1 ≤ √(Real.cosh x) := Real.one_le_sqrt.2 (Real.one_le_cosh x)
    have hSn : (√(Real.cosh x))⁻¹ ^ n ≤ 1 := pow_le_one₀ (inv_nonneg.2 (Real.sqrt_nonneg _)) (inv_le_one_of_one_le₀ hs1)
    have hSn0 : 0 ≤ (√(Real.cosh x))⁻¹ ^ n := pow_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) n
    have ht := abs_tanh_le hxu
    have htp : |Real.tanh x| ^ (N + 1) ≤ Real.tanh |u| ^ (N + 1) := pow_le_pow_left₀ (abs_nonneg _) ht _
    have hb := bR_succ_le n N
    have hc0 := cR_nonneg n (N + 1)
    have hq : |Real.tanh x| ^ (N + 1) * (√(Real.cosh x))⁻¹ ^ n ≤ Real.tanh |u| ^ (N + 1) :=
      (mul_le_of_le_one_right (by positivity) hSn).trans htp
    calc bR n (N + 1) * (cR n (N + 1) * (|Real.tanh x| ^ (N + 1) * (√(Real.cosh x))⁻¹ ^ n))
        ≤ ((n + 1) * (N + 1)) * ((2 ^ n * ((N : ℝ) + 1) ^ n) * Real.tanh |u| ^ (N + 1)) :=
          mul_le_mul hb (mul_le_mul hcN hq (by positivity) (by positivity)) (by positivity) (by positivity)
      _ = C := by rw [hC]; ring
  have hW := (convex_uIcc 0 u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => NormedSpace.exp ((s : ℂ) • ((-Complex.I) • jacobiR n N)) (FNR n N s))
    (fun x _ => (hasDerivAt_WR n N x).hasDerivWithinAt) bound Set.left_mem_uIcc Set.right_mem_uIcc
  have hW0 : NormedSpace.exp (((0 : ℝ) : ℂ) • ((-Complex.I) • jacobiR n N)) (FNR n N 0) = e 0 := by
    rw [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, ContinuousLinearMap.one_apply, FNR_zero]
  calc ‖((towerR n).evolution N u : E →L[ℂ] E) (e 0) - FNR n N u‖
      = ‖NormedSpace.exp ((u : ℂ) • ((-Complex.I) • jacobiR n N)) (((towerR n).evolution N u : E →L[ℂ] E) (e 0) - FNR n N u)‖ := by
        rw [expR_eq_evolution, Unitary.norm_map]
    _ = ‖e 0 - NormedSpace.exp ((u : ℂ) • ((-Complex.I) • jacobiR n N)) (FNR n N u)‖ := by rw [map_sub, expR_evolution]
    _ = ‖NormedSpace.exp ((u : ℂ) • ((-Complex.I) • jacobiR n N)) (FNR n N u) -
          NormedSpace.exp (((0 : ℝ) : ℂ) • ((-Complex.I) • jacobiR n N)) (FNR n N 0)‖ := by rw [hW0, norm_sub_rev]
    _ ≤ C * ‖u - 0‖ := hW
    _ = |u| * C := by rw [sub_zero, Real.norm_eq_abs, mul_comm]

/-! ## 6. The limit, and the four rungs -/

/-- **The tower of rank `n` converges to the throat of the `n`-dimensional Gaussian**, in closed form. -/
theorem jacobi_throatR_closed (n : ℕ) (u : ℝ) :
    Tendsto (fun N => ⟪e 0, ((towerR n).evolution N u : E →L[ℂ] E) (e 0)⟫_ℂ) atTop
      (𝓝 (((√(Real.cosh u))⁻¹ ^ n : ℝ) : ℂ)) := by
  have hF0 : ∀ N, ⟪e 0, FNR n N u⟫_ℂ = (((√(Real.cosh u))⁻¹ ^ n : ℝ) : ℂ) := fun N => by
    rw [inner_e, FNR_apply, if_pos (Nat.zero_le _)]
    simp [FR, gR, cR]
  have hr0 : 0 ≤ Real.tanh |u| := tanh_nonneg (abs_nonneg u)
  have hr1 : abs (Real.tanh |u|) < 1 := by rw [abs_of_nonneg hr0]; exact Real.tanh_lt_one |u|
  have hlim : Tendsto (fun N : ℕ => |u| * ((n + 1) * 2 ^ n * (((N : ℝ) + 1) ^ (n + 1) * Real.tanh |u| ^ (N + 1)))) atTop (𝓝 0) := by
    have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (n + 1) hr1).comp (tendsto_add_atTop_nat 1)
    have h2 := h.const_mul (|u| * ((n + 1) * 2 ^ n))
    rw [mul_zero] at h2
    refine h2.congr fun N => ?_
    simp only [Function.comp_apply]
    push_cast
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hlim
  rw [← hF0 N, ← inner_sub_right]
  calc ‖⟪e 0, ((towerR n).evolution N u : E →L[ℂ] E) (e 0) - FNR n N u⟫_ℂ‖
      ≤ ‖e 0‖ * ‖((towerR n).evolution N u : E →L[ℂ] E) (e 0) - FNR n N u‖ := norm_inner_le_norm _ _
    _ ≤ _ := by rw [norm_e, one_mul]; exact norm_evolutionR_sub_le n N u

/-- **At every rank**, the ground coefficient of the tower tends to `⟨ξ_n|U_u|ξ_n⟩`, the throat of the `n`-dimensional Gaussian. -/
theorem jacobi_throatR (n : ℕ) (u : ℝ) :
    Tendsto (fun N => ⟪e 0, ((towerR n).evolution N u : E →L[ℂ] E) (e 0)⟫_ℂ) atTop
      (𝓝 ((∫ v : Fin n → ℝ, RH.Thesis.Throat.dilateN n 0 v * RH.Thesis.Throat.dilateN n u v : ℝ) : ℂ)) := by
  rw [RH.Thesis.Throat.throatN_vendored, one_div]
  exact jacobi_throatR_closed n u

/-- **Rank 1, the integers**: the bridge's tower, limit `sech(u)^{1/2}`. -/
theorem throat_integers (u : ℝ) :
    Tendsto (fun N => ⟪e 0, (jacobiTower.evolution N u : E →L[ℂ] E) (e 0)⟫_ℂ) atTop (𝓝 (((√(Real.cosh u))⁻¹ : ℝ) : ℂ)) := by
  rw [← one_div]
  exact jacobi_throat_closed u

/-- **Rank 2, the Gaussian integers**: `b_m = m`, limit `sech u`. -/
theorem throat_gaussian (u : ℝ) :
    (∀ m, bR 2 m = m) ∧ Tendsto (fun N => ⟪e 0, ((towerR 2).evolution N u : E →L[ℂ] E) (e 0)⟫_ℂ) atTop
      (𝓝 (((Real.cosh u)⁻¹ : ℝ) : ℂ)) := by
  refine ⟨bR_two, ?_⟩
  have h := jacobi_throatR_closed 2 u
  rwa [inv_pow, Real.sq_sqrt (Real.cosh_pos u).le] at h

/-- **Rank 4, the Hurwitz quaternions**: `b_m = √(m(m + 1))`, limit `sech² u`. -/
theorem throat_hurwitz (u : ℝ) :
    (∀ m, bR 4 m = √((m : ℝ) * (m + 1))) ∧ Tendsto (fun N => ⟪e 0, ((towerR 4).evolution N u : E →L[ℂ] E) (e 0)⟫_ℂ) atTop
      (𝓝 (((Real.cosh u)⁻¹ ^ 2 : ℝ) : ℂ)) := by
  refine ⟨bR_four, ?_⟩
  have h := jacobi_throatR_closed 4 u
  rwa [show (√(Real.cosh u))⁻¹ ^ 4 = ((√(Real.cosh u))⁻¹ ^ 2) ^ 2 by ring, inv_pow, Real.sq_sqrt (Real.cosh_pos u).le] at h

/-- **Rank 8, the octavians**: `b_m = √(m(m + 3))`, limit `sech⁴ u`. -/
theorem throat_octavian (u : ℝ) :
    (∀ m, bR 8 m = √((m : ℝ) * (m + 3))) ∧ Tendsto (fun N => ⟪e 0, ((towerR 8).evolution N u : E →L[ℂ] E) (e 0)⟫_ℂ) atTop
      (𝓝 (((Real.cosh u)⁻¹ ^ 4 : ℝ) : ℂ)) := by
  refine ⟨bR_eight, ?_⟩
  have h := jacobi_throatR_closed 8 u
  rwa [show (√(Real.cosh u))⁻¹ ^ 8 = ((√(Real.cosh u))⁻¹ ^ 2) ^ 4 by ring, inv_pow, Real.sq_sqrt (Real.cosh_pos u).le] at h

end RH.JacobiThroat

#print axioms RH.JacobiThroat.jacobiR_one
#print axioms RH.JacobiThroat.hasDerivAt_FR
#print axioms RH.JacobiThroat.norm_evolutionR_sub_le
#print axioms RH.JacobiThroat.jacobi_throatR
#print axioms RH.JacobiThroat.throat_integers
#print axioms RH.JacobiThroat.throat_gaussian
#print axioms RH.JacobiThroat.throat_hurwitz
#print axioms RH.JacobiThroat.throat_octavian
