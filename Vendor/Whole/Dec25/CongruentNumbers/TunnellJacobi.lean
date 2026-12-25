import Vendor.Whole.Dec25.CongruentNumbers.TunnellSeries

/-!
# Jacobi's triple product for Tunnell's form: `2 η(8z) η(16z) = (Σ_{x odd} q^{x²})(Σ_z (−1)^z q^{8z²})`

**`etaThetaIdentity`**: `2 q ∏_{j ≥ 1} (1 − q^{8j})(1 − q^{16j}) = (Σ_{x odd} q^{x²})(Σ_{z ∈ ℤ} (−1)^z q^{8z²})` as power series over
`ℤ` (`EtaThetaIdentity`, `TunnellSeries.lean`). So Tunnell's coefficient is the signed count with no hypothesis
(`two_mul_coeff_tunnellSeries'`), `a(m) = R(t, 32; m) − R(t, 8; m)/2` for `m` odd.

The proof, with `Q = q⁸`:
1. **Cauchy's `q`-binomial theorem**, homogeneous, in any commutative ring (`prod_add_mul_pow`):
   `∏_{j<N} (s + w t^j) = Σ_{a+b=N} [N choose a]_t t^{a(a−1)/2} w^a s^b`, the Gaussian binomials defined by their Pascal rule
   (`gaussBinom`), with `[a+b choose a]_t (t;t)_a (t;t)_b = (t;t)_{a+b}` (`gaussBinom_mul_qPoch`).
2. **Jacobi's identity, finite, at the two points Tunnell needs**: `t = Q², s = Q^{2M}, w = −Q` gives
   `(−1)^M ∏_{j<M} (1 − Q^{2j+1})² = Σ_{a+b=2M} [2M choose a]_{Q²} (−1)^a Q^{(a−M)²}` (`phi_identity`), and
   `t = Q, s = Q^M, w = 1` gives `q ∏_{j<M}(1 + Q^{j+1}) ∏_{j≤M}(1 + Q^j) = Σ_{a+b=2M+1} [2M+1 choose a]_Q q^{(2a−2M−1)²}`
   (`psi_identity`).
3. **The limit**, modulo `X^D` (`modX`): `[a+b choose a]_t (t;t)_M ≡ 1` once `a, b, M` are large (`modX_gaussBinom`); the terms
   with `a` or `b` small have large degree (`modX_sum_gauss`). So `φ(−Q) ≡ ∏(1 − Q^{2j+1})²(1 − Q^{2j})` and
   `Σ_{x odd} q^{x²} ≡ 2q ∏(1 + Q^j)²(1 − Q^j)` (Gauss's two forms of the triple product).
4. **Euler**, `∏ (1 + Q^j)(1 − Q^{2j−1}) ≡ 1` (`modX_euler`, from `(t;t)_{2M} = ∏(1 − t^{2j+1})(1 − t^{2j+2})`), and the product is
   `2q ∏(1 − Q^j)(1 − Q^{2j})`, the partial product of `2 η(8z)η(16z)` (`etaPartial_eq`). Every coefficient is reached by taking
   `M = 2D`, `D` past it.
-/

set_option autoImplicit false

namespace RH.CongruentNumber

open PowerSeries Finset

/-! ## 1. Gaussian binomials and Cauchy's `q`-binomial theorem, in any commutative ring -/

section Gauss

variable {R : Type*} [CommRing R]

/-- The Gaussian binomial `[a + b choose a]_t`, by its Pascal rule. -/
def gaussBinom (t : R) : ℕ → ℕ → R
  | 0, _ => 1
  | _ + 1, 0 => 1
  | a + 1, b + 1 => gaussBinom t a (b + 1) + t ^ (a + 1) * gaussBinom t (a + 1) b

@[simp] theorem gaussBinom_zero_left (t : R) (b : ℕ) : gaussBinom t 0 b = 1 := by
  simp [gaussBinom]

@[simp] theorem gaussBinom_zero_right (t : R) (a : ℕ) : gaussBinom t a 0 = 1 := by
  cases a <;> simp [gaussBinom]

theorem gaussBinom_succ_succ (t : R) (a b : ℕ) :
    gaussBinom t (a + 1) (b + 1) = gaussBinom t a (b + 1) + t ^ (a + 1) * gaussBinom t (a + 1) b := by
  simp only [gaussBinom]

theorem choose_two_succ (a : ℕ) : (a + 1).choose 2 = a.choose 2 + a := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]

theorem two_mul_choose_two_add (a : ℕ) : 2 * a.choose 2 + a = a * a := by
  induction a with
  | zero => simp
  | succ a ih => rw [choose_two_succ]; nlinarith [ih]

/-- The `s`-part of a Cauchy coefficient. -/
def cauchyU (t w s : R) : ℕ × ℕ → R
  | (_, 0) => 0
  | (a, b + 1) => t ^ a * gaussBinom t a b * t ^ a.choose 2 * w ^ a * s ^ (b + 1)

/-- The `w`-part of a Cauchy coefficient. -/
def cauchyV (t w s : R) : ℕ × ℕ → R
  | (0, _) => 0
  | (a + 1, b) => gaussBinom t a b * t ^ (a + 1).choose 2 * w ^ (a + 1) * s ^ b

/-- **Cauchy's `q`-binomial theorem**, homogeneous: `∏_{j<N} (s + w t^j) = Σ_{a+b=N} [N choose a]_t t^{a(a−1)/2} w^a s^b`. -/
theorem prod_add_mul_pow (t s : R) (N : ℕ) : ∀ w : R,
    ∏ j ∈ range N, (s + w * t ^ j) =
      ∑ p ∈ antidiagonal N, gaussBinom t p.1 p.2 * t ^ p.1.choose 2 * w ^ p.1 * s ^ p.2 := by
  induction N with
  | zero => intro w; simp
  | succ N ih =>
    intro w
    rw [prod_range_succ', pow_zero, mul_one]
    have e : ∏ j ∈ range N, (s + w * t ^ (j + 1)) = ∏ j ∈ range N, (s + (w * t) * t ^ j) :=
      prod_congr rfl fun j _ => by ring
    rw [e, ih (w * t)]
    have hTUV : ∀ p ∈ antidiagonal (N + 1),
        gaussBinom t p.1 p.2 * t ^ p.1.choose 2 * w ^ p.1 * s ^ p.2 = cauchyU t w s p + cauchyV t w s p := by
      rintro ⟨a, b⟩ hp
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      rcases a with _ | a <;> rcases b with _ | b
      · omega
      · simp [cauchyU, cauchyV]
      · simp [cauchyU, cauchyV]
      · rw [gaussBinom_succ_succ]
        simp only [cauchyU, cauchyV]
        ring
    rw [sum_congr rfl hTUV, sum_add_distrib, Nat.sum_antidiagonal_succ' (f := cauchyU t w s),
      Nat.sum_antidiagonal_succ (f := cauchyV t w s)]
    simp only [cauchyU, cauchyV, zero_add]
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [choose_two_succ, pow_add]
    ring

/-- `(t; t)_n = ∏_{j<n} (1 − t^{j+1})`. -/
def qPoch (t : R) (n : ℕ) : R := ∏ j ∈ range n, (1 - t ^ (j + 1))

theorem qPoch_succ (t : R) (n : ℕ) : qPoch t (n + 1) = qPoch t n * (1 - t ^ (n + 1)) := by
  rw [qPoch, qPoch, prod_range_succ]

/-- **`[a + b choose a]_t (t; t)_a (t; t)_b = (t; t)_{a+b}`.** -/
theorem gaussBinom_mul_qPoch (t : R) (a : ℕ) : ∀ b : ℕ, gaussBinom t a b * qPoch t a * qPoch t b = qPoch t (a + b) := by
  induction a with
  | zero => intro b; simp [qPoch]
  | succ a iha =>
    intro b
    induction b with
    | zero => simp [qPoch]
    | succ b ihb =>
      have hA := iha (b + 1)
      rw [show a + 1 + b = a + b + 1 by omega] at ihb
      rw [show a + (b + 1) = a + b + 1 by omega] at hA
      rw [gaussBinom_succ_succ, show a + 1 + (b + 1) = a + b + 1 + 1 by omega, qPoch_succ t (a + b + 1),
        qPoch_succ t a, qPoch_succ t b]
      rw [qPoch_succ t a] at ihb
      rw [qPoch_succ t b] at hA
      linear_combination (1 - t ^ (a + 1)) * hA + t ^ (a + 1) * (1 - t ^ (b + 1)) * ihb

end Gauss

/-! ## 2. Jacobi's identity at the two points Tunnell needs, for finite products -/

section Finite

variable {R : Type*} [CommRing R]

theorem prod_neg_pow_odd (q : R) (M : ℕ) : ∏ j ∈ range M, (-q ^ (2 * j + 1)) = (-1) ^ M * q ^ (M ^ 2) := by
  induction M with
  | zero => simp
  | succ M ih => rw [prod_range_succ, ih]; ring

theorem prod_pow_id (q : R) (M : ℕ) : ∏ j ∈ range M, q ^ j = q ^ M.choose 2 := by
  induction M with
  | zero => simp
  | succ M ih => rw [prod_range_succ, ih, choose_two_succ, pow_add]

/-- `∏_{j<2M} (q^{2M} − q · q^{2j}) = (−1)^M q^{3M²} ∏_{j<M} (1 − q^{2j+1})²`. -/
theorem prod_phi (q : R) (M : ℕ) :
    ∏ j ∈ range (2 * M), (q ^ (2 * M) + (-q) * (q ^ 2) ^ j) =
      (-1) ^ M * q ^ (3 * M ^ 2) * (∏ j ∈ range M, (1 - q ^ (2 * j + 1))) ^ 2 := by
  rw [two_mul, prod_range_add]
  have h1 : ∀ j ∈ range M, q ^ (M + M) + (-q) * (q ^ 2) ^ j = -q ^ (2 * j + 1) * (1 - q ^ (2 * (M - 1 - j) + 1)) := by
    intro j hj
    rw [mem_range] at hj
    have e : q ^ (M + M) = q ^ (2 * j + 1) * q ^ (2 * (M - 1 - j) + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [e, ← pow_mul]
    ring
  have h2 : ∀ j ∈ range M, q ^ (M + M) + (-q) * (q ^ 2) ^ (M + j) = q ^ (M + M) * (1 - q ^ (2 * j + 1)) := by
    intro j _
    rw [← pow_mul]
    ring
  have hr := prod_range_reflect (fun j => 1 - q ^ (2 * j + 1)) M
  rw [prod_congr rfl h1, prod_congr rfl h2, prod_mul_distrib, prod_neg_pow_odd, hr, prod_mul_distrib, prod_const,
    card_range]
  ring

/-- `∏_{j<2M+1} (q^M + q^j) = q^{C(M,2) + M(M+1)} ∏_{j<M} (1 + q^{j+1}) ∏_{j<M+1} (1 + q^j)`. -/
theorem prod_psi (q : R) (M : ℕ) :
    ∏ j ∈ range (2 * M + 1), (q ^ M + 1 * q ^ j) =
      q ^ (M.choose 2 + M * (M + 1)) * (∏ j ∈ range M, (1 + q ^ (j + 1))) * ∏ j ∈ range (M + 1), (1 + q ^ j) := by
  rw [show 2 * M + 1 = M + (M + 1) by ring, prod_range_add]
  have h1 : ∀ j ∈ range M, q ^ M + 1 * q ^ j = q ^ j * (1 + q ^ (M - 1 - j + 1)) := by
    intro j hj
    rw [mem_range] at hj
    have e : q ^ M = q ^ j * q ^ (M - 1 - j + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [e]
    ring
  have h2 : ∀ j ∈ range (M + 1), q ^ M + 1 * q ^ (M + j) = q ^ M * (1 + q ^ j) := by
    intro j _
    ring
  have hr := prod_range_reflect (fun j => 1 + q ^ (j + 1)) M
  rw [prod_congr rfl h1, prod_congr rfl h2, prod_mul_distrib, prod_pow_id, hr, prod_mul_distrib, prod_const,
    card_range, pow_add, ← pow_mul]
  ring

/-- **Jacobi's identity at `y = −1`, finite form**: `(−1)^M q^{3M²} ∏_{j<M}(1 − q^{2j+1})² =
Σ_{a+b=2M} [2M choose a]_{q²} (−1)^a q^{a² + 2Mb}`. -/
theorem jacobi_phi_finite (q : R) (M : ℕ) :
    (-1) ^ M * q ^ (3 * M ^ 2) * (∏ j ∈ range M, (1 - q ^ (2 * j + 1))) ^ 2 =
      ∑ p ∈ antidiagonal (2 * M), gaussBinom (q ^ 2) p.1 p.2 * (-1) ^ p.1 * q ^ (p.1 * p.1 + 2 * M * p.2) := by
  rw [← prod_phi, prod_add_mul_pow]
  refine sum_congr rfl fun p _ => ?_
  rw [← two_mul_choose_two_add p.1]
  ring

/-- **Jacobi's identity at `y = q`, finite form**: `q^{C(M,2) + M(M+1)} ∏_{j<M}(1 + q^{j+1}) ∏_{j<M+1}(1 + q^j) =
Σ_{a+b=2M+1} [2M+1 choose a]_q q^{C(a,2) + Mb}`. -/
theorem jacobi_psi_finite (q : R) (M : ℕ) :
    q ^ (M.choose 2 + M * (M + 1)) * (∏ j ∈ range M, (1 + q ^ (j + 1))) * ∏ j ∈ range (M + 1), (1 + q ^ j) =
      ∑ p ∈ antidiagonal (2 * M + 1), gaussBinom q p.1 p.2 * q ^ (p.1.choose 2 + M * p.2) := by
  rw [← prod_psi, prod_add_mul_pow]
  refine sum_congr rfl fun p _ => ?_
  rw [one_pow, mul_one, ← pow_mul, pow_add]
  ring

/-- `(t; t)_{2M} = ∏_{j<M} (1 − t^{2j+1})(1 − t^{2j+2})`. -/
theorem qPoch_two_mul (t : R) (M : ℕ) :
    qPoch t (2 * M) = ∏ j ∈ range M, (1 - t ^ (2 * j + 1)) * (1 - t ^ (2 * (j + 1))) := by
  induction M with
  | zero => simp [qPoch]
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, qPoch_succ, qPoch_succ, ih, prod_range_succ]
    ring

/-- **Euler**, finite form: `∏_{j<M} (1 + t^{j+1})(1 − t^{2j+1}) · (t; t)_M = (t; t)_{2M}`. -/
theorem euler_mul_qPoch (t : R) (M : ℕ) :
    (∏ j ∈ range M, (1 + t ^ (j + 1)) * (1 - t ^ (2 * j + 1))) * qPoch t M = qPoch t (2 * M) := by
  rw [qPoch_two_mul, qPoch, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  ring

end Finite

/-! ## 3. Exponents -/

theorem phi_exp {a b M : ℕ} (h : a + b = 2 * M) :
    a * a + 2 * M * b = ((a : ℤ) - M).natAbs ^ 2 + 3 * M ^ 2 := by
  have h' : (a : ℤ) + b = 2 * M := by exact_mod_cast h
  have : ((a * a + 2 * M * b : ℕ) : ℤ) = ((((a : ℤ) - M).natAbs ^ 2 + 3 * M ^ 2 : ℕ) : ℤ) := by
    push_cast
    rw [sq_abs]
    linear_combination (2 * (M : ℤ)) * h'
  exact_mod_cast this

theorem psi_exp {a b M : ℕ} (h : a + b = 2 * M + 1) :
    8 * (a.choose 2 + M * b) + 1 = (2 * (a : ℤ) - 2 * M - 1).natAbs ^ 2 + 8 * (M.choose 2 + M * (M + 1)) := by
  have h' : (a : ℤ) + b = 2 * M + 1 := by exact_mod_cast h
  have hCa : ((2 * a.choose 2 + a : ℕ) : ℤ) = ((a * a : ℕ) : ℤ) := by rw [two_mul_choose_two_add]
  have hCM : ((2 * M.choose 2 + M : ℕ) : ℤ) = ((M * M : ℕ) : ℤ) := by rw [two_mul_choose_two_add]
  push_cast at hCa hCM
  have : ((8 * (a.choose 2 + M * b) + 1 : ℕ) : ℤ) =
      (((2 * (a : ℤ) - 2 * M - 1).natAbs ^ 2 + 8 * (M.choose 2 + M * (M + 1)) : ℕ) : ℤ) := by
    push_cast
    rw [sq_abs]
    linear_combination 4 * hCa - 4 * hCM + 8 * (M : ℤ) * h'
  exact_mod_cast this

/-! ## 4. Reduction mod `X^D` -/

/-- Reduction mod `X^D`. -/
noncomputable abbrev modX (D : ℕ) : PowerSeries ℤ →+* PowerSeries ℤ ⧸ Ideal.span {(X : PowerSeries ℤ) ^ D} :=
  Ideal.Quotient.mk _

theorem modX_eq_iff {D : ℕ} {f g : PowerSeries ℤ} : modX D f = modX D g ↔ ∀ m < D, coeff m f = coeff m g := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

theorem modX_X_pow {D n : ℕ} (h : D ≤ n) : modX D ((X : PowerSeries ℤ) ^ n) = 0 := by
  rw [← map_zero (modX D), modX_eq_iff]
  intro m hm
  rw [coeff_X_pow, if_neg (by omega), map_zero]

theorem isUnit_qPoch_X_pow {k : ℕ} (hk : 0 < k) (n : ℕ) : IsUnit (qPoch ((X : PowerSeries ℤ) ^ k) n) := by
  rw [isUnit_iff_constantCoeff, qPoch, map_prod]
  have : ∀ j ∈ range n, constantCoeff (1 - ((X : PowerSeries ℤ) ^ k) ^ (j + 1)) = 1 := by
    intro j _
    rw [map_sub, map_one, ← pow_mul, map_pow, constantCoeff_X, zero_pow (by positivity), sub_zero]
  rw [prod_congr rfl this, prod_const_one]
  exact isUnit_one

theorem modX_qPoch_stable {k D L : ℕ} (hD : D ≤ k * (L + 1)) {n : ℕ} (hn : L ≤ n) :
    modX D (qPoch ((X : PowerSeries ℤ) ^ k) n) = modX D (qPoch (X ^ k) L) := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hk : D ≤ k * (n + 1) := hD.trans (Nat.mul_le_mul_left k (by omega))
    rw [qPoch_succ, map_mul, ih, map_sub, map_one, ← pow_mul, modX_X_pow hk, sub_zero, mul_one]

/-- **The Gaussian binomials tend to `1/(t; t)_∞`**: `[a + b choose a]_t (t; t)_M ≡ 1 mod t^{L+1}` for `a, b, M ≥ L`. -/
theorem modX_gaussBinom {k D L a b M : ℕ} (hk : 0 < k) (hD : D ≤ k * (L + 1)) (ha : L ≤ a) (hb : L ≤ b)
    (hM : L ≤ M) : modX D (gaussBinom ((X : PowerSeries ℤ) ^ k) a b * qPoch (X ^ k) M) = 1 := by
  have h := congrArg (modX D) (gaussBinom_mul_qPoch ((X : PowerSeries ℤ) ^ k) a b)
  simp only [map_mul] at h
  rw [modX_qPoch_stable hD ha, modX_qPoch_stable hD hb, modX_qPoch_stable hD (show L ≤ a + b by omega)] at h
  have hu : IsUnit (modX D (qPoch ((X : PowerSeries ℤ) ^ k) L)) := (isUnit_qPoch_X_pow hk L).map _
  rw [map_mul, modX_qPoch_stable hD hM]
  have h' : modX D (gaussBinom ((X : PowerSeries ℤ) ^ k) a b) * modX D (qPoch ((X : PowerSeries ℤ) ^ k) L) *
      modX D (qPoch ((X : PowerSeries ℤ) ^ k) L) = 1 * modX D (qPoch ((X : PowerSeries ℤ) ^ k) L) := by
    rw [h, one_mul]
  exact hu.mul_left_inj.1 h'

theorem modX_sum_gauss {k D L N M : ℕ} (hk : 0 < k) (hD : D ≤ k * (L + 1)) (hLM : L ≤ M)
    (c : ℕ × ℕ → PowerSeries ℤ) (e : ℕ × ℕ → ℕ)
    (he : ∀ p ∈ antidiagonal N, (p.1 < L ∨ p.2 < L) → D ≤ e p) :
    modX D ((∑ p ∈ antidiagonal N, gaussBinom ((X : PowerSeries ℤ) ^ k) p.1 p.2 * c p * X ^ e p) *
        qPoch (X ^ k) M) = modX D (∑ p ∈ antidiagonal N, c p * X ^ e p) := by
  rw [sum_mul, map_sum, map_sum]
  refine sum_congr rfl fun p hp => ?_
  by_cases hL : L ≤ p.1 ∧ L ≤ p.2
  · have := modX_gaussBinom (M := M) hk hD hL.1 hL.2 hLM
    rw [show gaussBinom ((X : PowerSeries ℤ) ^ k) p.1 p.2 * c p * X ^ e p * qPoch (X ^ k) M =
      (gaussBinom (X ^ k) p.1 p.2 * qPoch (X ^ k) M) * (c p * X ^ e p) by ring, map_mul, this, one_mul]
  · have h0 := modX_X_pow (D := D) (he p hp (by omega))
    simp only [map_mul, h0, mul_zero, zero_mul]

theorem modX_euler {D M : ℕ} (hD : D ≤ 8 * (M + 1)) :
    modX D (∏ j ∈ range M, (1 + ((X : PowerSeries ℤ) ^ 8) ^ (j + 1)) * (1 - (X ^ 8) ^ (2 * j + 1))) = 1 := by
  have h := congrArg (modX D) (euler_mul_qPoch ((X : PowerSeries ℤ) ^ 8) M)
  rw [map_mul, modX_qPoch_stable hD (show M ≤ 2 * M by omega)] at h
  have hu : IsUnit (modX D (qPoch ((X : PowerSeries ℤ) ^ 8) M)) := (isUnit_qPoch_X_pow (by norm_num) M).map _
  exact hu.mul_left_inj.1 (h.trans (one_mul _).symm)

/-! ## 5. The finite identities in `ℤ⟦X⟧`, with `Q = X⁸` -/

theorem phi_identity (M : ℕ) :
    (-1) ^ M * (∏ j ∈ range M, (1 - ((X : PowerSeries ℤ) ^ 8) ^ (2 * j + 1))) ^ 2 =
      ∑ p ∈ antidiagonal (2 * M), gaussBinom ((X : PowerSeries ℤ) ^ 16) p.1 p.2 * (-1) ^ p.1 *
        X ^ (8 * ((p.1 : ℤ) - M).natAbs ^ 2) := by
  have h := jacobi_phi_finite ((X : PowerSeries ℤ) ^ 8) M
  rw [show ((X : PowerSeries ℤ) ^ 8) ^ 2 = X ^ 16 by rw [← pow_mul]] at h
  have hne : ((X : PowerSeries ℤ) ^ 8) ^ (3 * M ^ 2) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ X_ne_zero)
  apply mul_left_cancel₀ hne
  rw [show ((X : PowerSeries ℤ) ^ 8) ^ (3 * M ^ 2) *
      ((-1) ^ M * (∏ j ∈ range M, (1 - ((X : PowerSeries ℤ) ^ 8) ^ (2 * j + 1))) ^ 2) =
      (-1) ^ M * ((X : PowerSeries ℤ) ^ 8) ^ (3 * M ^ 2) *
        (∏ j ∈ range M, (1 - ((X : PowerSeries ℤ) ^ 8) ^ (2 * j + 1))) ^ 2 by ring, h, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  rw [show (X : PowerSeries ℤ) ^ (8 * ((p.1 : ℤ) - M).natAbs ^ 2) =
      ((X : PowerSeries ℤ) ^ 8) ^ (((p.1 : ℤ) - M).natAbs ^ 2) from pow_mul _ _ _, phi_exp hp, pow_add]
  ring

theorem psi_identity (M : ℕ) :
    X * (∏ j ∈ range M, (1 + ((X : PowerSeries ℤ) ^ 8) ^ (j + 1))) *
        ∏ j ∈ range (M + 1), (1 + ((X : PowerSeries ℤ) ^ 8) ^ j) =
      ∑ p ∈ antidiagonal (2 * M + 1), gaussBinom ((X : PowerSeries ℤ) ^ 8) p.1 p.2 *
        X ^ ((2 * (p.1 : ℤ) - 2 * M - 1).natAbs ^ 2) := by
  have h := jacobi_psi_finite ((X : PowerSeries ℤ) ^ 8) M
  have hne : ((X : PowerSeries ℤ) ^ 8) ^ (M.choose 2 + M * (M + 1)) ≠ 0 :=
    pow_ne_zero _ (pow_ne_zero _ X_ne_zero)
  apply mul_left_cancel₀ hne
  rw [show ((X : PowerSeries ℤ) ^ 8) ^ (M.choose 2 + M * (M + 1)) *
      (X * (∏ j ∈ range M, (1 + ((X : PowerSeries ℤ) ^ 8) ^ (j + 1))) *
        ∏ j ∈ range (M + 1), (1 + ((X : PowerSeries ℤ) ^ 8) ^ j)) =
      X * (((X : PowerSeries ℤ) ^ 8) ^ (M.choose 2 + M * (M + 1)) *
        (∏ j ∈ range M, (1 + ((X : PowerSeries ℤ) ^ 8) ^ (j + 1))) *
          ∏ j ∈ range (M + 1), (1 + ((X : PowerSeries ℤ) ^ 8) ^ j)) by ring, h, mul_sum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hp
  have he := psi_exp hp
  calc X * (gaussBinom ((X : PowerSeries ℤ) ^ 8) p.1 p.2 * ((X : PowerSeries ℤ) ^ 8) ^ (p.1.choose 2 + M * p.2)) =
        gaussBinom ((X : PowerSeries ℤ) ^ 8) p.1 p.2 * X ^ (8 * (p.1.choose 2 + M * p.2) + 1) := by
          rw [← pow_mul, pow_succ]; ring
    _ = gaussBinom ((X : PowerSeries ℤ) ^ 8) p.1 p.2 *
          X ^ ((2 * (p.1 : ℤ) - 2 * M - 1).natAbs ^ 2 + 8 * (M.choose 2 + M * (M + 1))) := by rw [he]
    _ = _ := by rw [pow_add, pow_mul]; ring

theorem etaPartial_eq (M : ℕ) :
    etaPartial M = X * qPoch ((X : PowerSeries ℤ) ^ 8) M * qPoch ((X : PowerSeries ℤ) ^ 16) M := by
  rw [etaPartial, qPoch, qPoch, mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  rw [← pow_mul, ← pow_mul]

/-! ## 6. Reindexing to Tunnell's theta series -/

theorem monomial_eq_C_mul (n : ℕ) (c : ℤ) : monomial n c = C c * (X : PowerSeries ℤ) ^ n := by
  rw [← monomial_zero_eq_C_apply, X_pow_eq, monomial_mul_monomial, zero_add, mul_one]

theorem modX_zSeries {d : ℤ → ℕ} (hd : ∀ x, x.natAbs ≤ d x) (w : ℤ → ℤ) {D B : ℕ} (hDB : D ≤ B + 1) :
    modX D (zSeries d w) = modX D (∑ x ∈ Icc (-(B : ℤ)) B, C (w x) * X ^ d x) := by
  rw [modX_eq_iff]
  intro m hm
  rw [coeff_zSeries_eq_finSeries hd w (show m ≤ B by omega), finSeries]
  congr 1
  exact sum_congr rfl fun x _ => monomial_eq_C_mul _ _

theorem neg_one_pow_add_eq {a M : ℕ} :
    (-1 : PowerSeries ℤ) ^ a * (-1) ^ M = (-1) ^ ((a : ℤ) - M).natAbs := by
  obtain ⟨c, hc⟩ : ∃ c, a + M = ((a : ℤ) - M).natAbs + 2 * c := ⟨min a M, by omega⟩
  rw [← pow_add, hc, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

theorem sum_phi_reindex (M : ℕ) :
    ∑ z ∈ Icc (-(M : ℤ)) M, C ((-1) ^ z.natAbs) * (X : PowerSeries ℤ) ^ (8 * z.natAbs ^ 2) =
      (-1) ^ M * ∑ p ∈ antidiagonal (2 * M), (-1) ^ p.1 * X ^ (8 * ((p.1 : ℤ) - M).natAbs ^ 2) := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  symm
  apply sum_nbij' (fun a : ℕ => (a : ℤ) - M) (fun z : ℤ => (z + M).toNat)
  · intro a ha
    simp only [mem_range] at ha
    simp only [mem_Icc]
    omega
  · intro z hz
    simp only [mem_Icc] at hz
    simp only [mem_range]
    omega
  · intro a _
    omega
  · intro z hz
    simp only [mem_Icc] at hz
    omega
  · intro a _
    simp only [map_pow, map_neg, map_one]
    rw [← neg_one_pow_add_eq]
    ring

theorem sum_psi_reindex (M : ℕ) :
    ∑ x ∈ Icc (-((2 * M + 1 : ℕ) : ℤ)) ((2 * M + 1 : ℕ) : ℤ),
        C (if x % 2 = 1 then 1 else 0) * (X : PowerSeries ℤ) ^ (x.natAbs ^ 2) =
      ∑ p ∈ antidiagonal (2 * M + 1), X ^ ((2 * (p.1 : ℤ) - 2 * M - 1).natAbs ^ 2) := by
  have h1 : ∀ x ∈ Icc (-((2 * M + 1 : ℕ) : ℤ)) ((2 * M + 1 : ℕ) : ℤ),
      C (if x % 2 = 1 then 1 else 0) * (X : PowerSeries ℤ) ^ (x.natAbs ^ 2) =
        if x % 2 = 1 then X ^ (x.natAbs ^ 2) else 0 := by
    intro x _
    split_ifs <;> simp
  rw [sum_congr rfl h1, ← sum_filter, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_nbij' (fun x : ℤ => ((x + 2 * M + 1) / 2).toNat) (fun a : ℕ => 2 * (a : ℤ) - 2 * M - 1)
  · intro x hx
    simp only [mem_filter, mem_Icc] at hx
    simp only [mem_range]
    omega
  · intro a ha
    simp only [mem_range] at ha
    simp only [mem_filter, mem_Icc]
    omega
  · intro x hx
    simp only [mem_filter, mem_Icc] at hx
    omega
  · intro a _
    omega
  · intro x hx
    simp only [mem_filter, mem_Icc] at hx
    congr 2
    omega

/-! ## 7. The identity -/

/-- **Jacobi's triple product, as Tunnell uses it**: `2 q ∏_{j ≥ 1}(1 − q^{8j})(1 − q^{16j}) =
(Σ_{x odd} q^{x²})(Σ_z (−1)^z q^{8z²})`. -/
theorem etaThetaIdentity : EtaThetaIdentity := by
  unfold EtaThetaIdentity
  ext m
  have key : modX (m + 1) (2 • etaSeries) = modX (m + 1) (oddThetaSeries * signedThetaEight) := by
    set D := m + 1 with hD
    set M := 2 * D with hM
    have hE : modX D (2 • etaSeries) =
        modX D (2 • (X * qPoch ((X : PowerSeries ℤ) ^ 8) M * qPoch ((X : PowerSeries ℤ) ^ 16) M)) := by
      rw [modX_eq_iff]
      intro k hk
      rw [map_nsmul (coeff k), map_nsmul (coeff k), coeff_etaSeries (show k ≤ M by omega), etaPartial_eq]
    have he_phi : ∀ p ∈ antidiagonal (2 * M), (p.1 < D ∨ p.2 < D) → D ≤ 8 * ((p.1 : ℤ) - M).natAbs ^ 2 := by
      intro p hp h
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      have h1 : D ≤ ((p.1 : ℤ) - M).natAbs := by omega
      have h2 := Nat.le_self_pow (two_ne_zero) ((p.1 : ℤ) - M).natAbs
      omega
    have hg := modX_sum_gauss (k := 16) (L := D) (N := 2 * M) (M := M) (by norm_num) (by omega) (by omega)
      (fun p => (-1 : PowerSeries ℤ) ^ p.1) (fun p => 8 * ((p.1 : ℤ) - M).natAbs ^ 2) he_phi
    have hS : modX D signedThetaEight = modX D ((∏ j ∈ range M, (1 - ((X : PowerSeries ℤ) ^ 8) ^ (2 * j + 1))) ^ 2 *
        qPoch ((X : PowerSeries ℤ) ^ 16) M) := by
      rw [signedThetaEight, modX_zSeries (natAbs_le_mul_sq (by norm_num)) _ (show D ≤ M + 1 by omega)]
      rw [sum_phi_reindex, map_mul, ← hg, ← phi_identity, ← map_mul]
      congr 1
      have h2 : ((-1 : PowerSeries ℤ) ^ M) * (-1) ^ M = 1 := by rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      linear_combination ((∏ j ∈ range M, (1 - ((X : PowerSeries ℤ) ^ 8) ^ (2 * j + 1))) ^ 2 *
        qPoch ((X : PowerSeries ℤ) ^ 16) M) * h2
    have he_psi : ∀ p ∈ antidiagonal (2 * M + 1), (p.1 < D ∨ p.2 < D) →
        D ≤ (2 * (p.1 : ℤ) - 2 * M - 1).natAbs ^ 2 := by
      intro p hp h
      rw [HasAntidiagonal.mem_antidiagonal] at hp
      have h1 : D ≤ (2 * (p.1 : ℤ) - 2 * M - 1).natAbs := by omega
      have h2 := Nat.le_self_pow (two_ne_zero) (2 * (p.1 : ℤ) - 2 * M - 1).natAbs
      omega
    have hg' := modX_sum_gauss (k := 8) (L := D) (N := 2 * M + 1) (M := M) (by norm_num) (by omega) (by omega)
      (fun _ => (1 : PowerSeries ℤ)) (fun p => (2 * (p.1 : ℤ) - 2 * M - 1).natAbs ^ 2) he_psi
    simp only [mul_one, one_mul] at hg'
    have hO : modX D oddThetaSeries = modX D (2 * X * (∏ j ∈ range M, (1 + ((X : PowerSeries ℤ) ^ 8) ^ (j + 1))) ^ 2 *
        qPoch ((X : PowerSeries ℤ) ^ 8) M) := by
      rw [oddThetaSeries, modX_zSeries natAbs_le_sq _ (show D ≤ (2 * M + 1) + 1 by omega)]
      rw [sum_psi_reindex, ← hg', ← psi_identity, prod_range_succ' (fun j => 1 + ((X : PowerSeries ℤ) ^ 8) ^ j),
        pow_zero]
      congr 1
      ring
    have hEu := modX_euler (D := D) (M := M) (by omega)
    rw [map_mul, hO, hS, hE, ← map_mul]
    rw [show 2 * X * (∏ j ∈ range M, (1 + ((X : PowerSeries ℤ) ^ 8) ^ (j + 1))) ^ 2 *
        qPoch ((X : PowerSeries ℤ) ^ 8) M *
        ((∏ j ∈ range M, (1 - ((X : PowerSeries ℤ) ^ 8) ^ (2 * j + 1))) ^ 2 * qPoch ((X : PowerSeries ℤ) ^ 16) M) =
        2 • (X * qPoch ((X : PowerSeries ℤ) ^ 8) M * qPoch ((X : PowerSeries ℤ) ^ 16) M) *
          (∏ j ∈ range M, (1 + ((X : PowerSeries ℤ) ^ 8) ^ (j + 1)) * (1 - ((X : PowerSeries ℤ) ^ 8) ^ (2 * j + 1))) ^ 2 by
      rw [prod_mul_distrib, two_nsmul]; ring]
    rw [map_mul, map_pow, hEu, one_pow, mul_one]
  exact (modX_eq_iff.1 key) m (by omega)

/-- **Under no hypothesis, twice Tunnell's coefficient is the signed count**: `2 a_t(m) = signedCount t m`. -/
theorem two_mul_coeff_tunnellSeries' {t : ℕ} (ht : 1 ≤ t) (m : ℕ) :
    2 * coeff m (tunnellSeries t) = signedCount t m :=
  two_mul_coeff_tunnellSeries etaThetaIdentity ht m

end RH.CongruentNumber
