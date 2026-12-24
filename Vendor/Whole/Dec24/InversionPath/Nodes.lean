import Vendor.Whole.Dec19.SelbergCounterexample.SelbergZerosFull
import Vendor.Nov01.E8Arithmetic

/-!
# The nodes of the degree-25 function against the `E8` shells and a cut-and-project set

The degree-25 function's measure sits on the spheres of radius `rNode N n = n^(1/25)/N²` in `ℝ²⁵`. In units of
`h = 1/N²`:

* `node_volume`, `node_scaled`, `node_mul`, `node_power`, `node_block`, `node_log`: the scaled node is `n^(1/25)`, so its
  25th power is `n`; it is multiplicative in `n`; at `n = k²⁵` it is the integer `k`; at `n = p k²⁵` it is `p^(1/25) k`;
  and its logarithm is `(Σ_p v_p(n) log p)/25`.
* `no_int_root`, `node_irrational`, `node_ratio_not_quadratic`, `node_ratio_not_golden`: for a prime `p` the squared
  ratio `p^(2/25)` of the nodes at `p` and at `1` is irrational, satisfies no quadratic equation with rational
  coefficients, and so is not of the form `a + b√5`.
* `nodes_accumulate`: for every `n` some node `p^(1/25) k` with `k ≤ n` lies within `1/(n + 1)` of an integer node and is
  different from it.
* `e8_two_copies_of_phi5`, `phi5Block_blocks`, `phi5Companion_cyclic`: under the order-5 part `C⁶` of its Coxeter
  element the `E8` lattice has a basis in which `C⁶` is two copies of the companion matrix of `X⁴ + X³ + X² + X + 1`.
* `nodes_compared`: these together.

On the proof path: it says what the nodes of the degree-25 function share with the `E8` lattice and with a
cut-and-project set and what they do not. The shells of a lattice have squared radii in one arithmetic progression and
the projected `E8` radii lie in `ℚ(√5)`; the nodes have 25th powers in an arithmetic progression, irrational squared
ratios of degree 25, and no least gap. What the two sides share is the cyclotomic module: the golden part of the
degree-25 local factor is the polynomial of the companion, and `E8` is two copies of it.
-/

set_option autoImplicit false

namespace RH.InversionPath

open SelbergZeros RH.Connect.E8Arithmetic Matrix

/-! ## 1. The nodes in units of `1/N²` -/

/-- **The nodes are spaced by volume**: the 25th power of the scaled node is `n`. In `ℝ²⁵` the ball's volume is
proportional to the 25th power of its radius, so the nodes are the radii at which it takes equally spaced values. -/
theorem node_volume {N : ℕ} (hN : 0 < N) (n : ℕ) : ((N : ℝ) ^ 2 * rNode N n) ^ 25 = n :=
  node_position hN n

/-- The scaled node is `n^(1/25)`. -/
theorem node_scaled {N : ℕ} (hN : 0 < N) (n : ℕ) : (N : ℝ) ^ 2 * rNode N n = (n : ℝ) ^ (1 / 25 : ℝ) := by
  have hN' : ((N : ℝ) ^ 2) ≠ 0 := by positivity
  rw [rNode, mul_div_cancel₀ _ hN']

/-- **The nodes are multiplicative**: the scaled node of `m n` is the product of those of `m` and `n`. -/
theorem node_mul {N : ℕ} (hN : 0 < N) (m n : ℕ) :
    (N : ℝ) ^ 2 * rNode N (m * n) = ((N : ℝ) ^ 2 * rNode N m) * ((N : ℝ) ^ 2 * rNode N n) := by
  rw [node_scaled hN, node_scaled hN, node_scaled hN, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]

/-- The node of a 25th power `k²⁵` is the integer `k`: these nodes are an arithmetic progression. -/
theorem node_power {N : ℕ} (hN : 0 < N) (k : ℕ) : (N : ℝ) ^ 2 * rNode N (k ^ 25) = k := by
  rw [node_scaled hN, Nat.cast_pow, show (1 / 25 : ℝ) = ((25 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast (Nat.cast_nonneg k) (by norm_num)]

/-- The node of `p k²⁵` is `p^(1/25) k`: a second arithmetic progression, of step `p^(1/25)`. -/
theorem node_block {N : ℕ} (hN : 0 < N) (p k : ℕ) :
    (N : ℝ) ^ 2 * rNode N (p * k ^ 25) = (p : ℝ) ^ (1 / 25 : ℝ) * k := by
  rw [node_mul hN, node_scaled hN p, node_power hN]

/-- **The nodes in logarithm are a projection of the exponents of the primes**: for `n > 0`,
`log (N² r_n) = (Σ_p v_p(n) log p)/25`. -/
theorem node_log {N : ℕ} (hN : 0 < N) {n : ℕ} (hn : 0 < n) :
    Real.log ((N : ℝ) ^ 2 * rNode N n) = (n.factorization.sum fun p t => t * Real.log p) / 25 := by
  rw [node_scaled hN, Real.log_rpow (by exact_mod_cast hn), Real.log_nat_eq_sum_factorization]
  ring

/-! ## 2. The ratios of the nodes -/

/-- For a prime `p` and `0 < e < 25` no integer has 25th power `p^e`. -/
theorem no_int_root {p : ℕ} (hp : p.Prime) {e : ℕ} (he0 : 0 < e) (he : e < 25) (y : ℤ) : y ^ 25 ≠ (p : ℤ) ^ e := by
  intro h
  have h1 : y.natAbs ^ 25 = p ^ e := by
    have := congrArg Int.natAbs h
    simpa [Int.natAbs_pow] using this
  have h2 : p ∣ y.natAbs := by
    have h3 : p ∣ y.natAbs ^ 25 := by
      rw [h1]
      exact dvd_pow_self p he0.ne'
    exact hp.dvd_of_dvd_pow h3
  have h4 : p ^ 25 ∣ p ^ e := by
    have := pow_dvd_pow_of_dvd h2 25
    rwa [h1] at this
  have := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 h4
  omega

/-- The 25th power of `p^(1/25)` is `p`. -/
theorem root25_pow (p : ℕ) : ((p : ℝ) ^ (1 / 25 : ℝ)) ^ 25 = p := by
  rw [show (1 / 25 : ℝ) = ((25 : ℕ) : ℝ)⁻¹ by norm_num]
  exact Real.rpow_inv_natCast_pow (Nat.cast_nonneg p) (by norm_num)

/-- **The node ratios are irrational**: for a prime `p` and `0 < e < 25`, `(p^(1/25))^e` is irrational. At `e = 2` it is
the ratio of the squared radii of the nodes at `p` and at `1`, so the nodes are not the shells of a lattice, whose
squared radii are commensurable. -/
theorem node_irrational {p : ℕ} (hp : p.Prime) {e : ℕ} (he0 : 0 < e) (he : e < 25) :
    Irrational (((p : ℝ) ^ (1 / 25 : ℝ)) ^ e) := by
  have hx : (((p : ℝ) ^ (1 / 25 : ℝ)) ^ e) ^ 25 = (((p : ℤ) ^ e : ℤ) : ℝ) := by
    rw [← pow_mul, mul_comm, pow_mul, root25_pow]
    norm_cast
  refine irrational_nrt_of_notint_nrt 25 ((p : ℤ) ^ e) hx ?_ (by norm_num)
  rintro ⟨y, hy⟩
  rw [hy] at hx
  exact no_int_root hp he0 he y (by exact_mod_cast hx)

/-- A real number satisfying `z² = u z + v` has every power of the form `a z + b` with `a`, `b` depending only on
`u`, `v` and the exponent. -/
theorem pow_of_quadratic (u v : ℚ) (n : ℕ) :
    ∃ a b : ℚ, ∀ z : ℝ, z ^ 2 = u * z + v → z ^ n = a * z + b := by
  induction n with
  | zero => exact ⟨0, 1, fun z _ => by simp⟩
  | succ n ih =>
    obtain ⟨a, b, h⟩ := ih
    refine ⟨a * u + b, a * v, fun z hz => ?_⟩
    rw [pow_succ, h z hz]
    push_cast
    linear_combination (a : ℝ) * hz

/-- **The squared node ratio is not quadratic over `ℚ`**: for a prime `p`, `y = p^(2/25)` satisfies no equation
`y² = u y + v` with rational `u`, `v`. -/
theorem node_ratio_not_quadratic {p : ℕ} (hp : p.Prime) (u v : ℚ) :
    (((p : ℝ) ^ (1 / 25 : ℝ)) ^ 2) ^ 2 ≠ u * ((p : ℝ) ^ (1 / 25 : ℝ)) ^ 2 + v := by
  intro hq
  have hirr : Irrational (((p : ℝ) ^ (1 / 25 : ℝ)) ^ 2) := node_irrational hp (by norm_num) (by norm_num)
  have hy25 : (((p : ℝ) ^ (1 / 25 : ℝ)) ^ 2) ^ 25 = (p : ℝ) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, root25_pow]
  generalize ((p : ℝ) ^ (1 / 25 : ℝ)) ^ 2 = y at hq hirr hy25
  obtain ⟨a, b, hab⟩ := pow_of_quadratic u v 25
  have h1 := hab y hq
  have ha : a = 0 := by
    by_contra ha
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have hy : y = ((p : ℝ) ^ 2 - b) / a := by
      field_simp
      linarith [h1, hy25]
    exact hirr ⟨((p : ℚ) ^ 2 - b) / a, by push_cast; exact hy.symm⟩
  have hb : (b : ℝ) = (p : ℝ) ^ 2 := by
    have h := h1
    rw [ha, hy25] at h
    simpa using h.symm
  have hq' : ((u : ℝ) - y) ^ 2 = u * ((u : ℝ) - y) + v := by linear_combination hq
  have h2 := hab ((u : ℝ) - y) hq'
  have hv : y * ((u : ℝ) - y) = -(v : ℝ) := by linear_combination (-1 : ℝ) * hq
  have hprod : (((-v : ℚ) : ℚ) : ℝ) ^ 25 = (((p : ℤ) ^ 4 : ℤ) : ℝ) := by
    have h3 : (-(v : ℝ)) ^ 25 = (p : ℝ) ^ 2 * (p : ℝ) ^ 2 := by
      rw [← hv, mul_pow, hy25, h2, ha, hb]
      simp
    push_cast
    rw [h3]
    ring
  have hrat : Irrational (((-v : ℚ) : ℚ) : ℝ) := by
    refine irrational_nrt_of_notint_nrt 25 ((p : ℤ) ^ 4) hprod ?_ (by norm_num)
    rintro ⟨w, hw⟩
    rw [hw] at hprod
    exact no_int_root hp (e := 4) (by norm_num) (by norm_num) w (by exact_mod_cast hprod)
  exact hrat ⟨-v, rfl⟩

/-- **The squared node ratio is not in `ℚ(√5)`**: for a prime `p`, `p^(2/25) ≠ a + b√5` for all rational `a`, `b`. The
projected radii of the `E8` fold are of that form. -/
theorem node_ratio_not_golden {p : ℕ} (hp : p.Prime) (a b : ℚ) :
    ((p : ℝ) ^ (1 / 25 : ℝ)) ^ 2 ≠ a + b * Real.sqrt 5 := by
  intro h
  refine node_ratio_not_quadratic hp (2 * a) (5 * b ^ 2 - a ^ 2) ?_
  rw [h]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  push_cast
  linear_combination (b : ℝ) ^ 2 * h5

/-! ## 3. The nodes have no least gap -/

/-- **Two progressions of nodes come arbitrarily close.** For a prime `p` and every `n > 0` there are `0 < k ≤ n` and an
integer `j` with the node of `p k²⁵` different from `j` and within `1/(n + 1)` of it, in units of `1/N²`. So the nodes are
not uniformly discrete, as the points of a cut-and-project set are. -/
theorem nodes_accumulate {p : ℕ} (hp : p.Prime) {N : ℕ} (hN : 0 < N) {n : ℕ} (hn : 0 < n) :
    ∃ k : ℕ, ∃ j : ℤ, 0 < k ∧ k ≤ n ∧ (N : ℝ) ^ 2 * rNode N (p * k ^ 25) ≠ j ∧
      |(N : ℝ) ^ 2 * rNode N (p * k ^ 25) - j| ≤ 1 / ((n : ℝ) + 1) := by
  obtain ⟨k, hk0, hkn, hk⟩ := Real.exists_nat_abs_mul_sub_round_le ((p : ℝ) ^ (1 / 25 : ℝ)) hn
  have hirr : Irrational ((p : ℝ) ^ (1 / 25 : ℝ)) := by
    simpa using node_irrational hp (e := 1) (by norm_num) (by norm_num)
  refine ⟨k, round ((k : ℝ) * (p : ℝ) ^ (1 / 25 : ℝ)), hk0, hkn, ?_, ?_⟩
  · rw [node_block hN, mul_comm]
    exact (hirr.natCast_mul hk0.ne').ne_int _
  · rw [node_block hN, mul_comm]
    exact hk

/-! ## 4. `E8` is two copies of the fifth cyclotomic module -/

/-- The companion matrix of `X⁴ + X³ + X² + X + 1`. -/
def phi5Companion : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 0, -1; 1, 0, 0, -1; 0, 1, 0, -1; 0, 0, 1, -1]

/-- Two copies of the companion matrix of `X⁴ + X³ + X² + X + 1`. -/
def phi5Block : Matrix (Fin 8) (Fin 8) ℤ := !![0, 0, 0, -1, 0, 0, 0, 0; 1, 0, 0, -1, 0, 0, 0, 0;
  0, 1, 0, -1, 0, 0, 0, 0; 0, 0, 1, -1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 1, 0, 0, -1;
  0, 0, 0, 0, 0, 1, 0, -1; 0, 0, 0, 0, 0, 0, 1, -1]

/-- The basis `α₁, Mα₁, M²α₁, M³α₁, α₂, Mα₂, M²α₂, M³α₂` of `E8`, with `M = C⁶` and `α₁`, `α₂` the first two simple
roots, as columns. -/
def foldBasis : Matrix (Fin 8) (Fin 8) ℤ := !![1, 1, 0, -1, 0, 1, 1, -1; 0, 1, 0, 0, 1, 1, 1, -1;
  0, 2, 1, -1, 0, 2, 1, -1; 0, 2, 1, -1, 0, 3, 2, -2; 0, 2, 1, -1, 0, 2, 2, -1; 0, 1, 1, 0, 0, 1, 2, -1;
  0, 1, 0, 0, 0, 1, 1, 0; 0, 1, 0, 0, 0, 0, 1, 0]

/-- The inverse of `foldBasis`. -/
def foldBasisInv : Matrix (Fin 8) (Fin 8) ℤ := !![1, 0, 1, -1, -1, 1, 1, -1; 0, 0, 1, 0, -1, 0, 0, 1;
  0, 0, 1, -1, 0, 1, 0, -1; 0, 0, 1, 0, -2, 1, 1, 0; 0, 1, 0, -1, 1, 0, 0, -1; 0, 0, 0, 0, 0, 0, 1, -1;
  0, 0, -1, 0, 1, 0, 0, 0; 0, 0, 0, -1, 1, 0, 1, -1]

/-- **`E8` is free of rank two over `ℤ[ζ₅]`, with `C⁶` as `ζ₅`.** In the basis `foldBasis`, which is invertible over
`ℤ`, the order-5 part `C⁶` of the Coxeter element is `phi5Block`, two copies of the companion matrix of
`X⁴ + X³ + X² + X + 1`, and `phi5Block` satisfies that polynomial. So the fold of `E8` is two copies of the module whose
polynomial is the golden part of the degree-25 local factor. -/
theorem e8_two_copies_of_phi5 :
    coxE8 ^ 6 * foldBasis = foldBasis * phi5Block ∧ foldBasis * foldBasisInv = 1 ∧ foldBasisInv * foldBasis = 1 ∧
      1 + phi5Block + phi5Block ^ 2 + phi5Block ^ 3 + phi5Block ^ 4 = 0 := by decide +kernel

/-- `phi5Block` is `phi5Companion` in each of its two diagonal blocks and zero elsewhere. -/
theorem phi5Block_blocks :
    phi5Block = Matrix.of fun i j : Fin 8 =>
      if i.val / 4 = j.val / 4 then
        phi5Companion ⟨i.val % 4, Nat.mod_lt i.val (Nat.succ_pos 3)⟩ ⟨j.val % 4, Nat.mod_lt j.val (Nat.succ_pos 3)⟩
      else 0 := by
  decide +kernel

/-- The companion is cyclic on the first basis vector, and its fifth cyclotomic relation holds: the columns
`e, B e, B² e, B³ e` are the standard basis and `1 + B + B² + B³ + B⁴ = 0`. It is multiplication by `X` on
`ℤ[X]/(X⁴ + X³ + X² + X + 1)`. -/
theorem phi5Companion_cyclic :
    (∀ i : Fin 4, (phi5Companion ^ i.val) *ᵥ (fun t => if t = 0 then 1 else 0) = fun t => if t = i then 1 else 0) ∧
      1 + phi5Companion + phi5Companion ^ 2 + phi5Companion ^ 3 + phi5Companion ^ 4 = 0 := by
  decide +kernel

/-! ## 5. Together -/

/-- **The nodes compared.** The scaled node's 25th power is `n`; the nodes of `k²⁵` are the integers; the squared ratio
of the nodes at a prime and at `1` is irrational and not in `ℚ(√5)`; two progressions of nodes come arbitrarily close;
and `E8`, under the order-5 part of its Coxeter element, is two copies of the companion of `X⁴ + X³ + X² + X + 1`. -/
theorem nodes_compared :
    type_of% (@node_volume) ∧ type_of% (@node_power) ∧ type_of% (@node_log) ∧
    type_of% (@node_irrational) ∧ type_of% (@node_ratio_not_golden) ∧ type_of% (@nodes_accumulate) ∧
    type_of% (e8_two_copies_of_phi5) :=
  ⟨@node_volume, @node_power, @node_log, @node_irrational, @node_ratio_not_golden, @nodes_accumulate,
    e8_two_copies_of_phi5⟩

end RH.InversionPath
