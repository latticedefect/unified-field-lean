import Mathlib

/-!
# The golden curve's twists by `−43` and `−67` have no rational points, and an `𝔽₄`-line carries no alternating golden pairing

Tom, 2026-12-30: "Chase the 4 at −163", "Find the golden surface as a genus-2 Jacobian in LMFDB and check its BSD data", then "and prove
this in lean please".

**In plain words.** The golden surface at level 167 is the Jacobian of one curve of genus two. Twisting that curve by `−43` or `−67` gives
curves with no rational points at all, for a reason one prime sees: the curve's sextic has no root modulo 43 (or 67), so the 43-adic size
of the right-hand side is always odd and it is never a square. And the Shafarevich–Tate groups of order 4 that BSD predicts on those
twists cannot carry the usual alternating pairing once the golden ring `ℤ[φ]` acts on them: on the line `𝔽₄ = ℤ[φ]/2` every pairing for
which `φ` is self-adjoint and every vector is isotropic is degenerate, while a non-alternating one exists.

**What the tree had**, used here by name or as the place this joins:
* the curve: `y² + (x³ + x + 1) y = x⁵ − x² − x − 1`, LMFDB `27889.a.27889.1`, the Jacobian of the golden plane (`.lake/ym_gap/YMGap/
  GoldenCurve.lean`, `GoldenJacobian.lean`, 2026-11-17: point counts and Euler factors at 2 to 13, the two non-split nodes at 167);
* the golden plane's Hecke values `B₂ = −μ`, `B₃ = μ − 1`, `B₅ = −1`, `B₇ = −2 − μ` (`RH.ThesisCh7.golden_values`, `GoldenAngles.lean`);
* the elliptic case of the pairing algebra: an alternating Cassels–Tate pairing gives `Ш ≅ M × M` (`RH.StrongBSD`
  `sha_double_all`, `sha_card_eq_sq`, `Vendor/Whole/Dec29/StrongBSD/`).

**What is here.**
* `H a b`: the sextic `P = 4f + h²` made homogeneous, `P = x⁶ + 4x⁵ + 2x⁴ + 2x³ − 3x² − 2x − 3`. **`sextic`**: `4f + h² = P`;
  **`complete_square`**: `y² + h y = f` exactly when `(2y + h)² = P`, so the golden curve is `Y² = P(x)` and its twist by `d` is `Y² = d·P(x)`.
* **`no_point_of_roots`**: for a prime `p` at which `H` vanishes only at `(0, 0)` modulo `p`, `Y² = −p·H(a, b)` has no integer solution with
  `a, b` coprime. **`roots_43`**, **`roots_67`**: that holds at 43 and 67 (by the kernel, over `ℤ/43` and `ℤ/67`).
* **`no_point_43`**, **`no_point_67`**: the twisted curves `Y² = −43·P`, `Y² = −67·P` have no points with coprime `a, b`: none in the
  affine part, none at infinity. **`no_rat_point_43`**, **`no_rat_point_67`**: no rational `x, y` with `y² = −43·P(x)` (resp. `−67`).
* **`alternating_degenerate`**: on `𝔽₄ = 𝔽₂[w]/(w² + w + 1)` with basis `1, w`, multiplication by `w` is `W = [[0, 1], [1, 1]]`; every
  bilinear form `B(x, y) = x·(M y)` with `B(wx, y) = B(x, wy)` and `B(x, x) = 0` for all `x` is degenerate.
  **`trace_form`**: the form with matrix `W` (that is `B(x, y) = Tr(xy)`) is self-adjoint, symmetric, nondegenerate, and not alternating.

**What it teaches.** The `ℤ[φ]`-structure of the golden surface decides the shape of its Shafarevich–Tate group: order 4 is possible only
with a non-alternating Cassels–Tate pairing, the case of Poonen and Stoll in which the principal polarization does not come from a rational
divisor; and the twists where BSD puts that Sha are exactly the two whose curves have no rational point, for a reason visible at one prime.

**Not here.** The BSD orders themselves (`|Ш(A⁻⁴³)| = |Ш(A⁻⁶⁷)| = 4`, `|Ш(A⁻¹⁶³)| = 16`, from Sage's twisted L-values and periods, with
LMFDB's data for the curve: `dag/plans/2026-12-30_derivation_chain_reading.md`); that the curve's Jacobian is the golden factor of
`J₀(167)` (Eichler–Shimura; LMFDB data); the Cassels–Tate pairing as an object (the tree has it for elliptic curves only).

**Triviality check.** `no_point_of_roots` is a descent on one prime; the two root conditions are finite computations; the `𝔽₄` statements
are a check of sixteen matrices.
-/

set_option autoImplicit false

namespace RH.GoldenTwists

open Matrix

/-- The golden curve's `f`: `y² + h(x) y = f(x)`. -/
def fC (x : ℤ) : ℤ := x ^ 5 - x ^ 2 - x - 1

/-- The golden curve's `h`. -/
def hC (x : ℤ) : ℤ := x ^ 3 + x + 1

/-- The sextic `P = 4f + h²`, made homogeneous in any commutative ring. -/
def Hpoly {R : Type*} [CommRing R] (a b : R) : R :=
  a ^ 6 + 4 * a ^ 5 * b + 2 * a ^ 4 * b ^ 2 + 2 * a ^ 3 * b ^ 3 - 3 * a ^ 2 * b ^ 4 - 2 * a * b ^ 5 - 3 * b ^ 6

/-- **`4f + h² = P`**. -/
theorem sextic (x : ℤ) : 4 * fC x + hC x ^ 2 = Hpoly x 1 := by
  unfold fC hC Hpoly; ring

/-- **Completing the square**: the golden curve is `Y² = P(x)` with `Y = 2y + h(x)`. -/
theorem complete_square (x y : ℤ) : y ^ 2 + hC x * y = fC x ↔ (2 * y + hC x) ^ 2 = Hpoly x 1 := by
  have e : (2 * y + hC x) ^ 2 - Hpoly x 1 = 4 * (y ^ 2 + hC x * y - fC x) := by
    rw [← sextic]; ring
  constructor
  · intro h; linarith
  · intro h; linarith

theorem Hpoly_cast (p : ℕ) (a b : ℤ) : ((Hpoly a b : ℤ) : ZMod p) = Hpoly (a : ZMod p) (b : ZMod p) := by
  unfold Hpoly; push_cast; ring

/-- **One-prime descent**: if `H` vanishes modulo `p` only at `(0, 0)`, then `Y² = −p·H(a, b)` has no solution with `a, b` coprime. -/
theorem no_point_of_roots (p : ℕ) [hp : Fact p.Prime] (hroot : ∀ u v : ZMod p, Hpoly u v = 0 → u = 0 ∧ v = 0)
    (a b Y : ℤ) (hab : IsCoprime a b) : Y ^ 2 ≠ -(p : ℤ) * Hpoly a b := by
  intro hY
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have h1 : (p : ℤ) ∣ Y ^ 2 := ⟨-Hpoly a b, by rw [hY]; ring⟩
  obtain ⟨k, rfl⟩ := hpZ.dvd_of_dvd_pow h1
  have hp0 : (p : ℤ) ≠ 0 := hpZ.ne_zero
  have h2 : Hpoly a b = -((p : ℤ) * k ^ 2) := by
    have : (p : ℤ) * ((p : ℤ) * k ^ 2) = (p : ℤ) * (-Hpoly a b) := by linear_combination hY
    have := mul_left_cancel₀ hp0 this
    linarith
  have h3 : ((Hpoly a b : ℤ) : ZMod p) = 0 := by
    rw [h2]; push_cast; simp
  rw [Hpoly_cast] at h3
  obtain ⟨ha, hb⟩ := hroot _ _ h3
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ha hb
  have : (p : ℤ) ∣ 1 := by
    obtain ⟨u, v, huv⟩ := hab
    rw [← huv]; exact dvd_add (dvd_mul_of_dvd_right ha u) (dvd_mul_of_dvd_right hb v)
  exact hpZ.not_dvd_one this

instance : Fact (Nat.Prime 43) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 67) := ⟨by norm_num⟩

/-- **Modulo 43 the sextic has no projective root**: `P mod 43` is a product of two irreducible cubics. -/
theorem roots_43 : ∀ u v : ZMod 43, Hpoly u v = 0 → u = 0 ∧ v = 0 := by
  unfold Hpoly; decide +kernel

/-- **Modulo 67 the same.** -/
theorem roots_67 : ∀ u v : ZMod 67, Hpoly u v = 0 → u = 0 ∧ v = 0 := by
  unfold Hpoly; decide +kernel

/-- **The twist by `−43` has no rational point** (projective, `a, b` coprime; `b = 0` is the points at infinity). -/
theorem no_point_43 (a b Y : ℤ) (hab : IsCoprime a b) : Y ^ 2 ≠ -43 * Hpoly a b := by
  have := no_point_of_roots 43 roots_43 a b Y hab
  exact_mod_cast this

/-- **The twist by `−67` has no rational point.** -/
theorem no_point_67 (a b Y : ℤ) (hab : IsCoprime a b) : Y ^ 2 ≠ -67 * Hpoly a b := by
  have := no_point_of_roots 67 roots_67 a b Y hab
  exact_mod_cast this

/-- From a rational point of `y² = −p·P(x)` to an integral projective one. -/
theorem integral_of_rat (p : ℕ) (x y : ℚ) (h : y ^ 2 = -(p : ℚ) * Hpoly x 1) :
    ∃ a b Y : ℤ, IsCoprime a b ∧ Y ^ 2 = -(p : ℤ) * Hpoly a b := by
  set a : ℤ := x.num
  set b : ℤ := (x.den : ℤ)
  have hb0 : (b : ℚ) ≠ 0 := by simp [b, x.den_nz]
  have hx : x = (a : ℚ) / b := (Rat.num_div_den x).symm
  have hab : IsCoprime a b := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [a, b, Int.gcd, Int.natAbs_natCast] using x.reduced
  have key : (y * (b : ℚ) ^ 3) ^ 2 = ((-(p : ℤ) * Hpoly a b : ℤ) : ℚ) := by
    have : Hpoly x 1 * (b : ℚ) ^ 6 = Hpoly (a : ℚ) (b : ℚ) := by
      rw [hx]; unfold Hpoly; field_simp
    push_cast
    rw [show Hpoly ((a : ℤ) : ℚ) ((b : ℤ) : ℚ) = ((Hpoly a b : ℤ) : ℚ) by unfold Hpoly; push_cast; ring] at this
    calc (y * (b : ℚ) ^ 3) ^ 2 = y ^ 2 * (b : ℚ) ^ 6 := by ring
      _ = -(p : ℚ) * (Hpoly x 1 * (b : ℚ) ^ 6) := by rw [h]; ring
      _ = _ := by rw [this]
  set q : ℚ := y * (b : ℚ) ^ 3
  have hden : q.den = 1 := by
    have h1 : (q ^ 2).den = 1 := by
      rw [key]; generalize -(p : ℤ) * Hpoly a b = z; rfl
    rw [Rat.den_pow] at h1
    simpa [Nat.pow_eq_one] using h1
  refine ⟨a, b, q.num, hab, ?_⟩
  have hq : q = (q.num : ℚ) := by
    have := Rat.num_div_den q
    rw [hden] at this
    simpa using this.symm
  have : ((q.num ^ 2 : ℤ) : ℚ) = ((-(p : ℤ) * Hpoly a b : ℤ) : ℚ) := by
    push_cast; rw [← hq]; exact_mod_cast key
  exact_mod_cast this

/-- **No rational `x, y` with `y² = −43·P(x)`.** -/
theorem no_rat_point_43 (x y : ℚ) : y ^ 2 ≠ -43 * Hpoly x 1 := by
  intro h
  obtain ⟨a, b, Y, hab, hY⟩ := integral_of_rat 43 x y (by exact_mod_cast h)
  exact no_point_43 a b Y hab (by exact_mod_cast hY)

/-- **No rational `x, y` with `y² = −67·P(x)`.** -/
theorem no_rat_point_67 (x y : ℚ) : y ^ 2 ≠ -67 * Hpoly x 1 := by
  intro h
  obtain ⟨a, b, Y, hab, hY⟩ := integral_of_rat 67 x y (by exact_mod_cast h)
  exact no_point_67 a b Y hab (by exact_mod_cast hY)

/-! ## The line `𝔽₄ = ℤ[φ]/2` -/

/-- Multiplication by `w` on `𝔽₄ = 𝔽₂[w]/(w² + w + 1)` in the basis `1, w`: `a + bw ↦ b + (a + b)w`. -/
def W : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 1]

/-- `w² + w + 1 = 0`: `W` is multiplication by a root of the golden polynomial modulo 2. -/
theorem W_golden : W * W + W + 1 = 0 := by decide

/-- **On `𝔽₄` an alternating pairing with `w` self-adjoint is degenerate**: if `Wᵀ M = M W` and `x·(M x) = 0` for every `x`, some
nonzero `x` pairs to zero with everything. -/
theorem alternating_degenerate (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) (hself : W.transpose * M = M * W)
    (halt : ∀ x : Fin 2 → ZMod 2, x ⬝ᵥ (M *ᵥ x) = 0) :
    ∃ x : Fin 2 → ZMod 2, x ≠ 0 ∧ ∀ y : Fin 2 → ZMod 2, x ⬝ᵥ (M *ᵥ y) = 0 := by
  revert M
  decide

/-- **A non-alternating one exists**: the trace form, matrix `W`, is self-adjoint for `w`, symmetric, nondegenerate, and has
`B(w, w) = 1`. -/
theorem trace_form : W.transpose * W = W * W ∧ W.transpose = W ∧
    (∀ x : Fin 2 → ZMod 2, x ≠ 0 → ∃ y : Fin 2 → ZMod 2, x ⬝ᵥ (W *ᵥ y) ≠ 0) ∧
    (![0, 1] : Fin 2 → ZMod 2) ⬝ᵥ (W *ᵥ ![0, 1]) = 1 := by
  decide

end RH.GoldenTwists
