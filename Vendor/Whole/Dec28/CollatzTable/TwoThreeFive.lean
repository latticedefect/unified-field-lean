import Vendor.Nov03.TriangleFamily
import Vendor.Nov03.GoldenDigamma
import Vendor.Whole.Dec23.QueensKerr.HoleTriple
import Vendor.Whole.Dec23.QueensKerr.HorizonMap
import Vendor.Whole.Dec24.GravityLaw.TwoDim.Area
import Vendor.Whole.Dec27.Collatz.CycleLens
import Vendor.Whole.Dec27.Collatz.CycleGapPrimes
import Vendor.Whole.Dec27.Collatz.CycleIcosian
import Vendor.Whole.Dec27.Collatz.FiveLevels

/-!
# `2 + 3 = 5`: the table in the triangle family, the spherical wall, Herschfeld's gap `5`, and the icosian tower

Tom, 2026-12-28: "and 2+3=5", "the 2,35 proof more", after "can you join them prove them" (the corners' 2 and 3, `π`, and Collatz).

**What was there.** `RH.TriangleFamily.groupArea p q s = 2π(1 − 1/p − 1/q − 1/s)`, the area of the `(p, q, s)` orbifold, `⊤` a
cusp (`Definitions/Def_RH_Triangle_TriangleFamily.lean`). The extremal hole of 8 dimensions carries the triple `(2, 3, 5)`, the
orders above 1 of the 120 unit icosians modulo `±1`, `2 · 3 · 5 = 30` is the Coxeter number of `E₈`, and Beal's theorem singles out
dimension 8 (`RH.QueensKerr.cell_tfae`, `cell_icosahedral`, `HorizonMap.klein_icosahedral`, `cell_only_arithmetic`). The golden
periods of `ζ₅` are `φ⁻¹` and `−φ`, swapped by Frobenius at `2` (`RH.GoldenDigamma.periods_golden_vendored`,
`frobenius_two_swaps_vendored`). Gersonides (`RH.Collatz.gersonides`) forces every cycle other than `1 → 2 → 1` to have a prime
`p ≥ 5` dividing its gap `2^K − 3^m` (`RH.Collatz.nontrivial_cycle_prime`), and the `5`-part of any cycle's gap is its depth in the
cyclotomic `ℤ₅`-tower of the icosians (`RH.Collatz.frob_pow_eq_iff`, `cycle_icosian`, `trivial_cycle_off_tower`). The areas at `5`
and `7` and Riemann–Hurwitz for Klein's quartic were there too (`groupArea_icosahedral_vendored`, `groupArea_klein_vendored`,
`klein_riemann_hurwitz_vendored`), and so was the sign along the holes' own triples `(k, k + 1, 2k + 1)` (`triple_area_neg_iff`).

**1. The table and the complete spherical classification.**
* **`table_is_half_modular`**: Hartnoll and Yang's table is half the `(2, 3, ∞)` orbifold: its area `π/6` is
  `groupArea 2 3 ⊤ / 2`.
* **`two_three_spherical_iff`**, **`two_three_flat_iff`**, **`two_three_hyperbolic_iff`**: `(2, 3, n)` is spherical iff `n ≤ 5`,
  flat iff `n = 6`, and hyperbolic iff `n ≥ 7`.
* **`two_three_signs`**, **`icosahedral_orbifold_order`**: `groupArea 2 3 5 = −π/15` (`60 = |A₅| = 120/2` copies cover the sphere),
  `groupArea 2 3 6 = 0`, `groupArea 2 3 7 = π/21` (`84` is Hurwitz's constant; `168 · groupArea 2 3 7 = surfaceArea 3`), and the
  cusp adds `2π/5` to the last spherical member.
* **`last_spherical_iff`**: for `p, q ≥ 2`, `pq − 1 = p + q` iff `{p, q} = {2, 3}` (`(p − 1)(q − 1) = 2`).
* **`spherical_classification`**, **`spherical_primes_unique`**: among all ordered triples `2 ≤ p ≤ q ≤ r`, `(p, q, r)` is
  spherical iff `(2, 2, r)` or `(2, 3, r)` with `r ≤ 5`; hence `(2, 3, 5)` is the **unique** spherical triple of distinct primes.

**2. Herschfeld's theorem (`2^K − 3^m = 5`) and the hyperbolic threshold for Collatz gaps.**
* **`herschfeld_five`** (Herschfeld 1936): `2^K = 3^m + 5` iff `(K, m) = (3, 1)` or `(5, 3)` (proved mod `64` and mod `17`).
* **`patGap_not_dvd_five_3_1`**, **`patGap_not_dvd_five_5_3`**: none of the 3 patterns of `(K = 3, m = 1)` and none of the 10
  patterns of `(K = 5, m = 3)` has `5 ∣ patGap ε K`.
* **`gap_five_no_cycle`**: **no** positive Collatz cycle of any length has gap `2^K − 3^m = 5`.
* **`nontrivial_cycle_gap_ge_seven`**, **`nontrivial_cycle_gap_hyperbolic`**: every cycle other than `1 → 2 → 1` (once round) has
  gap `D = 2^K − 3^m ≥ 7`, so its `(2, 3, D)` triangle is **hyperbolic** (`0 < groupArea 2 3 D`); and `D = 7` is sharp, attained
  by `1 → 2 → 1` twice round (`K = 4, m = 2, 2⁴ − 3² = 7`).

**3. Wiring the `(2, 3, 5)` cell, Klein's identity, and the icosian–Collatz Galois bridge.**
* **`five`**: `2 + 3 = 2 · 3 − 1 = 2³ − 3 = 5`, `(2, 3, 5)` is spherical, and `fifthPat` has no cycle.
* **`two_three_five_cell_and_klein`**: joins `(2, 3, 5)` to the 8D Myers–Perry cell (`cell_tfae`, Beal's theorem), the 120 unit
  icosians (`cell_icosahedral`, `orders_235`), `E₈`'s Coxeter number `30`, the `(2, 5, 6)` golden arithmetic triangle (`cell_kappa`,
  `cell_only_arithmetic`), and Klein's identity `T² + H³ = 1728 f⁵`.
* **`two_three_five_galois_bridge`**: the algebraic bridge at `p = 5`: `ℚ(√5)` (the field of the icosians) sits inside `ℚ(ζ₅)` via
  the golden Gauss periods `φ⁻¹` and `−φ`, swapped by Frobenius at `2`; both `2` and `3` have order `4 · 5ⁿ`, that of
  `Gal(ℚ(ζ_{5^{n+1}})/ℚ)`; a gap `2^K − 3^m` is divisible by `5^{n+1}` iff `σ₂^K = σ₃^m` on `ℚ(ζ_{5^{n+1}})` (`frob_pow_eq_iff`), at `n = 0` iff
  `K ≡ 3m mod 4`; `1 → 2 → 1` sits off every layer (`trivial_cycle_off_tower`); and every other cycle has a prime `p ≥ 5` of its gap
  where the reciprocal heights sum to zero (`nontrivial_cycle_prime`) and a hyperbolic gap `D ≥ 7`.

**Triviality check.** Not put in: that no cycle has gap `5` (`gap_five_no_cycle`), which takes Herschfeld's equation for every `K`, `m`
and the `3 + 10` patterns; and that `(2, 3, 5)` is the only spherical triple of three primes. `nontrivial_cycle_gap_hyperbolic` is
`D ≥ 7` read on the triangle `(2, 3, D)`: the triangle group does not act on the cycle here, so the word hyperbolic adds nothing to the
number. `five`, `two_three_five_cell_and_klein` and `two_three_five_galois_bridge` put theorems of the tree side by side.

**Not here.** A gap `7` for a cycle other than `1 → 2 → 1` twice round is not excluded; nor is any larger gap.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CollatzTable

open Real RH.TriangleFamily RH.Collatz

/-! ## 1. The table and the spherical classification of triangle triples -/

/-- **The table is half the `(2, 3, ∞)` orbifold.** -/
theorem table_is_half_modular :
    ∫⁻ q in RH.BilliardBound.table, (((1 / ‖q.2‖₊) ^ 2 : NNReal) : ENNReal) = ENNReal.ofReal (groupArea 2 3 ⊤ / 2) := by
  rw [RH.GravityLaw.TwoDim.lintegral_table_density, groupArea, invOrd_top_vendored, invOrd_ofNat_vendored,
    invOrd_ofNat_vendored]
  congr 1
  push_cast
  ring

/-- **`(2, 3, n)` is spherical exactly when `n ≤ 5`.** -/
theorem two_three_spherical_iff {n : ℕ} (hn : 0 < n) : groupArea 2 3 (n : ℕ∞) < 0 ↔ n ≤ 5 := by
  rw [groupArea, invOrd_ofNat_vendored, invOrd_ofNat_vendored, invOrd_coe_vendored]
  have hp := pi_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro h
    by_contra hc
    rw [not_le] at hc
    have h6 : (6 : ℝ) ≤ n := by exact_mod_cast hc
    have : 1 / (n : ℝ) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) h6
    push_cast at h
    nlinarith
  · intro h
    have h5 : (n : ℝ) ≤ 5 := by exact_mod_cast h
    have : 1 / 5 ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hnR h5
    push_cast
    nlinarith

/-- **`(2, 3, n)` is flat (area `0`) exactly when `n = 6`.** -/
theorem two_three_flat_iff {n : ℕ} (hn : 0 < n) : groupArea 2 3 (n : ℕ∞) = 0 ↔ n = 6 := by
  rw [groupArea, invOrd_ofNat_vendored, invOrd_ofNat_vendored, invOrd_coe_vendored]
  have hp := pi_pos
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro h
    have h0 : 1 - 1 / ((2 : ℕ) : ℝ) - 1 / ((3 : ℕ) : ℝ) - 1 / (n : ℝ) = 0 := by nlinarith
    push_cast at h0
    have hinv : 1 / (n : ℝ) = 1 / 6 := by linarith
    have hn6 : (n : ℝ) = 6 := by
      have := congrArg Inv.inv hinv
      simpa using this
    exact_mod_cast hn6
  · rintro rfl
    push_cast
    ring

/-- `(2, 3, n)` has positive area exactly when `7 ≤ n`. -/
theorem two_three_area_pos_iff {n : ℕ} (hn : 0 < n) : 0 < groupArea 2 3 (n : ℕ∞) ↔ 7 ≤ n := by
  constructor
  · intro h
    by_contra hc
    rcases (show n ≤ 5 ∨ n = 6 by omega) with h5 | h6
    · exact lt_asymm h ((two_three_spherical_iff hn).2 h5)
    · exact h.ne' ((two_three_flat_iff hn).2 h6)
  · intro h
    rcases lt_trichotomy (groupArea 2 3 (n : ℕ∞)) 0 with h0 | h0 | h0
    · have := (two_three_spherical_iff hn).1 h0; omega
    · have := (two_three_flat_iff hn).1 h0; omega
    · exact h0

/-- **`(2, 3, n)` is hyperbolic exactly when `7 ≤ n`**, by its area and by the angles (`TriType.IsHyperbolic`). -/
theorem two_three_hyperbolic_iff {n : ℕ} (hn : 0 < n) :
    (0 < groupArea 2 3 (n : ℕ∞) ↔ 7 ≤ n) ∧ ((TriType.mk 2 3 (n : ℕ∞)).IsHyperbolic ↔ 7 ≤ n) := by
  refine ⟨two_three_area_pos_iff hn, ?_, ?_⟩
  · rintro ⟨-, -, -, h⟩
    have h' : invOrd 2 + invOrd 3 + invOrd (n : ℕ∞) < 1 := h
    refine (two_three_area_pos_iff hn).1 ?_
    rw [groupArea]
    exact mul_pos (mul_pos two_pos pi_pos) (by linarith)
  · intro h7
    have h := (two_three_area_pos_iff hn).2 h7
    rw [groupArea] at h
    have h' : 0 < 1 - invOrd 2 - invOrd 3 - invOrd (n : ℕ∞) := (pos_iff_pos_of_mul_pos h).1 (mul_pos two_pos pi_pos)
    have h1 : (2 : ℕ∞) ≤ 2 := le_refl _
    have h2 : (2 : ℕ∞) ≤ 3 := by exact_mod_cast (show (2 : ℕ) ≤ 3 by norm_num)
    have h3 : (2 : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast (show 2 ≤ n by omega)
    have h4 : invOrd 2 + invOrd 3 + invOrd (n : ℕ∞) < 1 := by linarith
    exact ⟨h1, h2, h3, h4⟩

/-- **The signs at 5, 6, 7 and the cusp.** -/
theorem two_three_signs :
    groupArea 2 3 5 = -(π / 15) ∧ groupArea 2 3 6 = 0 ∧ 0 < groupArea 2 3 7 ∧
      groupArea 2 3 ⊤ - groupArea 2 3 5 = 2 * π / 5 := by
  have i2 : invOrd (2 : ℕ∞) = 1 / 2 := by rw [invOrd_ofNat_vendored]; norm_num
  have i3 : invOrd (3 : ℕ∞) = 1 / 3 := by rw [invOrd_ofNat_vendored]; norm_num
  have i5 : invOrd (5 : ℕ∞) = 1 / 5 := by rw [invOrd_ofNat_vendored]; norm_num
  have i6 : invOrd (6 : ℕ∞) = 1 / 6 := by rw [invOrd_ofNat_vendored]; norm_num
  have i7 : invOrd (7 : ℕ∞) = 1 / 7 := by rw [invOrd_ofNat_vendored]; norm_num
  simp only [groupArea, i2, i3, i5, i6, i7, invOrd_top_vendored]
  have hp := pi_pos
  refine ⟨by ring, by ring, by nlinarith, by ring⟩

/-- **The icosahedral and Hurwitz orbifold counts**: `60 = |A₅| = 120 / 2` copies of `(2, 3, 5)` tile the sphere of area `4π`;
`84` copies of `(2, 3, 7)` have area `4π` (Hurwitz's `84(g − 1)` threshold, with `168` for Klein's quartic of genus `3`). -/
theorem icosahedral_orbifold_order :
    60 * (-groupArea 2 3 5) = 4 * π ∧ 84 * groupArea 2 3 7 = 4 * π ∧ 168 * groupArea 2 3 7 = surfaceArea 3 := by
  have h7 : groupArea 2 3 7 = π / 21 := by
    rw [groupArea, invOrd_ofNat_vendored, invOrd_ofNat_vendored, invOrd_ofNat_vendored]
    push_cast; ring
  refine ⟨by rw [two_three_signs.1]; ring, by rw [h7]; ring, klein_riemann_hurwitz_vendored⟩

/-- **`pq − 1 = p + q` for `p, q ≥ 2` only at `{2, 3}`**: `(p − 1)(q − 1) = 2`. -/
theorem last_spherical_iff {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    p * q - 1 = p + q ↔ (p = 2 ∧ q = 3) ∨ (p = 3 ∧ q = 2) := by
  constructor
  · intro h
    have hpq : p * q = p + q + 1 := by
      have : 1 ≤ p * q := Nat.one_le_iff_ne_zero.2 (by positivity)
      omega
    have key : (p - 1) * (q - 1) = 2 := by
      zify [show 1 ≤ p by omega, show 1 ≤ q by omega] at hpq ⊢
      nlinarith
    have hp1 : p - 1 ∣ 2 := Dvd.intro _ key
    have hle : p - 1 ≤ 2 := Nat.le_of_dvd (by norm_num) hp1
    have hp3 : p ≤ 3 := by omega
    interval_cases p <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- **Complete classification of spherical triangle triples**: for `2 ≤ p ≤ q ≤ r`, the orbifold `(p, q, r)` is spherical
(`groupArea p q r < 0`) iff it is dihedral `(2, 2, r)` or Platonic `(2, 3, r)` with `r ∈ {3, 4, 5}`. -/
theorem spherical_classification {p q r : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r) :
    groupArea (p : ℕ∞) (q : ℕ∞) (r : ℕ∞) < 0 ↔ (p = 2 ∧ q = 2) ∨ (p = 2 ∧ q = 3 ∧ r ≤ 5) := by
  have hpi := pi_pos
  constructor
  · intro h
    rw [groupArea, invOrd_coe_vendored, invOrd_coe_vendored, invOrd_coe_vendored] at h
    have hsum : (1 : ℝ) < 1 / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ) := by nlinarith
    have hp2 : p = 2 := by
      by_contra hne
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
      have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
      have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast (show 3 ≤ r by omega)
      have a1 : 1 / (p : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hp3
      have a2 : 1 / (q : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hq3
      have a3 : 1 / (r : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hr3
      linarith
    subst hp2
    have hqle : q ≤ 3 := by
      by_contra hc
      have hq4 : (4 : ℝ) ≤ q := by exact_mod_cast (show 4 ≤ q by omega)
      have hr4 : (4 : ℝ) ≤ r := by exact_mod_cast (show 4 ≤ r by omega)
      have a2 : 1 / (q : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hq4
      have a3 : 1 / (r : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hr4
      push_cast at hsum
      linarith
    have hq23 : q = 2 ∨ q = 3 := by omega
    rcases hq23 with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · refine Or.inr ⟨rfl, rfl, ?_⟩
      have hlt : groupArea 2 3 (r : ℕ∞) < 0 := by
        rw [groupArea, invOrd_ofNat_vendored, invOrd_ofNat_vendored, invOrd_coe_vendored]
        push_cast at h ⊢
        exact h
      exact (two_three_spherical_iff (by omega)).1 hlt
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, hr5⟩)
    · rw [groupArea, invOrd_coe_vendored, invOrd_coe_vendored]
      have hr : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
      have : (0 : ℝ) < 1 / (r : ℝ) := by positivity
      push_cast
      nlinarith
    · have hlt := (two_three_spherical_iff (by omega)).2 hr5
      simpa using hlt

/-- **`(2, 3, 5)` is the unique spherical triple of distinct primes.** -/
theorem spherical_primes_unique {p q r : ℕ} :
    (p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ groupArea (p : ℕ∞) (q : ℕ∞) (r : ℕ∞) < 0) ↔
      p = 2 ∧ q = 3 ∧ r = 5 := by
  constructor
  · rintro ⟨hp, hq, hr, hpq, hqr, harea⟩
    have hc := (spherical_classification hp.two_le hpq.le hqr.le).1 harea
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hr5⟩
    · omega
    · refine ⟨rfl, rfl, ?_⟩
      have hr4 : r ≠ 4 := by rintro rfl; exact absurd hr (by decide)
      omega
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    simpa using (two_three_spherical_iff (n := 5) (by norm_num)).2 (by norm_num)

/-! ## 2. Herschfeld's theorem (`2^K − 3^m = 5`) and the hyperbolic threshold for Collatz gaps -/

/-- If `a^p` is one mod `N`, the powers of `a` mod `N` depend only on the exponent mod `p`. -/
theorem pow_mod_period {a N p : ℕ} (h : a ^ p % N = 1 % N) (m : ℕ) : a ^ m % N = a ^ (m % p) % N := by
  have h1 := (show a ^ p ≡ 1 [MOD N] from h).pow (m / p)
  rw [one_pow] at h1
  have h2 := (Nat.ModEq.refl (a ^ (m % p)) : a ^ (m % p) ≡ a ^ (m % p) [MOD N]).mul h1
  rw [mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at h2
  exact h2

/-- **Herschfeld (1936)**: `2^K = 3^m + 5` holds in `ℕ` iff `(K, m) = (3, 1)` (`8 = 3 + 5`) or `(K, m) = (5, 3)` (`32 = 27 + 5`).
Proved elementarily mod `64` (forcing `m ≡ 11 mod 16` for `K ≥ 6`) and mod `17` (`3^11 + 5 ≡ 12 mod 17`, not a power of `2`). -/
theorem herschfeld_five {K m : ℕ} : 2 ^ K = 3 ^ m + 5 ↔ (K = 3 ∧ m = 1) ∨ (K = 5 ∧ m = 3) := by
  constructor
  · intro h
    have hK6 : K < 6 := by
      by_contra hc
      rw [not_lt] at hc
      have h64 : 2 ^ K % 64 = 0 := by
        rw [show K = 6 + (K - 6) by omega, pow_add]
        norm_num [Nat.mul_mod_right]
      have h3m64 : (3 ^ (m % 16) + 5) % 64 = 0 := by
        have hpow : 3 ^ m % 64 = 3 ^ (m % 16) % 64 := pow_mod_period (by norm_num) m
        rw [Nat.add_mod, ← hpow, ← Nat.add_mod, ← h, h64]
      have hm11 : m % 16 = 11 := by
        have hcheck : ∀ r < 16, (3 ^ r + 5) % 64 = 0 → r = 11 := by decide
        exact hcheck (m % 16) (Nat.mod_lt m (by norm_num)) h3m64
      have h3m17 : (3 ^ m + 5) % 17 = 12 := by
        have hpow : 3 ^ m % 17 = 3 ^ (m % 16) % 17 := pow_mod_period (by norm_num) m
        rw [Nat.add_mod, hpow, hm11]
        norm_num
      have h2K17 : 2 ^ K % 17 = 2 ^ (K % 8) % 17 := pow_mod_period (by norm_num) K
      have hno : ∀ r < 8, 2 ^ r % 17 ≠ 12 := by decide
      exact hno (K % 8) (Nat.mod_lt K (by norm_num)) (by rw [← h2K17, h, h3m17])
    have h3 : 1 ≤ 3 ^ m := Nat.one_le_pow _ _ (by norm_num)
    interval_cases K
    · omega
    · omega
    · omega
    · left
      refine ⟨rfl, ?_⟩
      have h1 : 3 ^ m = 3 ^ 1 := by omega
      exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) h1
    · have h3m : 3 ^ m = 11 := by omega
      rcases m with _ | _ | _ | m
      · norm_num at h3m
      · norm_num at h3m
      · norm_num at h3m
      · have : 27 ≤ 3 ^ (m + 3) := by
          calc 27 = 3 ^ 3 := by norm_num
            _ ≤ 3 ^ (m + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    · right
      refine ⟨rfl, ?_⟩
      have h1 : 3 ^ m = 3 ^ 3 := by omega
      exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) h1
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

private def patGapBool3 (b0 b1 b2 : Bool) : ℕ :=
  let s0 := 0
  let s1 := if b0 then 3 * s0 + 1 else s0
  let s2 := if b1 then 3 * s1 + 2 else s1
  if b2 then 3 * s2 + 4 else s2

private def patOddBool3 (b0 b1 b2 : Bool) : ℕ :=
  (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0)

private theorem patGapBool3_no_five :
    ∀ b0 b1 b2 : Bool, patOddBool3 b0 b1 b2 = 1 → ¬(5 ∣ patGapBool3 b0 b1 b2) := by decide

private def patGapBool5 (b0 b1 b2 b3 b4 : Bool) : ℕ :=
  let s0 := 0
  let s1 := if b0 then 3 * s0 + 1 else s0
  let s2 := if b1 then 3 * s1 + 2 else s1
  let s3 := if b2 then 3 * s2 + 4 else s2
  let s4 := if b3 then 3 * s3 + 8 else s3
  if b4 then 3 * s4 + 16 else s4

private def patOddBool5 (b0 b1 b2 b3 b4 : Bool) : ℕ :=
  (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
    (if b3 then 1 else 0) + (if b4 then 1 else 0)

private theorem patGapBool5_no_five :
    ∀ b0 b1 b2 b3 b4 : Bool, patOddBool5 b0 b1 b2 b3 b4 = 3 → ¬(5 ∣ patGapBool5 b0 b1 b2 b3 b4) := by decide

/-- **None of the 3 patterns of `(K = 3, m = 1)` has `5 ∣ patGap`.** -/
theorem patGap_not_dvd_five_3_1 (ε : ℕ → Bool) (hm : patOdd ε 3 = 1) : ¬(5 ∣ patGap ε 3) := by
  have hodd : patOdd ε 3 = patOddBool3 (ε 0) (ε 1) (ε 2) := by
    simp only [patOdd_succ, show patOdd ε 0 = 0 from rfl, zero_add, patOddBool3]
  have hgap : patGap ε 3 = patGapBool3 (ε 0) (ε 1) (ε 2) := by
    simp only [patGap, patGapBool3]; norm_num
  rw [hgap]
  exact patGapBool3_no_five (ε 0) (ε 1) (ε 2) (hodd ▸ hm)

/-- **None of the 10 patterns of `(K = 5, m = 3)` has `5 ∣ patGap`.** -/
theorem patGap_not_dvd_five_5_3 (ε : ℕ → Bool) (hm : patOdd ε 5 = 3) : ¬(5 ∣ patGap ε 5) := by
  have hodd : patOdd ε 5 = patOddBool5 (ε 0) (ε 1) (ε 2) (ε 3) (ε 4) := by
    simp only [patOdd_succ, show patOdd ε 0 = 0 from rfl, zero_add, patOddBool5]
  have hgap : patGap ε 5 = patGapBool5 (ε 0) (ε 1) (ε 2) (ε 3) (ε 4) := by
    simp only [patGap, patGapBool5]; norm_num
  rw [hgap]
  exact patGapBool5_no_five (ε 0) (ε 1) (ε 2) (ε 3) (ε 4) (hodd ▸ hm)

/-- **No positive Collatz cycle of any length has gap `2^K − 3^m = 5`.** By `herschfeld_five`, the only pairs `(K, m)` with gap
`5` are `(3, 1)` and `(5, 3)`, and none of their `3 + 10` parity patterns satisfies `5 ∣ patGap`. -/
theorem gap_five_no_cycle {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n) :
    2 ^ K - 3 ^ (oddSteps n K).card ≠ 5 := by
  intro h5
  have hlt := (three_pow_lt_two_pow hn hK0 hK).2
  have haff := orbit_affine n K
  rw [hK] at haff
  have hdvd : 5 ∣ patGap (natPat n) K := by
    rw [patGap_natPat]
    refine ⟨n, ?_⟩
    have hgap : gapSum n K = (2 ^ K - 3 ^ (oddSteps n K).card) * n := by
      have : 3 ^ (oddSteps n K).card * n + gapSum n K = 2 ^ K * n := haff.symm
      rw [Nat.sub_mul]
      have : 3 ^ (oddSteps n K).card * n ≤ 2 ^ K * n := Nat.mul_le_mul_right n hlt.le
      omega
    rw [hgap, h5]
  have heq : 2 ^ K = 3 ^ (oddSteps n K).card + 5 := by omega
  rcases herschfeld_five.1 heq with ⟨hK3, hm1⟩ | ⟨hK5, hm3⟩
  · subst hK3
    exact patGap_not_dvd_five_3_1 (natPat n) (by rw [patOdd_natPat]; exact hm1) hdvd
  · subst hK5
    exact patGap_not_dvd_five_5_3 (natPat n) (by rw [patOdd_natPat]; exact hm3) hdvd

/-- **Every cycle other than `1 → 2 → 1` (once round) has gap `2^K − 3^m ≥ 7`.** Gap `1` is `1 → 2 → 1` (`cycle_gap_one`);
gaps `2, 4, 6` are excluded by `gap_not_two`; gap `3` by `gap_not_three`; gap `5` by `gap_five_no_cycle`. -/
theorem nontrivial_cycle_gap_ge_seven {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n)
    (hnt : ¬(K = 2 ∧ (oddSteps n K).card = 1)) : 7 ≤ 2 ^ K - 3 ^ (oddSteps n K).card := by
  have hm := (three_pow_lt_two_pow hn hK0 hK).1.card_pos
  have hlt := (three_pow_lt_two_pow hn hK0 hK).2
  set D := 2 ^ K - 3 ^ (oddSteps n K).card with hDdef
  have hDpos : 0 < D := by omega
  have hD1 : D ≠ 1 := fun h => hnt ⟨(cycle_gap_one hn hK0 hK h).1, (cycle_gap_one hn hK0 hK h).2.1⟩
  have hD5 : D ≠ 5 := gap_five_no_cycle hn hK0 hK
  have hcast : ((D : ℕ) : ℤ) = (2 : ℤ) ^ K - 3 ^ (oddSteps n K).card := by
    rw [hDdef, Nat.cast_sub hlt.le]; push_cast; ring
  have hnot2 : ¬(2 ∣ D) := fun h => gap_not_two hK0 (oddSteps n K).card (by rw [← hcast]; exact_mod_cast h)
  have hnot3 : ¬(3 ∣ D) := fun h => gap_not_three K hm (by rw [← hcast]; exact_mod_cast h)
  omega

/-- **Every cycle other than `1 → 2 → 1` (once round) has a hyperbolic `(2, 3, D)` triangle**, and `D = 7` is sharp:
`1 → 2 → 1` twice round (`K = 4, m = 2`) has gap `2⁴ − 3² = 7`, landing on Hurwitz's `(2, 3, 7)` triangle. -/
theorem nontrivial_cycle_gap_hyperbolic {n K : ℕ} (hn : 0 < n) (hK0 : 0 < K) (hK : orbit n K = n)
    (hnt : ¬(K = 2 ∧ (oddSteps n K).card = 1)) :
    0 < groupArea 2 3 ((2 ^ K - 3 ^ (oddSteps n K).card : ℕ) : ℕ∞) ∧
      (TriType.mk 2 3 ((2 ^ K - 3 ^ (oddSteps n K).card : ℕ) : ℕ∞)).IsHyperbolic ∧
      (orbit 1 4 = 1 ∧ 2 ^ 4 - 3 ^ (oddSteps 1 4).card = 7) := by
  have h7 := nontrivial_cycle_gap_ge_seven hn hK0 hK hnt
  have hhyp := two_three_hyperbolic_iff (n := 2 ^ K - 3 ^ (oddSteps n K).card) (by omega)
  exact ⟨hhyp.1.2 h7, hhyp.2.2 h7, by decide, by decide⟩

/-! ## 3. The `(2, 3, 5)` cell, Klein's identity, and the icosian–Collatz Galois bridge -/

/-- **`5`**: `2 + 3 = 2 · 3 − 1 = 2³ − 3 = 5`; the triple `(2, 3, 5)` is spherical, of area `−π/15`; and the Collatz pattern of three
steps with one odd, whose gap is `5`, has no cycle. -/
theorem five :
    2 + 3 = 5 ∧ 2 * 3 - 1 = 5 ∧ 2 ^ 3 - 3 = 5 ∧ groupArea 2 3 5 < 0 ∧
      ¬∃ N : ℕ, RH.Collatz.orbit N 3 = N ∧ ∀ i < 3, (RH.Collatz.orbit N i % 2 = 1 ↔ RH.Collatz.fifthPat i = true) := by
  refine ⟨rfl, rfl, rfl, ?_, RH.Collatz.fifth_no_cycle⟩
  rw [two_three_signs.1]
  have := pi_pos
  linarith

/-- **The `(2, 3, 5)` cell, the icosians, `E₈`, Beal, and Klein**:
- Among `k ≥ 2`, the 8D extremal hole (`k = 2`) is equivalently: all three of `(k, k + 1, 2k + 1)` prime, spherical
  `(k, k + 1, 2k + 1)`, or `a^k + b^(k+1) = c^(2k+1)` solvable in coprime positive integers (Beal's theorem);
- Its triple `(2, 3, 5)` is the orders `> 1` of the 120 unit icosians modulo `±1` (`30, 40, 48` of orders `2, 3, 5`), with
  `groupArea 2 3 5 = −π/15` and `2 · 3 · 5 = 30 = orderOf coxE8`;
- Its horizon triangle `(2, 5, 6)` has golden invariant `φ`, and from dimension 8 on it is the only hole whose conjugate invariant is
  negative (`cell_only_arithmetic`);
- Klein's identity `T² + H³ = 1728 f⁵` carries the exponents `2, 3, 5`. -/
theorem two_three_five_cell_and_klein :
    (∀ {k : ℕ}, 2 ≤ k → List.TFAE [2 * k + 4 = 8, k.Prime ∧ (k + 1).Prime ∧ (2 * k + 1).Prime,
        groupArea (k : ℕ∞) ((k + 1 : ℕ) : ℕ∞) ((2 * k + 1 : ℕ) : ℕ∞) < 0,
        ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ Nat.Coprime a b ∧ a ^ k + b ^ (k + 1) = c ^ (2 * k + 1)]) ∧
      ((∀ u ∈ GoldenIcosian.units, RH.IcosianCorners.ordPM u = 1 ∨ RH.IcosianCorners.ordPM u = 2 ∨
          RH.IcosianCorners.ordPM u = 3 ∨ RH.IcosianCorners.ordPM u = 5) ∧
        ((GoldenIcosian.units.filter fun u => RH.IcosianCorners.ordPM u == 2).length = 30 ∧
          (GoldenIcosian.units.filter fun u => RH.IcosianCorners.ordPM u == 3).length = 40 ∧
          (GoldenIcosian.units.filter fun u => RH.IcosianCorners.ordPM u == 5).length = 48) ∧
        groupArea 2 3 5 = -(π / 15) ∧ 2 * 3 * 5 = orderOf RH.Connect.E8Arithmetic.coxE8) ∧
      (RH.QueensKerr.triKappa (π / 5) (π / 6) = goldenRatio ∧
        ∀ {k : ℕ}, 2 ≤ k → (RH.QueensKerr.triKappa (2 * (π / (2 * k + 1))) (π / (2 * k + 2)) < 0 ↔ k = 2)) ∧
      (∀ (x y : ℤ),
        (x ^ 30 + y ^ 30 + 522 * (x ^ 25 * y ^ 5 - x ^ 5 * y ^ 25) - 10005 * (x ^ 20 * y ^ 10 + x ^ 10 * y ^ 20)) ^ 2
          + (-(x ^ 20 + y ^ 20) + 228 * (x ^ 15 * y ^ 5 - x ^ 5 * y ^ 15) - 494 * (x ^ 10 * y ^ 10)) ^ 3
          = 1728 * (x * y * (x ^ 10 + 11 * (x ^ 5 * y ^ 5) - y ^ 10)) ^ 5) :=
  ⟨fun hk => RH.QueensKerr.cell_tfae hk,
    ⟨RH.QueensKerr.cell_icosahedral.2.1, RH.QueensKerr.cell_icosahedral.2.2.1, RH.QueensKerr.cell_icosahedral.2.2.2.1,
      by convert RH.QueensKerr.cell_icosahedral.2.2.2.2⟩,
    ⟨RH.QueensKerr.cell_kappa.1, fun hk => RH.QueensKerr.cell_only_arithmetic hk⟩,
    fun x y => RH.QueensKerr.klein_icosahedral x y⟩

/-- **The Galois bridge between the icosians and Collatz at `p = 5`**:
1. The golden periods of `ζ₅` are `φ⁻¹` and `−φ`, and Frobenius at `2` (`ζ₅ ↦ ζ₅²`) swaps them;
2. Frobenius at `2`, and `3` among the units mod `5^{n+1}`, have order `4 · 5ⁿ`, that of `Gal(ℚ(ζ_{5^{n+1}})/ℚ)`, at every layer `n`
   of the icosian `ℤ₅`-tower;
3. On layer `n`, `σ₂^K = σ₃^m ⟺ 5^{n+1} ∣ 2^K − 3^m`, and at `n = 0` this is `K ≡ 3m mod 4` (what a cycle on layer `n` must then
   satisfy is `RH.Collatz.cycle_icosian`);
4. `1 → 2 → 1` sits off every layer (`σ₂² ≠ σ₃`), while every other cycle has a prime `p ≥ 5` of its gap where the
   reciprocal heights add to zero (`nontrivial_cycle_prime`) and a hyperbolic gap `D ≥ 7`. -/
theorem two_three_five_galois_bridge :
    (RH.GoldenDigamma.period1 = ((goldenRatio⁻¹ : ℝ) : ℂ) ∧ RH.GoldenDigamma.period2 = ((-goldenRatio : ℝ) : ℂ) ∧
        RH.GoldenDigamma.zeta5 ^ 2 + (RH.GoldenDigamma.zeta5 ^ 4) ^ 2 = RH.GoldenDigamma.period2 ∧
        (RH.GoldenDigamma.zeta5 ^ 2) ^ 2 + (RH.GoldenDigamma.zeta5 ^ 3) ^ 2 = RH.GoldenDigamma.period1) ∧
      (∀ n, orderOf (frobAt n 2 (coprime_two_five_pow n)) = 4 * 5 ^ n ∧
        orderOf (3 : ZMod (5 ^ (n + 1))) = 4 * 5 ^ n) ∧
      (∀ n K m, (frobAt n 2 (coprime_two_five_pow n) ^ K = frobAt n 3 (coprime_three_five_pow n) ^ m ↔
          (5 : ℤ) ^ (n + 1) ∣ 2 ^ K - 3 ^ m)) ∧
      (∀ K m, (frobAt 0 2 (coprime_two_five_pow 0) ^ K = frobAt 0 3 (coprime_three_five_pow 0) ^ m ↔
          K % 4 = 3 * m % 4)) ∧
      (∀ n, frobAt n 2 (coprime_two_five_pow n) ^ 2 ≠ frobAt n 3 (coprime_three_five_pow n) ^ 1) ∧
      (∀ {n K : ℕ}, 0 < n → 0 < K → orbit n K = n → ¬(K = 2 ∧ (oddSteps n K).card = 1) →
        7 ≤ 2 ^ K - 3 ^ (oddSteps n K).card ∧
          ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ (p : ℤ) ∣ 2 ^ K - 3 ^ (oddSteps n K).card ∧
            ∑ j ∈ (Finset.range K).filter (fun j => natPat n j = true),
              (2 : ZMod p) ^ j * ((3 : ZMod p) ^ patOdd (natPat n) j)⁻¹ = 0) :=
  ⟨⟨RH.GoldenDigamma.periods_golden_vendored.1, RH.GoldenDigamma.periods_golden_vendored.2,
      RH.GoldenDigamma.frobenius_two_swaps_vendored.1, RH.GoldenDigamma.frobenius_two_swaps_vendored.2⟩,
    fun n => ⟨frob_two_order n, three_order n⟩,
    fun n K m => frob_pow_eq_iff n K m,
    fun K m => (frob_pow_eq_iff 0 K m).trans (by simpa using five_dvd_gap_iff K m),
    fun n => trivial_cycle_off_tower n,
    fun hn hK0 hK hnt => ⟨nontrivial_cycle_gap_ge_seven hn hK0 hK hnt, nontrivial_cycle_prime hn hK0 hK hnt⟩⟩

end RH.CollatzTable
