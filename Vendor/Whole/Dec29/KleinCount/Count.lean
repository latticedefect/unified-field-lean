import Mathlib
import Definitions.Def_RH_Triangle_PointCounts

/-!
# The Klein quartic over every `𝔽_p`: `p + 1` points unless `p ≡ 1 (mod 7)`, and `≡ 3 (mod 7)` points when it is

Tom, 2026-12-29: "Join the Klein quartic", "Tie the tree's Klein point counts to E³, the second point of Loeffler's genus".

The tree counts the points of `x³y + y³z + z³x = 0` over `𝔽_p` by the kernel at `p ≤ 31` (`RH.RHCurves.kleinCount`,
`Vendor/Nov02/PointCounts.lean`). The counts are `p + 1` at every one of those primes except `29`, where there are `24`. This file proves the
pattern for every prime.

* **`kleinCount_of_not_one`**: if `p % 7 ≠ 1`, then `kleinCount p = p + 1`, so the Frobenius trace on `H¹` is `0`. This covers `p = 7`, the bad
  prime. The proof:
  - Off the three coordinate points, a point is `[1 : y : z]` with `yz ≠ 0`.
  - The monomial map `(y, z) ↦ (u, w) = (y z⁻³, y³ z⁻²)` of the torus `(𝔽_p^×)²` has exponent matrix `[[1, −3], [3, −2]]`, of
    determinant 7. Its inverse is `(u, w) ↦ ((u⁻² w³)^k, (u⁻³ w)^k)` with `7k ≡ 1 (mod p − 1)`.
  - It carries `y + y³z + z³ = 0` to the line `u + w + 1 = 0`, which has `p − 2` points on the torus (`torus_card`, `line_card`).
* **`kleinCount_mod_seven`**: if `p % 7 = 1`, then `kleinCount p ≡ 3 (mod 7)`. A primitive 7th root of unity `ζ` acts by
  `[x : y : z] ↦ [ζx : ζ⁴y : ζ²z]`, freely off the three coordinate points (`seven_dvd_torus`, by the `p`-group fixed-point count). This
  is the order-7 element of the 168 symmetries of the curve, which with `±1` are the stabiliser of the second lattice class in Loeffler's
  genus (joins record §356).

What this shows. `Jac(X)` is `E³` over `ℚ̄`, with `E` the curve with CM by `ℤ[(1 + √−7)/2]` (the tree's `RH.OggShtuka.cm7`). Over `ℚ`,
`H¹(X) = H¹(E) ⊗ (1 ⊕ χ ⊕ χ²)`, with `χ` a cubic character mod 7. So the trace is `a_p(E)(1 + χ(p) + χ(p)²)`. It vanishes:
* by the cubic twist at `p ≡ 2, 4`;
* by `E`'s supersingularity at `p ≡ 3, 5, 6`;
* at the bad prime 7.

Only `p ≡ 1 (mod 7)` sees `E`, as `3 a_p(E)`. That last identity is a named statement in `ECubed.lean`, not proved here.
-/

set_option autoImplicit false

namespace RH.KleinCount

open Finset RH.RHCurves

variable {p : ℕ} [hp : Fact p.Prime]

instance (priority := 100) neZero_of_prime : NeZero p := ⟨hp.out.ne_zero⟩

/-! ## 1. Three coordinate points and the chart `x = 1` -/

/-- The chart `x = 1`: `kleinF 1 y z = y + y³z + z³`. -/
theorem kleinF_one (y z : ZMod p) : kleinF (1 : ZMod p) y z = y + y ^ 3 * z + z ^ 3 := by
  unfold kleinF; ring

/-- The points of the chart `x = 1`. -/
def chart (p : ℕ) [Fact p.Prime] : Finset (ZMod p × ZMod p) :=
  univ.filter fun v => v.1 + v.1 ^ 3 * v.2 + v.2 ^ 3 = 0

/-- The points of the chart with `yz ≠ 0`: the torus points of the curve. -/
def torus (p : ℕ) [Fact p.Prime] : Finset (ZMod p × ZMod p) := (chart p).filter fun v => v.1 ≠ 0 ∧ v.2 ≠ 0

/-- `kleinCount p` is the chart plus the two points `[0 : 1 : 0]` and `[0 : 0 : 1]`. -/
theorem kleinCount_eq : kleinCount p = (chart p).card + 2 := by
  have hB : ((univ : Finset (ZMod p)).filter (fun z => kleinF (0 : ZMod p) 1 z = 0)) = {0} := by
    ext z; simp [kleinF]
  have hC : kleinF (0 : ZMod p) 0 1 = 0 := by simp [kleinF]
  have hA : ((univ : Finset (ZMod p × ZMod p)).filter (fun v => kleinF (1 : ZMod p) v.1 v.2 = 0)) = chart p := by
    ext v; simp [chart, kleinF_one]
  unfold kleinCount
  rw [hB, hA, if_pos hC, card_singleton]

/-- The chart is the torus plus `[1 : 0 : 0]`. -/
theorem chart_card : (chart p).card = (torus p).card + 1 := by
  have h := card_filter_add_card_filter_not (s := chart p) (fun v : ZMod p × ZMod p => v.1 ≠ 0 ∧ v.2 ≠ 0)
  have h0 : (chart p).filter (fun v : ZMod p × ZMod p => ¬ (v.1 ≠ 0 ∧ v.2 ≠ 0)) = {0} := by
    ext ⟨y, z⟩
    simp only [chart, mem_filter, mem_univ, true_and, mem_singleton, Prod.mk_eq_zero]
    constructor
    · rintro ⟨h, hyz⟩
      by_cases hy : y = 0
      · subst hy
        have hz3 : z ^ 3 = 0 := by simpa using h
        exact ⟨rfl, pow_eq_zero_iff (by norm_num) |>.1 hz3⟩
      · have hz : z = 0 := by
          by_contra hz
          exact hyz ⟨hy, hz⟩
        subst hz
        exact ⟨by simpa using h, rfl⟩
    · rintro ⟨rfl, rfl⟩
      simp
  rw [h0, card_singleton] at h
  unfold torus
  omega

/-! ## 2. The line `u + w + 1 = 0` on the torus -/

/-- The torus points of the line `u + w + 1 = 0`. -/
def line (p : ℕ) [Fact p.Prime] : Finset (ZMod p × ZMod p) :=
  univ.filter fun w => w.1 ≠ 0 ∧ w.2 ≠ 0 ∧ w.1 + w.2 + 1 = 0

theorem line_card : (line p).card = p - 2 := by
  have hl : line p = (((univ : Finset (ZMod p)).erase 0).erase (-1)).map
      ⟨fun u => (u, -1 - u), fun a b h => (Prod.mk.inj h).1⟩ := by
    ext ⟨u, w⟩
    rw [mem_map]
    simp only [line, mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · rintro ⟨hu, hw, h⟩
      refine ⟨u, ⟨?_, hu⟩, ?_⟩
      · rintro rfl
        exact hw (by linear_combination h)
      · show (u, -1 - u) = (u, w)
        rw [show w = -1 - u by linear_combination h]
    · rintro ⟨a, ⟨ha1, ha0⟩, e⟩
      have e' : (a, -1 - a) = (u, w) := e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
      refine ⟨ha0, ?_, by ring⟩
      intro h
      exact ha1 (by linear_combination -h)
  have hm : (-1 : ZMod p) ∈ (univ : Finset (ZMod p)).erase 0 := mem_erase.2 ⟨neg_ne_zero.2 one_ne_zero, mem_univ _⟩
  rw [hl, card_map, card_erase_of_mem hm, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  omega

/-! ## 3. The monomial map of determinant 7 -/

/-- If `7 ∤ p − 1`, some `k` has `t^{7k} = t` for every `t ≠ 0` in `𝔽_p`. -/
theorem exists_pow_seven (h : p % 7 ≠ 1) : ∃ k : ℕ, ∀ t : ZMod p, t ≠ 0 → t ^ (7 * k) = t := by
  have h2 := hp.out.two_le
  have hcop : Nat.Coprime 7 (p - 1) := by
    refine (Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 fun hd => h ?_
    omega
  rcases Nat.lt_or_ge 1 (p - 1) with h1 | h1
  · obtain ⟨k, -, hk⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop h1
    refine ⟨k, fun t ht => ?_⟩
    conv_lhs => rw [← Nat.div_add_mod (7 * k) (p - 1), hk]
    rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one ht, one_pow, one_mul, pow_one]
  · refine ⟨1, fun t ht => ?_⟩
    rw [show 7 * 1 = (p - 1) * 6 + 1 by omega, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one ht, one_pow, one_mul,
      pow_one]

/-- The monomial map `(y, z) ↦ (y z⁻³, y³ z⁻²)`. -/
def mono (v : ZMod p × ZMod p) : ZMod p × ZMod p := (v.1 * (v.2 ^ 3)⁻¹, v.1 ^ 3 * (v.2 ^ 2)⁻¹)

/-- Its inverse, `(u, w) ↦ ((u⁻² w³)^k, (u⁻³ w)^k)`. -/
def monoInv (k : ℕ) (w : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (((w.1 ^ 2)⁻¹ * w.2 ^ 3) ^ k, ((w.1 ^ 3)⁻¹ * w.2) ^ k)

theorem key_y {y z : ZMod p} (hy : y ≠ 0) (hz : z ≠ 0) : ((y * (z ^ 3)⁻¹) ^ 2)⁻¹ * (y ^ 3 * (z ^ 2)⁻¹) ^ 3 = y ^ 7 := by
  field_simp

theorem key_z {y z : ZMod p} (hy : y ≠ 0) (hz : z ≠ 0) : ((y * (z ^ 3)⁻¹) ^ 3)⁻¹ * (y ^ 3 * (z ^ 2)⁻¹) = z ^ 7 := by
  field_simp

theorem key_u {u w : ZMod p} (hu : u ≠ 0) (hw : w ≠ 0) : ((u ^ 2)⁻¹ * w ^ 3) * (((u ^ 3)⁻¹ * w) ^ 3)⁻¹ = u ^ 7 := by
  field_simp

theorem key_w {u w : ZMod p} (hu : u ≠ 0) (hw : w ≠ 0) : ((u ^ 2)⁻¹ * w ^ 3) ^ 3 * ((((u ^ 3)⁻¹ * w)) ^ 2)⁻¹ = w ^ 7 := by
  field_simp

theorem pow_inv_pow (A B : ZMod p) (k a b : ℕ) : (A ^ k) ^ a * ((B ^ k) ^ b)⁻¹ = (A ^ a * (B ^ b)⁻¹) ^ k := by
  rw [← pow_mul, ← pow_mul, mul_comm k a, mul_comm k b, pow_mul, pow_mul, ← inv_pow, ← mul_pow]

theorem mono_monoInv {k : ℕ} (hk : ∀ t : ZMod p, t ≠ 0 → t ^ (7 * k) = t) {w : ZMod p × ZMod p} (hu : w.1 ≠ 0)
    (hw : w.2 ≠ 0) : mono (monoInv k w) = w := by
  obtain ⟨u, w⟩ := w
  simp only [mono, monoInv] at *
  refine Prod.ext ?_ ?_
  · show (((u ^ 2)⁻¹ * w ^ 3) ^ k) * (((((u ^ 3)⁻¹ * w)) ^ k) ^ 3)⁻¹ = u
    rw [← pow_one (((u ^ 2)⁻¹ * w ^ 3) ^ k), pow_inv_pow, pow_one, key_u hu hw, ← pow_mul, hk u hu]
  · show ((((u ^ 2)⁻¹ * w ^ 3) ^ k) ^ 3) * (((((u ^ 3)⁻¹ * w)) ^ k) ^ 2)⁻¹ = w
    rw [pow_inv_pow, key_w hu hw, ← pow_mul, hk w hw]

theorem monoInv_ne {k : ℕ} {w : ZMod p × ZMod p} (hu : w.1 ≠ 0) (hw : w.2 ≠ 0) :
    (monoInv k w).1 ≠ 0 ∧ (monoInv k w).2 ≠ 0 :=
  ⟨pow_ne_zero _ (mul_ne_zero (inv_ne_zero (pow_ne_zero _ hu)) (pow_ne_zero _ hw)),
    pow_ne_zero _ (mul_ne_zero (inv_ne_zero (pow_ne_zero _ hu)) hw)⟩

/-- On the torus, the curve is the line: `y + y³z + z³ = z³ (u + w + 1)`. -/
theorem curve_eq_line {y z : ZMod p} (hz : z ≠ 0) :
    y + y ^ 3 * z + z ^ 3 = z ^ 3 * ((mono (y, z)).1 + (mono (y, z)).2 + 1) := by
  simp only [mono]
  field_simp

/-- **The torus points of the curve are as many as those of the line**, when `7 ∤ p − 1`. -/
theorem torus_card (h : p % 7 ≠ 1) : (torus p).card = (line p).card := by
  obtain ⟨k, hk⟩ := exists_pow_seven h
  refine card_nbij' mono (monoInv k) ?_ ?_ ?_ ?_
  · rintro ⟨y, z⟩ hv
    rw [mem_coe] at hv
    simp only [torus, chart, mem_filter, mem_univ, true_and] at hv
    obtain ⟨heq, hy, hz⟩ := hv
    rw [mem_coe]
    simp only [line, mem_filter, mem_univ, true_and]
    refine ⟨mul_ne_zero hy (inv_ne_zero (pow_ne_zero _ hz)), mul_ne_zero (pow_ne_zero _ hy) (inv_ne_zero (pow_ne_zero _ hz)), ?_⟩
    have e := curve_eq_line (y := y) hz
    rw [heq] at e
    exact (mul_eq_zero.1 e.symm).resolve_left (pow_ne_zero _ hz)
  · rintro ⟨u, w⟩ hv
    rw [mem_coe] at hv
    simp only [line, mem_filter, mem_univ, true_and] at hv
    obtain ⟨hu, hw, hl⟩ := hv
    obtain ⟨hy, hz⟩ := monoInv_ne (k := k) (w := (u, w)) hu hw
    rw [mem_coe]
    simp only [torus, chart, mem_filter, mem_univ, true_and]
    refine ⟨?_, hy, hz⟩
    rw [curve_eq_line hz]
    have e := mono_monoInv hk (w := (u, w)) hu hw
    rw [show ((monoInv k (u, w)).1, (monoInv k (u, w)).2) = monoInv k (u, w) from rfl, e]
    simp [hl]
  · rintro ⟨y, z⟩ hv
    rw [mem_coe] at hv
    simp only [torus, chart, mem_filter, mem_univ, true_and] at hv
    obtain ⟨-, hy, hz⟩ := hv
    refine Prod.ext ?_ ?_
    · show (((y * (z ^ 3)⁻¹) ^ 2)⁻¹ * (y ^ 3 * (z ^ 2)⁻¹) ^ 3) ^ k = y
      rw [key_y hy hz, ← pow_mul, hk y hy]
    · show (((y * (z ^ 3)⁻¹) ^ 3)⁻¹ * (y ^ 3 * (z ^ 2)⁻¹)) ^ k = z
      rw [key_z hy hz, ← pow_mul, hk z hz]
  · rintro ⟨u, w⟩ hv
    rw [mem_coe] at hv
    simp only [line, mem_filter, mem_univ, true_and] at hv
    exact mono_monoInv hk hv.1 hv.2.1

/-- **The Klein quartic has `p + 1` points over `𝔽_p` whenever `p ≢ 1 (mod 7)`**: the Frobenius trace on `H¹` is `0`. -/
theorem kleinCount_of_not_one (h : p % 7 ≠ 1) : kleinCount p = p + 1 := by
  have h2 := hp.out.two_le
  rw [kleinCount_eq, chart_card, torus_card h, line_card]
  omega

/-! ## 4. The order-7 symmetry when `p ≡ 1 (mod 7)` -/

/-- The torus points of the curve, as a type. -/
abbrev Torus (p : ℕ) [Fact p.Prime] : Type := {v : ZMod p × ZMod p // v ∈ torus p}

/-- `[1 : y : z] ↦ [1 : g³y : gz]`, which is `[x : y : z] ↦ [gx : g⁴y : g²z]` in the chart. -/
def rot (g : ZMod p) (v : ZMod p × ZMod p) : ZMod p × ZMod p := (g ^ 3 * v.1, g * v.2)

theorem rot_mem {g : ZMod p} (hg : g ^ 7 = 1) {v : ZMod p × ZMod p} (hv : v ∈ torus p) : rot g v ∈ torus p := by
  obtain ⟨y, z⟩ := v
  simp only [torus, chart, mem_filter, mem_univ, true_and] at hv ⊢
  obtain ⟨heq, hy, hz⟩ := hv
  have hg0 : g ≠ 0 := by
    rintro rfl
    norm_num at hg
  simp only [rot]
  refine ⟨?_, mul_ne_zero (pow_ne_zero _ hg0) hy, mul_ne_zero hg0 hz⟩
  have : g ^ 3 * y + (g ^ 3 * y) ^ 3 * (g * z) + (g * z) ^ 3 = g ^ 3 * (y + g ^ 7 * (y ^ 3 * z) + z ^ 3) := by ring
  rw [this, hg, one_mul, heq, mul_zero]

theorem val_pow_seven (g : rootsOfUnity 7 (ZMod p)) : ((g : (ZMod p)ˣ) : ZMod p) ^ 7 = 1 := by
  rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity 7 _).1 g.2, Units.val_one]

/-- The 7th roots of unity act on the torus points. -/
instance : MulAction (rootsOfUnity 7 (ZMod p)) (Torus p) where
  smul g v := ⟨rot ((g : (ZMod p)ˣ) : ZMod p) v.1, rot_mem (val_pow_seven g) v.2⟩
  one_smul v := Subtype.ext (by
    show rot (((1 : rootsOfUnity 7 (ZMod p)) : (ZMod p)ˣ) : ZMod p) v.1 = v.1
    simp [rot])
  mul_smul g h v := Subtype.ext (by
    show rot (((g * h : rootsOfUnity 7 (ZMod p)) : (ZMod p)ˣ) : ZMod p) v.1 =
      rot ((g : (ZMod p)ˣ) : ZMod p) (rot ((h : (ZMod p)ˣ) : ZMod p) v.1)
    simp only [rot, Subgroup.coe_mul, Units.val_mul]
    refine Prod.ext ?_ ?_ <;> simp only <;> ring)

omit hp in
theorem isPGroup_rootsOfUnity : IsPGroup 7 (rootsOfUnity 7 (ZMod p)) := fun g =>
  ⟨1, Subtype.ext ((mem_rootsOfUnity 7 _).1 g.2 |>.trans (by simp))⟩

/-- **When `p ≡ 1 (mod 7)`, the order-7 symmetry acts freely on the torus points, so `7` divides their number.** -/
theorem seven_dvd_torus (h : p % 7 = 1) : 7 ∣ (torus p).card := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h2 := hp.out.two_le
  obtain ⟨ζ, hζ⟩ := exists_prime_orderOf_dvd_card 7 (G := (ZMod p)ˣ) (by rw [ZMod.card_units]; omega)
  have hζ7 : ζ ∈ rootsOfUnity 7 (ZMod p) := (mem_rootsOfUnity 7 ζ).2 (by rw [← hζ]; exact pow_orderOf_eq_one ζ)
  have hζ1 : (ζ : ZMod p) ≠ 1 := by
    intro e
    have : ζ = 1 := Units.ext e
    rw [this, orderOf_one] at hζ
    norm_num at hζ
  have hfix : IsEmpty (MulAction.fixedPoints (rootsOfUnity 7 (ZMod p)) (Torus p)) := ⟨fun ⟨v, hv⟩ => by
    have e := congrArg (fun x : Torus p => x.1.2) (hv ⟨ζ, hζ7⟩)
    have hz := (mem_filter.1 v.2).2.2
    change (ζ : ZMod p) * v.1.2 = v.1.2 at e
    exact hζ1 (mul_right_cancel₀ hz (e.trans (one_mul _).symm))⟩
  have hmod := (isPGroup_rootsOfUnity (p := p)).card_modEq_card_fixedPoints (Torus p)
  have h0 : Nat.card (MulAction.fixedPoints (rootsOfUnity 7 (ZMod p)) (Torus p)) = 0 := Nat.card_of_isEmpty
  have h1 : Nat.card (Torus p) = (torus p).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe (torus p)
  rw [h0, h1] at hmod
  exact Nat.modEq_zero_iff_dvd.1 hmod

/-- **When `p ≡ 1 (mod 7)`, the Klein quartic has `≡ 3 (mod 7)` points over `𝔽_p`**: the three coordinate points, and free orbits
of the order-7 symmetry. -/
theorem kleinCount_mod_seven (h : p % 7 = 1) : kleinCount p % 7 = 3 := by
  obtain ⟨m, hm⟩ := seven_dvd_torus h
  rw [kleinCount_eq, chart_card, hm]
  omega

end RH.KleinCount
