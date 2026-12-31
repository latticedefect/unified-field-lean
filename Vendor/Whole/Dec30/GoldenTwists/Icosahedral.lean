import Mathlib
import Vendor.Whole.Dec30.GoldenTwists.NoPoints

/-!
# The golden twists at 120° and 72° Frobenius: no rational points at 83, 131, 227; one simple root and a 139-adic point at 139

Tom, 2026-12-30: "so treat it like its true what does that open up", then "Lean the 120° twists: prove no rational points at 83, 131, 227 and
the one-root pattern at 139".

**In plain words.** The golden curve's sextic `P` has the icosahedral group `A₅` as Galois group, acting on its six roots as `PSL₂(𝔽₅)` acts on
the projective line over `𝔽₅`. How `P` breaks up modulo a prime `q` therefore tells which rotation Frobenius is: no root (two cubics) for a 120°
turn, one root for a 72° turn. At a 120° prime the twist `y² = −q·P(x)` has no rational point, for the reason of join 572 at one prime. At a 72°
prime the twist has points over `ℚ_q`, so that reason is gone; there the Sha of BSD (order 4, an `𝔽₄`-line, whose pairing join 572 shows cannot be
alternating) is what is predicted to keep rational points away.

**What the tree had**, used by name: `RH.GoldenTwists.Hpoly`, `no_point_of_roots`, `integral_of_rat` (join 572, `NoPoints.lean`); Mathlib's
`hensels_lemma` and `PadicInt.norm_int_lt_one_iff_dvd`.

**What is here.**
* **`roots_of_affine`**: for a prime `p`, if `P` has no root modulo `p` then the homogeneous sextic vanishes modulo `p` only at `(0, 0)`
  (homogeneity, and the leading coefficient 1).
* **`no_root_83`**, **`no_root_131`**, **`no_root_227`**: `P` has no root modulo 83, 131, 227 (by the kernel).
* **`no_rat_point_83`**, **`no_rat_point_131`**, **`no_rat_point_227`**: no rational `x, y` with `y² = −q·P(x)` for `q = 83, 131, 227`.
* **`one_root_139`**: modulo 139, `P(u) = 0` exactly for `u = 99`; **`simple_root_139`**: `P′(99) ≠ 0` modulo 139.
* **`certificate_139`**: `139 ∣ P(238)`, `139² ∤ P(238)`, and `−P(238)/139 ≡ 61² (mod 139)`.
* **`local_point_139`**: the twist by `−139` has a point over `ℚ₁₃₉`: `x = 238`, `y = 139·z` with `z² = −P(238)/139` in `ℤ₁₃₉` (Hensel).

**What it teaches.** At a 120° prime the twist has no `ℚ_q`-point at all; at a 72° prime it does, so a 72° twist without rational points would be
a failure of the Hasse principle, and the golden `𝔽₄` in its Sha is what BSD offers as the obstruction (hypothesis H-Hasse in
`dag/plans/2026-12-30_derivation_chain_reading.md`; no rational point on `y² = −139·P(x)` to height 20,000).

**Not here.** That the Galois group of `P` is `A₅` and that the factor patterns are Frobenius classes (Sage); the points of the `−139` twist at
the other places (ℝ, `ℚ₂`, `ℚ₁₆₇`, the good primes: checked numerically); that it has no rational point (BSD-conditional).

**Triviality check.** `roots_of_affine` is the homogeneity argument; the root checks are finite; `local_point_139` is one application of Hensel.
-/

set_option autoImplicit false

namespace RH.GoldenTwists

open Polynomial

/-- **No affine root modulo `p` means no projective root**: the sextic is monic and homogeneous. -/
theorem roots_of_affine (p : ℕ) [Fact p.Prime] (h : ∀ u : ZMod p, Hpoly u 1 ≠ 0) :
    ∀ u v : ZMod p, Hpoly u v = 0 → u = 0 ∧ v = 0 := by
  intro u v huv
  by_cases hv : v = 0
  · subst hv
    have : u ^ 6 = 0 := by simpa [Hpoly] using huv
    exact ⟨pow_eq_zero_iff (by norm_num) |>.mp this, rfl⟩
  · exfalso
    apply h (u * v⁻¹)
    have hom : Hpoly (u * v⁻¹) 1 * v ^ 6 = Hpoly u v := by
      unfold Hpoly; field_simp
    have h6 : v ^ 6 ≠ 0 := pow_ne_zero _ hv
    have : Hpoly (u * v⁻¹) 1 * v ^ 6 = 0 := by rw [hom, huv]
    exact (mul_eq_zero.mp this).resolve_right h6

instance : Fact (Nat.Prime 83) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 131) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 227) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 139) := ⟨by norm_num⟩

/-- **`P` has no root modulo 83** (a 120° Frobenius: two cubics). -/
theorem no_root_83 : ∀ u : ZMod 83, Hpoly u 1 ≠ 0 := by unfold Hpoly; decide +kernel

/-- **`P` has no root modulo 131.** -/
theorem no_root_131 : ∀ u : ZMod 131, Hpoly u 1 ≠ 0 := by unfold Hpoly; decide +kernel

/-- **`P` has no root modulo 227.** -/
theorem no_root_227 : ∀ u : ZMod 227, Hpoly u 1 ≠ 0 := by unfold Hpoly; decide +kernel

/-- From no root modulo a prime `q` to no rational point on `y² = −q·P(x)`. -/
theorem no_rat_point_of_no_root (q : ℕ) [Fact q.Prime] (h : ∀ u : ZMod q, Hpoly u 1 ≠ 0) (x y : ℚ) :
    y ^ 2 ≠ -(q : ℚ) * Hpoly x 1 := by
  intro hxy
  obtain ⟨a, b, Y, hab, hY⟩ := integral_of_rat q x y hxy
  exact no_point_of_roots q (roots_of_affine q h) a b Y hab hY

/-- **No rational point on `y² = −83·P(x)`.** -/
theorem no_rat_point_83 (x y : ℚ) : y ^ 2 ≠ -83 * Hpoly x 1 := by
  have := no_rat_point_of_no_root 83 no_root_83 x y; exact_mod_cast this

/-- **No rational point on `y² = −131·P(x)`.** -/
theorem no_rat_point_131 (x y : ℚ) : y ^ 2 ≠ -131 * Hpoly x 1 := by
  have := no_rat_point_of_no_root 131 no_root_131 x y; exact_mod_cast this

/-- **No rational point on `y² = −227·P(x)`.** -/
theorem no_rat_point_227 (x y : ℚ) : y ^ 2 ≠ -227 * Hpoly x 1 := by
  have := no_rat_point_of_no_root 227 no_root_227 x y; exact_mod_cast this

/-- **Modulo 139, `P` has exactly one root, 99** (a 72° Frobenius: a root and a quintic). -/
theorem one_root_139 : ∀ u : ZMod 139, Hpoly u 1 = 0 ↔ u = 99 := by unfold Hpoly; decide +kernel

/-- `P′`, the derivative of `P = x⁶ + 4x⁵ + 2x⁴ + 2x³ − 3x² − 2x − 3`. -/
def dP {R : Type*} [CommRing R] (u : R) : R := 6 * u ^ 5 + 20 * u ^ 4 + 8 * u ^ 3 + 6 * u ^ 2 - 6 * u - 2

/-- **The root is simple**: `P′(99) = 106 ≠ 0` modulo 139. -/
theorem simple_root_139 : dP (99 : ZMod 139) = 106 := by unfold dP; decide +kernel

/-- **The 139-adic certificate**: `139 ∣ P(238)` once, and `−P(238)/139 ≡ 61²`. -/
theorem certificate_139 : Hpoly (238 : ℤ) 1 = 139 * 1329537203599 ∧ ¬ (139 : ℤ) ∣ 1329537203599 ∧
    (139 : ℤ) ∣ 61 ^ 2 - (-1329537203599) := by
  refine ⟨by unfold Hpoly; norm_num, by norm_num, by norm_num⟩

/-- **The twist by `−139` has a point over `ℚ₁₃₉`**: `x = 238`, `y = 139·z` with `z² = −P(238)/139` (Hensel at `61`). -/
theorem local_point_139 : ∃ x y : ℚ_[139], y ^ 2 = -139 * Hpoly x 1 := by
  set n : ℤ := -1329537203599
  let F : Polynomial ℤ := X ^ 2 - C n
  have hF : ∀ z : ℤ_[139], F.aeval z = z ^ 2 - (n : ℤ_[139]) := by intro z; simp [F]
  have hF' : ∀ z : ℤ_[139], F.derivative.aeval z = 2 * z := by
    intro z; simp [F]; left; exact map_ofNat (aeval z) 2
  have hd : ‖F.derivative.aeval (61 : ℤ_[139])‖ = 1 := by
    rw [hF']
    have : (2 * 61 : ℤ_[139]) = ((122 : ℕ) : ℤ_[139]) := by norm_num
    rw [this, PadicInt.norm_natCast_eq_one_iff]; norm_num
  have hv : ‖F.aeval (61 : ℤ_[139])‖ < 1 := by
    rw [hF]
    have : (61 : ℤ_[139]) ^ 2 - (n : ℤ_[139]) = ((61 ^ 2 - n : ℤ) : ℤ_[139]) := by push_cast; ring
    rw [this, PadicInt.norm_int_lt_one_iff_dvd]
    exact certificate_139.2.2
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := F) (a := (61 : ℤ_[139])) (by rw [hd]; simpa using hv)
  rw [hF] at hz
  refine ⟨238, 139 * (z : ℚ_[139]), ?_⟩
  have hz2 : (z : ℚ_[139]) ^ 2 = (n : ℚ_[139]) := by
    have : ((z ^ 2 : ℤ_[139]) : ℚ_[139]) = ((n : ℤ_[139]) : ℚ_[139]) := by rw [sub_eq_zero.mp hz]
    simpa using this
  have hP : Hpoly (238 : ℚ_[139]) 1 = ((Hpoly (238 : ℤ) 1 : ℤ) : ℚ_[139]) := by unfold Hpoly; push_cast; ring
  rw [hP, certificate_139.1, mul_pow, hz2]
  push_cast
  ring

end RH.GoldenTwists
