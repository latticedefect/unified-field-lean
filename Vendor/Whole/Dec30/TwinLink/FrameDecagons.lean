import Vendor.Whole.Dec30.TwinLink.FifthOrbit

/-!
# The twelve frames are the twelve great decagons of the 600-cell

Tom, 2026-12-30: "wire the twelve frames into the twin chain and other stuff".

The 120 unit icosians are the vertices of the 600-cell. ζ's centraliser is the ten powers of `−ζ`, the turn by 36°, and they lie in the real
plane of `1` and `ζ`: a regular decagon on a great circle. The units that carry `ζ` to a given fifth unit `z` are one coset `u · ⟨−ζ⟩` of
it, so they lie on the great circle in the plane of `u` and `u ζ`. So the 600-cell's 120 vertices fall into twelve great decagons, one for
each Coxeter frame, ten vertices on each, and no vertex on two.

**What was there**, used by name: `centZ`, `centraliser_cyclic`, `conj_lands`, `conj_reaches`, `conj_raw_iff`, `fiber_ncard`
(join 479); `zeta5_sq`, `zeta5_pow_five`, `zeta5_fifth` (join 470); `GoldenIcosian.Uset_mul_closed_vendored`, `Uset_star_closed_vendored`,
`Uset_normSq_vendored`, `R_injective_phi_vendored` (Oct31, `IcosianGroup`: the 120 units form a group of unit quaternions).

* `negZeta_pow_plane`: every `(−ζ)ⁿ` is `a + b ζ` with `a, b` real.
* `fiberZ z`: the units `x` with `x ζ x̄ = z`. **`fiber_coset`**: it is `{u (−ζ)ⁿ | n < 10}` for any one `u` in it (structural: `ū x` commutes
  with `ζ`, so it is a power of `−ζ`). **`fiber_plane`**: each of its points is a unit quaternion `a u + b (u ζ)`, on the great circle of the
  plane of `u` and `u ζ`.
* **`twelve_decagons`**: every unit icosian is in exactly one `fiberZ z`, `z` a fifth unit; each has ten points, a coset of the decagon, on one
  great circle; there are twelve.
* `rhomb_turns_on_decagon`: the thick and thin rhombs' turns `ζ`, `ζ²` are the points `(−ζ)⁶`, `(−ζ)²` of the decagon through 1.

**Triviality check.** `fiber_coset` and `fiber_plane` are structural, from `centraliser_cyclic` and `ζ² = (φ − 1) ζ − 1`;
`twelve_decagons` assembles them with `conj_lands`. That the 600-cell's vertices fall into twelve great decagons is classical (a discrete
Hopf fibration); the content here is that its fibres are the Coxeter frames, indexed by the fifth units.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open GoldenIcosian RH.SeedShell

local notation "φ" => Real.goldenRatio

/-- Every power of `−ζ` lies in the real plane of `1` and `ζ`. -/
theorem negZeta_pow_plane (n : ℕ) :
    ∃ a b : ℝ, (-R φ zeta5) ^ n = (a : Quaternion ℝ) + (b : Quaternion ℝ) * R φ zeta5 := by
  induction n with
  | zero => exact ⟨1, 0, by simp⟩
  | succ n ih =>
    obtain ⟨a, b, h⟩ := ih
    refine ⟨b, -a - b * (φ - 1), ?_⟩
    have e : ((a : Quaternion ℝ) + (b : Quaternion ℝ) * R φ zeta5) * -R φ zeta5 =
        -((a : Quaternion ℝ) * R φ zeta5) - (b : Quaternion ℝ) * (R φ zeta5 * R φ zeta5) := by noncomm_ring
    rw [pow_succ, h, e, zeta5_sq]
    push_cast
    noncomm_ring

theorem unit_star_mul {x : Quaternion ℝ} (hx : x ∈ Uset φ) : star x * x = 1 ∧ x * star x = 1 := by
  have h := Uset_normSq_vendored _ Real.goldenRatio_sq x hx
  refine ⟨?_, ?_⟩
  · rw [Quaternion.star_mul_self, h]; simp
  · rw [Quaternion.self_mul_star, h]; simp

/-- The units that carry `ζ` to `z`. -/
def fiberZ (z : Q8) : Set (Quaternion ℝ) := {x | x ∈ Uset φ ∧ x * R φ zeta5 * star x = R φ z}

/-- **A fibre is a coset of the decagon**: if `u ζ ū = z`, the units carrying `ζ` to `z` are `u (−ζ)ⁿ`, `n < 10`. -/
theorem fiber_coset {z u : Q8} (hu : u ∈ units) (huz : R φ u * R φ zeta5 * star (R φ u) = R φ z) :
    fiberZ z = {x | ∃ n < 10, R φ u * (-R φ zeta5) ^ n = x} := by
  have hU : R φ u ∈ Uset φ := ⟨u, hu, rfl⟩
  obtain ⟨hU1, hU2⟩ := unit_star_mul hU
  ext x
  simp only [fiberZ, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hx, hxz⟩
    have hcU : star (R φ u) * x ∈ Uset φ :=
      Uset_mul_closed_vendored _ Real.goldenRatio_sq _ (Uset_star_closed_vendored _ _ hU) _ hx
    have h1 : (star (R φ u) * x) * R φ zeta5 * star (star (R φ u) * x) = R φ zeta5 := by
      rw [star_mul, star_star]
      calc star (R φ u) * x * R φ zeta5 * (star x * R φ u)
          = star (R φ u) * (x * R φ zeta5 * star x) * R φ u := by simp only [mul_assoc]
        _ = star (R φ u) * (R φ u * R φ zeta5 * star (R φ u)) * R φ u := by rw [hxz, huz]
        _ = (star (R φ u) * R φ u) * R φ zeta5 * (star (R φ u) * R φ u) := by simp only [mul_assoc]
        _ = R φ zeta5 := by rw [hU1, one_mul, mul_one]
    have hc1 := (unit_star_mul hcU).1
    have hc : star (R φ u) * x ∈ centZ := by
      refine ⟨hcU, ?_⟩
      calc star (R φ u) * x * R φ zeta5
          = star (R φ u) * x * R φ zeta5 * (star (star (R φ u) * x) * (star (R φ u) * x)) := by rw [hc1, mul_one]
        _ = (star (R φ u) * x * R φ zeta5 * star (star (R φ u) * x)) * (star (R φ u) * x) := by simp only [mul_assoc]
        _ = R φ zeta5 * (star (R φ u) * x) := by rw [h1]
    rw [centraliser_cyclic] at hc
    obtain ⟨n, hn, hcn⟩ := hc
    refine ⟨n, hn, ?_⟩
    rw [hcn, ← mul_assoc, hU2, one_mul]
  · rintro ⟨n, hn, rfl⟩
    have hc : (-R φ zeta5) ^ n ∈ centZ := by rw [centraliser_cyclic]; exact ⟨n, hn, rfl⟩
    obtain ⟨hcU, hcz⟩ := hc
    have hc2 := (unit_star_mul hcU).2
    refine ⟨Uset_mul_closed_vendored _ Real.goldenRatio_sq _ hU _ hcU, ?_⟩
    rw [star_mul]
    calc R φ u * (-R φ zeta5) ^ n * R φ zeta5 * (star ((-R φ zeta5) ^ n) * star (R φ u))
        = R φ u * ((-R φ zeta5) ^ n * R φ zeta5) * star ((-R φ zeta5) ^ n) * star (R φ u) := by simp only [mul_assoc]
      _ = R φ u * (R φ zeta5 * (-R φ zeta5) ^ n) * star ((-R φ zeta5) ^ n) * star (R φ u) := by rw [hcz]
      _ = R φ u * R φ zeta5 * ((-R φ zeta5) ^ n * star ((-R φ zeta5) ^ n)) * star (R φ u) := by simp only [mul_assoc]
      _ = R φ z := by rw [hc2, mul_one, huz]

/-- **A fibre lies on one great circle**: each of its points is a unit quaternion `a u + b (u ζ)`. -/
theorem fiber_plane {z u : Q8} (hu : u ∈ units) (huz : R φ u * R φ zeta5 * star (R φ u) = R φ z) :
    ∀ x ∈ fiberZ z, Quaternion.normSq x = 1 ∧ ∃ a b : ℝ, x = a • R φ u + b • (R φ u * R φ zeta5) := by
  intro x hx
  refine ⟨Uset_normSq_vendored _ Real.goldenRatio_sq x hx.1, ?_⟩
  rw [fiber_coset hu huz] at hx
  obtain ⟨n, -, rfl⟩ := hx
  obtain ⟨a, b, h⟩ := negZeta_pow_plane n
  refine ⟨a, b, ?_⟩
  rw [h, mul_add, ← mul_assoc, ← (Quaternion.coe_commute a (R φ u)).eq, ← (Quaternion.coe_commute b (R φ u)).eq, mul_assoc,
    Quaternion.coe_mul_eq_smul, Quaternion.coe_mul_eq_smul]

/-- **The twelve great decagons.** Every unit icosian lies in exactly one fibre `fiberZ z`, `z` a fifth unit; each fibre is ten unit
quaternions, a coset `u · ⟨−ζ⟩` of the 36° decagon, on the great circle of the plane of `u` and `u ζ`; there are twelve fibres. -/
theorem twelve_decagons :
    (∀ x ∈ Uset φ, ∃! z, z ∈ fifths ∧ x ∈ fiberZ z) ∧
    (∀ z ∈ fifths, (fiberZ z).ncard = 10 ∧ ∃ u ∈ units, fiberZ z = {x | ∃ n < 10, R φ u * (-R φ zeta5) ^ n = x} ∧
      ∀ x ∈ fiberZ z, Quaternion.normSq x = 1 ∧ ∃ a b : ℝ, x = a • R φ u + b • (R φ u * R φ zeta5)) ∧
    fifths.length = 12 := by
  refine ⟨fun x hx => ?_, fun z hz => ?_, fifths_twelve.1⟩
  · obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨z, hz, h⟩ := conj_lands u hu
    refine ⟨z, ⟨hz, ⟨u, hu, rfl⟩, (conj_raw_iff u z).1 h⟩, fun z' hz' => ?_⟩
    exact R_injective_phi_vendored (hz'.2.2.symm.trans ((conj_raw_iff u z).1 h))
  · obtain ⟨u, hu, h⟩ := conj_reaches z hz
    have huz := (conj_raw_iff u z).1 h
    exact ⟨fiber_ncard z hz, u, hu, fiber_coset hu huz, fiber_plane hu huz⟩

/-- The thick and thin rhombs' turns `ζ`, `ζ²` are points of the decagon through 1: `(−ζ)⁶` and `(−ζ)²`. -/
theorem rhomb_turns_on_decagon :
    R φ zeta5 = (-R φ zeta5) ^ 6 ∧ R φ zeta5 * R φ zeta5 = (-R φ zeta5) ^ 2 ∧
    R φ zeta5 ∈ centZ ∧ R φ zeta5 * R φ zeta5 ∈ centZ := by
  have h6 : R φ zeta5 = (-R φ zeta5) ^ 6 := by
    rw [Even.neg_pow (by decide), pow_succ, zeta5_pow_five, one_mul]
  have h2 : R φ zeta5 * R φ zeta5 = (-R φ zeta5) ^ 2 := by rw [neg_sq, sq]
  refine ⟨h6, h2, ?_, ?_⟩
  · rw [centraliser_cyclic]; exact ⟨6, by norm_num, h6.symm⟩
  · rw [centraliser_cyclic]; exact ⟨2, by norm_num, h2.symm⟩

end RH.TwinLink
