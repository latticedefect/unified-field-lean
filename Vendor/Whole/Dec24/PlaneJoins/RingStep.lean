import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.FieldPlane
import Vendor.Whole.Dec22.HartnollAdelic.AE3Walls
import Vendor.Whole.Nov07.KerrComplexTime
import Vendor.Whole.Nov08.KnotsPrimes
import Vendor.Nov03.HornWick

/-!
# The neighbour step over a ring of integers; the clock is the step at the unit `φ⁻¹`

Tom, 2026-12-24: "yea you have a list deploy an agent for each to serach everything in the tree"

`RH.D16Rung.map_nbrIso` is the Kneser step over `ℤ`. Here it is proved over any subring `O` of a field `K`, on the plane
`O ⊕ O`, with the step `RH.PlaneJoins.FieldPlane.stepK` at any `π ∈ O`, `π ≠ 0`.

**The step over `O`.**
* `IsOLattice`, `IntegralO`, `EvenO`, `plusO`, `nbrO`: an `O`-lattice, its `O`-valued form, `L ⊕ O²`, and the neighbour
  `{x ∈ L | B(x, v) ∈ πO} + O·(v/π)`.
* `stepK_apply`: the step in closed form. **`stepK_mem`**, **`exists_stepK_eq`**, **`image_stepK`**: for `v ∈ L` with
  `B(v, v) = 2π²z`, `y ∈ L` with `B(y, v) = 1 + πt` (`z, t ∈ O`), `stepK` carries `nbrO ⊕ O²` onto `L ⊕ O²`.
* **`plusU_eq_plusO`**, **`kneserL'_eq_nbrO`**, **`map_nbrIso_of_ring`**: over `ℚ` with `O = ⊥` (the integers) the plane,
  the neighbour and the theorem are `RH.D16Rung.plusU`, `RH.AbsoluteShtuka.kneserL'` and `RH.D16Rung.map_nbrIso`.
* **`nbr_ne_of_not_unit`**: if `π⁻¹ ∉ O` then `v/π` is in the neighbour and not in `L`. **`nbrO_unit`**,
  **`unit_step_aut`**: if `π⁻¹ ∈ O` the neighbour is `L` and the step is an automorphism of `L ⊕ O²`.
  `stepK_zero`: at `v = y = 0` the step is `boostK π`.

**The golden ring.** `zPhi` is `ℤ[φ] ⊂ ℝ`; `inv_goldenRatio_mem`, `inv_nat_not_mem`.
* **`clock_and_kneser`**: in one theorem: `φ⁻¹` is a unit of `ℤ[φ]`; the step at `φ⁻¹` with `v = y = 0` is an automorphism
  of every `ℤ[φ]`-lattice plus the plane; on the two lengths of the icosian it is the clock (`clock_length_boost`), and its
  square on `(par, perp)` is the clock (`clock_eq_boost`). A rational prime `p` is not a unit of `ℤ[φ]`, so the step at `p`
  has a neighbour other than `L`; and over `ℚ` the step at `p` is the Kneser step `nbrIso`, read over `ℝ`.
* `clock_kerr`: the clock's multiplier `φ⁻²` is `κ₊/κ₋` of the golden Kerr hole (`RH.KerrComplexTime.golden_kerr`).

**The icosians over `ℤ[φ]`.**
* `icoB`: twice the quaternion inner product, `icoB x x = 2 N(x)`. **`icosian_lattice`**, **`icosian_integral`**,
  **`icosian_even`**: the icosian ring `RH.Connect.H4Fold.icosianRing` (the fold of `E8`) is a `ℤ[φ]`-lattice and `icoB` is
  `ℤ[φ]`-valued and even on it.
* **`icosian_step`**: the step at `π = 2` along `vI = foldQ (−1, −1, −1, −1, −1, 0, −1, 1)`, `icoB vI vI = 8φ²`, with
  `yI = foldQ (1, 0, 0, 0, 0, −1, 0, 0)`, `icoB yI vI = 1 + 2(−2 − φ)`: it carries the neighbour plus `ℤ[φ]²` onto the
  icosians plus `ℤ[φ]²`, keeps the form, and `vI/2` is in the neighbour and not an icosian.
* **`e8_trace_form`**: on `ℤ⁸`, `vᵀE₈v = (φ⁻¹ icoB(q, q) + φ icoB(q', q'))/√5` with `q` the icosian of `v` read at `φ` and
  `q'` read at `ψ`: the `E8` form is the trace form of `icoB` with the weight `1/(√5 φ)`.

**The billiard and the clock.** `cartanW`, `reflW`, `coxW`, `coxW_eq`: the reflections of the three walls of `AE₃` and
their product, the matrices of `AE3Star.lean` (`cartanAE3Z`, `reflAE3`, `coxAE3`, `coxAE3_eq`), here because `AE3Star` does
not compile at the moment. **`cox_clock`**: `coxW * foldPlane = foldPlane * goldenClass` over `ℤ`, with
`foldPlane = [[2, 2], [1, 2], [0, 1]]`: on the plane spanned by its columns the billiard's Coxeter element is the clock's
golden element. `cox_clock_real`, **`cox_clock_eigen`**: the image of `(φ, 1)` is the eigenvector `(2φ², φ² + 1, 1)` with
eigenvalue `φ²`. `cox_plane_golden`: `C² − 3C + 1` kills the plane, `(s − φ²)(s − ψ²)` by `golden_factor_vendored`.

**Restated so the names are in the build** (only in `.lake/ym_gap` and `intake/raw` before):
`squeeze_speed`, `squeeze_boost` (`YMGap/ProofPath.lean:1847, 1871`), `touch_boostK`, `touchE_up` (`YMGap/E8Touch.lean:221`),
`boost_keeps_cone`, `boostK_keeps_cone` (`hecke_touch/CodesLight.lean:425`).

Coincidences with `CascadeCounts.lean`: `fold_step_boost` is `clock_eq_boost` with the two coordinates swapped and
`c = φ²` for `φ⁻²` (`fold_step_boost_of_clock` here); `golden_boost_trace3` is the trace in `clock_hole`;
`no_rational_golden_boost` has no counterpart in `FieldPlane`, and `clock_and_kneser` is its ring form (`p⁻¹ ∉ ℤ[φ]`).

Why it is here: a Kneser step at a prime and the golden clock are one step of one plane over a ring of integers, the
first at a non-unit, the second at a unit.

Not here: the step for the icosians read at the conjugate `ψ` (`icoB` here is the real place `φ`), so `e8_trace_form`
is the trace of the form on `ℤ⁸`, and the step is not traced to a step of `ℤ⁸ ⊕ U`.
-/

set_option autoImplicit false

namespace RH.PlaneJoins.RingStep

open RH.PlaneJoins.FieldPlane Matrix

-- as in `FieldPlane`: the computing equality of `Fin n`, its functions and matrices ahead of grh-compact's classical one.
attribute [local instance 10000] instDecidableEqFin Fintype.decidablePiFintype Matrix.decidableEq

/-! ## 1. The step over a subring `O` of a field -/

section Ring

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) (O : Subring K)

/-- An `O`-lattice: an additive subgroup closed under the scalars of `O`. -/
def IsOLattice (L : AddSubgroup V) : Prop := ∀ a ∈ O, ∀ x ∈ L, a • x ∈ L

/-- `B` is `O`-valued on `L`. -/
def IntegralO (L : AddSubgroup V) : Prop := ∀ x ∈ L, ∀ y ∈ L, B x y ∈ O

/-- `B(x, x) ∈ 2O` on `L`. -/
def EvenO (L : AddSubgroup V) : Prop := ∀ x ∈ L, ∃ e ∈ O, B x x = 2 * e

/-- `A ⊕ O²`. -/
def plusO (A : Set V) : Set (V × K × K) := {X | X.1 ∈ A ∧ X.2.1 ∈ O ∧ X.2.2 ∈ O}

/-- The neighbour `{x ∈ L | B(x, v) ∈ πO} + O·(v/π)`. -/
def nbrO (L : AddSubgroup V) (π : K) (v : V) : Set V :=
  {x | ∃ m ∈ L, (∃ j ∈ O, B m v = π * j) ∧ ∃ k ∈ O, x = m + k • (π⁻¹ • v)}

/-- The step in closed form. -/
theorem stepK_apply {p : K} (hp : p ≠ 0) (v y x : V) (a b : K) :
    stepK B p v y (x, a, b) =
      (x + a • y + (b - B x y - a * (B y y / 2)) • v,
        p⁻¹ * (a - B x v - a * B y v - (b - B x y - a * (B y y / 2)) * (B v v / 2)),
        p * (b - B x y - a * (B y y / 2))) := by
  simp only [stepK, LinearMap.comp_apply, shearFK_apply, boostK_apply, shearEK_apply]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show x + a • y + (p * (b - B x y - a * (B y y / 2))) • p⁻¹ • v = x + a • y + (b - B x y - a * (B y y / 2)) • v
    rw [smul_smul, mul_comm p, mul_inv_cancel_right₀ hp]
  · show a / p - B (x + a • y) (p⁻¹ • v) - p * (b - B x y - a * (B y y / 2)) * (B (p⁻¹ • v) (p⁻¹ • v) / 2) =
      p⁻¹ * (a - B x v - a * B y v - (b - B x y - a * (B y y / 2)) * (B v v / 2))
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    field_simp
    ring

/-- At `v = y = 0` the step is the boost. -/
theorem stepK_zero (p : K) (X : V × K × K) : stepK B p 0 0 X = boostK p X := by
  obtain ⟨x, a, b⟩ := X
  simp [stepK, shearFK_apply, boostK_apply, shearEK_apply]

variable {B O} [NeZero (2 : K)]

/-- **The neighbour plus `O²` goes into `L ⊕ O²`.** -/
theorem stepK_mem (hB : ∀ x y, B x y = B y x) {L : AddSubgroup V} (hO : IsOLattice O L) (hint : IntegralO B O L)
    (hev : EvenO B O L) {π : K} (hπ : π ∈ O) (hπ0 : π ≠ 0) {v y : V} (hv : v ∈ L) (hy : y ∈ L) {z t : K} (hz : z ∈ O)
    (ht : t ∈ O) (hyv : B y v = 1 + π * t) (hvv : B v v = 2 * π ^ 2 * z) {X : V × K × K}
    (hX : X ∈ plusO O (nbrO B O L π v)) :
    stepK B π v y X ∈ plusO O (L : Set V) := by
  obtain ⟨x, a, b⟩ := X
  obtain ⟨⟨m, hm, ⟨j, hj, hmv⟩, k, hk, hx⟩, ha, hb⟩ := hX
  dsimp only at hx ha hb
  subst hx
  obtain ⟨e, he, hyy⟩ := hev y hy
  have hβ : B m y ∈ O := hint m hm y hy
  have hvy : B v y = 1 + π * t := by rw [hB, hyv]
  have hxy : B (m + k • π⁻¹ • v) y = B m y + k * (π⁻¹ * (1 + π * t)) := by
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, hvy,
      smul_eq_mul, smul_eq_mul]
  have hxv : B (m + k • π⁻¹ • v) v = π * j + k * (π⁻¹ * (2 * π ^ 2 * z)) := by
    rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, hmv, hvv,
      smul_eq_mul, smul_eq_mul]
  obtain ⟨c, hc⟩ : ∃ c, c = b - B m y - k * t - a * e := ⟨_, rfl⟩
  have hcO : c ∈ O := by
    rw [hc]; exact O.sub_mem (O.sub_mem (O.sub_mem hb hβ) (O.mul_mem hk ht)) (O.mul_mem ha he)
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hb₁ : b - B (m + k • π⁻¹ • v) y - a * (B y y / 2) = c - k * π⁻¹ := by
    rw [hxy, hyy, hc]
    field_simp
    ring
  rw [stepK_apply B hπ0, hb₁]
  refine ⟨?_, ?_, ?_⟩
  · show m + k • π⁻¹ • v + a • y + (c - k * π⁻¹) • v ∈ L
    have h : m + k • π⁻¹ • v + a • y + (c - k * π⁻¹) • v = m + a • y + c • v := by module
    rw [h]
    exact L.add_mem (L.add_mem hm (hO a ha y hy)) (hO c hcO v hv)
  · show π⁻¹ * (a - B (m + k • π⁻¹ • v) v - a * B y v - (c - k * π⁻¹) * (B v v / 2)) ∈ O
    have h : π⁻¹ * (a - B (m + k • π⁻¹ • v) v - a * B y v - (c - k * π⁻¹) * (B v v / 2)) =
        -j - k * z - a * t - π * c * z := by
      rw [hxv, hyv, hvv]
      field_simp
      ring
    rw [h]
    exact O.sub_mem (O.sub_mem (O.sub_mem (O.neg_mem hj) (O.mul_mem hk hz)) (O.mul_mem ha ht))
      (O.mul_mem (O.mul_mem hπ hcO) hz)
  · show π * (c - k * π⁻¹) ∈ O
    have h : π * (c - k * π⁻¹) = π * c - k := by field_simp
    rw [h]
    exact O.sub_mem (O.mul_mem hπ hcO) hk

/-- **Every vector of `L ⊕ O²` comes from the neighbour plus `O²`.** -/
theorem exists_stepK_eq (hB : ∀ x y, B x y = B y x) {L : AddSubgroup V} (hO : IsOLattice O L)
    (hint : IntegralO B O L) (hev : EvenO B O L) {π : K} (hπ : π ∈ O) (hπ0 : π ≠ 0) {v y : V} (hv : v ∈ L)
    (hy : y ∈ L) {z t : K} (hz : z ∈ O) (ht : t ∈ O) (hyv : B y v = 1 + π * t) (hvv : B v v = 2 * π ^ 2 * z)
    {Z : V × K × K} (hZ : Z ∈ plusO O (L : Set V)) :
    ∃ X ∈ plusO O (nbrO B O L π v), stepK B π v y X = Z := by
  obtain ⟨x, a, b⟩ := Z
  obtain ⟨hx, ha, hb⟩ := hZ
  dsimp only at hx ha hb
  have hγ : B x v ∈ O := hint x hx v hv
  have hβ : B x y ∈ O := hint x hx y hy
  obtain ⟨e, he, hyy⟩ := hev y hy
  have hvy : B v y = 1 + π * t := by rw [hB, hyv]
  obtain ⟨A, hA⟩ : ∃ A, A = π * a + B x v - b * π * z := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = B x y - b * t - A * e := ⟨_, rfl⟩
  have hAO : A ∈ O := by
    rw [hA]; exact O.sub_mem (O.add_mem (O.mul_mem hπ ha) hγ) (O.mul_mem (O.mul_mem hb hπ) hz)
  have hCO : C ∈ O := by
    rw [hC]; exact O.sub_mem (O.sub_mem hβ (O.mul_mem hb ht)) (O.mul_mem hAO he)
  have hxy : B (x - A • y - (b * π⁻¹) • v) y = B x y - A * (2 * e) - b * π⁻¹ * (1 + π * t) := by
    rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, hyy, hvy, smul_eq_mul, smul_eq_mul]
  have hxv : B (x - A • y - (b * π⁻¹) • v) v = B x v - A * (1 + π * t) - b * π⁻¹ * (2 * π ^ 2 * z) := by
    rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, hyv, hvv, smul_eq_mul, smul_eq_mul]
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hb₁ : C - B (x - A • y - (b * π⁻¹) • v) y - A * (B y y / 2) = b * π⁻¹ := by
    rw [hxy, hyy, hC]
    field_simp
    ring
  have hj : B (x - A • y) v = π * (-a + b * z - A * t) := by
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hyv, smul_eq_mul, hA]
    ring
  refine ⟨(x - A • y - (b * π⁻¹) • v, A, C),
    ⟨⟨x - A • y, L.sub_mem hx (hO A hAO y hy),
      ⟨-a + b * z - A * t, O.sub_mem (O.add_mem (O.neg_mem ha) (O.mul_mem hb hz)) (O.mul_mem hAO ht), hj⟩,
      -b, O.neg_mem hb, by module⟩, hAO, hCO⟩, ?_⟩
  rw [stepK_apply B hπ0, hb₁]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show x - A • y - (b * π⁻¹) • v + A • y + (b * π⁻¹) • v = x
    module
  · show π⁻¹ * (A - B (x - A • y - (b * π⁻¹) • v) v - A * B y v - b * π⁻¹ * (B v v / 2)) = a
    rw [hxv, hyv, hvv, hA]
    field_simp
    ring
  · show π * (b * π⁻¹) = b
    field_simp

/-- **The step over `O`**: `stepK` carries the neighbour plus `O²` onto `L ⊕ O²`. -/
theorem image_stepK (hB : ∀ x y, B x y = B y x) {L : AddSubgroup V} (hO : IsOLattice O L) (hint : IntegralO B O L)
    (hev : EvenO B O L) {π : K} (hπ : π ∈ O) (hπ0 : π ≠ 0) {v y : V} (hv : v ∈ L) (hy : y ∈ L) {z t : K}
    (hz : z ∈ O) (ht : t ∈ O) (hyv : B y v = 1 + π * t) (hvv : B v v = 2 * π ^ 2 * z) :
    stepK B π v y '' plusO O (nbrO B O L π v) = plusO O (L : Set V) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨X, hX, rfl⟩
    exact stepK_mem hB hO hint hev hπ hπ0 hv hy hz ht hyv hvv hX
  · intro Z hZ
    exact exists_stepK_eq hB hO hint hev hπ hπ0 hv hy hz ht hyv hvv hZ

omit [NeZero (2 : K)] in
/-- **At a non-unit the neighbour is new**: `v/π` is in it and not in `L`. -/
theorem nbr_ne_of_not_unit {L : AddSubgroup V} (hint : IntegralO B O L) {π : K} (hπ0 : π ≠ 0) (hu : π⁻¹ ∉ O)
    {v y : V} (hy : y ∈ L) {t : K} (ht : t ∈ O) (hyv : B y v = 1 + π * t) :
    π⁻¹ • v ∈ nbrO B O L π v ∧ π⁻¹ • v ∉ L := by
  refine ⟨⟨0, L.zero_mem, ⟨0, O.zero_mem, by simp⟩, 1, O.one_mem, by simp⟩, fun h => hu ?_⟩
  have h1 := hint y hy _ h
  have h2 : B y (π⁻¹ • v) = π⁻¹ + t := by
    rw [map_smul, smul_eq_mul, hyv, mul_add, mul_one, inv_mul_cancel_left₀ hπ0]
  rw [h2] at h1
  have h3 := O.sub_mem h1 ht
  rwa [add_sub_cancel_right] at h3

omit [NeZero (2 : K)] in
/-- **At a unit the neighbour is `L`.** -/
theorem nbrO_unit {L : AddSubgroup V} (hO : IsOLattice O L) (hint : IntegralO B O L) {π : K} (hπ0 : π ≠ 0)
    (hu : π⁻¹ ∈ O) {v : V} (hv : v ∈ L) : nbrO B O L π v = (L : Set V) := by
  ext x
  constructor
  · rintro ⟨m, hm, -, k, hk, rfl⟩
    rw [smul_smul]
    exact L.add_mem hm (hO _ (O.mul_mem hk hu) v hv)
  · intro hx
    refine ⟨x, hx, ⟨π⁻¹ * B x v, O.mul_mem hu (hint x hx v hv), (mul_inv_cancel_left₀ hπ0 _).symm⟩, 0, O.zero_mem, by simp⟩

/-- **At a unit the step is an automorphism of `L ⊕ O²`.** -/
theorem unit_step_aut (hB : ∀ x y, B x y = B y x) {L : AddSubgroup V} (hO : IsOLattice O L) (hint : IntegralO B O L)
    (hev : EvenO B O L) {π : K} (hπ : π ∈ O) (hπ0 : π ≠ 0) (hu : π⁻¹ ∈ O) {v y : V} (hv : v ∈ L) (hy : y ∈ L)
    {z t : K} (hz : z ∈ O) (ht : t ∈ O) (hyv : B y v = 1 + π * t) (hvv : B v v = 2 * π ^ 2 * z) :
    stepK B π v y '' plusO O (L : Set V) = plusO O (L : Set V) := by
  have h := image_stepK hB hO hint hev hπ hπ0 hv hy hz ht hyv hvv
  rwa [nbrO_unit hO hint hπ0 hu hv] at h

/-- **The unit boost**: for a unit `π`, the step at `π` with `v = y = 0` is `boostK π`, an automorphism of `L ⊕ O²`. -/
theorem unit_boost_aut (hB : ∀ x y, B x y = B y x) {L : AddSubgroup V} (hO : IsOLattice O L) (hint : IntegralO B O L)
    (hev : EvenO B O L) {π : K} (hπ : π ∈ O) (hπ0 : π ≠ 0) (hu : π⁻¹ ∈ O) :
    (∀ X, stepK B π 0 0 X = boostK π X) ∧ stepK B π 0 0 '' plusO O (L : Set V) = plusO O (L : Set V) := by
  refine ⟨stepK_zero B π, unit_step_aut hB hO hint hev hπ hπ0 hu L.zero_mem L.zero_mem O.zero_mem
    (O.neg_mem hu) ?_ ?_⟩
  · simp only [map_zero]; rw [mul_neg, mul_inv_cancel₀ hπ0]; ring
  · simp only [map_zero]; ring

end Ring

/-! ## 2. `O = ℤ` inside `ℚ` is `RH.D16Rung` -/

section IntCase

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

theorem mem_bot_iff {q : ℚ} : q ∈ (⊥ : Subring ℚ) ↔ ∃ n : ℤ, (n : ℚ) = q := Subring.mem_bot

omit [Module ℚ V] in
theorem plusU_eq_plusO (A : AddSubgroup V) :
    (RH.D16Rung.plusU A : Set (V × ℚ × ℚ)) = plusO (⊥ : Subring ℚ) (A : Set V) := by
  ext X
  rw [SetLike.mem_coe, RH.D16Rung.mem_plusU]
  simp only [plusO, Set.mem_ofPred_eq, mem_bot_iff, SetLike.mem_coe]

theorem kneserL'_eq_nbrO (B : LinearMap.BilinForm ℚ V) (L : AddSubgroup V) (p : ℕ) (v : V) :
    (RH.AbsoluteShtuka.kneserL' B L p v : Set V) = nbrO B (⊥ : Subring ℚ) L p v := by
  ext x
  rw [SetLike.mem_coe]
  constructor
  · intro hx
    have hx' : x ∈ RH.AbsoluteShtuka.kneserM B L p v ⊔ AddSubgroup.zmultiples ((p : ℚ)⁻¹ • v) := hx
    obtain ⟨m, ⟨hmL, j, hj⟩, u, hu, rfl⟩ := AddSubgroup.mem_sup.1 hx'
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hu
    exact ⟨m, hmL, ⟨j, mem_bot_iff.2 ⟨j, rfl⟩, hj⟩, k, mem_bot_iff.2 ⟨k, rfl⟩, by rw [Int.cast_smul_eq_zsmul]⟩
  · rintro ⟨m, hmL, ⟨j, hj, hmv⟩, k, hk, rfl⟩
    obtain ⟨j', rfl⟩ := mem_bot_iff.1 hj
    obtain ⟨k', rfl⟩ := mem_bot_iff.1 hk
    show _ ∈ RH.AbsoluteShtuka.kneserM B L p v ⊔ AddSubgroup.zmultiples ((p : ℚ)⁻¹ • v)
    refine AddSubgroup.mem_sup.2 ⟨m, ⟨hmL, j', hmv⟩, k' • ((p : ℚ)⁻¹ • v),
      AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples _) _, ?_⟩
    rw [Int.cast_smul_eq_zsmul]

/-- **`RH.D16Rung.map_nbrIso` is the case `O = ℤ` of `image_stepK`.** -/
theorem map_nbrIso_of_ring {B : LinearMap.BilinForm ℚ V} (hB : ∀ x y, B x y = B y x) {L : AddSubgroup V}
    (hint : RH.AbsoluteShtuka.IsIntegral B L) (hev : RH.AbsoluteShtuka.IsEven B L) {p : ℕ} (hp : p ≠ 0) {v y : V}
    (hv : v ∈ L) (hy : y ∈ L) {t z : ℤ} (hyv : B y v = 1 + p * t) (hvv : B v v = 2 * p ^ 2 * z) :
    ((RH.D16Rung.plusU (RH.AbsoluteShtuka.kneserL' B L p v)).map (RH.D16Rung.nbrIso B p v y).toAddMonoidHom :
      Set (V × ℚ × ℚ)) = RH.D16Rung.plusU L := by
  have hO : IsOLattice (⊥ : Subring ℚ) L := by
    intro a ha x hx
    obtain ⟨n, rfl⟩ := mem_bot_iff.1 ha
    rw [Int.cast_smul_eq_zsmul]
    exact L.zsmul_mem hx n
  have hI : IntegralO B (⊥ : Subring ℚ) L := fun x hx y hy => by
    obtain ⟨n, hn⟩ := hint x hx y hy
    exact mem_bot_iff.2 ⟨n, hn.symm⟩
  have hE : EvenO B (⊥ : Subring ℚ) L := fun x hx => by
    obtain ⟨n, hn⟩ := hev x hx
    exact ⟨n, mem_bot_iff.2 ⟨n, rfl⟩, hn⟩
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  rw [AddSubgroup.coe_map, plusU_eq_plusO, plusU_eq_plusO, kneserL'_eq_nbrO, LinearMap.toAddMonoidHom_coe]
  exact image_stepK hB hO hI hE (mem_bot_iff.2 ⟨p, by simp⟩) hp' hv hy (mem_bot_iff.2 ⟨z, rfl⟩)
    (mem_bot_iff.2 ⟨t, rfl⟩) hyv hvv

end IntCase

/-! ## 3. The golden ring `ℤ[φ]` and the clock as the unit step -/

section Golden

open Real

/-- `ℤ[φ]` inside `ℝ`. -/
def zPhi : Subring ℝ where
  carrier := {x | ∃ a b : ℤ, x = a + b * goldenRatio}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a * c + b * d, a * d + b * c + b * d, by push_cast; linear_combination (b * d : ℝ) * goldenRatio_sq⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩

theorem mem_zPhi {x : ℝ} : x ∈ zPhi ↔ ∃ a b : ℤ, x = a + b * goldenRatio := Iff.rfl

theorem goldenRatio_mem : goldenRatio ∈ zPhi := mem_zPhi.2 ⟨0, 1, by simp⟩

theorem inv_goldenRatio_mem : goldenRatio⁻¹ ∈ zPhi :=
  mem_zPhi.2 ⟨-1, 1, by rw [RH.Connect.H4Fold.inv_gold_eq]; push_cast; ring⟩

theorem goldenConj_mem : goldenConj ∈ zPhi :=
  mem_zPhi.2 ⟨1, -1, by push_cast; linarith [goldenRatio_add_goldenConj]⟩

/-- **A rational prime is not a unit of `ℤ[φ]`**: `1/p ∉ ℤ[φ]` for `p ≥ 2`. -/
theorem inv_nat_not_mem {p : ℕ} (hp : 2 ≤ p) : (p : ℝ)⁻¹ ∉ zPhi := by
  intro hm
  obtain ⟨a, b, h⟩ := mem_zPhi.1 hm
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  by_cases hb : b = 0
  · subst hb
    have h' : (p : ℝ)⁻¹ = a := by simpa using h
    have h1 : ((p * a : ℤ) : ℝ) = 1 := by push_cast; rw [← h', mul_inv_cancel₀ hp0]
    have h2 : (p : ℤ) * a = 1 := by exact_mod_cast h1
    have h3 := Int.eq_one_of_mul_eq_one_right (by positivity) h2
    omega
  · apply goldenRatio_irrational
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    refine ⟨((p : ℚ)⁻¹ - a) / b, ?_⟩
    push_cast
    rw [h, show (a : ℝ) + b * goldenRatio - a = b * goldenRatio by ring, mul_div_cancel_left₀ _ hb']

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The clock is the step at the unit `φ⁻¹`; a Kneser step at a rational prime is the step at a non-unit.**
For every `ℤ[φ]`-lattice `L` with an integral even form: `φ⁻¹` is a unit of `ℤ[φ]`; the step at `φ⁻¹` with `v = y = 0` is
`boostK φ⁻¹` and an automorphism of `L ⊕ ℤ[φ]²`; on the two lengths of the icosian of `w ∈ ℤ⁸` it is the clock, and on
`(par, perp)` its square is. A rational prime `p ≥ 2` is not a unit, so for any `v`, `y ∈ L` with `B(y, v) = 1 + p t`,
`v/p` is in the neighbour and not in `L`; and over `ℚ` the step at `p` is `RH.D16Rung.nbrIso`, read over `ℝ`. -/
theorem clock_and_kneser (B : LinearMap.BilinForm ℝ V) (hB : ∀ x y, B x y = B y x) {L : AddSubgroup V}
    (hO : IsOLattice zPhi L) (hint : IntegralO B zPhi L) (hev : EvenO B zPhi L) (x : V) (w : Fin 8 → ℤ) {p : ℕ}
    (hp : 2 ≤ p) :
    (goldenRatio⁻¹ ∈ zPhi ∧ (goldenRatio⁻¹)⁻¹ ∈ zPhi) ∧
      stepK B goldenRatio⁻¹ 0 0 '' plusO zPhi (L : Set V) = plusO zPhi (L : Set V) ∧
      ((x, ‖RH.Connect.H4Fold.foldQ (RH.Connect.H4Fold.clock *ᵥ w)‖,
          ‖GoldenIcosian.R goldenConj (RH.Connect.H4Fold.foldZ (RH.Connect.H4Fold.toSRE
            (RH.Connect.H4Fold.clock *ᵥ w))).half‖) : V × ℝ × ℝ) =
        stepK B goldenRatio⁻¹ 0 0 (x, ‖RH.Connect.H4Fold.foldQ w‖,
          ‖GoldenIcosian.R goldenConj (RH.Connect.H4Fold.foldZ (RH.Connect.H4Fold.toSRE w)).half‖) ∧
      lightCone x (RH.Connect.H4Fold.clock *ᵥ w) =
        stepK B goldenRatio⁻¹ 0 0 (stepK B goldenRatio⁻¹ 0 0 (lightCone x w)) ∧
      (p : ℝ)⁻¹ ∉ zPhi ∧
      (∀ v y : V, y ∈ L → ∀ t ∈ zPhi, B y v = 1 + p * t →
        (p : ℝ)⁻¹ • v ∈ nbrO B zPhi L p v ∧ (p : ℝ)⁻¹ • v ∉ L) ∧
      ∀ {W : Type*} [AddCommGroup W] [Module ℚ W] (f : W →ₛₗ[Rat.castHom ℝ] V) {B₀ : LinearMap.BilinForm ℚ W},
        (∀ a b, B (f a) (f b) = ((B₀ a b : ℚ) : ℝ)) → ∀ (v y : W) (X : W × ℚ × ℚ),
          base (Rat.castHom ℝ) f (RH.D16Rung.nbrIso B₀ p v y X) =
            stepK B (p : ℝ) (f v) (f y) (base (Rat.castHom ℝ) f X) := by
  have hu : (goldenRatio⁻¹)⁻¹ ∈ zPhi := by rw [inv_inv]; exact goldenRatio_mem
  have h0 : goldenRatio⁻¹ ≠ 0 := inv_ne_zero goldenRatio_ne_zero
  refine ⟨⟨inv_goldenRatio_mem, hu⟩, (unit_boost_aut hB hO hint hev inv_goldenRatio_mem h0 hu).2, ?_, ?_,
    inv_nat_not_mem hp, ?_, ?_⟩
  · rw [stepK_zero]; exact clock_length_boost x w
  · rw [stepK_zero, stepK_zero, boostK_boostK, clock_eq_boost, ← mul_inv, ← sq]
  · intro v y hy t ht hyv
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    exact nbr_ne_of_not_unit hint hp0 (inv_nat_not_mem hp) hy ht hyv
  · intro W _ _ f B₀ hf v y X
    have h := base_stepK (Rat.castHom ℝ) f hf (p : ℚ) v y X
    rw [(rat_case B₀).2.2.2.2.1] at h
    simpa using h

/-- **The clock's multiplier is the golden Kerr hole's `κ₊/κ₋`** (`RH.KerrComplexTime.golden_kerr`: `κ₋/κ₊ = φ²`). -/
theorem clock_kerr {M : ℝ} (hM : 0 < M) (x : V) (w : Fin 8 → ℤ) :
    lightCone x (RH.Connect.H4Fold.clock *ᵥ w) =
      boostK (RH.KerrComplexTime.kp M (2 * M / √5) / RH.KerrComplexTime.km M (2 * M / √5)) (lightCone x w) := by
  rw [clock_eq_boost, ← inv_div, (RH.KerrComplexTime.golden_kerr hM).2.2.2]

end Golden

/-! ## 4. The icosians as a lattice over `ℤ[φ]` -/

section Icosian

open Real GoldenIcosian RH.Connect.H4Fold

/-- Twice the inner product of the real quaternions: `icoB x x = 2 N(x)`. -/
noncomputable def icoB : LinearMap.BilinForm ℝ (Quaternion ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => 2 * (x.re * y.re + x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK))
    (fun m₁ m₂ n => by
      change 2 * ((m₁.re + m₂.re) * n.re + (m₁.imI + m₂.imI) * n.imI + (m₁.imJ + m₂.imJ) * n.imJ +
        (m₁.imK + m₂.imK) * n.imK) = _
      ring)
    (fun c m n => by
      change 2 * ((c * m.re) * n.re + (c * m.imI) * n.imI + (c * m.imJ) * n.imJ + (c * m.imK) * n.imK) =
        c * (2 * (m.re * n.re + m.imI * n.imI + m.imJ * n.imJ + m.imK * n.imK))
      ring)
    (fun m n₁ n₂ => by
      change 2 * (m.re * (n₁.re + n₂.re) + m.imI * (n₁.imI + n₂.imI) + m.imJ * (n₁.imJ + n₂.imJ) +
        m.imK * (n₁.imK + n₂.imK)) = _
      ring)
    (fun c m n => by
      change 2 * (m.re * (c * n.re) + m.imI * (c * n.imI) + m.imJ * (c * n.imJ) + m.imK * (c * n.imK)) =
        c * (2 * (m.re * n.re + m.imI * n.imI + m.imJ * n.imJ + m.imK * n.imK))
      ring)

theorem icoB_apply (x y : Quaternion ℝ) :
    icoB x y = 2 * (x.re * y.re + x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK) := rfl

theorem icoB_symm (x y : Quaternion ℝ) : icoB x y = icoB y x := by
  rw [icoB_apply, icoB_apply]; ring

theorem icoB_self (x : Quaternion ℝ) : icoB x x = 2 * Quaternion.normSq x := by
  rw [icoB_apply, Quaternion.normSq_def']; ring

theorem icoB_eq_re (x y : Quaternion ℝ) : icoB x y = 2 * (x * star y).re := by
  rw [icoB_apply]
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

theorem normSq_add' (x y : Quaternion ℝ) :
    Quaternion.normSq (x + y) = Quaternion.normSq x + Quaternion.normSq y + icoB x y := by
  rw [Quaternion.normSq_def', Quaternion.normSq_def', Quaternion.normSq_def', icoB_apply]
  simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add]
  ring

theorem R_re (t : ℝ) (p : Q8) : (R t p).re = cv t p.x0 := rfl

theorem two_cv_mem (z : Z2) : 2 * cv goldenRatio z ∈ zPhi :=
  mem_zPhi.2 ⟨z.1, z.2, by unfold cv; ring⟩

/-- On two unit icosians `icoB` is in `ℤ[φ]`. -/
theorem icoB_units {u u' : Quaternion ℝ} (hu : u ∈ Uset goldenRatio) (hu' : u' ∈ Uset goldenRatio) :
    icoB u u' ∈ zPhi := by
  obtain ⟨-, hmul, hstar, -, -⟩ := Uset_phi_group
  obtain ⟨p, -, hp⟩ := hmul u hu _ (hstar u' hu')
  rw [icoB_eq_re, ← hp, R_re]
  exact two_cv_mem _

/-- **`icoB` is `ℤ[φ]`-valued on the icosians.** -/
theorem icosian_integral : IntegralO icoB zPhi icosianRing := by
  have hleft : ∀ u ∈ Uset goldenRatio, ∀ y ∈ icosianRing, icoB u y ∈ zPhi := by
    intro u hu y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact icoB_units hu hy
    | zero => rw [map_zero]; exact zPhi.zero_mem
    | add y z _ _ hy hz => rw [map_add]; exact zPhi.add_mem hy hz
    | neg y _ hy => rw [map_neg]; exact zPhi.neg_mem hy
  intro x hx y hy
  induction hx using AddSubgroup.closure_induction with
  | mem u hu => exact hleft u hu y hy
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zPhi.zero_mem
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply]; exact zPhi.add_mem ha hb
  | neg a _ ha => rw [map_neg, LinearMap.neg_apply]; exact zPhi.neg_mem ha

theorem normSq_mem {x : Quaternion ℝ} (hx : x ∈ icosianRing) : Quaternion.normSq x ∈ zPhi := by
  induction hx using AddSubgroup.closure_induction with
  | mem u hu => rw [Uset_phi_group.2.2.2.1 u hu]; exact zPhi.one_mem
  | zero => rw [map_zero]; exact zPhi.zero_mem
  | add a b ha hb iha ihb =>
    rw [normSq_add']; exact zPhi.add_mem (zPhi.add_mem iha ihb) (icosian_integral a ha b hb)
  | neg a _ ha => rw [Quaternion.normSq_neg]; exact ha

/-- **`icoB` is even on the icosians**: `icoB x x = 2 N(x)` with `N(x) ∈ ℤ[φ]`. -/
theorem icosian_even : EvenO icoB zPhi icosianRing := fun x hx =>
  ⟨Quaternion.normSq x, normSq_mem hx, icoB_self x⟩

theorem phi_smul_mem {x : Quaternion ℝ} (hx : x ∈ icosianRing) : goldenRatio • x ∈ icosianRing := by
  obtain ⟨y, hy, z, hz, hyz⟩ := phi_mul_unit_in_span _ Uset_phi_group.1
  have h1 : goldenRatio • (1 : Quaternion ℝ) ∈ icosianRing := by
    rw [← hyz]; exact add_mem (AddSubgroup.subset_closure hy) (AddSubgroup.subset_closure hz)
  have h2 := icosianRing_mul_mem h1 hx
  rwa [smul_mul_assoc, one_mul] at h2

/-- **The icosian ring is a `ℤ[φ]`-lattice.** -/
theorem icosian_lattice : IsOLattice zPhi icosianRing := by
  intro c hc x hx
  obtain ⟨a, b, rfl⟩ := mem_zPhi.1 hc
  rw [add_smul, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
  exact add_mem (zsmul_mem hx a) (zsmul_mem (phi_smul_mem hx) b)

theorem foldQ_mem (w : Fin 8 → ℤ) : foldQ w ∈ icosianRing := by
  rw [← foldHom_range]; exact ⟨w, rfl⟩

/-- The vector of the step at `2`. -/
def wV : Fin 8 → ℤ := ![-1, -1, -1, -1, -1, 0, -1, 1]
/-- Its dual. -/
def wY : Fin 8 → ℤ := ![1, 0, 0, 0, 0, -1, 0, 0]

theorem half_wV : (foldZ (toSRE wV)).half = ⟨(1, 2), (-1, 2), (-1, -2), (1, 0)⟩ := by decide +kernel
theorem half_wY : (foldZ (toSRE wY)).half = ⟨(0, -1), (0, -2), (1, -1), (-1, 0)⟩ := by decide +kernel

theorem icoB_vV : icoB (foldQ wV) (foldQ wV) = 2 * 2 ^ 2 * goldenRatio ^ 2 := by
  rw [foldQ, half_wV, icoB_apply]
  simp only [R, cv]
  push_cast
  linear_combination (-2 : ℝ) * goldenRatio_sq

theorem icoB_yV : icoB (foldQ wY) (foldQ wV) = 1 + 2 * (-2 - goldenRatio) := by
  rw [foldQ, foldQ, half_wV, half_wY, icoB_apply]
  simp only [R, cv]
  push_cast
  linear_combination (-2 : ℝ) * goldenRatio_sq

/-- **The step at `2` on the icosians over `ℤ[φ]`.** -/
theorem icosian_step :
    stepK icoB 2 (foldQ wV) (foldQ wY) '' plusO zPhi (nbrO icoB zPhi icosianRing 2 (foldQ wV)) =
        plusO zPhi (icosianRing : Set (Quaternion ℝ)) ∧
      (∀ X Y, formK icoB (stepK icoB 2 (foldQ wV) (foldQ wY) X) (stepK icoB 2 (foldQ wV) (foldQ wY) Y) =
        formK icoB X Y) ∧
      (2 : ℝ)⁻¹ • foldQ wV ∈ nbrO icoB zPhi icosianRing 2 (foldQ wV) ∧ (2 : ℝ)⁻¹ • foldQ wV ∉ icosianRing := by
  have h2 : (2 : ℝ) ∈ zPhi := mem_zPhi.2 ⟨2, 0, by norm_num⟩
  have ht : (-2 - goldenRatio) ∈ zPhi := mem_zPhi.2 ⟨-2, -1, by push_cast; ring⟩
  have hz : goldenRatio ^ 2 ∈ zPhi := pow_mem goldenRatio_mem 2
  have hn : ((2 : ℕ) : ℝ)⁻¹ ∉ zPhi := inv_nat_not_mem le_rfl
  push_cast at hn
  obtain ⟨hn1, hn2⟩ := nbr_ne_of_not_unit icosian_integral two_ne_zero hn (foldQ_mem wY) ht icoB_yV
  exact ⟨image_stepK icoB_symm icosian_lattice icosian_integral icosian_even h2 two_ne_zero (foldQ_mem wV)
    (foldQ_mem wY) hz ht icoB_yV icoB_vV, formK_stepK icoB icoB_symm two_ne_zero _ _, hn1, hn2⟩

/-- **The `E8` form is the trace form of `icoB`**: `vᵀE₈v = (φ⁻¹ icoB(q, q) + φ icoB(q', q'))/√5`, `q` the icosian of `v`
at `φ`, `q'` at `ψ`; the weight `1/(√5 φ)` and its conjugate `φ/√5`. -/
theorem e8_trace_form (v : Fin 8 → ℤ) :
    ((v ⬝ᵥ (CartanMatrix.E₈ *ᵥ v) : ℤ) : ℝ) =
      (goldenRatio⁻¹ * icoB (foldQ v) (foldQ v) +
        goldenRatio * icoB (R goldenConj (foldZ (toSRE v)).half) (R goldenConj (foldZ (toSRE v)).half)) / √5 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : √5 ≠ 0 := by positivity
  have hφ : goldenRatio ≠ 0 := goldenRatio_ne_zero
  have e1 : (5 + √5) / 2 = √5 * goldenRatio := by rw [goldenRatio]; linear_combination (-1 / 2) * h5
  have e2 : (5 - √5) / 2 = √5 * goldenRatio⁻¹ := by
    rw [inv_goldenRatio, goldenConj]; linear_combination (-1 / 2) * h5
  rw [norm_eq_twisted_trace, e1, e2, icoB_self, icoB_self, foldQ]
  field_simp

end Icosian

/-! ## 5. The billiard's Coxeter element and the clock -/

section Cox

open Real

/-- The Cartan matrix of the three walls `AE₃` (`AE3Star.cartanAE3Z`). -/
def cartanW : Matrix (Fin 3) (Fin 3) ℤ := !![2, -2, 0; -2, 2, -1; 0, -1, 2]

theorem cartanW_eq (i j : Fin 3) : (cartanW i j : ℚ) = RH.WallLattice.cartanAE3 i j := by
  fin_cases i <;> fin_cases j <;> simp [cartanW, RH.WallLattice.cartanAE3]

/-- The reflection in the wall `i` (`AE3Star.reflAE3`). -/
def reflW (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℤ := 1 - Matrix.of fun a b => if a = i then cartanW i b else 0

/-- The Coxeter element of the billiard (`AE3Star.coxAE3`). -/
def coxW : Matrix (Fin 3) (Fin 3) ℤ := reflW 0 * reflW 1 * reflW 2

theorem coxW_eq : coxW = !![3, 0, -2; 2, 0, -1; 0, 1, -1] := by decide +kernel

/-- The plane of the clock in the wall coordinates. -/
def foldPlane : Matrix (Fin 3) (Fin 2) ℤ := !![2, 2; 1, 2; 0, 1]

/-- The golden element over `ℤ`. -/
def goldenClassZ : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 1]

/-- **The billiard's Coxeter element is the clock on a plane**: `C P = P [[2, 1], [1, 1]]`. -/
theorem cox_clock : coxW * foldPlane = foldPlane * goldenClassZ := by decide +kernel

/-- `C² − 3C + 1` kills the plane. -/
theorem cox_plane_golden : coxW * coxW * foldPlane - 3 • (coxW * foldPlane) + foldPlane = 0 := by decide +kernel

theorem goldenClassZ_real : goldenClassZ.map (Int.cast : ℤ → ℝ) = YangMills.GoldenTree.goldenClass := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [goldenClassZ, YangMills.GoldenTree.goldenClass]

theorem cox_clock_real :
    coxW.map (Int.cast : ℤ → ℝ) * foldPlane.map (Int.cast : ℤ → ℝ) =
      foldPlane.map (Int.cast : ℤ → ℝ) * YangMills.GoldenTree.goldenClass := by
  rw [← goldenClassZ_real]
  have h : (coxW * foldPlane).map (Int.castRingHom ℝ) = (foldPlane * goldenClassZ).map (Int.castRingHom ℝ) := by
    rw [cox_clock]
  rw [Matrix.map_mul, Matrix.map_mul] at h
  exact h

/-- **The eigenvector**: the plane carries the clock's physical direction `(φ, 1)` to `(2φ + 2, φ + 2, 1)`, which is
`(2φ², φ² + 1, 1)` of `AE3Star.coxAE3_eigen`, an eigenvector of the billiard's Coxeter element with eigenvalue `φ²`; and
`s² − 3s + 1 = (s − φ²)(s − ψ²)`. -/
theorem cox_clock_eigen :
    (foldPlane.map (Int.cast : ℤ → ℝ) *ᵥ ![goldenRatio, 1]) 0 = 2 * goldenRatio + 2 ∧
      (foldPlane.map (Int.cast : ℤ → ℝ) *ᵥ ![goldenRatio, 1]) 1 = goldenRatio + 2 ∧
      (foldPlane.map (Int.cast : ℤ → ℝ) *ᵥ ![goldenRatio, 1]) 2 = 1 ∧
      coxW.map (Int.cast : ℤ → ℝ) *ᵥ (foldPlane.map (Int.cast : ℤ → ℝ) *ᵥ ![goldenRatio, 1]) =
        goldenRatio ^ 2 • (foldPlane.map (Int.cast : ℤ → ℝ) *ᵥ ![goldenRatio, 1]) ∧
      ∀ s : ℝ, s ^ 2 - 3 * s + 1 = (s - goldenRatio ^ 2) * (s - goldenConj ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, RH.HornWick.Ladder.golden_factor_vendored⟩
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, foldPlane, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast; ring
  · simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply, foldPlane, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast; ring
  · simp [mulVec, dotProduct, Fin.sum_univ_two, foldPlane]
  · rw [mulVec_mulVec, cox_clock_real, ← mulVec_mulVec, YangMills.GoldenTree.goldenClass_physical, mulVec_smul]

end Cox

/-! ## 6. Restated so the names are in the build -/

section Restated

open Real YangMills.E8Block

/-- **One level of the squeeze is a boost of speed `√5/3`** (`YMGap/ProofPath.lean:1847`). -/
theorem squeeze_speed :
    YangMills.SurfaceGravity.velocity (goldenRatio ^ 2) (goldenConj ^ 2) = √5 / 3 ∧
      Real.tanh (2 * Real.log goldenRatio) = √5 / 3 := by
  refine ⟨?_, (clock_rapidity).2.2.2⟩
  unfold YangMills.SurfaceGravity.velocity
  rw [goldenConj_sq_eq, golden_sq_sub_inv, golden_sq_add_inv]

theorem psi_sq_pos : (0 : ℝ) < goldenConj ^ 2 := by
  rw [goldenConj_sq_eq]; exact inv_pos.2 (pow_pos goldenRatio_pos 2)

/-- **The squeeze composes as a boost** (`YMGap/ProofPath.lean:1871`). -/
theorem squeeze_boost (x : Ico) (hp : 0 < Ico.par x) (hq : 0 < Ico.perp x) :
    YangMills.SurfaceGravity.velocity (Ico.par (Ico.up x)) (Ico.perp (Ico.up x)) =
      (YangMills.SurfaceGravity.velocity (Ico.par x) (Ico.perp x) + √5 / 3) /
        (1 + YangMills.SurfaceGravity.velocity (Ico.par x) (Ico.perp x) * (√5 / 3)) := by
  rw [Ico.par_up, Ico.perp_up, mul_comm (goldenRatio ^ 2), mul_comm (goldenConj ^ 2),
    YangMills.SurfaceGravity.velocity_mul hp hq (pow_pos goldenRatio_pos 2) psi_sq_pos, squeeze_speed.1]

/-- The touch of a plane vector, `½ log (a/b)`, moves by `−log c` under `boostK c`. -/
theorem touch_boostK {V : Type*} [AddCommGroup V] [Module ℝ V] {c : ℝ} (hc : 0 < c) (x : V) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) :
    Real.log ((boostK c (x, a, b)).2.1 / (boostK c (x, a, b)).2.2) / 2 = Real.log (a / b) / 2 - Real.log c := by
  rw [boostK_apply]
  have e : a / c / (c * b) = a / b * (c ^ 2)⁻¹ := by field_simp
  dsimp only
  rw [e, Real.log_mul (div_pos ha hb).ne' (inv_pos.2 (pow_pos hc 2)).ne', Real.log_inv, Real.log_pow]
  push_cast
  ring

/-- **One level up, the touch angle grows by `2 log φ`** (`YMGap/E8Touch.lean:221`). -/
theorem touchE_up (x : Ico) (hp : 0 < Ico.par x) (hq : 0 < Ico.perp x) :
    Real.log (Ico.par (Ico.up x) / Ico.perp (Ico.up x)) / 2 =
      Real.log (Ico.par x / Ico.perp x) / 2 + 2 * Real.log goldenRatio := by
  have hφ : (0 : ℝ) < goldenRatio ^ 2 := pow_pos goldenRatio_pos 2
  rw [Ico.par_up, Ico.perp_up, goldenConj_sq_eq]
  have e : goldenRatio ^ 2 * Ico.par x / ((goldenRatio ^ 2)⁻¹ * Ico.perp x) =
      Ico.par x / Ico.perp x * (goldenRatio ^ 2) ^ 2 := by
    field_simp
  rw [e, Real.log_mul (div_pos hp hq).ne' (pow_pos hφ 2).ne', Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- **Golden boosts keep the light cone** (`hecke_touch/CodesLight.lean:425`). -/
theorem boost_keeps_cone (k : ℤ) (u v : ℝ) : (goldenRatio ^ k * u) * (goldenRatio ^ (-k) * v) = u * v := by
  have h : goldenRatio ^ k ≠ 0 := zpow_ne_zero k goldenRatio_pos.ne'
  rw [_root_.zpow_neg]; field_simp

/-- The same for every `boostK`: it keeps the product of the two null coordinates. -/
theorem boostK_keeps_cone {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {c : K} (hc : c ≠ 0)
    (X : V × K × K) : (boostK c X).2.1 * (boostK c X).2.2 = X.2.1 * X.2.2 := by
  obtain ⟨x, a, b⟩ := X
  rw [boostK_apply]
  show a / c * (c * b) = a * b
  calc a / c * (c * b) = a * b * (c / c) := by ring
    _ = a * b := by rw [div_self hc, mul_one]

/-- `CascadeCounts.fold_step_boost`, from `clock_eq_boost`: `boostMat φ²` on `(perp, par)`. -/
theorem fold_step_boost_of_clock (v : Fin 8 → ℤ) :
    boostMat (goldenRatio ^ 2) *ᵥ ![Ico.perp (RH.Connect.H4Fold.icoOf v), Ico.par (RH.Connect.H4Fold.icoOf v)] =
      ![Ico.perp (RH.Connect.H4Fold.icoOf (RH.Connect.H4Fold.clock *ᵥ v)),
        Ico.par (RH.Connect.H4Fold.icoOf (RH.Connect.H4Fold.clock *ᵥ v))] := by
  have h := clock_eq_boost (0 : ℝ) v
  simp only [lightCone, boostK_apply, Prod.mk.injEq, true_and] at h
  obtain ⟨h1, h2⟩ := h
  rw [h1, h2, boostMat]
  funext i
  fin_cases i
  · simp [mulVec, dotProduct, Fin.sum_univ_two]
  · simp [mulVec, dotProduct, Fin.sum_univ_two, div_inv_eq_mul, mul_comm]

end Restated

end RH.PlaneJoins.RingStep

#print axioms RH.PlaneJoins.RingStep.stepK_apply
#print axioms RH.PlaneJoins.RingStep.image_stepK
#print axioms RH.PlaneJoins.RingStep.nbr_ne_of_not_unit
#print axioms RH.PlaneJoins.RingStep.nbrO_unit
#print axioms RH.PlaneJoins.RingStep.unit_step_aut
#print axioms RH.PlaneJoins.RingStep.unit_boost_aut
#print axioms RH.PlaneJoins.RingStep.plusU_eq_plusO
#print axioms RH.PlaneJoins.RingStep.kneserL'_eq_nbrO
#print axioms RH.PlaneJoins.RingStep.map_nbrIso_of_ring
#print axioms RH.PlaneJoins.RingStep.inv_nat_not_mem
#print axioms RH.PlaneJoins.RingStep.clock_and_kneser
#print axioms RH.PlaneJoins.RingStep.clock_kerr
#print axioms RH.PlaneJoins.RingStep.icosian_integral
#print axioms RH.PlaneJoins.RingStep.icosian_even
#print axioms RH.PlaneJoins.RingStep.icosian_lattice
#print axioms RH.PlaneJoins.RingStep.icosian_step
#print axioms RH.PlaneJoins.RingStep.e8_trace_form
#print axioms RH.PlaneJoins.RingStep.coxW_eq
#print axioms RH.PlaneJoins.RingStep.cox_clock
#print axioms RH.PlaneJoins.RingStep.cox_plane_golden
#print axioms RH.PlaneJoins.RingStep.cox_clock_real
#print axioms RH.PlaneJoins.RingStep.cox_clock_eigen
#print axioms RH.PlaneJoins.RingStep.squeeze_speed
#print axioms RH.PlaneJoins.RingStep.squeeze_boost
#print axioms RH.PlaneJoins.RingStep.touch_boostK
#print axioms RH.PlaneJoins.RingStep.touchE_up
#print axioms RH.PlaneJoins.RingStep.boost_keeps_cone
#print axioms RH.PlaneJoins.RingStep.boostK_keeps_cone
#print axioms RH.PlaneJoins.RingStep.fold_step_boost_of_clock
