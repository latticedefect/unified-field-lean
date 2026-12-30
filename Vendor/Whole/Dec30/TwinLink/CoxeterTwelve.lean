import Vendor.Whole.Dec30.TwinLink.CoxeterSteps

/-!
# All twelve fifth units are Coxeter elements of E8: `x ↦ ζ' x ω'` in twelve simple systems

Tom, 2026-12-30: "wire the other eleven fifth units as Coxeter elements".

Join 470 read E8's Coxeter element as `x ↦ ζ x ω` for one fifth unit `ζ`, in one simple system `W`. Conjugating by a unit icosian `u`
is an automorphism of the icosian ring, so of `E₈`; it turns `x ↦ ζ x ω` into `x ↦ (u ζ ū) x (u ω ū)`. The twelve fifth units are the
conjugates of `ζ` (one class of the binary icosahedral group), so each of them is the left factor of the Coxeter element in its own simple
system `U W`, with `u ω ū` a sixth turn on the right; and each pentagon step `2 + ζ'` of shell 55 is `2 + C⁶` there, each pentagram step
`2 + ζ'²` is `2 + C¹²`.

**What was there**, used by name: `coxeter_is_turn`, `coxeter_six`, `coxeter_twentyfive`, `coxeter_golden_turn`, `coxW_isometry`,
`ico_eq_foldHom`, `R_scalar` (join 470); `coxeter_pentagon_step`, `coxeter_pentagram_step` (join 472); `GoldenIcosian.R_mulRaw_vendored`,
`R_twice_vendored`, `units`; `RH.SeedShell.fifths`, `ico`; E8Fold's `cartanE8`, `coxE8`, `goldE8`.

* `fold_of_basis`: a lattice map that is `x ↦ a x b` on the eight simple roots is `x ↦ a x b` everywhere (the fold is additive).
* `raw_to_R`, `raw_one`: the icosian arithmetic read at `φ`.
* **`transfer`**: if `U` is `x ↦ p x q` on the icosians with `q p = 1`, and `M` is `x ↦ a x b` in the simple system `W`, then `M` is
  `x ↦ (p a q) x (p b q)` in the simple system `U W`. `iso_mul`: `U W` is an isometry when `U` is.
* `cu`, `cub`, `cU`, `cz`, `cw`: for each of the twelve fifth units `cz k`, a unit `cu k` with inverse `cub k = conj (cu k)`, the matrix `cU k`
  of `x ↦ u x ū` in simple-root coordinates, and the sixth turn `cw k = u ω ū`. `conj_basis`, `conj_iso`, `conj_units`, `conj_cover`: the
  kernel's checks (`cU k` is conjugation on the simple roots and an isometry of `E₈`; `u ζ ū = cz k`, `u ω ū = cw k`; every fifth unit is a
  `cz k`).
* **`fifth_is_coxeter`**: for every fifth unit `z` there is an isometry `W'` of `E₈` and a unit `w` with real part `½` such that, in `W'`,
  the Coxeter element is `x ↦ z x w`, `C⁶` is `x ↦ z x`, `C²⁵` is `x ↦ x w`, `2 + C⁶` is `x ↦ (2 + z) x`, `2 + C¹²` is `x ↦ (2 + z²) x`, and
  `goldE8` is `× (φ − 1)`.
* `TurnCoxeter`, `PentagonCoxeter`, `PentagramCoxeter`, **`fifths_coxeter`**, `TwelveCoxeterHold`, `twelve_coxeter_hold`: the same as
  predicates on quaternions, for files with a larger import cone.

**Triviality check.** `transfer` is structural. The twelve conjugating matrices were computed and are checked by the kernel on the
simple roots (`conj_basis`, 96 checks) and as isometries (`conj_iso`); the conjugating units are found by search (`conj_cover` checks that
the twelve images are all the fifth units). The content: one Coxeter element of `E₈` carries every fifth unit as its left factor, in twelve
simple systems.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open GoldenIcosian RH.SeedShell RH.Connect.H4Fold
open scoped Matrix

local notation "φ" => Real.goldenRatio

/-! ### Structural: conjugation carries the Coxeter element's reading to another simple system -/

/-- A lattice map that is `x ↦ a x b` on the eight simple roots is `x ↦ a x b` on every lattice vector. -/
theorem fold_of_basis (M : Matrix (Fin 8) (Fin 8) ℤ) (a b : Quaternion ℝ)
    (h : ∀ i : Fin 8, R φ (ico (M *ᵥ Pi.single i 1)) = a * R φ (ico (Pi.single i 1)) * b) (v : Fin 8 → ℤ) :
    R φ (ico (M *ᵥ v)) = a * R φ (ico v) * b := by
  have hv : v = ∑ i, v i • (Pi.single i (1 : ℤ) : Fin 8 → ℤ) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [ico_eq_foldHom, ico_eq_foldHom, hv, Matrix.mulVec_sum, map_sum, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, map_zsmul, map_zsmul, ← ico_eq_foldHom, ← ico_eq_foldHom, h i, mul_smul_comm, smul_mul_assoc]

theorem raw_to_R {x p y q : Q8} (h : x.twice.twice = (p.mulRaw y).mulRaw q) : R φ x = R φ p * R φ y * R φ q := by
  have h' := congrArg (R φ) h
  rw [R_twice_vendored, R_twice_vendored, R_mulRaw_vendored _ Real.goldenRatio_sq, R_mulRaw_vendored _ Real.goldenRatio_sq,
    smul_smul, smul_mul_assoc, smul_smul] at h'
  have h4 : (2 : ℝ) * 2 ≠ 0 := by norm_num
  exact smul_right_injective (Quaternion ℝ) h4 h'

theorem raw_one {p q : Q8} (h : p.mulRaw q = ⟨(4, 0), (0, 0), (0, 0), (0, 0)⟩) : R φ p * R φ q = 1 := by
  have h' := congrArg (R φ) h
  rw [R_mulRaw_vendored _ Real.goldenRatio_sq,
    show (⟨(4, 0), (0, 0), (0, 0), (0, 0)⟩ : Q8) = ⟨(2 * 2, 0), (0, 0), (0, 0), (0, 0)⟩ from rfl, R_scalar] at h'
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  apply smul_right_injective (Quaternion ℝ) h2
  beta_reduce
  rw [h']
  push_cast
  rw [Algebra.smul_def, mul_one]
  norm_num

/-- **Conjugation moves the reading.** If `U` is `x ↦ p x q` on the icosians with `q p = 1`, a lattice map `M` that is `x ↦ a x b` in the
simple system `W` is `x ↦ (p a q) x (p b q)` in the simple system `U W`. -/
theorem transfer (U M : Matrix (Fin 8) (Fin 8) ℤ) (p q a b : Quaternion ℝ)
    (hU : ∀ w : Fin 8 → ℤ, R φ (ico (U *ᵥ w)) = p * R φ (ico w) * q) (hqp : q * p = 1)
    (hM : ∀ v : Fin 8 → ℤ, R φ (ico (coxW *ᵥ (M *ᵥ v))) = a * R φ (ico (coxW *ᵥ v)) * b) (v : Fin 8 → ℤ) :
    R φ (ico ((U * coxW) *ᵥ (M *ᵥ v))) = (p * a * q) * R φ (ico ((U * coxW) *ᵥ v)) * (p * b * q) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU, hU, hM]
  calc p * (a * R φ (ico (coxW *ᵥ v)) * b) * q
      = p * a * (q * p) * R φ (ico (coxW *ᵥ v)) * (q * p) * b * q := by rw [hqp]; noncomm_ring
    _ = _ := by noncomm_ring

theorem iso_mul {U : Matrix (Fin 8) (Fin 8) ℤ} (hU : Uᵀ * RH.Connect.E8Fold.cartanE8 * U = RH.Connect.E8Fold.cartanE8) :
    (U * coxW)ᵀ * RH.Connect.E8Fold.cartanE8 * (U * coxW) = RH.Connect.E8Fold.cartanE8 := by
  rw [Matrix.transpose_mul]
  calc coxWᵀ * Uᵀ * RH.Connect.E8Fold.cartanE8 * (U * coxW)
      = coxWᵀ * (Uᵀ * RH.Connect.E8Fold.cartanE8 * U) * coxW := by simp only [Matrix.mul_assoc]
    _ = RH.Connect.E8Fold.cartanE8 := by rw [hU, coxW_isometry]

/-! ### The twelve conjugations, checked by the kernel -/

/-- The conjugating units. -/
def cu : Fin 12 → Q8 :=
  ![⟨(2, 0), (0, 0), (0, 0), (0, 0)⟩,
    ⟨(1, -1), (1, 0), (0, 1), (0, 0)⟩,
    ⟨(0, 1), (1, 0), (0, 0), (1, -1)⟩,
    ⟨(0, 0), (2, 0), (0, 0), (0, 0)⟩,
    ⟨(0, 0), (-1, 1), (0, 1), (1, 0)⟩,
    ⟨(-1, 1), (0, 0), (1, 0), (0, -1)⟩,
    ⟨(0, 0), (1, -1), (0, 1), (1, 0)⟩,
    ⟨(1, -1), (0, 0), (1, 0), (0, -1)⟩,
    ⟨(0, -1), (0, 0), (1, -1), (1, 0)⟩,
    ⟨(0, 1), (0, 0), (1, -1), (1, 0)⟩,
    ⟨(0, 0), (0, 1), (1, 0), (-1, 1)⟩,
    ⟨(0, 0), (0, -1), (1, 0), (-1, 1)⟩]

/-- Their inverses, `conj (cu k)`. -/
def cub : Fin 12 → Q8 :=
  ![⟨(2, 0), (0, 0), (0, 0), (0, 0)⟩,
    ⟨(1, -1), (-1, 0), (0, -1), (0, 0)⟩,
    ⟨(0, 1), (-1, 0), (0, 0), (-1, 1)⟩,
    ⟨(0, 0), (-2, 0), (0, 0), (0, 0)⟩,
    ⟨(0, 0), (1, -1), (0, -1), (-1, 0)⟩,
    ⟨(-1, 1), (0, 0), (-1, 0), (0, 1)⟩,
    ⟨(0, 0), (-1, 1), (0, -1), (-1, 0)⟩,
    ⟨(1, -1), (0, 0), (-1, 0), (0, 1)⟩,
    ⟨(0, -1), (0, 0), (-1, 1), (-1, 0)⟩,
    ⟨(0, 1), (0, 0), (-1, 1), (-1, 0)⟩,
    ⟨(0, 0), (0, -1), (-1, 0), (1, -1)⟩,
    ⟨(0, 0), (0, 1), (-1, 0), (1, -1)⟩]

/-- The twelve fifth units, `cu k · ζ · cub k`. -/
def cz : Fin 12 → Q8 :=
  ![⟨(-1, 1), (0, 0), (1, 0), (0, 1)⟩,
    ⟨(-1, 1), (0, 0), (1, 0), (0, -1)⟩,
    ⟨(-1, 1), (0, 0), (-1, 0), (0, 1)⟩,
    ⟨(-1, 1), (0, 0), (-1, 0), (0, -1)⟩,
    ⟨(-1, 1), (1, 0), (0, 1), (0, 0)⟩,
    ⟨(-1, 1), (1, 0), (0, -1), (0, 0)⟩,
    ⟨(-1, 1), (-1, 0), (0, 1), (0, 0)⟩,
    ⟨(-1, 1), (-1, 0), (0, -1), (0, 0)⟩,
    ⟨(-1, 1), (0, 1), (0, 0), (1, 0)⟩,
    ⟨(-1, 1), (0, -1), (0, 0), (1, 0)⟩,
    ⟨(-1, 1), (0, 1), (0, 0), (-1, 0)⟩,
    ⟨(-1, 1), (0, -1), (0, 0), (-1, 0)⟩]

/-- The sixth turns `cu k · ω · cub k`. -/
def cw : Fin 12 → Q8 :=
  ![⟨(1, 0), (1, 0), (1, 0), (1, 0)⟩,
    ⟨(1, 0), (0, 0), (0, 1), (1, -1)⟩,
    ⟨(1, 0), (1, 0), (-1, 0), (1, 0)⟩,
    ⟨(1, 0), (1, 0), (-1, 0), (-1, 0)⟩,
    ⟨(1, 0), (0, 0), (0, 1), (-1, 1)⟩,
    ⟨(1, 0), (0, 0), (0, -1), (1, -1)⟩,
    ⟨(1, 0), (0, -1), (-1, 1), (0, 0)⟩,
    ⟨(1, 0), (0, -1), (1, -1), (0, 0)⟩,
    ⟨(1, 0), (0, 1), (1, -1), (0, 0)⟩,
    ⟨(1, 0), (-1, 0), (1, 0), (1, 0)⟩,
    ⟨(1, 0), (0, 1), (-1, 1), (0, 0)⟩,
    ⟨(1, 0), (-1, 0), (-1, 0), (-1, 0)⟩]

/-- The matrices of `x ↦ cu k · x · cub k` in simple-root coordinates. -/
def cU : Fin 12 → Matrix (Fin 8) (Fin 8) ℤ :=
  ![!![1, 0, 0, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 1, 0, 0, 0; 0, 0, 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 1],
    !![-1, 0, 0, 0, 2, -2, 0, 0; -2, -1, 0, 1, 2, -2, 0, 0; -3, 0, 1, 0, 3, -3, 0, 0; -4, -1, 1, 1, 4, -5, 1, 0; -3, -1, 1, 0, 4, -4, 1, 0; -2, 0, 0, 0, 3, -3, 1, 0; -2, 0, 0, 0, 2, -2, 1, 0; -1, 0, 0, 0, 1, -1, 0, 1],
    !![1, 0, 0, 0, -2, 2, 0, 0; 1, 1, 0, 0, -3, 2, 1, 0; 1, 0, 1, 0, -4, 3, 1, 0; 1, 1, 1, 0, -6, 5, 1, 0; 1, 1, 1, -1, -4, 4, 1, 0; 1, 0, 0, 0, -3, 3, 1, 0; 1, 0, 0, 0, -2, 2, 0, 1; 0, 0, 0, 0, -1, 1, 0, 1],
    !![-1, 0, 0, 0, 0, 0, 0, 0; -1, -1, 0, 1, -1, 0, 0, 1; -2, -1, 0, 1, -1, 1, -1, 1; -3, -2, 0, 2, -2, 1, 0, 1; -2, -2, 0, 1, -1, 1, 0, 1; -2, -2, 0, 1, 0, 0, 0, 1; -1, -1, -1, 1, 0, 0, 0, 1; -1, 0, 0, 0, 0, 0, 0, 1],
    !![-1, 0, 0, 0, 0, 0, 0, 0; -3, 0, 1, 0, 0, 0, 0, 0; -3, 1, 0, 0, 0, 0, 0, 0; -5, 1, 1, 0, 0, -1, 1, 0; -4, 1, 1, -1, 1, -1, 1, 0; -3, 1, 1, -1, 1, -1, 0, 1; -2, 0, 0, 0, 1, -1, 0, 1; -1, 0, 0, 0, 0, 0, 0, 1],
    !![1, 0, 0, 0, 0, 0, 0, 0; 2, 0, -1, 1, -1, 0, 0, 1; 2, 1, 0, 0, -1, 0, 0, 1; 3, 1, -1, 1, -1, -1, 0, 2; 3, 1, -1, 0, 0, -1, 0, 2; 2, 1, -1, 0, 0, -1, 1, 1; 1, 0, 0, 0, 0, -1, 1, 1; 0, 0, 0, 0, 0, 0, 0, 1],
    !![-1, 0, 0, 0, 0, 0, 0, 0; -2, 1, 0, 0, 0, -1, 1, 0; -2, 1, 0, 0, 0, -1, 0, 1; -3, 2, 0, 0, -1, -1, 1, 1; -2, 2, 0, -1, 0, -1, 1, 1; -1, 1, -1, 0, 0, -1, 1, 1; -1, 1, -1, 0, 0, 0, 0, 1; -1, 0, 0, 0, 0, 0, 0, 1],
    !![1, 0, 0, 0, 0, 0, 0, 0; 1, -1, 0, 1, -1, 1, -1, 1; 2, -1, 0, 1, -1, 0, 0, 1; 3, -1, -1, 2, -2, 1, -1, 2; 3, -1, -1, 1, -1, 1, -1, 2; 2, 0, 0, 0, -1, 1, -1, 2; 1, 0, 0, 0, -1, 1, 0, 1; 0, 0, 0, 0, 0, 0, 0, 1],
    !![1, 0, 0, 0, 0, 0, 0, 0; 1, 1, 0, 0, 0, -1, 0, 1; 1, 1, 0, 0, 0, -1, 1, 0; 1, 2, 0, 0, 0, -1, 0, 1; 1, 2, 0, -1, 1, -1, 0, 1; 0, 1, 1, -1, 1, -1, 0, 1; 0, 1, 1, -1, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0, 1],
    !![1, 0, 0, 0, 0, 0, 0, 0; 0, -1, 0, 1, 0, 0, 0, 0; 1, -1, 0, 1, -1, 1, 0, 0; 1, -2, 0, 2, -1, 1, -1, 1; 1, -2, 0, 1, 0, 1, -1, 1; 1, -2, 0, 1, 0, 0, 0, 1; 0, -1, 1, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0, 1],
    !![-1, 0, 0, 0, 0, 0, 0, 0; -2, -1, 0, 1, -1, 1, 0, 0; -3, -1, 0, 1, 0, 0, 0, 0; -5, -1, 1, 1, -1, 1, 0, 0; -4, -1, 1, 0, 0, 1, 0, 0; -3, 0, 0, 0, 0, 1, 0, 0; -2, 0, 0, 0, 0, 1, -1, 1; -1, 0, 0, 0, 0, 0, 0, 1],
    !![-1, 0, 0, 0, 0, 0, 0, 0; -1, 1, 0, 0, -1, 0, 0, 1; -1, 0, -1, 1, -1, 0, 0, 1; -2, 0, 0, 1, -2, 0, 0, 2; -1, 0, 0, 0, -1, 0, 0, 2; -1, 0, 0, 0, -1, 1, -1, 2; -1, 0, 0, 0, 0, 0, -1, 2; -1, 0, 0, 0, 0, 0, 0, 1]]

theorem conj_basis : ∀ k : Fin 12, ∀ i : Fin 8,
    (ico (cU k *ᵥ Pi.single i 1)).twice.twice = ((cu k).mulRaw (ico (Pi.single i 1))).mulRaw (cub k) := by
  intro k i; fin_cases k <;> fin_cases i <;> decide +kernel

theorem conj_iso : ∀ k : Fin 12, (cU k)ᵀ * RH.Connect.E8Fold.cartanE8 * cU k = RH.Connect.E8Fold.cartanE8 := by
  intro k; fin_cases k <;> decide +kernel

theorem conj_units : ∀ k : Fin 12,
    (cub k).mulRaw (cu k) = ⟨(4, 0), (0, 0), (0, 0), (0, 0)⟩ ∧ (cu k).mulRaw (cub k) = ⟨(4, 0), (0, 0), (0, 0), (0, 0)⟩ ∧
    (cz k).twice.twice = ((cu k).mulRaw zeta5).mulRaw (cub k) ∧ (cw k).twice.twice = ((cu k).mulRaw omega6).mulRaw (cub k) ∧
    cz k ∈ fifths ∧ cw k ∈ units ∧ (cw k).x0 = hf ∧ cu k ∈ units := by
  intro k; fin_cases k <;> decide +kernel

theorem conj_cover : ∀ z ∈ fifths, ∃ k : Fin 12, cz k = z := by decide +kernel

/-! ### Every fifth unit is the Coxeter element's left factor -/

theorem conj_add_two {p q : Quaternion ℝ} (h : p * q = 1) (a : Quaternion ℝ) : p * (2 + a) * q = 2 + p * a * q := by
  have e : p * (2 + a) * q = 2 * (p * q) + p * a * q := by noncomm_ring
  rw [e, h, mul_one]

/-- **Every fifth unit is a Coxeter element of `E₈`**: for each fifth unit `z` there are an isometry `W'` of `E₈` (another simple system)
and a unit `w` with real part `½` such that, in `W'`, the Coxeter element is `x ↦ z x w`, `C⁶` is `x ↦ z x`, `C²⁵` is `x ↦ x w`, the
pentagon step `2 + C⁶` is `x ↦ (2 + z) x`, the pentagram step `2 + C¹²` is `x ↦ (2 + z²) x`, and `goldE8` is `× (φ − 1)`. -/
theorem fifth_is_coxeter {z : Q8} (hz : z ∈ fifths) :
    ∃ W' : Matrix (Fin 8) (Fin 8) ℤ, ∃ w : Q8, w ∈ units ∧ w.x0 = hf ∧
      W'ᵀ * RH.Connect.E8Fold.cartanE8 * W' = RH.Connect.E8Fold.cartanE8 ∧
      (∀ v, R φ (ico (W' *ᵥ (RH.Connect.E8Fold.coxE8 *ᵥ v))) = R φ z * R φ (ico (W' *ᵥ v)) * R φ w) ∧
      (∀ v, R φ (ico (W' *ᵥ (RH.Connect.E8Fold.coxE8 ^ 6 *ᵥ v))) = R φ z * R φ (ico (W' *ᵥ v))) ∧
      (∀ v, R φ (ico (W' *ᵥ (RH.Connect.E8Fold.coxE8 ^ 25 *ᵥ v))) = R φ (ico (W' *ᵥ v)) * R φ w) ∧
      (∀ v, R φ (ico (W' *ᵥ ((2 + RH.Connect.E8Fold.coxE8 ^ 6) *ᵥ v))) = (2 + R φ z) * R φ (ico (W' *ᵥ v))) ∧
      (∀ v, R φ (ico (W' *ᵥ ((2 + RH.Connect.E8Fold.coxE8 ^ 12) *ᵥ v))) = (2 + R φ z * R φ z) * R φ (ico (W' *ᵥ v))) ∧
      (∀ v, R φ (ico (W' *ᵥ (RH.Connect.E8Fold.goldE8 *ᵥ v))) = ((φ - 1 : ℝ) : Quaternion ℝ) * R φ (ico (W' *ᵥ v))) := by
  obtain ⟨k, rfl⟩ := conj_cover z hz
  obtain ⟨hqp, hpq, hz', hw', -, hwu, hw0, -⟩ := conj_units k
  have hU : ∀ w, R φ (ico (cU k *ᵥ w)) = R φ (cu k) * R φ (ico w) * R φ (cub k) :=
    fold_of_basis _ _ _ fun i => raw_to_R (conj_basis k i)
  have h1 := raw_one hqp
  have h2 := raw_one hpq
  have ez := raw_to_R hz'
  have ew := raw_to_R hw'
  refine ⟨cU k * coxW, cw k, hwu, hw0, iso_mul (conj_iso k), fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_,
    fun v => ?_⟩
  · rw [transfer _ _ _ _ _ _ hU h1 coxeter_is_turn v, ez, ew]
  · rw [transfer _ _ _ _ _ 1 hU h1 (fun v => by rw [coxeter_six, mul_one]) v, ez, mul_one, h2, mul_one]
  · rw [transfer _ _ _ _ 1 _ hU h1 (fun v => by rw [coxeter_twentyfive, one_mul]) v, ew, mul_one, h2, one_mul]
  · rw [transfer _ _ _ _ _ 1 hU h1 (fun v => by rw [coxeter_pentagon_step, mul_one]) v, conj_add_two h2, ez, mul_one, h2,
      mul_one]
  · have e : R φ (cu k) * (R φ zeta5 * R φ zeta5) * R φ (cub k) =
        (R φ (cu k) * R φ zeta5 * R φ (cub k)) * (R φ (cu k) * R φ zeta5 * R φ (cub k)) := by
      calc R φ (cu k) * (R φ zeta5 * R φ zeta5) * R φ (cub k)
          = R φ (cu k) * R φ zeta5 * (R φ (cub k) * R φ (cu k)) * R φ zeta5 * R φ (cub k) := by rw [h1]; noncomm_ring
        _ = _ := by noncomm_ring
    rw [transfer _ _ _ _ _ 1 hU h1 (fun v => by rw [coxeter_pentagram_step, mul_one]) v, conj_add_two h2, e, ← ez, mul_one,
      h2, mul_one]
  · rw [transfer _ _ _ _ _ 1 hU h1 (fun v => by rw [coxeter_golden_turn, mul_one]) v, ← (Quaternion.coe_commute _ _).eq,
      mul_one, h2, mul_one, mul_assoc ((φ - 1 : ℝ) : Quaternion ℝ) (R φ (cu k)) (R φ (cub k)), h2, mul_one]

/-! ### As predicates on quaternions -/

/-- `x ↦ a x b` is the Coxeter element of `E₈` in some simple system. -/
def TurnCoxeter (a b : Quaternion ℝ) : Prop :=
  ∃ W' : Matrix (Fin 8) (Fin 8) ℤ, W'ᵀ * RH.Connect.E8Fold.cartanE8 * W' = RH.Connect.E8Fold.cartanE8 ∧
    ∀ v, R φ (ico (W' *ᵥ (RH.Connect.E8Fold.coxE8 *ᵥ v))) = a * R φ (ico (W' *ᵥ v)) * b

/-- `x ↦ a x` is the pentagon step `2 + C⁶` of `E₈` in some simple system. -/
def PentagonCoxeter (a : Quaternion ℝ) : Prop :=
  ∃ W' : Matrix (Fin 8) (Fin 8) ℤ, W'ᵀ * RH.Connect.E8Fold.cartanE8 * W' = RH.Connect.E8Fold.cartanE8 ∧
    ∀ v, R φ (ico (W' *ᵥ ((2 + RH.Connect.E8Fold.coxE8 ^ 6) *ᵥ v))) = a * R φ (ico (W' *ᵥ v))

/-- `x ↦ a x` is the pentagram step `2 + C¹²` of `E₈` in some simple system. -/
def PentagramCoxeter (a : Quaternion ℝ) : Prop :=
  ∃ W' : Matrix (Fin 8) (Fin 8) ℤ, W'ᵀ * RH.Connect.E8Fold.cartanE8 * W' = RH.Connect.E8Fold.cartanE8 ∧
    ∀ v, R φ (ico (W' *ᵥ ((2 + RH.Connect.E8Fold.coxE8 ^ 12) *ᵥ v))) = a * R φ (ico (W' *ᵥ v))

/-- **Every fifth unit, as predicates**: `x ↦ z x w` is the Coxeter element for a sixth turn `w`, `2 + z` is the pentagon step and
`2 + z²` the pentagram step, each in some simple system of `E₈`. -/
theorem fifths_coxeter : ∀ z ∈ fifths, (∃ w ∈ units, w.x0 = hf ∧ TurnCoxeter (R φ z) (R φ w)) ∧
    PentagonCoxeter (2 + R φ z) ∧ PentagramCoxeter (2 + R φ z * R φ z) := by
  intro z hz
  obtain ⟨W', w, hwu, hw0, hiso, hC, -, -, hA, hB, -⟩ := fifth_is_coxeter hz
  exact ⟨⟨w, hwu, hw0, W', hiso, hC⟩, ⟨W', hiso, hA⟩, ⟨W', hiso, hB⟩⟩

/-- `fifth_is_coxeter` for every fifth unit, in one statement. -/
def TwelveCoxeterHold : Prop :=
  ∀ z ∈ fifths, ∃ W' : Matrix (Fin 8) (Fin 8) ℤ, ∃ w : Q8, w ∈ units ∧ w.x0 = hf ∧
      W'ᵀ * RH.Connect.E8Fold.cartanE8 * W' = RH.Connect.E8Fold.cartanE8 ∧
      (∀ v, R φ (ico (W' *ᵥ (RH.Connect.E8Fold.coxE8 *ᵥ v))) = R φ z * R φ (ico (W' *ᵥ v)) * R φ w) ∧
      (∀ v, R φ (ico (W' *ᵥ (RH.Connect.E8Fold.coxE8 ^ 6 *ᵥ v))) = R φ z * R φ (ico (W' *ᵥ v))) ∧
      (∀ v, R φ (ico (W' *ᵥ (RH.Connect.E8Fold.coxE8 ^ 25 *ᵥ v))) = R φ (ico (W' *ᵥ v)) * R φ w) ∧
      (∀ v, R φ (ico (W' *ᵥ ((2 + RH.Connect.E8Fold.coxE8 ^ 6) *ᵥ v))) = (2 + R φ z) * R φ (ico (W' *ᵥ v))) ∧
      (∀ v, R φ (ico (W' *ᵥ ((2 + RH.Connect.E8Fold.coxE8 ^ 12) *ᵥ v))) = (2 + R φ z * R φ z) * R φ (ico (W' *ᵥ v))) ∧
      (∀ v, R φ (ico (W' *ᵥ (RH.Connect.E8Fold.goldE8 *ᵥ v))) = ((φ - 1 : ℝ) : Quaternion ℝ) * R φ (ico (W' *ᵥ v)))

theorem twelve_coxeter_hold : TwelveCoxeterHold := fun _ hz => fifth_is_coxeter hz

end RH.TwinLink
