import Vendor.Nov01.E8Fold
import Vendor.Whole.Dec27.SeedShell.ShellFiftyFive

/-!
# E8's Coxeter element is `x ↦ ζ x ω` on the icosians: a fifth unit on the left, the Hurwitz sixth turn on the right

Tom, 2026-12-30: "Prove E8's Coxeter element is x ↦ ζ x ω on the icosians under the fold (fifth unit × sixth turn)".

Through Moxness's fold the `E₈` lattice is the icosian ring, a lattice vector `v` (simple-root coordinates) becoming the icosian
`ico v`. Left multiplication by a unit icosian and right multiplication by another are automorphisms of that ring, so of `E₈`. With
`ζ = ((φ − 1)/2, 0, ½, φ/2)`, a fifth unit (real part `cos 72°`), and `ω = (1 + i + j + k)/2`, the sixth turn of the Hurwitz order,
the map `x ↦ ζ x ω` turns by `±(72° ± 60°)` at the place `φ` and by `±(144° ± 60°)` at `ψ`: the `E₈` exponents `1, 11, 19, 29` and
`7, 13, 17, 23` times `2π/30`. It is E8Fold's Coxeter element `coxE8`, read in another simple system of the same lattice.

**What was there**, used by name: `RH.Connect.E8Fold.coxE8` (the Coxeter element in the simple-root basis, `cartanE8` its form, the
Bourbaki Cartan matrix that the fold also uses); the fold `RH.Connect.H4Fold.foldHom`, `foldZ`, `toSRE`, `fold_even`; the icosian
arithmetic `GoldenIcosian.R_mulRaw_vendored`, `R_twice_vendored`; the unit icosians `GoldenIcosian.units`, the fifth units
`RH.SeedShell.fifths`, `ico`.

* `coxT`: the matrix of `x ↦ ζ x ω` in simple-root coordinates; **`coxT_fold`**: `ico (coxT v) = ζ · ico v · ω` for every lattice
  vector, read at `φ` (`coxT_basis` checks the eight simple roots by the kernel, linearity does the rest).
* `coxW`, `coxWinv`: a lattice isometry (`coxW_isometry`: `Wᵀ E₈ W = E₈`, `coxW_inv`), its columns another simple system of `E₈`.
* **`coxW_conj`**: `W · coxE8 = coxT · W`.
* **`coxeter_is_turn`**: so for every lattice vector `v`, `ico (W (coxE8 v)) = ζ · ico (W v) · ω`: **E8's Coxeter element is `x ↦ ζ x ω` on
  the icosians**, in the simple system `W`. **`coxeter_pow_turn`**: its `k`-th power is `x ↦ ζᵏ x ωᵏ`.
* `zeta5_fifth`, `omega6_hurwitz`, **`zeta5_pow_five`**, **`omega6_pow_six`**: `ζ` is one of the twelve fifth units, `ζ⁵ = 1`; `ω` is a unit
  with real part `½`, `(1 + i + j + k)/2`, `ω⁶ = 1`.
* **`coxeter_six`**, **`coxeter_twentyfive`**: `C⁶` is `x ↦ ζ x`, the fifth turn on the left; `C²⁵` is `x ↦ x ω`, the sixth turn on the right.
* `zeta5_sq`, **`zeta5_pow_four`** (`ζ⁴ = ζ̄ = (φ − 1) − ζ`), `omega6_sq`, **`omega6_pow_five`** (`ω⁵ = ω̄ = 1 − ω`).
* **`coxeter_golden_turn`**: E8Fold's golden matrix `goldE8 = C⁶ + C²⁴` is `x ↦ (ζ + ζ̄) x = (φ − 1) x`, multiplication by `1/φ`.
* **`coxeter_five`**: `C⁵` is `x ↦ x ω̄`, so E8Fold's `C⁵ + C²⁵ = 1` (`c5_sum_vendored`) is `ω̄ + ω = 1`.

**What it teaches.** The Coxeter turn of `E₈` is two quaternion turns at once: the pentagon's fifth turn on the left and the hexagonal
sixth turn of the Hurwitz order on the right. `30 = 5 · 6` is E8Fold's factorisation `C = C²⁵ · C⁶` read on the icosians: `C⁶` is
`x ↦ ζ⁶ x ω⁶ = ζ x`, the pentagon turn of shell 55's steps, and `C²⁵` is `x ↦ ζ²⁵ x ω²⁵ = x ω`, the Hurwitz turn. So the twin chain's
pentagon step `2 + ζ` and the Cayley–Dickson rung below (the Hurwitz order, whose unit is `ω`) meet in one element of `E₈`'s Weyl group.
The golden matrix is then no new object: `goldE8 = C⁶ + C²⁴` is `ζ + ζ̄ = 2 cos 72° = 1/φ` acting by scalars, so the `ℤ[φ]` that E8Arithmetic
makes act on `E₈` through `goldE8` is the icosian ring's own `ℤ[φ]`, and `goldE8`'s eigenvalues `1/φ`, `−φ` (CoxeterGolden) are `φ − 1` at
the places `φ` and `ψ`. Likewise `C⁵ + C²⁵ = 1` is `ω + ω̄ = 2 cos 60° = 1`.

**Triviality check.** `coxT_basis`, `coxW_isometry`, `coxW_conj` are finite checks by the kernel; `coxT` and `coxW` were computed
(the conjugators form one coset of the Coxeter element's centraliser, 30 of them; any one serves). The content is that the Coxeter element
is a two-sided multiplication by units of these two kinds.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open GoldenIcosian RH.SeedShell RH.Connect.H4Fold
open scoped Matrix

local notation "φ" => Real.goldenRatio

/-- The fifth unit `ζ = ((φ − 1)/2, 0, ½, φ/2)`. -/
def zeta5 : Q8 := ⟨(-1, 1), (0, 0), (1, 0), (0, 1)⟩

/-- The Hurwitz sixth turn `ω = (1 + i + j + k)/2`. -/
def omega6 : Q8 := ⟨(1, 0), (1, 0), (1, 0), (1, 0)⟩

theorem zeta5_fifth : zeta5 ∈ fifths := by decide +kernel

theorem omega6_hurwitz : omega6 ∈ units ∧ omega6.x0 = hf := ⟨by decide +kernel, rfl⟩

/-- `x ↦ ζ x ω` in simple-root coordinates. -/
def coxT : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-2, 0, 2, 0, -1, 0, 1, -1; -2, 0, 3, 0, -2, 0, 1, 0; -3, -1, 4, 0, -2, 0, 2, -1; -4, -1, 6, 0, -4, 1, 2, -1;
     -3, -1, 4, 1, -4, 1, 2, -1; -2, -1, 3, 1, -3, 1, 1, -1; -1, 0, 2, 0, -2, 1, 1, -1; 0, 0, 1, 0, -1, 0, 1, -1]

/-- The conjugating isometry: its columns are a simple system of `E₈`. -/
def coxW : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, -1, -1, 2, -1, 1, -1, 0; 0, -2, -1, 2, 0, 1, -2, 1; 0, -2, -1, 3, -1, 1, -2, 1; 1, -3, -2, 4, -1, 2, -4, 2;
     1, -3, -1, 3, -1, 2, -3, 1; 1, -2, -1, 2, 0, 1, -2, 0; 1, -1, -1, 1, 0, 1, -1, 0; 1, -1, -1, 1, 0, 0, 0, 0]

def coxWinv : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1, -1, 1, 0, 0, 0, 1, 0; -1, -1, 2, 0, -1, 0, 2, -1; -2, -1, 3, -1, 0, 0, 2, -1; -2, -1, 4, -1, -1, 0, 3, -1;
     -2, 0, 3, -1, -1, 0, 3, -1; -1, 0, 2, -1, 0, -1, 3, -1; -1, 0, 2, -1, 0, -1, 2, 0; -1, 0, 1, 0, 0, -1, 1, 0]

/-- On the eight simple roots, by the kernel: `4 · ico (coxT eᵢ) = (ζ · 2 ico eᵢ) · ω` in raw coordinates. -/
theorem coxT_basis : ∀ i : Fin 8,
    (ico (coxT *ᵥ Pi.single i 1)).twice.twice = (zeta5.mulRaw (ico (Pi.single i 1))).mulRaw omega6 := by
  intro i; fin_cases i <;> decide +kernel

theorem coxT_basis_R (i : Fin 8) :
    R φ (ico (coxT *ᵥ Pi.single i 1)) = R φ zeta5 * R φ (ico (Pi.single i 1)) * R φ omega6 := by
  have h := congrArg (R φ) (coxT_basis i)
  rw [R_twice_vendored, R_twice_vendored, R_mulRaw_vendored _ Real.goldenRatio_sq, R_mulRaw_vendored _ Real.goldenRatio_sq,
    smul_smul, smul_mul_assoc, smul_smul] at h
  have h4 : (2 : ℝ) * 2 ≠ 0 := by norm_num
  exact smul_right_injective (Quaternion ℝ) h4 h

theorem ico_eq_foldHom (u : Fin 8 → ℤ) : R φ (ico u) = foldHom u := rfl

/-- **`x ↦ ζ x ω` in simple-root coordinates**: `ico (coxT v) = ζ · ico v · ω`, read at `φ`, for every lattice vector. -/
theorem coxT_fold (v : Fin 8 → ℤ) : R φ (ico (coxT *ᵥ v)) = R φ zeta5 * R φ (ico v) * R φ omega6 := by
  have hv : v = ∑ i, v i • (Pi.single i (1 : ℤ) : Fin 8 → ℤ) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [ico_eq_foldHom, ico_eq_foldHom, hv, Matrix.mulVec_sum, map_sum, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, map_zsmul, map_zsmul, ← ico_eq_foldHom, ← ico_eq_foldHom, coxT_basis_R i, mul_smul_comm,
    smul_mul_assoc]

/-- `W` is an isometry of `E₈`. -/
theorem coxW_isometry : coxWᵀ * RH.Connect.E8Fold.cartanE8 * coxW = RH.Connect.E8Fold.cartanE8 := by decide +kernel

theorem coxW_inv : coxW * coxWinv = 1 ∧ coxWinv * coxW = 1 := ⟨by decide +kernel, by decide +kernel⟩

/-- **`W · coxE8 = coxT · W`.** -/
theorem coxW_conj : coxW * RH.Connect.E8Fold.coxE8 = coxT * coxW := by decide +kernel

/-- **E8's Coxeter element is `x ↦ ζ x ω` on the icosians**, in the simple system `W`: for every lattice vector `v`,
`ico (W (coxE8 v)) = ζ · ico (W v) · ω`. -/
theorem coxeter_is_turn (v : Fin 8 → ℤ) :
    R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 *ᵥ v))) = R φ zeta5 * R φ (ico (coxW *ᵥ v)) * R φ omega6 := by
  rw [Matrix.mulVec_mulVec, coxW_conj, ← Matrix.mulVec_mulVec, coxT_fold]

/-- **Its powers**: `coxE8ᵏ` is `x ↦ ζᵏ x ωᵏ`. -/
theorem coxeter_pow_turn (k : ℕ) (v : Fin 8 → ℤ) :
    R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 ^ k *ᵥ v))) =
      R φ zeta5 ^ k * R φ (ico (coxW *ᵥ v)) * R φ omega6 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, coxeter_is_turn, ih, pow_succ', pow_succ]
    noncomm_ring

/-! ### The fifth turn and the sixth turn -/

theorem zeta5_raw_five :
    zeta5.mulRaw (zeta5.mulRaw (zeta5.mulRaw (zeta5.mulRaw zeta5))) = ⟨(32, 0), (0, 0), (0, 0), (0, 0)⟩ := by decide +kernel

theorem omega6_raw_six :
    omega6.mulRaw (omega6.mulRaw (omega6.mulRaw (omega6.mulRaw (omega6.mulRaw omega6)))) = ⟨(64, 0), (0, 0), (0, 0), (0, 0)⟩ := by
  decide +kernel

theorem R_scalar (n : ℤ) : R φ ⟨(2 * n, 0), (0, 0), (0, 0), (0, 0)⟩ = ((n : ℝ) : Quaternion ℝ) := by
  ext <;> simp [R, cv]

/-- **`ζ⁵ = 1`**: `ζ` is a fifth turn. -/
theorem zeta5_pow_five : R φ zeta5 ^ 5 = 1 := by
  have h := congrArg (R φ) zeta5_raw_five
  rw [show (⟨(32, 0), (0, 0), (0, 0), (0, 0)⟩ : Q8) = ⟨(2 * 16, 0), (0, 0), (0, 0), (0, 0)⟩ from rfl, R_scalar] at h
  simp only [R_mulRaw_vendored _ Real.goldenRatio_sq, mul_smul_comm, smul_smul] at h
  have e : R φ zeta5 ^ 5 = R φ zeta5 * (R φ zeta5 * (R φ zeta5 * (R φ zeta5 * R φ zeta5))) := by noncomm_ring
  rw [e]
  have h16 : (2 * (2 * (2 * 2)) : ℝ) ≠ 0 := by norm_num
  apply smul_right_injective (Quaternion ℝ) h16
  beta_reduce
  rw [h]
  push_cast
  rw [Algebra.smul_def, mul_one]
  norm_num

/-- **`ω⁶ = 1`**: `ω` is a sixth turn. -/
theorem omega6_pow_six : R φ omega6 ^ 6 = 1 := by
  have h := congrArg (R φ) omega6_raw_six
  rw [show (⟨(64, 0), (0, 0), (0, 0), (0, 0)⟩ : Q8) = ⟨(2 * 32, 0), (0, 0), (0, 0), (0, 0)⟩ from rfl, R_scalar] at h
  simp only [R_mulRaw_vendored _ Real.goldenRatio_sq, mul_smul_comm, smul_smul] at h
  have e : R φ omega6 ^ 6 = R φ omega6 * (R φ omega6 * (R φ omega6 * (R φ omega6 * (R φ omega6 * R φ omega6)))) := by
    noncomm_ring
  rw [e]
  have h32 : (2 * (2 * (2 * (2 * 2))) : ℝ) ≠ 0 := by norm_num
  apply smul_right_injective (Quaternion ℝ) h32
  beta_reduce
  rw [h]
  push_cast
  rw [Algebra.smul_def, mul_one]
  norm_num

/-- **`C⁶` is the fifth turn on the left**: `ico (W (coxE8⁶ v)) = ζ · ico (W v)`. -/
theorem coxeter_six (v : Fin 8 → ℤ) :
    R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 ^ 6 *ᵥ v))) = R φ zeta5 * R φ (ico (coxW *ᵥ v)) := by
  rw [coxeter_pow_turn, omega6_pow_six, mul_one, pow_succ, zeta5_pow_five, one_mul]

/-- **`C²⁵` is the sixth turn on the right**: `ico (W (coxE8²⁵ v)) = ico (W v) · ω`. -/
theorem coxeter_twentyfive (v : Fin 8 → ℤ) :
    R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 ^ 25 *ᵥ v))) = R φ (ico (coxW *ᵥ v)) * R φ omega6 := by
  rw [coxeter_pow_turn, show (25 : ℕ) = 5 * 5 by norm_num, pow_mul, zeta5_pow_five, one_pow, one_mul,
    show (5 * 5 : ℕ) = 6 * 4 + 1 by norm_num, pow_succ, pow_mul, omega6_pow_six, one_pow, one_mul]

/-! ### E8Fold's own identities, read on the icosians -/

theorem ico_W_add (u v : Fin 8 → ℤ) :
    R φ (ico (coxW *ᵥ (u + v))) = R φ (ico (coxW *ᵥ u)) + R φ (ico (coxW *ᵥ v)) := by
  rw [Matrix.mulVec_add, ico_eq_foldHom, ico_eq_foldHom, ico_eq_foldHom, map_add]

/-- `ζ² = (φ − 1) ζ − 1`: `ζ` has real part `(φ − 1)/2` and length one. -/
theorem zeta5_sq : R φ zeta5 * R φ zeta5 = ((φ - 1 : ℝ) : Quaternion ℝ) * R φ zeta5 - 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_sub, Quaternion.imI_sub,
    Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
    Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe, R_re_vendored, R_imI_vendored, R_imJ_vendored,
    R_imK_vendored, cv, zeta5] <;> push_cast <;> ring_nf <;> linear_combination (-1 / 8 : ℝ) * h5

/-- `ω² = ω − 1`: `ω` has real part `½` and length one. -/
theorem omega6_sq : R φ omega6 * R φ omega6 = R φ omega6 - 1 := by
  ext <;> simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_sub, Quaternion.imI_sub,
    Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
    R_re_vendored, R_imI_vendored, R_imJ_vendored, R_imK_vendored, cv, omega6] <;> norm_num

/-- **`ζ⁴ = ζ̄ = (φ − 1) − ζ`.** -/
theorem zeta5_pow_four : R φ zeta5 ^ 4 = ((φ - 1 : ℝ) : Quaternion ℝ) - R φ zeta5 := by
  have h1 : R φ zeta5 * (((φ - 1 : ℝ) : Quaternion ℝ) - R φ zeta5) = 1 := by
    rw [mul_sub, ← (Quaternion.coe_commute _ _).eq, zeta5_sq]; abel
  calc R φ zeta5 ^ 4 = R φ zeta5 ^ 4 * (R φ zeta5 * (((φ - 1 : ℝ) : Quaternion ℝ) - R φ zeta5)) := by rw [h1, mul_one]
    _ = R φ zeta5 ^ 5 * (((φ - 1 : ℝ) : Quaternion ℝ) - R φ zeta5) := by rw [← mul_assoc, ← pow_succ]
    _ = _ := by rw [zeta5_pow_five, one_mul]

/-- **`ω⁵ = ω̄ = 1 − ω`.** -/
theorem omega6_pow_five : R φ omega6 ^ 5 = 1 - R φ omega6 := by
  have h1 : R φ omega6 * (1 - R φ omega6) = 1 := by rw [mul_sub, mul_one, omega6_sq]; abel
  calc R φ omega6 ^ 5 = R φ omega6 ^ 5 * (R φ omega6 * (1 - R φ omega6)) := by rw [h1, mul_one]
    _ = R φ omega6 ^ 6 * (1 - R φ omega6) := by rw [← mul_assoc, ← pow_succ]
    _ = _ := by rw [omega6_pow_six, one_mul]

/-- **E8Fold's golden matrix is multiplication by `1/φ`**: `goldE8 = C⁶ + C²⁴` (`goldE8_eq_vendored`) is
`x ↦ ζ x + ζ⁴ x = (ζ + ζ̄) x = (φ − 1) x` on the icosians. So the `ℤ[φ]` that `goldE8` makes act on `E₈` (E8Arithmetic) is the
icosians' own scalar `ℤ[φ]`, and `goldE8`'s eigenvalues `1/φ`, `−φ` are `φ − 1` read at the two places. -/
theorem coxeter_golden_turn (v : Fin 8 → ℤ) :
    R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.goldE8 *ᵥ v))) = ((φ - 1 : ℝ) : Quaternion ℝ) * R φ (ico (coxW *ᵥ v)) := by
  have w24 : R φ omega6 ^ 24 = 1 := by rw [show (24 : ℕ) = 6 * 4 by norm_num, pow_mul, omega6_pow_six, one_pow]
  have z6 : R φ zeta5 ^ 6 = R φ zeta5 := by rw [pow_succ, zeta5_pow_five, one_mul]
  have z24 : R φ zeta5 ^ 24 = R φ zeta5 ^ 4 := by
    rw [show (24 : ℕ) = 5 * 4 + 4 by norm_num, pow_add, pow_mul, zeta5_pow_five, one_pow, one_mul]
  rw [RH.Connect.E8Fold.goldE8_eq_vendored, Matrix.add_mulVec, ico_W_add, coxeter_pow_turn, coxeter_pow_turn,
    omega6_pow_six, w24, z6, z24, zeta5_pow_four, mul_one, mul_one, ← add_mul]
  congr 1; abel

/-- **`C⁵` is `x ↦ x ω̄`**, so E8Fold's hexagonal identity `C⁵ + C²⁵ = 1` (`c5_sum_vendored`) is `ω̄ + ω = 1` on the icosians. -/
theorem coxeter_five (v : Fin 8 → ℤ) :
    R φ (ico (coxW *ᵥ (RH.Connect.E8Fold.coxE8 ^ 5 *ᵥ v))) = R φ (ico (coxW *ᵥ v)) * (1 - R φ omega6) := by
  rw [coxeter_pow_turn, zeta5_pow_five, one_mul, omega6_pow_five]

end RH.TwinLink
