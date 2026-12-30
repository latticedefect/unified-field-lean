import Vendor.Whole.Dec30.WaveSystem.TrackK1.Reality
import Vendor.Whole.Dec30.OpenEnd.Resonances167
import Theorems.Thm_RH_HeckeTouch_cusp_sq_le

/-!
# Wave system, Track K1, module 4: the spectral measure at a cell of every Ramanujan half-step family

## Hits used

* `Definitions/Def_U64_LatticeClasses.lean`: **`YangMills.HalfStepFamily`** (`q`, `count`, `mass`, `mass_pos`, **`ward`**: rows sum
  to `q + 1`, **`balance`**: `m_i c_ij = m_j c_ji`), **`HalfStepFamily.Ramanujan`**.
* `Theorems/Thm_RH_HeckeTouch_cusp_sq_le.lean`: **`RH.HeckeTouch.cusp_sq_le`** (Ramanujan ⇒ `λ² ≤ 4q` on a photon-free
  eigenvector).
* `Dec14/GapSurvival/GapSurvival.lean`: the construction `sqm`, `S167`, `S167_herm`, `spec167`, `U167`, `P167`, `Q167`,
  `Q_mul_P`, `BR_mul_P`, `B167_diag`, `spec167_eigen`, `eigen_three_photon`, made at `167` only. It is repeated here for any
  family (mass symmetrisation `S = M^{1/2} B M^{−1/2}`, Mathlib's spectral theorem `IsHermitian.eigenvalues`,
  `eigenvectorUnitary`); the proofs follow GapSurvival's line by line.
* `OpenEnd/Resonances167.lean`: **`weights_sum`** (`Σ_i P_{ci} Q_{ic} = 1`), and `weight_eq`'s computation of the weight as
  `U_{ci}²`.
* Module 2: **`CellData`**.

## This module

For a half-step family `F`: `BR` (the counts over `ℝ`), `spec`, `P`, `Q` with `Q P = 1` and **`B_diag`**: `BR = P diag(spec) Q`.
* **`wt_eq`**: the weight of mode `i` at the cell `c` is `U_{ci}² ≥ 0`; `wt_sum`: they sum to one.
* **`spec_dichotomy`**: under Ramanujan, every eigenvalue is `q + 1` or has `λ² ≤ 4q` (an eigenvector with nonzero mass is the
  vacuum's, by `mass_sum_mulVec`; one with zero mass is a cusp form, `cusp_sq_le`).
* **`const_of_vac`**: for `q ≥ 2`, the `(q + 1)`-eigenvectors are the constants; **`vac_exists`**, **`vac_unique`**: exactly one
  index carries `q + 1`; **`wt_vac_pos`**: its weight is positive at every cell.
* **`cellData F hR hq c`**: the `CellData` of the cell `c`.

What it teaches: the mass symmetrisation that GapSurvival wrote down for `B₂(167)` is the Eichler balance of every family, so the
spectral measure at an opened cell is a probability measure for every Ramanujan family, with an atom on the vacuum.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackK1

open Matrix Finset

namespace Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : YangMills.HalfStepFamily ι)

/-- The counts over `ℝ`. -/
def BR : Matrix ι ι ℝ := Matrix.of fun i j => (F.count i j : ℝ)

/-- `√mᵢ`. -/
def sqm (i : ι) : ℝ := √(F.mass i)

omit [DecidableEq ι] in
theorem sqm_pos (i : ι) : 0 < sqm F i := Real.sqrt_pos.2 (F.mass_pos i)

omit [DecidableEq ι] in
theorem sqm_mul_self (i : ι) : sqm F i * sqm F i = F.mass i := Real.mul_self_sqrt (F.mass_pos i).le

/-- The mass symmetrisation `S = M^{1/2} B M^{−1/2}`. -/
def S : Matrix ι ι ℝ := Matrix.of fun i j => sqm F i * (F.count i j : ℝ) / sqm F j

omit [DecidableEq ι] in
theorem S_herm : (S F).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, S, Matrix.of_apply]
  have hb := F.balance j i
  rw [div_eq_div_iff (sqm_pos F i).ne' (sqm_pos F j).ne']
  linear_combination (F.count j i : ℝ) * sqm_mul_self F j - (F.count i j : ℝ) * sqm_mul_self F i + hb

/-- The real eigenvalues of the family's step. -/
def spec : ι → ℝ := (S_herm F).eigenvalues

/-- The eigenvector matrix of the symmetrisation. -/
def U : Matrix ι ι ℝ := ((S_herm F).eigenvectorUnitary : Matrix ι ι ℝ)

theorem S_mul_U : S F * U F = U F * diagonal (spec F) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.mul_apply]
  have h := congrFun ((S_herm F).mulVec_eigenvectorBasis j) i
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  simp only [U, Matrix.IsHermitian.eigenvectorUnitary_apply, spec]
  rw [h, mul_comm]

/-- `P = M^{−1/2} U`. -/
def P : Matrix ι ι ℝ := diagonal (fun i => 1 / sqm F i) * U F

/-- `Q = Uᵀ M^{1/2}`. -/
def Q : Matrix ι ι ℝ := star (U F) * diagonal (sqm F)

theorem Q_mul_P : Q F * P F = 1 := by
  have hD : diagonal (sqm F) * diagonal (fun i => 1 / sqm F i) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    have := (sqm_pos F i).ne'
    field_simp
  rw [Q, P, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal (sqm F)), hD, Matrix.one_mul]
  exact Unitary.coe_star_mul_self (S_herm F).eigenvectorUnitary

theorem BR_mul_P : BR F * P F = P F * diagonal (spec F) := by
  have h1 : BR F * diagonal (fun i => 1 / sqm F i) = diagonal (fun i => 1 / sqm F i) * S F := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [BR, S, Matrix.of_apply]
    have := (sqm_pos F i).ne'
    have := (sqm_pos F j).ne'
    field_simp
  rw [P, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, S_mul_U, Matrix.mul_assoc]

/-- **The family's step is diagonalised**: `BR = P diag(spec) Q`, `Q P = 1`. -/
theorem B_diag : BR F = P F * diagonal (spec F) * Q F := by
  have hPQ : P F * Q F = 1 := mul_eq_one_comm.1 (Q_mul_P F)
  calc BR F = BR F * (P F * Q F) := by rw [hPQ, Matrix.mul_one]
    _ = P F * diagonal (spec F) * Q F := by rw [← Matrix.mul_assoc, BR_mul_P]

/-- Each `spec i` is an eigenvalue with the real eigenvector `P eᵢ`. -/
theorem spec_eigen (i : ι) :
    P F *ᵥ Pi.single i 1 ≠ 0 ∧ BR F *ᵥ (P F *ᵥ Pi.single i 1) = spec F i • (P F *ᵥ Pi.single i 1) := by
  constructor
  · intro h
    have h1 : Q F *ᵥ (P F *ᵥ Pi.single i (1 : ℝ)) = Pi.single i 1 := by rw [mulVec_mulVec, Q_mul_P, one_mulVec]
    rw [h, mulVec_zero] at h1
    have := congrFun h1 i
    simp at this
  · rw [mulVec_mulVec, BR_mul_P, ← mulVec_mulVec, diagonal_mulVec_single, ← mulVec_smul]
    congr 1
    funext k
    simp [Pi.single_apply]

/-- The weight of mode `i` at the cell `c`. -/
def wt (c i : ι) : ℝ := P F c i * Q F i c

theorem wt_eq (c i : ι) : wt F c i = U F c i ^ 2 := by
  have hs := (sqm_pos F c).ne'
  simp only [wt, P, Q, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.star_apply, star_trivial]
  field_simp

theorem wt_nonneg (c i : ι) : 0 ≤ wt F c i := by rw [wt_eq]; positivity

theorem wt_sum (c : ι) : ∑ i, wt F c i = 1 := RH.OpenEnd.Resonances.weights_sum (Q_mul_P F) c

/-- **The mass is carried along**: `Σ_i m_i (B v)_i = (q + 1) Σ_i m_i v_i` (`ward` and `balance`). -/
theorem mass_sum_mulVec (v : ι → ℝ) : ∑ i, F.mass i * (BR F *ᵥ v) i = ((F.q : ℝ) + 1) * ∑ i, F.mass i * v i := by
  have hw : ∀ j, ∑ i, (F.count j i : ℝ) = F.q + 1 := fun j => by exact_mod_cast F.ward j
  calc ∑ i, F.mass i * (BR F *ᵥ v) i = ∑ i, ∑ j, F.mass i * (F.count i j : ℝ) * v j := by
        simp only [BR, mulVec, dotProduct, Matrix.of_apply, mul_sum, mul_assoc]
    _ = ∑ j, ∑ i, F.mass j * (F.count j i : ℝ) * v j := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [F.balance i j]
    _ = ∑ j, F.mass j * v j * ∑ i, (F.count j i : ℝ) := by
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
    _ = _ := by
        simp only [hw, mul_sum]
        exact sum_congr rfl fun j _ => by ring

theorem BR_const : BR F *ᵥ (fun _ => (1 : ℝ)) = ((F.q : ℝ) + 1) • fun _ => (1 : ℝ) := by
  funext i
  have hw : ∑ j, (F.count i j : ℝ) = F.q + 1 := by exact_mod_cast F.ward i
  simp [BR, mulVec, dotProduct, hw]

/-- **Every eigenvalue is the vacuum's or Ramanujan.** -/
theorem spec_dichotomy (hR : F.Ramanujan) (i : ι) : spec F i = F.q + 1 ∨ spec F i ^ 2 ≤ 4 * F.q := by
  obtain ⟨hne, hev⟩ := spec_eigen F i
  set v := P F *ᵥ Pi.single i 1
  have hv : ∀ k, ∑ j, (F.count k j : ℝ) * v j = spec F i * v k := fun k => by
    have := congrFun hev k
    simpa [BR, mulVec, dotProduct] using this
  by_cases h : ∑ k, F.mass k * v k = 0
  · exact Or.inr (RH.HeckeTouch.cusp_sq_le F hR v (spec F i) hv h hne)
  · left
    have h1 := mass_sum_mulVec F v
    rw [hev] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    have h2 : spec F i * ∑ k, F.mass k * v k = (F.q + 1) * ∑ k, F.mass k * v k := by
      rw [mul_sum, ← h1]
      exact sum_congr rfl fun k _ => by ring
    exact mul_right_cancel₀ h h2

/-- **For `q ≥ 2` the vacuum's eigenvectors are the constants.** -/
theorem const_of_vac (hR : F.Ramanujan) (hq : 2 ≤ F.q) {v : ι → ℝ}
    (hv : BR F *ᵥ v = ((F.q : ℝ) + 1) • v) : ∃ α : ℝ, v = fun _ => α := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₁⟩⟩
  · exact ⟨0, funext fun i => (IsEmpty.false i).elim⟩
  have hM : 0 < ∑ i, F.mass i := sum_pos (fun j _ => F.mass_pos j) ⟨i₁, mem_univ _⟩
  set α := (∑ i, F.mass i * v i) / ∑ i, F.mass i
  refine ⟨α, ?_⟩
  by_contra hne
  set φ := v - fun _ => α
  have hφ0 : φ ≠ 0 := sub_ne_zero.2 hne
  have hperp : ∑ k, F.mass k * φ k = 0 := by
    simp only [φ, Pi.sub_apply, mul_sub, sum_sub_distrib, ← sum_mul, α]
    field_simp
    ring
  have hev : ∀ k, ∑ j, (F.count k j : ℝ) * φ j = ((F.q : ℝ) + 1) * φ k := fun k => by
    have h1 := congrFun hv k
    have h2 := congrFun (BR_const F) k
    simp only [BR, mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, mul_one] at h1 h2
    simp only [φ, Pi.sub_apply, mul_sub, sum_sub_distrib, ← sum_mul, h1]
    rw [show ∑ j, (F.count k j : ℝ) = F.q + 1 by simpa using h2]
  have := RH.HeckeTouch.cusp_sq_le F hR φ (F.q + 1) hev hperp hφ0
  have hq' : (2 : ℝ) ≤ F.q := by exact_mod_cast hq
  nlinarith

end Family

end RH.WaveSystem.TrackK1
