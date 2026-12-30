import Vendor.Whole.Dec30.WaveSystem.TrackK1.Vacuum

/-!
# Wave system, Track K1, module 3: the opened determinant of every family is `fk` of its spectral measure

## Hits used

* `OpenEnd/Echo.lean`: **`RH.OpenEnd.Dop`** (`D_op(u) = det((1 + qu²) − uB + (u − qu²)P_c)`), `RH.OpenEnd.P`.
* `OpenEnd/Resonances167.lean`: **`det_open_add`** (`det(M + sP_c) = det M + s adj(M)_{cc}`), **`diag_entry`**, `Pc`,
  **`Pc_eq`**, and the proof shape of `secular` and `B_diag` (complexifying a real diagonalisation).
* Mathlib: `Matrix.adjugate_mul_distrib`, `Matrix.adjugate_diagonal`, `Matrix.mul_adjugate`.
* Modules 1, 4: **`fk`**, `Qk`, `sk`; `P`, `Q`, `Q_mul_P`, **`B_diag`**, `spec`, `wt`, **`cellData`**.

## This module

* **`det_open_spectral`**: for `B = P diag(λ) Q`, `Q P = 1` over any field,
  `det((1 + qu²) − uB + (u − qu²)P_c) = Π_i Q_i(u) + s(u) Σ_i P_{ci} Q_{ic} Π_{j≠i} Q_j(u)` at **every** `u`: the secular
  equation of `Resonances167.secular` with its denominators cleared, so it holds on the closed modes too.
* `Bc F` (the family's step over `ℂ`, definitionally `RH.OpenEnd.EveryLevel.stepC F`), `PC`, `QC`, `B_diagC`.
* **`dop_eq`**: `D_op(Bc F, c, q, u) = (cellData F hR hq c).fC u` for every complex `u`.

What it teaches: the opened determinant of a family depends on the opened cell only through its spectral measure, the weights
`w_i = U_{ci}²`; two cells with the same measure have the same echo.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackK1

open Matrix Finset RH.OpenEnd.Resonances

section General

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- **The opened determinant through a diagonalisation**, at every `u`. -/
theorem det_open_spectral {B P Q : Matrix n n K} {lam : n → K} (hQP : Q * P = 1) (hB : B = P * diagonal lam * Q)
    (c : n) (q u : K) :
    ((1 + q * u ^ 2) • (1 : Matrix n n K) - u • B + (u - q * u ^ 2) • Pc c).det =
      fk q lam (fun i => P c i * Q i c) u := by
  have hPQ : P * Q = 1 := mul_eq_one_comm.1 hQP
  have hdg : diagonal (fun i => Qk q (lam i) u) = (1 + q * u ^ 2) • (1 : Matrix n n K) - u • diagonal lam := by
    ext i j
    by_cases h : i = j
    · subst h; simp [Qk]; ring
    · simp [h]
  have hN : (1 + q * u ^ 2) • (1 : Matrix n n K) - u • B = P * diagonal (fun i => Qk q (lam i) u) * Q := by
    rw [hdg, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPQ, Matrix.mul_smul,
      Matrix.smul_mul, ← hB]
  have hdetQP : Q.det * P.det = 1 := by rw [← det_mul, hQP, det_one]
  have hadjQ : adjugate Q = Q.det • P := by
    calc adjugate Q = (P * Q) * adjugate Q := by rw [hPQ, Matrix.one_mul]
      _ = P * (Q * adjugate Q) := Matrix.mul_assoc _ _ _
      _ = Q.det • P := by rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have hadjP : adjugate P = P.det • Q := by
    calc adjugate P = (Q * P) * adjugate P := by rw [hQP, Matrix.one_mul]
      _ = Q * (P * adjugate P) := Matrix.mul_assoc _ _ _
      _ = P.det • Q := by rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  rw [det_open_add, hN, det_mul, det_mul, det_diagonal, adjugate_mul_distrib, adjugate_mul_distrib, hadjQ, hadjP,
    adjugate_diagonal]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  rw [← Matrix.mul_assoc, diag_entry]
  have hs : ∑ i, P c i * (∏ j ∈ univ.erase i, Qk q (lam j) u) * Q i c =
      ∑ i, P c i * Q i c * ∏ j ∈ univ.erase i, Qk q (lam j) u := sum_congr rfl fun i _ => by ring
  rw [hs, fk, sk]
  linear_combination (∏ i, Qk q (lam i) u + (u - q * u ^ 2) *
    ∑ i, P c i * Q i c * ∏ j ∈ univ.erase i, Qk q (lam j) u) * hdetQP

end General

namespace Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : YangMills.HalfStepFamily ι)

/-- The family's step over `ℂ` (definitionally `RH.OpenEnd.EveryLevel.stepC F`). -/
def Bc : Matrix ι ι ℂ := fun i j => (F.count i j : ℂ)

def PC : Matrix ι ι ℂ := (P F).map Complex.ofRealHom
def QC : Matrix ι ι ℂ := (Q F).map Complex.ofRealHom

theorem QC_mul_PC : QC F * PC F = 1 := by
  rw [QC, PC, ← Matrix.map_mul, Q_mul_P, Matrix.map_one _ (map_zero _) (map_one _)]

theorem B_diagC : Bc F = PC F * diagonal (fun i => (spec F i : ℂ)) * QC F := by
  have h := congrArg (fun M => M.map Complex.ofRealHom) (B_diag F)
  simp only [Matrix.map_mul] at h
  rw [Matrix.diagonal_map (map_zero _)] at h
  show Bc F = (P F).map Complex.ofRealHom * diagonal (fun m => Complex.ofRealHom (spec F m)) *
    (Q F).map Complex.ofRealHom
  rw [← h]
  ext i j
  simp [Bc, BR]

/-- **The opened determinant of a family is `fk` of the spectral measure at the cell.** -/
theorem dop_eq_fk (c : ι) (u : ℂ) : RH.OpenEnd.Dop (Bc F) c (F.q : ℂ) u =
    fk (F.q : ℂ) (fun i => (spec F i : ℂ)) (fun i => (wt F c i : ℂ)) u := by
  rw [RH.OpenEnd.Dop, ← Pc_eq, det_open_spectral (QC_mul_PC F) (B_diagC F) c]
  have hw : (fun i => PC F c i * QC F i c) = fun i => (wt F c i : ℂ) := by
    funext i
    simp [PC, QC, wt]
  rw [hw]

theorem dop_eq (hR : F.Ramanujan) (hq : 2 ≤ F.q) (c : ι) (u : ℂ) :
    RH.OpenEnd.Dop (Bc F) c (F.q : ℂ) u = (cellData F hR hq c).fC u := dop_eq_fk F c u

end Family

end RH.WaveSystem.TrackK1
