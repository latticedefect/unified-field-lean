import Vendor.Whole.Dec30.OpenEnd.At167
import Vendor.Whole.Dec30.OpenEnd.Rounds

/-!
# The leaking resonances at 167: the roots of one secular equation, fixed by the spectral measure at the opened cell

Tom, 2026-12-30: "wire the echo to the leaking resonances at 167".

**What the tree had**, used by name. `Echo.lean`: `D_op(u) = det((1 + qu²) − uB + (u − qu²)P_c)` (`RH.OpenEnd.Dop`), the echo
`S · D_op(u) = −(qu²)ⁿ D_op(1/(qu))` (`echo_ihara`) and the closed network's mirror (`closed_mirror`). `Rounds.lean`: the Hecke
recursion (`RH.OpenEnd.heckeMat_add_two`, on `RH.GapSurvival.heckeMat`). `GapSurvival`: `B₂(167)` over `ℝ` (`BR`) is diagonalised
through the mass symmetrisation, `BR = P D Q`, `Q P = 1` (`B167_diag`, `Q_mul_P`), with `P = M^{−1/2} U`, `Q = Uᵀ M^{1/2}`
(`P167`, `Q167`, `U167`, `sqm`), and every eigenvalue other than the photon's `3` is Ramanujan, `|λ| ≤ 2√2` (`ramanujan_two`,
`perp_of_ne_three`, `spec167_eigen`). `At167.lean`: the network over `ℂ` (`RH.OpenEnd.At167.B`).

**General.**
* `det_open_add`, **`open_green`**: `det(N + sP_c) = det N · (1 + s (N⁻¹)_{cc})`: opening one cell multiplies the closed
  determinant by one number, read off the closed network's Green function at that cell.
* **`green_diag`**, `green_entry`: for `B = P D Q`, `Q P = 1`, `D = diag λ`:
  `(N⁻¹)_{cc} = Σ_i P_{ci} Q_{ic}/(1 + qu² − uλ_i)`; `weights_sum`: `Σ_i P_{ci} Q_{ic} = 1`; `weights_moments`:
  `Σ_i P_{ci} Q_{ic} λ_iᵏ = (Bᵏ)_{cc}`, the closed walks of length `k` from `c` back to `c`.
* **`secular`**: `D_op(u) = Π_i (1 + qu² − uλ_i) · (1 + (u − qu²) Σ_i P_{ci} Q_{ic}/(1 + qu² − uλ_i))`. A resonance that is not a
  closed mode is a root of the second factor (`resonance_secular`).
* **`green_hecke`**: `N · Σ_{k≤K} uᵏ T_k = 1 − u^{K+1}(T_{K+1} − qu T_K)`, `T_k = heckeMat q B k`; so the Green function at `c`
  agrees with `Σ_k uᵏ (T_k)_{cc}` through every order (`green_taylor`): its coefficients are the Hecke operators' diagonal entries
  at the opened cell.
* **`echo_green`**: `S · (1 + s(u) G_{cc}(u)) = −(1 + s(u′) G_{cc}(u′))`, `u′ = 1/(qu)`, `s(u) = u − qu²`: the echo is the ratio of
  the secular function at the two mirror points.

**At 167.** `brandt_eq`: the two copies of `B₂(167)` in the tree are one matrix. `weight_eq`, `weight_nonneg`: the weight of
mode `i` at the cell `c` is `U_{ci}²` (`≥ 0`; the weights sum to `1`, a probability measure on the spectrum, the spectral measure at
`c`). **`leaking167`**: opened at any cell, at every complex `u` off the closed modes,
`D_op(u) = Π_i (1 + 2u² − uλ_i) · (1 + (u − 2u²) Σ_i U_{ci}²/(1 + 2u² − uλ_i))`, with the weights a probability measure whose
moments are the closed walks at `c`, and every pole other than the photon's on the Ramanujan range `|λ| ≤ 2√2`.
`hecke167`: the first Taylor coefficients at the three loop cells `0, 12, 14` are `1, 1, 1, 1, 1, 1, 5`, `1, 2, 3, 4, 5, 6, 9` and
`1, 1, 1, 1, 1, 3, 9`.

**What it teaches.** The leaking resonances of the opened 167 network are not fifteen free numbers: they are the roots of one
equation, `1 + (u − 2u²) G_c(u) = 0`, where `G_c` is the Stieltjes transform of the spectral measure at the opened cell. That
measure puts weight `U_{ci}²` on mode `i` (proved, `weight_eq`), and the rest of the cusp modes are on the Ramanujan range
(proved). Read off that formula but not proved here: the weight is zero on a mode whose eigenvector vanishes at `c` (the golden
pair at a flip-fixed cell, which `At167.golden_dark` shows never leaks), and the photon's weight is the mass share `m_c/Σm`. Its
moments are the closed walks at `c` (proved), and its Taylor series is the diagonal of the Hecke operators at `c` (proved,
`green_taylor`), classically the theta series of the maximal order at the opened class. The echo is the ratio of the secular function at the two mirror points. Where the roots lie is now a question about
one Stieltjes function: by computation (plain Python, not Lean) they do not line up on one circle.

**Triviality check.** `open_green` is the matrix determinant lemma; `green_diag` is the inverse of a diagonalised matrix;
`green_hecke` is the Hecke recursion telescoped; `echo_green` is `echo_ihara` with `closed_mirror`. What is not here: where the
roots of the secular equation lie; which index of `spec167` is the photon or the golden pair (the spectral theorem orders them
arbitrarily).
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenEnd.Resonances

open Matrix RH.GapSurvival

/-! ## General: the opened determinant through the Green function -/

section General

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- The opening at `c`, over any field. -/
def Pc (c : n) : Matrix n n K := diagonal (Pi.single c 1)

theorem add_P_eq_updateRow (M : Matrix n n K) (c : n) (s : K) :
    M + s • Pc c = updateRow M c (M c + s • Pi.single c 1) := by
  ext i j
  by_cases h : i = c
  · subst h
    rw [updateRow_self]
    by_cases hj : j = i
    · subst hj; simp [Pc]
    · simp [Pc, diagonal_apply, Pi.single_apply, hj, Ne.symm hj]
  · rw [updateRow_ne h]
    simp [Pc, diagonal_apply, Pi.single_apply, h]

/-- **Opening a cell adds one cofactor**: `det(M + sP_c) = det M + s adj(M)_{cc}`. -/
theorem det_open_add (M : Matrix n n K) (c : n) (s : K) : (M + s • Pc c).det = M.det + s * adjugate M c c := by
  rw [add_P_eq_updateRow, det_updateRow_add, updateRow_eq_self, det_updateRow_smul, adjugate_apply]

/-- **The matrix determinant lemma at one cell**: `det(N + sP_c) = det N · (1 + s (N⁻¹)_{cc})`. -/
theorem open_green (N : Matrix n n K) (c : n) (s : K) (hN : N.det ≠ 0) :
    (N + s • Pc c).det = N.det * (1 + s * N⁻¹ c c) := by
  have h1 : N⁻¹ * N = 1 := Matrix.nonsing_inv_mul N (isUnit_iff_ne_zero.2 hN)
  have hadj : adjugate N = N.det • N⁻¹ := by
    calc adjugate N = (N⁻¹ * N) * adjugate N := by rw [h1, Matrix.one_mul]
      _ = N⁻¹ * (N * adjugate N) := by rw [Matrix.mul_assoc]
      _ = N⁻¹ * (N.det • (1 : Matrix n n K)) := by rw [Matrix.mul_adjugate]
      _ = N.det • N⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]
  rw [det_open_add, hadj, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **The inverse through a diagonalisation**: for `B = P D Q`, `Q P = 1`,
`(a − bB)⁻¹ = P diag((a − bλ_i)⁻¹) Q`. -/
theorem green_diag {B P Q : Matrix n n K} {lam : n → K} (hQP : Q * P = 1) (hB : B = P * diagonal lam * Q) (a b : K)
    (hd : ∀ i, a - b * lam i ≠ 0) :
    (a • (1 : Matrix n n K) - b • B)⁻¹ = P * diagonal (fun i => (a - b * lam i)⁻¹) * Q := by
  have hPQ : P * Q = 1 := mul_eq_one_comm.1 hQP
  have hdg : diagonal (fun i => a - b * lam i) = a • (1 : Matrix n n K) - b • diagonal lam := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [diagonal_apply, Matrix.one_apply, h]
  have hN : a • (1 : Matrix n n K) - b • B = P * diagonal (fun i => a - b * lam i) * Q := by
    rw [hdg, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPQ, Matrix.mul_smul,
      Matrix.smul_mul, ← hB]
  refine Matrix.inv_eq_right_inv ?_
  rw [hN]
  calc P * diagonal (fun i => a - b * lam i) * Q * (P * diagonal (fun i => (a - b * lam i)⁻¹) * Q)
      = P * (diagonal (fun i => a - b * lam i) * (Q * P) * diagonal (fun i => (a - b * lam i)⁻¹)) * Q := by
        simp only [Matrix.mul_assoc]
    _ = P * Q := by
        rw [hQP, Matrix.mul_one, diagonal_mul_diagonal]
        have : (fun i => (a - b * lam i) * (a - b * lam i)⁻¹) = fun _ => (1 : K) := funext fun i => mul_inv_cancel₀ (hd i)
        rw [this, diagonal_one, Matrix.mul_one]
    _ = 1 := hPQ

theorem diag_entry (P Q : Matrix n n K) (d : n → K) (c : n) : (P * diagonal d * Q) c c = ∑ i, P c i * d i * Q i c := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

/-- **The Green function at the opened cell**: `(N⁻¹)_{cc} = Σ_i P_{ci} Q_{ic}/(1 + qu² − uλ_i)`. -/
theorem green_entry {B P Q : Matrix n n K} {lam : n → K} (hQP : Q * P = 1) (hB : B = P * diagonal lam * Q) (c : n) (q u : K)
    (hd : ∀ i, 1 + q * u ^ 2 - u * lam i ≠ 0) :
    ((1 + q * u ^ 2) • (1 : Matrix n n K) - u • B)⁻¹ c c = ∑ i, P c i * Q i c / (1 + q * u ^ 2 - u * lam i) := by
  rw [green_diag hQP hB _ _ hd, diag_entry]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_eq_mul_inv]
  ring

/-- **The weights sum to one.** -/
theorem weights_sum {P Q : Matrix n n K} (hQP : Q * P = 1) (c : n) : ∑ i, P c i * Q i c = 1 := by
  have hPQ : P * Q = 1 := mul_eq_one_comm.1 hQP
  have h := congrFun (congrFun hPQ c) c
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  exact h

/-- **The moments of the weights are the closed walks at `c`**: `Σ_i P_{ci} Q_{ic} λ_iᵏ = (Bᵏ)_{cc}`. -/
theorem weights_moments {B P Q : Matrix n n K} {lam : n → K} (hQP : Q * P = 1) (hB : B = P * diagonal lam * Q) (c : n)
    (k : ℕ) : ∑ i, P c i * Q i c * lam i ^ k = (B ^ k) c c := by
  have hpow : ∀ k : ℕ, B ^ k = P * diagonal (fun i => lam i ^ k) * Q := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero]
      rw [show (fun _ : n => (1 : K)) = fun _ => 1 from rfl, diagonal_one, Matrix.mul_one, mul_eq_one_comm.1 hQP]
    | succ k ih =>
      rw [pow_succ, ih, hB]
      calc P * diagonal (fun i => lam i ^ k) * Q * (P * diagonal lam * Q)
          = P * (diagonal (fun i => lam i ^ k) * (Q * P) * diagonal lam) * Q := by simp only [Matrix.mul_assoc]
        _ = P * diagonal (fun i => lam i ^ (k + 1)) * Q := by
            rw [hQP, Matrix.mul_one, diagonal_mul_diagonal]
            congr 3
            funext i
            ring
  rw [hpow, diag_entry]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The secular equation**: `D_op(u) = Π_i (1 + qu² − uλ_i) · (1 + (u − qu²) Σ_i P_{ci} Q_{ic}/(1 + qu² − uλ_i))`. -/
theorem secular {B P Q : Matrix n n K} {lam : n → K} (hQP : Q * P = 1) (hB : B = P * diagonal lam * Q) (c : n) (q u : K)
    (hd : ∀ i, 1 + q * u ^ 2 - u * lam i ≠ 0) :
    ((1 + q * u ^ 2) • (1 : Matrix n n K) - u • B + (u - q * u ^ 2) • Pc c).det =
      (∏ i, (1 + q * u ^ 2 - u * lam i)) * (1 + (u - q * u ^ 2) * ∑ i, P c i * Q i c / (1 + q * u ^ 2 - u * lam i)) := by
  have hPQ : P * Q = 1 := mul_eq_one_comm.1 hQP
  have hdg : diagonal (fun i => 1 + q * u ^ 2 - u * lam i) = (1 + q * u ^ 2) • (1 : Matrix n n K) - u • diagonal lam := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [diagonal_apply, Matrix.one_apply, h]
  have hN : (1 + q * u ^ 2) • (1 : Matrix n n K) - u • B = P * diagonal (fun i => 1 + q * u ^ 2 - u * lam i) * Q := by
    rw [hdg, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPQ, Matrix.mul_smul,
      Matrix.smul_mul, ← hB]
  have hdet : ((1 + q * u ^ 2) • (1 : Matrix n n K) - u • B).det = ∏ i, (1 + q * u ^ 2 - u * lam i) := by
    have h1 := congrArg Matrix.det hQP
    rw [det_mul, det_one] at h1
    rw [hN, det_mul, det_mul, det_diagonal]
    calc P.det * (∏ i, (1 + q * u ^ 2 - u * lam i)) * Q.det = (∏ i, (1 + q * u ^ 2 - u * lam i)) * (Q.det * P.det) := by ring
      _ = _ := by rw [h1, mul_one]
  have hne : ((1 + q * u ^ 2) • (1 : Matrix n n K) - u • B).det ≠ 0 := by
    rw [hdet]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hd i
  rw [open_green _ c _ hne, green_entry hQP hB c q u hd, hdet]

/-- **A resonance off the closed modes is a root of the secular function.** -/
theorem resonance_secular {B P Q : Matrix n n K} {lam : n → K} (hQP : Q * P = 1) (hB : B = P * diagonal lam * Q) (c : n)
    (q u : K) (hd : ∀ i, 1 + q * u ^ 2 - u * lam i ≠ 0)
    (h0 : ((1 + q * u ^ 2) • (1 : Matrix n n K) - u • B + (u - q * u ^ 2) • Pc c).det = 0) :
    1 + (u - q * u ^ 2) * ∑ i, P c i * Q i c / (1 + q * u ^ 2 - u * lam i) = 0 := by
  rw [secular hQP hB c q u hd] at h0
  exact (mul_eq_zero.1 h0).resolve_left (Finset.prod_ne_zero_iff.2 fun i _ => hd i)

/-- **The Green function's Taylor series is the Hecke operators**: `N · Σ_{k≤K} uᵏ T_k = 1 − u^{K+1}(T_{K+1} − qu T_K)`. -/
theorem green_hecke (q u : K) (B : Matrix n n K) (k : ℕ) :
    ((1 + q * u ^ 2) • (1 : Matrix n n K) - u • B) * (∑ j ∈ Finset.range (k + 1), u ^ j • heckeMat q B j) =
      1 - u ^ (k + 1) • (heckeMat q B (k + 1) - (q * u) • heckeMat q B k) := by
  induction k with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_smul, pow_one]
    rw [show heckeMat q B 0 = 1 from rfl, show heckeMat q B 1 = B from rfl, Matrix.mul_one]
    module
  | succ k ih =>
    rw [Finset.sum_range_succ, Matrix.mul_add, ih, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul]
    have hB : B * heckeMat q B (k + 1) = heckeMat q B (k + 2) + q • heckeMat q B k := by
      rw [RH.OpenEnd.heckeMat_add_two]
      abel
    rw [hB]
    module

/-- **The Green function at `c` agrees with the Hecke diagonal through every order**:
`Σ_{k≤K} uᵏ (T_k)_{cc} = (N⁻¹)_{cc} − u^{K+1} (N⁻¹(T_{K+1} − qu T_K))_{cc}`. -/
theorem green_taylor (q u : K) (B : Matrix n n K) (c : n) (k : ℕ)
    (hN : ((1 + q * u ^ 2) • (1 : Matrix n n K) - u • B).det ≠ 0) :
    ∑ j ∈ Finset.range (k + 1), u ^ j * heckeMat q B j c c =
      ((1 + q * u ^ 2) • (1 : Matrix n n K) - u • B)⁻¹ c c -
        u ^ (k + 1) * (((1 + q * u ^ 2) • (1 : Matrix n n K) - u • B)⁻¹ *
          (heckeMat q B (k + 1) - (q * u) • heckeMat q B k)) c c := by
  set N := (1 + q * u ^ 2) • (1 : Matrix n n K) - u • B
  have h1 : N⁻¹ * N = 1 := Matrix.nonsing_inv_mul N (isUnit_iff_ne_zero.2 hN)
  have h : N⁻¹ * (N * (∑ j ∈ Finset.range (k + 1), u ^ j • heckeMat q B j)) =
      N⁻¹ * (1 - u ^ (k + 1) • (heckeMat q B (k + 1) - (q * u) • heckeMat q B k)) := by rw [green_hecke]
  rw [← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul] at h
  have h2 := congrFun (congrFun h c) c
  rw [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]

end General

/-! ## The echo is the ratio of the secular function at the mirror points -/

section Echo

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem Pc_eq (c : n) : (Pc c : Matrix n n ℂ) = RH.OpenEnd.P c := rfl

/-- **The echo through the Green function**: `S · (1 + s(u) G(u)) = −(1 + s(u′) G(u′))`, `u′ = 1/(qu)`, `s(u) = u − qu²`,
`G(u) = (N(u)⁻¹)_{cc}`. -/
theorem echo_green (B : Matrix n n ℂ) (c : n) {t u S : ℂ} {ψ : n → ℂ} (ht : t ≠ 0) (hu : u ≠ 0)
    (hN : ((1 + t ^ 2 * u ^ 2) • (1 : Matrix n n ℂ) - u • B).det ≠ 0)
    (hN' : ((1 + t ^ 2 * (1 / (t ^ 2 * u)) ^ 2) • (1 : Matrix n n ℂ) - (1 / (t ^ 2 * u)) • B).det ≠ 0)
    (h : RH.OpenEnd.Wave (B - RH.OpenEnd.P c) c t (t * (t * u + (t * u)⁻¹)) (t * u) 1 S ψ) :
    S * (1 + (u - t ^ 2 * u ^ 2) * ((1 + t ^ 2 * u ^ 2) • (1 : Matrix n n ℂ) - u • B)⁻¹ c c) =
      -(1 + (1 / (t ^ 2 * u) - t ^ 2 * (1 / (t ^ 2 * u)) ^ 2) *
        ((1 + t ^ 2 * (1 / (t ^ 2 * u)) ^ 2) • (1 : Matrix n n ℂ) - (1 / (t ^ 2 * u)) • B)⁻¹ c c) := by
  have e := RH.OpenEnd.echo_ihara B c ht hu h
  have hq : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have hm := RH.OpenEnd.closed_mirror B hq hu
  unfold RH.OpenEnd.Dop at e
  rw [← Pc_eq, open_green _ c _ hN, open_green _ c _ hN'] at e
  have key : ((1 + t ^ 2 * u ^ 2) • (1 : Matrix n n ℂ) - u • B).det *
      (S * (1 + (u - t ^ 2 * u ^ 2) * ((1 + t ^ 2 * u ^ 2) • (1 : Matrix n n ℂ) - u • B)⁻¹ c c) +
        (1 + (1 / (t ^ 2 * u) - t ^ 2 * (1 / (t ^ 2 * u)) ^ 2) *
          ((1 + t ^ 2 * (1 / (t ^ 2 * u)) ^ 2) • (1 : Matrix n n ℂ) - (1 / (t ^ 2 * u)) • B)⁻¹ c c)) = 0 := by
    linear_combination e - (1 + (1 / (t ^ 2 * u) - t ^ 2 * (1 / (t ^ 2 * u)) ^ 2) *
          ((1 + t ^ 2 * (1 / (t ^ 2 * u)) ^ 2) • (1 : Matrix n n ℂ) - (1 / (t ^ 2 * u)) • B)⁻¹ c c) * hm
  have := (mul_eq_zero.1 key).resolve_left hN
  linear_combination this

end Echo

/-! ## At 167 -/

/-- The two copies of `B₂(167)` in the tree are one matrix. -/
theorem brandt_eq : RH.Thesis.Ramanujan167.brandt167 = RH.Thesis.Framework.Brandt.B167 := by decide +kernel

/-- The diagonalisation over `ℂ`. -/
def PC : Matrix (Fin 15) (Fin 15) ℂ := P167.map Complex.ofRealHom
def QC : Matrix (Fin 15) (Fin 15) ℂ := Q167.map Complex.ofRealHom
def lamC (i : Fin 15) : ℂ := spec167 i

theorem QC_mul_PC : QC * PC = 1 := by
  rw [QC, PC, ← Matrix.map_mul, Q_mul_P, Matrix.map_one _ (map_zero _) (map_one _)]

theorem B_diag : RH.OpenEnd.At167.B = PC * diagonal lamC * QC := by
  have h := congrArg (fun M => M.map Complex.ofRealHom) B167_diag
  simp only [Matrix.map_mul] at h
  rw [Matrix.diagonal_map (map_zero _)] at h
  show RH.OpenEnd.At167.B = P167.map Complex.ofRealHom * diagonal (fun m => Complex.ofRealHom (spec167 m)) *
    Q167.map Complex.ofRealHom
  rw [← h]
  ext i j
  simp [RH.OpenEnd.At167.B, brandt_eq, BR]

/-- **The weight of mode `i` at the cell `c` is `U_{ci}²`.** -/
theorem weight_eq (c i : Fin 15) : P167 c i * Q167 i c = U167 c i ^ 2 := by
  have hs := (sqm_pos c).ne'
  simp only [P167, Q167, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.star_apply, star_trivial]
  field_simp

theorem weight_nonneg (c i : Fin 15) : 0 ≤ P167 c i * Q167 i c := by
  rw [weight_eq]
  positivity

/-- Every eigenvalue other than the photon's is in Ramanujan's range. -/
theorem cusp_ramanujan (i : Fin 15) (h3 : spec167 i ≠ 3) : |spec167 i| ≤ 2 * √2 := by
  obtain ⟨hne, hev⟩ := spec167_eigen i
  exact ramanujan_two ⟨hne, perp_of_ne_three hev h3, hev⟩

/-- **The leaking resonances at 167.** Opened at any cell `c`, at every complex `u` off the closed modes,
`D_op(u) = Π_i (1 + 2u² − uλ_i) · (1 + (u − 2u²) Σ_i U_{ci}²/(1 + 2u² − uλ_i))`; the weights `U_{ci}²` are a probability measure on
the spectrum whose moments are the closed walks at `c`, and every mode other than the photon is Ramanujan. -/
theorem leaking167 (c : Fin 15) (u : ℂ) (hd : ∀ i, 1 + 2 * u ^ 2 - u * lamC i ≠ 0) :
    RH.OpenEnd.Dop RH.OpenEnd.At167.B c 2 u =
        (∏ i, (1 + 2 * u ^ 2 - u * lamC i)) *
          (1 + (u - 2 * u ^ 2) * ∑ i, ((U167 c i ^ 2 : ℝ) : ℂ) / (1 + 2 * u ^ 2 - u * lamC i)) ∧
      (∀ i, 0 ≤ U167 c i ^ 2) ∧ ∑ i, P167 c i * Q167 i c = 1 ∧
      (∀ k : ℕ, ∑ i, P167 c i * Q167 i c * spec167 i ^ k = (BR ^ k) c c) ∧
      (∀ i, spec167 i ≠ 3 → |spec167 i| ≤ 2 * √2) := by
  refine ⟨?_, fun i => by positivity, weights_sum Q_mul_P c, weights_moments Q_mul_P B167_diag c,
    cusp_ramanujan⟩
  have h := secular QC_mul_PC B_diag c 2 u hd
  unfold RH.OpenEnd.Dop
  rw [← Pc_eq]
  have hw : ∀ i, PC c i * QC i c = ((U167 c i ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [← weight_eq]
    simp [PC, QC]
  rw [h]
  simp_rw [hw]

/-- **The Hecke diagonal at the three loop cells**: the first Taylor coefficients of the Green function there. -/
theorem hecke167 :
    (List.map (fun k => heckeMat (2 : ℤ) RH.Thesis.Framework.Brandt.B167 k 0 0) (List.range 7)) = ([1, 1, 1, 1, 1, 1, 5] : List ℤ) ∧
      (List.map (fun k => heckeMat (2 : ℤ) RH.Thesis.Framework.Brandt.B167 k 12 12) (List.range 7)) = ([1, 2, 3, 4, 5, 6, 9] : List ℤ) ∧
      (List.map (fun k => heckeMat (2 : ℤ) RH.Thesis.Framework.Brandt.B167 k 14 14) (List.range 7)) = ([1, 1, 1, 1, 1, 3, 9] : List ℤ) := by
  decide +kernel

end RH.OpenEnd.Resonances
