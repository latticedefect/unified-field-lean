import Vendor.Whole.Dec21.BilliardBound.Hecke

/-!
# The cosets of the Hecke operator

The `p + 1` maps of `T_p` are the matrices `rmat p k`: `[[p, 0], [0, 1]]` for `k = p` and `[[1, k], [0, p]]` for `k < p`.

* `hnf_exists`: every integer matrix of determinant `±p` is `B · rmat p k` with `B ∈ GL₂(ℤ)`; from Mathlib's reduction of
  matrices of fixed determinant (`FixedDetMatrices.induction_on`), with `z ↦ −z̄` for determinant `−p`.
* `hnf_unique`: `B` and `k` are unique.
* `nact`: an integer matrix of nonzero determinant acting on `ℍ`; `nact_mul`, `nact_unit`, `nact_rmat`, `nact_neg`, and
  `nact_adj`: the adjugate acts as the inverse.
* `heckeOp_eq_sum`: `T_p F(z) = ∑_{k ≤ p} F(rmat p k · z)`.

On the proof path: the coset bookkeeping of `RH.BilliardBound.heckeOp_symm`, the symmetry of `T_p`.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open UpperHalfPlane hiding I
open RH.HeckeTau (up down)

open scoped MatrixGroups

/-! ## 1. Integer matrices acting on the half plane -/

theorem det_map_ne {N : Matrix (Fin 2) (Fin 2) ℤ} (h : N.det ≠ 0) : (N.map (Int.castRingHom ℝ)).det ≠ 0 := by
  have e := RingHom.map_det (Int.castRingHom ℝ) N
  rw [RingHom.mapMatrix_apply] at e
  rw [← e, eq_intCast]
  exact_mod_cast h

/-- An integer matrix of nonzero determinant in `GL₂(ℝ)`. -/
noncomputable def ngl (N : Matrix (Fin 2) (Fin 2) ℤ) (h : N.det ≠ 0) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero _ (det_map_ne h)

theorem ngl_val (N : Matrix (Fin 2) (Fin 2) ℤ) (h : N.det ≠ 0) : (ngl N h).val = N.map (Int.castRingHom ℝ) := rfl

/-- An integer matrix acting on `ℍ` (the identity when the determinant is `0`). -/
noncomputable def nact (N : Matrix (Fin 2) (Fin 2) ℤ) (z : ℍ) : ℍ := if h : N.det = 0 then z else ngl N h • z

theorem nact_eq {N : Matrix (Fin 2) (Fin 2) ℤ} (h : N.det ≠ 0) (z : ℍ) : nact N z = ngl N h • z := by
  rw [nact, dif_neg h]

theorem det_mul_ne {X Y : Matrix (Fin 2) (Fin 2) ℤ} (hX : X.det ≠ 0) (hY : Y.det ≠ 0) : (X * Y).det ≠ 0 := by
  rw [Matrix.det_mul]; exact mul_ne_zero hX hY

theorem nact_mul {X Y : Matrix (Fin 2) (Fin 2) ℤ} (hX : X.det ≠ 0) (hY : Y.det ≠ 0) (z : ℍ) :
    nact (X * Y) z = nact X (nact Y z) := by
  have hXY := det_mul_ne hX hY
  rw [nact_eq hXY, nact_eq hX, nact_eq hY, ← mul_smul]
  congr 1
  exact Units.ext (by rw [Units.val_mul, ngl_val, ngl_val, ngl_val, Matrix.map_mul])

theorem unit_det_ne (A : GL (Fin 2) ℤ) : A.val.det ≠ 0 := by
  rcases det_cases A with h | h <;> rw [h] <;> norm_num

theorem nact_unit (A : GL (Fin 2) ℤ) (z : ℍ) : nact A.val z = rho A z := by
  rw [nact_eq (unit_det_ne A), rho_apply]
  congr 1
  exact Units.ext rfl

theorem nact_smul_one {c : ℤ} (hc : c ≠ 0) (z : ℍ) : nact (c • (1 : Matrix (Fin 2) (Fin 2) ℤ)) z = z := by
  rw [Matrix.smul_one_eq_diagonal]
  have hdet : (Matrix.diagonal fun _ : Fin 2 => c).det ≠ 0 := by
    rw [Matrix.det_diagonal]; simp [hc]
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  rw [nact_eq hdet]
  have e : ngl _ hdet = Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (c : ℝ) hc') := by
    apply Units.ext
    rw [ngl_val, Matrix.diagonal_map (by simp)]
    simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply]
    rfl
  rw [e, glScalar_smul]

theorem det_neg2 (X : Matrix (Fin 2) (Fin 2) ℤ) : (-X).det = X.det := by
  rw [Matrix.det_neg]; simp

theorem nact_neg (X : Matrix (Fin 2) (Fin 2) ℤ) (z : ℍ) : nact (-X) z = nact X z := by
  by_cases hX : X.det = 0
  · rw [nact, dif_pos (by rw [det_neg2]; exact hX), nact, dif_pos hX]
  · have e : -X = ((-1 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) * X := by simp
    have h1 : ((-1 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)).det ≠ 0 := by
      rw [Matrix.det_smul, Matrix.det_one]; simp
    rw [e, nact_mul h1 hX, nact_smul_one (by norm_num)]

theorem det_adj (X : Matrix (Fin 2) (Fin 2) ℤ) : X.adjugate.det = X.det := by
  rw [Matrix.det_adjugate]; simp

theorem adj_adj (X : Matrix (Fin 2) (Fin 2) ℤ) : X.adjugate.adjugate = X := by
  rw [Matrix.adjugate_adjugate X (by simp)]; simp

theorem adj_neg (X : Matrix (Fin 2) (Fin 2) ℤ) : (-X).adjugate = -X.adjugate := by
  rw [show -X = (-1 : ℤ) • X by simp, Matrix.adjugate_smul]; simp

/-- **The adjugate acts as the inverse.** -/
theorem nact_adj {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : X.det ≠ 0) (z : ℍ) : nact X (nact X.adjugate z) = z := by
  have hA : X.adjugate.det ≠ 0 := by rw [det_adj]; exact hX
  rw [← nact_mul hX hA, Matrix.mul_adjugate, nact_smul_one hX]

theorem nact_adj' {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : X.det ≠ 0) (z : ℍ) : nact X.adjugate (nact X z) = z := by
  have hA : X.adjugate.det ≠ 0 := by rw [det_adj]; exact hX
  rw [← nact_mul hA hX, Matrix.adjugate_mul, nact_smul_one hX]

theorem continuous_nact (N : Matrix (Fin 2) (Fin 2) ℤ) : Continuous (nact N) := by
  by_cases h : N.det = 0
  · have e : nact N = id := funext fun z => by rw [nact, dif_pos h]; rfl
    rw [e]; exact continuous_id
  · have e : nact N = fun z => ngl N h • z := funext fun z => nact_eq h z
    rw [e]; exact continuous_const_smul _

/-- The unit of `GL₂(ℤ)` whose matrix is the adjugate. -/
noncomputable def adjU (A : GL (Fin 2) ℤ) : GL (Fin 2) ℤ :=
  Matrix.nonsingInvUnit A.val.adjugate (by
    rw [det_adj]; exact (Matrix.isUnit_iff_isUnit_det _).1 A.isUnit)

theorem adjU_val (A : GL (Fin 2) ℤ) : (adjU A).val = A.val.adjugate := rfl

/-- Two matrices of `GL₂(ℤ)` with the same action differ by a sign. -/
theorem rho_eq_rho {A A' : GL (Fin 2) ℤ} (h : rho A = rho A') : A' = A ∨ A' = -A := by
  have h1 : rho (A' * A⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
  rcases rho_eq_one h1 with e | e
  · left
    calc A' = A' * A⁻¹ * A := (inv_mul_cancel_right A' A).symm
      _ = A := by rw [e, one_mul]
  · right
    calc A' = A' * A⁻¹ * A := (inv_mul_cancel_right A' A).symm
      _ = -A := by rw [e, neg_mul, one_mul]

/-! ## 2. The coset matrices -/

variable (p : ℕ) [hp : Fact p.Prime]

def ra (k : ℕ) : ℤ := if k = p then p else 1
def rb (k : ℕ) : ℤ := if k = p then 0 else k
def rd (k : ℕ) : ℤ := if k = p then 1 else p

/-- The `k`-th coset matrix. -/
def rmat (k : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![ra p k, rb p k; 0, rd p k]

theorem rmat_det (k : ℕ) : (rmat p k).det = p := by
  simp only [rmat, ra, rb, rd, Matrix.det_fin_two_of]
  split_ifs <;> ring

theorem rmat_det_ne (k : ℕ) : (rmat p k).det ≠ 0 := by
  rw [rmat_det]; exact_mod_cast hp.out.ne_zero

theorem rmat_bounds {k : ℕ} (hk : k ∈ Finset.range (p + 1)) :
    0 < ra p k ∧ 0 < rd p k ∧ 0 ≤ rb p k ∧ rb p k < rd p k := by
  have hp2 := hp.out.two_le
  have hk' := Finset.mem_range.1 hk
  simp only [ra, rb, rd]
  split_ifs with h
  · omega
  · omega

/-- The `k`-th coset map: `pz` for `k = p`, `(z + k)/p` for `k < p`. -/
noncomputable def rgen (k : ℕ) (z : ℍ) : ℍ := if k = p then up p z else down p k z

theorem heckeOp_eq_sum (F : ℍ → ℂ) (z : ℍ) : heckeOp p F z = ∑ k ∈ Finset.range (p + 1), F (rgen p k z) := by
  rw [Finset.sum_range_succ, heckeOp, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have h : k ≠ p := (Finset.mem_range.1 hk).ne
    simp only [rgen, if_neg h]
  · rw [rgen, if_pos rfl]

theorem nact_rmat {k : ℕ} (hk : k ∈ Finset.range (p + 1)) (z : ℍ) : nact (rmat p k) z = rgen p k z := by
  rw [nact_eq (rmat_det_ne p k), rgen]
  split_ifs with h
  · rw [up_eq, gen]
    congr 1
    apply Units.ext
    rw [ngl_val, agl_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rmat, ra, rb, rd, amat, pp, h]
  · rw [down_eq, gen]
    congr 1
    apply Units.ext
    rw [ngl_val, agl_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rmat, ra, rb, rd, amat, pp, h]

/-! ## 3. Normal form -/

theorem rmat_of_reps (R : Matrix (Fin 2) (Fin 2) ℤ) (hdet : R.det = p) (h10 : R 1 0 = 0) (h00 : 0 < R 0 0)
    (h01 : 0 ≤ R 0 1) (h11 : |R 0 1| < |R 1 1|) : ∃ k ∈ Finset.range (p + 1), R = rmat p k := by
  have hp2 := hp.out.two_le
  have hdet' : R 0 0 * R 1 1 = p := by
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet; exact hdet
  have hd : 0 < R 1 1 := by
    by_contra hc
    push Not at hc
    have : R 0 0 * R 1 1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h00.le hc
    omega
  rw [abs_of_nonneg h01, abs_of_pos hd] at h11
  have hdvd : (R 0 0).natAbs ∣ p := ⟨(R 1 1).natAbs, by
    have := congrArg Int.natAbs hdet'
    rw [Int.natAbs_mul, Int.natAbs_natCast] at this
    exact this.symm⟩
  rcases hp.out.eq_one_or_self_of_dvd _ hdvd with h | h
  · have ha : R 0 0 = 1 := by omega
    have hdd : R 1 1 = p := by rw [ha, one_mul] at hdet'; exact hdet'
    have hlt : (R 0 1).toNat < p := by omega
    refine ⟨(R 0 1).toNat, Finset.mem_range.2 (by omega), ?_⟩
    have hne : (R 0 1).toNat ≠ p := hlt.ne
    have hcast : (((R 0 1).toNat : ℕ) : ℤ) = R 0 1 := Int.toNat_of_nonneg h01
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rmat, ra, rb, rd, hne, ha, h10, hdd, hcast]
  · have ha : R 0 0 = p := by omega
    have hdd : R 1 1 = 1 := by
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      rw [ha] at hdet'
      exact (mul_eq_left₀ hp0).1 hdet'
    have hb : R 0 1 = 0 := by omega
    refine ⟨p, Finset.mem_range.2 (by omega), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rmat, ra, rb, rd, ha, h10, hdd, hb]

theorem hnf_exists_pos (N : Matrix (Fin 2) (Fin 2) ℤ) (hN : N.det = p) :
    ∃ γ : SL(2, ℤ), ∃ k ∈ Finset.range (p + 1), N = (γ : Matrix (Fin 2) (Fin 2) ℤ) * rmat p k := by
  have hm : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  let A : FixedDetMatrix (Fin 2) ℤ (p : ℤ) := ⟨N, hN⟩
  have key : ∃ γ : SL(2, ℤ), ∃ k ∈ Finset.range (p + 1), A.1 = (γ : Matrix (Fin 2) (Fin 2) ℤ) * rmat p k := by
    refine FixedDetMatrices.induction_on (C := fun A => ∃ γ : SL(2, ℤ), ∃ k ∈ Finset.range (p + 1),
      A.1 = (γ : Matrix (Fin 2) (Fin 2) ℤ) * rmat p k) hm ?_ ?_ ?_
    · intro B h10 h00 h01 h11
      obtain ⟨k, hk, e⟩ := rmat_of_reps p B.1 B.2 h10 h00 h01 h11
      exact ⟨1, k, hk, by rw [e]; simp⟩
    · rintro B ⟨γ, k, hk, e⟩
      refine ⟨ModularGroup.S * γ, k, hk, ?_⟩
      rw [FixedDetMatrices.smul_coe, e, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    · rintro B ⟨γ, k, hk, e⟩
      refine ⟨ModularGroup.T * γ, k, hk, ?_⟩
      rw [FixedDetMatrices.smul_coe, e, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
  exact key

/-- **Every integer matrix of determinant `±p` is `B · rmat p k`.** -/
theorem hnf_exists (N : Matrix (Fin 2) (Fin 2) ℤ) (hN : N.det = p ∨ N.det = -p) :
    ∃ B : GL (Fin 2) ℤ, ∃ k ∈ Finset.range (p + 1), N = B.val * rmat p k := by
  rcases hN with h | h
  · obtain ⟨γ, k, hk, e⟩ := hnf_exists_pos p N h
    exact ⟨Matrix.SpecialLinearGroup.toGL γ, k, hk, by rw [e]; rfl⟩
  · have h' : (JZ.val * N).det = p := by
      rw [Matrix.det_mul, h]; simp [JZ]
    obtain ⟨γ, k, hk, e⟩ := hnf_exists_pos p _ h'
    refine ⟨JZ * Matrix.SpecialLinearGroup.toGL γ, k, hk, ?_⟩
    calc N = (JZ * JZ).val * N := by rw [JZ_sq]; simp
      _ = JZ.val * (JZ.val * N) := by rw [Units.val_mul, Matrix.mul_assoc]
      _ = JZ.val * ((γ : Matrix (Fin 2) (Fin 2) ℤ) * rmat p k) := by rw [e]
      _ = (JZ * Matrix.SpecialLinearGroup.toGL γ).val * rmat p k := by
        rw [← Matrix.mul_assoc, Units.val_mul]; rfl

theorem isUnit_or_neg {x y : ℤ} (h : x * y = 1 ∨ x * y = -1) : x = 1 ∨ x = -1 := by
  have hu : IsUnit (x * y) := by rcases h with h | h <;> rw [h] <;> simp
  exact Int.isUnit_iff.1 (isUnit_of_mul_isUnit_left hu)

/-- **The normal form is unique.** -/
theorem hnf_unique {B B' : GL (Fin 2) ℤ} {k k' : ℕ} (hk : k ∈ Finset.range (p + 1))
    (hk' : k' ∈ Finset.range (p + 1)) (h : B.val * rmat p k = B'.val * rmat p k') : k = k' ∧ B = B' := by
  obtain ⟨a1, d1, b1, bb1⟩ := rmat_bounds p hk
  obtain ⟨a2, d2, b2, bb2⟩ := rmat_bounds p hk'
  set X : GL (Fin 2) ℤ := B'⁻¹ * B with hX
  have hXm : X.val * rmat p k = rmat p k' := by
    rw [hX, Units.val_mul, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mul]
  have e := fun i j => congrFun (congrFun hXm i) j
  have e00 := e 0 0
  have e10 := e 1 0
  have e01 := e 0 1
  have e11 := e 1 1
  simp only [rmat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const,
    mul_zero, add_zero] at e00 e10 e01 e11
  have hx10 : X.val 1 0 = 0 := by
    rcases mul_eq_zero.1 e10 with h0 | h0
    · exact h0
    · omega
  have hdet : X.val 0 0 * X.val 1 1 = 1 ∨ X.val 0 0 * X.val 1 1 = -1 := by
    have h1 := det_cases X
    rw [Matrix.det_fin_two, hx10, mul_zero, sub_zero] at h1
    exact h1
  have hx00 : X.val 0 0 = 1 := by
    rcases isUnit_or_neg hdet with h0 | h0
    · exact h0
    · rw [h0] at e00; omega
  have hx11 : X.val 1 1 = 1 := by
    rcases isUnit_or_neg (by rw [mul_comm] at hdet; exact hdet) with h0 | h0
    · exact h0
    · rw [hx10, h0] at e11; simp at e11; omega
  rw [hx00, one_mul] at e00
  rw [hx10, hx11, zero_mul, zero_add, one_mul] at e11
  rw [hx00, one_mul] at e01
  have hx01 : X.val 0 1 = 0 := by
    rcases lt_trichotomy (X.val 0 1) 0 with h0 | h0 | h0
    · have : X.val 0 1 * rd p k ≤ -rd p k := by nlinarith
      omega
    · exact h0
    · have : rd p k ≤ X.val 0 1 * rd p k := by nlinarith
      omega
  rw [hx01, zero_mul, add_zero] at e01
  constructor
  · have hp2 := hp.out.two_le
    simp only [ra, rb] at e00 e01
    split_ifs at e00 e01 with h1 h2 h2
    · rw [h1, h2]
    · omega
    · omega
    · exact_mod_cast e01
  · have hX1 : X = 1 := by
      apply Units.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hx00, hx01, hx10, hx11]
    rw [hX, inv_mul_eq_one] at hX1
    exact hX1.symm

end RH.BilliardBound
