import Vendor.Whole.Dec29.EichlerSelberg.PolyAction
import Vendor.Whole.Dec29.EichlerSelberg.TraceSwap

/-!
# Period polynomials: `W_w = ker(1 + S) ∩ ker(1 + U + U²)`, and `ker(1 + S) + ker(1 + U + U²) = V_w`

`S = (0 −1; 1 0)`, `U = (1 −1; 1 0)` act on `V_w` (`w` even) with `S² = U³ = 1` (`S² = U³ = −1` as matrices, and `−1`
acts trivially in even weight). The space of period polynomials is `W_w = A ∩ B`, `A = ker(1 + S)`, `B = ker(1 + U + U²)`.

**`sup_AB`**: for even `w ≥ 2`, `A + B = V_w`. A functional vanishing on `A + B` is `S`- and `U`-invariant
(`P − P|S ∈ A`, `P − P|U ∈ B`), hence invariant under `T = −US`, `P ↦ P(X + 1)`; so it kills every `X^k`, `k < w`
(the differences `(X + 1)^{k+1} − X^{k+1}`), and `X^w = 1|S`. This replaces Popa–Zagier's invariant inner product.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerSelberg

open Polynomial Matrix

/-- `S = (0 −1; 1 0)` over `ℂ`. -/
def Sc : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]
/-- `U = (1 −1; 1 0)` over `ℂ`. -/
def Uc : Matrix (Fin 2) (Fin 2) ℂ := !![1, -1; 1, 0]
/-- `T = (1 1; 0 1)` over `ℂ`. -/
def Tc : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]

theorem det_Sc : Sc.det = 1 := by simp [Sc, det_fin_two_of]
theorem det_Uc : Uc.det = 1 := by simp [Uc, det_fin_two_of]
theorem det_Tc : Tc.det = 1 := by simp [Tc, det_fin_two_of]
theorem det_neg_one : (-1 : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by simp [det_fin_two]

theorem Sc_mul_Sc : Sc * Sc = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Sc, Matrix.mul_apply, Fin.sum_univ_two]
theorem Uc_cube : Uc * Uc * Uc = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Uc, Matrix.mul_apply, Fin.sum_univ_two]
theorem Uc_mul_Sc : Uc * Sc = -Tc := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Uc, Sc, Tc, Matrix.mul_apply, Fin.sum_univ_two]

/-- `−M` acts as `(−1)^w M`. -/
theorem actL_neg (w : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) (P : ℂ[X]) :
    actL w (-M) P = ((-1 : ℂ) ^ w) • actL w M P := by
  rw [actL_apply, actL_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  simp only [Matrix.neg_apply, C_neg]
  have e1 : (-C (M 0 0) * X + -C (M 0 1)) ^ j = (-1) ^ j * (C (M 0 0) * X + C (M 0 1)) ^ j := by
    rw [← mul_pow]; ring
  have e2 : (-C (M 1 0) * X + -C (M 1 1)) ^ (w - j) = (-1) ^ (w - j) * (C (M 1 0) * X + C (M 1 1)) ^ (w - j) := by
    rw [← mul_pow]; ring
  rw [e1, e2, smul_eq_C_mul]
  have hw : ((-1 : ℂ[X]) ^ j * (-1) ^ (w - j)) = C ((-1 : ℂ) ^ w) := by
    rw [← pow_add, Nat.add_sub_cancel' hj']; simp
  calc C (P.coeff j) * ((-1) ^ j * (C (M 0 0) * X + C (M 0 1)) ^ j) *
        ((-1) ^ (w - j) * (C (M 1 0) * X + C (M 1 1)) ^ (w - j))
      = ((-1 : ℂ[X]) ^ j * (-1) ^ (w - j)) * (C (P.coeff j) * (C (M 0 0) * X + C (M 0 1)) ^ j *
        (C (M 1 0) * X + C (M 1 1)) ^ (w - j)) := by ring
    _ = _ := by rw [hw]

theorem actLT_neg_even (w : ℕ) (hw : Even w) (M : Matrix (Fin 2) (Fin 2) ℂ) : actLT w (-M) = actLT w M := by
  ext P : 1
  apply Subtype.ext
  simp only [actLT_coe, actL_neg, hw.neg_one_pow, one_smul]

theorem det_ne_zero_of_eq_one {M : Matrix (Fin 2) (Fin 2) ℂ} (h : M.det = 1) : M.det ≠ 0 := by rw [h]; exact one_ne_zero

/-- `S² = 1` on `V_w`, `w` even. -/
theorem S_sq (w : ℕ) (hw : Even w) : actLT w Sc ∘ₗ actLT w Sc = LinearMap.id := by
  rw [← actLT_mul w (det_ne_zero_of_eq_one det_Sc) (det_ne_zero_of_eq_one det_Sc), Sc_mul_Sc, actLT_neg_even w hw,
    actLT_one]

/-- `U³ = 1` on `V_w`, `w` even. -/
theorem U_cube (w : ℕ) (hw : Even w) : actLT w Uc ∘ₗ (actLT w Uc ∘ₗ actLT w Uc) = LinearMap.id := by
  have hU := det_ne_zero_of_eq_one det_Uc
  have hUU : (Uc * Uc).det ≠ 0 := by rw [det_mul, det_Uc, one_mul]; exact one_ne_zero
  rw [← actLT_mul w hU hU, ← actLT_mul w hUU hU, Uc_cube, actLT_neg_even w hw, actLT_one]

/-- `P|U|S = P|T = P(X + 1)` on `V_w`, `w` even. -/
theorem S_comp_U (w : ℕ) (hw : Even w) : actLT w Sc ∘ₗ actLT w Uc = actLT w Tc := by
  rw [← actLT_mul w (det_ne_zero_of_eq_one det_Uc) (det_ne_zero_of_eq_one det_Sc), Uc_mul_Sc, actLT_neg_even w hw]

theorem X_pow_mem {w k : ℕ} (hk : k ≤ w) : (X ^ k : ℂ[X]) ∈ degreeLT ℂ (w + 1) := by
  rw [mem_degreeLT, degree_X_pow]; exact_mod_cast Nat.lt_succ_of_le hk

/-- The monomial `X^k` in `V_w`. -/
def mono (w k : ℕ) (hk : k ≤ w) : degreeLT ℂ (w + 1) := ⟨X ^ k, X_pow_mem hk⟩

theorem actL_Tc_X_pow (w : ℕ) {k : ℕ} (hk : k ≤ w) : actL w Tc (X ^ k) = (X + 1) ^ k := by
  rw [actL_X_pow w Tc hk]; simp [Tc]

theorem actL_Sc_one (w : ℕ) : actL w Sc (X ^ 0) = X ^ w := by
  rw [actL_X_pow w Sc (Nat.zero_le w)]; simp [Sc]

/-- `A = ker(1 + S)`. -/
def Asub (w : ℕ) : Submodule ℂ (degreeLT ℂ (w + 1)) := LinearMap.ker (LinearMap.id + actLT w Sc)
/-- `B = ker(1 + U + U²)`. -/
def Bsub (w : ℕ) : Submodule ℂ (degreeLT ℂ (w + 1)) :=
  LinearMap.ker (LinearMap.id + actLT w Uc + actLT w Uc ∘ₗ actLT w Uc)

/-- Truncation `ℂ[X] → V_w`, the identity on `V_w`. -/
def trunc (w : ℕ) : ℂ[X] →ₗ[ℂ] degreeLT ℂ (w + 1) :=
  (degreeLTEquiv ℂ (w + 1)).symm.toLinearMap ∘ₗ LinearMap.pi (fun i : Fin (w + 1) => Polynomial.lcoeff ℂ i)

theorem trunc_of_mem (w : ℕ) {P : ℂ[X]} (h : P ∈ degreeLT ℂ (w + 1)) : trunc w P = ⟨P, h⟩ := by
  apply (degreeLTEquiv ℂ (w + 1)).injective
  ext i
  simp only [trunc, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.apply_symm_apply,
    LinearMap.pi_apply, lcoeff_apply]
  rfl

/-- **`ker(1 + S) + ker(1 + U + U²) = V_w`** for even `w ≥ 2`. -/
theorem sup_AB (w : ℕ) (hw : Even w) (hw0 : w ≠ 0) : Asub w ⊔ Bsub w = ⊤ := by
  by_contra h
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
  have hS : ∀ P, f (actLT w Sc P) = f P := by
    intro P
    have hm : P - actLT w Sc P ∈ Asub w := by
      have h2 := congrArg (fun F => F P) (S_sq w hw)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
      rw [Asub, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, map_sub, h2]; abel
    have := hf (Submodule.mem_sup_left hm)
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at this; exact this.symm
  have hU : ∀ P, f (actLT w Uc P) = f P := by
    intro P
    have hm : P - actLT w Uc P ∈ Bsub w := by
      have h3 := congrArg (fun F => F P) (U_cube w hw)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h3
      rw [Bsub, LinearMap.mem_ker]
      simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub, h3]
      abel
    have := hf (Submodule.mem_sup_right hm)
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at this; exact this.symm
  have hT : ∀ P, f (actLT w Tc P) = f P := by
    intro P
    rw [← S_comp_U w hw, LinearMap.comp_apply, hS, hU]
  -- the functional on polynomials
  set φ : ℂ[X] →ₗ[ℂ] ℂ := f ∘ₗ trunc w with hφ
  have hφm : ∀ k (hk : k ≤ w), φ (X ^ k) = f (mono w k hk) := fun k hk => by
    simp only [hφ, LinearMap.comp_apply, trunc_of_mem w (X_pow_mem hk)]; rfl
  have hX : ∀ k, k < w → φ (X ^ k) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hk1 : k + 1 ≤ w := hk
      have hTk : φ ((X + 1) ^ (k + 1)) = φ (X ^ (k + 1)) := by
        have e : actLT w Tc (mono w (k + 1) hk1) = trunc w ((X + 1) ^ (k + 1)) := by
          have hm : (X + 1 : ℂ[X]) ^ (k + 1) ∈ degreeLT ℂ (w + 1) := by
            rw [← actL_Tc_X_pow w hk1]; exact actL_mem w Tc _
          rw [trunc_of_mem w hm]
          apply Subtype.ext
          rw [actLT_coe]; exact actL_Tc_X_pow w hk1
        rw [hφm (k + 1) hk1, ← hT, e]; rfl
      rw [add_pow, map_sum, Finset.sum_range_succ, Finset.sum_range_succ] at hTk
      have hrest : ∑ x ∈ Finset.range k, φ (X ^ x * 1 ^ (k + 1 - x) * ((k + 1).choose x : ℂ[X])) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj' := Finset.mem_range.1 hj
        rw [one_pow, mul_one, ← C_eq_natCast, mul_comm, ← smul_eq_C_mul, map_smul, ih j hj' (by omega), smul_zero]
      rw [hrest, zero_add] at hTk
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, Nat.choose_succ_self_right] at hTk
      rw [← C_eq_natCast, mul_comm, ← smul_eq_C_mul, map_smul, smul_eq_mul] at hTk
      have : ((k + 1 : ℕ) : ℂ) * φ (X ^ k) = 0 := by linear_combination hTk
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 (by exact_mod_cast Nat.succ_ne_zero k)
      · exact h0
  -- and `X^w = 1|S`
  have hXw : f (mono w w le_rfl) = 0 := by
    have e : mono w w le_rfl = actLT w Sc (mono w 0 (Nat.zero_le w)) := by
      apply Subtype.ext; rw [actLT_coe]; exact (actL_Sc_one w).symm
    rw [e, hS, ← hφm 0 (Nat.zero_le w)]
    exact hX 0 (Nat.pos_of_ne_zero hw0)
  apply hf0
  refine (monoBasis (w + 1)).ext fun i => ?_
  have hb : monoBasis (w + 1) i = mono w i (Nat.lt_succ_iff.1 i.2) := Subtype.ext (monoBasis_coe _ i)
  rw [hb, LinearMap.zero_apply]
  rcases Nat.lt_or_ge (i : ℕ) w with hi | hi
  · rw [← hφm i (Nat.lt_succ_iff.1 i.2)]; exact hX i hi
  · have hiw : (i : ℕ) = w := le_antisymm (Nat.lt_succ_iff.1 i.2) hi
    have : mono w i (Nat.lt_succ_iff.1 i.2) = mono w w le_rfl := by simp only [mono, hiw]
    rw [this, hXw]

end RH.EichlerSelberg
