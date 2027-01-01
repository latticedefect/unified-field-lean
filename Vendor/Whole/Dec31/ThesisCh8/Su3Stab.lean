import Mathlib
import Vendor.Whole.Dec31.ThesisCh8.DerOct
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 8 (September text), §8.1.2: `Stab_{G₂}(e₇) = su(3)` at the level of Lie algebras

Tom, 2027-01-01: "work on the remaining open items". Work list item #3.

**Searched first.** No `su(3)` Lie algebra and no complex structure on `{1, e₇}^⊥` in the tree beyond
`RH.ThesisCh8.colour_complex_structure` (`J_e² = −1`) and `colour_frame`. `DerOct` gives `stab` (the derivations killing `e₇`)
of dimension 8.

**What is proved here.**
* **`Jm`**, the matrix of left multiplication by `e₇` (`Jm_is_left_mul`), is a complex structure: `Jm² = −1` (`Jm_sq`).
* **`su3Q`**: the `8 × 8` rational matrices that kill `1` and `e₇`, are skew (anti-Hermitian), commute with `Jm` (complex
  linear on the complex 3-space `({1, e₇}^⊥, Jm)`) and have `tr(Jm A) = 0` (complex trace zero): the compact form `su(3)` of
  that complex 3-space, as rational matrices.
* **`stab_eq_su3`**: **the derivations of `𝕆` that kill `e₇` are exactly `su3Q`.** So `Stab_{G₂}(e₇)` has Lie algebra
  `su(3)`, acting on the three complex colour directions `{e₁, e₆}, {e₂, e₅}, {e₃, e₄}` (`colour_frame`): the chapter's
  §8.1.2 at the level of Lie algebras, on the tree's multiplication. `finrank_su3Q = 8`.

**Method.** `stab ≤ su3Q`: each of the eight basis derivations `derB k`, `k < 8`, satisfies the conditions (kernel, over `ℤ`),
and a derivation killing `e₇` is their combination (`der_coord_injective`). `finrank su3Q ≤ 8`: the conditions have rank 56;
an element with zero coordinates `coordF 0 … 7` is zero, entry by entry, by explicit linear combinations of the conditions
(Sage, denominators 2). Equal dimensions give equality.
-/

set_option autoImplicit false

namespace RH.ThesisCh8.Sept

open Matrix RH.Connect.Octavians

/-- Left multiplication by `e₇`. -/
def Jm : Matrix (Fin 8) (Fin 8) ℚ := !![0, 0, 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0]

theorem Jm_is_left_mul (x : Fin 8 → ℚ) : Jm *ᵥ x = omulV (bv 7) x := by
  funext k; fin_cases k <;> simp [Jm, omulV, toV, ofV, bv, Oct.mul, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]

theorem Jm_sq : Jm * Jm = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Jm, Matrix.mul_apply, Fin.sum_univ_eight, Matrix.one_apply]

/-- **The compact `su(3)` of the complex 3-space `({1, e₇}^⊥, Jm)`.** -/
def su3Q : Submodule ℚ (Matrix (Fin 8) (Fin 8) ℚ) where
  carrier := {A | (∀ i, A i 0 = 0) ∧ (∀ i, A i 7 = 0) ∧ (∀ i j, A i j + A j i = 0) ∧ A * Jm = Jm * A ∧
    (Jm * A).trace = 0}
  add_mem' := by
    rintro A B ⟨a0, a7, as, aJ, atr⟩ ⟨b0, b7, bs, bJ, btr⟩
    refine ⟨fun i => by simp [a0, b0], fun i => by simp [a7, b7], fun i j => ?_, ?_, ?_⟩
    · simp only [Matrix.add_apply]; linarith [as i j, bs i j]
    · rw [Matrix.add_mul, Matrix.mul_add, aJ, bJ]
    · rw [Matrix.mul_add, Matrix.trace_add, atr, btr, add_zero]
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl, fun _ _ => by simp, by simp, by simp⟩
  smul_mem' := by
    rintro c A ⟨a0, a7, as, aJ, atr⟩
    refine ⟨fun i => by simp [a0], fun i => by simp [a7], fun i j => ?_, ?_, ?_⟩
    · simp only [Matrix.smul_apply, smul_eq_mul]; rw [← mul_add, as i j, mul_zero]
    · rw [Matrix.smul_mul, Matrix.mul_smul, aJ]
    · rw [Matrix.mul_smul, Matrix.trace_smul, atr, smul_zero]

/-- The integer `Jm`. -/
def JmZ : Matrix (Fin 8) (Fin 8) ℤ := !![0, 0, 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0, 0, 0]

set_option maxRecDepth 100000 in
theorem derBZ_su3 : ∀ k : Fin 14, (k : ℕ) < 8 →
    (∀ i, derBZ k i 0 = 0) ∧ (∀ i, derBZ k i 7 = 0) ∧ (∀ i j, derBZ k i j + derBZ k j i = 0) ∧
      derBZ k * JmZ = JmZ * derBZ k ∧ (JmZ * derBZ k).trace = 0 := by
  decide +kernel

theorem Jm_cast : Jm = JmZ.map (Int.cast : ℤ → ℚ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Jm, JmZ]

theorem derB_su3 (k : Fin 14) (hk : (k : ℕ) < 8) : derB k ∈ su3Q := by
  obtain ⟨h0, h7, hs, hJ, htr⟩ := derBZ_su3 k hk
  refine ⟨fun i => by simp [derB, h0 i], fun i => by simp [derB, h7 i], fun i j => ?_, ?_, ?_⟩
  · simp only [derB, Matrix.map_apply]; exact_mod_cast hs i j
  · rw [Jm_cast]; ext i j
    simp only [derB, Matrix.mul_apply, Matrix.map_apply]
    exact_mod_cast congrFun (congrFun hJ i) j
  · rw [Jm_cast]
    simp only [derB, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply]
    have := htr
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] at this
    exact_mod_cast this

/-- **`stab ≤ su3Q`**: a derivation killing `e₇` is a combination of the first eight basis derivations. -/
theorem stab_le_su3 : stab ≤ su3Q := by
  intro D hD
  have hE : D - ∑ l, coordF l D • derB l = 0 := by
    refine der_coord_injective _ (Submodule.sub_mem _ hD.1 (Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (derB_mem l))) fun l => ?_
    have : coordF l (∑ k, coordF k D • derB k) = ∑ k, coordF k D * coordF l (derB k) := by
      simp [coordF, Matrix.sum_apply]
    simp only [coordF] at this ⊢
    rw [Matrix.sub_apply, this]
    have h := fun k => coordF_derB l k
    simp only [coordF] at h
    simp [h]
  rw [sub_eq_zero.1 hE]
  refine Submodule.sum_mem _ fun l _ => ?_
  by_cases hl : (l : ℕ) < 8
  · exact Submodule.smul_mem _ _ (derB_su3 l hl)
  · have h7 := coord_e7 l (by omega)
    have : coordF l D = 0 := by
      have := congrFun hD.2 (coordIx l).1
      simp only [coordF, h7]; exact this
    rw [this, zero_smul]; exact Submodule.zero_mem _

set_option maxHeartbeats 0 in
/-- **An element of `su3Q` with zero coordinates is zero.** -/
theorem su3_coord_injective (A : Matrix (Fin 8) (Fin 8) ℚ) (hA : A ∈ su3Q)
    (hc : ∀ l : Fin 8, coordF (Fin.castLE (by norm_num) l) A = 0) : A = 0 := by
  obtain ⟨hz0, hz7, hsk, hJJ, htrr⟩ := hA
  have h0 : A 0 0 = 0 := hz0 0
  have h1 : A 1 0 = 0 := hz0 1
  have h2 : A 2 0 = 0 := hz0 2
  have h3 : A 3 0 = 0 := hz0 3
  have h4 : A 4 0 = 0 := hz0 4
  have h5 : A 5 0 = 0 := hz0 5
  have h6 : A 6 0 = 0 := hz0 6
  have h7 : A 7 0 = 0 := hz0 7
  have h8 : A 0 7 = 0 := hz7 0
  have h9 : A 1 7 = 0 := hz7 1
  have h10 : A 2 7 = 0 := hz7 2
  have h11 : A 3 7 = 0 := hz7 3
  have h12 : A 4 7 = 0 := hz7 4
  have h13 : A 5 7 = 0 := hz7 5
  have h14 : A 6 7 = 0 := hz7 6
  have h15 : A 7 7 = 0 := hz7 7
  have h16 : A 0 1 + A 1 0 = 0 := hsk 0 1
  have h17 : A 0 2 + A 2 0 = 0 := hsk 0 2
  have h18 : A 0 3 + A 3 0 = 0 := hsk 0 3
  have h19 : A 0 4 + A 4 0 = 0 := hsk 0 4
  have h20 : A 0 5 + A 5 0 = 0 := hsk 0 5
  have h21 : A 0 6 + A 6 0 = 0 := hsk 0 6
  have h22 : A 1 1 + A 1 1 = 0 := hsk 1 1
  have h23 : A 1 2 + A 2 1 = 0 := hsk 1 2
  have h24 : A 1 3 + A 3 1 = 0 := hsk 1 3
  have h25 : A 1 4 + A 4 1 = 0 := hsk 1 4
  have h26 : A 1 5 + A 5 1 = 0 := hsk 1 5
  have h27 : A 1 6 + A 6 1 = 0 := hsk 1 6
  have h28 : A 1 7 + A 7 1 = 0 := hsk 1 7
  have h29 : A 2 2 + A 2 2 = 0 := hsk 2 2
  have h30 : A 2 3 + A 3 2 = 0 := hsk 2 3
  have h31 : A 2 4 + A 4 2 = 0 := hsk 2 4
  have h32 : A 2 5 + A 5 2 = 0 := hsk 2 5
  have h33 : A 2 6 + A 6 2 = 0 := hsk 2 6
  have h34 : A 2 7 + A 7 2 = 0 := hsk 2 7
  have h35 : A 3 3 + A 3 3 = 0 := hsk 3 3
  have h36 : A 3 4 + A 4 3 = 0 := hsk 3 4
  have h37 : A 3 5 + A 5 3 = 0 := hsk 3 5
  have h38 : A 3 6 + A 6 3 = 0 := hsk 3 6
  have h39 : A 3 7 + A 7 3 = 0 := hsk 3 7
  have h40 : A 4 4 + A 4 4 = 0 := hsk 4 4
  have h41 : A 4 5 + A 5 4 = 0 := hsk 4 5
  have h42 : A 4 6 + A 6 4 = 0 := hsk 4 6
  have h43 : A 4 7 + A 7 4 = 0 := hsk 4 7
  have h44 : A 5 5 + A 5 5 = 0 := hsk 5 5
  have h45 : A 5 6 + A 6 5 = 0 := hsk 5 6
  have h46 : A 5 7 + A 7 5 = 0 := hsk 5 7
  have h47 : A 6 6 + A 6 6 = 0 := hsk 6 6
  have h48 : A 6 7 + A 7 6 = 0 := hsk 6 7
  have h49 : (1) * A 1 5 + (-1) * A 6 2 = 0 := by
    have := congrFun (congrFun hJJ 1) 2
    simp [Matrix.mul_apply, Fin.sum_univ_eight, Jm] at this
    linarith
  have h50 : (1) * A 1 4 + (-1) * A 6 3 = 0 := by
    have := congrFun (congrFun hJJ 1) 3
    simp [Matrix.mul_apply, Fin.sum_univ_eight, Jm] at this
    linarith
  have h51 : (-1) * A 1 3 + (-1) * A 6 4 = 0 := by
    have := congrFun (congrFun hJJ 1) 4
    simp [Matrix.mul_apply, Fin.sum_univ_eight, Jm] at this
    linarith
  have h52 : (-1) * A 1 2 + (-1) * A 6 5 = 0 := by
    have := congrFun (congrFun hJJ 1) 5
    simp [Matrix.mul_apply, Fin.sum_univ_eight, Jm] at this
    linarith
  have h53 : (1) * A 2 4 + (1) * A 5 3 = 0 := by
    have := congrFun (congrFun hJJ 2) 3
    simp [Matrix.mul_apply, Fin.sum_univ_eight, Jm] at this
    linarith
  have h54 : (-1) * A 2 3 + (1) * A 5 4 = 0 := by
    have := congrFun (congrFun hJJ 2) 4
    simp [Matrix.mul_apply, Fin.sum_univ_eight, Jm] at this
    linarith
  have h55 : (1) * A 0 7 + (-1) * A 1 6 + (1) * A 2 5 + (1) * A 3 4 + (-1) * A 4 3 + (-1) * A 5 2 + (1) * A 6 1 + (-1) * A 7 0 = 0 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_eight, Jm] at htrr
    linarith
  have h56 : A 1 2 = 0 := hc 0
  have h57 : A 1 3 = 0 := hc 1
  have h58 : A 1 4 = 0 := hc 2
  have h59 : A 1 5 = 0 := hc 3
  have h60 : A 1 6 = 0 := hc 4
  have h61 : A 2 3 = 0 := hc 5
  have h62 : A 2 4 = 0 := hc 6
  have h63 : A 2 5 = 0 := hc 7
  have e00 : A 0 0 = 0 := by linear_combination (1) * h0
  have e01 : A 0 1 = 0 := by linear_combination (-1) * h1 + (1) * h16
  have e02 : A 0 2 = 0 := by linear_combination (-1) * h2 + (1) * h17
  have e03 : A 0 3 = 0 := by linear_combination (-1) * h3 + (1) * h18
  have e04 : A 0 4 = 0 := by linear_combination (-1) * h4 + (1) * h19
  have e05 : A 0 5 = 0 := by linear_combination (-1) * h5 + (1) * h20
  have e06 : A 0 6 = 0 := by linear_combination (-1) * h6 + (1) * h21
  have e07 : A 0 7 = 0 := by linear_combination (1) * h8
  have e10 : A 1 0 = 0 := by linear_combination (1) * h1
  have e11 : A 1 1 = 0 := by linear_combination (1/2) * h22
  have e12 : A 1 2 = 0 := by linear_combination (1) * h56
  have e13 : A 1 3 = 0 := by linear_combination (1) * h57
  have e14 : A 1 4 = 0 := by linear_combination (1) * h58
  have e15 : A 1 5 = 0 := by linear_combination (1) * h59
  have e16 : A 1 6 = 0 := by linear_combination (1) * h60
  have e17 : A 1 7 = 0 := by linear_combination (1) * h9
  have e20 : A 2 0 = 0 := by linear_combination (1) * h2
  have e21 : A 2 1 = 0 := by linear_combination (1) * h23 + (-1) * h56
  have e22 : A 2 2 = 0 := by linear_combination (1/2) * h29
  have e23 : A 2 3 = 0 := by linear_combination (1) * h61
  have e24 : A 2 4 = 0 := by linear_combination (1) * h62
  have e25 : A 2 5 = 0 := by linear_combination (1) * h63
  have e26 : A 2 6 = 0 := by linear_combination (1) * h33 + (1) * h49 + (-1) * h59
  have e27 : A 2 7 = 0 := by linear_combination (1) * h10
  have e30 : A 3 0 = 0 := by linear_combination (1) * h3
  have e31 : A 3 1 = 0 := by linear_combination (1) * h24 + (-1) * h57
  have e32 : A 3 2 = 0 := by linear_combination (1) * h30 + (-1) * h61
  have e33 : A 3 3 = 0 := by linear_combination (1/2) * h35
  have e34 : A 3 4 = 0 := by linear_combination (1/2) * h7 + (-1/2) * h8 + (-1/2) * h27 + (1/2) * h32 + (1/2) * h36 + (1/2) * h55 + (1) * h60 + (-1) * h63
  have e35 : A 3 5 = 0 := by linear_combination (1) * h37 + (-1) * h53 + (1) * h62
  have e36 : A 3 6 = 0 := by linear_combination (1) * h38 + (1) * h50 + (-1) * h58
  have e37 : A 3 7 = 0 := by linear_combination (1) * h11
  have e40 : A 4 0 = 0 := by linear_combination (1) * h4
  have e41 : A 4 1 = 0 := by linear_combination (1) * h25 + (-1) * h58
  have e42 : A 4 2 = 0 := by linear_combination (1) * h31 + (-1) * h62
  have e43 : A 4 3 = 0 := by linear_combination (-1/2) * h7 + (1/2) * h8 + (1/2) * h27 + (-1/2) * h32 + (1/2) * h36 + (-1/2) * h55 + (-1) * h60 + (1) * h63
  have e44 : A 4 4 = 0 := by linear_combination (1/2) * h40
  have e45 : A 4 5 = 0 := by linear_combination (1) * h41 + (-1) * h54 + (-1) * h61
  have e46 : A 4 6 = 0 := by linear_combination (1) * h42 + (1) * h51 + (1) * h57
  have e47 : A 4 7 = 0 := by linear_combination (1) * h12
  have e50 : A 5 0 = 0 := by linear_combination (1) * h5
  have e51 : A 5 1 = 0 := by linear_combination (1) * h26 + (-1) * h59
  have e52 : A 5 2 = 0 := by linear_combination (1) * h32 + (-1) * h63
  have e53 : A 5 3 = 0 := by linear_combination (1) * h53 + (-1) * h62
  have e54 : A 5 4 = 0 := by linear_combination (1) * h54 + (1) * h61
  have e55 : A 5 5 = 0 := by linear_combination (1/2) * h44
  have e56 : A 5 6 = 0 := by linear_combination (1) * h45 + (1) * h52 + (1) * h56
  have e57 : A 5 7 = 0 := by linear_combination (1) * h13
  have e60 : A 6 0 = 0 := by linear_combination (1) * h6
  have e61 : A 6 1 = 0 := by linear_combination (1) * h27 + (-1) * h60
  have e62 : A 6 2 = 0 := by linear_combination (-1) * h49 + (1) * h59
  have e63 : A 6 3 = 0 := by linear_combination (-1) * h50 + (1) * h58
  have e64 : A 6 4 = 0 := by linear_combination (-1) * h51 + (-1) * h57
  have e65 : A 6 5 = 0 := by linear_combination (-1) * h52 + (-1) * h56
  have e66 : A 6 6 = 0 := by linear_combination (1/2) * h47
  have e67 : A 6 7 = 0 := by linear_combination (1) * h14
  have e70 : A 7 0 = 0 := by linear_combination (1) * h7
  have e71 : A 7 1 = 0 := by linear_combination (-1) * h9 + (1) * h28
  have e72 : A 7 2 = 0 := by linear_combination (-1) * h10 + (1) * h34
  have e73 : A 7 3 = 0 := by linear_combination (-1) * h11 + (1) * h39
  have e74 : A 7 4 = 0 := by linear_combination (-1) * h12 + (1) * h43
  have e75 : A 7 5 = 0 := by linear_combination (-1) * h13 + (1) * h46
  have e76 : A 7 6 = 0 := by linear_combination (-1) * h14 + (1) * h48
  have e77 : A 7 7 = 0 := by linear_combination (1) * h15
  ext a b
  fin_cases a <;> fin_cases b <;> simp [e00, e01, e02, e03, e04, e05, e06, e07, e10, e11, e12, e13, e14, e15, e16, e17,
    e20, e21, e22, e23, e24, e25, e26, e27, e30, e31, e32, e33, e34, e35, e36, e37, e40, e41, e42, e43, e44, e45, e46, e47,
    e50, e51, e52, e53, e54, e55, e56, e57, e60, e61, e62, e63, e64, e65, e66, e67, e70, e71, e72, e73, e74, e75, e76, e77]

theorem finrank_su3Q_le : Module.finrank ℚ su3Q ≤ 8 := by
  let Φ : su3Q →ₗ[ℚ] (Fin 8 → ℚ) :=
    { toFun := fun A l => coordF (Fin.castLE (by norm_num) l) A.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective Φ := by
    intro A B h
    have h0 : (A - B : su3Q).1 = 0 := su3_coord_injective _ (A - B).2 fun l => by
      have := congrFun h l
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, coordF] at this
      simp only [coordF, Submodule.coe_sub, Matrix.sub_apply, this, sub_self]
    exact sub_eq_zero.1 (Subtype.ext h0)
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- **`Stab_{G₂}(e₇) = su(3)`, as Lie algebras of matrices.** -/
theorem stab_eq_su3 : stab = su3Q :=
  Submodule.eq_of_le_of_finrank_le stab_le_su3 (by rw [finrank_stab]; exact finrank_su3Q_le)

theorem finrank_su3Q : Module.finrank ℚ su3Q = 8 := by rw [← stab_eq_su3, finrank_stab]

end RH.ThesisCh8.Sept
