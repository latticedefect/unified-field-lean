import Vendor.Whole.Dec31.WavePowers.SymUnitary

/-!
# The product of two symmetric powers, and when it is irreducible

Third file of `WavePowers`. No hypothesis here.

* `kr`, `pairRep`: `Sym^m ⊗ Sym^n` of two links, unitary, of size `(m + 1)(n + 1)`.
* `exists_mix`: let a group act on two planes, by matrices of `SU(2)`, and let `h` be diagonal in both with eigenvalues `z, z̄` and `w, w̄`. If `g₁` has no zero entry in the first and `g₂` none in the second, then one of `g₁ hⁿ g₂`, `n = 0, …, 4`, has none in both: each of four entries vanishes for at most one `n`.
* **`pair_simple`**: if the group is irreducible on each plane, with enough elements of nonzero trace, and some element has `z^(2k) w^(2l) ≠ 1` for all small `(k, l) ≠ (0, 0)`, then `Sym^m ⊗ Sym^n` is irreducible.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WavePowers

open Matrix Finset
open RH.SymPower RH.GLnGalois RH.GLnGalois.GeneralLinearForms.MainStatements₂ RH.DistinctWaves
open scoped ComplexConjugate

/-! ## 1. Products of matrices -/

/-- The Kronecker product, on `Fin (a * b)`. -/
def kr {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℂ) (B : Matrix (Fin b) (Fin b) ℂ) : Matrix (Fin (a * b)) (Fin (a * b)) ℂ := fun i j =>
  A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 * B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2

section kr
variable {a b : ℕ} (A A' : Matrix (Fin a) (Fin a) ℂ) (B B' : Matrix (Fin b) (Fin b) ℂ)

theorem kr_mul : kr (A * A') (B * B') = kr A B * kr A' B' := by
  ext i j
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [kr, Equiv.symm_apply_apply, Matrix.mul_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

theorem kr_diag (D : Fin a → ℂ) (D' : Fin b → ℂ) : kr (diagonal D) (diagonal D') = diagonal fun i => D (finProdFinEquiv.symm i).1 * D' (finProdFinEquiv.symm i).2 := by
  ext i j
  rw [kr, diagonal_apply, diagonal_apply, diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
    · have h2 : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := fun h2 => h (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

theorem kr_one : kr (1 : Matrix (Fin a) (Fin a) ℂ) (1 : Matrix (Fin b) (Fin b) ℂ) = 1 := by
  rw [← diagonal_one, ← diagonal_one, kr_diag, ← diagonal_one]; simp

theorem kr_star : star (kr A B) = kr (star A) (star B) := by
  ext i j
  simp only [Matrix.star_apply, kr, star_mul']

theorem kr_trace : (kr A B).trace = A.trace * B.trace := by
  rw [Matrix.trace, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Matrix.trace, Matrix.trace, Finset.sum_mul_sum]
  simp only [Matrix.diag_apply, kr, Equiv.symm_apply_apply]
end kr

/-- **`Sym^m` of the first link times `Sym^n` of the second.** -/
def pairRep (m n : ℕ) : UnitaryRep (∀ _ : Fin 2, ComplexUnitaryGroup₂ 2) ((m + 1) * (n + 1)) where
  toFun U := ⟨kr (um m (U 0).val) (um n (U 1).val), by
    have h : ∀ (k : ℕ) (V : ComplexUnitaryGroup₂ 2), um k V.val * star (um k V.val) = 1 := fun k V => Matrix.mem_unitaryGroup_iff.1 (usym k V).2
    rw [Matrix.mem_unitaryGroup_iff, kr_star, ← kr_mul, h, h, kr_one]⟩
  map_one' := Subtype.ext (by
    show kr (um m 1) (um n 1) = 1
    rw [um_one, um_one, kr_one])
  map_mul' U V := Subtype.ext (by
    show kr (um m ((U 0).val * (V 0).val)) (um n ((U 1).val * (V 1).val)) = kr _ _ * kr _ _
    rw [um_mul, um_mul, kr_mul])
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
    have h : ∀ (k : ℕ) (l : Fin 2) (a b : Fin (k + 1)), Continuous fun U : Fin 2 → ComplexUnitaryGroup₂ 2 => um k (U l).val a b := fun k l a b =>
      ((continuous_subtype_val.comp ((usym k).continuous.comp (continuous_apply l))).matrix_elem a b)
    exact (h m 0 _ _).mul (h n 1 _ _)

theorem pairRep_val (m n : ℕ) (U : Fin 2 → ComplexUnitaryGroup₂ 2) : (pairRep m n U).val = kr (um m (U 0).val) (um n (U 1).val) := rfl

/-- The power sums of the eigenvalues multiply. -/
theorem pair_powerSum (m n : ℕ) (U : Fin 2 → ComplexUnitaryGroup₂ 2) (j : ℕ) :
    powerSum j (unitaryMatrixEigenvalues (pairRep m n U)) = powerSum j (unitaryMatrixEigenvalues (usym m (U 0))) * powerSum j (unitaryMatrixEigenvalues (usym n (U 1))) := by
  rw [powerSum_eigenvalues, powerSum_eigenvalues, powerSum_eigenvalues, ← map_pow, ← map_pow, ← map_pow, pairRep_val, kr_trace]; rfl

theorem powerSum_mul (j : ℕ) (a b : Multiset ℂ) : powerSum j (a.bind fun x => b.map fun y => x * y) = powerSum j a * powerSum j b := by
  unfold powerSum
  rw [Multiset.map_bind, Multiset.sum_bind]
  simp only [Multiset.map_map, Function.comp_def, mul_pow, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]

/-- The eigenvalues of the product are the products of the eigenvalues. -/
theorem pair_eigenvalues (m n : ℕ) (U : Fin 2 → ComplexUnitaryGroup₂ 2) :
    unitaryMatrixEigenvalues (pairRep m n U) = (unitaryMatrixEigenvalues (usym m (U 0))).bind fun x => (unitaryMatrixEigenvalues (usym n (U 1))).map fun y => x * y :=
  eq_of_powerSum fun j => by rw [pair_powerSum, powerSum_mul]

/-! ## 2. One element with no zero in a row and a column -/

/-- **A criterion.** One matrix diagonal with different entries, one with no zero in the row and in the column of one place. -/
theorem simple_of_top {Γ : Type} {d : ℕ} {M : Γ → Matrix (Fin d) (Fin d) ℂ} {h g : Γ} {D : Fin d → ℂ} (hM : M h = diagonal D) (hD : Function.Injective D) (t : Fin d) (h1 : ∀ i, M g t i ≠ 0) (h2 : ∀ i, M g i t ≠ 0) : Simple M := by
  refine ⟨t.pos, fun V hV => ?_⟩
  have hdiag : ∀ x ∈ V, diagonal D *ᵥ x ∈ V := fun x hx => by have := hV h x hx; rwa [hM] at this
  by_cases h0 : V = ⊥
  · exact .inl h0
  right
  obtain ⟨x, hx, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hxne
  have single : ∀ {k : Fin d} {c : ℂ}, c ≠ 0 → Pi.single k c ∈ V → Pi.single k (1 : ℂ) ∈ V := fun {k c} hc h => by
    have := V.smul_mem c⁻¹ h
    rwa [← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ hc] at this
  have e1 := single hj (coord_mem hD hdiag hx j)
  have e2 : Pi.single t (1 : ℂ) ∈ V := by
    have h3 := coord_mem hD hdiag (hV g _ e1) t
    simp only [Matrix.mulVec_single_one, Matrix.col_apply] at h3
    exact single (h1 j) h3
  have e3 : ∀ i, Pi.single i (1 : ℂ) ∈ V := fun i => by
    have h3 := coord_mem hD hdiag (hV g _ e2) i
    simp only [Matrix.mulVec_single_one, Matrix.col_apply] at h3
    exact single (h2 i) h3
  refine Submodule.eq_top_iff'.2 fun y => ?_
  rw [← Finset.univ_sum_single y]
  refine V.sum_mem fun i _ => ?_
  have := V.smul_mem (y i) (e3 i)
  rwa [← Pi.single_smul, smul_eq_mul, mul_one] at this

/-! ## 3. The eigenbasis of one element -/

/-- `ρ x` in the basis `P`. -/
def gam {Γ : Type} [Group Γ] [TopologicalSpace Γ] (ρ : UnitaryRep Γ 2) (P : Matrix (Fin 2) (Fin 2) ℂ) (x : Γ) : Matrix (Fin 2) (Fin 2) ℂ := star P * (ρ x).val * P

section frame
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {ρ : UnitaryRep Γ 2} {P : Matrix (Fin 2) (Fin 2) ℂ}

theorem gam_mul (hP : P * star P = 1) (x y : Γ) : gam ρ P (x * y) = gam ρ P x * gam ρ P y := by
  have e : (ρ (x * y)).val = (ρ x).val * (ρ y).val := congrArg Subtype.val (map_mul ρ x y)
  simp only [gam, e]
  calc star P * ((ρ x).val * (ρ y).val) * P = star P * ((ρ x).val * 1 * (ρ y).val) * P := by rw [mul_one]
    _ = _ := by rw [← hP]; simp only [mul_assoc]

theorem gam_det (hP' : star P * P = 1) (hdet : ∀ x, (ρ x).val.det = 1) (x : Γ) : (gam ρ P x).det = 1 := by
  have h1 : (star P).det * P.det = 1 := by rw [← det_mul, hP', Matrix.det_one]
  simp only [gam, det_mul, hdet, mul_one]; exact h1

theorem gam_ent (hP : P * star P = 1) (hP' : star P * P = 1) (hdet : ∀ x, (ρ x).val.det = 1) (x : Γ) : gam ρ P x 1 1 = conj (gam ρ P x 0 0) ∧ gam ρ P x 1 0 = -conj (gam ρ P x 0 1) := by
  refine su_entries ?_ (gam_det hP' hdet x)
  have e : star (gam ρ P x) = star P * star (ρ x).val * P := by simp only [gam, star_mul, star_star, mul_assoc]
  rw [e]
  calc gam ρ P x * (star P * star (ρ x).val * P) = star P * ((ρ x).val * (P * star P) * star (ρ x).val) * P := by simp only [gam, mul_assoc]
    _ = 1 := by rw [hP, mul_one, Matrix.mem_unitaryGroup_iff.1 (ρ x).2, mul_one, hP']

/-- **The eigenbasis of `h`, and an element with no zero entry in it.** -/
theorem frame (hs : Simple fun x => (ρ x).val) (hdet : ∀ x, (ρ x).val.det = 1) (hg : Generic fun x => (ρ x).val.trace) (h : Γ) :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ), P * star P = 1 ∧ star P * P = 1 ∧ gam ρ P h = !![z, 0; 0, conj z] ∧ z + conj z = (ρ h).val.trace ∧ z * conj z = 1 ∧ ∃ g, gam ρ P g 0 0 ≠ 0 ∧ gam ρ P g 0 1 ≠ 0 := by
  obtain ⟨P, z, hP1, hP2, hD, ht, hn⟩ := su_diag (Matrix.mem_unitaryGroup_iff.1 (ρ h).2) (hdet h)
  refine ⟨P, z, hP1, hP2, hD, ht, hn, ?_⟩
  have γent := gam_ent hP1 hP2 hdet
  have γtr : ∀ x, (gam ρ P x).trace = (ρ x).val.trace := fun x => by simp only [gam]; rw [Matrix.trace_mul_comm, ← mul_assoc, hP1, one_mul]
  have hsγ : Simple (gam ρ P) := simple_conj (Q := P) (Q' := star P) hP1 hP2 (fun _ => rfl) hs
  have h01 : ∃ x, gam ρ P x 0 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    have h10 : ∀ x, gam ρ P x 1 0 = 0 := fun x => by rw [(γent x).2, hc, map_zero, neg_zero]
    rcases hsγ.2 (Submodule.span ℂ {Pi.single 0 1}) (fun x y hy => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      refine Submodule.mem_span_singleton.2 ⟨c * gam ρ P x 0 0, ?_⟩
      rw [Matrix.mulVec_smul, Matrix.mulVec_single_one]
      funext i
      fin_cases i <;> simp [Matrix.col_apply, h10]) with h1 | h1
    · have := congrFun (Submodule.span_singleton_eq_bot.1 h1) 0
      simp at this
    · have h2 : (Pi.single 1 1 : Fin 2 → ℂ) ∈ Submodule.span ℂ {(Pi.single 0 1 : Fin 2 → ℂ)} := h1 ▸ Submodule.mem_top
      obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.1 h2
      have := congrFun hc' 1
      simp at this
  by_contra hc
  push Not at hc
  obtain ⟨g₀, hg₀⟩ := h01
  have g00 : gam ρ P g₀ 0 0 = 0 := by by_contra h'; exact hg₀ (hc g₀ h')
  obtain ⟨u, hu⟩ := hg {1, g₀}
  have u1 := hu 1 (by simp)
  have u2 := hu g₀ (by simp)
  simp only [one_mul] at u1 u2
  rw [← γtr] at u1 u2
  have ua : gam ρ P u 0 0 ≠ 0 := fun h' => u1 (by rw [Matrix.trace_fin_two, (γent u).1, h', map_zero, add_zero])
  have ub := hc u ua
  have uc : gam ρ P u 1 0 = 0 := by rw [(γent u).2, ub, map_zero, neg_zero]
  refine u2 ?_
  rw [gam_mul hP1, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, g00, uc, ub, (γent g₀).1, g00]
  simp

/-- The symmetric power in the basis `P`. -/
theorem um_conj (m : ℕ) (hP1 : P * star P = 1) (hP2 : star P * P = 1) : ∃ Q Q' : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, Q * Q' = 1 ∧ Q' * Q = 1 ∧ ∀ x : Γ, um m (ρ x).val = Q' * symPow m (gam ρ P x) * Q := by
  have s1 : symPow m P * symPow m (star P) = 1 := by rw [← map_mul, hP1, map_one]
  have s2 : symPow m (star P) * symPow m P = 1 := by rw [← map_mul, hP2, map_one]
  refine ⟨symPow m (star P) * diagonal (rt m), diagonal (fun i => (rt m i)⁻¹) * symPow m P, ?_, ?_, fun x => ?_⟩
  · calc _ = symPow m (star P) * (diagonal (rt m) * diagonal (fun i => (rt m i)⁻¹)) * symPow m P := by simp only [mul_assoc]
      _ = 1 := by rw [(diag_inv m).1, mul_one, s2]
  · calc _ = diagonal (fun i => (rt m i)⁻¹) * (symPow m P * symPow m (star P)) * diagonal (rt m) := by simp only [mul_assoc]
      _ = 1 := by rw [s1, mul_one, (diag_inv m).2]
  · rw [um]
    have e : symPow m (ρ x).val = symPow m P * symPow m (gam ρ P x) * symPow m (star P) := by
      rw [← map_mul, ← map_mul]; congr 1
      calc (ρ x).val = (P * star P) * (ρ x).val * (P * star P) := by rw [hP1, one_mul, mul_one]
        _ = _ := by simp only [gam, mul_assoc]
    rw [e]; simp only [mul_assoc]
end frame

/-! ## 4. One element with no zero entry in both bases -/

theorem two_zeros {z p q : ℂ} (hn : z * conj z = 1) (hpq : p ≠ 0 ∨ q ≠ 0) {i j : ℕ} (hij : i < j) (h1 : p * z ^ i + q * conj z ^ i = 0) (h2 : p * z ^ j + q * conj z ^ j = 0) : z ^ (2 * (j - i)) = 1 := by
  have hz : z ≠ 0 := left_ne_zero_of_mul (hn ▸ one_ne_zero)
  have e : ∀ k, p * z ^ k + q * conj z ^ k = 0 → p * z ^ (2 * k) = -q := fun k h => by
    have h3 : conj z ^ k * z ^ k = 1 := by rw [← mul_pow, mul_comm, hn, one_pow]
    have : (p * z ^ k + q * conj z ^ k) * z ^ k = 0 := by rw [h, zero_mul]
    rw [two_mul, pow_add]
    linear_combination this - q * h3
  have a := e i h1
  have b := e j h2
  have hp : p ≠ 0 := fun h => by
    rw [h, zero_mul] at a
    exact hpq.elim (fun h' => h' h) fun h' => h' (neg_eq_zero.1 a.symm)
  have c : z ^ (2 * j) = z ^ (2 * i) := mul_left_cancel₀ hp (b.trans a.symm)
  have d : 2 * j = 2 * i + 2 * (j - i) := by omega
  rw [d, pow_add] at c
  exact mul_left_cancel₀ (pow_ne_zero (2 * i) hz) (c.trans (mul_one _).symm)

theorem diag_pow (z w : ℂ) (n : ℕ) : (!![z, 0; 0, w] : Matrix (Fin 2) (Fin 2) ℂ) ^ n = !![z ^ n, 0; 0, w ^ n] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih => rw [pow_succ, ih]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

theorem exists_mix {Γ : Type} [Group Γ] [TopologicalSpace Γ] {ρ₁ ρ₂ : UnitaryRep Γ 2} {P₁ P₂ : Matrix (Fin 2) (Fin 2) ℂ} (p1 : P₁ * star P₁ = 1) (p1' : star P₁ * P₁ = 1) (p2 : P₂ * star P₂ = 1) (p2' : star P₂ * P₂ = 1)
    (d1 : ∀ x, (ρ₁ x).val.det = 1) (d2 : ∀ x, (ρ₂ x).val.det = 1) {h g₁ g₂ : Γ} {z w : ℂ} (h1 : gam ρ₁ P₁ h = !![z, 0; 0, conj z]) (h2 : gam ρ₂ P₂ h = !![w, 0; 0, conj w]) (hz : z * conj z = 1) (hw : w * conj w = 1)
    (hz4 : ∀ k ∈ Finset.Icc 1 4, z ^ (2 * k) ≠ 1) (hw4 : ∀ k ∈ Finset.Icc 1 4, w ^ (2 * k) ≠ 1) (a1 : gam ρ₁ P₁ g₁ 0 0 ≠ 0 ∧ gam ρ₁ P₁ g₁ 0 1 ≠ 0) (a2 : gam ρ₂ P₂ g₂ 0 0 ≠ 0 ∧ gam ρ₂ P₂ g₂ 0 1 ≠ 0) :
    ∃ g, (gam ρ₁ P₁ g 0 0 ≠ 0 ∧ gam ρ₁ P₁ g 0 1 ≠ 0) ∧ gam ρ₂ P₂ g 0 0 ≠ 0 ∧ gam ρ₂ P₂ g 0 1 ≠ 0 := by
  have pw : ∀ {ρ : UnitaryRep Γ 2} {P : Matrix (Fin 2) (Fin 2) ℂ}, P * star P = 1 → ∀ (x : Γ) (n : ℕ), gam ρ P (x * h ^ n) = gam ρ P x * gam ρ P h ^ n := fun {ρ P} hP x n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, gam_mul hP, ih, pow_succ, mul_assoc]
  have ent : ∀ {ρ : UnitaryRep Γ 2} {P : Matrix (Fin 2) (Fin 2) ℂ} {t : ℂ}, P * star P = 1 → gam ρ P h = !![t, 0; 0, conj t] → ∀ (n : ℕ) (k : Fin 2), gam ρ P (g₁ * h ^ n * g₂) 0 k = gam ρ P g₁ 0 0 * gam ρ P g₂ 0 k * t ^ n + gam ρ P g₁ 0 1 * gam ρ P g₂ 1 k * conj t ^ n := fun {ρ P t} hP ht n k => by
    rw [gam_mul hP, pw hP, ht, diag_pow, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp; ring
  have col : ∀ {ρ : UnitaryRep Γ 2} {P : Matrix (Fin 2) (Fin 2) ℂ}, star P * P = 1 → (∀ x, (ρ x).val.det = 1) → ∀ (x : Γ) (k : Fin 2), gam ρ P x 0 k ≠ 0 ∨ gam ρ P x 1 k ≠ 0 := fun {ρ P} hP hd x k => by
    by_contra hc
    push Not at hc
    have := gam_det hP hd x
    rw [Matrix.det_fin_two] at this
    fin_cases k <;> simp_all
  have row : gam ρ₂ P₂ g₁ 0 0 ≠ 0 ∨ gam ρ₂ P₂ g₁ 0 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    have := gam_det p2' d2 g₁
    rw [Matrix.det_fin_two, hc.1, hc.2] at this
    simp at this
  have e2 := gam_ent p2 p2' d2 g₂
  have b2 : ∀ k : Fin 2, gam ρ₂ P₂ g₂ 0 k ≠ 0 ∧ gam ρ₂ P₂ g₂ 1 k ≠ 0 := fun k => by
    fin_cases k
    · exact ⟨a2.1, by show gam ρ₂ P₂ g₂ 1 0 ≠ 0; rw [e2.2]; exact neg_ne_zero.2 ((map_ne_zero _).2 a2.2)⟩
    · exact ⟨a2.2, by show gam ρ₂ P₂ g₂ 1 1 ≠ 0; rw [e2.1]; exact (map_ne_zero _).2 a2.1⟩
  -- the four entries
  let f : Fin 2 × Fin 2 → ℕ → ℂ := fun c n => if c.1 = 0 then gam ρ₁ P₁ (g₁ * h ^ n * g₂) 0 c.2 else gam ρ₂ P₂ (g₁ * h ^ n * g₂) 0 c.2
  have once : ∀ (c : Fin 2 × Fin 2) (i j : ℕ), i < j → j ≤ 4 → f c i = 0 → f c j = 0 → False := fun c i j hij hj hi hj' => by
    have hk : j - i ∈ Finset.Icc 1 4 := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    by_cases hc : c.1 = 0
    · simp only [f, if_pos hc] at hi hj'
      rw [ent p1 h1] at hi hj'
      exact hz4 _ hk (two_zeros hz ((col p1' d1 g₂ c.2).imp (mul_ne_zero a1.1) (mul_ne_zero a1.2)) hij hi hj')
    · simp only [f, if_neg hc] at hi hj'
      rw [ent p2 h2] at hi hj'
      exact hw4 _ hk (two_zeros hw (row.imp (fun h => mul_ne_zero h (b2 c.2).1) fun h => mul_ne_zero h (b2 c.2).2) hij hi hj')
  by_contra hcon
  have bad : ∀ n : Fin 5, ∃ c, f c n = 0 := fun n => by
    by_contra hc
    push Not at hc
    exact hcon ⟨g₁ * h ^ (n : ℕ) * g₂, ⟨by simpa [f] using hc (0, 0), by simpa [f] using hc (0, 1)⟩, by simpa [f] using hc (1, 0), by simpa [f] using hc (1, 1)⟩
  choose c hc using bad
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
  have hi := hc i
  have hj := hc j
  rw [← he] at hj
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact once _ _ _ h' (by omega) hi hj
  · exact once _ _ _ h' (by omega) hj hi

/-! ## 5. The product is irreducible -/

/-- No small power of `z` is a small power of `w`. -/
def Free (M : ℕ) (z w : ℂ) : Prop := ∀ k l : ℤ, |k| ≤ M → |l| ≤ M → (k, l) ≠ (0, 0) → z ^ (2 * k) * w ^ (2 * l) ≠ 1

theorem weight_zpow {z : ℂ} (hz : z * conj z = 1) {m i : ℕ} (hi : i ≤ m) : z ^ i * conj z ^ (m - i) = z ^ (2 * (i : ℤ) - m) := by
  have h0 : z ≠ 0 := left_ne_zero_of_mul (hz ▸ one_ne_zero)
  rw [eq_inv_of_mul_eq_one_right hz, inv_pow, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg, ← zpow_add₀ h0]
  congr 1
  rw [Nat.cast_sub hi]; ring

theorem pair_simple {Γ : Type} [Group Γ] [TopologicalSpace Γ] {ρ₁ ρ₂ : UnitaryRep Γ 2} (s1 : Simple fun x => (ρ₁ x).val) (s2 : Simple fun x => (ρ₂ x).val) (d1 : ∀ x, (ρ₁ x).val.det = 1) (d2 : ∀ x, (ρ₂ x).val.det = 1)
    (g1 : Generic fun x => (ρ₁ x).val.trace) (g2 : Generic fun x => (ρ₂ x).val.trace) {m n M : ℕ} (hm : m ≤ M) (hn : n ≤ M) (h4 : 4 ≤ M)
    (hh : ∃ h : Γ, ∀ z w : ℂ, z + conj z = (ρ₁ h).val.trace → z * conj z = 1 → w + conj w = (ρ₂ h).val.trace → w * conj w = 1 → Free M z w) : Simple fun x => (pairRep m n ![ρ₁ x, ρ₂ x]).val := by
  obtain ⟨h, hh⟩ := hh
  obtain ⟨P₁, z, p1, p1', hD1, t1, n1, x1, a1⟩ := frame s1 d1 g1 h
  obtain ⟨P₂, w, p2, p2', hD2, t2, n2, x2, a2⟩ := frame s2 d2 g2 h
  have hf := hh z w t1 n1 t2 n2
  have z4 : ∀ k ∈ Finset.Icc 1 4, z ^ (2 * k) ≠ 1 := fun k hk he => by
    obtain ⟨k1, k2⟩ := Finset.mem_Icc.1 hk
    refine hf k 0 (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast k2.trans h4) (by simp) (fun h => by have := congrArg Prod.fst h; simp at this; omega) ?_
    rw [mul_zero, zpow_zero, mul_one]; exact_mod_cast he
  have w4 : ∀ k ∈ Finset.Icc 1 4, w ^ (2 * k) ≠ 1 := fun k hk he => by
    obtain ⟨k1, k2⟩ := Finset.mem_Icc.1 hk
    refine hf 0 k (by simp) (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast k2.trans h4) (fun h => by have := congrArg Prod.snd h; simp at this; omega) ?_
    rw [mul_zero, zpow_zero, one_mul]; exact_mod_cast he
  obtain ⟨g, b1, b2⟩ := exists_mix p1 p1' p2 p2' d1 d2 hD1 hD2 n1 n2 z4 w4 a1 a2
  have c1 : gam ρ₁ P₁ g 1 0 ≠ 0 := by rw [(gam_ent p1 p1' d1 g).2]; exact neg_ne_zero.2 ((map_ne_zero _).2 b1.2)
  have c2 : gam ρ₂ P₂ g 1 0 ≠ 0 := by rw [(gam_ent p2 p2' d2 g).2]; exact neg_ne_zero.2 ((map_ne_zero _).2 b2.2)
  have hdiag : kr (symPow m (gam ρ₁ P₁ h)) (symPow n (gam ρ₂ P₂ h)) = diagonal fun i => (z ^ ((finProdFinEquiv.symm i).1 : ℕ) * conj z ^ (m - (finProdFinEquiv.symm i).1)) * (w ^ ((finProdFinEquiv.symm i).2 : ℕ) * conj w ^ (n - (finProdFinEquiv.symm i).2)) := by
    rw [hD1, hD2, symPow_diag, symPow_diag, kr_diag]
  have hinj : Function.Injective fun i : Fin ((m + 1) * (n + 1)) => (z ^ ((finProdFinEquiv.symm i).1 : ℕ) * conj z ^ (m - (finProdFinEquiv.symm i).1)) * (w ^ ((finProdFinEquiv.symm i).2 : ℕ) * conj w ^ (n - (finProdFinEquiv.symm i).2)) := fun i j he => by
    obtain ⟨⟨i1, i2⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨j1, j2⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp only [Equiv.symm_apply_apply] at he
    have l : ∀ {k : ℕ} (x : Fin (k + 1)), (x : ℕ) ≤ k := fun x => Nat.lt_succ_iff.1 x.2
    rw [weight_zpow n1 (l i1), weight_zpow n1 (l j1), weight_zpow n2 (l i2), weight_zpow n2 (l j2)] at he
    have hz0 : z ≠ 0 := left_ne_zero_of_mul (n1 ▸ one_ne_zero)
    have hw0 : w ≠ 0 := left_ne_zero_of_mul (n2 ▸ one_ne_zero)
    have hq : z ^ (2 * ((i1 : ℤ) - j1)) * w ^ (2 * ((i2 : ℤ) - j2)) = 1 := by
      have e1 : 2 * ((i1 : ℤ) - j1) = (2 * (i1 : ℤ) - m) - (2 * (j1 : ℤ) - m) := by ring
      have e2 : 2 * ((i2 : ℤ) - j2) = (2 * (i2 : ℤ) - n) - (2 * (j2 : ℤ) - n) := by ring
      rw [e1, e2, zpow_sub₀ hz0, zpow_sub₀ hw0, div_mul_div_comm, he]
      exact div_self (mul_ne_zero (zpow_ne_zero _ hz0) (zpow_ne_zero _ hw0))
    have hb : ((i1 : ℤ) - j1, (i2 : ℤ) - j2) = (0, 0) := by
      by_contra hne
      have a := l i1; have b := l j1; have c := l i2; have d := l j2
      exact hf _ _ (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩) hne hq
    have h1 := congrArg Prod.fst hb
    have h2 := congrArg Prod.snd hb
    simp only at h1 h2
    have h3 : i1 = j1 := Fin.ext (by omega)
    have h4 : i2 = j2 := Fin.ext (by omega)
    rw [h3, h4]
  have hS : Simple fun x => kr (symPow m (gam ρ₁ P₁ x)) (symPow n (gam ρ₂ P₂ x)) := by
    refine simple_of_top (h := h) (g := g) hdiag hinj (finProdFinEquiv (Fin.last m, Fin.last n)) (fun i => ?_) fun i => ?_
    · simp only [kr, Equiv.symm_apply_apply, symPow_last]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ b1.1) (pow_ne_zero _ b1.2)) (mul_ne_zero (pow_ne_zero _ b2.1) (pow_ne_zero _ b2.2))
    · simp only [kr, Equiv.symm_apply_apply, symPow_col]
      have ch : ∀ {k : ℕ} (x : Fin (k + 1)), (k.choose x : ℂ) ≠ 0 := fun x => by exact_mod_cast (Nat.choose_pos (Nat.lt_succ_iff.1 x.2)).ne'
      exact mul_ne_zero (mul_ne_zero (ch _) (mul_ne_zero (pow_ne_zero _ b1.1) (pow_ne_zero _ c1))) (mul_ne_zero (ch _) (mul_ne_zero (pow_ne_zero _ b2.1) (pow_ne_zero _ c2)))
  obtain ⟨Q₁, Q₁', q1, q1', u1⟩ := um_conj (ρ := ρ₁) m p1 p1'
  obtain ⟨Q₂, Q₂', q2, q2', u2⟩ := um_conj (ρ := ρ₂) n p2 p2'
  refine simple_conj (Q := kr Q₁ Q₂) (Q' := kr Q₁' Q₂') (by rw [← kr_mul, q1, q2, kr_one]) (by rw [← kr_mul, q1', q2', kr_one]) (fun x => ?_) hS
  rw [pairRep_val, ← kr_mul, ← kr_mul, ← u1, ← u2]; rfl

end RH.WavePowers

#print axioms RH.WavePowers.pair_eigenvalues
#print axioms RH.WavePowers.pair_simple
