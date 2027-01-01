import Vendor.Whole.Jan01.CrystalStep.Layer
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# The flat fields of the smallest crystal

* `sQ_zero`: two layers cost nothing when they are equal and their links commute up to the flux.
* **`flat_orbit`**: such a layer is the flux after a change of axes and a turn of the first link by the centre, `k` times.
* `lp`: a loop, the same after a change of axes, which a turn multiplies by the centre. **`flat_apart`**: so the three are different.
* **`fix_centre`**: the changes of axes that keep the flux are the three of the centre.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CrystalStep

open Matrix StatementsV3 RH.ColourLattice RH.WallFlux RH.HeckeGauge
open scoped ComplexConjugate

/-! ## A pair of matrices that commute up to a cube root of unity -/

theorem dot_unitary (g : SUN 3) (v w : Fin 3 → ℂ) : star ((g : M3) *ᵥ v) ⬝ᵥ ((g : M3) *ᵥ w) = star v ⬝ᵥ w := by
  have hg : (g : M3)ᴴ * (g : M3) = 1 := (Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 g.2).1)
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hg, vecMul_one]

theorem cube_root {z : ℂ} (h : z ^ 3 = 1) : ∃ k : ZMod 3, z = om ^ k.val := by
  obtain ⟨i, hi, hz⟩ := om_prim.eq_pow_of_pow_eq_one h
  exact ⟨(i : ZMod 3), by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, hz]⟩

theorem om_ne_one : om ≠ 1 := om_prim.ne_one (by norm_num)

/-- An eigenvector of length one. -/
theorem exists_unit_eig (P : SUN 3) : ∃ (l : ℂ) (v : Fin 3 → ℂ), (P : M3) *ᵥ v = l • v ∧ star v ⬝ᵥ v = 1 := by
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue (Matrix.toLin' (P : M3))
  obtain ⟨v, hv, hv0⟩ := hl.exists_hasEigenvector
  have hPv : (P : M3) *ᵥ v = l • v := by have := Module.End.mem_eigenspace_iff.1 hv; rwa [toLin'_apply] at this
  have hpos : 0 < ∑ i, ‖v i‖ ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv0
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.2 hi) 2⟩
  set r : ℝ := ∑ i, ‖v i‖ ^ 2 with hr
  have hvv : star v ⬝ᵥ v = (r : ℂ) := by
    rw [hr]; push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hs : (((√r)⁻¹ : ℝ) : ℂ) * (((√r)⁻¹ : ℝ) : ℂ) * (r : ℂ) = 1 := by
    have h1 : (√r)⁻¹ * (√r)⁻¹ * r = 1 := by
      have h2 := Real.mul_self_sqrt hpos.le
      have h3 : √r ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      field_simp; nlinarith
    exact_mod_cast h1
  refine ⟨l, (((√r)⁻¹ : ℝ) : ℂ) • v, by rw [mulVec_smul, hPv, smul_comm], ?_⟩
  rw [star_smul, smul_dotProduct, dotProduct_smul, hvv, Complex.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, ← mul_assoc, hs]

/-- **A pair in `SU(3)` with `P R = ω R P` is the clock and the shift in some axes**, up to the centre. -/
theorem pair_form {P R : SUN 3} (h : (P : M3) * (R : M3) = om • ((R : M3) * (P : M3))) :
    ∃ (g : SUN 3) (k : ZMod 3), P = ce k * (g * clockSU * g⁻¹) ∧ R = g * shiftSU * g⁻¹ := by
  obtain ⟨l, v, hv, hvv⟩ := exists_unit_eig P
  have h3 := om_cube
  -- the three vectors
  set w : Fin 3 → Fin 3 → ℂ := ![v, (R : M3) *ᵥ v, (R : M3) *ᵥ ((R : M3) *ᵥ v)] with hw
  have hstep : ∀ (x : Fin 3 → ℂ) (m : ℂ), (P : M3) *ᵥ x = m • x → (P : M3) *ᵥ ((R : M3) *ᵥ x) = (om * m) • ((R : M3) *ᵥ x) := fun x m hx => by
    rw [mulVec_mulVec, h, smul_mulVec, ← mulVec_mulVec, hx, mulVec_smul, smul_smul]
  have hP1 := hstep v l hv
  have hP2 := hstep _ _ hP1
  have hP3 := hstep _ _ hP2
  have hl : conj l * l = 1 := by
    have h1 := dot_unitary P v v
    rw [hv, star_smul, smul_dotProduct, dotProduct_smul, hvv, smul_eq_mul, smul_eq_mul, mul_one] at h1
    exact h1
  -- vectors with different eigenvalues are at a right angle
  have orth : ∀ (x y : Fin 3 → ℂ) (a b : ℂ), (P : M3) *ᵥ x = (a * l) • x → (P : M3) *ᵥ y = (b * l) • y → conj a * b ≠ 1 → star x ⬝ᵥ y = 0 := fun x y a b hx hy hab => by
    have h1 := dot_unitary P x y
    rw [hx, hy, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, map_mul] at h1
    have h2 : (conj a * b - 1) * (star x ⬝ᵥ y) = 0 := by linear_combination h1 - conj a * b * (star x ⬝ᵥ y) * hl
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hab)
  have hc := om_conj
  have o1 := om_ne_one
  have o2 : om ^ 2 ≠ 1 := om_prim.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have e0 : (P : M3) *ᵥ v = (1 * l) • v := by rw [one_mul]; exact hv
  have e1 : (P : M3) *ᵥ ((R : M3) *ᵥ v) = (om * l) • ((R : M3) *ᵥ v) := hP1
  have e2 : (P : M3) *ᵥ ((R : M3) *ᵥ ((R : M3) *ᵥ v)) = (om ^ 2 * l) • ((R : M3) *ᵥ ((R : M3) *ᵥ v)) := by rw [hP2]; congr 1; ring
  have e3 : (P : M3) *ᵥ ((R : M3) *ᵥ ((R : M3) *ᵥ ((R : M3) *ᵥ v))) = (1 * l) • ((R : M3) *ᵥ ((R : M3) *ᵥ ((R : M3) *ᵥ v))) := by rw [hP3]; congr 1; linear_combination l * h3
  have hc2 : conj (om ^ 2) = om := by rw [map_pow, hc]; linear_combination om * h3
  set v1 := (R : M3) *ᵥ v with hv1
  set v2 := (R : M3) *ᵥ v1 with hv2
  set v3 := (R : M3) *ᵥ v2 with hv3
  have n1 : star v1 ⬝ᵥ v1 = 1 := by rw [hv1, dot_unitary, hvv]
  have n2 : star v2 ⬝ᵥ v2 = 1 := by rw [hv2, dot_unitary, n1]
  have z01 := orth v v1 1 om e0 e1 (by rw [map_one, one_mul]; exact o1)
  have z02 := orth v v2 1 (om ^ 2) e0 e2 (by rw [map_one, one_mul]; exact o2)
  have z10 := orth v1 v om 1 e1 e0 (by rw [hc, mul_one]; exact o2)
  have z12 := orth v1 v2 om (om ^ 2) e1 e2 (by rw [hc]; intro h; exact o1 (by linear_combination h - om * h3))
  have z20 := orth v2 v (om ^ 2) 1 e2 e0 (by rw [hc2, mul_one]; exact o1)
  have z21 := orth v2 v1 (om ^ 2) om e2 e1 (by rw [hc2]; intro h; exact o2 (by linear_combination h))
  have z13 := orth v1 v3 om 1 e1 e3 (by rw [hc, mul_one]; exact o2)
  have z23 := orth v2 v3 (om ^ 2) 1 e2 e3 (by rw [hc2, mul_one]; exact o1)
  -- the axes
  set M : M3 := Matrix.of fun i k => (![v, v1, v2] : Fin 3 → Fin 3 → ℂ) k i with hM
  have hMM : Mᴴ * M = 1 := by
    ext i j
    have : (Mᴴ * M) i j = star ((![v, v1, v2] : Fin 3 → Fin 3 → ℂ) i) ⬝ᵥ (![v, v1, v2] : Fin 3 → Fin 3 → ℂ) j := rfl
    rw [this]
    fin_cases i <;> fin_cases j
    · exact hvv
    · exact z01
    · exact z02
    · exact z10
    · exact n1
    · exact z12
    · exact z20
    · exact z21
    · exact n2
  have hMM' : M * Mᴴ = 1 := mul_eq_one_comm.1 hMM
  have hd : conj M.det * M.det = 1 := by
    have := congrArg Matrix.det hMM
    rwa [det_mul, det_conjTranspose, det_one] at this
  -- a cube root of the determinant
  obtain ⟨t, ht⟩ : ∃ t : ℂ, t ^ 3 = conj M.det := IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  have ht1 : conj t * t = 1 := by
    have h1 : (conj t * t) ^ 3 = 1 := by rw [mul_pow, ht, ← map_pow, ht, Complex.conj_conj, mul_comm]; exact hd
    have h2 : conj t * t = ((‖t‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h2] at h1 ⊢
    have h4 : (‖t‖ ^ 2) ^ 3 = 1 := by exact_mod_cast h1
    have h5 : ‖t‖ ^ 2 = 1 := (pow_eq_one_iff_of_nonneg (sq_nonneg _) (by norm_num)).1 h4
    rw [h5]; norm_num
  have hgm : (t • M) ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    refine ⟨?_, by rw [det_smul, Fintype.card_fin, ht, hd]⟩
    rw [star_eq_conjTranspose, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hMM, smul_smul, Complex.star_def, ht1, one_smul]
  set g : SUN 3 := ⟨t • M, hgm⟩ with hg
  have hcoe : (g : M3) = t • M := rfl
  -- the clock
  have hPM : (P : M3) * M = l • (M * clock) := by
    have hcol : ∀ k i, ((P : M3) * M) i k = ((P : M3) *ᵥ (![v, v1, v2] : Fin 3 → Fin 3 → ℂ) k) i := fun k i => rfl
    ext i k
    rw [hcol, Matrix.smul_apply, clock_eq_diagonal, mul_diagonal, smul_eq_mul]
    fin_cases k
    · show ((P : M3) *ᵥ v) i = l * (v i * 1); rw [e0]; simp
    · show ((P : M3) *ᵥ v1) i = l * (v1 i * om); rw [e1, Pi.smul_apply, smul_eq_mul]; ring
    · show ((P : M3) *ᵥ v2) i = l * (v2 i * om ^ 2); rw [e2, Pi.smul_apply, smul_eq_mul]; ring
  have hdM : M.det ≠ 0 := fun h0 => by rw [h0, mul_zero] at hd; exact zero_ne_one hd
  have hdetP : (P : M3).det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 P.2).2
  have hdetR : (R : M3).det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 R.2).2
  have hl3 : l ^ 3 = 1 := by
    have h1 := congrArg Matrix.det hPM
    rw [det_mul, hdetP, det_smul, det_mul, Fintype.card_fin, (Matrix.mem_specialUnitaryGroup_iff.1 clock_mem).2, mul_one, one_mul] at h1
    exact mul_right_cancel₀ hdM (by rw [one_mul]; exact h1.symm)
  obtain ⟨k, hk⟩ := cube_root hl3
  -- the third power of `R`
  set mu := star v ⬝ᵥ v3 with hmu
  have hv3' : v3 = mu • v := by
    have h1 : v3 = M *ᵥ (Mᴴ *ᵥ v3) := by rw [mulVec_mulVec, hMM', one_mulVec]
    have h2 : Mᴴ *ᵥ v3 = ![mu, 0, 0] := by
      funext i
      have : (Mᴴ *ᵥ v3) i = star ((![v, v1, v2] : Fin 3 → Fin 3 → ℂ) i) ⬝ᵥ v3 := rfl
      rw [this]
      fin_cases i
      · rfl
      · exact z13
      · exact z23
    rw [h1, h2]
    funext i
    rw [mulVec, dotProduct, Fin.sum_univ_three]
    show v i * mu + v1 i * 0 + v2 i * 0 = mu * v i
    ring
  have hRM : (R : M3) * M = M * !![0, 0, mu; 1, 0, 0; 0, 1, 0] := by
    have hcol : ∀ k i, ((R : M3) * M) i k = ((R : M3) *ᵥ (![v, v1, v2] : Fin 3 → Fin 3 → ℂ) k) i := fun k i => rfl
    ext i k
    rw [hcol, Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases k
    · show v1 i = v i * 0 + v1 i * 1 + v2 i * 0; ring
    · show v2 i = v i * 0 + v1 i * 0 + v2 i * 1; ring
    · show v3 i = v i * mu + v1 i * 0 + v2 i * 0; rw [hv3', Pi.smul_apply, smul_eq_mul]; ring
  have hmu1 : mu = 1 := by
    have h1 := congrArg Matrix.det hRM
    rw [det_mul, hdetR, det_mul, one_mul] at h1
    have h2 : (!![0, 0, mu; 1, 0, 0; 0, 1, 0] : M3).det = mu := by rw [det_fin_three]; simp
    rw [h2] at h1
    exact (mul_left_cancel₀ hdM (by rw [mul_one]; exact h1)).symm
  refine ⟨g, k, ?_, ?_⟩
  · rw [← mul_assoc, eq_mul_inv_iff_mul_eq]
    apply Subtype.ext
    show (P : M3) * (t • M) = ((ce k : SUN 3) : M3) * ((t • M) * clock)
    rw [ce_coe, Matrix.mul_smul, hPM, hk, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, smul_comm]
  · rw [eq_mul_inv_iff_mul_eq]
    apply Subtype.ext
    show (R : M3) * (t • M) = (t • M) * shift
    rw [Matrix.mul_smul, hRM, hmu1, Matrix.smul_mul]; rfl

/-- A matrix of `SU(3)` that commutes with the clock and the shift is in the centre. -/
theorem centre_of_comm {N : SUN 3} (h1 : N * clockSU = clockSU * N) (h2 : N * shiftSU = shiftSU * N) : ∃ k, N = ce k := by
  have h3 := om_cube
  have c : (N : M3) * clock = clock * (N : M3) := congrArg Subtype.val h1
  have s : (N : M3) * shift = shift * (N : M3) := congrArg Subtype.val h2
  have o1 := om_ne_one
  have o2 : om ^ 2 ≠ 1 := om_prim.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have o0 := om_ne
  rw [clock_eq_diagonal] at c
  have ce' : ∀ i j, (N : M3) i j * (![1, om, om ^ 2] : Fin 3 → ℂ) j = (![1, om, om ^ 2] : Fin 3 → ℂ) i * (N : M3) i j := fun i j => by
    have := congrFun (congrFun c i) j; rwa [mul_diagonal, diagonal_mul] at this
  have z : ∀ i j, i ≠ j → (N : M3) i j = 0 := fun i j hij => by
    have h := ce' i j
    have h4 : ((![1, om, om ^ 2] : Fin 3 → ℂ) j - (![1, om, om ^ 2] : Fin 3 → ℂ) i) * (N : M3) i j = 0 := by linear_combination h
    refine (mul_eq_zero.1 h4).resolve_left ?_
    have o3 : om ^ 2 - om ≠ 0 := fun h => by
      have : om * (om - 1) = 0 := by linear_combination h
      exact (mul_ne_zero o0 (sub_ne_zero.2 o1)) this
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact sub_ne_zero.2 o1
    · exact sub_ne_zero.2 o2
    · exact sub_ne_zero.2 o1.symm
    · exact o3
    · exact sub_ne_zero.2 o2.symm
    · intro h; exact o3 (by linear_combination -h)
  have d : ∀ i j, ((N : M3) * shift) i j = (shift * (N : M3)) i j := fun i j => by rw [s]
  have d1 := d 1 0
  have d2 := d 2 1
  simp [shift, Matrix.mul_apply, Fin.sum_univ_three] at d1 d2
  have hN : (N : M3) = (N : M3) 0 0 • 1 := by
    ext i j
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, mul_one]
      fin_cases i
      · rfl
      · exact d1
      · exact d2.trans d1
    · rw [if_neg hij, mul_zero]; exact z i j hij
  have hdet : ((N : M3) 0 0) ^ 3 = 1 := by
    have h := (Matrix.mem_specialUnitaryGroup_iff.1 N.2).2
    rw [hN, det_smul, det_one, mul_one, Fintype.card_fin] at h
    exact h
  obtain ⟨k, hk⟩ := cube_root hdet
  exact ⟨k, Subtype.ext (by rw [ce_coe, hN, hk])⟩

/-! ## The flux and the axes -/

theorem clock_move (i : Fin 4) : clockSU * Ar i = ce ((![0, 0, 1, 2] : Fin 4 → ZMod 3) i) * (Ar i * clockSU) := by
  have h3 := om_cube
  apply Subtype.ext
  show clock * ((Ar i : SUN 3) : M3) = ((ce _ : SUN 3) : M3) * (((Ar i : SUN 3) : M3) * clock)
  have v1 : (1 : ZMod 3).val = 1 := rfl
  have v2 : (2 : ZMod 3).val = 2 := rfl
  rw [ce_coe, Ar_coe, Matrix.smul_mul, Matrix.one_mul]
  ext a b
  rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [clock, v1, v2] <;> grind

theorem shift_move (i : Fin 4) : shiftSU * Ar i = ce ((![0, 2, 1, 1] : Fin 4 → ZMod 3) i) * (Ar i * shiftSU) := by
  have h3 := om_cube
  apply Subtype.ext
  show shift * ((Ar i : SUN 3) : M3) = ((ce _ : SUN 3) : M3) * (((Ar i : SUN 3) : M3) * shift)
  have v1 : (1 : ZMod 3).val = 1 := rfl
  have v2 : (2 : ZMod 3).val = 2 := rfl
  rw [ce_coe, Ar_coe, Matrix.smul_mul, Matrix.one_mul]
  ext a b
  rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [shift, v1, v2] <;> grind

theorem Ar_one_eq : Ar 1 = clockSU := by
  apply Subtype.ext; rw [Ar_coe]
  show _ = clock
  ext a b; fin_cases a <;> fin_cases b <;> simp [clock]

theorem Ar_one_two : Ar 1 * Ar 2 = shiftSU := by
  have h3 := om_cube
  apply Subtype.ext
  show ((Ar 1 : SUN 3) : M3) * ((Ar 2 : SUN 3) : M3) = shift
  rw [Ar_coe, Ar_coe]
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> simp [shift] <;> grind

theorem Ar_two_three : Ar 2 * Ar 3 = ce 1 * Ar 1 := by
  have h3 := om_cube
  have v1 : (1 : ZMod 3).val = 1 := rfl
  apply Subtype.ext
  show ((Ar 2 : SUN 3) : M3) * ((Ar 3 : SUN 3) : M3) = ((ce 1 : SUN 3) : M3) * ((Ar 1 : SUN 3) : M3)
  rw [ce_coe, Ar_coe, Ar_coe, Ar_coe, Matrix.smul_mul, Matrix.one_mul]
  ext a b
  rw [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> simp [v1] <;> grind

theorem ce_inj {k : ZMod 3} (h : ce k = 1) : k = 0 := by
  have h1 := congrArg (fun g : SUN 3 => (g : M3) 0 0) h
  simp only [ce_coe, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
  have h2 : om ^ k.val = 1 := h1
  have h3 := (centreSU3_pow_eq_one_iff k.val).1 h2
  have h4 := ZMod.val_lt k
  exact (ZMod.val_eq_zero k).1 (Nat.eq_zero_of_dvd_of_lt h3 h4)

theorem move_pow {g : SUN 3} {i : Fin 4} {s : ZMod 3} (h : g * Ar i = ce s * (Ar i * g)) (n : ℕ) : g ^ n * Ar i = ce (n * s) * (Ar i * g ^ n) := by
  induction n with
  | zero => simp [ce_zero]
  | succ n ih =>
    calc g ^ (n + 1) * Ar i = g * (g ^ n * Ar i) := by rw [pow_succ']; group
      _ = ce (n * s) * (g * Ar i) * g ^ n := by rw [ih, ← mul_assoc, ← ce_comm]; group
      _ = ce ((n + 1 : ℕ) * s) * (Ar i * g ^ (n + 1)) := by
        rw [h, show ((n + 1 : ℕ) : ZMod 3) * s = n * s + s by push_cast; ring, ce_add, pow_succ']; group

/-- The change of axes by the clock `p` times and the shift `q` times turns the relative links. -/
theorem axes_turn (p q : ZMod 3) (i : Fin 4) : (clockSU ^ p.val * shiftSU ^ q.val) * Ar i * (clockSU ^ p.val * shiftSU ^ q.val)⁻¹ =
    ce (p * (![0, 0, 1, 2] : Fin 4 → ZMod 3) i + q * (![0, 2, 1, 1] : Fin 4 → ZMod 3) i) * Ar i := by
  have h1 := move_pow (clock_move i) p.val
  have h2 := move_pow (shift_move i) q.val
  rw [ZMod.natCast_zmod_val] at h1 h2
  rw [mul_inv_eq_iff_eq_mul, mul_assoc, h2, ← mul_assoc, ← ce_comm, mul_assoc, ← mul_assoc (clockSU ^ p.val), h1, add_comm, ce_add]; group

theorem comm_quot {A Y B : SUN 3} {f : ZMod 3} (h1 : B * A = ce f * (A * B)) (h2 : Y * A = ce f * (A * Y)) : (Y * B⁻¹) * A = A * (Y * B⁻¹) := by
  have h3 : B⁻¹ * A = ce (-f) * (A * B⁻¹) := by
    have h4 : A * B⁻¹ = ce f * (B⁻¹ * A) := by
      calc A * B⁻¹ = B⁻¹ * (B * A) * B⁻¹ := by group
        _ = _ := by rw [h1, ← mul_assoc B⁻¹, ← ce_comm]; group
    rw [h4, ← mul_assoc, ← ce_add, neg_add_cancel, ce_zero, one_mul]
  rw [mul_assoc, h3, ← mul_assoc, ← ce_comm, mul_assoc, ← mul_assoc Y, h2, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ce_add, neg_add_cancel, ce_zero, one_mul, mul_assoc]

/-! ## The flat layers -/

/-- Layers whose links commute up to the flux. -/
def Flat (u : Q3) : Prop := ∀ i j, ex u i * ta i (ex u j) = ex u j * ta j (ex u i)

theorem nsq_eq_zero {M : FF} (h : nsq M = 0) : M = 0 := by
  unfold nsq at h
  funext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _).1 h i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h1 j (Finset.mem_univ j)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

theorem ent_inj {g h : SUN 3} (e : ent g = ent h) : g = h := Subtype.ext (by ext i j; exact congrFun (congrFun e i) j)

/-- **Two layers that cost nothing are equal and flat.** -/
theorem sQ_zero {u v : Q3} (h : sQ u v = 0) : v = u ∧ Flat u := by
  have h1 : ∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j), nsq (fc u v i j) = 0 := by unfold sQ at h; linarith
  have h2 : ∀ i j, i < j → ex u i * ta i (ex v j) = ex u j * ta j (ex v i) := fun i j hij => by
    have a1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => nsq_nonneg _).1 h1 i (Finset.mem_univ i)
    have a2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => nsq_nonneg _).1 a1 j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hij⟩)
    exact ent_inj (sub_eq_zero.1 (nsq_eq_zero a2))
  have hv : v = u := funext fun j => by
    have h3 := h2 0 j.succ (Fin.succ_pos j)
    have e0 : ∀ u, ex u 0 = 1 := fun _ => rfl
    rw [e0, e0, ta_zero, ta_one, one_mul, mul_one] at h3
    exact h3
  refine ⟨hv, fun i j => ?_⟩
  rw [hv] at h2
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h2 i j hij
  · rfl
  · exact (h2 j i hij).symm

theorem swap_ex (i j : Fin 4) : ∃ f, Ar j * Ar i = ce f * (Ar i * Ar j) := by
  have h := Ar_flux i j
  obtain ⟨a, ha⟩ := zz_ce i j
  obtain ⟨b, hb⟩ := zz_ce 0 j
  obtain ⟨c, hc⟩ := zz_ce 0 i
  exact ⟨a + -b + c, by rw [← h, ha, hb, hc, ce_inv, ce_add, ce_add]⟩

/-- **A flat layer is the flux, in other axes and with its first link turned by the centre.** -/
theorem flat_orbit {u : Q3} (hu : Flat u) : ∃ (k : ZMod 3) (g : SUN 3), u = trn ![k, 0, 0] (ga g 1) := by
  set X : Fin 4 → SUN 3 := fun i => ex u i * Ar i with hX
  have hXX : ∀ i j, X i * X j = (ex u i * ta i (ex u j)) * (Ar i * Ar j) := fun i j => by simp only [hX]; unfold ta; group
  have rel : ∀ {i j : Fin 4} {f : ZMod 3}, Ar j * Ar i = ce f * (Ar i * Ar j) → X j * X i = ce f * (X i * X j) := fun {i j f} h => by
    rw [hXX, hXX, h, hu j i, ← mul_assoc, ← ce_comm]; group
  -- the first two links
  have h12 : Ar 2 * Ar 1 = ce 2 * (Ar 1 * Ar 2) := by
    have h := shift_move 1
    have e : shiftSU = Ar 1 * Ar 2 := Ar_one_two.symm
    have h2 : Ar 1 * (Ar 2 * Ar 1) = Ar 1 * (ce 2 * (Ar 1 * Ar 2)) := by
      have h3 : shiftSU * Ar 1 = ce 2 * (Ar 1 * shiftSU) := h
      rw [e] at h3
      calc _ = Ar 1 * Ar 2 * Ar 1 := by group
        _ = _ := by rw [h3, ← mul_assoc (Ar 1) (ce 2), ← ce_comm]; group
    exact mul_left_cancel h2
  have hPR : ((X 1 : SUN 3) : M3) * ((X 1 * X 2 : SUN 3) : M3) = om • (((X 1 * X 2 : SUN 3) : M3) * ((X 1 : SUN 3) : M3)) := by
    have h1 : X 1 * (X 1 * X 2) = ce 1 * (X 1 * X 2 * X 1) := by
      have h2 := rel h12
      calc X 1 * (X 1 * X 2) = X 1 * (ce 1 * (ce 2 * (X 1 * X 2))) := by rw [← mul_assoc (ce 1), ← ce_add, show (1 : ZMod 3) + 2 = 0 from rfl, ce_zero, one_mul]
        _ = _ := by rw [← h2, ← mul_assoc (X 1) (ce 1), ← ce_comm]; group
    have h3 := congrArg (Subtype.val : SUN 3 → M3) h1
    have v1 : (1 : ZMod 3).val = 1 := rfl
    have h4 : ((ce 1 * (X 1 * X 2 * X 1) : SUN 3) : M3) = ((ce 1 : SUN 3) : M3) * (((X 1 * X 2 : SUN 3) : M3) * ((X 1 : SUN 3) : M3)) := rfl
    rw [h4, ce_coe, v1, pow_one, Matrix.smul_mul, Matrix.one_mul] at h3
    exact h3
  obtain ⟨g, k, hP, hR⟩ := pair_form hPR
  rw [← Ar_one_eq] at hP
  rw [← Ar_one_two] at hR
  have hX2 : X 2 = ce (-k) * (g * Ar 2 * g⁻¹) := by
    have : X 2 = (X 1)⁻¹ * (X 1 * X 2) := by group
    have h5 : (ce k * (g * Ar 1 * g⁻¹))⁻¹ = ce (-k) * (g * Ar 1 * g⁻¹)⁻¹ := by rw [_root_.mul_inv_rev, ce_inv, ce_comm]
    rw [this, hR, hP, h5]; group
  -- the third
  set Y := g⁻¹ * X 3 * g with hY
  have hY1 : ∀ (i : Fin 4) (c f : ZMod 3), X i = ce c * (g * Ar i * g⁻¹) → Ar 3 * Ar i = ce f * (Ar i * Ar 3) → Y * Ar i = ce f * (Ar i * Y) := fun i c f hi hf => by
    have h1 := rel hf
    rw [hi] at h1
    have h2 : X 3 * (g * Ar i * g⁻¹) = ce f * (g * Ar i * g⁻¹ * X 3) := by
      have h3 : ce c * (X 3 * (g * Ar i * g⁻¹)) = ce c * (ce f * (g * Ar i * g⁻¹ * X 3)) := by
        calc _ = X 3 * (ce c * (g * Ar i * g⁻¹)) := by rw [← mul_assoc, ce_comm]; group
          _ = ce f * (ce c * (g * Ar i * g⁻¹) * X 3) := h1
          _ = (ce f * ce c) * (g * Ar i * g⁻¹ * X 3) := by group
          _ = (ce c * ce f) * (g * Ar i * g⁻¹ * X 3) := by rw [ce_comm f]
          _ = _ := by group
      exact mul_left_cancel h3
    calc Y * Ar i = g⁻¹ * (X 3 * (g * Ar i * g⁻¹)) * g := by rw [hY]; group
      _ = _ := by rw [h2, ← mul_assoc g⁻¹, ← ce_comm, hY]; group
  obtain ⟨f1, hf1⟩ := swap_ex 1 3
  obtain ⟨f2, hf2⟩ := swap_ex 2 3
  have c1 := comm_quot hf1 (hY1 1 k f1 hP hf1)
  have c2 := comm_quot hf2 (hY1 2 (-k) f2 hX2 hf2)
  obtain ⟨m, hm⟩ := centre_of_comm (N := Y * (Ar 3)⁻¹) (by rw [← Ar_one_eq]; exact c1) (by rw [← Ar_one_two, ← mul_assoc, c1, mul_assoc, c2]; group)
  have hX3 : X 3 = ce m * (g * Ar 3 * g⁻¹) := by
    have h1 : Y = ce m * Ar 3 := by rw [← hm]; group
    have h2 : X 3 = g * Y * g⁻¹ := by rw [hY]; group
    rw [h2, h1, ← mul_assoc g, ← ce_comm]; group
  -- put the turns in one link
  set h := clockSU ^ (m + k).val * shiftSU ^ (k - m).val with hh
  refine ⟨2 * k - m, g * h, funext fun j => ?_⟩
  have hu' : ∀ i c, X i = ce c * (g * Ar i * g⁻¹) → ex u i = ce c * (g * Ar i * g⁻¹ * (Ar i)⁻¹) := fun i c hi => by
    have : ex u i = X i * (Ar i)⁻¹ := by simp only [hX]; group
    rw [this, hi]; group
  have goal : ∀ (i : Fin 4) (c d : ZMod 3), X i = ce c * (g * Ar i * g⁻¹) → c = d + ((m + k) * (![0, 0, 1, 2] : Fin 4 → ZMod 3) i + (k - m) * (![0, 2, 1, 1] : Fin 4 → ZMod 3) i) →
      ex u i = ce d * (g * h * 1 * (ta i (g * h))⁻¹) := fun i c d hi hc => by
    have ht := axes_turn (m + k) (k - m) i
    rw [← hh] at ht
    have e : g * h * 1 * (ta i (g * h))⁻¹ = g * (h * Ar i * h⁻¹) * g⁻¹ * (Ar i)⁻¹ := by unfold ta; group
    have hs : ∀ s, g * (ce s * Ar i) = ce s * (g * Ar i) := fun s => by rw [← mul_assoc, ← ce_comm, mul_assoc]
    rw [hu' i c hi, e, ht, hc, ce_add, hs]; group
  have z3 : (3 : ZMod 3) = 0 := rfl
  fin_cases j
  · exact goal 1 k (2 * k - m) hP (by simp; linear_combination (m - k) * z3)
  · exact goal 2 (-k) 0 hX2 (by simp; linear_combination (-k) * z3)
  · exact goal 3 m 0 hX3 (by simp; linear_combination (-k) * z3)

/-- **The changes of axes that keep the flux are those of the centre.** -/
theorem fix_centre {g : SUN 3} (h : ga g 1 = 1) : ∃ k, g = ce k := by
  have h1 : ∀ j : Fin 3, g * Ar j.succ = Ar j.succ * g := fun j => by
    have h2 : g * 1 * (ta j.succ g)⁻¹ = 1 := congrFun h j
    have h3 : g = ta j.succ g := by rw [mul_one] at h2; exact mul_inv_eq_one.1 h2
    unfold ta at h3
    calc g * Ar j.succ = (Ar j.succ * g * (Ar j.succ)⁻¹) * Ar j.succ := by rw [← h3]
      _ = _ := by group
  have a1 : g * Ar 1 = Ar 1 * g := h1 0
  have a2 : g * Ar 2 = Ar 2 * g := h1 1
  exact centre_of_comm (by rw [← Ar_one_eq]; exact a1) (by rw [← Ar_one_two, ← mul_assoc, a1, mul_assoc, a2]; group)

theorem ga_ce (k : ZMod 3) (u : Q3) : ga (ce k) u = u := by
  funext j
  have : ta j.succ (ce k) = ce k := by have := ta_ce j.succ k 1; rwa [mul_one, ta_one, mul_one] at this
  unfold ga; rw [this, ce_comm]; group

/-- **The three lowest places are different**: no change of axes undoes a turn of the first link. -/
theorem flat_apart {k : ZMod 3} {g : SUN 3} (h : trn ![k, 0, 0] (ga g 1) = 1) : k = 0 := by
  have e : ∀ (j : Fin 3), ce ((![k, 0, 0] : Fin 3 → ZMod 3) j) * (g * Ar j.succ * g⁻¹) = Ar j.succ := fun j => by
    have h1 : ce ((![k, 0, 0] : Fin 3 → ZMod 3) j) * (g * 1 * (ta j.succ g)⁻¹) = 1 := congrFun h j
    calc _ = ce ((![k, 0, 0] : Fin 3 → ZMod 3) j) * (g * 1 * (ta j.succ g)⁻¹) * Ar j.succ := by unfold ta; group
      _ = _ := by rw [h1, one_mul]
  have e1 : ce k * (g * Ar 1 * g⁻¹) = Ar 1 := e 0
  have e2 : g * Ar 2 * g⁻¹ = Ar 2 := by have := e 1; rwa [show (![k, 0, 0] : Fin 3 → ZMod 3) 1 = 0 from rfl, ce_zero, one_mul] at this
  have e3 : g * Ar 3 * g⁻¹ = Ar 3 := by have := e 2; rwa [show (![k, 0, 0] : Fin 3 → ZMod 3) 2 = 0 from rfl, ce_zero, one_mul] at this
  have h5 : g * (ce 1 * Ar 1) * g⁻¹ = ce 1 * Ar 1 := by
    rw [← Ar_two_three]
    calc _ = (g * Ar 2 * g⁻¹) * (g * Ar 3 * g⁻¹) := by group
      _ = _ := by rw [e2, e3]
  have h6 : g * Ar 1 * g⁻¹ = Ar 1 := by
    have : ce 1 * (g * Ar 1 * g⁻¹) = ce 1 * Ar 1 := by rw [← h5, ← mul_assoc g, ← ce_comm]; group
    exact mul_left_cancel this
  rw [h6] at e1
  exact ce_inj (mul_eq_right.1 e1)

end RH.CrystalStep
