import Mathlib
import Vendor.Whole.Dec14.GapSurvival.GapSurvival
import Vendor.Whole.Dec26.LightCoupling.DressedLight
import Vendor.Whole.Dec31.ThesisCh4.CharPoly
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 10 §10.1.1, §10.1.1b, §10.2.3: the effective action, its saddle, its Gamma-function integral

Thesis chapter 10 (September text, `new-physics@df9e46f0c`); work list `dag/plans/2027-01-01_thesis_ch10_lean_todo.md`,
items 3–6, 8, 10, 11, 13, 14, 19, 27, 29, 32, 33, 45, 58, 93, 94, 98, 100, 105, 109.

**The action.** `Γ_eff(z) = −z + log det(zI − B) + 122 log z` on `z > 3`, written over the fifteen real eigenvalues of
`B₂(167)` (the tree's `RH.GapSurvival.spec167`, with `BR = P diag(spec167) Q`): `gammaEff`, and `log det(zI − B)` is
`Σ log(z − λᵢ)` (`gammaEff_eq_det`). Its derivative `Γ'(z) = −1 + Σ 1/(z − λᵢ) + 122/z` (`hasDerivAt_gammaEff`).

**Where the 122 comes from (§10.1.1).** `z/(z − λ) = 1 + λ/(z − λ)` (`resolvent_shift`, in matrix form for every square
matrix), so `zΓ'(z) = −z + (122 + 15) + Σ λ/(z − λ)` (`saddle_identity`): **the saddle equation is ch. 6's Banach equation
`z = 137 + Tr[B(zI − B)⁻¹]`** (`saddle_iff`; the right side is the tree's `RH.DressedLight.steps`). So `122 = 137 − H(167)`
is forced, as the chapter says; `−zΓ'(z) = V_α'(z)` for ch. 6's potential `V_α(β) = ½(β − 137)² − Σλ log(β − λ)`
(`link_V`, `hasDerivAt_V`).

**The saddle is a maximum, and it is the only one.** `Γ'` is strictly decreasing on `(3, ∞)` (`gammaD_strictAnti`):
each `1/(z − λ)` and `122/z` decreases. So `Γ_eff` is strictly concave there and has at most one critical point; ch. 6's
fixed point (`RH.GapSurvival.alpha_fixed_point_167`) is one. **`saddle_exists_unique`: exactly one `z > 3` has `Γ'(z) = 0`,
and it lies in `[137.0315, 137.0322]`.** This is the exact content of the chapter's "unique fixed point" (§10.1.2) and its
`Γ''(z*) = −0.0073 < 0` (§10.1.1b). It is the saddle at shift 122 (the chapter's `137.0318670…`); CODATA's α⁻¹ needs the
shift `122 + δ` and is not claimed here (speculative).

**The Gamma tree (§10.1.1b).** `e^{Γ} = z^{122} e^{−z} det(zI − B)` (`exp_gammaEff`) and
**`∫₀^∞ z^{122} e^{−z} det(zI − B) dz = 122! · 49 236 337 454 724 545 874 032 077 556 403`** (`gamma_integral`): each
power `z^{122+k}` integrates to `(122 + k)!` and the charpoly's coefficients (the tree's `RH.ThesisCh4.cpZ`) sum them.

**Also here.** The Wilson determinant `det(I − κB) = Π(1 − κλᵢ)` is nonzero on `0 ≤ κ < 1/3` and zero at `κ = 1/3`
(`wilson_det`); the Laplacian `3 − λ` lies in `[0, 6]` (`laplacian_range`); the carré du champ and the cubic vertex of
§10.1.3a (`carre_du_champ`, `cubic_vertex`), completing the square (`complete_square`), the Gram numerator
(`gram_numerator`); the Hessian's terms have the sign of `λ` (`term_sign`) and the golden pair's two signs differ though
both are Fricke −1 (item 96).
-/

namespace RH.ThesisCh10.Action

open Matrix Real Finset
open RH.GapSurvival (spec167 P167 Q167 Q_mul_P B167_diag BR)

/-! ## 1. The eigenvalues -/

theorem lam_le (i : Fin 15) : spec167 i ≤ 3 := RH.GapSurvival.spec167_le i

theorem abs_lam_le (i : Fin 15) : |spec167 i| ≤ 3 := RH.GapSurvival.abs_spec167_le i

theorem sub_pos_of_three {z : ℝ} (hz : 3 < z) (i : Fin 15) : 0 < z - spec167 i := by linarith [lam_le i]

/-- `det(zI − B) = Π(z − λᵢ)`. -/
theorem det_eq_prod (z : ℝ) : (z • (1 : Matrix (Fin 15) (Fin 15) ℝ) - BR).det = ∏ i, (z - spec167 i) := by
  have hPQ : P167 * Q167 = 1 := mul_eq_one_comm.1 Q_mul_P
  have h : z • (1 : Matrix (Fin 15) (Fin 15) ℝ) - BR = P167 * diagonal (fun i => z - spec167 i) * Q167 := by
    rw [B167_diag]
    have : diagonal (fun i => z - spec167 i) = z • 1 - diagonal spec167 := by
      ext i j; by_cases hij : i = j <;> simp [diagonal, hij, one_apply]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPQ]
  rw [h, det_mul, det_mul, det_diagonal, mul_comm (P167.det), mul_assoc, ← det_mul, hPQ, det_one, mul_one]

/-- `det(I − κB) = Π(1 − κλᵢ)`. -/
theorem det_one_sub (κ : ℝ) : ((1 : Matrix (Fin 15) (Fin 15) ℝ) - κ • BR).det = ∏ i, (1 - κ * spec167 i) := by
  have hPQ : P167 * Q167 = 1 := mul_eq_one_comm.1 Q_mul_P
  have h : (1 : Matrix (Fin 15) (Fin 15) ℝ) - κ • BR = P167 * diagonal (fun i => 1 - κ * spec167 i) * Q167 := by
    rw [B167_diag]
    have : diagonal (fun i => 1 - κ * spec167 i) = 1 - κ • diagonal spec167 := by
      ext i j; by_cases hij : i = j <;> simp [diagonal, hij, one_apply]
    rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hPQ, Matrix.mul_smul, Matrix.smul_mul]
  rw [h, det_mul, det_mul, det_diagonal, mul_comm (P167.det), mul_assoc, ← det_mul, hPQ, det_one, mul_one]

/-! ## 2. The action and its derivative -/

/-- **The effective action** `Γ_eff(z) = −z + Σ log(z − λᵢ) + 122 log z`. -/
noncomputable def gammaEff (z : ℝ) : ℝ := -z + ∑ i, Real.log (z - spec167 i) + 122 * Real.log z

/-- It is the chapter's `−z + log det(zI − B) + 122 log z` on `z > 3`. -/
theorem gammaEff_eq_det {z : ℝ} (hz : 3 < z) :
    gammaEff z = -z + Real.log (z • (1 : Matrix (Fin 15) (Fin 15) ℝ) - BR).det + 122 * Real.log z := by
  rw [det_eq_prod, Real.log_prod fun i _ => (sub_pos_of_three hz i).ne']; rfl

/-- The derivative `Γ'(z) = −1 + Σ 1/(z − λᵢ) + 122/z`. -/
noncomputable def gammaD (z : ℝ) : ℝ := -1 + ∑ i, 1 / (z - spec167 i) + 122 / z

theorem hasDerivAt_gammaEff {z : ℝ} (hz : 3 < z) : HasDerivAt gammaEff (gammaD z) z := by
  have hz0 : z ≠ 0 := by linarith
  have h1 : HasDerivAt (fun y : ℝ => -y) (-1) z := (hasDerivAt_id z).neg
  have h2 : HasDerivAt (fun y => ∑ i, Real.log (y - spec167 i)) (∑ i, 1 / (z - spec167 i)) z := by
    apply HasDerivAt.fun_sum
    intro i _
    have := ((hasDerivAt_id z).sub_const (spec167 i)).log (sub_pos_of_three hz i).ne'
    simpa using this
  have h3 : HasDerivAt (fun y => 122 * Real.log y) (122 / z) z := by
    have := (Real.hasDerivAt_log hz0).const_mul 122
    simpa [div_eq_mul_inv] using this
  have := (h1.add h2).add h3
  exact this

/-- **`Tr[z(zI − B)⁻¹] = H + Tr[B(zI − B)⁻¹]`** (item 4) for every square matrix over every field. -/
theorem resolvent_shift {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n K) (z : K)
    (h : IsUnit (z • (1 : Matrix n n K) - B).det) :
    (z • (z • (1 : Matrix n n K) - B)⁻¹).trace = Fintype.card n + (B * (z • (1 : Matrix n n K) - B)⁻¹).trace := by
  set R := (z • (1 : Matrix n n K) - B)⁻¹ with hR
  have hinv : (z • (1 : Matrix n n K) - B) * R = 1 := Matrix.mul_nonsing_inv _ h
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at hinv
  have e : z • R = 1 + B * R := sub_eq_iff_eq_add.1 hinv
  rw [e, Matrix.trace_add, Matrix.trace_one]

/-- The same over the eigenvalues: `z/(z − λ) = 1 + λ/(z − λ)`, summed. -/
theorem shift_spec {z : ℝ} (hz : 3 < z) : ∑ i, z / (z - spec167 i) = 15 + ∑ i, spec167 i / (z - spec167 i) := by
  have : ∀ i, z / (z - spec167 i) = 1 + spec167 i / (z - spec167 i) := by
    intro i; have := (sub_pos_of_three hz i).ne'; field_simp; ring
  simp only [this, sum_add_distrib, sum_const, card_univ, Fintype.card_fin]; norm_num

/-- **The saddle identity** (item 5): `zΓ'(z) = −z + (122 + 15) + Σ λ/(z − λ)`. -/
theorem saddle_identity {z : ℝ} (hz : 3 < z) : z * gammaD z = -z + 137 + RH.DressedLight.steps z := by
  have hz0 : z ≠ 0 := by linarith
  have h := shift_spec hz
  simp only [gammaD, RH.DressedLight.steps, mul_add, Finset.mul_sum]
  have e : ∀ i, z * (1 / (z - spec167 i)) = z / (z - spec167 i) := fun i => by ring
  simp only [e, h]
  field_simp
  ring

/-- **The saddle equation is ch. 6's Banach equation** (item 5): `Γ'(z) = 0 ⟺ z = 137 + Σ λ/(z − λ)`. -/
theorem saddle_iff {z : ℝ} (hz : 3 < z) : gammaD z = 0 ↔ z = 137 + RH.DressedLight.steps z := by
  have hz0 : z ≠ 0 := by linarith
  have h := saddle_identity hz
  constructor
  · intro h0; rw [h0, mul_zero] at h; linarith
  · intro h1
    have : z * gammaD z = 0 := by rw [h]; linarith
    exact (mul_eq_zero.1 this).resolve_left hz0

/-- **`Γ'` is strictly decreasing on `(3, ∞)`** (item 10): `Γ_eff` is strictly concave, its saddle a maximum. -/
theorem gammaD_strictAnti : StrictAntiOn gammaD (Set.Ioi 3) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  simp only [gammaD]
  have h1 : ∑ i, 1 / (y - spec167 i) < ∑ i, 1 / (x - spec167 i) := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    exact one_div_lt_one_div_of_lt (sub_pos_of_three hx i) (by linarith)
  have h2 : 122 / y < 122 / x := div_lt_div_of_pos_left (by norm_num) (by linarith) hxy
  linarith

/-- **The saddle exists and is unique on `(3, ∞)`, in `[137.0315, 137.0322]`** (items 10, 17–18). -/
theorem saddle_exists_unique :
    ∃! z : ℝ, 3 < z ∧ gammaD z = 0 ∧ z ∈ Set.Icc (1370315 / 10000 : ℝ) (1370322 / 10000) := by
  obtain ⟨β, hβ, hfix, -, -, -, hwin, -⟩ := RH.GapSurvival.alpha_fixed_point_167
  have h3 : 3 < β := by linarith [hβ.1]
  have hs : gammaD β = 0 := by
    rw [saddle_iff h3]
    have : RH.GapSurvival.alpha167 β = 137 + RH.DressedLight.steps β := rfl
    rw [← this, hfix]
  refine ⟨β, ⟨h3, hs, hwin⟩, fun y ⟨hy3, hy0, _⟩ => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := gammaD_strictAnti hy3 h3 h; rw [hs, hy0] at this; exact lt_irrefl _ this
  · have := gammaD_strictAnti h3 hy3 h; rw [hs, hy0] at this; exact lt_irrefl _ this

/-- Every critical point on `(3, ∞)` is that one. -/
theorem saddle_unique {x y : ℝ} (hx : 3 < x) (hy : 3 < y) (h0x : gammaD x = 0) (h0y : gammaD y = 0) : x = y := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := gammaD_strictAnti hx hy h; linarith
  · have := gammaD_strictAnti hy hx h; linarith

/-! ## 3. The forms of the action -/

/-- **`−Γ_eff(z) = z − 137 log z − log det(I − B/z)`** (items 6, 11). -/
theorem neg_gammaEff {z : ℝ} (hz : 3 < z) :
    -gammaEff z = z - 137 * Real.log z - ∑ i, Real.log (1 - spec167 i / z) := by
  have hz0 : 0 < z := by linarith
  have e : ∀ i, Real.log (z - spec167 i) = Real.log z + Real.log (1 - spec167 i / z) := by
    intro i
    have h1 : 0 < 1 - spec167 i / z := by
      have := sub_pos_of_three hz i
      rw [sub_pos, div_lt_one hz0]; linarith
    rw [← Real.log_mul hz0.ne' h1.ne']; congr 1; field_simp
  simp only [gammaEff, e, sum_add_distrib, sum_const, card_univ, Fintype.card_fin]
  ring

/-- `log det(I − B/z) = Σ log(1 − λ/z)`. -/
theorem log_det_one_sub {z : ℝ} (hz : 3 < z) :
    Real.log ((1 : Matrix (Fin 15) (Fin 15) ℝ) - z⁻¹ • BR).det = ∑ i, Real.log (1 - spec167 i / z) := by
  have hz0 : 0 < z := by linarith
  have hpos : ∀ i, 0 < 1 - z⁻¹ * spec167 i := by
    intro i
    have := sub_pos_of_three hz i
    have : spec167 i / z < 1 := by rw [div_lt_one hz0]; linarith
    rw [← div_eq_inv_mul]; linarith
  rw [det_one_sub, Real.log_prod fun i _ => (hpos i).ne']
  simp [div_eq_inv_mul]

/-- **`e^{Γ} = z^{122} e^{−z} det(zI − B)`** (item 13). -/
theorem exp_gammaEff {z : ℝ} (hz : 3 < z) :
    Real.exp (gammaEff z) = z ^ 122 * Real.exp (-z) * (z • (1 : Matrix (Fin 15) (Fin 15) ℝ) - BR).det := by
  have hz0 : 0 < z := by linarith
  rw [gammaEff, Real.exp_add, Real.exp_add, Real.exp_sum, det_eq_prod]
  have : ∀ i, Real.exp (Real.log (z - spec167 i)) = z - spec167 i := fun i => Real.exp_log (sub_pos_of_three hz i)
  simp only [this]
  rw [show (122 : ℝ) * Real.log z = Real.log (z ^ 122) by rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
  ring

/-! ## 4. Ch. 6's potential -/

/-- Ch. 6's Banach potential at `δ = 0`: `V_α(β) = ½(β − 137)² − Σ λ log(β − λ)`. -/
noncomputable def Vpot (β : ℝ) : ℝ := (β - 137) ^ 2 / 2 - ∑ i, spec167 i * Real.log (β - spec167 i)

/-- Its derivative `V_α'(β) = β − 137 − Σ λ/(β − λ)`. -/
noncomputable def Vd (β : ℝ) : ℝ := β - 137 - RH.DressedLight.steps β

theorem hasDerivAt_V {β : ℝ} (hβ : 3 < β) : HasDerivAt Vpot (Vd β) β := by
  have h1 : HasDerivAt (fun y : ℝ => (y - 137) ^ 2 / 2) (β - 137) β := by
    have h := (((hasDerivAt_id' β).sub_const 137).fun_pow 2).div_const 2
    refine h.congr_deriv ?_
    norm_num
  have h2 : HasDerivAt (fun y => ∑ i, spec167 i * Real.log (y - spec167 i))
      (∑ i, spec167 i / (β - spec167 i)) β := by
    apply HasDerivAt.fun_sum
    intro i _
    have h := (((hasDerivAt_id' β).sub_const (spec167 i)).log (sub_pos_of_three hβ i).ne').const_mul (spec167 i)
    refine h.congr_deriv ?_
    ring
  refine (h1.sub h2).congr_deriv ?_
  simp only [Vd, RH.DressedLight.steps]

/-- **`−zΓ'(z) = V_α'(z)`** (items 8, 45): the two functionals are antiderivatives of one residual. -/
theorem link_V {z : ℝ} (hz : 3 < z) : -(z * gammaD z) = Vd z := by
  rw [saddle_identity hz, Vd]; ring

/-- **The same stationary point** (item 94). -/
theorem same_saddle {z : ℝ} (hz : 3 < z) : gammaD z = 0 ↔ Vd z = 0 := by
  have hz0 : z ≠ 0 := by linarith
  rw [← link_V hz]; constructor
  · intro h; rw [h]; ring
  · intro h; have : z * gammaD z = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hz0

/-- The Hessian `V_α''(β) = 1 + Σ λ/(β − λ)²` (item 93). -/
theorem hasDerivAt_Vd {β : ℝ} (hβ : 3 < β) :
    HasDerivAt Vd (1 + ∑ i, spec167 i / (β - spec167 i) ^ 2) β := by
  have h2 : HasDerivAt (fun y => ∑ i, spec167 i / (y - spec167 i))
      (∑ i, -(spec167 i / (β - spec167 i) ^ 2)) β := by
    apply HasDerivAt.fun_sum
    intro i _
    have h := (((hasDerivAt_id' β).sub_const (spec167 i)).fun_inv (sub_pos_of_three hβ i).ne').const_mul (spec167 i)
    refine h.congr_deriv ?_
    ring
  have h := ((hasDerivAt_id' β).sub_const 137).sub h2
  have e : Vd = fun y => y - 137 - ∑ i, spec167 i / (y - spec167 i) := by
    funext y; simp only [Vd, RH.DressedLight.steps]
  rw [e]
  refine h.congr_deriv ?_
  simp only [Finset.sum_neg_distrib]; ring

/-- **Each Hessian term has the sign of its eigenvalue** (item 93). -/
theorem term_sign {l β : ℝ} (h : β ≠ l) : (0 < l / (β - l) ^ 2 ↔ 0 < l) ∧ (l / (β - l) ^ 2 < 0 ↔ l < 0) := by
  have hp : 0 < (β - l) ^ 2 := by have : β - l ≠ 0 := sub_ne_zero.2 h; positivity
  refine ⟨div_pos_iff_of_pos_right hp, ?_⟩
  rw [div_lt_iff₀ hp, zero_mul]

/-! ## 5. The Gamma-function tree -/

/-- The charpoly's coefficients, constant term first (the tree's `RH.ThesisCh4.cpZ`). -/
def cpc : Fin 16 → ℤ := ![27, 324, -1113, -710, 3351, 550, -3778, 10, 2066, -212, -578, 99, 78, -17, -4, 1]

theorem cpZ_coeffs : RH.ThesisCh4.cpZ = ∑ k : Fin 16, Polynomial.C (cpc k) * Polynomial.X ^ (k : ℕ) := by
  simp only [RH.ThesisCh4.cpZ, cpc, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp
  ring

/-- `det(zI − B)` is the charpoly evaluated: `Σ c_k z^k`. -/
theorem det_eq_poly (z : ℝ) :
    (z • (1 : Matrix (Fin 15) (Fin 15) ℝ) - BR).det = ∑ k : Fin 16, (cpc k : ℝ) * z ^ (k : ℕ) := by
  have h1 : (z • (1 : Matrix (Fin 15) (Fin 15) ℝ) - BR).det = BR.charpoly.eval z := by
    rw [Matrix.eval_charpoly]; congr 1; ext i j; simp [Matrix.scalar_apply, Matrix.smul_apply, one_apply, Matrix.diagonal_apply]
  have h2 : BR.charpoly = (RH.ThesisCh4.cpZ).map (Int.castRingHom ℝ) := by
    have hb : RH.Thesis.Framework.Brandt.B167 = RH.Connect.BrandtCharpoly.brandt167 := by decide +kernel
    have : BR = RH.Connect.BrandtCharpoly.brandt167.map (Int.castRingHom ℝ) := by rw [← hb]; rfl
    rw [this, Matrix.charpoly_map, RH.ThesisCh4.charpoly_eq]
  rw [h1, h2, cpZ_coeffs, Polynomial.map_sum, Polynomial.eval_finsetSum]
  simp

/-- `∫₀^∞ x^n e^{−x} dx = n!`. -/
theorem integral_pow_exp (n : ℕ) : ∫ x in Set.Ioi (0 : ℝ), x ^ n * Real.exp (-x) = (Nat.factorial n : ℝ) := by
  have h := Real.Gamma_eq_integral (show (0 : ℝ) < n + 1 by positivity)
  rw [Real.Gamma_nat_eq_factorial] at h
  rw [h]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  rw [show ((n : ℝ) + 1 - 1) = (n : ℕ) by ring, Real.rpow_natCast, mul_comm]

theorem integrable_pow_exp (n : ℕ) :
    MeasureTheory.IntegrableOn (fun x : ℝ => x ^ n * Real.exp (-x)) (Set.Ioi 0) := by
  have h := Real.GammaIntegral_convergent (show (0 : ℝ) < n + 1 by positivity)
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
  dsimp only
  rw [show ((n : ℝ) + 1 - 1) = (n : ℕ) by ring, Real.rpow_natCast, mul_comm]

/-- **The Gamma-function integral** (item 14):
`∫₀^∞ z^{122} e^{−z} det(zI − B) dz = 122! · 49 236 337 454 724 545 874 032 077 556 403`. -/
theorem gamma_integral :
    ∫ z in Set.Ioi (0 : ℝ), z ^ 122 * Real.exp (-z) * (z • (1 : Matrix (Fin 15) (Fin 15) ℝ) - BR).det =
      (Nat.factorial 122 : ℝ) * 49236337454724545874032077556403 := by
  have e : ∀ z : ℝ, z ^ 122 * Real.exp (-z) * (z • (1 : Matrix (Fin 15) (Fin 15) ℝ) - BR).det =
      ∑ k : Fin 16, (cpc k : ℝ) * (z ^ (122 + (k : ℕ)) * Real.exp (-z)) := by
    intro z; rw [det_eq_poly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add]; ring
  simp_rw [e]
  rw [MeasureTheory.integral_finsetSum Finset.univ
    (fun (k : Fin 16) _ => (integrable_pow_exp (122 + (k : ℕ))).const_mul (cpc k : ℝ))]
  simp_rw [MeasureTheory.integral_const_mul, integral_pow_exp]
  have hz : (∑ k : Fin 16, cpc k * ((Nat.factorial (122 + (k : ℕ)) : ℕ) : ℤ)) =
      (Nat.factorial 122 : ℤ) * 49236337454724545874032077556403 := by decide +kernel
  exact_mod_cast hz

/-! ## 6. The Wilson determinant, the Laplacian, the finite scalar square -/

/-- **The Wilson determinant** (item 105): `det(I − κB) ≠ 0` for `0 ≤ κ < 1/3`; it vanishes at `κ = 1/3` when `3` is an
eigenvalue (`hphoton`, the photon). -/
theorem wilson_det {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 1 / 3) : ((1 : Matrix (Fin 15) (Fin 15) ℝ) - κ • BR).det ≠ 0 := by
  rw [det_one_sub]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  have := abs_lam_le i
  have : κ * spec167 i ≤ κ * 3 := mul_le_mul_of_nonneg_left (le_of_abs_le this) h0
  linarith

theorem wilson_det_third {i : Fin 15} (hphoton : spec167 i = 3) :
    ((1 : Matrix (Fin 15) (Fin 15) ℝ) - (1 / 3 : ℝ) • BR).det = 0 := by
  rw [det_one_sub]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hphoton]; norm_num)

/-- **The Laplacian's spectrum lies in `[0, 6]`** (item 109). -/
theorem laplacian_range (i : Fin 15) : 0 ≤ 3 - spec167 i ∧ 3 - spec167 i ≤ 6 := by
  have := abs_le.1 (abs_lam_le i); constructor <;> linarith

/-- **The margin** (item 100): the photon `3 > 2√2`, and `|λ| ≤ 3` for all fifteen. -/
theorem margin : 2 * Real.sqrt 2 < 3 ∧ ∀ i, |spec167 i| ≤ 3 := by
  refine ⟨?_, abs_lam_le⟩
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

/-- **The carré du champ** (item 27): for `B` with row sums `d` and `H = dI − B`,
`½Σ_j B_ij(f_i − f_j)(g_i − g_j) = ½(f_i(Hg)_i + g_i(Hf)_i − (H(fg))_i)`. -/
theorem carre_du_champ {n : Type*} [Fintype n] (B : Matrix n n ℝ) (d : ℝ) (hd : ∀ i, ∑ j, B i j = d)
    (f g : n → ℝ) (i : n) :
    (1 / 2) * ∑ j, B i j * (f i - f j) * (g i - g j) =
      (1 / 2) * (f i * (d * g i - (B *ᵥ g) i) + g i * (d * f i - (B *ᵥ f) i) - (d * (f i * g i) - (B *ᵥ (f * g)) i)) := by
  rw [← hd i]
  simp only [mulVec, dotProduct, Pi.mul_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  congr 1
  funext j; ring

/-- **Completing the square** (item 29): `⟨F, E⟩ − ½⟨F, F⟩ = ½⟨E, E⟩ − ½⟨F − E, F − E⟩` for a symmetric bilinear form. -/
theorem complete_square {V : Type*} [AddCommGroup V] [Module ℝ V] (b : LinearMap.BilinForm ℝ V)
    (hb : b.IsSymm) (F E : V) :
    b F E - (1 / 2) * b F F = (1 / 2) * b E E - (1 / 2) * b (F - E) (F - E) := by
  have h : b E F = b F E := hb.eq E F
  simp only [map_sub, LinearMap.sub_apply]
  rw [h]; ring

/-- **The cubic vertex** (item 32): for `H`-eigenvectors `Hψ_b = μ_bψ_b`, `Hψ_c = μ_cψ_c` and `⟨ψ_a, Hx⟩ = μ_a⟨ψ_a, x⟩`,
`⟨ψ_a, ½(ψ_b Hψ_c + ψ_c Hψ_b − H(ψ_bψ_c))⟩ = ½(μ_b + μ_c − μ_a)⟨ψ_a, ψ_bψ_c⟩`. -/
theorem cubic_vertex {V : Type*} [CommRing V] [Algebra ℝ V] (ip : V →ₗ[ℝ] ℝ) (H : V →ₗ[ℝ] V)
    (pa pb pc : V) (ma mb mc : ℝ) (hb : H pb = mb • pb) (hc : H pc = mc • pc)
    (ha : ∀ x, ip (pa * H x) = ma * ip (pa * x)) :
    ip (pa * ((1 / 2 : ℝ) • (pb * H pc + pc * H pb - H (pb * pc)))) = (1 / 2) * (mb + mc - ma) * ip (pa * (pb * pc)) := by
  rw [mul_smul_comm, map_smul, mul_sub, mul_add, map_sub, map_add, ha, hb, hc]
  rw [mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  rw [mul_comm pc pb]; ring

/-- **The Gram numerator** (item 33): `A(p², q², (p + q)²) = 2[p²q² − (p·q)²]`, `A(x, y, z) = xy + xz + yz − ½(x² + y² + z²)`. -/
theorem gram_numerator {n : Type*} [Fintype n] (p q : n → ℝ) :
    (p ⬝ᵥ p) * (q ⬝ᵥ q) + (p ⬝ᵥ p) * ((p + q) ⬝ᵥ (p + q)) + (q ⬝ᵥ q) * ((p + q) ⬝ᵥ (p + q)) -
        (1 / 2) * ((p ⬝ᵥ p) ^ 2 + (q ⬝ᵥ q) ^ 2 + ((p + q) ⬝ᵥ (p + q)) ^ 2) =
      2 * ((p ⬝ᵥ p) * (q ⬝ᵥ q) - (p ⬝ᵥ q) ^ 2) := by
  have hz : (p + q) ⬝ᵥ (p + q) = p ⬝ᵥ p + 2 * (p ⬝ᵥ q) + q ⬝ᵥ q := by
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm q p]; ring
  rw [hz]; ring

/-- Item 19: `3/(12·11)² = 1/5808`, against the tree's contraction bound `5/1936`. -/
theorem K_arith : (3 : ℚ) / (12 * 11) ^ 2 = 1 / 5808 ∧ (1 : ℚ) / 5808 < 5 / 1936 := by norm_num

/-- Item 98: the genus of `X₀(p)` is 14 at 167, 173, 181 (`(p + 1)/12`, `(p − 5)/12`, `(p − 13)/12` by `p mod 12`). -/
theorem genus_fourteen : (167 + 1) / 12 = 14 ∧ (173 - 5) / 12 = 14 ∧ (181 - 13) / 12 = 14 ∧ 167 % 12 = 11 ∧
    173 % 12 = 5 ∧ 181 % 12 = 1 := by decide

end RH.ThesisCh10.Action
