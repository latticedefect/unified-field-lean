import Vendor.Whole.Jan01.TowerStitch.Tower
import Vendor.Whole.Jan01.CuspDressing.CuspDressing
import Theorems.Thm_YangMills_level167_two_ramanujan

/-!
# The last term of the α equation is the Hecke tower of the network at 167, read with the weight `1/240`

Tom, 2027-01-01: "can you connect this to the dervication of alpha".

**What the tree had**, used by name. The rule for the last term of the α equation, `δ = (1/240) · det'(1 − zB + 2z²)²` at `z = 1/240`, with `det'` Ihara's determinant of the network at 167 less the photon's factor (`RH.CuspDressing.ihara`, `cuspDet`, `deltaRule`; the equation with it has the one solution `137.0359991494…`, `cusp_coupling`). The tower `T_{q^m}` of Hecke's recursion, on every cusp mode the grating `√qᵐ χ_m(θ)` (`RH.TowerStitch.tower_is_grating`, join 939). Neither file used the other.

**The tower sums to Ihara's factor.**
* **`tower_partial`**: for every matrix `T` over every commutative ring, `((1 + qz²) − zT) · Σ_{m ≤ N} zᵐ T_{q^m} = 1 − z^{N+1}(T_{q^{N+1}} − qz T_{q^N})`, exactly. So Ihara's matrix is inverted by the generating function of the tower, to every order (`ihara_tower` at 167).
* **`hasSum_heckePow`**, **`tower_series`**: on every cusp mode, for `|z|√q < 1`, `Σ_m zᵐ √qᵐ χ_m(θ) = (1 − zλ + qz²)⁻¹`: the grating of `m + 1` slits summed with the weight `(z√q)ᵐ`. `photon_series`: on the photon `Σ_m zᵐ σ₁(qᵐ) = 1/((1 − z)(1 − qz))`.
* **`det_tower_factor`**: on every such network Ihara's determinant is the product of the modes' factors.

**At 167.**
* **`cuspDet_is_modes`**: `det'(1 − zB + 2z²)` at `z = 1/240` is the product over the 14 cusp modes of `1 − zλ + 2z²`.
* **`delta_is_tower`**: so `δ = (1/240) ∏_k S_k⁻²`, `S_k = Σ_m (1/240)ᵐ √2ᵐ χ_m(θ_k)`, the Hecke tower at 2 of the mode `k` read with the weight `1/240`.

**What it teaches.** The determinant in `δ` is not a new object: it is the network's Hecke tower at the prime 2, every power `2ᵐ`, each step weighed by `1/240`, inverted. Each factor is one cusp mode's grating, summed.

**Triviality check.** `tower_partial` is Hecke's identity `Σ T_{q^m} Xᵐ = (1 − T X + qX²)⁻¹`, written as a finite identity; `delta_is_tower` is it at the network's modes with the spectral theorem. It rewrites `δ` exactly. The weight `1/240` is the chance of one root of `E₈` (`RH.CuspDressing.chance_240`, used in `Saddle.lean`), the square the two spins of matter's sea and the photon left out because light is not matter's (`RH.CuspDressing.sea_det`); `α` is derived (`cusp_coupling`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TowerStitch

theorem entries_eq : RH.Thesis.Framework.Brandt.B167 = Matrix.of fun i j => (YangMills.brandt167 i j : ℤ) := by decide +kernel

open Real Finset Matrix Polynomial YangMills RH.HoleNetwork RH.DensityShtuka RH.BoostRotation
open RH.MeasurementFrobenius (heckePowM)

/-! ## The tower inverts Ihara's matrix -/

section ring
variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

theorem heckePowM_two (q : R) (T : Matrix n n R) (k : ℕ) : heckePowM q T (k + 2) = T * heckePowM q T (k + 1) - q • heckePowM q T k := rfl

/-- **Hecke's identity as a finite identity**: Ihara's matrix times the tower's generating sum. -/
theorem tower_partial (q z : R) (T : Matrix n n R) (N : ℕ) :
    ((1 + q * z ^ 2) • (1 : Matrix n n R) - z • T) * ∑ m ∈ range (N + 1), z ^ m • heckePowM q T m =
      1 - z ^ (N + 1) • (heckePowM q T (N + 1) - (q * z) • heckePowM q T N) := by
  induction N with
  | zero =>
    simp only [zero_add, sum_range_one, pow_zero, one_smul, heckePowM, mul_one, pow_one]
    module
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih, heckePowM_two]
    simp only [sub_mul, smul_mul_assoc, one_mul, mul_smul_comm, smul_sub, smul_smul, mul_sub, pow_succ]
    module

end ring

/-! ## On one mode -/

/-- **The tower summed with a weight**: if `|T_{q^m}| ≤ (m + 1) ρᵐ` and `|z| ρ < 1`, then `Σ zᵐ T_{q^m} = (1 − λz + qz²)⁻¹`. -/
theorem hasSum_heckePow {q lam z ρ : ℝ} (hb : ∀ m : ℕ, |heckePow q lam m| ≤ (m + 1) * ρ ^ m) (hρ : 0 ≤ ρ) (hz : |z| * ρ < 1)
    (hne : 1 - lam * z + q * z ^ 2 ≠ 0) : HasSum (fun m => z ^ m * heckePow q lam m) (1 - lam * z + q * z ^ 2)⁻¹ := by
  set c : ℕ → ℝ := fun m => z ^ m * heckePow q lam m with hc
  set r := |z| * ρ
  have hr0 : 0 ≤ r := by positivity
  have hs : Summable c := by
    refine Summable.of_norm_bounded (g := fun m : ℕ => (m : ℝ) ^ 1 * r ^ m + r ^ m)
      ((summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hz)).add (summable_geometric_of_lt_one hr0 hz)) fun m => ?_
    rw [Real.norm_eq_abs, hc, abs_mul, abs_pow]
    calc |z| ^ m * |heckePow q lam m| ≤ |z| ^ m * ((m + 1) * ρ ^ m) := mul_le_mul_of_nonneg_left (hb m) (by positivity)
      _ = (m : ℝ) ^ 1 * r ^ m + r ^ m := by rw [mul_pow]; ring
  have hrec : ∀ i, c (i + 2) = lam * z * c (i + 1) - q * z ^ 2 * c i := fun i => by
    simp only [hc, heckePow]; ring
  have c0 : c 0 = 1 := by simp [hc, heckePow]
  have c1 : c 1 = z * lam := by simp [hc, heckePow]
  have h2 := hs.sum_add_tsum_nat_add 2
  have h1 := hs.sum_add_tsum_nat_add 1
  rw [sum_range_one, c0] at h1
  rw [sum_range_succ, sum_range_one, c0, c1] at h2
  have s1 : Summable fun i => c (i + 1) := (summable_nat_add_iff 1).2 hs
  have e : (∑' i, c (i + 2)) = lam * z * (∑' i, c (i + 1)) - q * z ^ 2 * (∑' i, c i) := by
    rw [tsum_congr hrec, (s1.mul_left _).tsum_sub (hs.mul_left _), tsum_mul_left, tsum_mul_left]
  have key : (∑' i, c i) * (1 - lam * z + q * z ^ 2) = 1 := by
    have a : (∑' i, c (i + 1)) = (∑' i, c i) - 1 := by linarith
    have b : (∑' i, c (i + 2)) = (∑' i, c i) - 1 - z * lam := by linarith
    rw [a, b] at e
    linear_combination e
  rw [show (1 - lam * z + q * z ^ 2)⁻¹ = ∑' i, c i from (eq_inv_of_mul_eq_one_left key).symm]
  exact hs.hasSum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : HalfStepFamily ι)

/-- **On every cusp mode the grating, summed with the weight `(z√q)ᵐ`, is one over Ihara's factor.** -/
theorem tower_series (h : F.Ramanujan) (hq : 0 < F.q) (k : Cusp F) {z : ℝ} (hz : |z| * √(F.q : ℝ) < 1) :
    HasSum (fun m => z ^ m * (√(F.q : ℝ) ^ m * su2Char m (modeAngle F k))) (1 - z * heckeVal F k + F.q * z ^ 2)⁻¹ := by
  have hq0 : (0 : ℝ) ≤ F.q := Nat.cast_nonneg _
  have hs := Real.sq_sqrt hq0
  have hl := heckeVal_eq F h hq k
  have hb : ∀ m : ℕ, |heckePow F.q (heckeVal F k) m| ≤ (m + 1) * √(F.q : ℝ) ^ m := fun m => by
    rw [hl, heckePow_rotation hq0]; exact tower_bound' F h hq k m
  have hlam : |heckeVal F k| ≤ 2 * √(F.q : ℝ) := cusp_cone F h k
  have hne : 0 < 1 - heckeVal F k * z + F.q * z ^ 2 := by
    have h1 : heckeVal F k * z ≤ 2 * √(F.q : ℝ) * |z| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hlam (abs_nonneg _))
    have h2 : (F.q : ℝ) * z ^ 2 = (√(F.q : ℝ) * |z|) ^ 2 := by rw [mul_pow, hs, sq_abs]
    have h4 : √(F.q : ℝ) * |z| < 1 := by rw [mul_comm]; exact hz
    have h3 : 0 < (1 - √(F.q : ℝ) * |z|) ^ 2 := by nlinarith
    nlinarith
  have hb' : ∀ m : ℕ, heckePow F.q (heckeVal F k) m = √(F.q : ℝ) ^ m * su2Char m (modeAngle F k) := fun m => by
    rw [hl, heckePow_rotation hq0]
  have H := hasSum_heckePow hb (Real.sqrt_nonneg _) hz hne.ne'
  simp only [hb'] at H
  convert H using 2; ring

/-- **On the photon** the tower is `σ₁(qᵐ)`, and summed it is `1/((1 − z)(1 − qz))`. -/
theorem photon_series {q z : ℝ} (hq : 1 ≤ q) (hz : |z| * q < 1) :
    HasSum (fun m => z ^ m * ∑ j ∈ range (m + 1), q ^ j) ((1 - z) * (1 - q * z))⁻¹ := by
  have hb : ∀ m : ℕ, |heckePow q (q + 1) m| ≤ (m + 1) * q ^ m := fun m => by
    rw [heckePow_vacuum, abs_of_nonneg (sum_nonneg fun j _ => by positivity)]
    calc ∑ j ∈ range (m + 1), q ^ j ≤ ∑ _j ∈ range (m + 1), q ^ m := sum_le_sum fun j hj => pow_le_pow_right₀ hq (by simpa [Nat.lt_succ_iff] using hj)
      _ = (m + 1) * q ^ m := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have hz1 : |z| < 1 := by nlinarith [abs_nonneg z]
  have hne : (1 - z) * (1 - q * z) ≠ 0 := by
    have a : 0 < 1 - z := by linarith [le_abs_self z]
    have b : 0 < 1 - q * z := by nlinarith [le_abs_self z, neg_abs_le z]
    positivity
  have H := hasSum_heckePow hb (by linarith) hz (by rw [show 1 - (q + 1) * z + q * z ^ 2 = (1 - z) * (1 - q * z) by ring]; exact hne)
  rw [show 1 - (q + 1) * z + q * z ^ 2 = (1 - z) * (1 - q * z) by ring] at H
  simpa only [heckePow_vacuum] using H

/-! ## Ihara's determinant is the product of the modes -/

/-- **On every network Ihara's determinant is the product of the modes' factors.** -/
theorem det_tower_factor (c z : ℝ) : ((c • (1 : Matrix ι ι ℝ)) - z • B F).det = ∏ k, (c - z * heckeVal F k) := by
  obtain ⟨D, hD⟩ : ∃ D : Matrix ι ι ℝ, D = diagonal fun i => √(F.mass i) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Matrix ι ι ℝ, E = diagonal fun i => 1 / √(F.mass i) := ⟨_, rfl⟩
  have hED : E * D = 1 := by
    rw [hD, hE, diagonal_mul_diagonal]; convert diagonal_one using 2; funext i; have := (sqrt_mass_pos F i).ne'; field_simp
  have hc : symLap F = D * lap F * E := by rw [hD, hE]; exact symLap_conj F
  have hlap : lap F = ((F.q : ℝ) + 1) • (1 : Matrix ι ι ℝ) - B F := by
    ext i j; by_cases hij : i = j <;> simp [lap, B, Matrix.one_apply, hij]
  have hS : lap F = E * symLap F * D := by
    rw [hc]
    calc lap F = (E * D) * lap F * (E * D) := by rw [hED, Matrix.one_mul, Matrix.mul_one]
      _ = E * (D * lap F * E) * D := by simp only [Matrix.mul_assoc]
  have hB : B F = ((F.q : ℝ) + 1) • (1 : Matrix ι ι ℝ) - E * symLap F * D := by rw [← hS, hlap]; abel
  have hR : E * ((c - z * ((F.q : ℝ) + 1)) • (1 : Matrix ι ι ℝ) + z • symLap F) * D =
      (c - z * ((F.q : ℝ) + 1)) • (1 : Matrix ι ι ℝ) + z • (E * symLap F * D) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hED, Matrix.mul_smul, Matrix.smul_mul]
  have e : c • (1 : Matrix ι ι ℝ) - z • B F = E * ((c - z * ((F.q : ℝ) + 1)) • (1 : Matrix ι ι ℝ) + z • symLap F) * D := by
    rw [hR, hB]; module
  have hdet : (E * ((c - z * ((F.q : ℝ) + 1)) • (1 : Matrix ι ι ℝ) + z • symLap F) * D).det = ((c - z * ((F.q : ℝ) + 1)) • (1 : Matrix ι ι ℝ) + z • symLap F).det := by
    rw [det_mul, det_mul, mul_comm (det E), mul_assoc, ← det_mul, hED, det_one, mul_one]
  have hcp := (symLap_isHermitian F).charpoly_eq
  rw [e, hdet]
  by_cases hz : z = 0
  · subst hz; simp [heckeVal, prod_const]
  · have e2 : (c - z * ((F.q : ℝ) + 1)) • (1 : Matrix ι ι ℝ) + z • symLap F = (-z) • (Matrix.scalar ι (-(c - z * ((F.q : ℝ) + 1)) / z) - symLap F) := by
      rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, smul_sub, smul_smul]
      have : -z * (-(c - z * ((F.q : ℝ) + 1)) / z) = c - z * ((F.q : ℝ) + 1) := by field_simp
      rw [this]; module
    rw [e2, det_smul, ← eval_charpoly, hcp, eval_prod, ← card_univ, ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    simp only [eval_sub, eval_X, eval_C, RCLike.ofReal_real_eq_id, id, heckeVal]
    field_simp; ring

/-! ## At 167 -/

abbrev F167 : HalfStepFamily (Fin 15) := YangMills.level167_two

theorem entries_167 (i j : Fin 15) : RH.Thesis.Framework.Brandt.B167 i j = (YangMills.brandt167 i j : ℤ) := congrFun (congrFun entries_eq i) j

/-- **The tower inverts Ihara's matrix at 167**, to every order. -/
theorem ihara_tower (z : ℚ) (N : ℕ) :
    ((1 + 2 * z ^ 2) • (1 : Matrix (Fin 15) (Fin 15) ℚ) - z • RH.CuspDressing.BQ) * ∑ m ∈ range (N + 1), z ^ m • heckePowM 2 RH.CuspDressing.BQ m =
      1 - z ^ (N + 1) • (heckePowM 2 RH.CuspDressing.BQ (N + 1) - (2 * z) • heckePowM 2 RH.CuspDressing.BQ N) :=
  tower_partial 2 z _ N

theorem ihara_real (z : ℚ) : ((RH.CuspDressing.ihara z : ℚ) : ℝ) = ∏ k, (1 - (z : ℝ) * heckeVal F167 k + 2 * (z : ℝ) ^ 2) := by
  have e : (Rat.castHom ℝ).mapMatrix ((1 + 2 * z ^ 2) • (1 : Matrix (Fin 15) (Fin 15) ℚ) - z • RH.CuspDressing.BQ) =
      ((1 + 2 * (z : ℝ) ^ 2) • (1 : Matrix (Fin 15) (Fin 15) ℝ)) - (z : ℝ) • B F167 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have hb := entries_167 i i
      simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, B, RH.CuspDressing.BQ, hb, F167, YangMills.level167_two]
    · have hb := entries_167 i j
      simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hij, B, RH.CuspDressing.BQ, hb, F167, YangMills.level167_two]
  have c : ((RH.CuspDressing.ihara z : ℚ) : ℝ) = (Rat.castHom ℝ) (RH.CuspDressing.ihara z) := rfl
  rw [c, RH.CuspDressing.ihara, RingHom.map_det, e, det_tower_factor]
  refine prod_congr rfl fun k _ => ?_
  ring

theorem ramanujan_167 : F167.Ramanujan := YangMills.level167_two_ramanujan

/-- **`det'` at 167 is the product over the 14 cusp modes.** -/
theorem cuspDet_is_modes {z : ℚ} (hz : 1 - 3 * z + 2 * z ^ 2 ≠ 0) :
    ((RH.CuspDressing.cuspDet z : ℚ) : ℝ) = ∏ k : Cusp F167, (1 - (z : ℝ) * heckeVal F167 k + 2 * (z : ℝ) ^ 2) := by
  classical
  have hq : 2 ≤ F167.q := le_rfl
  obtain ⟨k0, hk0⟩ := exists_zero (symLap_isHermitian F167)
  have h1 : Fintype.card {k : Fin 15 // (symLap_isHermitian F167).eigenvalues k = 0} = 1 :=
    Fintype.card_eq_one_iff.2 ⟨⟨k0, hk0⟩, fun k => Subtype.ext (zero_unique (symLap_isHermitian F167) ramanujan_167 hq k.2 hk0)⟩
  have hsplit := Fintype.prod_subtype_mul_prod_subtype (fun k : Fin 15 => (symLap_isHermitian F167).eigenvalues k = 0)
    (fun k => 1 - (z : ℝ) * heckeVal F167 k + 2 * (z : ℝ) ^ 2)
  have hph : ∏ k : {k : Fin 15 // (symLap_isHermitian F167).eigenvalues k = 0}, (1 - (z : ℝ) * heckeVal F167 k + 2 * (z : ℝ) ^ 2) = 1 - 3 * (z : ℝ) + 2 * (z : ℝ) ^ 2 := by
    have e : ∀ k : {k : Fin 15 // (symLap_isHermitian F167).eigenvalues k = 0}, 1 - (z : ℝ) * heckeVal F167 k + 2 * (z : ℝ) ^ 2 = 1 - 3 * (z : ℝ) + 2 * (z : ℝ) ^ 2 := fun k => by
      rw [heckeVal, k.2, show (F167.q : ℝ) = 2 by norm_num [F167, YangMills.level167_two]]; ring
    simp only [e, prod_const, card_univ, h1, pow_one]
  have hz' : (1 - 3 * (z : ℝ) + 2 * (z : ℝ) ^ 2) ≠ 0 := by exact_mod_cast hz
  rw [RH.CuspDressing.cuspDet, Rat.cast_div, ihara_real, ← hsplit, hph]
  push_cast
  exact mul_div_cancel_left₀ _ hz'

/-- **The last term of the α equation is the Hecke tower at 2 of the cusp modes at 167, read with the weight `1/240`.** -/
theorem delta_is_tower :
    ((RH.CuspDressing.deltaRule : ℚ) : ℝ) = 1 / 240 * ∏ k : Cusp F167, (∑' m : ℕ, (1 / 240 : ℝ) ^ m * (√2 ^ m * su2Char m (modeAngle F167 k)))⁻¹ ^ 2 ∧
      ∀ k : Cusp F167, HasSum (fun m : ℕ => (1 / 240 : ℝ) ^ m * (√2 ^ m * su2Char m (modeAngle F167 k))) (1 - (1 / 240) * heckeVal F167 k + 2 * (1 / 240) ^ 2)⁻¹ := by
  have hq : 0 < F167.q := by norm_num [F167, YangMills.level167_two]
  have hq2 : (F167.q : ℝ) = 2 := by norm_num [F167, YangMills.level167_two]
  have hz : |(1 / 240 : ℝ)| * √(F167.q : ℝ) < 1 := by
    rw [hq2, abs_of_pos (by norm_num)]
    have : √(2 : ℝ) < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hs : ∀ k : Cusp F167, HasSum (fun m : ℕ => (1 / 240 : ℝ) ^ m * (√2 ^ m * su2Char m (modeAngle F167 k))) (1 - (1 / 240) * heckeVal F167 k + 2 * (1 / 240) ^ 2)⁻¹ := fun k => by
    have H := tower_series F167 ramanujan_167 hq k hz
    rw [hq2] at H; exact H
  refine ⟨?_, hs⟩
  have hc := cuspDet_is_modes (z := (1 / 240 : ℚ)) (by norm_num)
  push_cast at hc
  rw [RH.CuspDressing.deltaRule]
  push_cast
  rw [hc, ← prod_pow]
  congr 1
  refine prod_congr rfl fun k _ => ?_
  rw [(hs k).tsum_eq, inv_inv]

end RH.TowerStitch
