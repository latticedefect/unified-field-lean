import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Compactified.Basic

/-!
# Hopf Link Kinematics, Centre Antiperiodicity & Single-Trace Spin-1 Sign (`Hopf.lean`)

**Status:** `[UNREFEREED — solo-driver mode]`
(`T5-F1-LEAN` Part C + `T3` E3, `coordination/notes/LATTICE_POLYAKOV_T4.md` §4.C, `< 250` lines).

1. `hopf_mem` & `hopf_hop`: `½ Re Tr(σ₃ U σ₃ U†) = cos(2 η)` on `StatementsV3.SUN 2` (`Prop F`).
2. `centre_flip`: conjugation of `offDiag w` by `i σ₃ ∈ SUN 2` negates `w ↦ -w` (source of `W_±`
   antiperiodicity under the centre-twisted / Polyakov-gauge holonomy).
3. `deform_char_neg`: single-trace centre deformation `exp(-4 h cos² φ)` has strictly negative
   spin-1 (`j = 1`, `n = 3`) `SU(2)` character integral for every `h > 0` (`T3` E3).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Compactified

open StatementsV3 MeasureTheory intervalIntegral
open scoped Real

/-- Pauli matrices `σ₁, σ₂, σ₃` on `ℂ²` and off-diagonal block `[[0, w], [-w̄, 0]]`. -/
def pauli1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pauli2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def pauli3 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
def offDiag (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, w; -star w, 0]

lemma iPauli3_mem : (Complex.I • pauli3) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, by simp [pauli3, Matrix.det_fin_two]⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauli3, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

/-- `i σ₃ = diag(i, -i) ∈ SUN 2` (generator of the `ℤ_2` centre twist / antiperiodicity). -/
def iPauli3 : SUN 2 := ⟨Complex.I • pauli3, iPauli3_mem⟩

/-- Hopf matrix `e^{i a σ₃} (cos η · I + i sin η (cos ζ σ₁ + sin ζ σ₂))`. -/
def hopfMat (a η ζ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (cartan a : Matrix (Fin 2) (Fin 2) ℂ) * ((Real.cos η : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (Complex.I * (Real.sin η : ℂ)) • ((Real.cos ζ : ℂ) • pauli1 + (Real.sin ζ : ℂ) • pauli2))

lemma hopf_mem (a η ζ : ℝ) : hopfMat a η ζ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  unfold hopfMat; refine Submonoid.mul_mem _ (cartan a).2 ?_
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli1, pauli2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
    all_goals apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;>
      nlinarith [Real.cos_sq_add_sin_sq η, Real.cos_sq_add_sin_sq ζ]
  · simp [pauli1, pauli2, Matrix.det_fin_two]
    apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;>
      nlinarith [Real.cos_sq_add_sin_sq η, Real.cos_sq_add_sin_sq ζ]

def hopf (a η ζ : ℝ) : SUN 2 := ⟨hopfMat a η ζ, hopf_mem a η ζ⟩

/-- `½ Re Tr(σ₃ U σ₃ U†) = cos(2 η)` in Hopf coordinates (`Prop F` unitary-gauge Higgs hop). -/
theorem hopf_hop (a η ζ : ℝ) :
    (Matrix.trace (pauli3 * hopfMat a η ζ * pauli3 * star (hopfMat a η ζ))).re / 2 =
      Real.cos (2 * η) := by
  let H : Matrix (Fin 2) (Fin 2) ℂ :=
    (Real.cos η : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (Complex.I * (Real.sin η : ℂ)) • ((Real.cos ζ : ℂ) • pauli1 + (Real.sin ζ : ℂ) • pauli2)
  have hcomm : pauli3 * (cartan a : Matrix (Fin 2) (Fin 2) ℂ) =
      (cartan a : Matrix (Fin 2) (Fin 2) ℂ) * pauli3 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauli3, cartan, Matrix.mul_apply, Fin.sum_univ_two]
  have hunit : star (cartan a : Matrix (Fin 2) (Fin 2) ℂ) *
      (cartan a : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp (cartan a).2).1
  have htr : Matrix.trace (pauli3 * hopfMat a η ζ * pauli3 * star (hopfMat a η ζ)) =
      Matrix.trace (pauli3 * H * pauli3 * star H) := by
    change Matrix.trace (pauli3 * ((cartan a : Matrix (Fin 2) (Fin 2) ℂ) * H) * pauli3 *
        star ((cartan a : Matrix (Fin 2) (Fin 2) ℂ) * H)) = _
    have hstep1 : pauli3 * ((cartan a : Matrix (Fin 2) (Fin 2) ℂ) * H) * pauli3 *
        star ((cartan a : Matrix (Fin 2) (Fin 2) ℂ) * H) =
        ((cartan a : Matrix (Fin 2) (Fin 2) ℂ) * (pauli3 * H * pauli3 * star H)) *
          star (cartan a : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [star_mul]
      calc
        pauli3 * ((cartan a : Matrix (Fin 2) (Fin 2) ℂ) * H) * pauli3 *
            (star H * star (cartan a : Matrix (Fin 2) (Fin 2) ℂ))
          = (pauli3 * (cartan a : Matrix (Fin 2) (Fin 2) ℂ)) * H * pauli3 *
              (star H * star (cartan a : Matrix (Fin 2) (Fin 2) ℂ)) := by
              simp only [Matrix.mul_assoc]
        _ = ((cartan a : Matrix (Fin 2) (Fin 2) ℂ) * (pauli3 * H * pauli3 * star H)) *
              star (cartan a : Matrix (Fin 2) (Fin 2) ℂ) := by
              rw [hcomm]; simp only [Matrix.mul_assoc]
    rw [hstep1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hunit, one_mul]
  have hH_diag : (pauli3 * H * pauli3 * star H) 0 0 + (pauli3 * H * pauli3 * star H) 1 1 =
      2 * ((Real.cos η : ℂ) ^ 2 - (Real.sin η : ℂ) ^ 2 *
        ((Real.cos ζ : ℂ) ^ 2 + (Real.sin ζ : ℂ) ^ 2)) := by
    simp only [H, pauli1, pauli2, pauli3, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.star_apply, Fin.isValue, one_ne_zero,
      zero_ne_one, ↓reduceIte, smul_eq_mul]
    apply Complex.ext <;> simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, sq] <;> ring
  rw [htr, Matrix.trace_fin_two, hH_diag, Real.cos_two_mul']
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, sq]
  nlinarith [Real.cos_sq_add_sin_sq ζ]

/-- Conjugating `offDiag w` by `i σ₃ ∈ SUN 2` flips `w ↦ -w` (source of `W_±` antiperiodicity). -/
theorem centre_flip (w : ℂ) :
    (iPauli3 : Matrix (Fin 2) (Fin 2) ℂ) * offDiag w *
      ((iPauli3⁻¹ : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) = offDiag (-w) := by
  change (Complex.I • pauli3) * offDiag w * star (Complex.I • pauli3) = offDiag (-w)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli3, offDiag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
    ring_nf <;> simp

/-- `T3` E3: single-trace centre deformation `exp(-4 h cos² φ)` has strictly negative spin-1
character integral on `SU(2)` for every `h > 0` (Chebyshev sign covariance against `4 cos² φ - 1`). -/
theorem deform_char_neg (h : ℝ) (hh : 0 < h) :
    ∫ φ in (0 : ℝ)..π, Real.exp (-4 * h * Real.cos φ ^ 2) * Real.sin (3 * φ) * Real.sin φ < 0 := by
  let g : ℝ → ℝ := fun φ =>
    (Real.exp (-4 * h * Real.cos φ ^ 2) - Real.exp (-h)) * Real.sin (3 * φ) * Real.sin φ
  have hsin_id : ∀ φ : ℝ, Real.sin (3 * φ) * Real.sin φ =
      Real.sin φ ^ 2 * (4 * Real.cos φ ^ 2 - 1) := by
    intro φ
    have h3 : (3 : ℝ) * φ = 2 * φ + φ := by ring
    have hs2 : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := Real.sin_sq φ
    rw [h3, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
    nlinarith [hs2]
  have hzero : ∫ φ in (0 : ℝ)..π, Real.exp (-h) * Real.sin (3 * φ) * Real.sin φ = 0 := by
    let G : ℝ → ℝ := fun φ => Real.exp (-h) * (Real.sin (2 * φ) / 4 - Real.sin (4 * φ) / 8)
    have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) π,
        HasDerivAt G (Real.exp (-h) * Real.sin (3 * φ) * Real.sin φ) φ := by
      intro φ _
      have hd2 : HasDerivAt (fun x : ℝ => Real.sin (2 * x)) (Real.cos (2 * φ) * 2) φ :=
        (Real.hasDerivAt_sin (2 * φ)).comp φ (by simpa only [mul_one] using (hasDerivAt_id' φ).const_mul 2)
      have hd4 : HasDerivAt (fun x : ℝ => Real.sin (4 * x)) (Real.cos (4 * φ) * 4) φ :=
        (Real.hasDerivAt_sin (4 * φ)).comp φ (by simpa only [mul_one] using (hasDerivAt_id' φ).const_mul 4)
      refine (((hd2.div_const 4).sub (hd4.div_const 8)).const_mul (Real.exp (-h))).congr_deriv ?_
      have h2 : Real.cos (2 * φ) = 2 * Real.cos φ ^ 2 - 1 := Real.cos_two_mul φ
      have h4 : Real.cos (4 * φ) = 2 * Real.cos (2 * φ) ^ 2 - 1 := by
        have h4eq : (4 : ℝ) * φ = 2 * (2 * φ) := by ring
        rw [h4eq, Real.cos_two_mul]
      rw [mul_assoc (Real.exp (-h)), hsin_id, h4, h2, Real.sin_sq]; ring
    have hint : IntervalIntegrable (fun φ => Real.exp (-h) * Real.sin (3 * φ) * Real.sin φ)
        volume 0 π :=
      ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
        Real.continuous_sin).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsin4pi : Real.sin (4 * π) = 0 := by
      have : (4 : ℝ) * π = 2 * (2 * π) := by ring
      rw [this, Real.sin_two_mul, Real.sin_two_pi, mul_zero, zero_mul]
    simp [G, Real.sin_two_pi, hsin4pi]
  have hcont_f : Continuous (fun φ => Real.exp (-4 * h * Real.cos φ ^ 2) *
      Real.sin (3 * φ) * Real.sin φ) :=
    ((Real.continuous_exp.comp (continuous_const.mul (Real.continuous_cos.pow 2))).mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul Real.continuous_sin
  have hcont_c : Continuous (fun φ => Real.exp (-h) * Real.sin (3 * φ) * Real.sin φ) :=
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
      Real.continuous_sin
  have hcont_g : Continuous g := by
    have hg_eq : g = fun φ => Real.exp (-4 * h * Real.cos φ ^ 2) * Real.sin (3 * φ) * Real.sin φ -
        Real.exp (-h) * Real.sin (3 * φ) * Real.sin φ := by ext φ; dsimp [g]; ring
    rw [hg_eq]; exact hcont_f.sub hcont_c
  have heq_g : (∫ φ in (0 : ℝ)..π, Real.exp (-4 * h * Real.cos φ ^ 2) *
      Real.sin (3 * φ) * Real.sin φ) = ∫ φ in (0 : ℝ)..π, g φ := by
    have hsub := intervalIntegral.integral_sub (hcont_f.intervalIntegrable (μ := volume) 0 π)
      (hcont_c.intervalIntegrable (μ := volume) 0 π)
    have hcongr : (∫ φ in (0 : ℝ)..π, (Real.exp (-4 * h * Real.cos φ ^ 2) *
        Real.sin (3 * φ) * Real.sin φ - Real.exp (-h) * Real.sin (3 * φ) * Real.sin φ)) =
        ∫ φ in (0 : ℝ)..π, g φ :=
      intervalIntegral.integral_congr fun φ _ => by dsimp [g]; ring
    linarith
  rw [heq_g]
  have hg_nonpos : ∀ φ : ℝ, g φ ≤ 0 := by
    intro φ; dsimp [g]; rw [mul_assoc, hsin_id]
    rcases le_total (Real.cos φ ^ 2) (1 / 4) with hle | hge
    · exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith))
    · exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith)))
        (mul_nonneg (sq_nonneg _) (by linarith))
  let a : ℝ := 3 * π / 8
  let b : ℝ := 5 * π / 8
  have hsplit1 : (∫ φ in (0 : ℝ)..a, g φ) + (∫ φ in a..b, g φ) = ∫ φ in (0 : ℝ)..b, g φ :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont_g.intervalIntegrable (0 : ℝ) a) (hcont_g.intervalIntegrable a b)
  have hsplit2 : (∫ φ in (0 : ℝ)..b, g φ) + (∫ φ in b..π, g φ) = ∫ φ in (0 : ℝ)..π, g φ :=
    intervalIntegral.integral_add_adjacent_intervals
      (hcont_g.intervalIntegrable (0 : ℝ) b) (hcont_g.intervalIntegrable b π)
  have hI1 : ∫ φ in (0 : ℝ)..a, g φ ≤ 0 := by
    simpa using intervalIntegral.integral_mono_on (by dsimp [a]; positivity)
      (hcont_g.intervalIntegrable (0 : ℝ) a) intervalIntegrable_const fun φ _ => hg_nonpos φ
  have hI3 : ∫ φ in b..π, g φ ≤ 0 := by
    simpa using intervalIntegral.integral_mono_on (by dsimp [b]; linarith [Real.pi_pos])
      (hcont_g.intervalIntegrable b π) intervalIntegrable_const fun φ _ => hg_nonpos φ
  have hcos_a : Real.cos a = √(2 - √2) / 2 := by
    have ha : a = π / 2 - π / 8 := by dsimp [a]; ring
    rw [ha, Real.cos_pi_div_two_sub, Real.sin_pi_div_eight]
  let u₀ : ℝ := Real.cos a ^ 2
  have hu₀_eq : u₀ = (2 - √2) / 4 := by
    dsimp [u₀]; rw [hcos_a, div_pow, Real.sq_sqrt]
    · norm_num
    · have h2 : √2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      linarith
  have hu₀_lt : u₀ < 1 / 4 := by
    have hs2 : 1 < √2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    linarith [hu₀_eq]
  have hu₀_nonneg : 0 ≤ u₀ := sq_nonneg _
  let cNeg : ℝ := (Real.exp (-4 * h * u₀) - Real.exp (-h)) * ((1 - u₀) * (4 * u₀ - 1))
  have hcNeg : cNeg < 0 := mul_neg_of_pos_of_neg
    (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith)))
    (mul_neg_of_pos_of_neg (by linarith) (by linarith))
  have hpol_u₀_nonpos : (1 - u₀) * (4 * u₀ - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hI2 : ∫ φ in a..b, g φ ≤ (b - a) * cNeg := by
    have hmono := intervalIntegral.integral_mono_on (by dsimp [a, b]; linarith [Real.pi_pos])
      (hcont_g.intervalIntegrable (μ := volume) a b) intervalIntegrable_const fun φ hφ => by
        have hφ_a : a ≤ φ := hφ.1; have hφ_b : φ ≤ b := hφ.2
        have hcos_le : |Real.cos φ| ≤ Real.cos a := by
          rw [abs_le]; refine ⟨?_, ?_⟩
          · have hcb : Real.cos b = -Real.cos a := by
              have hb : b = π - a := by dsimp [a, b]; ring
              rw [hb, Real.cos_pi_sub]
            rw [← hcb]
            exact Real.cos_le_cos_of_nonneg_of_le_pi (by dsimp [a] at hφ_a; linarith [Real.pi_pos])
              (by dsimp [b]; linarith [Real.pi_pos]) hφ_b
          · exact Real.cos_le_cos_of_nonneg_of_le_pi (by dsimp [a]; positivity)
              (by dsimp [b] at hφ_b; linarith [Real.pi_pos]) hφ_a
        have hcos2 : Real.cos φ ^ 2 ≤ u₀ := by
          simpa [u₀] using sq_le_sq.mpr (le_trans hcos_le (le_abs_self _))
        have hsin2 : 1 - u₀ ≤ Real.sin φ ^ 2 := by rw [Real.sin_sq]; linarith
        have hexp_ge : Real.exp (-4 * h * u₀) - Real.exp (-h) ≤
            Real.exp (-4 * h * Real.cos φ ^ 2) - Real.exp (-h) :=
          sub_le_sub_right (Real.exp_le_exp.mpr (by nlinarith)) _
        have hexp_nonneg : 0 ≤ Real.exp (-4 * h * Real.cos φ ^ 2) - Real.exp (-h) :=
          le_trans (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))) hexp_ge
        have hpol_le : Real.sin φ ^ 2 * (4 * Real.cos φ ^ 2 - 1) ≤ (1 - u₀) * (4 * u₀ - 1) := by
          nlinarith [sq_nonneg (Real.sin φ)]
        dsimp [g, cNeg]; rw [mul_assoc, hsin_id]
        exact le_trans (mul_le_mul_of_nonneg_left hpol_le hexp_nonneg)
          (mul_le_mul_of_nonpos_right hexp_ge hpol_u₀_nonpos)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; exact hmono
  have hprod_neg : (b - a) * cNeg < 0 :=
    mul_neg_of_pos_of_neg (by dsimp [a, b]; linarith [Real.pi_pos]) hcNeg
  rw [← hsplit2, ← hsplit1]
  linarith

end YMCentre.Compactified
