import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleDual
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleFubini
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleSchur

set_option autoImplicit false
set_option maxHeartbeats 180000

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35.Triangle

noncomputable section

local notation "G" => SUN 2
local notation "H" => sunHaar 2
local notation "A" => (G × G)
local notation "M" => (Measure.prod H H)

theorem continuous_gram (k : ℕ) (f : G → ℝ) (v : ℝ) (hf : Continuous f) :
    Continuous (Function.uncurry (gram k f v)) :=
  ((hf.comp continuous_fst).mul (hf.comp continuous_snd)).sub
    (continuous_const.mul ((continuous_chiK k).comp (continuous_fst.inv.mul continuous_snd)))

private theorem chiC (k : ℕ) (z : G) : Continuous (fun x : G => chiK k (z⁻¹ * x)) :=
  (continuous_chiK k).comp (continuous_const.mul continuous_id)

private theorem chiSq (k : ℕ) (z : G) : (∫ x, chiK k (z⁻¹ * x) ^ 2 ∂H) = 1 := by
  rw [integral_mul_left_eq_self (μ := H) (fun x => chiK k x ^ 2) z⁻¹]
  simp only [sq, char_orthonormal openSU2CharacterStatements, if_true]

/-- The scalar rank-one kernel loses exactly its constant component in the projected space. -/
theorem gram_sq (k : ℕ) (f : G → ℝ) (v : ℝ) (hf : Continuous f) (hv : (∫ x, f x ^ 2 ∂H) = v)
    (hrep : ∀ z, (∫ x, f x * chiK k (z⁻¹ * x) ∂H) = f z / ((k : ℝ)+1)) :
    (∫ x, ∫ y, gram k f v x y ^ 2 ∂H ∂H) = v ^ 2 - v ^ 2 / ((k : ℝ)+1)^2 := by
  let d := (k : ℝ)+1
  have hi : Integrable (fun x => f x ^ 2) H := integrable_sunHaar (hf.pow 2)
  have hx (x : G) : (∫ y, gram k f v x y ^ 2 ∂H) =
      (v - 2*v/d^2) * f x ^ 2 + (v/d)^2 := by
    have e (y : G) : gram k f v x y ^ 2 = (f x ^ 2 * f y ^ 2 -
        (2*v/d * f x) * (f y * chiK k (x⁻¹ * y))) + (v/d)^2 * chiK k (x⁻¹ * y)^2 := by
      unfold gram d
      ring
    have hj := (integrable_sunHaar (hf.mul (chiC k x))).const_mul (2*v/d * f x)
    have hl := (integrable_sunHaar ((chiC k x).pow 2)).const_mul ((v/d)^2)
    simp_rw [e]
    erw [integral_add ((hi.const_mul (f x ^ 2)).sub hj) hl,
      integral_sub (hi.const_mul (f x ^ 2)) hj, integral_const_mul, integral_const_mul,
      integral_const_mul, hv, hrep, chiSq]
    unfold d
    simp only [div_eq_mul_inv, ← inv_pow]
    ring
  simp_rw [hx]
  erw [integral_add (hi.const_mul (v - 2*v/d^2)) (integrable_const _), integral_const_mul,
    hv, integral_const, probReal_univ, one_smul]
  unfold d
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

private theorem gram_fixed (k : ℕ) (f : G → ℝ) (v : ℝ) (hf : Continuous f)
    (hrep : ∀ z, (∫ x, f x * chiK k (z⁻¹ * x) ∂H) = f z / ((k : ℝ)+1)) (z : G) (a : ℝ) :
    (∫ x, ∫ y, gram k f v x y * (((k : ℝ)+1)^2 *
      (a * chiK k (z⁻¹ * x) * chiK k (z⁻¹ * y))) ∂H ∂H) = a * (f z ^ 2 - v) := by
  let d := (k : ℝ)+1
  have hx (x : G) : (∫ y, gram k f v x y * (d^2 *
      (a * chiK k (z⁻¹ * x) * chiK k (z⁻¹ * y))) ∂H) =
      a * d * f z * (f x * chiK k (z⁻¹ * x)) - a * v * chiK k (z⁻¹ * x)^2 := by
    let p := a * d^2 * chiK k (z⁻¹ * x) * f x
    let q := a * (d^2 * (v / d)) * chiK k (z⁻¹ * x)
    have e (y : G) : gram k f v x y * (d^2 * (a * chiK k (z⁻¹ * x) * chiK k (z⁻¹ * y))) =
        p * (f y * chiK k (z⁻¹ * y)) - q * (chiK k (x⁻¹ * y) * chiK k (z⁻¹ * y)) := by
      unfold gram p q d
      ring
    have hi := (integrable_sunHaar (hf.mul (chiC k z))).const_mul p
    have hj := (integrable_sunHaar ((chiC k x).mul (chiC k z))).const_mul q
    simp_rw [e]
    erw [integral_sub hi hj, integral_const_mul, integral_const_mul, hrep, schur_diag]
    unfold p q d
    field_simp
  have hi := (integrable_sunHaar (hf.mul (chiC k z))).const_mul (a * d * f z)
  have hj := (integrable_sunHaar ((chiC k z).pow 2)).const_mul (a * v)
  change (∫ x, ∫ y, gram k f v x y * (d^2 *
      (a * chiK k (z⁻¹ * x) * chiK k (z⁻¹ * y))) ∂H ∂H) = _
  simp_rw [hx]
  erw [integral_sub hi hj, integral_const_mul, integral_const_mul, hrep, chiSq]
  unfold d
  field_simp

/-- Duality against the product of two translated characters, without any mean condition on r. -/
theorem gram_B (k : ℕ) (f : G → ℝ) (v : ℝ) (hf : Continuous f)
    (hrep : ∀ z, (∫ x, f x * chiK k (z⁻¹ * x) ∂H) = f z / ((k : ℝ)+1))
    (r : G → ℝ) (hr : Continuous r) :
    (∫ x, ∫ y, gram k f v x y * B k r x y ∂H ∂H) = ∫ z, r z * (f z ^ 2 - v) ∂H := by
  let u := fun (p : A) (z : G) => gram k f v p.1 p.2 * (((k : ℝ)+1)^2 *
    (r z * chiK k (z⁻¹ * p.1) * chiK k (z⁻¹ * p.2)))
  have hu : Continuous (Function.uncurry u) :=
    ((continuous_gram k f v hf).comp continuous_fst).mul (continuous_const.mul
      (((hr.comp continuous_snd).mul ((continuous_chiK k).comp
        (continuous_snd.inv.mul continuous_fst.fst))).mul
          ((continuous_chiK k).comp (continuous_snd.inv.mul continuous_fst.snd))))
  have hv (z : G) : Continuous (fun p => u p z) := by
    have hh : Continuous (fun p : A => (p,z)) := continuous_id.prodMk continuous_const
    exact hu.comp hh
  have he (z : G) : (∫ p, u p z ∂M) = r z * (f z ^ 2 - v) := by
    rw [pair_int _ (hv z)]
    exact gram_fixed k f v hf hrep z (r z)
  have h : (∫ p, ∫ z, u p z ∂H ∂M) = ∫ z, r z * (f z ^ 2 - v) ∂H := by
    rw [integral_integral_swap (hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp_rw [he]
  rw [pair_int _ (continuous_H hu)] at h
  simpa only [u, integral_const_mul, B] using h

end

end R35.Triangle
