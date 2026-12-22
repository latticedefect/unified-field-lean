import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.CHat
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.HaarJunction

/-!
# SU(2) character literature Prop and its consequences (`YMCentre/Toy2D/CharStatements.lean`)

[AUTHOR: Claude (CLAUDE-T10-A) — pending non-author 3-Lens review by Antigravity]
CLAUDE-T10-A-B2 (compiled in scratch; see `logs/`). See `DESIGN.md` §1 (links P1, P2).

`OpenSU2CharacterStatements` packages the two classical pure-`SU(2)` Haar facts the toy needs.
They are NOT lattice statements and NOT assumptions about Yang–Mills.
* (W) `weyl_class` — Weyl integration formula for class functions of `SU(2)`: the push-forward of
  Haar under `U ↦ ½ Re tr U = cos θ` is `(2/π) sin²θ dθ` on `[0, π]`.
  Sources: H. Weyl, Math. Z. 23 (1925)/24 (1926); Bröcker–tom Dieck, *Representations of Compact
  Lie Groups*, GTM 98, Ch. IV §1 (Weyl integration formula) [section numbering to be checked by the
  reviewer]; D. Bump, *Lie Groups*, 2nd ed., Ch. 17 / 18 (Weyl integration formula) [to check].
* (S) `schur_junction` — `∫ χ_k(g A g⁻¹ B) dg = χ_k(A) χ_k(B)/d_k` (Schur orthogonality for
  the spin-`k/2` irrep; the junction identity of 2D lattice gauge theory).
  Sources: Bröcker–tom Dieck Ch. II §4 (Schur orthogonality) [to check]; A. A. Migdal, Sov. Phys.
  JETP 42 (1975) 413; J.-M. Drouffe and J.-B. Zuber, Phys. Rep. 102 (1983) §3; E. Witten,
  Comm. Math. Phys. 141 (1991) 153 §2; repo note `v2-10:620 lem:schur`.
Why not native now: Mathlib (rev `0df444a3`) has no Weyl integration formula and no compact-group
Schur orthogonality / Peter–Weyl. Native discharge route (DESIGN.md §1.3): Claude T10-A-B1's
scratch theorem `hopfIntegral_eq_integral_sunHaar` (T9-1) + polar coordinates gives (W); the Hopf
`n₃ = cos 2η` uniform law + 2×2 diagonalisation gives (S).
Calibration (`calib_toy2d_v3`): I (W through the Hopf chart, 2e-15), J (S, k ≤ 6, 2.7e-15),
K (step eigen-identity, 1.5e-16), L (orthonormality, 2e-15).

Consequences proved here: `kappa_eq_cHat`, `char_orthonormal`, `step_eigen`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Toy2D

open StatementsV3 MeasureTheory Real
open YMCentre.Compactified (halfReTr)

/-- The two classical `SU(2)` character facts used by the 2D toy (literature Prop). -/
structure OpenSU2CharacterStatements : Prop where
  weyl_class : ∀ f : ℝ → ℝ, Continuous f →
    ∫ U, f (halfReTr U) ∂(sunHaar 2) =
      (2 / π) * ∫ θ in (0 : ℝ)..π, f (Real.cos θ) * Real.sin θ ^ 2
  schur_junction : ∀ (k : ℕ) (A B : SUN 2),
    ∫ g, chiK k (g * A * g⁻¹ * B) ∂(sunHaar 2) = chiK k A * chiK k B / ((k : ℝ) + 1)

variable (H : OpenSU2CharacterStatements)
include H

/-- `κ_k = cHat β k`: the PATH_PLAN coefficient IS the Haar character expectation. -/
theorem kappa_eq_cHat (β : ℝ) (k : ℕ) : kappa β k = cHat β k := by
  have hc : Continuous fun x : ℝ =>
      Real.exp (β * x) * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).continuous
  have hnum : ∫ U, plaqWeight β U * chiK k U ∂(sunHaar 2) = (2 / π) * Sw β k := by
    rw [show (∫ U, plaqWeight β U * chiK k U ∂(sunHaar 2)) = ∫ U, (fun x : ℝ =>
      Real.exp (β * x) * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x) (halfReTr U) ∂(sunHaar 2)
      from rfl, H.weyl_class _ hc]
    congr 1; unfold Sw; congr 1; ext θ
    have hU := Polynomial.Chebyshev.U_real_cos θ (k : ℤ)
    push_cast at hU
    rw [sq, ← hU]; ring
  have hden : Zβ β = (2 / π) * Sw β 0 := by
    rw [Zβ, show (∫ U, plaqWeight β U ∂(sunHaar 2)) = ∫ U, (fun x : ℝ => Real.exp (β * x))
      (halfReTr U) ∂(sunHaar 2) from rfl,
      H.weyl_class (fun x => Real.exp (β * x)) (by fun_prop)]
    congr 1; unfold Sw; congr 1; ext θ; simp [sq, mul_assoc]
  have hS : (∫ θ in (0 : ℝ)..π, Real.exp (β * Real.cos θ) * Real.sin θ ^ 2) = Sw β 0 := by
    unfold Sw; congr 1; ext θ; simp [sq, mul_assoc]
  have hpi : (2 / π) ≠ 0 := by positivity
  rw [kappa, hnum, hden, cHat, hS]
  change (2 / π) * Sw β k / (((k : ℝ) + 1) * ((2 / π) * Sw β 0)) = Sw β k / (((k : ℝ) + 1) * Sw β 0)
  rw [mul_left_comm, mul_div_mul_left _ _ hpi]

omit H in
/-- `∫₀^π cos(mθ) dθ = π [m = 0]` for integer `m`. -/
lemma integral_cos_int_mul (m : ℤ) :
    ∫ θ in (0 : ℝ)..π, Real.cos ((m : ℝ) * θ) = if m = 0 then π else 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    rw [if_neg hm, intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hm',
      integral_cos, mul_zero, Real.sin_zero, Real.sin_int_mul_pi, sub_self, smul_zero]

omit H in
lemma integral_sin_mul_sin_nat (j l : ℕ) :
    ∫ θ in (0 : ℝ)..π, Real.sin (((j : ℝ) + 1) * θ) * Real.sin (((l : ℝ) + 1) * θ) =
      if j = l then π / 2 else 0 := by
  have h : ∀ θ : ℝ, Real.sin (((j : ℝ) + 1) * θ) * Real.sin (((l : ℝ) + 1) * θ) =
      (Real.cos ((((j : ℤ) - l : ℤ) : ℝ) * θ) - Real.cos ((((j + l + 2 : ℕ) : ℤ) : ℝ) * θ)) / 2 := by
    intro θ
    have h1 : Real.cos ((((j : ℤ) - l : ℤ) : ℝ) * θ) =
        Real.cos (((j : ℝ) + 1) * θ - ((l : ℝ) + 1) * θ) := by congr 1; push_cast; ring
    have h2 : Real.cos ((((j + l + 2 : ℕ) : ℤ) : ℝ) * θ) =
        Real.cos (((j : ℝ) + 1) * θ + ((l : ℝ) + 1) * θ) := by congr 1; push_cast; ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
  simp_rw [h]
  have hc : ∀ m : ℤ, Continuous fun θ : ℝ => Real.cos ((m : ℝ) * θ) :=
    fun m => Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub ((hc _).intervalIntegrable _ _)
    ((hc _).intervalIntegrable _ _), integral_cos_int_mul, integral_cos_int_mul]
  have hne : ((j + l + 2 : ℕ) : ℤ) ≠ 0 := by omega
  rw [if_neg hne]
  by_cases hjl : j = l
  · subst hjl; simp
  · have : (j : ℤ) - l ≠ 0 := by omega
    simp [hjl, this]

/-- Character orthonormality `∫ χ_j χ_l dHaar = δ_{jl}` (from (W)). -/
theorem char_orthonormal (j l : ℕ) :
    ∫ U, chiK j U * chiK l U ∂(sunHaar 2) = if j = l then 1 else 0 := by
  have hc : Continuous fun x : ℝ => (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval x *
      (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval x :=
    (Polynomial.Chebyshev.U ℝ (j : ℤ)).continuous.mul (Polynomial.Chebyshev.U ℝ (l : ℤ)).continuous
  rw [show (∫ U, chiK j U * chiK l U ∂(sunHaar 2)) = ∫ U, (fun x : ℝ =>
    (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval x * (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval x)
    (halfReTr U) ∂(sunHaar 2) from rfl, H.weyl_class _ hc]
  have e : ∀ θ : ℝ, (Polynomial.Chebyshev.U ℝ (j : ℤ)).eval (Real.cos θ) *
      (Polynomial.Chebyshev.U ℝ (l : ℤ)).eval (Real.cos θ) * Real.sin θ ^ 2 =
      Real.sin (((j : ℝ) + 1) * θ) * Real.sin (((l : ℝ) + 1) * θ) := by
    intro θ
    have hj := Polynomial.Chebyshev.U_real_cos θ (j : ℤ)
    have hl := Polynomial.Chebyshev.U_real_cos θ (l : ℤ)
    push_cast at hj hl
    rw [← hj, ← hl]; ring
  simp_rw [e]
  rw [integral_sin_mul_sin_nat]
  split_ifs
  · field_simp
  · simp

/-- **One-plaquette eigen-identity** `∫ w(Z) χ_k(Z Q) dZ = κ_k Z_β χ_k(Q)` (from (S)). -/
theorem step_eigen (β : ℝ) (k : ℕ) (Q : SUN 2) :
    ∫ Z, plaqWeight β Z * chiK k (Z * Q) ∂(sunHaar 2) = kappa β k * Zβ β * chiK k Q := by
  set F : SUN 2 → SUN 2 → ℝ := fun g Z => plaqWeight β Z * chiK k (g * Z * g⁻¹ * Q) with hF
  have h1 : ∀ g : SUN 2, ∫ Z, F g Z ∂(sunHaar 2) =
      ∫ Z, plaqWeight β Z * chiK k (Z * Q) ∂(sunHaar 2) := by
    intro g
    rw [← integral_conj_invariant (fun Z => plaqWeight β Z * chiK k (Z * Q)) g]
    congr 1; ext Z; simp only [hF, plaqWeight_conj]
  have hFc : Continuous (Function.uncurry F) :=
    ((continuous_plaqWeight β).comp continuous_snd).mul ((continuous_chiK k).comp
      (((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul continuous_const))
  have hFint : Integrable (Function.uncurry F) ((sunHaar 2).prod (sunHaar 2)) :=
    hFc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ := (Zβ_pos β).ne'
  calc ∫ Z, plaqWeight β Z * chiK k (Z * Q) ∂(sunHaar 2)
      = ∫ g, ∫ Z, F g Z ∂(sunHaar 2) ∂(sunHaar 2) := by simp [h1]
    _ = ∫ Z, ∫ g, F g Z ∂(sunHaar 2) ∂(sunHaar 2) := integral_integral_swap hFint
    _ = ∫ Z, plaqWeight β Z * chiK k Z * (chiK k Q / ((k : ℝ) + 1)) ∂(sunHaar 2) := by
        congr 1; ext Z
        simp only [hF]
        rw [integral_const_mul, H.schur_junction]; ring
    _ = kappa β k * Zβ β * chiK k Q := by
        rw [integral_mul_const, kappa]
        field_simp

end YMCentre.Toy2D
