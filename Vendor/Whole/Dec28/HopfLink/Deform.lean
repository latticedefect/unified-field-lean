import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Gauss's linking integral does not change when the curves move without touching

Tom, 2026-12-28: "Prove the Hopf circles are linked once".

For two closed curves `γ, δ` in space Gauss's integral is `(1/4π) ∮∮ (γ − δ) · (γ' × δ') / |γ − δ|³`.

* `W r a b = r · (a × b)/|r|³`, the element of solid angle; `gaussLink`.
* **`flux_div`**: for a function `r` of three variables that is not zero, the three fluxes `W(r, ∂₁r, ∂₂r)`, `W(r, ∂₂r, ∂₀r)`, `W(r, ∂₀r, ∂₁r)` have divergence zero: `r/|r|³` has no sources off the origin.
* **`deform`**: so for a family `r(s, t, u)`, periodic in `t` and `u` and never zero, the integral of `W(r, ∂_t r, ∂_u r)` over a period is the same at both ends of the family, by the divergence theorem.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HopfLink

open Set MeasureTheory Filter Topology

/-- Vectors in space. -/
abbrev V3 := Fin 3 → ℝ

/-- `a · (b × c)`. -/
def det3 (a b c : V3) : ℝ := a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

/-- The square of the length. -/
def nsq (r : V3) : ℝ := r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2

/-- The element of solid angle, `r · (a × b)/|r|³`. -/
def W (r a b : V3) : ℝ := det3 r a b / √(nsq r) ^ 3

/-- **Gauss's linking integral** of two closed curves with the period `2π`. -/
def gaussLink (γ δ : ℝ → V3) : ℝ := (4 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, ∫ u in (0 : ℝ)..2 * Real.pi, W (γ t - δ u) (deriv γ t) (deriv δ u)

theorem nsq_nonneg (r : V3) : 0 ≤ nsq r := by unfold nsq; positivity

theorem nsq_pos {r : V3} (h : r ≠ 0) : 0 < nsq r := by
  refine lt_of_le_of_ne (nsq_nonneg r) fun h0 => h ?_
  unfold nsq at h0
  have a : r 0 = 0 := by nlinarith [sq_nonneg (r 0), sq_nonneg (r 1), sq_nonneg (r 2)]
  have b : r 1 = 0 := by nlinarith [sq_nonneg (r 0), sq_nonneg (r 1), sq_nonneg (r 2)]
  have c : r 2 = 0 := by nlinarith [sq_nonneg (r 0), sq_nonneg (r 1), sq_nonneg (r 2)]
  funext i; fin_cases i <;> assumption

/-! ## 1. No sources -/

theorem W_deriv {R A B : ℝ → V3} {R' A' B' : V3} {τ : ℝ} (hR : HasDerivAt R R' τ) (hA : HasDerivAt A A' τ) (hB : HasDerivAt B B' τ) (h0 : R τ ≠ 0) :
    HasDerivAt (fun τ => W (R τ) (A τ) (B τ))
      ((det3 R' (A τ) (B τ) + det3 (R τ) A' (B τ) + det3 (R τ) (A τ) B') / √(nsq (R τ)) ^ 3 -
        3 * ((R τ 0 * R' 0 + R τ 1 * R' 1 + R τ 2 * R' 2) * det3 (R τ) (A τ) (B τ)) / √(nsq (R τ)) ^ 5) τ := by
  have r := hasDerivAt_pi.1 hR
  have a := hasDerivAt_pi.1 hA
  have b := hasDerivAt_pi.1 hB
  have hn := nsq_pos h0
  have hs := Real.sqrt_pos.2 hn
  have hd : HasDerivAt (fun τ => det3 (R τ) (A τ) (B τ)) (det3 R' (A τ) (B τ) + det3 (R τ) A' (B τ) + det3 (R τ) (A τ) B') τ := by
    unfold det3
    exact ((((r 0).mul (((a 1).mul (b 2)).sub ((a 2).mul (b 1)))).sub ((r 1).mul (((a 0).mul (b 2)).sub ((a 2).mul (b 0))))).add
      ((r 2).mul (((a 0).mul (b 1)).sub ((a 1).mul (b 0))))).congr_deriv (by simp only [Pi.mul_apply, Pi.sub_apply]; ring)
  have hq : HasDerivAt (fun τ => nsq (R τ)) (2 * (R τ 0 * R' 0 + R τ 1 * R' 1 + R τ 2 * R' 2)) τ := by
    unfold nsq
    exact ((((r 0).fun_pow 2).add ((r 1).fun_pow 2)).add ((r 2).fun_pow 2)).congr_deriv (by push_cast; ring)
  refine (hd.fun_div ((hq.sqrt hn.ne').fun_pow 3) (pow_pos hs 3).ne').congr_deriv ?_
  field_simp
  push_cast
  ring

/-- The direction of the `j`-th variable. -/
abbrev ee (j : Fin 3) : Fin 3 → ℝ := Pi.single j 1

/-- The `i`-th flux. -/
def flux (r : (Fin 3 → ℝ) → V3) (i : Fin 3) (p : Fin 3 → ℝ) : ℝ := W (r p) (fderiv ℝ r p (ee (i + 1))) (fderiv ℝ r p (ee (i + 2)))

theorem W_differentiable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b c : E → V3} {p : E} (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) (hc : DifferentiableAt ℝ c p)
    (h0 : a p ≠ 0) : DifferentiableAt ℝ (fun p => W (a p) (b p) (c p)) p := by
  have a' := differentiableAt_pi.1 ha
  have b' := differentiableAt_pi.1 hb
  have c' := differentiableAt_pi.1 hc
  have hn := nsq_pos h0
  have h1 : DifferentiableAt ℝ (fun p => nsq (a p)) p := by unfold nsq; exact (((a' 0).pow 2).add ((a' 1).pow 2)).add ((a' 2).pow 2)
  have h2 : DifferentiableAt ℝ (fun p => det3 (a p) (b p) (c p)) p := by
    unfold det3
    exact (((a' 0).mul (((b' 1).mul (c' 2)).sub ((b' 2).mul (c' 1)))).sub ((a' 1).mul (((b' 0).mul (c' 2)).sub ((b' 2).mul (c' 0))))).add ((a' 2).mul (((b' 0).mul (c' 1)).sub ((b' 1).mul (c' 0))))
  have h3 : DifferentiableAt ℝ (fun p => √(nsq (a p)) ^ 3) p := (h1.sqrt hn.ne').fun_pow 3
  have h4 : DifferentiableAt ℝ (fun p => (√(nsq (a p)) ^ 3)⁻¹) p := h3.fun_inv (pow_pos (Real.sqrt_pos.2 hn) 3).ne'
  simp only [W, div_eq_mul_inv]
  exact h2.fun_mul h4

theorem along {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : (Fin 3 → ℝ) → F} {p : Fin 3 → ℝ} (hg : DifferentiableAt ℝ g p) (v : Fin 3 → ℝ) :
    HasDerivAt (fun τ : ℝ => g (p + τ • v)) (fderiv ℝ g p v) 0 := by
  have h1 : HasDerivAt (fun τ : ℝ => p + τ • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h2 : HasFDerivAt g (fderiv ℝ g p) (p + (0 : ℝ) • v) := by rw [zero_smul, add_zero]; exact hg.hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℝ) h1

/-- **The fluxes have divergence zero.** -/
theorem flux_div {r : (Fin 3 → ℝ) → V3} {p : Fin 3 → ℝ} (hr : ContDiffAt ℝ 2 r p) (h0 : r p ≠ 0) :
    (∀ i, DifferentiableAt ℝ (flux r i) p) ∧ ∑ i, fderiv ℝ (flux r i) p (ee i) = 0 := by
  have h1 : DifferentiableAt ℝ r p := hr.differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ r) p := (hr.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hv : ∀ v, DifferentiableAt ℝ (fun p => fderiv ℝ r p v) p := fun v => h2.clm_apply (differentiableAt_const v)
  have hf : ∀ i, DifferentiableAt ℝ (flux r i) p := fun i => W_differentiable h1 (hv _) (hv _) h0
  refine ⟨hf, ?_⟩
  set S : Fin 3 → Fin 3 → V3 := fun i j => fderiv ℝ (fderiv ℝ r) p (ee i) (ee j) with hS
  have sym : ∀ i j, S i j = S j i := fun i j => (hr.isSymmSndFDerivAt (by simp)) (ee i) (ee j)
  have hvd : ∀ i j, HasDerivAt (fun τ : ℝ => fderiv ℝ r (p + τ • ee i) (ee j)) (S i j) 0 := fun i j => by
    have := (along h2 (ee i)).clm_apply (hasDerivAt_const (0 : ℝ) (ee j))
    simpa using this
  have key : ∀ i, fderiv ℝ (flux r i) p (ee i) =
      (det3 (fderiv ℝ r p (ee i)) (fderiv ℝ r p (ee (i + 1))) (fderiv ℝ r p (ee (i + 2))) + det3 (r p) (S i (i + 1)) (fderiv ℝ r p (ee (i + 2))) + det3 (r p) (fderiv ℝ r p (ee (i + 1))) (S i (i + 2))) / √(nsq (r p)) ^ 3 -
        3 * ((r p 0 * fderiv ℝ r p (ee i) 0 + r p 1 * fderiv ℝ r p (ee i) 1 + r p 2 * fderiv ℝ r p (ee i) 2) * det3 (r p) (fderiv ℝ r p (ee (i + 1))) (fderiv ℝ r p (ee (i + 2)))) / √(nsq (r p)) ^ 5 := fun i => by
    have a := along (hf i) (ee i)
    have b := W_deriv (along h1 (ee i)) (hvd i (i + 1)) (hvd i (i + 2)) (by rw [zero_smul, add_zero]; exact h0)
    simp only [zero_smul, add_zero] at b
    exact a.unique b
  have hn := nsq_pos h0
  have hs := Real.sqrt_pos.2 hn
  have hs2 : √(nsq (r p)) ^ 2 = nsq (r p) := Real.sq_sqrt hn.le
  rw [Fin.sum_univ_three, key 0, key 1, key 2]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl]
  rw [sym 1 0, sym 2 0, sym 2 1]
  generalize S 0 1 = s01
  generalize S 0 2 = s02
  generalize S 1 2 = s12
  generalize fderiv ℝ r p (ee 0) = r0
  generalize fderiv ℝ r p (ee 1) = r1
  generalize fderiv ℝ r p (ee 2) = r2
  generalize √(nsq (r p)) = N at *
  generalize r p = R at *
  field_simp
  rw [hs2]
  simp only [det3, nsq]
  ring

/-! ## 2. The deformation -/

theorem flux_periodic {r : (Fin 3 → ℝ) → V3} {c : Fin 3 → ℝ} (h : ∀ p, r (p + c) = r p) (i : Fin 3) (p : Fin 3 → ℝ) : flux r i (p + c) = flux r i p := by
  have hd : fderiv ℝ r (p + c) = fderiv ℝ r p := by
    have := fderiv_comp_add_right (𝕜 := ℝ) (f := r) (x := p) c
    rw [← this]; congr 1; funext q; exact h q
  rw [flux, flux, h, hd]

/-- **Gauss's integral is the same at both ends of a family of closed curves that never touch.** -/
theorem deform {r : (Fin 3 → ℝ) → V3} {S : ℝ} (hS : 0 ≤ S) (hr : ∀ p : Fin 3 → ℝ, 0 ≤ p 0 → p 0 ≤ S → ContDiffAt ℝ 2 r p ∧ r p ≠ 0)
    (h1 : ∀ p, r (p + (2 * Real.pi) • ee 1) = r p) (h2 : ∀ p, r (p + (2 * Real.pi) • ee 2) = r p) :
    ∫ x in Icc (0 : Fin 2 → ℝ) (fun _ => 2 * Real.pi), flux r 0 (Fin.insertNth 0 S x) = ∫ x in Icc (0 : Fin 2 → ℝ) (fun _ => 2 * Real.pi), flux r 0 (Fin.insertNth 0 0 x) := by
  have hp := Real.two_pi_pos
  let a : Fin 3 → ℝ := 0
  let b : Fin 3 → ℝ := ![S, 2 * Real.pi, 2 * Real.pi]
  have hab : a ≤ b := fun i => by fin_cases i <;> simp [a, b, hS, hp.le]
  have hin : ∀ p ∈ Icc a b, 0 ≤ p 0 ∧ p 0 ≤ S := fun p hp => ⟨hp.1 0, hp.2 0⟩
  have hf : ∀ p ∈ Icc a b, ∀ i, DifferentiableAt ℝ (flux r i) p := fun p hp => (flux_div (hr p (hin p hp).1 (hin p hp).2).1 (hr p (hin p hp).1 (hin p hp).2).2).1
  have hz : ∀ p ∈ Icc a b, ∑ i, fderiv ℝ (flux r i) p (Pi.single i 1) = 0 := fun p hp => (flux_div (hr p (hin p hp).1 (hin p hp).2).1 (hr p (hin p hp).1 (hin p hp).2).2).2
  have hsub : (Set.pi univ fun i => Ioo (a i) (b i)) ⊆ Icc a b := fun p hp => ⟨fun i => (hp i (mem_univ i)).1.le, fun i => (hp i (mem_univ i)).2.le⟩
  have D := integral_divergence_of_hasFDerivAt_off_countable' a b hab (flux r) (fun i p => fderiv ℝ (flux r i) p) ∅ countable_empty
    (fun i p hp => (hf p hp i).continuousAt.continuousWithinAt) (fun p hp i => (hf p (hsub hp.1) i).hasFDerivAt)
    ((integrableOn_zero : IntegrableOn (fun _ : Fin 3 → ℝ => (0 : ℝ)) (Icc a b) volume).congr_fun (fun p hp => (hz p hp).symm) measurableSet_Icc)
  rw [setIntegral_congr_fun measurableSet_Icc hz, integral_zero, Fin.sum_univ_three] at D
  have p1 : ∀ x : Fin 2 → ℝ, flux r 1 (Fin.insertNth 1 (b 1) x) = flux r 1 (Fin.insertNth 1 (a 1) x) := fun x => by
    rw [← flux_periodic h1 1 (Fin.insertNth 1 (a 1) x)]
    congr 1; funext i; fin_cases i <;> simp [a, b, Fin.insertNth, Fin.succAboveCases]
  have p2 : ∀ x : Fin 2 → ℝ, flux r 2 (Fin.insertNth 2 (b 2) x) = flux r 2 (Fin.insertNth 2 (a 2) x) := fun x => by
    rw [← flux_periodic h2 2 (Fin.insertNth 2 (a 2) x)]
    congr 1; funext i; fin_cases i <;> simp [a, b, Fin.insertNth, Fin.succAboveCases]
  simp only [p1, p2, sub_self, add_zero] at D
  have e1 : a ∘ Fin.succAbove 0 = (0 : Fin 2 → ℝ) := rfl
  have e2 : b ∘ Fin.succAbove 0 = fun _ : Fin 2 => 2 * Real.pi := by funext i; fin_cases i <;> rfl
  rw [e1, e2] at D
  exact (sub_eq_zero.1 D.symm)

end RH.HopfLink
