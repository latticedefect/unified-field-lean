import Vendor.Whole.Dec25.ZetaDirac.ScalarSpectrum

/-!
# Hilbert–Pólya for Laugesen's operator: a symmetric metric forces real and simple zeros (2026-12-25)

Tom: "see if it comes out and then chase hilbert polya".

Hilbert–Pólya asks for an inner product in which an operator with the zeros as eigenvalues is self-adjoint. For
Laugesen's scalar operator `T = Φ ∘ (-i d/dt) ∘ Φ⁻¹` on the domain `{Φ g : ∫ Φ g = 0}` (`ScalarSpectrum.lean`) the
question has an exact answer at the level of eigenvalues and Jordan chains:

* `real_and_simple`: if `T` is symmetric for a Hermitian form `B` on its domain under which no eigenfunction is
  neutral (`B(w_z, w_z) ≠ 0`), then every zero of `Ξ` is real **and simple**. The form may be indefinite: the same
  theorem covers a Krein metric. Reality is the usual `B(Tw, w) = B(w, Tw)`; simplicity is that a Jordan chain
  `(T - λ) w₁ = w_λ` (which exists in the domain exactly when `Ξ'(λ) = 0`, `exists_chain_iff`) makes `w_λ` neutral:
  `B(w_λ, w_λ) = B((T - λ) w₁, w_λ) = B(w₁, (T - λ) w_λ) = 0`.
* `hilbertPolya`: the positive-definite case, the Hilbert–Pólya metric proper.

**What it teaches.** The tree proves RH (`RH.riemann_hypothesis`, and `OnRH.lean` gives `T` a real spectrum from it), so
for this operator the Hilbert–Pólya question is now only the question of simple zeros: a multiple zero is a Jordan block
of `T`, and no Hermitian form without neutral eigenvectors, positive or indefinite, makes a Jordan block symmetric.
Conversely, with every zero real and simple the eigenfunctions are independent and a form making them orthogonal makes `T`
symmetric on their span; that direction is linear algebra and is not built here. Laugesen's own form is the Krein form of
his Dirac operator, `[Y, Y]_J = ⟪swap(Y(-x)), Y⟫`, and by one integration by parts in his (6) the eigenfunction has
`[Y_λ, Y_λ]_J = -Ξ'(λ)` (by hand, not in Lean): neutral exactly at the multiple zeros, so it is a form of the kind
`real_and_simple` needs precisely when the zeros are simple. His theorem that `D` is not boundedly similar to a normal
operator says that no such metric is equivalent to `L²`.
-/

namespace RH.ZetaDirac

open Complex MeasureTheory
open RH.Thesis.Polya

noncomputable section

/-- Laugesen's scalar operator `T = Φ ∘ (-i d/dt) ∘ Φ⁻¹`, acting on functions. -/
def op (w : ℝ → ℂ) (t : ℝ) : ℂ := -I * (Phi t : ℂ) * deriv (fun s => w s / (Phi s : ℂ)) t

/-- Laugesen's domain: `w = Φ g` with `g` differentiable, and `∫ w = 0`. -/
def Dom : Set (ℝ → ℂ) :=
  {w | ∃ g : ℝ → ℂ, Differentiable ℝ g ∧ (∀ t, w t = (Phi t : ℂ) * g t) ∧ ell w = 0}

theorem Phi_ne_zero (t : ℝ) : (Phi t : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (RH.Hammer.JensenClosed.RH.Jensen.Phi_pos t).ne'

theorem op_eig (z : ℂ) : op (eig z) = z • eig z := by
  funext t
  have e : (fun s : ℝ => eig z s / (Phi s : ℂ)) = fun s : ℝ => cexp (z * I * s) := by
    funext s; unfold eig; exact mul_div_cancel_left₀ _ (Phi_ne_zero s)
  simp only [op, e, Pi.smul_apply, smul_eq_mul]
  rw [(hasDerivAt_wave z t).deriv]
  unfold eig
  linear_combination (-(z * (Phi t : ℂ) * cexp (z * I * t))) * I_mul_I

theorem op_chain (l : ℂ) : op (chain l) = l • chain l + eig l := by
  funext t
  have e : (fun s => chain l s / (Phi s : ℂ)) = wave1 l := by
    funext s
    unfold chain eig wave1
    rw [show I * (s : ℂ) * ((Phi s : ℂ) * cexp (l * I * s)) = (Phi s : ℂ) * (I * s * cexp (l * I * s)) by ring,
      mul_div_cancel_left₀ _ (Phi_ne_zero s)]
  simp only [op, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h := chain_momentum l t
  have hw : wave1 l t = I * t * cexp (l * I * t) := rfl
  rw [hw] at h
  unfold chain eig
  linear_combination (Phi t : ℂ) * h

theorem eig_mem_dom {z : ℂ} (hz : xiLine z = 0) : eig z ∈ Dom :=
  ⟨fun s => cexp (z * I * s), fun t => (hasDerivAt_wave z t).differentiableAt, fun _ => rfl,
    (ell_eig_eq_zero_iff z).mpr hz⟩

theorem chain_mem_dom {l : ℂ} (hl : deriv xiLine l = 0) : chain l ∈ Dom :=
  ⟨wave1 l, differentiable_wave1 l, fun t => by unfold chain eig wave1; ring, by rw [ell_chain, hl]; simp⟩

/-- A Hermitian form on functions for which Laugesen's `T` is symmetric on its domain (conjugate-linear in the first
slot). Positive definite it is a Hilbert–Pólya metric; indefinite, a Krein metric. -/
structure SymmetricForm where
  B : (ℝ → ℂ) → (ℝ → ℂ) → ℂ
  add_left : ∀ u v w, B (u + v) w = B u w + B v w
  smul_left : ∀ (c : ℂ) v w, B (c • v) w = (starRingEnd ℂ) c * B v w
  smul_right : ∀ (c : ℂ) v w, B v (c • w) = c * B v w
  symm : ∀ v ∈ Dom, ∀ w ∈ Dom, B (op v) w = B v (op w)

/-- **A symmetric form with no neutral eigenfunction puts every zero on the line and makes it simple.** -/
theorem real_and_simple (S : SymmetricForm) (hS : ∀ z, xiLine z = 0 → S.B (eig z) (eig z) ≠ 0)
    {z : ℂ} (hz : xiLine z = 0) : z.im = 0 ∧ deriv xiLine z ≠ 0 := by
  have hw := eig_mem_dom hz
  have h1 := S.symm _ hw _ hw
  rw [op_eig, S.smul_left, S.smul_right] at h1
  have hreal : (starRingEnd ℂ) z = z := mul_right_cancel₀ (hS z hz) h1
  refine ⟨?_, ?_⟩
  · have := congrArg Complex.im hreal
    rw [Complex.conj_im] at this
    linarith
  · intro hd
    have h2 := S.symm _ (chain_mem_dom hd) _ hw
    rw [op_chain, op_eig, S.add_left, S.smul_left, S.smul_right, hreal] at h2
    exact hS z hz (by linear_combination h2)

/-- **Hilbert–Pólya for Laugesen's operator.** A positive-definite form on the domain for which `T` is symmetric puts
every zero of `Ξ` on the line and makes it simple. -/
theorem hilbertPolya (S : SymmetricForm) (hpos : ∀ w ∈ Dom, w ≠ 0 → 0 < (S.B w w).re)
    {z : ℂ} (hz : xiLine z = 0) : z.im = 0 ∧ deriv xiLine z ≠ 0 := by
  refine real_and_simple S (fun z hz h0 => ?_) hz
  have := hpos _ (eig_mem_dom hz) (eig_ne_zero z)
  rw [h0, Complex.zero_re] at this
  exact lt_irrefl _ this

end

end RH.ZetaDirac
