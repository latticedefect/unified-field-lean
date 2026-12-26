import Vendor.Whole.Dec25.ZetaDirac.KreinGram

/-!
# Laugesen's eigenfunction solves his Dirac equation, and `D` is symmetric for the Hilbert–Pólya metric (2026-12-26)

Tom: "Prove the eigen-equation", "Build √F's derivative from Hardy's PhiC and prove both Dirac component equations".

Laugesen's operator (arXiv:2612.37040, his (3)) acts on `Y = (u, v)` by
`(D Y)₁ = -i (u' + q u)`, `(D Y)₂ = u + i (v' - q v)`, with `q = -F'/(2F)`, `F(x) = 4 Φ(2x)`.

* `hasDerivAt_Phi'`: `Φ` is differentiable on the whole line, its derivative the real part of the derivative of Hardy's
  continuation `PhiC` (`RH.Hardy.differentiableAt_PhiC_vendored` on the strip `|Im w| < π/4`, `PhiC_eq_Phi_vendored`);
  then `F`, `√F` (`hasDerivAt_sqrtF`) and the first component `u = √F e^{iλx}` (`hasDerivAt_hD`);
* **`dirac_first`**: `-i (u' + q u) = λ u`, and **`dirac_second`**: `u + i (v' - q v) = λ v`, for every real `λ`.
  The second needs `W' = u²` (`hasDerivAt_WD`) and the first; neither needs `Ξ(λ) = 0`, which is what puts `v` in `L²`;
* `dirac_span`: on a finite combination `Y = ∑ a_γ Y_γ`, `D Y = ∑ γ a_γ Y_γ`;
* **`kreinForm_dirac_symm`**: `[D Y, Z]_J = [Y, D Z]_J` on finite spans of real zeros, and
  **`hpForm_dirac_symm`**: `D` is symmetric for the positive metric `B(Y, Z) = [C Y, Z]_J` of `KreinGram.lean`.

**What it teaches.** With `hpForm_span_pos`, the span of Laugesen's eigenfunctions at any finite set of simple zeros
carries an inner product, his own Krein form flipped by the parity of the zero count, in which his Dirac operator is
symmetric with those zeros as eigenvalues: a Hilbert–Pólya operator on every finite piece of the spectrum, with nothing
assumed but the zeros being simple. What is not here is the passage to all zeros at once: the completion of that span,
whose weights `|Ξ′(γ)| = |ρ(ρ - 1)/2 · Γℝ(ρ) · ζ′(ρ)|` shrink like `e^{-π|γ|/4}`, is not `L²` (Laugesen, §3).
-/

namespace RH.ZetaDirac

open Complex MeasureTheory Filter Topology Set
open RH.Thesis.Polya

noncomputable section

/-! ### `Φ`, `F` and `√F` are differentiable -/

/-- The derivative of `Φ` on the line, from Hardy's continuation `PhiC`. -/
def Phi' (u : ℝ) : ℝ := (deriv RH.Hardy.PhiC (u : ℂ)).re

theorem hasDerivAt_Phi' (u : ℝ) : HasDerivAt Phi (Phi' u) u := by
  have hmem : ((u : ℂ)) ∈ RH.Hardy.PhiStrip := by
    show |((u : ℂ)).im| < Real.pi / 4
    simp [Real.pi_pos]
  have h := (RH.Hardy.differentiableAt_PhiC_vendored hmem).hasDerivAt.real_of_complex
  have e : (fun x : ℝ => (RH.Hardy.PhiC (x : ℂ)).re) = Phi := by
    funext x; rw [RH.Hardy.PhiC_eq_Phi_vendored]; simp
  rw [e] at h
  exact h

/-- `F′(x) = 8 Φ′(2x)`. -/
def kernelF' (x : ℝ) : ℝ := 8 * Phi' (2 * x)

theorem hasDerivAt_kernelF (x : ℝ) : HasDerivAt kernelF (kernelF' x) x := by
  have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
  have h := ((hasDerivAt_Phi' (2 * x)).comp x h2).const_mul 4
  exact h.congr_deriv (by unfold kernelF'; ring)

/-- `(√F)′ = F′/(2√F)`. -/
theorem hasDerivAt_sqrtF (x : ℝ) :
    HasDerivAt (fun y => Real.sqrt (kernelF y)) (kernelF' x / (2 * Real.sqrt (kernelF x))) x :=
  (hasDerivAt_kernelF x).sqrt (kernelF_pos x).ne'

/-- Laugesen's potential `q = -F'/(2F)`. -/
def qL (x : ℝ) : ℝ := -kernelF' x / (2 * kernelF x)

theorem hasDerivAt_hD (l x : ℝ) :
    HasDerivAt (hD l)
      (((kernelF' x / (2 * Real.sqrt (kernelF x)) : ℝ) : ℂ) * cexp (l * I * x) +
        (Real.sqrt (kernelF x) : ℂ) * ((l : ℂ) * I * cexp (l * I * x))) x := by
  have h1 := (hasDerivAt_sqrtF x).ofReal_comp
  have h2 := hasDerivAt_wave (l : ℂ) x
  exact h1.mul h2

/-! ### The two component equations -/

/-- The first component of `D Y`, `-i (u' + q u)`. -/
def diracD1 (U : ℝ → ℂ) (x : ℝ) : ℂ := -I * (deriv U x + (qL x : ℂ) * U x)

/-- The second component of `D Y`, `u + i (v' - q v)`. -/
def diracD2 (U V : ℝ → ℂ) (x : ℝ) : ℂ := U x + I * (deriv V x - (qL x : ℂ) * V x)

/-- `u' + q u = iλ u`. -/
theorem deriv_hD_add (l x : ℝ) : deriv (hD l) x + (qL x : ℂ) * hD l x = (l : ℂ) * I * hD l x := by
  rw [(hasDerivAt_hD l x).deriv]
  have hs : 0 < Real.sqrt (kernelF x) := Real.sqrt_pos.mpr (kernelF_pos x)
  have hFc : ((kernelF x : ℝ) : ℂ) = (Real.sqrt (kernelF x) : ℂ) * (Real.sqrt (kernelF x) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (kernelF_pos x).le]
  have hs' : (Real.sqrt (kernelF x) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  unfold qL hD
  push_cast
  rw [hFc]
  field_simp
  ring

/-- **The first component of Laugesen's eigen-equation**: `-i (u' + q u) = λ u`. -/
theorem dirac_first (l x : ℝ) : diracD1 (hD l) x = l * hD l x := by
  unfold diracD1
  rw [deriv_hD_add]
  linear_combination (-(l : ℂ) * hD l x) * I_mul_I

theorem hasDerivAt_vD (l x : ℝ) :
    HasDerivAt (vD l) ((I * wD l x * hD l x - I * WD l x * deriv (hD l) x) / hD l x ^ 2) x := by
  have h := ((hasDerivAt_WD l x).const_mul I).div (hasDerivAt_hD l x) (hD_ne_zero l x)
  rw [← (hasDerivAt_hD l x).deriv] at h
  exact h

/-- **The second component of Laugesen's eigen-equation**: `u + i (v' - q v) = λ v`. -/
theorem dirac_second (l x : ℝ) : diracD2 (hD l) (vD l) x = l * vD l x := by
  unfold diracD2
  rw [(hasDerivAt_vD l x).deriv]
  have hu := hD_ne_zero l x
  have hw : wD l x = hD l x * hD l x := (hD_mul_self l x).symm
  have hd : deriv (hD l) x = (l : ℂ) * I * hD l x - (qL x : ℂ) * hD l x := by
    rw [← deriv_hD_add]; ring
  rw [hw, hd]
  unfold vD
  field_simp
  linear_combination (hD l x ^ 2 - I * WD l x * (l : ℂ)) * I_mul_I

/-! ### `D` on finite spans -/

theorem differentiable_hD (l : ℝ) : Differentiable ℝ (hD l) := fun x => (hasDerivAt_hD l x).differentiableAt

theorem differentiable_vD (l : ℝ) : Differentiable ℝ (vD l) := fun x => (hasDerivAt_vD l x).differentiableAt

theorem deriv_spanU (S : Finset ℝ) (a : ℝ → ℂ) (x : ℝ) :
    deriv (spanU S a) x = ∑ γ ∈ S, a γ * deriv (hD γ) x := by
  have h : HasDerivAt (spanU S a) (∑ γ ∈ S, a γ * deriv (hD γ) x) x := by
    have := HasDerivAt.fun_sum (u := S) (fun γ _ => ((differentiable_hD γ x).hasDerivAt).const_mul (a γ))
    exact this
  exact h.deriv

theorem deriv_spanV (S : Finset ℝ) (a : ℝ → ℂ) (x : ℝ) :
    deriv (spanV S a) x = ∑ γ ∈ S, a γ * deriv (vD γ) x := by
  have h : HasDerivAt (spanV S a) (∑ γ ∈ S, a γ * deriv (vD γ) x) x := by
    have := HasDerivAt.fun_sum (u := S) (fun γ _ => ((differentiable_vD γ x).hasDerivAt).const_mul (a γ))
    exact this
  exact h.deriv

/-- **`D ∑ a_γ Y_γ = ∑ γ a_γ Y_γ`**, both components. -/
theorem dirac_span (S : Finset ℝ) (a : ℝ → ℂ) :
    diracD1 (spanU S a) = spanU S (fun γ => (γ : ℂ) * a γ) ∧
      diracD2 (spanU S a) (spanV S a) = spanV S (fun γ => (γ : ℂ) * a γ) := by
  constructor
  · funext x
    unfold diracD1
    rw [deriv_spanU]
    unfold spanU
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have h := dirac_first γ x
    unfold diracD1 at h
    linear_combination a γ * h
  · funext x
    unfold diracD2
    rw [deriv_spanV]
    unfold spanU spanV
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have h := dirac_second γ x
    unfold diracD2 at h
    linear_combination a γ * h

/-! ### Symmetry -/

/-- **`D` is `J`-symmetric on finite spans of real zeros**: `[D Y, Z]_J = [Y, D Z]_J`. -/
theorem kreinForm_dirac_symm (S : Finset ℝ) (hS : ∀ γ ∈ S, xiLine γ = 0) (a b : ℝ → ℂ) :
    kreinForm (diracD1 (spanU S a)) (diracD2 (spanU S a) (spanV S a)) (spanU S b) (spanV S b) =
      kreinForm (spanU S a) (spanV S a) (diracD1 (spanU S b)) (diracD2 (spanU S b) (spanV S b)) := by
  obtain ⟨ha1, ha2⟩ := dirac_span S a
  obtain ⟨hb1, hb2⟩ := dirac_span S b
  rw [ha1, ha2, hb1, hb2, kreinForm_span S hS, kreinForm_span S hS]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [map_mul, Complex.conj_ofReal]
  ring

/-- **`D` is symmetric for the Hilbert–Pólya metric** `B(Y, Z) = [C Y, Z]_J` on finite spans of real zeros: with
`C Y_γ = ± Y_γ` the Krein sign, `B(D Y, Z) = B(Y, D Z)`. -/
theorem hpForm_dirac_symm (S : Finset ℝ) (hS : ∀ γ ∈ S, xiLine γ = 0) (a b : ℝ → ℂ) :
    kreinForm (diracD1 (spanU S fun γ => kreinSign γ * a γ))
        (diracD2 (spanU S fun γ => kreinSign γ * a γ) (spanV S fun γ => kreinSign γ * a γ)) (spanU S b) (spanV S b) =
      kreinForm (spanU S fun γ => kreinSign γ * a γ) (spanV S fun γ => kreinSign γ * a γ)
        (diracD1 (spanU S b)) (diracD2 (spanU S b) (spanV S b)) :=
  kreinForm_dirac_symm S hS _ b

end

end RH.ZetaDirac
