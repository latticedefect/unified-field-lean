import Vendor.Whole.Dec26.DiracTwistor.DiracTwistor

/-!
# Twistors are the spinors of which only Dirac's half of the derivative is left

Tom, 2026-12-26: "we don't have dirac twistor in here".

The derivative of a spinor `(ω₀, ω₁)` is eight numbers. Two of them make Dirac's operator (`diracPart`), the other six Penrose's twistor operator (`TwistorEq` says they vanish).

* `fderiv_eq_zero_of_both`: there is no third part.
* **`twistorEq_iff`**: the spinors with no twistor part, at every point, are `ω₀ = A + C ζ − D v`, `ω₁ = B + C u + D ζ'`: four complex numbers. So twistor space is the space of
  solutions of one equation. `twistor_is_solution`: the tree's twistor of `(p, Y)` is the one with `(0, 0, 1, Y)`.
* **`diracPart_twistor`**: on that solution Dirac's operator gives `2(C, −D)`: it reads off the light direction.

**What it teaches.** A twistor is a place and a direction of light in one object: the twistor equation leaves the two together, and Dirac's operator takes the direction out.

**Triviality check.** `twistorEq_iff` has content in one direction: that the equations force the two free numbers to be the same everywhere. The theorem is Penrose's, known; new in the tree.

What is not here: curved space, where the twistor equation has few solutions, and Kerr's quadric as a solution of the same equation with two indices (Walker and Penrose, 1970),
which is the reason for Carter's constant: `CarterTwistor.lean` at `M = 0` and `WalkerPenrose.lean` with the mass on.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Complex RH.PenroseTwistor

/-- The Dirac half of the derivative of a spinor `(ω₀, ω₁)` of the other hand: two numbers. -/
def diracPart (ω₀ ω₁ : Pt → ℂ) (p : Pt) : ℂ × ℂ :=
  (fderiv ℂ ω₀ p eZ + fderiv ℂ ω₁ p eU, fderiv ℂ ω₀ p eV - fderiv ℂ ω₁ p eZ')

/-- The twistor half, six numbers, is zero: Penrose's twistor equation. -/
def TwistorEq (ω₀ ω₁ : Pt → ℂ) (p : Pt) : Prop :=
  fderiv ℂ ω₀ p eU = 0 ∧ fderiv ℂ ω₀ p eZ' = 0 ∧ fderiv ℂ ω₁ p eZ = 0 ∧ fderiv ℂ ω₁ p eV = 0 ∧
    fderiv ℂ ω₀ p eZ = fderiv ℂ ω₁ p eU ∧ fderiv ℂ ω₀ p eV = -fderiv ℂ ω₁ p eZ'

theorem basis_decomp (w : Pt) : w = w.1 • eU + w.2.1 • eZ + w.2.2.1 • eZ' + w.2.2.2 • eV := by
  simp [eU, eZ, eZ', eV]

theorem clm_apply (L : Pt →L[ℂ] ℂ) (w : Pt) : L w = w.1 * L eU + w.2.1 * L eZ + w.2.2.1 * L eZ' + w.2.2.2 * L eV := by
  conv_lhs => rw [basis_decomp w]
  simp only [map_add, map_smul, smul_eq_mul]

theorem clm_ext {L L' : Pt →L[ℂ] ℂ} (h1 : L eU = L' eU) (h2 : L eZ = L' eZ) (h3 : L eZ' = L' eZ') (h4 : L eV = L' eV) : L = L' :=
  ContinuousLinearMap.ext fun w => by rw [clm_apply L, clm_apply L', h1, h2, h3, h4]

/-- **The derivative of a spinor is its Dirac half and its twistor half**: where both vanish the derivative is zero. -/
theorem fderiv_eq_zero_of_both {ω₀ ω₁ : Pt → ℂ} {p : Pt} (hT : TwistorEq ω₀ ω₁ p) (hD : diracPart ω₀ ω₁ p = 0) :
    fderiv ℂ ω₀ p = 0 ∧ fderiv ℂ ω₁ p = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hT
  have d1 : fderiv ℂ ω₀ p eZ + fderiv ℂ ω₁ p eU = 0 := congrArg Prod.fst hD
  have d2 : fderiv ℂ ω₀ p eV - fderiv ℂ ω₁ p eZ' = 0 := congrArg Prod.snd hD
  have e1 : fderiv ℂ ω₀ p eZ = 0 := by linear_combination (d1 + h5) / 2
  have e2 : fderiv ℂ ω₁ p eU = 0 := by linear_combination (d1 - h5) / 2
  have e3 : fderiv ℂ ω₀ p eV = 0 := by linear_combination (d2 + h6) / 2
  have e4 : fderiv ℂ ω₁ p eZ' = 0 := by linear_combination (h6 - d2) / 2
  exact ⟨clm_ext (by simpa) (by simpa) (by simpa) (by simpa), clm_ext (by simpa) (by simpa) (by simpa) (by simpa)⟩

/-- A function with no derivative in the direction `w` does not change along `w`. -/
theorem add_smul_eq {g : Pt → ℂ} (hg : Differentiable ℂ g) {w : Pt} (h : ∀ p, fderiv ℂ g p w = 0) (p : Pt) (s : ℂ) :
    g (p + s • w) = g p := by
  have hd : ∀ s : ℂ, HasDerivAt (fun s : ℂ => g (p + s • w)) 0 s := fun s => by
    have h1 : HasDerivAt (fun s : ℂ => p + s • w) w s := by
      simpa using ((hasDerivAt_id s).smul_const w).const_add p
    have := (hg (p + s • w)).hasFDerivAt.comp_hasDerivAt s h1
    rwa [h] at this
  have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) s 0
  simpa using this

theorem fderiv_add_smul {g : Pt → ℂ} (hg : Differentiable ℂ g) {w : Pt} (h : ∀ p, fderiv ℂ g p w = 0) (p : Pt) (s : ℂ) :
    fderiv ℂ g (p + s • w) = fderiv ℂ g p := by
  rw [← fderiv_comp_add_right]
  congr 1
  funext q
  exact add_smul_eq hg h q s

/-- The two spinor components of the twistor with the four numbers `A, B, C, D`, as linear functions of the point. -/
def L₀ (C D : ℂ) : Pt →L[ℂ] ℂ :=
  ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).comp (C • incA + D • incB)
/-- The second component. -/
def L₁ (C D : ℂ) : Pt →L[ℂ] ℂ :=
  ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))).comp (C • incA + D • incB)

theorem L₀_apply (C D : ℂ) (p : Pt) : L₀ C D p = C * p.2.1 - D * p.2.2.2 := by simp [L₀, incA, incB, sub_eq_add_neg]
theorem L₁_apply (C D : ℂ) (p : Pt) : L₁ C D p = C * p.1 + D * p.2.2.1 := by simp [L₁, incA, incB]

theorem fderiv_affine (A : ℂ) (L : Pt →L[ℂ] ℂ) (p : Pt) : fderiv ℂ (fun q => A + L q) p = L := (L.hasFDerivAt.const_add A).fderiv

/-- **The solutions of the twistor equation are the twistors**: four numbers, and nothing else. -/
theorem twistorEq_iff {ω₀ ω₁ : Pt → ℂ} (h₀ : Differentiable ℂ ω₀) (h₁ : Differentiable ℂ ω₁) :
    (∀ p, TwistorEq ω₀ ω₁ p) ↔
      ∃ A B C D : ℂ, ∀ p : Pt, ω₀ p = A + (C * p.2.1 - D * p.2.2.2) ∧ ω₁ p = B + (C * p.1 + D * p.2.2.1) := by
  constructor
  · intro h
    have aU := fun p => (h p).1
    have aZ' := fun p => (h p).2.1
    have bZ := fun p => (h p).2.2.1
    have bV := fun p => (h p).2.2.2.1
    have c1 := fun p => (h p).2.2.2.2.1
    have c2 := fun p => (h p).2.2.2.2.2
    have k1 : ∀ p : Pt, fderiv ℂ ω₀ p = fderiv ℂ ω₀ ((0 : Pt) + p.2.1 • eZ + p.2.2.2 • eV) := fun p => by
      conv_lhs => rw [show p = (0 : Pt) + p.2.1 • eZ + p.2.2.2 • eV + p.1 • eU + p.2.2.1 • eZ' by simp [eU, eZ, eZ', eV]]
      rw [fderiv_add_smul h₀ aZ', fderiv_add_smul h₀ aU]
    have k2 : ∀ s s' : ℂ, fderiv ℂ ω₁ ((0 : Pt) + s • eZ + s' • eV) = fderiv ℂ ω₁ 0 := fun s s' => by
      rw [fderiv_add_smul h₁ bV, fderiv_add_smul h₁ bZ]
    have d0 : ∀ p, fderiv ℂ ω₀ p = fderiv ℂ ω₀ 0 := fun p => by
      refine clm_ext ?_ ?_ ?_ ?_
      · rw [aU, aU]
      · rw [k1, c1, k2, c1]
      · rw [aZ', aZ']
      · rw [k1, c2, k2, c2]
    have d1 : ∀ p, fderiv ℂ ω₁ p = fderiv ℂ ω₁ 0 := fun p => by
      refine clm_ext ?_ ?_ ?_ ?_
      · rw [← c1, d0, c1]
      · rw [bZ, bZ]
      · rw [← neg_inj, ← c2, d0, c2]
      · rw [bV, bV]
    have aff : ∀ {g : Pt → ℂ}, Differentiable ℂ g → (∀ p, fderiv ℂ g p = fderiv ℂ g 0) → ∀ p, g p = g 0 + fderiv ℂ g 0 p := by
      intro g hg hc p
      have hd : ∀ q, HasFDerivAt (fun q => g q - fderiv ℂ g 0 q) (0 : Pt →L[ℂ] ℂ) q := fun q => by
        have := (hg q).hasFDerivAt.sub (fderiv ℂ g 0).hasFDerivAt
        rwa [hc q, sub_self] at this
      have := is_const_of_fderiv_eq_zero (𝕜 := ℂ) (fun q => (hd q).differentiableAt) (fun q => (hd q).fderiv) p 0
      simp only [map_zero, sub_zero] at this
      linear_combination this
    refine ⟨ω₀ 0, ω₁ 0, fderiv ℂ ω₀ 0 eZ, -fderiv ℂ ω₀ 0 eV, fun p => ⟨?_, ?_⟩⟩
    · rw [aff h₀ d0 p, clm_apply, aU, aZ']; ring
    · rw [aff h₁ d1 p, clm_apply, bZ, bV, c1, c2]; ring
  · rintro ⟨A, B, C, D, h⟩ p
    have e₀ : ω₀ = fun q => A + L₀ C D q := funext fun q => by rw [(h q).1, L₀_apply]
    have e₁ : ω₁ = fun q => B + L₁ C D q := funext fun q => by rw [(h q).2, L₁_apply]
    unfold TwistorEq
    rw [e₀, e₁, fderiv_affine, fderiv_affine]
    simp [L₀_apply, L₁_apply, eU, eZ, eZ', eV]

/-- **Dirac's operator reads the light direction off a twistor**: on the twistor `(A, B, C, D)` it gives twice `(C, −D)`. -/
theorem diracPart_twistor (A B C D : ℂ) (p : Pt) :
    diracPart (fun q => A + L₀ C D q) (fun q => B + L₁ C D q) p = (2 * C, -(2 * D)) := by
  unfold diracPart
  rw [fderiv_affine, fderiv_affine]
  simp [L₀_apply, L₁_apply, eU, eZ, eZ', eV]
  constructor <;> ring

/-- The tree's twistor of a point and the direction `Y` is the solution with the numbers `(0, 0, 1, Y)`. -/
theorem twistor_is_solution (Y : ℂ) (p : Pt) : (twistor p Y).2 = (0 + L₀ 1 Y p, 0 + L₁ 1 Y p) := by
  simp [twistor, L₀_apply, L₁_apply]

end RH.DiracTwistor
