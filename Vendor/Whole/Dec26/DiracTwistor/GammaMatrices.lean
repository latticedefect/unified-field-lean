import Vendor.Whole.Dec26.DiracTwistor.DiracTwistor

/-!
# Two twistor functions solve Dirac's equation, one for each hand

Tom, 2026-12-26: "we don't have dirac twistor in here".

* `gam`, `gam_clifford`: the gamma matrices of the thesis (`Framework.Relativity.DiracCliffordRep`), and Clifford's relations.
* **`dirac_iff`**: at a real event `(t, x, y, z)` Dirac's equation without mass, `∑ γ^μ ∂_μ Ψ = 0`, for four components is `Weyl` for the first two, read at the event, and `Weyl`
  for the last two, read at the event in the mirror, `(t, −x, −y, −z)`.
* **`dirac_of_twistor`**: so a pair of twistor functions, one read directly and one in the mirror, gives a solution.

**What it teaches.** The two hands of an electron without mass are one equation and its mirror image.

**Triviality check.** `dirac_iff` is a change of coordinates, and it is what makes `Weyl` Dirac's equation and not a definition of ours.

What is not here: the mass, which is the term that joins the two hands.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open Complex RH.PenroseTwistor RH.GravityLaw Matrix

/-- The gamma matrices of the thesis's `Framework.Relativity.DiracCliffordRep` (`fγ0` to `fγ3`), entry by entry. -/
def gam : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ :=
  ![!![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0], !![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0],
    !![0, 0, 0, -I; 0, 0, I, 0; 0, I, 0, 0; -I, 0, 0, 0], !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]]

/-- They obey Clifford's relations for the signature `(+, −, −, −)`. -/
theorem gam_clifford (μ ν : Fin 4) :
    gam μ * gam ν + gam ν * gam μ = (if μ = ν then (if μ = 0 then 2 else -2) else 0 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  fin_cases μ <;> fin_cases ν <;> simp [gam] <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- The event `X = (t, x, y, z)` in null coordinates, seen directly (`s = 1`) or in the mirror (`s = −1`). -/
def ev (s : ℝ) : Coord 4 →L[ℝ] Pt := LinearMap.toContinuousLinearMap
  { toFun := fun X => nullPt (X 0) (s * X 1) (s * X 2) (s * X 3)
    map_add' := fun X X' => by simp only [nullPt, Pi.add_apply, Prod.mk_add_mk]; push_cast; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;> ring
    map_smul' := fun c X => by simp only [nullPt, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_mk, real_smul]; push_cast; refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp only <;> ring }

theorem ev_apply (s : ℝ) (X : Coord 4) : ev s X = nullPt (X 0) (s * X 1) (s * X 2) (s * X 3) := rfl

theorem partial_ev {ψ : Pt → ℂ} {s : ℝ} {X : Coord 4} (h : DifferentiableAt ℂ ψ (ev s X)) (μ : Fin 4) :
    coordPartial μ (fun X => ψ (ev s X)) X = fderiv ℂ ψ (ev s X) (ev s (Pi.single μ 1)) := by
  have := (h.hasFDerivAt.restrictScalars ℝ).comp X (ev s).hasFDerivAt
  unfold coordPartial
  rw [show (fun X => ψ (ev s X)) = ψ ∘ ev s from rfl, this.fderiv]
  rfl

theorem ev_t (s : ℝ) : ev s (Pi.single 0 1) = (1 / (√2 : ℝ) : ℂ) • (eU - eV) := by
  simp [ev_apply, nullPt, eU, eV, neg_div]

theorem ev_x (s : ℝ) : ev s (Pi.single 1 1) = (s / (√2 : ℝ) : ℂ) • (eZ + eZ') := by
  simp [ev_apply, nullPt, eZ, eZ']

theorem ev_y (s : ℝ) : ev s (Pi.single 2 1) = (s * I / (√2 : ℝ) : ℂ) • (eZ - eZ') := by
  simp [ev_apply, nullPt, eZ, eZ', mul_comm, neg_div]

theorem ev_z (s : ℝ) : ev s (Pi.single 3 1) = (s / (√2 : ℝ) : ℂ) • (eU + eV) := by
  simp [ev_apply, nullPt, eU, eV]

/-- Dirac's four components: the pair `(ξ₀, ξ₁)` read directly and the pair `(η₀, η₁)` read in the mirror. -/
def spinor (ξ₀ ξ₁ η₀ η₁ : Pt → ℂ) (X : Coord 4) : Fin 4 → ℂ := ![ξ₀ (ev 1 X), ξ₁ (ev 1 X), η₀ (ev (-1) X), η₁ (ev (-1) X)]

/-- **Dirac's equation without mass, `∑ γ^μ ∂_μ Ψ = 0`, is Weyl's equation twice.** -/
theorem dirac_iff {ξ₀ ξ₁ η₀ η₁ : Pt → ℂ} {X : Coord 4} (h₀ : DifferentiableAt ℂ ξ₀ (ev 1 X)) (h₁ : DifferentiableAt ℂ ξ₁ (ev 1 X))
    (k₀ : DifferentiableAt ℂ η₀ (ev (-1) X)) (k₁ : DifferentiableAt ℂ η₁ (ev (-1) X)) :
    ∑ μ, gam μ *ᵥ coordPartial μ (spinor ξ₀ ξ₁ η₀ η₁) X = 0 ↔ Weyl ξ₀ ξ₁ (ev 1 X) ∧ Weyl η₀ η₁ (ev (-1) X) := by
  have hr : ∀ {ψ : Pt → ℂ} {s : ℝ}, DifferentiableAt ℂ ψ (ev s X) → DifferentiableAt ℝ (fun X => ψ (ev s X)) X := fun h =>
    DifferentiableAt.comp X (h.restrictScalars ℝ) (ev _).differentiableAt
  have hc : ∀ μ, coordPartial μ (spinor ξ₀ ξ₁ η₀ η₁) X = ![fderiv ℂ ξ₀ (ev 1 X) (ev 1 (Pi.single μ 1)), fderiv ℂ ξ₁ (ev 1 X) (ev 1 (Pi.single μ 1)),
      fderiv ℂ η₀ (ev (-1) X) (ev (-1) (Pi.single μ 1)), fderiv ℂ η₁ (ev (-1) X) (ev (-1) (Pi.single μ 1))] := by
    intro μ
    have hd : ∀ i, DifferentiableAt ℝ (fun X => spinor ξ₀ ξ₁ η₀ η₁ X i) X := by
      intro i; fin_cases i
      exacts [hr h₀, hr h₁, hr k₀, hr k₁]
    funext i
    have e : coordPartial μ (spinor ξ₀ ξ₁ η₀ η₁) X i = coordPartial μ (fun X => spinor ξ₀ ξ₁ η₀ η₁ X i) X := by
      unfold coordPartial
      rw [fderiv_pi hd]; rfl
    rw [e]
    fin_cases i
    exacts [partial_ev h₀ μ, partial_ev h₁ μ, partial_ev k₀ μ, partial_ev k₁ μ]
  have hs := sqrt_two_ne
  simp only [Fin.sum_univ_four, hc, ev_t, ev_x, ev_y, ev_z, map_smul, map_add, map_sub, smul_eq_mul, Weyl]
  generalize fderiv ℂ ξ₀ (ev 1 X) = A
  generalize fderiv ℂ ξ₁ (ev 1 X) = B
  generalize fderiv ℂ η₀ (ev (-1) X) = C
  generalize fderiv ℂ η₁ (ev (-1) X) = D
  constructor
  · intro h
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    have e3 := congrFun h 3
    simp [gam, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at e0 e1 e2 e3
    field_simp at e0 e1 e2 e3
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · linear_combination (-1 / 2) * e2 + (1 / 2) * (B eZ - B eZ') * I_sq
    · linear_combination (-1 / 2) * e3 - (1 / 2) * (A eZ - A eZ') * I_sq
    · linear_combination (-1 / 2) * e0 + (1 / 2) * (D eZ - D eZ') * I_sq
    · linear_combination (-1 / 2) * e1 - (1 / 2) * (C eZ - C eZ') * I_sq
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    funext i
    fin_cases i <;> simp [gam, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> field_simp
    · linear_combination (-2) * h3 + (D eZ - D eZ') * I_sq
    · linear_combination (-2) * h4 - (C eZ - C eZ') * I_sq
    · linear_combination (-2) * h1 + (B eZ - B eZ') * I_sq
    · linear_combination (-2) * h2 - (A eZ - A eZ') * I_sq

/-- **Two twistor functions, one for each hand, give a solution of Dirac's equation.** -/
theorem dirac_of_twistor {f f' : ℂ × ℂ × ℂ → ℂ} {g Y g' Y' : ℝ → ℂ} {a b a' b' : ℝ} {X : Coord 4} (hg : Continuous g)
    (hY : Continuous Y) (hg' : Continuous g') (hY' : Continuous Y')
    (hf : ∀ θ ∈ Set.uIcc a b, ContDiffAt ℂ 1 f (twistor (ev 1 X) (Y θ)))
    (hf' : ∀ θ ∈ Set.uIcc a' b', ContDiffAt ℂ 1 f' (twistor (ev (-1) X) (Y' θ))) :
    ∑ μ, gam μ *ᵥ coordPartial μ (spinor (field f g Y a b) (field f (fun θ => Y θ * g θ) Y a b) (field f' g' Y' a' b')
      (field f' (fun θ => Y' θ * g' θ) Y' a' b')) X = 0 :=
  (dirac_iff (hasFDerivAt_field hg hY hf).2.differentiableAt (hasFDerivAt_field (hY.mul hg) hY hf).2.differentiableAt
    (hasFDerivAt_field hg' hY' hf').2.differentiableAt (hasFDerivAt_field (hY'.mul hg') hY' hf').2.differentiableAt).2
    ⟨weyl_field hg hY hf, weyl_field hg' hY' hf'⟩

end RH.DiracTwistor
