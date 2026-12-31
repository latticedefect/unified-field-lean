import Vendor.Whole.Dec30.EinsteinLimit.Limit

/-!
# With the evolution of the lattices frozen, the clause on the classical limit fails

`einstein_limit` says that the quantum lattices satisfy `Root.ClassicalLimit`. Here: fields that are the same at two times do not. The clause alone does not test the evolution of a general `GowdyField`, whose exponentials `φ τ` may
depend on the time; those of the lattices do not, so for them it does.

* `kasner`, `kasner_tile`: `P = −τ`, `P' = 1/4`, `λ = τ` solves Einstein's vacuum equations and moves up the table for all times after `0`.
* **`static_fails`**: a family of fields that are the same at the times `1` and `2` fails `ClassicalLimit`, for every length and all observables that separate the points of the table.
* **`frozen_fails`**: so do the lattices of `einstein_limit` with their evolution replaced by the identity, whatever the numbers of points.

The argument and the first draft are an independent checker's (30 December 2026).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open RH.GravityLaw.Gowdy (late base gowdy gowdy_isVacuum_iff coordPartial_of_lines)

open scoped Topology InnerProductSpace

/-- The metric function `P = −τ`. -/
def kP (r : Coord 2) : ℝ := -r 0
/-- The metric function `λ = τ`. -/
def kL (r : Coord 2) : ℝ := r 0

theorem dkP (r : Coord 2) : coordPartial 0 kP r = -1 ∧ coordPartial 1 kP r = 0 :=
  coordPartial_of_lines ((contDiff_apply ℝ ℝ (0 : Fin 2)).neg.differentiable (n := 1) one_ne_zero r)
    ((hasDerivAt_id' (r 0)).neg) (show HasDerivAt (fun _ : ℝ => -(r 0)) 0 (r 1) from hasDerivAt_const _ _)

theorem dkL (r : Coord 2) : coordPartial 0 kL r = 1 ∧ coordPartial 1 kL r = 0 :=
  coordPartial_of_lines ((contDiff_apply ℝ ℝ (0 : Fin 2)).differentiable (n := 1) one_ne_zero r)
    (hasDerivAt_id' (r 0)) (show HasDerivAt (fun _ : ℝ => r 0) 0 (r 1) from hasDerivAt_const _ _)

theorem dconst (c : ℝ) (i : Fin 2) : coordPartial i (fun _ : Coord 2 => c) = fun _ => 0 := by
  funext p; simp [coordPartial]

/-- It solves Einstein's vacuum equations. -/
theorem kasner : IsVacuum (gowdy kP (fun _ => 1 / 4) kL) (base ⁻¹' late 0) := by
  refine (gowdy_isVacuum_iff (P := kP) (Q := fun _ => 1 / 4) (lam := kL) (Gowdy.isOpen_late 0) (fun r _ => (contDiff_apply ℝ ℝ (0 : Fin 2)).neg.contDiffAt) (fun _ _ => contDiffAt_const)
    (fun r _ => (contDiff_apply ℝ ℝ (0 : Fin 2)).contDiffAt)).2 ⟨fun r _ => ?_, fun r _ => ?_⟩
  · have e0 : coordPartial 0 kP = fun _ => -1 := funext fun r => (dkP r).1
    have e1 : coordPartial 1 kP = fun _ => 0 := funext fun r => (dkP r).2
    simp only [Gowdy.waveP, Gowdy.waveQ, dconst, e0, e1]; simp
  · simp only [Gowdy.density, Gowdy.flux, dconst, (dkP r).1, (dkP r).2, (dkL r).1, (dkL r).2]; simp

theorem kasner_tile (τ : ℝ) (h : 0 < τ) (θ : ℝ) : gowdyPt kP (fun _ => 1 / 4) (Gowdy.pt τ θ) ∈ tile := by
  have hy : 1 < Real.exp τ := Real.one_lt_exp_iff.2 h
  refine ⟨?_, ?_, ?_⟩
  · show (0 : ℝ) < 1 / 4; norm_num
  · show (1 / 4 : ℝ) < 1 / 2; norm_num
  · show 1 < Complex.normSq ⟨1 / 4, Real.exp (- -τ)⟩
    rw [Complex.normSq_mk, neg_neg]; nlinarith

/-- **Any family whose Heisenberg fields do not depend on the time fails `ClassicalLimit`**, for every length and observables that separate. -/
theorem static_fails {L : ℝ} (hL : 0 < L) {f : ℕ → Obs} (hf : Separating f) (Q : ℝ → GowdyField L)
    (hQ : ∀ ħ, 0 < ħ → ∀ v h x, (Q ħ).W 1 v h x = (Q ħ).W 2 v h x) : ¬ ClassicalLimit L f Q := by
  intro H
  obtain ⟨x, -, hx⟩ := H kP (fun _ => 1 / 4) kL 0 1 2 (fun r _ => (contDiff_apply ℝ ℝ (0 : Fin 2)).neg.contDiffAt) (fun _ _ => contDiffAt_const)
    (fun r _ => (contDiff_apply ℝ ℝ (0 : Fin 2)).contDiffAt) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) kasner one_pos
    ⟨1, fun τ hτ θ => by rw [one_smul]; exact kasner_tile τ (by linarith [hτ.1]) θ⟩
  obtain ⟨v, hv⟩ := hf _ (kasner_tile 1 one_pos 0) _ (kasner_tile 2 two_pos 0) (fun e => by
    have h1 : Real.exp (- -1) = Real.exp (- -2) := congrArg UpperHalfPlane.im e
    have := Real.exp_injective h1; norm_num at this)
  set A := (f v).1 (gowdyPt kP (fun _ => 1 / 4) (Gowdy.pt 1 0)) with hA
  set B := (f v).1 (gowdyPt kP (fun _ => 1 / 4) (Gowdy.pt 2 0)) with hB
  have hAB : A - B ≠ 0 := sub_ne_zero.2 hv
  let h : Test L := ⟨fun _ => Real.pi / (L * (A - B)), contDiff_const, fun _ => rfl⟩
  have a1 := hx 1 ⟨le_rfl, by norm_num⟩ v h
  have a2 := hx 2 ⟨by norm_num, le_rfl⟩ v h
  have a3 := tendsto_nhds_unique (a1.congr' (by filter_upwards [self_mem_nhdsWithin] with ħ hħ using by rw [hQ ħ hħ])) a2
  have i1 : ∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (gowdyPt kP (fun _ => 1 / 4) (Gowdy.pt 1 θ)) = L * (Real.pi / (L * (A - B)) * A) := by
    rw [show (fun θ => h.1 θ * (f v).1 (gowdyPt kP (fun _ => 1 / 4) (Gowdy.pt 1 θ))) = fun _ => Real.pi / (L * (A - B)) * A from rfl, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have i2 : ∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (gowdyPt kP (fun _ => 1 / 4) (Gowdy.pt 2 θ)) = L * (Real.pi / (L * (A - B)) * B) := by
    rw [show (fun θ => h.1 θ * (f v).1 (gowdyPt kP (fun _ => 1 / 4) (Gowdy.pt 2 θ))) = fun _ => Real.pi / (L * (A - B)) * B from rfl, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [i1, i2] at a3
  have e : L * (Real.pi / (L * (A - B)) * A) = L * (Real.pi / (L * (A - B)) * B) + Real.pi := by field_simp; ring
  rw [e] at a3
  push_cast at a3
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one] at a3
  have h2 : Complex.exp (((L : ℂ) * (Real.pi / (L * (A - B)) * B)) * Complex.I) = 0 := by linear_combination (-1 / 2 : ℂ) * a3
  exact Complex.exp_ne_zero _ h2

/-- The lattice with the evolution replaced by the identity fails, whatever the number of points. -/
theorem frozen_fails {κ : Type*} (T : WaveSystem κ) {L : ℝ} (hL : 0 < L) {f : ℕ → Obs} (hf : Separating f) (N : ℝ → ℕ) :
    ¬ ClassicalLimit L f fun ħ => latGowdy T L ħ (N ħ) f fun _ _ => 1 :=
  static_fails hL hf _ fun _ _ _ _ _ => rfl

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.static_fails
#print axioms RH.GravityLaw.EinsteinLimit.frozen_fails
