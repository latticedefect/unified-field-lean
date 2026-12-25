import Vendor.Whole.Dec25.RootIILimit.WindowCore
import Vendor.Whole.Dec25.RootIILimit.WindowVelocity
import Vendor.Whole.Dec25.RootIILimit.TimesSmooth

/-!
# The repaired statement with the window written in

`RootIIRen` (`Statement.lean`) lets the coupling factor `Z` and the insertions depend on the number of points in any way at a fixed `ħ`. For insertions of a slope bounded in the number of points `Z` has to tend to `0`
(`core_Z_zero`), and then the field moves only if the velocity of the insertions is unbounded (`core_no_velocity`) and `ħ Z · heat` does not vanish (`core_heat_floor`). The reason is one number: the commutator of a field with its velocity is
`ħ Z · slope²`. So the insertions have to be read in units of their own fluctuation, with a slope up to `1/√(ħ Z)`.

* `Normalised Z A`: the slope of `A ħ n v` is at most `C/√(ħ Z ħ n)`, `C` not depending on `n`. `RenWindow Z A f`: `Renormalised'`, `InWindow` and `Normalised`.
* **`renWindow_unit`**: every `Z` in the window with `Z → 1` as `ħ → 0` at each `n` is allowed, with the insertions `f/√Z`; `renWindow_zLog`: so `RenWindow` is not empty.
* `RootIIWindow`: `RootIIRen` with `RenWindow` in place of `Renormalised'`. **`RootIIWindow.ren : RootIIWindow → RootIIRen`**. `rootIIWindow_of_core`: what remains of it, as named propositions: `CircleExistence T` and `GowdyCore' T RenWindow`,
  that is `CoreInputs'` at each `ħ` and `ClassicalOfLimits`.
* **`window_velocity`**: any choice that proves `GowdyExistenceWith RenWindow` with insertions of bounded slope has unbounded velocities at every `ħ`.

**`RootIIWindow` is not known to be satisfiable, and nothing here says that it is.** The implication to `RootIIRen` is by definition: `RenWindow` contains `Renormalised'`. The insertions `f/√Z` grow with the number of points at a fixed `ħ`, and
`ClassicalLimit` asks the limit field, after `n → ∞`, to have the values of `f` on the solution as `ħ → 0`; the factor is not fixed as `n → ∞`, which is what `BilliardClassical.lean` says is needed. Whether the two can be met together is open.

Used by name: `Renormalised'`, `GowdyExistenceWith`, `scaleObs`, `RootIIRen` (`Statement.lean`), `GowdyCore'`, `gowdyExistenceWith_of_core` (`Existence.lean`), `Slope` (`TimesPhase.lean`), `exists_separating_slope` (`TimesSmooth.lean`),
`no_field_of_velocity` (`WindowVelocity.lean`), `InWindow`, `zLog` (`WindowCore.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal

variable {L : ℝ}

/-- **Insertions in units of their own fluctuation**: the slope is at most a multiple of `1/√(ħ Z)`. -/
def Normalised (Z : ℝ → ℕ → ℝ) (A : ℝ → ℕ → ℕ → Obs) : Prop := ∀ ħ, 0 < ħ → ∀ v, ∃ C : ℝ, ∀ n, Slope (C / √(ħ * Z ħ n)) (A ħ n v)

/-- **The condition on the renormalisation with the window written in.** -/
structure RenWindow (Z : ℝ → ℕ → ℝ) (A : ℝ → ℕ → ℕ → Obs) (f : ℕ → Obs) : Prop where
  ren : Renormalised' Z A f
  window : InWindow Z
  unit : Normalised Z A

theorem Slope.scale {C c : ℝ} (hc : 0 ≤ c) {A : Obs} (h : Slope C A) : Slope (c * C) (scaleObs c A) := by
  obtain ⟨a, h1, h2, h3⟩ := h
  refine ⟨fun z => c * a z, contDiffOn_const.mul h1, fun z hz => congrArg (c * ·) (h2 z hz), fun z => ?_⟩
  have hd : DifferentiableAt ℝ a z := (h1.contDiffAt (isOpen_upper.mem_nhds z.im_pos)).differentiableAt one_ne_zero
  have e : ∀ u, fderiv ℝ (fun z => c * a z) z u = c * fderiv ℝ a z u := fun u => by
    rw [fderiv_const_mul hd]; rfl
  have k : ∀ u, |z.im * fderiv ℝ a z u| ≤ C → |z.im * fderiv ℝ (fun z => c * a z) z u| ≤ c * C := fun u hu => by
    rw [e, show z.im * (c * fderiv ℝ a z u) = c * (z.im * fderiv ℝ a z u) by ring, abs_mul c, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hu hc
  exact ⟨k _ (h3 z).1, k _ (h3 z).2⟩

/-- **Every factor in the window with the right limit as `ħ → 0` is allowed, with the insertions `f/√Z`.** -/
theorem renWindow_unit {Z : ℝ → ℕ → ℝ} (h0 : ∀ ħ, 0 < ħ → ∀ n, 0 < Z ħ n) (h1 : ∀ n, Tendsto (fun ħ => Z ħ n) (𝓝[>] 0) (𝓝 1)) (hW : InWindow Z) {f : ℕ → Obs}
    (hf : ∀ v, ∃ C, Slope C (f v)) : RenWindow Z (fun ħ n v => scaleObs (1 / √(Z ħ n)) (f v)) f where
  ren :=
    { Z_pos := h0
      Z_classical := h1
      A_classical := ⟨fun ħ n _ => 1 / √(Z ħ n), fun _ _ _ => 0, fun _ _ => f, fun ħ hħ n _ => by have := h0 ħ hħ n; positivity,
        fun n _ => by simpa using ((h1 n).sqrt).inv₀ (by simp), fun _ _ => tendsto_const_nhds, fun _ _ _ _ _ => by rw [scaleObs_apply, add_zero],
        fun ε hε => ⟨1, one_pos, fun _ _ _ _ _ _ => by rwa [sub_self, abs_zero]⟩⟩ }
  window := hW
  unit ħ hħ v := by
    obtain ⟨C, hC⟩ := hf v
    refine ⟨√ħ * C, fun n => ?_⟩
    have h := hC.scale (c := 1 / √(Z ħ n)) (by positivity)
    have e : √ħ * C / √(ħ * Z ħ n) = 1 / √(Z ħ n) * C := by
      have := h0 ħ hħ n
      rw [Real.sqrt_mul hħ.le]; field_simp
    rwa [e]

/-- `RenWindow` is not empty: the logarithmic point. -/
theorem renWindow_zLog : ∃ f : ℕ → Obs, Separating f ∧ RenWindow zLog (fun ħ n v => scaleObs (1 / √(zLog ħ n)) (f v)) f := by
  obtain ⟨f, hf, hs⟩ := exists_separating_slope
  exact ⟨f, hf, renWindow_unit (fun _ hħ n => zLog_pos hħ n) (zLog_renormalised' f).Z_classical zLog_window hs⟩

/-- **The repaired statement with the window written in.** Not known to be satisfiable. -/
def RootIIWindow : Prop := ∀ T : WaveSystem ℕ, CircleExistence T ∧ GowdyExistenceWith RenWindow T

/-- **It gives `RootIIRen`.** -/
theorem RootIIWindow.ren (H : RootIIWindow) : RootIIRen := fun T => ⟨(H T).1, (H T).2.mono fun _ _ _ h => h.ren⟩

/-- **What is left of it**: the circle at a constant coupling, and the core with `RenWindow`. Conditional on both. -/
theorem rootIIWindow_of_core (H1 : ∀ T : WaveSystem ℕ, CircleExistence T) (H2 : ∀ T : WaveSystem ℕ, GowdyCore' T RenWindow) : RootIIWindow :=
  fun T => ⟨H1 T, gowdyExistenceWith_of_core T (H2 T)⟩

/-- **In the window a field with insertions of bounded slope needs unbounded velocities**: for a limit with everything `GowdyExistenceWith` asks at one `ħ`, but the decoupling and the classical limit. -/
theorem window_velocity {κ : Type*} (T : WaveSystem κ) (hL : 0 < L) {f : ℕ → Obs} {Z : ℝ → ℕ → ℝ} {A : ℝ → ℕ → ℕ → Obs} (hR : RenWindow Z A f) {ħ : ℝ} (hħ : 0 < ħ)
    {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n)) (hA : ∀ v, ∃ C, ∀ n, Slope C (A ħ n v)) {r : ℕ → ℕ} (hr : StrictMono r)
    {θ : ℕ → ℝ → ℝ} {Q : GowdyField L} {Ω : ∀ τ, Q.H τ} (hQ : Q.IsLimit T (gRen Z ħ) (fun _ => A ħ) V r) (hc : Q.Clauses)
    (H : EvolutionClause T (gRen Z ħ) (fun _ => A ħ) V r θ Q Ω) : ¬ BoundedVelocity T L (gRen Z ħ) (cCl ħ) (A ħ) V θ := fun BV =>
  no_field_of_velocity T hħ (hR.ren.Z_pos ħ hħ) hL hV hA hr.tendsto_atTop ((hR.window ħ hħ).1.comp hr.tendsto_atTop) BV hc.evolution_refl hQ H hc

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.renWindow_unit
#print axioms RH.GravityLaw.RootIILimit.renWindow_zLog
#print axioms RH.GravityLaw.RootIILimit.RootIIWindow.ren
#print axioms RH.GravityLaw.RootIILimit.rootIIWindow_of_core
#print axioms RH.GravityLaw.RootIILimit.window_velocity
