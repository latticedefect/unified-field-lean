-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/CohnElkies/PoissonSummationLattices/UnitAddTorus.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Analysis.Complex.Exponential  -- PORT: was `public import Mathlib.Analysis.Complex.Exponential`
import Mathlib.Analysis.Fourier.AddCircleMulti  -- PORT: was `public import Mathlib.Analysis.Fourier.AddCircleMulti`
import Mathlib.Analysis.InnerProductSpace.PiL2  -- PORT: was `public import Mathlib.Analysis.InnerProductSpace.PiL2`
import Mathlib.MeasureTheory.Constructions.Pi  -- PORT: was `public import Mathlib.MeasureTheory.Constructions.Pi`
import Mathlib.MeasureTheory.Integral.Bochner.Basic  -- PORT: was `public import Mathlib.MeasureTheory.Integral.Bochner.Basic`
import Mathlib.MeasureTheory.Integral.Pi  -- PORT: was `public import Mathlib.MeasureTheory.Integral.Pi`
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace  -- PORT: was `public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace`
import Mathlib.Topology.Algebra.Group.Quotient  -- PORT: was `public import Mathlib.Topology.Algebra.Group.Quotient`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
Helper lemmas about the quotient map `(Fin n → ℝ) → (ℝ/ℤ)^n` used in the Poisson summation
development.
-/

open scoped BigOperators Real
open MeasureTheory

namespace SchwartzMap.UnitAddTorus

/-- The coordinatewise quotient map `(Fin n → ℝ) → (ℝ/ℤ)^n`. -/
def coeFun (n : ℕ) : (Fin n → ℝ) → UnitAddTorus (Fin n) :=  -- PORT: dropped `@[expose]`, dropped `public`
  fun x i => (x i : UnitAddCircle)

/-- Continuity of the coordinatewise quotient map `coeFun`. -/
@[continuity]
theorem continuous_coeFun {n : ℕ} : Continuous (coeFun n) := by  -- PORT: dropped `public`
  exact continuous_pi fun i => (AddCircle.continuous_mk' (p := (1 : ℝ))).comp (continuous_apply i)

/-- A homeomorphism `α × (Fin n → α) ≃ (Fin (n+1) → α)`, specialized to constant families. -/
def finSuccPiHomeomorph (α : Type*) [TopologicalSpace α] (n : ℕ) :
    (α × (Fin n → α)) ≃ₜ (Fin n.succ → α) where
  toEquiv := Fin.consEquiv (fun _ ↦ α)
  continuous_toFun := by
    simpa [Fin.consEquiv] using Continuous.finCons (by fun_prop) (by fun_prop)
  continuous_invFun := by fun_prop

/-- `coeFun` is an open quotient map, so it presents `(ℝ/ℤ)^n` as a quotient of `ℝ^n`. -/
theorem isOpenQuotientMap_coeFun (n : ℕ) : IsOpenQuotientMap (coeFun n) := by  -- PORT: dropped `public`
  induction n with
  | zero =>
      have h : coeFun 0 =
          (Homeomorph.homeomorphOfUnique (Fin 0 → ℝ) (UnitAddTorus (Fin 0)) : _ → _) := by
        funext x; exact Subsingleton.elim _ _
      simpa [h] using
        (Homeomorph.homeomorphOfUnique (Fin 0 → ℝ) (UnitAddTorus (Fin 0))).isOpenQuotientMap
  | succ n ih =>
      -- Reduce to the product case using `finSuccPiHomeomorph`.
      have h₁ : IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)) := by
        simpa using
          (QuotientAddGroup.isOpenQuotientMap_mk (G := ℝ) (N := AddSubgroup.zmultiples (1 : ℝ)))
      let eX := (finSuccPiHomeomorph (α := ℝ) n).symm
      let eY := finSuccPiHomeomorph (α := UnitAddCircle) n
      have heX : IsOpenQuotientMap (eX : (Fin n.succ → ℝ) → ℝ × (Fin n → ℝ)) :=
        eX.isOpenQuotientMap
      have hprod :
          IsOpenQuotientMap (Prod.map (fun x : ℝ => (x : UnitAddCircle)) (coeFun n)) :=
        IsOpenQuotientMap.prodMap h₁ (ih)
      -- `coeFun (n+1)` is conjugate to `Prod.map` by these homeomorphisms.
      have hconj :
          coeFun n.succ =
            (fun x =>
              eY
                (Prod.map (fun x : ℝ => (x : UnitAddCircle)) (coeFun n) (eX x))) := by
        funext x
        ext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => rfl
      have hhomeoY : IsOpenQuotientMap eY := eY.isOpenQuotientMap
      -- Compose: `Fin n.succ → ℝ` --eX--> `ℝ × (Fin n → ℝ)` --Prod.map--> ...
      --   --> `Fin n.succ → UnitAddCircle` via the homeomorphism.
      rw [hconj]
      exact IsOpenQuotientMap.comp hhomeoY (IsOpenQuotientMap.comp hprod heX)

theorem measurePreserving_coeFun (n : ℕ) (t : ℝ) :
    MeasurePreserving (coeFun n)
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Set.Ioc t (t + 1)))
      (volume : Measure (UnitAddTorus (Fin n))) := by
  -- `coeFun` is the product of the coordinatewise quotient maps `ℝ → UnitAddCircle`,
  -- each of which is measure-preserving on a fundamental interval.
  exact MeasureTheory.measurePreserving_pi
      (μ := fun _ : Fin n => (volume : Measure ℝ).restrict (Set.Ioc t (t + 1)))
      (ν := fun _ : Fin n => (volume : Measure UnitAddCircle))
      (hf := fun _ => UnitAddCircle.measurePreserving_mk t)

theorem volume_restrict_pi_eq_pi_restrict (n : ℕ) (t : ℝ) :
    (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi fun _ : Fin n => Set.Ioc t (t + 1)) =
      Measure.pi fun _ : Fin n => (volume : Measure ℝ).restrict (Set.Ioc t (t + 1)) := by
  exact (Measure.restrict_pi_pi
    (μ := fun _ : Fin n => (volume : Measure ℝ)) (s := fun _ : Fin n => Set.Ioc t (t + 1)))

theorem mFourier_apply_coeFun (n : ℕ) (k : Fin n → ℤ) (x : Fin n → ℝ) :
    UnitAddTorus.mFourier k (coeFun n x) =
      Complex.exp
        (2 * π * Complex.I *
          (∑ i : Fin n, (k i : ℝ) * x i)) := by
  -- Unfold, then rewrite `fourier` explicitly on real representatives and use `exp_sum`.
  simpa [UnitAddTorus.mFourier, ContinuousMap.coe_mk, coeFun, fourier_coe_apply, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm] using
    (Complex.exp_sum (s := (Finset.univ : Finset (Fin n)))
        (f := fun i : Fin n => 2 * π * Complex.I * ((k i : ℝ) * x i))).symm

/--
Evaluate the additive character `mFourier k` on a point `x : ℝ^n`
viewed in the torus via `coeFun`.
-/
theorem mFourier_apply_coeFun_ofLp (n : ℕ) (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :  -- PORT: dropped `public`
    UnitAddTorus.mFourier k (coeFun n (WithLp.ofLp x)) =
      Complex.exp
        (2 * π * Complex.I *
          (∑ i : Fin n, (k i : ℝ) * x i)) := by
  simpa using (mFourier_apply_coeFun (n := n) (k := k) (x := WithLp.ofLp x))

/--
Pull back Haar integration on `(ℝ/ℤ)^n` to the fundamental cube `∏ i, (t, t+1] ⊆ ℝ^n`.
-/
theorem integral_eq_integral_preimage_coeFun (n : ℕ) (t : ℝ) (g : UnitAddTorus (Fin n) → ℂ)  -- PORT: dropped `public`
    (hg : AEStronglyMeasurable g (volume : Measure (UnitAddTorus (Fin n)))) :
    (∫ y : UnitAddTorus (Fin n), g y) =
      ∫ x, g (coeFun n x) ∂(volume : Measure (Fin n → ℝ)).restrict
        (Set.univ.pi fun _ : Fin n => Set.Ioc t (t + 1)) := by
  have hmp := measurePreserving_coeFun n t
  have h1 :
      (∫ y : UnitAddTorus (Fin n), g y) =
        ∫ x, g (coeFun n x) ∂(Measure.pi fun _ : Fin n =>
          (volume : Measure ℝ).restrict (Set.Ioc t (t + 1))) := by
    rw [← hmp.map_eq]
    simpa using (MeasureTheory.integral_map (hφ := hmp.aemeasurable) (f := g)
      (hfm := by simpa [hmp.map_eq] using hg))
  simpa [(volume_restrict_pi_eq_pi_restrict n t).symm] using h1

end SchwartzMap.UnitAddTorus

end SPPort  -- PORT: see the namespace line
