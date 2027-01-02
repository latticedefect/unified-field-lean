import Vendor.Whole.Jan02.ColourRoot.Walls
import Vendor.Whole.Jan02.ColourRoot.FieldMotion
import Vendor.Whole.Jan02.ColourPoint.Colour

/-!
# Gravity and colour at one point of space

Tom, 2027-01-02: "Next step", after colour at one point (`RH.ColourPoint.colour_at_one_point`). Here the same field is at one point of a closed universe that moves.

* `mag_commutator`: what the sides of the closed universe add to `RH.ColourPoint` is the term `φ_i`; the rest of the magnetic part is the commutator `cr` there.
* `slice_potential`: on the slice `s` the constraint of `einstein_colour_iff`, with `b = −β`, has gravity's `pot` and the squares of the field's weights `wt`.
* **`gravity_and_colour_at_one_point`**: Einstein's equations with the field, the field's own equations, and the quantum states toward the singularity, in one statement.

**What it teaches.** Near the singularity gravity does not feel the colour. The field's wall stands where gravity's stands, and it only pushes the same way, so the table is
the same triangle and the waves on it are the Hecke waves, for every strength of the field. The field is carried along in the state it had.

**What it does not say.** The quantisation of the field's part of the constraint, `π_i → −i ∂_i` on each slice, is put in; gravity's part is `quantum_polar`. The states of the
field are those unchanged when the three colours are permuted. One field for each side: a field whose colours are turned against the sides has a stress that is not
diagonal. One point: nothing here is about the gap of the four-dimensional theory.

**Triviality check.** That a Yang–Mills field gives walls on gravity's own planes in four dimensions is known (Damour, Henneaux and Nicolai). New is the limit as a theorem about
the operators, and the Lean.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ColourRoot

open MeasureTheory Set Filter Topology UpperHalfPlane
open RH.GravityLaw RH.GravityLaw.BianchiNine RH.GravityLaw.Friedmann RH.BilliardBound RH.GravityLaw.QuantumWalls RH.ColourPoint RH.GravityLaw.WaveBasis RH.MatterFlow
open RH.GravityLaw.DeWittWave (dewitt)
open RH.GaugeUniverse (IsYangMillsOn gaugeStress)

/-- Each colour along its own side, as a point of `RH.ColourPoint`. -/
def diag (φ : Fin 3 → ℝ) : Nine → ℝ := fun p => if p.1 = p.2 then φ p.1 else 0

/-- **The magnetic part is the side's own term and the commutator of `RH.ColourPoint`.** -/
theorem mag_commutator (i : Fin 3) (φ : Fin 3 → ℝ) : mag i φ = φ i + cr (i + 1, i) (diag φ) := by
  fin_cases i <;> simp [mag, cr, diag, show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] <;>
    ring

/-- **The constraint on the slice**: with `b = −β` and `2c s²` from the polar form, gravity's potential and the field's squared weights. -/
theorem slice_potential (c s : ℝ) (z : ℍ) (h : Fin 3 → ℝ) :
    2 * c * s ^ 2 * (wallPot (-betaOf s z) + ∑ i, Real.exp (2 * (-betaOf s z) i) * h i) = pot (2 * c) s z + ∑ i, 2 * c * h i * wt s (.inl i) z ^ 2 := by
  have e : ∀ i, wt s (.inl i) z ^ 2 = s ^ 2 * Real.exp (2 * (-betaOf s z) i) := fun i => by
    rw [wt, mul_pow, ← Real.exp_nat_mul]; rfl
  simp only [e, pot, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Gravity and colour at one point of space.**
1. Einstein's equations of the closed universe with the three colours, each along its own side: the constraint and the three forces.
2. The field's own equations.
3. The quantum states: for every strength of gravity's potential and of the field's motion and magnetic part, toward the singularity the solution of the joint equation with
   the source `f ⊗ χ` tends to `u ⊗ χ`, with `u` zero beyond the walls and `L u = f − (1 + η) u` on the tile, `L` the Laplacian whose eigenfunctions are the Hecke waves,
   and the energy of the field tends to zero. -/
theorem gravity_and_colour_at_one_point :
    (∀ (b φ : Fin 3 → ℝ → ℝ) (I : Set ℝ), IsOpen I → (∀ i, ContDiffOn ℝ 2 (b i) I) → (∀ i, ContDiffOn ℝ 2 (φ i) I) → ∀ e : ℝ, e ≠ 0 → ∀ (κ Λ : ℝ) (ρ P : ℝ → ℝ),
      (EinsteinEquation (mixmasterMetric b) Λ κ (fun p => gaugeStress e (mixmasterMetric b) (alongAll φ) p + fluid b ρ P p) (eulerSlab I) ↔ ∀ t ∈ I,
        dewitt (fun i => deriv (b i) t) + wallPot (fun k => b k t) + 2 * Real.exp (2 * ∑ k, b k t) * (κ * ρ t + Λ) + 2 * κ * ∑ i, loadA e b φ i t = 0 ∧
          ∀ k, deriv (deriv (b k)) t = wallForce (fun k => b k t) k + push κ Λ (ρ t) (P t) (fun k => b k t) + κ * ∑ i, sd i k * loadA e b φ i t) ∧
      (IsYangMillsOn (mixmasterMetric b) (alongAll φ) (eulerSlab I) ↔ ∀ t ∈ I, ∀ i, deriv (fluxA b φ i) t =
        φ (i + 1) t * (Real.exp (2 * b (i + 2) t) * magA φ (i + 2) t) + φ (i + 2) t * (Real.exp (2 * b (i + 1) t) * magA φ (i + 1) t) - Real.exp (2 * b i t) * magA φ i t)) ∧
    ∀ (a b c η : ℝ), 0 < c → 0 ≤ η → ∀ f : L2, RelOdd f → ∀ χ : Fs, (∀ σ, perm σ χ = χ) →
      ∃ u : L2, Tendsto (fun s => wave (qs c η s) f) atTop (𝓝 u) ∧ Tendsto (fun s => sol a b (qs c η s) s (tens χ f) (.inl 0)) atTop (𝓝 (tens χ u)) ∧
        (∀ p, Tendsto (fun s => sol a b (qs c η s) s (tens χ f) (.inr p)) atTop (𝓝 0)) ∧ (∀ᵐ z, z ∉ bigTable → u z = 0) ∧
        (res u, res f - ((1 + η : ℝ) : ℂ) • res u) ∈ lapOp.closure.graph :=
  ⟨fun _ _ _ hI hb hφ _ he κ Λ ρ P => ⟨einstein_colour_iff hI hb hφ he κ Λ ρ P, yangMills_colour_iff hI hb hφ⟩,
    fun a b _ _ hc hη _ hf _ hχ => walls_with_colour a b hc hη hf hχ⟩

end RH.ColourRoot

end

#print axioms RH.ColourRoot.gravity_and_colour_at_one_point
