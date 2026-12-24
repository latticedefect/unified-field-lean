import Vendor.Whole.Dec18.SethWilsonNotes.Seth.Statements

/-!
# Permuting the four axes of the periodic lattice

PORT: rebuilt here. Seth Wilson's `YMCentre/Twist/AxisPerm.lean` is not on disk; the names and statements
below are the ones his `R35WilsonTransfer` and `R36WilsonBlocks` modules apply, and the proofs were written
for this tree. The original's twisted-action statements are not rebuilt.

Relabelling the axes permutes the sites and the links, carries plaquettes to plaquettes and preserves the
product Haar law. `R35.Spokes.physical` uses this to put any axis in the place of time.
-/

set_option autoImplicit false

noncomputable section

namespace YMCentre.Twist.ElectricRP

open StatementsV3 MeasureTheory

variable {N L : ℕ}

/-- The site whose coordinate along `σ i` is the coordinate of `x` along `i`. -/
def axisSite (σ : Equiv.Perm (Fin 4)) : LatticeSite L ≃ LatticeSite L :=
  Equiv.arrowCongr σ (Equiv.refl (ZMod L))

theorem axisSite_apply (σ : Equiv.Perm (Fin 4)) (x : LatticeSite L) (i : Fin 4) :
    axisSite σ x i = x (σ.symm i) := rfl

theorem axisSite_apply_perm (σ : Equiv.Perm (Fin 4)) (x : LatticeSite L) (i : Fin 4) :
    axisSite σ x (σ i) = x i := by
  rw [axisSite_apply, Equiv.symm_apply_apply]

theorem axisSite_shift (σ : Equiv.Perm (Fin 4)) (x : LatticeSite L) (i : Fin 4) :
    axisSite σ (latticeShift x i) = latticeShift (axisSite σ x) (σ i) := by
  funext j
  obtain ⟨k, rfl⟩ := σ.surjective j
  rw [axisSite_apply_perm]
  change x k + (Pi.single i 1 : LatticeSite L) k =
    axisSite σ x (σ k) + (Pi.single (σ i) 1 : LatticeSite L) (σ k)
  rw [axisSite_apply_perm]
  by_cases h : k = i
  · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (σ.injective.ne h)]

/-- The relabelling of links that goes with `axisSite`. -/
def axisLink (σ : Equiv.Perm (Fin 4)) : LatticeSite L × Fin 4 ≃ LatticeSite L × Fin 4 :=
  Equiv.prodCongr (axisSite σ) σ

/-- The configuration read in the relabelled axes. -/
def axisConfig (σ : Equiv.Perm (Fin 4)) (U : LatticeConfig N L) : LatticeConfig N L :=
  fun x i => U (axisSite σ x) (σ i)

theorem plaquetteHolonomy_axisConfig (σ : Equiv.Perm (Fin 4)) (U : LatticeConfig N L)
    (x : LatticeSite L) (i j : Fin 4) :
    plaquetteHolonomy (axisConfig σ U) x i j =
      plaquetteHolonomy U (axisSite σ x) (σ i) (σ j) := by
  simp only [plaquetteHolonomy, axisConfig, axisSite_shift]

theorem plaquetteHolonomy_swap (U : LatticeConfig N L) (x : LatticeSite L) (i j : Fin 4) :
    plaquetteHolonomy U x j i = (plaquetteHolonomy U x i j)⁻¹ := by
  simp only [plaquetteHolonomy]
  group

private theorem two_mul_sum_lt (G : Fin 4 → Fin 4 → ℝ) (hG : ∀ a b, G a b = G b a) :
    2 * ∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j), G i j =
      ∑ i : Fin 4, ∑ j : Fin 4, G i j - ∑ i : Fin 4, G i i := by
  simp only [Finset.sum_filter, Fin.sum_univ_four]
  simp
  rw [hG 1 0, hG 2 0, hG 3 0, hG 2 1, hG 3 1, hG 3 2]
  ring

/-- The sum of a symmetric array over unordered pairs of axes does not see a relabelling. -/
theorem sum_lt_perm (σ : Equiv.Perm (Fin 4)) (G : Fin 4 → Fin 4 → ℝ)
    (hG : ∀ a b, G a b = G b a) :
    ∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j), G (σ i) (σ j) =
      ∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j), G i j := by
  have h1 := two_mul_sum_lt (fun a b => G (σ a) (σ b)) fun _ _ => hG _ _
  have h2 := two_mul_sum_lt G hG
  have h3 : ∑ i : Fin 4, ∑ j : Fin 4, G (σ i) (σ j) = ∑ i : Fin 4, ∑ j : Fin 4, G i j :=
    (Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (G (σ i))).trans
      (Equiv.sum_comp σ fun a => ∑ j : Fin 4, G a j)
  have h4 : ∑ i : Fin 4, G (σ i) (σ i) = ∑ i : Fin 4, G i i := Equiv.sum_comp σ fun a => G a a
  linarith

variable (N L) [NeZero L]

/-- Relabelling the axes preserves the product Haar law. -/
theorem measurePreserving_axisConfig (σ : Equiv.Perm (Fin 4)) :
    MeasurePreserving (axisConfig (N := N) (L := L) σ) (latticeHaar N L) (latticeHaar N L) := by
  let d := (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => SUN N) σ).symm
  have hd : MeasurePreserving d (Measure.pi fun _ : Fin 4 => sunHaar N)
      (Measure.pi fun _ : Fin 4 => sunHaar N) :=
    (measurePreserving_piCongrLeft (fun _ : Fin 4 => sunHaar N) σ).symm
  exact measurePreserving_arrowCongr' _ _ (axisSite (L := L) σ).symm d fun _ => hd

theorem integral_axisConfig (σ : Equiv.Perm (Fin 4)) (F : LatticeConfig N L → ℝ)
    (hF : Continuous F) :
    (∫ U, F (axisConfig σ U) ∂latticeHaar N L) = ∫ U, F U ∂latticeHaar N L := by
  have h := measurePreserving_axisConfig N L σ
  have hm := integral_map h.measurable.aemeasurable
    (hF.aestronglyMeasurable (μ := Measure.map (axisConfig σ) (latticeHaar N L)))
  rw [h.map_eq] at hm
  exact hm.symm

end YMCentre.Twist.ElectricRP
