import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleContraction
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleProjection

set_option autoImplicit false

open MeasureTheory StatementsV3 YMCentre.Toy2D

namespace R35.Triangle

local notation "G" => SUN 2
local notation "H" => sunHaar 2
local notation "A" => (G × G)
local notation "B" => (G × G × G)
local notation "mA" => (Measure.prod H H)
local notation "mB" => (Measure.prod H mA)

theorem continuous_J (β : ℝ) (k : ℕ) : Continuous (J β k) := by
  unfold J
  apply continuous_H
  exact ((continuous_phi β k).comp continuous_snd).mul
    ((continuous_phi β k).comp (continuous_fst.inv.mul continuous_snd))

theorem continuous_wingFactor (β : ℝ) (i : Bool) : Continuous (wingFactor β i) := by
  unfold wingFactor
  apply continuous_H
  exact ((continuous_wing β i).comp continuous_snd).mul
    ((continuous_wing β i).comp (continuous_snd.mul continuous_fst.inv))

private theorem integrate_sample (β : ℝ) (k : ℕ) (i o : Bool) (b : B) :
    (∫ a, sample β k i o a b ∂mA) = projected β k i o b.1 b.2.1 b.2.2 := by
  have hc : Continuous (fun a => sample β k i o a b) := by
    unfold sample
    exact continuous_sample β (continuous_phi β k) i o continuous_fst continuous_snd
      continuous_const continuous_const continuous_const
  exact pair_int (fun a => sample β k i o a b) hc

/-- The four graph integrals are energies of the same projected Wilson modes. -/
theorem graph_eq_energy (β : ℝ) (k : ℕ) (i o : Bool) :
    graph β k i o = energy (projected β k i o) := by
  have hg : Continuous (fun p : A => K β p.1 * K β p.2 * J β k (p.1 * p.2⁻¹) *
      wingFactor β i p.2 * wingFactor β o p.1) :=
    ((((continuous_K β).comp continuous_fst).mul ((continuous_K β).comp continuous_snd)).mul
      ((continuous_J β k).comp (continuous_fst.mul continuous_snd.inv)) |>.mul
      ((continuous_wingFactor β i).comp continuous_snd)).mul
      ((continuous_wingFactor β o).comp continuous_fst)
  have hp : Continuous (fun b : B => projected β k i o b.1 b.2.1 b.2.2 ^ 2) :=
    (continuous_projected β k i o).pow 2
  have he := shifted_gram (sample β k i o) (sample_cont β k i o)
  simp_rw [integrate_sample, contract_vertices] at he
  rw [pair_int _ hg, triple_int _ hp] at he
  exact he.symm

theorem raw_energy (β : ℝ) (k : ℕ) :
    raw β k = ⟨energy (F β k), energy (projected β k false false),
      energy (projected β k true false), energy (projected β k false true)⟩ := by
  simp only [raw, F, graph_eq_energy]

/-- The spin-zero identity follows on SU(2) probability Haar without any
finite subgroup quadrature assumption. -/
theorem e34_j0 {β : ℝ} (hβ : 0 < β) : (raw β 0).e34 = 1 := by
  simp [raw_energy, energy, projected_zero hβ]

end R35.Triangle
