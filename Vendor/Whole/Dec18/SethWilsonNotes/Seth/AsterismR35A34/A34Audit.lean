import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.HaarPythagoras
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.PolyGraph
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.KernelSpace
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleKernel
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.KernelAction
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleFubini
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleBlocks
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleProjection
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleGraph
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.KernelBlocks
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleCorner
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TrianglePythagoras
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleBound
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleCharacter
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.KernelContinuous
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.KernelSplit
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleDivergence
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleVacuum
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleSum
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleSeries
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleSchur
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleReproduce
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleDual
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleContraction
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.KernelResidual
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleOperator
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleOffBound
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleGramCS
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleGram
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleEnergy
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleVariance
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleTransfer
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleLift
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleBessel
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleSpectrum
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleRoot
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleCornerInput
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleDualBound
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleBridge
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleScalarCS
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleResidual
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleFourth
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleLow
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.TriangleEndpoint

set_option autoImplicit false
-- PORT: his lakefile sets this option for every module; this library does not.
set_option maxSynthPendingDepth 3

open MeasureTheory StatementsV3 YMCentre.Toy2D YMIRBasin.ConcreteLink
open R35.HaarKernel (pack unpack offSq offL transfer)

namespace R35.Triangle

local notation "G" => SUN 2
local notation "H" => sunHaar 2

variable {β p s : ℝ}

-- Freeze the chord orientation, the single-copy weights and all four doubled readings.
example (β : ℝ) (k : ℕ) (W I O : G) :
    (∫ x, ∫ y, ∫ u, ∫ v,
      D β x * D β y * phi β k (x * W * y⁻¹) *
        (D β u * D β (u * I * y⁻¹)) * (D β v * D β (v * O * x⁻¹)) ∂H ∂H ∂H ∂H) =
      F β k W I O := rooted_coeff β (phi β k) W I O

example (β : ℝ) (k : ℕ) (i o : Bool) :
    graph β k i o =
      ∫ x, ∫ y, ∫ u, ∫ v,
        K β x * K β y * J β k (x * y⁻¹) *
          (wing β i u * wing β i (u * y⁻¹)) *
          (wing β o v * wing β o (v * x⁻¹)) ∂H ∂H ∂H ∂H := rooted_graph β k i o

example (β : ℝ) (k : ℕ) (z : G) :
    J β k z = ((k : ℝ) + 1) * cHat β k ^ 2 * chiK k z := J_eq β k z

example (hβ : 0 < β) (z : G) :
    HasSum (fun k => J β k z) (K β z) := K_hasSum hβ z

example (β : ℝ) (k : ℕ) (W I O : G) :
    (∫ t, F β k W t O ∂H) = projected β k false true W I O := erase_in β k true W I O

example (β : ℝ) (k : ℕ) (W I O : G) :
    (∫ t, F β k W I t ∂H) = projected β k true false W I O := erase_out β k true W I O

example (β : ℝ) (k : ℕ) :
    raw β k = ⟨energy (F β k), energy (projected β k false false),
      energy (projected β k true false), energy (projected β k false true)⟩ := raw_energy β k

example (hβ : 0 < β) : (raw β 0).e34 = 1 := e34_j0 hβ

example (hβ : 0 < β) (k : ℕ) :
    raw β k = (mass β k).readings (if k = 0 then 1 else 0) := raw_eq hβ k

-- Check the signed subtraction before the clamp and both choices of large-spin weight.
example (hβ : 0 < β) (p : ℝ) :
    let g := readings β p
    g.q0 = ⟨0, legVariance β, legVariance β, legVariance β ^ 2⟩ ∧
      0 < g.q0.off := q0_strict hβ p

example (hβ : 0 < β) (p : ℝ) :
    HasSum (fun n : ℕ => polyWeight (sGross p) (n+1) * (mass β (n+1)).off)
      ((readings β p).qg.off - (readings β p).q0.off) := signed_off hβ p

example (hβ : 0 < β) (p : ℝ) :
    let g := readings β p
    HasSum (fun n => polyTailWeight n * (mass β (n+3)).off)
      (g.qg.off - g.q0.off - Real.exp (3 / 2 * sGross p) * g.q12.off -
        Real.exp (4 * sGross p) * g.q2.off) := off_series hβ p

example (hβ : 0 < β) (p : ℝ) :
    (readings β p).remOff p =
      lp1c p (sGross p) 0 (mass β 1).off (mass β 2).off
        (∑' n : ℕ, polyWeight (sGross p) (n+1) * (mass β (n+1)).off) := remOff_eq hβ p

example (hβ : 0 < β) (s : ℝ) (i o : Bool) :
    Summable (fun k => polyWeight s k * graph β k i o) := graph_summable hβ s i o

example (hβ : 0 < β) (hs : 0 < s) (i o : Bool) :
    ¬ Summable (fun k => grossWeight s k * graph β k i o) := graph_gross_diverges hβ hs i o

example (hβ : 0 < β) (hp : p = 3 ∨ p = 4) (i o : Bool) :
    ¬ Summable (fun k => grossWeight (sGross p) k * graph β k i o) :=
  graph_gross_at_experiment hβ hp i o

-- Check the low moments directly on the same three-variable field.
example (β : ℝ) :
    (∫ W, (∫ I, ∫ O, (F β 1 W I O - projected β 1 false false W I O)^2 ∂H ∂H)^2 ∂H) ≤
      2 * (mass β 1).off^2 := off_fourth_half β

example (β : ℝ) :
    (∫ W, (∫ I, ∫ O, (F β 2 W I O - projected β 2 false false W I O)^2 ∂H ∂H)^2 ∂H) ≤
      11 / 3 * (mass β 2).off^2 := off_fourth_one β

example (β : ℝ) (k : ℕ) (W : G) :
    (∫ I, ∫ O, (F β k W I O - projected β k false false W I O)^2 ∂H ∂H) ≤
      ((k : ℝ)+1)^2 * (mass β k).off := off_bound β k W

-- Test the action, convergence, block energies and unconditional norm bound.
example (β : ℝ) (W : G) (f : HaarKernel.L) :
    ∀ᵐ I ∂H, unpack (T β W (pack f)) I = ∫ O, (full β W I O - 1) * f O ∂H :=
  T_apply β W f

example (hβ : 0 < β) :
    HasSum (fun n => kernelToOperators (modeKernels β (n+1)))
      (kernelToOperators (allKernels β - modeKernels β 0)) := positive_operators hβ

example (hβ : 0 < β) (W : G) :
    HasSum (fun n => offVector β (n+1) W) (offL (kernel β W - modeKernel β 0 W)) :=
  offVector_hasSum hβ W

example (β : ℝ) (k : ℕ) :
    (∫ W, offSq (modeKernel β k W) ∂H) = (mass β k).off := mode_off_energy β k

example (hβ : 0 < β) (p : ℝ) (W : G) :
    OperatorSplit (T β W) (corner β W)
      (Real.sqrt (readings β p).q0.b) (Real.sqrt (readings β p).q0.c)
      (Real.sqrt (readings β p).q0.d) (remainder β W) := graph_split hβ p W

example (hβ : 0 < β) (hp : p = 3 ∨ p = 4) :
    Integrable (fun W => ‖T β W‖ ^ p) H ∧
    moment H p (fun W => ‖T β W‖) ≤
      (readings β p).mainLp p + (readings β p).remOff p := operator_le hβ hp

example {L : ℕ} [NeZero L] {μ ν : Fin 4}
    (hL : 2 ≤ L) (hβ : 0 < β) (hp : p = 3 ∨ p = 4)
    (x : LatticeSite L) (hμν : μ ≠ ν) :
    Integrable (fun U => ‖T β (plaquetteHolonomy U x μ ν)‖ ^ p *
      Real.exp (-wilsonAction 2 L β U)) (latticeHaar 2 L) ∧
    wilsonExpectation 2 L β (fun U => ‖T β (plaquetteHolonomy U x μ ν)‖ ^ p) ≤
      Real.exp (6 * β) / Zβ (6 * β) *
        ((readings β p).mainLp p + (readings β p).remOff p) ^ p :=
  wilson_operator_le hL hβ hp x hμν

end R35.Triangle

-- Named source declarations
#print axioms R35.Triangle.one_variable
#print axioms R35.Triangle.out_split
#print axioms R35.Triangle.in_split
#print axioms R35.Triangle.integrate_split
#print axioms R35.Triangle.readingsOf
#print axioms R35.Triangle.poly_nonneg
#print axioms R35.Triangle.gross_cells
#print axioms R35.Triangle.remove_low
#print axioms R35.HaarKernel.G
#print axioms R35.HaarKernel.H
#print axioms R35.HaarKernel.L
#print axioms R35.HaarKernel.K
#print axioms R35.HaarKernel.embed
#print axioms R35.HaarKernel.embed_inner
#print axioms R35.HaarKernel.embed_sq
#print axioms R35.HaarKernel.unit
#print axioms R35.HaarKernel.mean
#print axioms R35.HaarKernel.lift
#print axioms R35.HaarKernel.mean_eq
#print axioms R35.HaarKernel.mean_embed
#print axioms R35.HaarKernel.mean_unit
#print axioms R35.HaarKernel.norm_unit
#print axioms R35.HaarKernel.norm_lift
#print axioms R35.HaarKernel.mean_lift
#print axioms R35.HaarKernel.Z
#print axioms R35.HaarKernel.SumL
#print axioms R35.HaarKernel.inc
#print axioms R35.HaarKernel.center
#print axioms R35.HaarKernel.inc_center
#print axioms R35.HaarKernel.mean_inc
#print axioms R35.HaarKernel.pythagoras
#print axioms R35.HaarKernel.mean_le
#print axioms R35.HaarKernel.center_le
#print axioms R35.HaarKernel.pack
#print axioms R35.HaarKernel.unpack
#print axioms R35.HaarKernel.unpack_pack
#print axioms R35.HaarKernel.pack_unpack
#print axioms R35.HaarKernel.norm_pack
#print axioms R35.Triangle.D
#print axioms R35.Triangle.K
#print axioms R35.Triangle.phi
#print axioms R35.Triangle.wing
#print axioms R35.Triangle.coeff
#print axioms R35.Triangle.projected
#print axioms R35.Triangle.F
#print axioms R35.Triangle.full
#print axioms R35.Triangle.energy
#print axioms R35.Triangle.normalized_D
#print axioms R35.Triangle.continuous_D
#print axioms R35.Triangle.continuous_phi
#print axioms R35.Triangle.continuous_H
#print axioms R35.Triangle.swap_H
#print axioms R35.Triangle.continuous_K
#print axioms R35.Triangle.continuous_wing
#print axioms R35.Triangle.continuous_sample
#print axioms R35.Triangle.continuous_coeff
#print axioms R35.Triangle.continuous_projected
#print axioms R35.Triangle.continuous_F
#print axioms R35.Triangle.continuous_full
#print axioms R35.HaarKernel.hsSq
#print axioms R35.HaarKernel.hsSq_nonneg
#print axioms R35.HaarKernel.image
#print axioms R35.HaarKernel.image_eq
#print axioms R35.HaarKernel.action
#print axioms R35.HaarKernel.action_ae
#print axioms R35.HaarKernel.action_bound
#print axioms R35.HaarKernel.action_sub
#print axioms R35.HaarKernel.eraseI
#print axioms R35.HaarKernel.eraseO
#print axioms R35.HaarKernel.eraseI_apply
#print axioms R35.HaarKernel.eraseO_apply
#print axioms R35.HaarKernel.action_eraseI
#print axioms R35.HaarKernel.action_eraseO
#print axioms R35.Triangle.pair_int
#print axioms R35.Triangle.triple_int
#print axioms R35.Triangle.shifted_gram
#print axioms R35.Triangle.bCell
#print axioms R35.Triangle.cCell
#print axioms R35.Triangle.dCell
#print axioms R35.Triangle.mass
#print axioms R35.Triangle.projected_zero_const
#print axioms R35.Triangle.energy_nn
#print axioms R35.Triangle.mass_nonneg
#print axioms R35.Triangle.mass_zero
#print axioms R35.Triangle.continuous_bCell
#print axioms R35.Triangle.continuous_cCell
#print axioms R35.Triangle.continuous_dCell
#print axioms R35.Triangle.energy_at_one
#print axioms R35.Triangle.b_zero_energy
#print axioms R35.Triangle.c_zero_energy
#print axioms R35.Triangle.d_zero_energy
#print axioms R35.Triangle.normalized_K
#print axioms R35.Triangle.erase_in
#print axioms R35.Triangle.erase_out
#print axioms R35.Triangle.projected_zero
#print axioms R35.Triangle.F_zero_mean
#print axioms R35.Triangle.J
#print axioms R35.Triangle.wingFactor
#print axioms R35.Triangle.wingFactor_true
#print axioms R35.Triangle.wingFactor_false
#print axioms R35.Triangle.graph
#print axioms R35.Triangle.raw
#print axioms R35.Triangle.K_inv
#print axioms R35.Triangle.J_inv
#print axioms R35.Triangle.chi_mul_comm
#print axioms R35.Triangle.phi_mul_comm
#print axioms R35.HaarKernel.ka
#print axioms R35.HaarKernel.kb
#print axioms R35.HaarKernel.kc
#print axioms R35.HaarKernel.kd
#print axioms R35.HaarKernel.A
#print axioms R35.HaarKernel.B
#print axioms R35.HaarKernel.C
#print axioms R35.HaarKernel.D
#print axioms R35.HaarKernel.transfer
#print axioms R35.HaarKernel.intertwine
#print axioms R35.HaarKernel.transfer_eq
#print axioms R35.HaarKernel.ka_apply
#print axioms R35.HaarKernel.hsSq_ka
#print axioms R35.HaarKernel.center_lift
#print axioms R35.HaarKernel.ka_action
#print axioms R35.HaarKernel.kb_action
#print axioms R35.HaarKernel.kc_action
#print axioms R35.HaarKernel.kd_action
#print axioms R35.HaarKernel.A_le
#print axioms R35.HaarKernel.B_le
#print axioms R35.HaarKernel.C_le
#print axioms R35.HaarKernel.D_le
#print axioms R35.Triangle.D_eigen
#print axioms R35.Triangle.cornerMode
#print axioms R35.Triangle.projected_corner
#print axioms R35.Triangle.corner_energy
#print axioms R35.Triangle.corner_mass
#print axioms R35.Triangle.b_pythagoras
#print axioms R35.Triangle.c_pythagoras
#print axioms R35.Triangle.d_pythagoras
#print axioms R35.Triangle.off_pythagoras
#print axioms R35.Triangle.peak
#print axioms R35.Triangle.C
#print axioms R35.Triangle.C_nonneg
#print axioms R35.Triangle.D_bound
#print axioms R35.Triangle.wing_bound
#print axioms R35.Triangle.sample_bound
#print axioms R35.Triangle.coeff_bound
#print axioms R35.Triangle.chi_corr
#print axioms R35.Triangle.J_eq
#print axioms R35.Triangle.J_mul_comm
#print axioms R35.Triangle.K_hasSum
#print axioms R35.HaarKernel.Op
#print axioms R35.HaarKernel.hs_le
#print axioms R35.HaarKernel.norm_transfer_le
#print axioms R35.HaarKernel.action_add
#print axioms R35.HaarKernel.action_smul
#print axioms R35.HaarKernel.transferL
#print axioms R35.HaarKernel.rows
#print axioms R35.HaarKernel.avg
#print axioms R35.HaarKernel.avg_eq
#print axioms R35.HaarKernel.eraseBoth
#print axioms R35.HaarKernel.eraseBoth_eq
#print axioms R35.HaarKernel.offSq
#print axioms R35.HaarKernel.offSq_nonneg
#print axioms R35.HaarKernel.off_le
#print axioms R35.HaarKernel.action_one
#print axioms R35.HaarKernel.operator_split
#print axioms R35.Triangle.corner_gross_diverges
#print axioms R35.Triangle.K_eigen
#print axioms R35.Triangle.leg
#print axioms R35.Triangle.continuous_leg
#print axioms R35.Triangle.leg_character
#print axioms R35.Triangle.legVariance
#print axioms R35.Triangle.legVariance_pos
#print axioms R35.Triangle.projected_vacuum
#print axioms R35.Triangle.vacuum_cells
#print axioms R35.Triangle.zero_off_pos
#print axioms R35.Triangle.projected_energy_bound
#print axioms R35.Triangle.projected_summable
#print axioms R35.Triangle.majorant
#print axioms R35.Triangle.majorant_summable
#print axioms R35.Triangle.projected_le_majorant
#print axioms R35.Triangle.coeff_hasSum
#print axioms R35.Triangle.full_hasSum
#print axioms R35.Triangle.schur_diag
#print axioms R35.Triangle.schur_off
#print axioms R35.Triangle.projected_repro
#print axioms R35.Triangle.offField
#print axioms R35.Triangle.continuous_offField
#print axioms R35.Triangle.continuous_off_at
#print axioms R35.Triangle.off_repro
#print axioms R35.Triangle.B
#print axioms R35.Triangle.gram
#print axioms R35.Triangle.sample
#print axioms R35.Triangle.sample_cont
#print axioms R35.Triangle.contract_labels
#print axioms R35.Triangle.contract_vertices
#print axioms R35.HaarKernel.offSq_eq
#print axioms R35.HaarKernel.LPair
#print axioms R35.HaarKernel.pairEmbed
#print axioms R35.HaarKernel.pairEmbed_sq
#print axioms R35.HaarKernel.offL
#print axioms R35.HaarKernel.offL_sq
#print axioms R35.HaarKernel.offL_norm
#print axioms R35.Triangle.kernel
#print axioms R35.Triangle.modeKernel
#print axioms R35.Triangle.T
#print axioms R35.Triangle.corner
#print axioms R35.Triangle.remainder
#print axioms R35.Triangle.T_apply
#print axioms R35.Triangle.mode_I
#print axioms R35.Triangle.mode_O
#print axioms R35.Triangle.mode_a
#print axioms R35.Triangle.mode_b
#print axioms R35.Triangle.mode_c
#print axioms R35.Triangle.mode_d
#print axioms R35.Triangle.mode_off_energy
#print axioms R35.Triangle.T_split
#print axioms R35.Triangle.scalar_cs
#print axioms R35.Triangle.off_eval
#print axioms R35.Triangle.offVariance
#print axioms R35.Triangle.continuous_offVariance
#print axioms R35.Triangle.offVariance_sum
#print axioms R35.Triangle.continuous_off_sq
#print axioms R35.Triangle.off_bound
#print axioms R35.Triangle.continuous_gram
#print axioms R35.Triangle.gram_sq
#print axioms R35.Triangle.gram_B
#print axioms R35.Triangle.continuous_B
#print axioms R35.Triangle.gram_integral
#print axioms R35.Triangle.B_square
#print axioms R35.Triangle.continuous_J
#print axioms R35.Triangle.continuous_wingFactor
#print axioms R35.Triangle.graph_eq_energy
#print axioms R35.Triangle.raw_energy
#print axioms R35.Triangle.e34_j0
#print axioms R35.Triangle.fourth_variance
#print axioms R35.Triangle.allKernels
#print axioms R35.Triangle.modeKernels
#print axioms R35.Triangle.kernelToOperators
#print axioms R35.Triangle.continuous_T
#print axioms R35.Triangle.continuous_norm_T
#print axioms R35.Triangle.allKernels_hasSum
#print axioms R35.Triangle.positive_kernels
#print axioms R35.Triangle.positive_operators
#print axioms R35.Triangle.positive_kernels_at
#print axioms R35.Triangle.positive_operators_at
#print axioms R35.Triangle.avg_mode
#print axioms R35.Triangle.positive_corner
#print axioms R35.Triangle.fourth_lift
#print axioms R35.Triangle.schurPart
#print axioms R35.Triangle.corrEnergy
#print axioms R35.Triangle.schurPart_cont
#print axioms R35.Triangle.schurPart_inner
#print axioms R35.Triangle.schur_bessel
#print axioms R35.Triangle.readings
#print axioms R35.Triangle.raw_eq
#print axioms R35.Triangle.q0_eq
#print axioms R35.Triangle.q12_eq
#print axioms R35.Triangle.q2_eq
#print axioms R35.Triangle.graph_summable
#print axioms R35.Triangle.weighted_series
#print axioms R35.Triangle.cell_series
#print axioms R35.Triangle.full_off_series
#print axioms R35.Triangle.signed_off
#print axioms R35.Triangle.corner_series
#print axioms R35.Triangle.off_series
#print axioms R35.Triangle.off_clamp
#print axioms R35.Triangle.remOff_eq
#print axioms R35.Triangle.q0_strict
#print axioms R35.Triangle.graph_gross_diverges
#print axioms R35.Triangle.graph_gross_at_experiment
#print axioms R35.Triangle.integrate_wing
#print axioms R35.Triangle.rooted_coeff
#print axioms R35.Triangle.rooted_graph
#print axioms R35.Triangle.polyConstantTail
#print axioms R35.Triangle.continuous_corner
#print axioms R35.Triangle.corner_dom
#print axioms R35.Triangle.cornerSupply
#print axioms R35.Triangle.centered_corr_bound
#print axioms R35.Triangle.B_bound
#print axioms R35.Triangle.graph_split
#print axioms R35.Triangle.graphCorner
#print axioms R35.Triangle.graph_operator_le
#print axioms R35.Triangle.scalar_fourth
#print axioms R35.Triangle.offVector
#print axioms R35.Triangle.offVector_sq
#print axioms R35.Triangle.offVector_energy
#print axioms R35.Triangle.offVector_continuous
#print axioms R35.Triangle.continuous_remainder
#print axioms R35.Triangle.offVector_hasSum
#print axioms R35.Triangle.modeSquare
#print axioms R35.Triangle.offVector_even
#print axioms R35.Triangle.residual_bound
#print axioms R35.Triangle.off_fourth
#print axioms R35.Triangle.off_fourth_half
#print axioms R35.Triangle.off_fourth_one
#print axioms R35.Triangle.offSupply
#print axioms R35.Triangle.operator_le
#print axioms R35.Triangle.wilson_operator_le
