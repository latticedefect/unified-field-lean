import Mathlib
import Vendor.Whole.Dec31.ThesisCh4.FrameworkJoins
import Vendor.Whole.Dec31.ThesisCh5.VacuumPrime
import Vendor.Whole.Dec14.Exchange167.Exchange167
import Vendor.Nov01.MassFormula
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Tom's chapter-5 Lean, under his names, grounded in the tree

From `intake/raw/thesis_lean_framework/Framework` (= `new-physics@df9e46f0c:thesis_final/lean/Framework`), where these are
closed by `native_decide` or `by sage`; here by the kernel, and wherever the tree has the object, equal to it:

* **`Brandt/GenusFormula`.** His `genusX0` is the residue-class formula he read off Sage ("derived from Sage, not from first
  principles"). Here it is the Riemann–Hurwitz genus of the FLT port at every level he uses: `genusX0 p = genusFormula p`
  for `p = 163, 167, 173, 181, 197, 263, 349` (`genusX0_is_riemann_hurwitz`), so his `genus_*` are theorems about `X₀(p)`, and
  by `CuspForm.finrank_gamma0_weight_two_eq_genusFormula` about the cusp forms.
* **`Brandt/Ch5/Theorem16L`.** `c1_*`, `c2_*`, `c5_*`, `c6_*`, `theorem_16L_conditions`, with C2 the class numbers (Gross's
  `hurwitz12`, not the bare constant `11 = β₀` of his file), C5 the genus (not `(p + 1)/12`), C6 the tree's `NB₆`.
* **`Brandt/EichlerDeuringFormula`.** `eichlerDeuringEpsilon`, `supersingularCount`, `hss_*`; `hss_167` is the dimension of
  the tree's good certificate (`H_167_cert`) and the Eichler mass `Σ 1/|Aut| = 166/24` (`MassFormula.eichler167_vendored`);
  his `brandtWeight` is the tree's `Exchange167.w` (`brandt_weights_grounded`).
* **`Brandt/DiracResonance`.** `chiralCount`; at 167 it is twice the number of enhanced cells of the tree's network.
* **`Brandt/Ch5/CP3Spectrum`**, **`Brandt/Ch5/HamiltonianGap`**, **`OrbitPolynomials/OrbitAPolynomial`**,
  **`Brandt/VelocitySpectrum`** (the standard parts), **`Brandt/LeptonPhiDepth`**, **`Substrate/E8DecompositionF4G2`**,
  **`YangMills/MassGapPositivityInteger`**: his statements as he wrote them.
-/

namespace RH.Thesis.Framework.Brandt

open RH.Thesis.Framework.Constants
open ModularCurve

/-! ## `EichlerDeuringFormula` -/

def eichlerDeuringEpsilon (p : ℕ) : ℕ :=
  match p % 12 with
  | 1 => 0
  | 5 => 1
  | 7 => 1
  | 11 => 2
  | _ => 0

def supersingularCount (p : ℕ) : ℕ := p / 12 + eichlerDeuringEpsilon p

theorem p167_mod12 : 167 % 12 = 11 := by decide
theorem hss_167 : supersingularCount 167 = 15 := by decide
theorem p197_mod12 : 197 % 12 = 5 := by decide
theorem hss_197 : supersingularCount 197 = 17 := by decide
theorem p263_mod12 : 263 % 12 = 11 := by decide
theorem hss_263 : supersingularCount 263 = 23 := by decide
theorem p349_mod12 : 349 % 12 = 1 := by decide
theorem hss_349 : supersingularCount 349 = 29 := by decide
theorem vacuum_muon_mod12_match : 167 % 12 = 263 % 12 := by decide
theorem both_doubly_supersingular : eichlerDeuringEpsilon 167 = 2 ∧ eichlerDeuringEpsilon 263 = 2 := by decide

/-- **`hss_167` grounded**: `supersingularCount 167` is the dimension of the tree's good Brandt certificate at 167, whose
classes carry Eichler's mass `Σ 1/|Aut| = (167 − 1)/24`. -/
theorem hss_167_grounded :
    supersingularCount 167 = H_167 ∧ (∃ c : RH.FillM8.BrandtCert (supersingularCount 167), c.Good 167) ∧
    ∑ i, (1 : ℚ) / (RH.Thesis.PackingMass.aut167 i : ℚ) = ((167 : ℚ) - 1) / 24 := by
  refine ⟨by decide, ?_, RH.Thesis.PackingMass.eichler167_vendored⟩
  rw [show supersingularCount 167 = H_167 by decide]; exact H_167_cert

def brandtWeight (autOrder : ℕ) : ℕ := autOrder / 2

theorem j0_weight : brandtWeight 6 = 3 := by decide
theorem j1728_weight : brandtWeight 4 = 2 := by decide
theorem generic_weight : brandtWeight 2 = 1 := by decide
theorem weight_decomposition : (1 : ℕ) + 1 + 13 = 15 := by decide
theorem brandt_mass_167 : (12 / 3 : ℕ) + 12 / 2 + 13 * (12 / 1) = 167 - 1 := by decide

/-- **His weights are the tree's**: `Exchange167.w` is `brandtWeight` of `|Aut|` = 4 at class 0 (`j = 1728`), 6 at class 11
(`j = 0`), 2 elsewhere. -/
theorem brandt_weights_grounded :
    RH.Exchange167.w 0 = (brandtWeight 4 : ℤ) ∧ RH.Exchange167.w 11 = (brandtWeight 6 : ℤ) ∧
    ∀ i : Fin 15, i ≠ 0 → i ≠ 11 → RH.Exchange167.w i = (brandtWeight 2 : ℤ) := by
  have h := RH.Exchange167.w_census
  refine ⟨by rw [h.1]; decide, by rw [h.2.1]; decide, ?_⟩
  intro i h0 h11
  have : ∀ i : Fin 15, i ≠ 0 → i ≠ 11 → RH.Exchange167.w i = 1 := by decide
  rw [this i h0 h11]; decide

/-! ## `GenusFormula` -/

def genusX0 (p : ℕ) : ℕ :=
  match p % 12 with
  | 1 => (p - 1) / 12 - 1
  | 5 => (p - 1) / 12
  | 7 => (p - 1) / 12
  | 11 => (p + 1) / 12
  | _ => 0

theorem genus_167 : genusX0 167 = 14 := by decide
theorem genus_197 : genusX0 197 = 16 := by decide
theorem genus_263 : genusX0 263 = 22 := by decide
theorem genus_349 : genusX0 349 = 28 := by decide
theorem genus_163 : genusX0 163 = 13 := by decide
theorem genus_eq_twice_b : (14 : ℕ) = 2 * b := by decide
theorem genus_167_eq_dimG2 : genusX0 167 = dim_G2 := by decide

open RH.ThesisCh5.VacuumPrime (psi_prime nu_card) in
/-- **His residue-class genus is the Riemann–Hurwitz genus of `X₀(p)`** at every level of the chapter. -/
theorem genusX0_is_riemann_hurwitz :
    (genusX0 163 : ℚ) = genusFormula 163 ∧ (genusX0 167 : ℚ) = genusFormula 167 ∧
    (genusX0 173 : ℚ) = genusFormula 173 ∧ (genusX0 181 : ℚ) = genusFormula 181 ∧
    (genusX0 197 : ℚ) = genusFormula 197 ∧ (genusX0 263 : ℚ) = genusFormula 263 ∧
    (genusX0 349 : ℚ) = genusFormula 349 := by
  have g197 : genusFormula 197 = 16 := by
    have h2 : nuTwo 197 = 2 := by rw [nuTwo, nu_card]; decide
    have h3 : nuThree 197 = 0 := by rw [nuThree, nu_card]; decide
    rw [genusFormula, psi_prime (by norm_num), h2, h3, cuspCount_prime (by norm_num)]; norm_num
  have g263 : genusFormula 263 = 22 := by
    have h2 : nuTwo 263 = 0 := by rw [nuTwo, nu_card]; decide
    have h3 : nuThree 263 = 0 := by rw [nuThree, nu_card]; decide
    rw [genusFormula, psi_prime (by norm_num), h2, h3, cuspCount_prime (by norm_num)]; norm_num
  have g349 : genusFormula 349 = 28 := by
    have h2 : nuTwo 349 = 2 := by rw [nuTwo, nu_card]; decide
    have h3 : nuThree 349 = 2 := by rw [nuThree, nu_card]; decide
    rw [genusFormula, psi_prime (by norm_num), h2, h3, cuspCount_prime (by norm_num)]; norm_num
  rw [RH.ThesisCh5.VacuumPrime.genus_163, RH.ThesisCh5.VacuumPrime.genus_167,
    RH.ThesisCh5.VacuumPrime.genus_shortlist.1, RH.ThesisCh5.VacuumPrime.genus_shortlist.2, g197, g263, g349]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [genusX0]

end RH.Thesis.Framework.Brandt

namespace RH.Thesis.Framework.Brandt.Ch5

open RH.Thesis.Framework.Constants
open ModularCurve Matrix

/-! ## `Ch5/Theorem16L` -/

theorem c1_crystallographic : 167 % 12 = 11 := by decide
theorem c1_j0 : 167 % 3 = 2 := by decide
theorem c1_j1728 : 167 % 4 = 3 := by decide
theorem c1_163_fails : 163 % 12 = 7 := by decide
/-- C2 as class numbers (`12H(167) = 12·11`), not the constant `11 = β₀`. -/
theorem c2_class_number : RH.Gross23.hurwitz12 167 = 12 * β₀ := RH.ThesisCh4.Cascade.class_numbers.1
theorem c2_163_fails : RH.Gross23.hurwitz12 163 ≠ 12 * β₀ := by decide +kernel
/-- C5 as the genus of `X₀(p)`. -/
theorem c5_genus : genusFormula 167 = dim_G2 := by rw [RH.ThesisCh5.VacuumPrime.genus_167]; norm_num
theorem c5_163_fails : genusFormula 163 ≠ dim_G2 := by rw [RH.ThesisCh5.VacuumPrime.genus_163]; norm_num
theorem c6_cavity_lock : NB₆ = (Z_A : ℤ) ^ 2 := NB₆_eq_Z_A_sq
theorem c6_alpha_backbone : NB₆ - (b : ℤ) = 137 := cavity_backbone
theorem genus14_primes_H : H_167 = 1 + dim_G2 := by decide
theorem g2_split_rank : (2 : ℕ) + 12 = dim_G2 := by decide

/-- **`theorem_16L_conditions`**, his conjunction, with the grounded C2 and C5. -/
theorem theorem_16L_conditions :
    (167 % 12 = 11 ∧ 163 % 12 = 7) ∧ (RH.Gross23.hurwitz12 167 = 12 * β₀ ∧ RH.Gross23.hurwitz12 163 ≠ 12 * β₀) ∧
    (genusFormula 167 = dim_G2 ∧ genusFormula 163 ≠ dim_G2) ∧ NB₆ = (Z_A : ℤ) ^ 2 :=
  ⟨⟨c1_crystallographic, c1_163_fails⟩, ⟨c2_class_number, c2_163_fails⟩, ⟨c5_genus, c5_163_fails⟩, c6_cavity_lock⟩

/-! ## `Ch5/CP3Spectrum` -/

/-- `dim_k = (k+1)²(k+2)²(2k+3)/12`, the SU(4) irreducible `(k, 0, k)`. -/
def cp3Mult (k : ℕ) : ℕ := (k + 1) ^ 2 * (k + 2) ^ 2 * (2 * k + 3) / 12

/-- Griffiths: `h^{n−q,q}_prim` of a cubic `n`-fold is `C(n + 2, 3(q + 1) − (n + 2))`, the coefficient of the Jacobian ring's
Hilbert series `(1 + t)^{n+2}`. -/
def cubicHodgePrim (n q : ℕ) : ℕ := Nat.choose (n + 2) ((q + 1) * 3 - (n + 2))

theorem dim0 : cp3Mult 0 = 1 := by decide
theorem dim1 : cp3Mult 1 = 15 := by decide
theorem dim2 : cp3Mult 2 = 84 := by decide
theorem dim3 : cp3Mult 3 = 300 := by decide
theorem dim1_eq_H167 : cp3Mult 1 = H_167 := by decide
theorem dim2_eq_ZA_mul_b : cp3Mult 2 = Z_A * b := by decide
theorem su4_adjoint : 4 ^ 2 - 1 = H_167 := by decide
theorem branch_15_eq_1_plus_14 : H_167 = 1 + dim_G2 := by decide
theorem cuspidal_su3 : dim_G2 = 8 + 3 + 3 := by decide
theorem hodge_43 : cubicHodgePrim 7 3 = 84 := by decide
theorem hodge_52 : cubicHodgePrim 7 2 = 1 := by decide
theorem hodge_matches_cp3 : cubicHodgePrim 7 3 = cp3Mult 2 := by decide
theorem hodge_cubic_fourfold : cubicHodgePrim 4 2 = 20 := by decide

/-! ## `Ch5/HamiltonianGap` -/

def H167 : Matrix (Fin 15) (Fin 15) ℤ := 3 • (1 : Matrix (Fin 15) (Fin 15) ℤ) - RH.Thesis.Framework.Brandt.B167

theorem photon_zero_energy : H167 *ᵥ (fun _ => (1 : ℤ)) = (fun _ => (0 : ℤ)) := by
  unfold H167; decide +kernel

theorem gap_positive (q : ℕ) (hq : q ≥ 2) : (q + 1) ^ 2 > 4 * q := by nlinarith

theorem gap_at_framework_primes :
    (2 + 1) ^ 2 > 4 * 2 ∧ (3 + 1) ^ 2 > 4 * 3 ∧ (5 + 1) ^ 2 > 4 * 5 ∧ (7 + 1) ^ 2 > 4 * 7 ∧
    (11 + 1) ^ 2 > 4 * 11 ∧ (13 + 1) ^ 2 > 4 * 13 := by decide

theorem cuspidal_count : H_167 - 1 = dim_G2 := by decide
theorem ihara_pole_count : 2 * dim_G2 = 28 := by decide
theorem ihara_poles_eq_dimSO8 : 2 * dim_G2 = 4 * b := by decide
theorem alpha_inv_backbone : NB₆ - (b : ℤ) = 137 := cavity_backbone

end RH.Thesis.Framework.Brandt.Ch5

namespace RH.Thesis.Framework.Brandt.DiracResonance

def chiralCount (pMod12 : ℕ) : ℕ :=
  if pMod12 = 1 then 0 else if pMod12 = 5 then 2 else if pMod12 = 7 then 2 else if pMod12 = 11 then 4 else 0

theorem chiral_at_one : chiralCount 1 = 0 := by decide
theorem chiral_at_five : chiralCount 5 = 2 := by decide
theorem chiral_at_seven : chiralCount 7 = 2 := by decide
theorem chiral_at_eleven : chiralCount 11 = 4 := by decide
theorem color_quartet_residues_mod_12 : 167 % 12 = 11 ∧ 197 % 12 = 5 ∧ 263 % 12 = 11 ∧ 349 % 12 = 1 := by decide
theorem dirac_resonance_unique :
    chiralCount 1 ≠ 4 ∧ chiralCount 5 ≠ 4 ∧ chiralCount 7 ≠ 4 ∧ chiralCount 11 = 4 := by decide
theorem resonance_is_minus_one_mod_ZA : 167 % RH.Thesis.Framework.Constants.Z_A = RH.Thesis.Framework.Constants.Z_A - 1 := by
  decide

/-- **At 167 the chiral count is twice the enhanced cells of the tree's network** (weights `w ≠ 1`:
`j = 1728` and `j = 0`). -/
theorem chiral_167_grounded :
    chiralCount (167 % 12) = 2 * (Finset.univ.filter fun i : Fin 15 => RH.Exchange167.w i ≠ 1).card := by
  rw [show (Finset.univ.filter fun i : Fin 15 => RH.Exchange167.w i ≠ 1).card = 2 by decide]; decide

end RH.Thesis.Framework.Brandt.DiracResonance

namespace RH.Thesis.Framework.OrbitPolynomials

def Qa (T : ℤ) : ℤ := T ^ 2 + T - 1

theorem qa_at_neg_one : Qa (-1) = -1 := by decide
theorem qa_at_zero : Qa 0 = -1 := by decide
theorem qa_at_one : Qa 1 = 1 := by decide
theorem qa_at_two : Qa 2 = 5 := by decide

end RH.Thesis.Framework.OrbitPolynomials

namespace RH.Thesis.Framework.Brandt.VelocitySpectrum

theorem magic_angle_velocity : ∀ c2 : ℚ, c2 = 1 / 3 → (1 - c2) / (1 + c2) = 1 / 2 := by
  intro c2 hc; rw [hc]; norm_num
theorem face_diagonal_velocity : ∀ c2 : ℚ, c2 = 2 / 3 → (1 - c2) / (1 + c2) = 1 / 5 := by
  intro c2 hc; rw [hc]; norm_num
theorem tetrahedral_velocity : ∀ c2 : ℚ, c2 = 1 / 9 → (1 - c2) / (1 + c2) = 4 / 5 := by
  intro c2 hc; rw [hc]; norm_num
theorem critical_line_from_velocity : ∀ v2 : ℚ, v2 = 1 / 2 → 2 * v2 = 1 := by
  intro v2 hv; rw [hv]; norm_num
theorem sqrt5_family_count : (6 : ℕ) + 96 = 102 := by decide
theorem sqrt2_family_count : (60 : ℕ) + 6 = 66 := by decide
theorem families_partition_colored : (102 : ℕ) + 66 = 168 := by decide
theorem velocity_sum_rule : (0 : ℚ) * 32 + 1 / 5 * 6 + 1 / 2 * 60 + 4 / 5 * 96 + 1 * 6 = 114 := by norm_num
theorem total_roots : (40 : ℕ) + 32 + 6 + 60 + 96 + 6 = 240 := by decide

end RH.Thesis.Framework.Brandt.VelocitySpectrum

namespace RH.Thesis.Framework.Brandt.LeptonPhiDepth

open RH.Thesis.Framework.Constants

theorem n_e_formula : n_e = Z_A * n_c ^ 2 - 1 := by decide
theorem n_e_via_nb6 : n_e = NB₆.toNat - (Z_B ^ 2 + 1) := by rw [NB₆_eq]; decide
theorem n_tau_saturation : (17 : ℕ) = Z_A + Z_B - 1 := by decide
theorem electron_tau_singlet_pairing : n_e + 1 = Z_A * n_c ^ 2 ∧ (17 : ℕ) + 1 = Z_A + Z_B := by decide
theorem tower_span : Z_A + Z_B - 1 = 17 := by decide

end RH.Thesis.Framework.Brandt.LeptonPhiDepth

namespace RH.Thesis.Framework.Substrate.E8F4G2

open RH.Thesis.Framework.Constants

abbrev dimF4Fund : ℕ := 26
abbrev dimG2Fund : ℕ := 7

theorem e8_branching_dim : (248 : ℕ) = dim_F4 + dim_G2 + dimF4Fund * dimG2Fund := by decide
theorem bifundamental_dim : dimF4Fund * dimG2Fund = 182 := by decide
theorem g2_fund_eq_b : dimG2Fund = b := by decide
theorem singlets_sum : dim_F4 + dim_G2 = 248 - dimF4Fund * dimG2Fund := by decide

end RH.Thesis.Framework.Substrate.E8F4G2

namespace RH.Thesis.Framework.YangMills

theorem mass_gap_positive_at_q2 : (2 + 1) ^ 2 > 4 * 2 := by decide
theorem mass_gap_positive_at_q3 : (3 + 1) ^ 2 > 4 * 3 := by decide
theorem mass_gap_positive_at_q5 : (5 + 1) ^ 2 > 4 * 5 := by decide
theorem mass_gap_positive_at_q7 : (7 + 1) ^ 2 > 4 * 7 := by decide
theorem mass_gap_positive_at_q11 : (11 + 1) ^ 2 > 4 * 11 := by decide
theorem mass_gap_positive_at_q13 : (13 + 1) ^ 2 > 4 * 13 := by decide
theorem mass_gap_positive_at_q17 : (17 + 1) ^ 2 > 4 * 17 := by decide

end RH.Thesis.Framework.YangMills
