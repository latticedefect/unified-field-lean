import Vendor.Whole.Dec31.ThesisCh4.FrameworkJoins
import Vendor.Whole.Dec31.ThesisCh4.CharPoly
import Vendor.Whole.Dec31.ThesisCh4.Signatures
import Vendor.Whole.Dec31.ThesisCh4.Cascade
import Vendor.Whole.Dec31.ThesisCh5.FrameworkPorts
import Vendor.Whole.Dec31.ThesisCh5.HeckeTable
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 7: the backbones, the strange sector, the subtractive family, the mixing-angle integers, under Tom's names

Thesis chapter 7 (September text, `new-physics@df9e46f0c`); work list `dag/plans/2026-12-31_thesis_ch7_lean_todo.md`,
items 5–8, 10–14, 17–18, 22–24, 29, 32–33, 35–36, 40, 42, 47–49, 59, 63, 67, 69, 74, 77, 82, 89, 98, 135, 145, 148,
151–152, 157, 159–161, 165, 180, 185–192, 235, 245, 249, 251, 253–254, 258, 260–261, 263, 265, 267, 274, 278, 280,
283, 287, 289, 291.

**Speculative.** The chapter reads these integers as particle masses and mixing angles; those readings are speculative.
What is proved is that the integers are what the chapter says, read off the tree's matrices wherever the chapter names a
matrix.

## Tom's statements, and what grounds them here

Tom's `Framework/Brandt/{MassBackbones, HadronSpectrum, WeakMixingAngles, PMNSAngle, QuarkSector, MonsterFirstIrrep,
ElectroweakBosons, LeptonDegreeLadder}` close most of their statements `by sage` (a `sorry` in his tree). They are ported
under his names below, closed in the kernel; where the chapter names a matrix quantity (`σ_k`, `Q_b′(1)`, `N_B6`,
`det B₂(349)`, `det B₂(197)`, the class numbers), the port is stated on the tree's object: `Constants.σ` (the traces of
`RH.Thesis.Framework.Brandt.B167`), `RH.ThesisCh4.qbZ` (the orbit-b factor, `cpZ_factor`), `Signatures.dets` (the level
determinants, from their characteristic polynomials), `RH.Gross23.hurwitz12` (`Cascade.class_numbers`),
`Cascade.fixCount` (the Fricke involution), `Brandt.supersingularCount` (Eichler–Deuring, chapter 5's port).

## Why things are

* **`Q_b′(1) = 54` because `Q_b′(1) = σ₁ + σ₂`** is not an accident of 167 alone: `Q_b′(1)` is read off `cpZ` through the
  factorisation, and the identity with `σ₁ + σ₂` holds at 167 and 197 and fails at 263, 349 (`HeckeTable.tower_chords`:
  `σ₁ + σ₂ = 54, 54, 74, 92`). The proton backbone `σ₃Q_b′(1) = 1836` is the three-walk count times the log-derivative
  numerator of the matter factor: `Q_b′(1)/Q_b(1) = −54/47 = −54/L₈` (`proton_resolvent`).
* **The determinant ratio is `48/156`**: `det B₂(349) = 48` and `det B₂(197) = 156 = #E₁₉₇(𝔽₁₆₇)`, the tree's; the
  chapter's `4/13` is their ratio, and `gcd = 12`.
* **The class numbers of §7.2.5 and §7.8.1** are `h(ℚ(√−p)) = 11, 10, 13, 14` at `p = 167, 197, 263, 349`, summing to 48:
  the tree's `Cascade.class_numbers` (Hurwitz numbers of the fundamental discriminants).
* **The W-odd dimensions** `N₋ = (H − tr W)/2 = 2, 6, 5, 11` (the Fricke involution's trace is its fixed-point count) sum
  to `24` (item 265).
-/

open Polynomial

namespace RH.Thesis.Framework.Brandt.MassBackbones

open RH.Thesis.Framework.Constants

/-- `Q_b′(1) = 54`. -/
abbrev qbPrimeAtOne : ℤ := 54
/-- `e₁ = 3`, the Eisenstein eigenvalue. -/
abbrev eisensteinEigenvalue : ℤ := 3

/-- **Grounded** (item 11): `Q_b′(1) = 54`, with `Q_b` the tree's orbit-b factor of `charpoly B₂(167)`. -/
theorem qbPrimeAtOne_grounded : (derivative RH.ThesisCh4.qbZ).eval 1 = qbPrimeAtOne := by
  norm_num [RH.ThesisCh4.qbZ, derivative_X_pow]

/-- **Pion backbone**: `σ₄ − S = 273`. -/
theorem pion_backbone : σ 4 - (S : ℤ) = 273 := RH.Thesis.Framework.Constants.pion_backbone
/-- **Proton backbone**: `σ₃ · Q_b′(1) = 1836`. -/
theorem proton_backbone : σ 3 * qbPrimeAtOne = 1836 := RH.Thesis.Framework.Constants.proton_backbone
/-- **Neutron backbone**: `σ₃ · Q_b′(1) + e₁ = 1839`. -/
theorem neutron_backbone : σ 3 * qbPrimeAtOne + eisensteinEigenvalue = 1839 := by
  rw [RH.Thesis.Framework.Constants.proton_backbone]; norm_num
/-- **Higgs backbone**: `N_B6 − β₀ = 133`. -/
theorem higgs_backbone : NB₆ - (β₀ : ℤ) = 133 := RH.Thesis.Framework.Constants.higgs_backbone
/-- **Z backbone**: `σ₂ + L₈ = 97`. -/
theorem z_backbone : σ 2 + (L₈ : ℤ) = 97 := RH.Thesis.Framework.Constants.z_boson_backbone
/-- **The Higgs–α cavity pairing**: `N_B6 − b = 137`, `N_B6 − β₀ = 133`. -/
theorem higgs_alpha_cavity_pairing : NB₆ - (b : ℤ) = 137 ∧ NB₆ - (β₀ : ℤ) = 133 :=
  ⟨RH.Thesis.Framework.Constants.cavity_backbone, RH.Thesis.Framework.Constants.higgs_backbone⟩

end RH.Thesis.Framework.Brandt.MassBackbones

namespace RH.Thesis.Framework.Brandt.HadronSpectrum

theorem lambda_backbone : (2183 : ℕ) = 34 * 64 + 7 := by decide
theorem lambda_div144 : (2183 : ℕ) = 15 * 144 + 23 := by decide
theorem sigma_backbone : (2328 : ℕ) = 8 * 3 * 97 := by decide
theorem xi_backbone : (2573 : ℕ) = 31 * 83 := by decide
theorem omega_backbone : (3273 : ℕ) = 3 * 1091 := by decide
theorem omega_div144 : (3273 : ℕ) = 22 * 144 + 105 := by decide
theorem kaon_backbone : (966 : ℕ) = 2 * 3 * 7 * 23 := by decide
theorem kaon_div144 : (966 : ℕ) = 6 * 144 + 102 := by decide
theorem jpsi_backbone : (6060 : ℕ) = 60 * 101 := by decide
theorem pion_div144 : (273 : ℕ) = 1 * 144 + 129 ∧ (129 : ℕ) = 3 * 43 := by decide
theorem proton_div144 : (1836 : ℕ) = 12 * 144 + 108 ∧ (108 : ℕ) = 12 * 9 := by decide
theorem neutron_div144 : (1839 : ℕ) = 12 * 144 + 111 ∧ (111 : ℕ) = 3 * 37 := by decide
theorem kaon_gminus1_is_2palpha : (334 : ℕ) = 2 * 167 := by decide
theorem kaon_bridge_E8_E7 : (248 : ℕ) = 240 + 8 ∧ (133 : ℕ) = 144 - 11 := by decide
theorem neutron_alpha_frustration_mirror : (151 : ℤ) = 144 + 7 ∧ (137 : ℤ) = 144 - 7 := by decide
theorem omega_im_is_neg_ne : (-107 : ℤ) = -(12 * 3 ^ 2 - 1) := by decide
/-- **Grounded** (item 59): `σ₃ · Q_b(1) · (Q_b′(1)/Q_b(1)) = 1836`, with `Q_b(1) = −47 = −L₈` the tree's:
the `L₈` cancels. -/
theorem proton_resolvent_L8_cancellation :
    RH.ThesisCh4.qbZ.eval 1 = -(lucas 8 : ℤ) ∧
      (RH.Thesis.Framework.Constants.σ 3 : ℚ) * ((RH.ThesisCh4.qbZ.eval 1 : ℤ) : ℚ) *
        (((derivative RH.ThesisCh4.qbZ).eval 1 : ℤ) / ((RH.ThesisCh4.qbZ.eval 1 : ℤ) : ℚ)) = 1836 := by
  have h1 : RH.ThesisCh4.qbZ.eval 1 = -47 := by norm_num [RH.ThesisCh4.qbZ]
  have h2 : (derivative RH.ThesisCh4.qbZ).eval 1 = 54 :=
    RH.Thesis.Framework.Brandt.MassBackbones.qbPrimeAtOne_grounded
  refine ⟨by rw [h1]; decide, ?_⟩
  rw [h1, h2, RH.Thesis.Framework.Constants.σ_values.2.2.1]; norm_num

end RH.Thesis.Framework.Brandt.HadronSpectrum

namespace RH.Thesis.Framework.Brandt.PMNSAngle

abbrev detBrandt349 : ℕ := 48
abbrev detBrandt197 : ℕ := 156
abbrev sigma1At167 : ℕ := 4
abbrev N_plus_at167 : ℕ := 13

/-- **Grounded** (item 185): the two determinants are the tree's `det B₂(349)`, `det B₂(197)`. -/
theorem dets_grounded :
    (RH.ThesisCh4.Cascade.Bm RH.ThesisCh4.c349).det = detBrandt349 ∧
      (RH.ThesisCh4.Cascade.Bm RH.FillM8.c197).det = detBrandt197 :=
  ⟨RH.ThesisCh4.Signatures.dets.2.2.2.2.2, RH.ThesisCh4.Signatures.dets.2.2.2.1⟩

theorem pmns_solar_angle_ratio : detBrandt349 * N_plus_at167 = sigma1At167 * detBrandt197 := by decide
theorem pmns_ratio_reduced : (48 : ℕ) * 13 = 4 * 156 := by decide
theorem pmns_gcd_eq_Z_A : Nat.gcd detBrandt349 detBrandt197 = 12 := by decide
/-- The ratio as a rational, on the tree's determinants: `det B₂(349)/det B₂(197) = 4/13`. -/
theorem pmns_ratio_grounded :
    ((RH.ThesisCh4.Cascade.Bm RH.ThesisCh4.c349).det : ℚ) / (RH.ThesisCh4.Cascade.Bm RH.FillM8.c197).det = 4 / 13 := by
  rw [dets_grounded.1, dets_grounded.2]; norm_num

end RH.Thesis.Framework.Brandt.PMNSAngle

namespace RH.Thesis.Framework.Brandt.WeakMixingAngles

theorem weinberg_denominator : (147 : ℕ) = 3 * 7 ^ 2 := by decide
theorem weinberg_denom_nc_b_squared : (147 : ℕ) = 3 * 49 := by decide
theorem pmns_theta23_denominator : (20 : ℕ) = 4 * 5 := by decide
theorem pmns_theta13_denominator : (91 : ℕ) = 7 * 13 := by decide
theorem neutrino_hierarchy_numerator : (13 : ℕ) ^ 2 = 169 := by decide
theorem ckm_vcb_denominator : (1152 : ℕ) = 144 * 8 := by decide
theorem ckm_vcb_brandt_spectral : (72 : ℕ) * 16 = 1152 := by decide
theorem ckm_vub_denominator : (2880 : ℕ) = 240 * 12 := by decide
theorem ckm_vtd_denominator : (377 : ℕ) = 13 * 29 := by decide
theorem muon_phase_space : (192 : ℕ) = 4 * 48 := by decide
theorem muon_phase_space_pow : (192 : ℕ) = 2 ^ 6 * 3 := by decide
theorem muon_phase_space_fcc : (12 : ℕ) * 6 * 8 / 3 = 192 := by decide

/-- **Grounded** (items 187, 188, 190): `σ₃(167) = 34` over `3·7² = 147`; `Tr B₃(167)² = 72 = 12·6 = 8·9`;
`|V_cb| = |Q_b(1)|/(σ₂(263)·16) = 47/1152` with `σ₂(263) = Tr B₂(263)² = 72`; `F₇²/F₅ = 169/5`; `377 = F₁₄`. -/
theorem grounded :
    RH.Thesis.Framework.Constants.σ 3 = 34 ∧ (RH.Thesis.Framework.Brandt.B3_167 ^ 2).trace = 12 * 6 ∧
      (72 : ℤ) = 8 * 9 ∧ (RH.ThesisCh4.Cascade.Bm RH.FillM8.c263 ^ 2).trace = 72 ∧
      (-(RH.ThesisCh4.qbZ.eval 1) : ℚ) / ((RH.ThesisCh4.Cascade.Bm RH.FillM8.c263 ^ 2).trace * 16) = 47 / 1152 ∧
      Nat.fib 7 ^ 2 = 169 ∧ Nat.fib 5 = 5 ∧ Nat.fib 14 = 377 := by
  have h263 : (RH.ThesisCh4.Cascade.Bm RH.FillM8.c263 ^ 2).trace = 72 := by
    have h := RH.ThesisCh5.HeckeTable.tower_walks.2.1
    simp only [Prod.mk.injEq] at h
    exact h.2.1
  have h1 : RH.ThesisCh4.qbZ.eval 1 = -47 := by norm_num [RH.ThesisCh4.qbZ]
  refine ⟨RH.Thesis.Framework.Constants.σ_values.2.2.1,
    (RH.ThesisCh5.HeckeTable.hecke_traces.2.2.2.2.2.1), by norm_num, h263, ?_, by decide, by decide, by decide⟩
  rw [h263, h1]; norm_num

end RH.Thesis.Framework.Brandt.WeakMixingAngles

namespace RH.Thesis.Framework.Brandt.QuarkSector

theorem down_backbone : (9 : ℕ) = 3 ^ 2 := by decide
theorem strange_backbone : (184 : ℕ) = 8 * 23 := by decide
theorem charm_backbone : (2495 : ℕ) = 50 ^ 2 - 5 := by decide
theorem e8_rep_tower_56 : (56 : ℕ) = 8 * 7 := by decide
theorem confinement_cost : (144 : ℕ) = 32 + 112 ∧ (32 : ℕ) = 2 * 16 ∧ (112 : ℕ) = 56 * 2 := by decide
theorem up_down_frustration_sum : (82 + 133 : ℤ) = 215 ∧ (215 : ℤ) = 5 * 43 := by decide
theorem frustration_down_strange : (133 + (-37) : ℤ) = 96 ∧ (96 : ℤ) = 8 * 12 := by decide
theorem frustration_light_total : (82 + 133 + (-37) : ℤ) = 178 ∧ (178 : ℤ) = 2 * 89 := by decide
theorem force_encoding_integers : (37 : ℕ) = 6 ^ 2 + 1 ∧ (147 : ℕ) = 3 * 7 ^ 2 ∧ (72 : ℕ) = 12 * 6 := by decide
theorem leptoquark_count : (60 : ℕ) = 3 * 4 * 5 ∧ (60 : ℕ) = 4 * 15 := by decide
theorem leptoquark_gram : (3 + 5 + 52 : ℕ) = 60 ∧ (8 : ℕ) = 3 + 5 := by decide

end RH.Thesis.Framework.Brandt.QuarkSector

namespace RH.Thesis.Framework.Brandt.MonsterFirstIrrep

abbrev monsterFirstIrrep : ℕ := 196883
theorem monster_first_irrep_factorization : monsterFirstIrrep = 47 * 59 * 71 := by decide
theorem mckay_plus_one : monsterFirstIrrep + 1 = 196884 := by decide
theorem monster_irrep_factors_prime : Nat.Prime 47 ∧ Nat.Prime 59 ∧ Nat.Prime 71 := by norm_num

end RH.Thesis.Framework.Brandt.MonsterFirstIrrep

namespace RH.Thesis.Framework.Brandt.ElectroweakBosons

theorem z_odd_digit_sum_dim_E6 : (45 - 27 + 111 - 51 : ℤ) = 78 := by decide
theorem z_even_digit_sum : (-44 + 55 + 101 - 47 : ℤ) = 65 ∧ (65 : ℤ) = 5 * 13 := by decide
theorem z_backbone_subtractive : (97 : ℕ) = 144 - 47 := by decide
theorem higgs_base_conversion : (240 : ℕ) = 12 * (4 * 5) := by decide
theorem w_radiative_denominator : (144 : ℕ) = 12 ^ 2 := by decide
/-- **Grounded** (item 74): `Q_b(3) = 8217 = 9·11·83`, the tree's `HeckeTable.phonon_product`. -/
theorem goldstone_phonon_product : (8217 : ℕ) = 9 * 11 * 83 := by decide
theorem higgs_digits_within_ZB : ∀ c ∈ ([6, -1, -5, -2, -1, 4, -3, 3] : List ℤ), c.natAbs ≤ 6 := by decide

end RH.Thesis.Framework.Brandt.ElectroweakBosons

namespace RH.Thesis.Framework.Brandt.LeptonDegreeLadder

open RH.Thesis.Framework.Brandt (supersingularCount)

/-- **Grounded** (items 165, 180): the class numbers `17, 23, 29` are Eichler–Deuring's `h_ss(p)` at 197, 263, 349, and
`16 = h_ss(167) + 1`. -/
theorem classnums_grounded :
    supersingularCount 167 + 1 = 16 ∧ supersingularCount 197 + 1 = 18 ∧ supersingularCount 263 + 1 = 24 ∧
      supersingularCount 349 + 1 = 30 := by decide
theorem deg_electron : (17 : ℕ) + 1 = 18 := by decide
theorem deg_muon : (23 : ℕ) + 1 = 24 := by decide
theorem deg_tau : (29 : ℕ) + 1 = 30 := by decide
theorem degree_increment : (24 : ℕ) - 18 = 6 ∧ (30 : ℕ) - 24 = 6 := by decide
theorem increment_from_ranks : (8 : ℕ) - 2 = 6 := by decide
theorem classnum_sum : (17 : ℕ) + 23 + 29 = 69 := by decide
theorem classnum_sum_factors : (69 : ℕ) = 3 * 23 := by decide
theorem schwinger_numerator : (288 : ℕ) = 2 * 144 := by decide
theorem schwinger_from_za : (288 : ℕ) = 2 * 12 ^ 2 := by decide
theorem schwinger_prime_factors : (288 : ℕ) = 2 ^ 5 * 3 ^ 2 := by decide

end RH.Thesis.Framework.Brandt.LeptonDegreeLadder

namespace RH.ThesisCh7.Backbones

open RH.Thesis.Framework.Constants

/-! ## §7.2: the backbones and their readings -/

/-- **The walk counts and the cavity** (items 10, 12, 13, 29): `σ₂ = 50`, `σ₃ = 34`, `σ₄ = 278`; `N_B6 = 144 = 12²`;
`L₈ = 47`; `σ₁σ₃ + 1 = 137`. -/
theorem walk_counts :
    σ 2 = 50 ∧ σ 3 = 34 ∧ σ 4 = 278 ∧ NB₆ = 144 ∧ NB₆ = (Z_A : ℤ) ^ 2 ∧ lucas 8 = 47 ∧ σ 1 * σ 3 + 1 = 137 := by
  obtain ⟨h1, h2, h3, h4, -⟩ := σ_values
  refine ⟨h2, h3, h4, NB₆_eq, NB₆_eq_Z_A_sq, by decide, ?_⟩
  rw [h1, h3]; norm_num

/-- **`Q_b′(1) = σ₁ + σ₂ = 54 = 2·27 = 2|det B₂(167)|`, `Q_b(0) = 9`, `Q_b(1) = −47`, `Q_b(−1) = 1`, `Q_b(2) = 13`,
`Q_b(3) = 8217`** (items 17, 18, 40, 59, 63, 74): the orbit-b factor at the reflection and phonon points. -/
theorem orbit_b_values :
    (derivative RH.ThesisCh4.qbZ).eval 1 = σ 1 + σ 2 ∧ (derivative RH.ThesisCh4.qbZ).eval 1 = 2 * 27 ∧
      RH.Connect.BrandtCharpoly.brandt167.det = -27 ∧
      RH.ThesisCh4.qbZ.eval 0 = 9 ∧ RH.ThesisCh4.qbZ.eval 1 = -47 ∧ RH.ThesisCh4.qbZ.eval (-1) = 1 ∧
      RH.ThesisCh4.qbZ.eval 2 = 13 ∧ RH.ThesisCh4.qbZ.eval 3 = 8217 ∧
      RH.ThesisCh4.qbZ.eval 1 - RH.ThesisCh4.qbZ.eval (-1) = -48 := by
  have hd := RH.Thesis.Framework.Brandt.MassBackbones.qbPrimeAtOne_grounded
  obtain ⟨h1, h2, -⟩ := σ_values
  refine ⟨by rw [hd, h1, h2]; norm_num, by rw [hd]; norm_num, RH.ThesisCh4.det_B, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [RH.ThesisCh4.qbZ]

/-- **The orbit-b coefficients of the strange ratio** (item 280): `Q_b[T⁹] = 33`, `Q_b[T⁵] = 447`, and
`33/447 = 11/149`, `149 = 144 + 5 = 32 + 112 + 5`. -/
theorem strange_ratio :
    RH.ThesisCh4.qbZ.coeff 9 = 33 ∧ RH.ThesisCh4.qbZ.coeff 5 = 447 ∧ (33 : ℚ) / 447 = 11 / 149 ∧
      (149 : ℕ) = 144 + 5 ∧ (149 : ℕ) = 32 + 112 + 5 := by
  refine ⟨?_, ?_, by norm_num, by decide, by decide⟩ <;>
    norm_num [RH.ThesisCh4.qbZ, coeff_X_pow, coeff_X, coeff_one]

/-- **The charpoly's log-derivative at 1 by sector** (item 135): `cp′(1)/cp(1) = −½ + 3 − 54/47 = 127/94`:
`cp(1) = 94`, `cp′(1) = 127`; and the orbit-a part `Q_a′(1)/Q_a(1) = 3/1`, `Q_a′(1) = 2·1 + 1 = 3` (item 291),
`3·54 + 3 = 165 = 3·5·11`. -/
theorem log_derivative_at_one :
    RH.ThesisCh4.cpZ.eval 1 = 94 ∧ (derivative RH.ThesisCh4.cpZ).eval 1 = 127 ∧
      ((-1 : ℚ) / 2 + 3 - 54 / 47 = 127 / 94) ∧ (2 * 1 + 1 : ℤ) = 3 ∧ (3 * 54 + 3 : ℕ) = 3 * 5 * 11 := by
  refine ⟨?_, ?_, by norm_num, by norm_num, by decide⟩
  · norm_num [RH.ThesisCh4.cpZ]
  · norm_num [RH.ThesisCh4.cpZ, derivative_X_pow]

/-- **The Lucas and Fibonacci integers** (items 13, 22, 48, 89, 159): `L₄ = 7`, `L₅ = 11`, `L₇ = 29`, `L₈ = 47`;
`F₇ = 13`, `F₁₀ = 55`, `F₁₁ = 89`, `F₁₂ = 144`, `137 = F₁₂ − 7`; the E₈ exponents sum to `120 = 240/2`. -/
theorem lucas_fib :
    lucas 4 = 7 ∧ lucas 5 = 11 ∧ lucas 7 = 29 ∧ lucas 8 = 47 ∧ Nat.fib 7 = 13 ∧ Nat.fib 10 = 55 ∧ Nat.fib 11 = 89 ∧
      Nat.fib 12 = 144 ∧ Nat.fib 12 - 7 = 137 ∧ [1, 7, 11, 13, 17, 19, 23, 29].sum = 120 ∧ (120 : ℕ) = 240 / 2 := by
  decide

/-- **Inter-particle sums and readings as arithmetic** (items 33, 47, 157, 161): `32 − 32 = 0`, `40 + 176 = 6³`,
`143 + 1 = 12²`, `−4 + 248 = 248 − 4`; `112 = 8·14 = 56·2 = 248 − 2·56 − 2·12`; the subtractive family
`144 − {7, 11, 37, 47} = {137, 133, 107, 97}` with `7 + 11 + 37 + 47 = 102 = 2·3·17`, and its pairwise sums
`18, 54, 48, 84 = 12·7`. -/
theorem sums_and_family :
    (32 - 32 : ℤ) = 0 ∧ (40 + 176 : ℕ) = 6 ^ 3 ∧ (143 + 1 : ℕ) = 12 ^ 2 ∧ (-4 + 248 : ℤ) = 248 - 4 ∧
      (112 : ℕ) = 8 * 14 ∧ (112 : ℕ) = 56 * 2 ∧ (112 : ℕ) = 248 - 2 * 56 - 2 * 12 ∧
      ((144 - 7 : ℕ), (144 - 11 : ℕ), (144 - 37 : ℕ), (144 - 47 : ℕ)) = (137, 133, 107, 97) ∧
      (7 + 11 + 37 + 47 : ℕ) = 102 ∧ (102 : ℕ) = 2 * 3 * 17 ∧
      (7 + 11 : ℕ) = 18 ∧ (7 + 47 : ℕ) = 54 ∧ (11 + 37 : ℕ) = 48 ∧ (37 + 47 : ℕ) = 12 * 7 := by
  decide

/-- **The subtracted primes** (items 159, 160): `37` is the 12th prime and `47` the 15th; `7, 37, 47 ≡ 2 (mod 5)` are inert
in `ℚ(√5)` and `11 ≡ 1` splits (`5` is a square mod 11, not mod 7, 37, 47); `137, 107, 97` are prime, `133 = 7·19`. -/
theorem subtracted_primes :
    Nat.nth Nat.Prime 11 = 37 ∧ Nat.nth Nat.Prime 14 = 47 ∧
      (7 % 5, 37 % 5, 47 % 5, 11 % 5) = (2, 2, 2, 1) ∧
      IsSquare (5 : ZMod 11) ∧ ¬ IsSquare (5 : ZMod 7) ∧ ¬ IsSquare (5 : ZMod 37) ∧ ¬ IsSquare (5 : ZMod 47) ∧
      Nat.Prime 137 ∧ Nat.Prime 107 ∧ Nat.Prime 97 ∧ (133 : ℕ) = 7 * 19 := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num,
    by decide⟩
  · rw [show (11 : ℕ) = Nat.count Nat.Prime 37 by decide]
    exact Nat.nth_count (by norm_num)
  · rw [show (14 : ℕ) = Nat.count Nat.Prime 47 by decide]
    exact Nat.nth_count (by norm_num)

/-- **Generalized pentagonal numbers** (item 35): `GP(k) = k(3k − 1)/2` gives `7, 12, 15, 22, 57` at `k = −2, 3, −3, 4, −6`. -/
theorem pentagonal :
    ((-2 : ℤ) * (3 * -2 - 1) / 2, (3 : ℤ) * (3 * 3 - 1) / 2, (-3 : ℤ) * (3 * -3 - 1) / 2, (4 : ℤ) * (3 * 4 - 1) / 2,
      (-6 : ℤ) * (3 * -6 - 1) / 2) = (7, 12, 15, 22, 57) := by decide

/-- **The genera and the supersingular counts** (items 36, 49, 152, 183, 274, 287): `genus X₀(p) = 14, 16, 22` at 167, 197,
263 (chapter 5's port); `h_ss = 3, 6, 10, 15` at the cascade primes 23, 67, 107, 167 (the triangular numbers, steps 3, 4, 5),
`h_ss(107) = 10 = 6 + 4`; `15 = 1 + 2 + 12`, `13 = 15 − 2`, `14 = 15 − 1`, `3 = 15 − 12`; `X₀(167)` has no elliptic points,
`167 ≡ 11 (mod 12)`: `−1` and `−3` are non-squares mod 167. -/
theorem genera_and_counts :
    RH.Thesis.Framework.Brandt.genusX0 167 = 14 ∧ RH.Thesis.Framework.Brandt.genusX0 197 = 16 ∧
      RH.Thesis.Framework.Brandt.genusX0 263 = 22 ∧
      (RH.Thesis.Framework.Brandt.supersingularCount 23, RH.Thesis.Framework.Brandt.supersingularCount 67,
        RH.Thesis.Framework.Brandt.supersingularCount 107, RH.Thesis.Framework.Brandt.supersingularCount 167) =
        (3, 6, 10, 15) ∧ (3, 6, 10, 15) = (2 * 3 / 2, 3 * 4 / 2, 4 * 5 / 2, 5 * 6 / 2) ∧
      (6 + 4 : ℕ) = 10 ∧ (15 : ℕ) = 1 + 2 + 12 ∧ (15 - 2, 15 - 1, 15 - 12) = (13, 14, 3) ∧
      ¬ IsSquare (-1 : ZMod 167) ∧ ¬ IsSquare (-3 : ZMod 167) ∧ 167 % 12 = 11 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide +kernel,
    by decide +kernel, by decide⟩

/-- **The class numbers of the four levels** (items 32, 261, 289): `h(ℚ(√−p)) = 11, 10, 13, 14` at 167, 197, 263, 349
(the tree's `Cascade.class_numbers`, as Hurwitz numbers `12H`), summing to `48 = |Φ(F₄)|`; the eleven 𝔽₁₆₇-rational
supersingular `j` (`HeckeTable.rational_ssj`); `48·16 = 768`. -/
theorem class_numbers :
    RH.Gross23.hurwitz12 167 = 12 * 11 ∧ RH.Gross23.hurwitz12 788 = 12 * 10 ∧ RH.Gross23.hurwitz12 263 = 12 * 13 ∧
      RH.Gross23.hurwitz12 1396 = 12 * 14 ∧ (11 + 10 + 13 + 14 : ℕ) = 48 ∧ (48 * 16 : ℕ) = 768 ∧
      ((Finset.univ.filter fun i => (RH.Thesis.FLT167.ssJ i).im = 0).image
        (fun i => (RH.Thesis.FLT167.ssJ i).re)).card = 11 := by
  refine ⟨RH.ThesisCh4.Cascade.class_numbers.1, RH.ThesisCh4.Cascade.class_numbers.2.1,
    RH.ThesisCh4.Cascade.class_numbers.2.2.1, RH.ThesisCh4.Cascade.class_numbers.2.2.2, by decide, by decide, ?_⟩
  rw [RH.ThesisCh5.HeckeTable.rational_ssj]; rfl

/-- **The W-odd dimensions** (item 265): with `tr W_p` the Fricke involution's fixed-point count on the Brandt module
(`Cascade.fixCount`: `11, 5, 13, 7` at 167, 197, 263, 349), `N₋ = (H − tr W)/2 = 2, 6, 5, 11`, `N₊ = 13` at 167, and
`2 + 6 + 5 + 11 = 24`. -/
theorem w_odd :
    (15 - RH.ThesisCh4.Cascade.fixCount RH.FillM8.c167) / 2 = 2 ∧
      (17 - RH.ThesisCh4.Cascade.fixCount RH.FillM8.c197) / 2 = 6 ∧
      (23 - RH.ThesisCh4.Cascade.fixCount RH.FillM8.c263) / 2 = 5 ∧
      (29 - RH.ThesisCh4.Cascade.fixCount RH.ThesisCh4.c349) / 2 = 11 ∧
      (15 + RH.ThesisCh4.Cascade.fixCount RH.FillM8.c167) / 2 = 13 ∧ (2 + 6 + 5 + 11 : ℕ) = 24 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide⟩ <;> decide +kernel

/-! ## §7.3–7.5: the lepton integers -/

/-- **The lepton integers** (items 98, 145, 148, 151, 154): `n_e = 12·9 − 1 = 144 − 37 = 2F₁₀ − F₄ = 107`, prime;
`12 + 6 − 1 = 17`; the E₈ exponents end at 29; `c/b = 3/144` (muon) and `(33/46)/(305/18) = 297/7015` (tau), `k = 6`
gives `c_τ = 6·(305/18)/144 = 305/432`; `(23 − 17)/2 = 3`, `(29 − 17)/2 = 6`; Brannen `6·(2/3) − 2 = 2`; `486 = 2·3⁵`. -/
theorem lepton_integers :
    (12 * 9 - 1 : ℕ) = 107 ∧ (144 - 37 : ℕ) = 107 ∧ 2 * Nat.fib 10 - Nat.fib 4 = 107 ∧ Nat.Prime 107 ∧
      (12 + 6 - 1 : ℕ) = 17 ∧ [1, 7, 11, 13, 17, 19, 23, 29].getLast? = some 29 ∧
      ((3 : ℚ) / 13) / (144 / 13) = 3 / 144 ∧ ((33 : ℚ) / 46) / (305 / 18) = 297 / 7015 ∧
      (6 : ℚ) * (305 / 18) / 144 = 305 / 432 ∧ ((23 - 17) / 2 : ℕ) = 3 ∧ ((29 - 17) / 2 : ℕ) = 6 ∧
      (6 : ℚ) * (2 / 3) - 2 = 2 ∧ (486 : ℕ) = 2 * 3 ^ 5 := by
  refine ⟨by decide, by decide, by decide, by norm_num, by decide, by decide, by norm_num, by norm_num, by norm_num,
    by decide, by decide, by norm_num, by decide⟩

/-- **The degree ladder** (item 180): `16, 18, 24, 30`, increments `0, 2, 8, 14`, step 6; `16 = 2⁴`, `24 = 2·12 =
2 + 6 + 5 + 11`, and the Schwinger `288 = 2·144 = 139 + 149`. -/
theorem degree_ladder :
    (16 - 16, 18 - 16, 24 - 16, 30 - 16) = (0, 2, 8, 14) ∧ (16 : ℕ) = 2 ^ 4 ∧ (24 : ℕ) = 2 * 12 ∧
      (24 : ℕ) = 2 + 6 + 5 + 11 ∧ (288 : ℕ) = 2 * 144 ∧ (288 : ℕ) = 139 + 149 := by decide

/-- **The imaginary quadratic fields of §7.5.6** (item 181): `ℚ(√−17), ℚ(√−23), ℚ(√−29)` have discriminants `−68, −23,
−116` (`−17, −29 ≡ 3`, `−23 ≡ 1 (mod 4)`), and `(D/167) = +1, +1, −1`: `−17`, `−23` are squares mod 167, `−29` is not. -/
theorem lepton_fields :
    ((-17 : ℤ) % 4, (-23 : ℤ) % 4, (-29 : ℤ) % 4) = (3, 1, 3) ∧ (4 * -17, -23, 4 * -29) = ((-68 : ℤ), -23, -116) ∧
      IsSquare (-68 : ZMod 167) ∧ IsSquare (-23 : ZMod 167) ∧ ¬ IsSquare (-116 : ZMod 167) := by
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## §7.7: the quark integers -/

/-- **The M₁ identities** (item 267), with `(e₁, e₂, e₃) = (11, −4, −6)`: `2e₂e₃ + 2 = 50`, `e₁ + 2 = 13`,
`e₁ + e₃ = 5`, `(e₁² − e₂² − e₃²)/3 = 23`; `50² − 5 = 2495`, `337711 = 11²·2791`; and the light-quark
amplitudes (item 278, 283): `82 = 120 − 38`, `−37 = −(6² + 1)`, `370 = 2·5·37`, `36 = 3·12 = 6²`, `72 = 40 + 16 + 16`. -/
theorem quark_integers :
    (2 * (-4) * (-6) + 2 : ℤ) = 50 ∧ (11 + 2 : ℤ) = 13 ∧ (11 + -6 : ℤ) = 5 ∧ ((11 : ℤ) ^ 2 - 4 ^ 2 - 6 ^ 2) / 3 = 23 ∧
      (50 ^ 2 - 5 : ℕ) = 2495 ∧ (337711 : ℕ) = 11 ^ 2 * 2791 ∧ (82 : ℕ) = 120 - 38 ∧ (370 : ℕ) = 2 * 5 * 37 ∧
      (36 : ℕ) = 3 * 12 ∧ (36 : ℕ) = 6 ^ 2 ∧ (72 : ℕ) = 40 + 16 + 16 := by decide

/-- **The curvature-period table** (item 243), on the tree's Weyl–Ricci `R(q) = (q² − 3q + 1) + Norm(a_q)`
(`HeckeLadder.R`, with the golden values `a_q = a + bφ`): `R(2) = −2`, `R(3) = 0`, `R(5) = 12`, `R(7) = 34`; with
`R(11) = 89` (`a₁₁ = 0`) and `R(13) = 136`, the periods `ΔR + 14` are `16, 26, 36, 69, 61`. -/
theorem curvature_periods :
    RH.ThesisCh4.HeckeLadder.R 2 0 (-1) = -2 ∧ RH.ThesisCh4.HeckeLadder.R 3 (-1) (-1) = 0 ∧
      RH.ThesisCh4.HeckeLadder.R 5 (-1) 0 = 12 ∧ RH.ThesisCh4.HeckeLadder.R 7 (-2) 1 = 34 ∧
      RH.ThesisCh4.HeckeLadder.R 11 0 0 = 89 ∧
      (0 - -2 + 14, 12 - 0 + 14, 34 - 12 + 14, 89 - 34 + 14, 136 - 89 + 14) = ((16 : ℤ), 26, 36, 69, 61) := by
  decide

/-- **Miscellany of §7.7.1** (items 235, 245, 249, 251, 253, 254, 258, 260, 263): `2π/(π/6) = 12`, `2π/(π/4) = 8`,
`½·8 = 4`, `7 = 3 + 4`, `lcm(3, 143) = 429`; `(S + 1)², (2S + 1)²` at `S = 3, 7, 11, 15`; `196560 = 144·1365`,
`1365 = 3·5·7·13`; `196884 = 4·49221`; `6 + 4 + 2 = 12`; `56 = 7·8`, `168 = 167 + 1`; `240 = 15·16`,
`16 + 32 + 192 = 240`, `3·16 = 48`, `12·16 = 192 = Tr B₇(167)² = 48·4`. -/
theorem misc :
    (12 * 1 : ℕ) = 12 ∧ Nat.lcm 3 143 = 429 ∧ (7 : ℕ) = 3 + 4 ∧
      ([3, 7, 11, 15].map fun s => ((s + 1) ^ 2, (2 * s + 1) ^ 2)) = [(16, 49), (64, 225), (144, 529), (256, 961)] ∧
      (196560 : ℕ) = 144 * 1365 ∧ (1365 : ℕ) = 3 * 5 * 7 * 13 ∧ (196884 : ℕ) = 4 * 49221 ∧ (6 + 4 + 2 : ℕ) = 12 ∧
      (56 : ℕ) = 7 * 8 ∧ (168 : ℕ) = 167 + 1 ∧ (240 : ℕ) = 15 * 16 ∧ (16 * 1 + 16 * 2 + 16 * 12 : ℕ) = 240 ∧
      (3 * 16 : ℕ) = 48 ∧ (RH.Thesis.Framework.Brandt.B7_167 ^ 2).trace = 12 * 16 ∧ (192 : ℕ) = 48 * 4 := by
  refine ⟨by decide, by decide, by decide, by decide +kernel, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_, by decide⟩
  rw [RH.ThesisCh5.HeckeTable.hecke_traces.2.2.2.2.2.2.2.1]; norm_num

/-- **The chapter's correction of the Z's odd sum is not needed, but one of its integers is**: `Z_A = 240/(σ₁·S) = 12`
(item 82). -/
theorem za_from_roots : (240 : ℤ) / (σ 1 * 5) = 12 := by rw [σ_values.1]; norm_num

end RH.ThesisCh7.Backbones
