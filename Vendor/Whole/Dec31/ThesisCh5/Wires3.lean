import Mathlib
import Vendor.Nov01.MassFormula
import Vendor.Nov01.E8Fold
import Vendor.Whole.Dec24.OggTheorem.OggJoins
import Vendor.Whole.Dec30.ThesisCh8.Roots
import Vendor.Whole.Nov17.ThesisFinalLean.Framework.Substrate.HagedornGibbsBias
import Theorems.Thm_RH_Connect_CoxeterFrobenius_traces_first_ten
import Theorems.Thm_RH_Connect_CoxeterFrobenius_trace_59
import Theorems.Thm_RH_Connect_CoxeterFrobenius_points_167
import Theorems.Thm_RH_Connect_CoxeterFrobenius_coxeter_pair_products
import Theorems.Thm_RH_Connect_BrandtGolden_no_golden_root_167
import Theorems.Thm_RH_Connect_OrderLadder_golden_root_iff_mod_thirty
import Theorems.Thm_Thermo47_two_cos_pi_div_five
import Vendor.Whole.Dec31.ThesisCh5.Wires2
import Vendor.Whole.Dec31.ThesisCh4.SmallItems
import Vendor.Whole.Dec31.ThesisCh4.H4Items
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 5 (September text): the last wires — one line each

The remaining rows of the found-table whose item a tree theorem already proves (`dag/plans/2026-12-31_thesis_ch5_ch6_priorities.md`
§2), each stated on its theorem.

* **Ogg and the Monster primes** (item 25): Ogg's theorem (`OggTheorem.ogg`); `41` is a Monster prime, `83` and `167` are not
  (`PackingMass.ogg_membership_vendored`): `ogg_wire`.
* **E₁₉₇** (items 26, 191, 199): `a_p` for the first ten primes, `a₅₉ = 0` (supersingular at 59), `#E₁₉₇(𝔽₁₆₇) = 156`, the
  Coxeter-pair products `7, 9, −12, 16` (`Connect.CoxeterFrobenius`): `e197_wire`.
* **The golden geodesic and the golden primes** (item 203): `t² + t − 1` has no root mod 167, and for `ℓ > 5` it has one exactly
  when `ℓ ≡ 1, 11, 19, 29 mod 30` (`BrandtGolden.no_golden_root_167`, `OrderLadder.golden_root_iff_mod_thirty`):
  `golden_primes`.
* **Counts of the framework** (items 52, 55, 134, 195, 249): `240/15 = 16`, `48 = 4·12`, `Σ m_i(E₈) = 120`, the mod-4 split of
  the tower, `Z_A² = 144` (`FrameworkJoins`, `FrameworkJoins2`): `counts`.
* **The E₈ moments and shells** (items 89, 168): the two shells of 120 (`ThesisCh4.H4.two_shells`) and
  `Σ_β (α·β)⁴ = 144` at every root (`ThesisCh8.fourth_moment`): `e8_wire`.
* **The golden side** (items 76, 93, 97, 119, 120, 203, 246, 273): `a₁₁ = 0` on the golden plane, the Weyl part
  `q² − 3q + 1 = (q − 2)² + (q − 2) − 1`, `2cos(π/5) = φ`, `tan²(Wick) − tan²(magic) = 1/φ`, `ν₂ = ν₃ = 0` at 167, the gap
  floor at 3 (`HeckeLadder`, `GoldenCore`, `Thermo47`, `Substrate`, `SmallItems`, `GapSurvival`): `golden_side`.
* **The Landau form** (item 248): `3ρ − 3λρ² + 6ρ³ = 3ρ(1 − λρ + 2ρ²)`, the Hashimoto factor in the free energy
  (`Framework.Substrate.HagedornGibbsBias.hp_landau_derivative`): `landau`.
* **α and the backbones** (items 268, 269): `chapter 6`'s fixed point (`ThesisCh6.Wires.fixed_point`, here through
  `AlphaDigits.alpha_theorem`) and the backbones `273, 1836, 133, 97` (`FrameworkJoins.Constants`): `alpha_backbones`.
-/

namespace RH.ThesisCh5.Wires3

open Real Matrix

/-- **Item 25: Ogg's theorem**, and the Monster-prime membership of 41, 83, 167. -/
theorem ogg_wire : RH.OggShtuka.Ogg ∧ (41 ∈ RH.Thesis.PackingMass.monsterPrimes ∧ 83 ∉ RH.Thesis.PackingMass.monsterPrimes ∧
    167 ∉ RH.Thesis.PackingMass.monsterPrimes) :=
  ⟨RH.OggTheorem.ogg, RH.Thesis.PackingMass.ogg_membership_vendored⟩

open RH.Connect.CoxeterFrobenius in
/-- **Items 26, 191, 199: E₁₉₇.** -/
theorem e197_wire :
    [aP 2, aP 3, aP 5, aP 7, aP 11, aP 13, aP 17, aP 19, aP 23, aP 29] = [-2, 0, 0, -3, 4, -2, -8, -3, -3, 7] ∧
      (aP 59 = 0 ∧ numPoints 59 = 60) ∧ numPoints 167 = 156 ∧
      [(1 : ℤ) * aE197[9]!, aE197[3]! * aE197[8]!, aE197[4]! * aE197[7]!, aE197[5]! * aE197[6]!] = [7, 9, -12, 16] :=
  ⟨traces_first_ten, trace_59, points_167, coxeter_pair_products⟩

/-- **Item 203: the golden primes.** -/
theorem golden_primes :
    (¬ ∃ t : ZMod 167, t ^ 2 + t - 1 = 0) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], 5 < ℓ → ((∃ t : ZMod ℓ, t ^ 2 + t - 1 = 0) ↔ ℓ % 30 ∈ ({1, 11, 19, 29} : Finset ℕ)) :=
  ⟨RH.Connect.BrandtGolden.no_golden_root_167, fun ℓ _ h5 => RH.Connect.OrderLadder.golden_root_iff_mod_thirty ℓ h5⟩

/-- **Items 52, 55, 134, 195, 249: counts of the framework.** -/
theorem counts :
    RH.Thesis.Framework.Constants.roots_E8 / RH.Thesis.Framework.Constants.H_167 = 4 ^ 2 ∧
      RH.Thesis.Framework.Constants.phi_F4 = 4 * RH.Thesis.Framework.Constants.Z_A ∧
      RH.Thesis.Framework.Cascade.e8CoxeterExponents.sum = 120 ∧
      ((167 % 4 = 3 ∧ 263 % 4 = 3) ∧ (197 % 4 = 1 ∧ 349 % 4 = 1)) ∧
      RH.Thesis.Framework.Constants.Z_A ^ 2 = 144 :=
  ⟨RH.Thesis.Framework.Constants.roots_per_curve, RH.Thesis.Framework.Constants.phi_F4_eq_sigma1_ZA,
    RH.Thesis.Framework.Cascade.e8_coxeter_sum, RH.Thesis.Framework.Brandt.tower_mod4_split,
    RH.Thesis.Framework.Substrate.Ch4.cavity_144⟩

/-- **Items 89, 168: the two shells and the fourth moment 144.** -/
theorem e8_wire :
    (RH.Connect.E8Fold.roots.countP (fun v => decide (RH.Connect.E8Fold.ip v (RH.Connect.E8Fold.goldE8 *ᵥ v) = 0)) = 120) ∧
      ∀ x ∈ RH.Thesis.PackingE8.e8RootsDbl,
        ∑ y ∈ RH.Thesis.PackingE8.e8RootsDbl, (((∑ i, x i * y i : ℤ) : ℚ) / 4) ^ 4 = 144 :=
  ⟨RH.Connect.E8Fold.roots_G_count_zero_vendored, fun _ hx => RH.ThesisCh8.fourth_moment hx⟩

/-- **Items 76, 93, 97, 119, 120, 246, 273: the golden side.** -/
theorem golden_side :
    RH.ThesisCh4.HeckeLadder.OnGolden RH.ThesisCh4.HeckeLadder.B11 0 0 ∧
      (∀ q : ℤ, q ^ 2 - 3 * q + 1 = (q - 2) ^ 2 + (q - 2) - 1) ∧ 2 * Real.cos (π / 5) = goldenRatio ∧
      goldenRatio ^ 2 - √2 ^ 2 = goldenRatio⁻¹ ∧ 1 + jacobiSym (-4) 167 = 0 ∧ 1 + jacobiSym (-3) 167 = 0 ∧
      (√3 - 1) ^ 2 / (3 + 1) = 1 - 1 / cosh (RH.BoostRotation.rapidity 3) :=
  ⟨RH.ThesisCh4.HeckeLadder.golden_hecke_table.2.2.2.1, RH.ThesisCh4.weyl_shift, Thermo47.two_cos_pi_div_five,
    RH.ThesisCh4.wick_magic_gap, RH.ThesisCh4.Small.elliptic_167.1, RH.ThesisCh4.Small.elliptic_167.2.1,
    RH.GapSurvival.gap_floor_eq (by norm_num)⟩

/-- **Item 248: the Landau derivative is the Hashimoto factor.** -/
theorem landau {R : Type*} [CommRing R] (ρ lam : R) :
    3 * ρ - 3 * lam * ρ ^ 2 + 6 * ρ ^ 3 = 3 * ρ * (1 - lam * ρ + 2 * ρ ^ 2) :=
  Framework.Substrate.HagedornGibbsBias.hp_landau_derivative ρ lam

/-- **Items 268, 269: α's fixed point and the backbones.** -/
theorem alpha_backbones :
    (∃ β : ℝ, 3 < β ∧
      β = ((RH.AlphaDigits.NB6 - RH.AlphaDigits.bFrust : ℤ) : ℝ) +
        (RH.GapSurvival.BR * (β • (1 : Matrix (Fin 15) (Fin 15) ℝ) - RH.GapSurvival.BR)⁻¹).trace + RH.AlphaDigits.delta) ∧
      RH.Thesis.Framework.Constants.σ 4 - (RH.Thesis.Framework.Constants.S : ℤ) = 273 ∧
      RH.Thesis.Framework.Constants.σ 3 * 54 = 1836 ∧
      RH.Thesis.Framework.Constants.NB₆ - (RH.Thesis.Framework.Constants.β₀ : ℤ) = 133 ∧
      RH.Thesis.Framework.Constants.σ 2 + (RH.Thesis.Framework.Constants.L₈ : ℤ) = 97 := by
  obtain ⟨β, h3, heq, -⟩ := RH.AlphaDigits.alpha_theorem
  exact ⟨⟨β, h3, heq⟩, RH.Thesis.Framework.Constants.pion_backbone, RH.Thesis.Framework.Constants.proton_backbone,
    RH.Thesis.Framework.Constants.higgs_backbone, RH.Thesis.Framework.Constants.z_boson_backbone⟩

end RH.ThesisCh5.Wires3
