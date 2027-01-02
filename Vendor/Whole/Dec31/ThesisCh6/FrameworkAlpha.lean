import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec14.AlphaDigits.AlphaDigits
import Vendor.Whole.Dec31.ThesisCh4.FrameworkJoins

/-!
# Tom's thesis Lean for chapter 6 (`Framework/Alpha`), joined to the tree

**α from the 167 network: derived** (`RH.AlphaNetwork.alpha_from_network`, Tom 2026-12-31). Open: which invariant sits at which corner functional (§6.4.2), and the identification with the measured α⁻¹; the table was chosen with the value of 2018 in view, so its agreement with that value is no test. Tom, 2026-12-31: "why are we doing certs vs. joining in lean"; "the agent who read it
to do it". The chapter's own Lean is `thesis_final/lean/Framework/Alpha/*` (checked against `new-physics@df9e46f0c`, the
September text: the intake copy `intake/raw/thesis_lean_framework/Framework/Alpha` is byte-identical) with
`Brandt/WalkCountVector.lean`. There its theorems close by `native_decide` or `by sage` (a `sorry`), and its integers are
hard-coded `abbrev`s. Here every theorem is stated under his name, in his namespaces moved under `RH.Thesis.Framework`, and
where the statement is about `B₂(167)` it is **proved from the tree's theorems by name**:

* the walk counts and `NB₆` are the tree's (`RH.Thesis.Framework.Constants.σ`, `NB₆_eq`, from `nb6_is_144`);
* the digit system is `RH.AlphaDigits` (written fresh on 12-14 from the chapter): his `constraintA` is the tree's corner
  matrix (`constraintA_eq_cornerA`), his digits and right side are the tree's (`alphaVacuumDigits_eq`, `alphaRHS_eq`), his
  `alpha_digits_forced`, `alpha_digits_unique`, `det_constraintA_breached` are `digits_solve`, `digits_unique_int`,
  `det_cornerA`; his adjugate is the tree's `leftInv` (`constraintAdjugate_eq_leftInv`);
* the frustration `b = 7` is `|r² − 8|` with `r = −1` the trace of `B` on the tree's integer golden plane
  (`hashimoto_discriminant_golden`, from `RH.AlphaDigits.rGolden_eq`, `bFrust_eq`);
* `ResolventContraction` is his own standard proof (no `sorry`, no `native_decide`), kept as he wrote it; the full 15-pole
  map is the tree's (`full_contraction`, `RH.GapSurvival.contraction167_le`, and the window `RH.AlphaDigits.alpha_theorem`).

**Physics logic (the chapter's, §6.1–6.2).** `α⁻¹` is read as the fixed point of `β ↦ 137 + Tr[B(βI − B)⁻¹] + δ`: the
backbone `137 = 144 − 7` is the cavity (the closed six-step count `Tr T₆₄`) minus the frustration (the discriminant of the
golden Frobenius `X² + X + 2`), the resolvent is how much one flip leaks back through the lattice, and `δ` the base-240
digits. The map contracts because `β ≈ 137` is far above every pole: the photon at `3`, and by Deligne every other pole in
`[−2√2, 2√2]`. His reading of `132 = 12·11` as "the integers that select 167" is his; here `132 = 135 − 3` is the left end
of the interval minus the photon pole (`lipschitz_denom_interval`).
-/

set_option autoImplicit false

/-! ## `Framework/Alpha/Chapter6.lean` -/

namespace RH.Thesis.Framework.Alpha.Ch6

open RH.Thesis.Framework.Constants RH.Thesis.Framework.Brandt

/-- **`NB₆ = 144` from the real matrix** (his `nb6_from_matrix`): the tree's `nb6_is_144`. -/
theorem nb6_from_matrix :
    (B167 ^ 6).trace - 10 * (B167 ^ 4).trace + 24 * (B167 ^ 2).trace - 8 * 15 = 144 :=
  nb6_is_144

/-- **The cavity backbone `NB₆ − b = 137`**: the tree's `Constants.cavity_backbone`. -/
theorem backbone_137 : NB₆ - (b : ℤ) = 137 := RH.Thesis.Framework.Constants.cavity_backbone

/-- `NB₆ = Z_A²`. -/
theorem nb6_eq_za_sq : NB₆ = (Z_A : ℤ) ^ 2 := NB₆_eq_Z_A_sq

/-- The Hashimoto discriminant at the orbit-a trace: `(−1)² − 4·2 = −7`. -/
theorem hashimoto_discriminant : (1 : ℤ) ^ 2 - 4 * 2 = -7 := by decide

/-- **Grounded**: the orbit-a trace is the trace `r = −1` of `B₂(167)` on the tree's integer golden plane, and `b = |r² − 8|`
is `7` (`RH.AlphaDigits.rGolden_eq`, `bFrust_eq`). -/
theorem hashimoto_discriminant_golden :
    RH.AlphaDigits.rGolden ^ 2 - 4 * 2 = -7 ∧ RH.AlphaDigits.bFrust = (b : ℤ) := by
  rw [RH.AlphaDigits.rGolden_eq, RH.AlphaDigits.bFrust_eq]; decide

theorem b_positive : (b : ℕ) > 0 := by decide

/-- `NB₆ − |(−1)² − 4·2| = 137`, and the same with the tree's golden trace. -/
theorem backbone_is_walk_minus_disc :
    NB₆ - |((1 : ℤ) ^ 2 - 4 * 2)| = 137 ∧ NB₆ - |RH.AlphaDigits.rGolden ^ 2 - 8| = 137 := by
  rw [NB₆_eq, RH.AlphaDigits.rGolden_eq]; decide

theorem lipschitz_denom : (Z_A : ℕ) * β₀ = 132 := by decide

/-- The `132` of the Lipschitz constant `3/132²` is `135 − 3`: the left end of the interval `[135, 138]` minus the photon
pole `λ = 3` (the derivative of `3/(β − 3)` at `β = 135`). -/
theorem lipschitz_denom_interval : (135 : ℕ) - RH.Thesis.Framework.Constants.n_c = 132 := by decide

theorem contraction_rate : 3 * 1 = 3 ∧ 132 * 132 = 17424 ∧ 17424 / 3 = 5808 := by decide

theorem full_contraction_K_small : (252 : ℕ) < 10000 := by decide

/-- **Grounded**: the full 15-pole map has contraction constant at most `5/1936` on `β ≥ 135`
(`RH.GapSurvival.contraction167_le`), which is what his `full_contraction_K_small` stands for. -/
theorem full_contraction : RH.GapSurvival.contractionConst RH.GapSurvival.spec167 135 ≤ 5 / 1936 :=
  RH.GapSurvival.contraction167_le

theorem det_A_factorization_1 : (768 : ℤ) = 48 * 16 := by decide
theorem det_A_factorization_2 : (768 : ℤ) = (phi_F4 : ℤ) * σ 1 ^ 2 := by rw [σ_values.1]; decide
theorem det_A_factorization_3 : (768 : ℤ) = (n_c : ℤ) * 2 ^ (rank_E8 : ℕ) := by decide

/-- **Grounded**: `det A = −768` for the tree's corner matrix (`RH.AlphaDigits.det_cornerA`, an `LU` certificate). -/
theorem det_A : RH.AlphaDigits.cornerA.det = -((phi_F4 : ℤ) * σ 1 ^ 2) := by
  rw [RH.AlphaDigits.det_cornerA.1, σ_values.1]; decide

/-- The vacuum digits. -/
def alpha_digits : List ℤ := [1, -2, 16, -8, -97, 113, 35, -26]

/-- They are the tree's unique solution of `A·c = rhs`. -/
theorem alpha_digits_eq : alpha_digits = List.ofFn RH.AlphaDigits.digits := by decide

theorem digit_sum : alpha_digits.sum = 32 := by decide
theorem digit_sum_is_2_pow_S : (32 : ℕ) = 2 ^ (S : ℕ) := by decide
theorem even_parity_sum :
    alpha_digits[1]! + alpha_digits[3]! + alpha_digits[5]! + alpha_digits[7]! = 77 := by decide
theorem odd_parity_sum :
    alpha_digits[0]! + alpha_digits[2]! + alpha_digits[4]! + alpha_digits[6]! = -45 := by decide
theorem backbone_from_parity_sums : (H_167 : ℤ) + 77 + 45 = 137 := by decide
theorem base_is_roots_E8 : roots_E8 = 240 := by decide

/-- **`D₄(167) = 6σ₂ − 4H = 240`**, with `σ₂` the tree's two-step trace. -/
theorem D4_167_eq_roots_E8 : 6 * σ 2 - 4 * (H_167 : ℤ) = (roots_E8 : ℤ) := by rw [σ_values.2.1]; decide

theorem pythagorean_triple : (n_c : ℕ) ^ 2 + 4 ^ 2 = (S : ℕ) ^ 2 := by decide
theorem pythagorean_selfexp_bosonic : (n_c : ℕ) ^ (S : ℕ) = 243 := by decide
theorem pythagorean_selfexp_fermionic : (S : ℕ) ^ 4 = 625 := by decide

/-- `σ₃ · 54 = 1836` (the tree's `Constants.proton_backbone`). -/
theorem proton_backbone : σ 3 * 54 = (1836 : ℤ) := RH.Thesis.Framework.Constants.proton_backbone

theorem higgs_backbone : NB₆ - (β₀ : ℤ) = 133 := RH.Thesis.Framework.Constants.higgs_backbone
theorem cavity_shift_is_sigma1 : (β₀ : ℤ) - (b : ℤ) = σ 1 := by rw [σ_values.1]; decide
theorem weinberg_node : (n_c : ℤ) * (b : ℤ) ^ 2 = 147 := by decide
theorem pmns_denominator : (4 : ℕ) + 9 = N_plus := by decide
theorem saddle_shift : NB₆ - (b : ℤ) - (H_167 : ℤ) = 122 := by rw [NB₆_eq]; decide
theorem gravity_depth : 2 * (n_e : ℕ) = 214 := by decide
theorem electron_phi_depth : (Z_A : ℕ) * (n_c : ℕ) ^ 2 - 1 = n_e := n_e_forced
theorem renorm_rate_from_selection : (Z_A : ℕ) * β₀ = 132 := by decide

end RH.Thesis.Framework.Alpha.Ch6

/-! ## `Framework/Alpha/CavityBackbone.lean` (there `by sage`) -/

namespace RH.Thesis.Framework.Alpha.Cavity

open RH.Thesis.Framework.Constants

theorem cavity_backbone : NB₆ - (b : ℤ) = 137 := RH.Thesis.Framework.Constants.cavity_backbone
theorem nb6_eq_Z_A_sq : NB₆ = (Z_A : ℤ) ^ 2 := NB₆_eq_Z_A_sq
theorem higgs_from_same_cavity : NB₆ - (β₀ : ℤ) = 133 := RH.Thesis.Framework.Constants.higgs_backbone
theorem cavity_shift_difference : (β₀ : ℤ) - (b : ℤ) = σ 1 := by rw [σ_values.1]; decide

end RH.Thesis.Framework.Alpha.Cavity

/-! ## `DetAForced`, `DetAForcedMatrix`, `ConstraintDetBreached`, `ConstraintMatrixStructure`, `CapstoneRHS`,
`ResolventDecomposition`, `BekensteinAtVacuum` -/

namespace RH.Thesis.Framework.Alpha

open Matrix RH.Thesis.Framework.Constants

abbrev binaryOctahedralOrder : ℕ := 48
abbrev sigmaOneSquared : ℕ := 16
abbrev detAMagnitude : ℕ := 768

theorem detA_factorization : detAMagnitude = binaryOctahedralOrder * sigmaOneSquared := by decide
theorem seven_six_eight_eq_forty_eight_times_sixteen : (768 : ℕ) = 48 * 16 := by decide
theorem detA_factorization_color_rank : (768 : ℕ) = 3 * 2 ^ 8 := by decide
theorem rhs_g1 : (32 : ℕ) = 2 ^ 5 := by decide
theorem rhs_gm1 : (4 * 34 + 1) - 15 = 122 := by decide
theorem rhs_gp1 : (243 : ℕ) = 3 ^ 5 := by decide
theorem rhs_gpm1 : (625 : ℕ) = 5 ^ 4 := by decide
theorem rhs_regi : (145 : ℕ) = 144 + 1 := by decide
theorem rhs_imgi : (147 : ℕ) = 3 * 7 ^ 2 := by decide
theorem rhs_mod3a : (28 : ℕ) = 4 * 7 := by decide
theorem rhs_mod3b : (125 : ℕ) = 5 ^ 3 := by decide
theorem digit_parity_sum : (137 : ℕ) = 15 + 77 + 45 := by decide

/-- His explicit `8 × 8` constraint matrix (`DetAForcedMatrix.constraintA`). -/
def constraintA : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 1,  1,  1,  1,  1,  1,  1,  1;
     -1,  1, -1,  1, -1,  1, -1,  1;
      1,  2,  3,  4,  5,  6,  7,  8;
      1, -2,  3, -4,  5, -6,  7, -8;
      0, -1,  0,  1,  0, -1,  0,  1;
      1,  0, -1,  0,  1,  0, -1,  0;
      1,  0,  0,  1,  0,  0,  1,  0;
      0,  1,  0,  0,  1,  0,  0,  1]

/-- **His matrix is the tree's corner matrix**: column `k` is the eight corner functionals of `z^k`
(`RH.AlphaDigits.cornerA_eq`). -/
theorem constraintA_eq_cornerA : constraintA = RH.AlphaDigits.cornerA := RH.AlphaDigits.cornerA_eq.symm

def alphaVacuumDigits : Fin 8 → ℤ := ![1, -2, 16, -8, -97, 113, 35, -26]
def alphaRHS : Fin 8 → ℤ := ![32, 122, 243, -625, -145, -147, 28, -125]

theorem alphaVacuumDigits_eq : alphaVacuumDigits = RH.AlphaDigits.digits := rfl

/-- His right side is the tree's `rhs`, whose slots are named invariants read off `B₂(167)` (`RH.AlphaDigits.rhs_eq`). -/
theorem alphaRHS_eq : alphaRHS = RH.AlphaDigits.rhs := RH.AlphaDigits.rhs_eq.symm

/-- **`A·c = rhs`** (his `alpha_digits_forced`, there `native_decide`): `RH.AlphaDigits.digits_solve`. -/
theorem alpha_digits_forced : constraintA *ᵥ alphaVacuumDigits = alphaRHS := by
  rw [constraintA_eq_cornerA, alphaVacuumDigits_eq, alphaRHS_eq]; exact RH.AlphaDigits.digits_solve

def constraintAdjugate : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ -96, -480, -32, -96, -192,    0,  512,  256;
       96,   96, -64,   0, -192, -192,  256,  512;
      672,  -96, -64,   0,  192, -192, -512, -256;
      576,  576, -32,  96,  384,  192, -256, -512;
      288,  288,  32,  96,  192,  384, -512, -256;
       96,   96,  64,   0, -192,  192, -256, -512;
     -480,  -96,  64,   0, -192, -192,  512,  256;
     -384, -384,  32, -96,    0, -192,  256,  512]

/-- His adjugate is the tree's left inverse. -/
theorem constraintAdjugate_eq_leftInv : constraintAdjugate = RH.AlphaDigits.leftInv := rfl

/-- **`M·A = 768·I`** (there `native_decide`): `RH.AlphaDigits.leftInv_mul`. -/
theorem constraintA_left_inverse :
    constraintAdjugate * constraintA = (768 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  rw [constraintAdjugate_eq_leftInv, constraintA_eq_cornerA]; exact RH.AlphaDigits.leftInv_mul.1

/-- **The digits are the unique solution**: `RH.AlphaDigits.digits_unique_int`. -/
theorem alpha_digits_unique (c : Fin 8 → ℤ) (hc : constraintA *ᵥ c = alphaRHS) : c = alphaVacuumDigits := by
  rw [constraintA_eq_cornerA, alphaRHS_eq] at hc
  exact RH.AlphaDigits.digits_unique_int c hc

/-- His `Aq` (over `ℚ`). -/
def Aq : Matrix (Fin 8) (Fin 8) ℚ := constraintA.map (Int.cast : ℤ → ℚ)

/-- **`det A = −768`** (his `det_constraintA_breached`, there `LU` + `native_decide`): `RH.AlphaDigits.det_cornerA`. -/
theorem det_constraintA_breached : Aq.det = -768 := by
  have h := RH.AlphaDigits.cornerA_map_det
  rw [Aq, constraintA_eq_cornerA, h, RH.AlphaDigits.det_cornerA.1]; norm_num

/-- His `ck_from_walk_polynomials`; the tree's `RH.AlphaDigits.route_two` reads each slot off the matrix. -/
theorem ck_from_walk_polynomials :
    ([1, -2, 16, -8, -97, 113, 35, -26] : List ℤ)
      = [1, -2, 4 ^ 2, -(4 * 2), -(50 + 47), 4 * 34 + 1 - 2 * 3 * 4, 5 * 7, -2 * (3 * 4 + 1)] := by decide

theorem ck_parity_sums : (-2 + -8 + 113 + -26 : ℤ) = 77 ∧ (1 + 16 + -97 + 35 : ℤ) = -45 := by decide

theorem pythagorean_dos : (243 : ℤ) = 3 ^ 5 ∧ (-625 : ℤ) = -(5 ^ 4) ∧ (3 ^ 2 + 4 ^ 2 : ℕ) = 5 ^ 2 := by decide

theorem pfaffian_family :
    (621 : ℕ) = 3 ^ 3 * 23 ∧ (417 : ℕ) = 3 * 139 ∧ (139 : ℕ) = 144 - 5
      ∧ (45 : ℕ) = 3 * 15 ∧ (143 : ℕ) = 11 * 13 ∧ (429 : ℕ) = 3 * 143 := by decide

/-! ### `CapstoneRHS` -/

def alphaDigits : List ℤ := [1, -2, 16, -8, -97, 113, 35, -26]
theorem alpha_rhs_g1 : alphaDigits.sum = 32 := by decide
theorem alpha_rhs_gminus1 : (-1 : ℤ) - 2 - 16 - 8 + 97 + 113 - 35 - 26 = 122 := by decide
theorem alpha_rhs_gprime1 :
    (1 : ℤ) * 1 + 2 * (-2) + 3 * 16 + 4 * (-8) + 5 * (-97) + 6 * 113 + 7 * 35 + 8 * (-26) = 243 := by decide
theorem alpha_g1_power : (32 : ℕ) = 2 ^ 5 := by decide
theorem alpha_gprime1_power : (243 : ℕ) = 3 ^ 5 := by decide
def protonDigits : List ℤ := [37, -86, -37, 37, 119, 55, -120, 35]
theorem proton_rhs_g1 : protonDigits.sum = 40 := by decide
theorem proton_g1_framework : (40 : ℕ) = 8 * 5 := by decide
theorem proton_rhs_gminus1 : (-37 : ℤ) - 86 + 37 + 37 - 119 + 55 + 120 + 35 = 42 := by decide
theorem proton_gminus1_framework : (42 : ℕ) = 7 * 6 := by decide
def pionDigits : List ℤ := [32, -51, -116, 20, 13, -69, 82, 85]
theorem pion_rhs_g1 : pionDigits.sum = -4 := by decide

/-- The pion's `g(−1) = Σ (−1)^k c_k` is `−26`, the α digit `c₈` (chapter §6.10; his file left it open "needs convention
check"): with the tree's `gval`. -/
theorem pion_gminus1 :
    RH.AlphaDigits.gval (![32, -51, -116, 20, 13, -69, 82, 85] : Fin 8 → ℤ) (-1) = RH.AlphaDigits.digits 7 := by
  decide +kernel

theorem alpha_deepest_digit : alphaDigits.length = 8 := by decide
theorem pythagorean_selfexp_1 : (3 : ℕ) ^ 5 = 243 := by decide
theorem pythagorean_selfexp_2 : (5 : ℕ) ^ 4 = 625 := by decide
theorem alpha_rhs_total : (32 : ℤ) + 122 + 243 + (-625) + (-145) + (-147) + 28 + (-125) = -617 := by decide
theorem proton_backbone : (34 : ℕ) * 54 = 1836 := by decide
theorem pion_backbone : (278 : ℕ) - 5 = 273 := by decide
theorem higgs_backbone : (144 : ℕ) - 11 = 133 := by decide
theorem higgs_backbone_e7 : (133 : ℕ) = 7 * 19 := by decide
theorem z_backbone : (50 : ℕ) + 47 = 97 := by decide
theorem z_backbone_prime : Nat.Prime 97 := by norm_num

/-- **Grounded pion backbone**: `σ₄ − S = 273` with `σ₄` the tree's four-step trace (`Constants.pion_backbone`). -/
theorem pion_backbone_matrix : σ 4 - (S : ℤ) = 273 := RH.Thesis.Framework.Constants.pion_backbone

/-! ### `ResolventDecomposition` (there `by sage`); the sector identities themselves are in `ThesisCh6.Sectors` -/

theorem photon_denominator : (137 : ℕ) - 3 = 134 := by decide
theorem photon_denom_factors : (134 : ℕ) = 2 * 67 := by decide
theorem orbita_numerator : (2 : ℤ) - 137 = -135 := by decide
theorem orbita_denominator : (137 : ℕ) ^ 2 + 137 - 1 = 18905 := by decide
theorem orbita_denom_five : (18905 : ℕ) = 5 * 3781 := by decide
theorem orbita_num_factors : (135 : ℕ) = 5 * 27 := by decide
theorem backbone_above_photon : (3 : ℕ) < 137 := by decide
theorem resolvent_no_alpha_input : (134 : ℕ) + 18905 = 19039 := by decide
theorem golden_denom_five : (18905 : ℕ) = 5 * 3781 := by decide
theorem golden_denom_deep : (3781 : ℕ) = 19 * 199 := by decide
theorem golden_denom_framework : (18905 : ℕ) = 5 * 19 * 199 := by decide
theorem golden_denom_lucas_twin : (199 : ℕ) = 197 + 2 := by decide
theorem photon_denom_prime_factor : Nat.Prime 67 := by norm_num
theorem digit5_is_sigma2_plus_lucas : (50 : ℕ) + 47 = 97 := by decide

/-! ### `BekensteinAtVacuum` (there `by sage`) -/

abbrev sigma1_vacuum : ℕ := 4
abbrev bekensteinDenominator : ℕ := 4
theorem bekenstein_eq_inverse_sigma1 : bekensteinDenominator = sigma1_vacuum := rfl
theorem bekenstein_one_over_four : (1 : ℕ) * sigma1_vacuum = 1 * 4 := rfl

/-- **Grounded**: `σ₁ = tr B₂(167) = 4` (the tree's `b167_trace`). -/
theorem sigma1_eq_four : (sigma1_vacuum : ℤ) = σ 1 := by rw [σ_values.1]; rfl

end RH.Thesis.Framework.Alpha

/-! ## `Framework/Brandt/WalkCountVector.lean` (there `by sage`) -/

namespace RH.Thesis.Framework.Brandt.WalkCounts

open RH.Thesis.Framework.Constants RH.Thesis.Framework.Brandt

def nbVector : List ℕ := [4, 20, 18, 38, 60, 144]

theorem nb_vector_length : nbVector.length = 6 := by decide
theorem nb6_eq_Z_A_sq : (144 : ℤ) = (Z_A : ℤ) ^ 2 := by decide

/-- **Grounded (chapter §6.2.1)**: the entries are `Tr p_k(B₂(167))` for the Hecke recursion `p₀ = I`, `p₁ = B`,
`p_k = B p_{k−1} − 2 p_{k−2}`, i.e. `Tr T_{2^k}`: `p₂ = B² − 2`, `p₃ = B³ − 4B`, `p₄ = B⁴ − 6B² + 4`,
`p₅ = B⁵ − 8B³ + 12B`, `p₆ = B⁶ − 10B⁴ + 24B² − 8`, evaluated on the tree's traces (`Constants.σ_values`). -/
theorem nbVector_from_traces :
    nbVector = [(σ 1).toNat, (σ 2 - 2 * 15).toNat, (σ 3 - 4 * σ 1).toNat, (σ 4 - 6 * σ 2 + 4 * 15).toNat,
      (σ 5 - 8 * σ 3 + 12 * σ 1).toNat, (σ 6 - 10 * σ 4 + 24 * σ 2 - 8 * 15).toNat] := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := σ_values
  rw [h1, h2, h3, h4, h5, h6]; decide

end RH.Thesis.Framework.Brandt.WalkCounts

/-! ## `Framework/Alpha/ResolventContraction.lean`: his proof, as he wrote it (standard axioms already) -/

namespace RH.Thesis.Framework.Alpha

open Set Metric
open scoped NNReal

/-- The photon-sector reduction of the `α⁻¹` iteration: the photon pole of `Tr[B(βI − B)⁻¹]` plus `137`. The full
15-pole map is `RH.AlphaDigits.alphaFull`. -/
noncomputable def fIter (β : ℝ) : ℝ := 137 + 3 / (β - 3)

theorem fIter_mapsTo : MapsTo fIter (Icc 135 138) (Icc 135 138) := by
  rintro β ⟨hlo, hhi⟩
  have h3 : (132 : ℝ) ≤ β - 3 := by linarith
  have hpos : (0 : ℝ) < β - 3 := by linarith
  have hnn : (0 : ℝ) ≤ 3 / (β - 3) := div_nonneg (by norm_num) hpos.le
  have hle1 : 3 / (β - 3) ≤ 1 := by
    rw [div_le_one hpos]; linarith
  constructor
  · simp only [fIter]; linarith
  · simp only [fIter]; linarith

theorem fIter_dist_le {x y : ℝ} (hx : x ∈ Icc (135:ℝ) 138) (hy : y ∈ Icc (135:ℝ) 138) :
    dist (fIter x) (fIter y) ≤ (1 / 5808 : ℝ) * dist x y := by
  obtain ⟨hxlo, _⟩ := hx
  obtain ⟨hylo, _⟩ := hy
  have hx3 : (132 : ℝ) ≤ x - 3 := by linarith
  have hy3 : (132 : ℝ) ≤ y - 3 := by linarith
  have hxpos : (0 : ℝ) < x - 3 := by linarith
  have hypos : (0 : ℝ) < y - 3 := by linarith
  have hdiff : fIter x - fIter y = (-3) * (x - y) / ((x - 3) * (y - 3)) := by
    simp only [fIter]
    field_simp
    ring
  rw [Real.dist_eq, Real.dist_eq, hdiff]
  rw [abs_div, abs_mul, abs_mul]
  have hden : |x - 3| * |y - 3| = (x - 3) * (y - 3) := by
    rw [abs_of_pos hxpos, abs_of_pos hypos]
  rw [hden]
  have hdenpos : (0 : ℝ) < (x - 3) * (y - 3) := mul_pos hxpos hypos
  have hdenge : (17424 : ℝ) ≤ (x - 3) * (y - 3) := by
    calc (17424 : ℝ) = 132 * 132 := by norm_num
      _ ≤ (x - 3) * (y - 3) := mul_le_mul hx3 hy3 (by norm_num) (by linarith)
  rw [show |(-3 : ℝ)| = 3 by norm_num, div_le_iff₀ hdenpos]
  nlinarith [mul_nonneg (abs_nonneg (x - y)) (sub_nonneg.mpr hdenge), abs_nonneg (x - y)]

noncomputable def gIcc : ↥(Icc (135:ℝ) 138) → ↥(Icc (135:ℝ) 138) :=
  fun β => ⟨fIter β.1, fIter_mapsTo β.2⟩

theorem gIcc_contracting : ContractingWith (1 / 5808 : ℝ≥0) gIcc := by
  refine ⟨by norm_num, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro a b
  have h := fIter_dist_le a.2 b.2
  simp only [gIcc, Subtype.dist_eq]
  rw [show ((1 / 5808 : ℝ≥0) : ℝ) = 1 / 5808 by norm_num]
  exact h

theorem alpha_iteration_has_fixedPoint :
    ∃ β ∈ Icc (135:ℝ) 138, Function.IsFixedPt fIter β := by
  haveI : CompleteSpace ↥(Icc (135:ℝ) 138) := isClosed_Icc.isComplete.completeSpace_coe
  haveI : Nonempty ↥(Icc (135:ℝ) 138) := ⟨⟨135, by norm_num [Set.mem_Icc]⟩⟩
  set z := ContractingWith.fixedPoint gIcc gIcc_contracting with hz
  have hfix : gIcc z = z := ContractingWith.fixedPoint_isFixedPt gIcc_contracting
  refine ⟨z.1, z.2, ?_⟩
  show fIter z.1 = z.1
  simpa only [gIcc] using congrArg Subtype.val hfix

theorem alpha_fixedPoint_unique {β₁ β₂ : ℝ}
    (h₁ : β₁ ∈ Icc (135:ℝ) 138) (h₂ : β₂ ∈ Icc (135:ℝ) 138)
    (hf₁ : Function.IsFixedPt fIter β₁) (hf₂ : Function.IsFixedPt fIter β₂) : β₁ = β₂ := by
  haveI : CompleteSpace ↥(Icc (135:ℝ) 138) := isClosed_Icc.isComplete.completeSpace_coe
  haveI : Nonempty ↥(Icc (135:ℝ) 138) := ⟨⟨135, by norm_num [Set.mem_Icc]⟩⟩
  have key : (⟨β₁, h₁⟩ : ↥(Icc (135:ℝ) 138)) = ⟨β₂, h₂⟩ :=
    gIcc_contracting.fixedPoint_unique' (x := ⟨β₁, h₁⟩) (y := ⟨β₂, h₂⟩)
      (Subtype.ext hf₁) (Subtype.ext hf₂)
  exact congrArg Subtype.val key

/-- **The full map, not only the photon reduction** (his `open:full-resolvent-contraction` and
`open:fixed-point-value-is-numerical`): the tree's `RH.AlphaDigits.alpha_theorem` gives the unique fixed point of
`β ↦ (NB₆ − b) + Tr[B(βI − B)⁻¹] + δ` for `β > 3` inside a kernel-checked window of width `10⁻²¹`. -/
theorem alpha_full_fixedPoint :
    ∃ β : ℝ, 3 < β ∧
      β = ((RH.AlphaDigits.NB6 - RH.AlphaDigits.bFrust : ℤ) : ℝ) +
        (RH.GapSurvival.BR * (β • (1 : Matrix (Fin 15) (Fin 15) ℝ) - RH.GapSurvival.BR)⁻¹).trace +
          RH.AlphaDigits.delta ∧
      (137035999083999997850019 / 10 ^ 21 : ℝ) < β ∧ β < 137035999083999997850020 / 10 ^ 21 := by
  obtain ⟨β, h3, heq, -, hlo, hhi, -⟩ := RH.AlphaDigits.alpha_theorem
  exact ⟨β, h3, heq, hlo, hhi⟩

end RH.Thesis.Framework.Alpha
