import Mathlib
import Vendor.Nov01.RicciBrandt.BrandtMatrix167
import Vendor.Whole.Nov01.E8Theta
import Vendor.Nov01.E8Arithmetic
import Vendor.Whole.Oct30.Lucas
import Vendor.Nov03.FillM8
import Vendor.Whole.Nov17.ThesisFinalX15SelfEnergySynthesis.YMClosure.FourLevelPackage
import Vendor.Whole.Dec31.ThesisCh4.Signatures
import Vendor.Whole.Dec31.ThesisCh4.Substrate

/-!
# Tom's thesis Lean for chapter 4, joined to the tree

Tom, 2026-12-31: "why are we doing certs vs. joining in lean". The chapter's own Lean is
`intake/raw/thesis_lean_framework/Framework`: `Bedrock/Constants.lean` (the framework integers), `Substrate/Ch4/*`
(63 theorems on the cell, the (3, 4, 5) triangle, the BPT orbits, the collective closure, the tower), and the chapter-4
Brandt files `Brandt/CrossLevelAtkinLehner.lean`, `Brandt/LevelSignatureTower.lean`, `Brandt/FourLevelPackage.lean`.
There they close by `native_decide` or `by sage` (a `sorry`), and the integers are hard-coded `abbrev`s. Here each is
stated under his name and **grounded in the tree's objects**:

* **The walk counts are the traces of the tree's `B₂(167)`** (`σ k := tr B167^k`, `σ_values`), and `NB₆` is the tree's
  non-backtracking count (`NB₆_eq`, from `nb6_is_144`).
* **The framework integers are the tree's invariants.** `n_c = 3` is the photon eigenvalue of `B₂(167)` (`n_c_photon`);
  `H_167 = 15`, `H_197 = 17` are the dimensions of the tree's good level certificates (`H_167_cert`, `H_197_cert`);
  `β₀ = 11` is the number of Fricke-fixed cells and `h(−167)` (`β₀_fricke`); `N₊ = 13 = (H + tr W)/2` (`N_plus_fricke`);
  `S = 5` is the golden discriminant and the extremality `1/(d − 3) = 1/S ⇔ d = 8` (`S_golden`); `roots_E8 = 240` is
  the tree's E₈ root count (`roots_E8_card`), `h_E8 = 30` the order of its Coxeter element (`h_E8_order`), `L₈ = 47` the
  Lucas number (`L₈_lucas`), `Z_A·Z_B = 72 = tr B₃(167)²` (`Z_A_mul_Z_B_trace`).
* **His cross-identities**, all proved (none `by sage`).
* **`Substrate/Ch4`**, every theorem under his name, with the joins: `area_doubled_unique` (his docstring's "unique", proved
  over all integer triangles, `Cascade.three_four_five`), `golden_unique_real` (`Substrate.golden_extremality_iff`).
* **The cross-level Atkin–Lehner table is the Fricke data of the tree's certificates** (`alTable_from_fricke`): `N₊`, `N₋`,
  `Tr U_p` at 167, 197, 263, 349 come from `fixCount` of `c167, c197, c263, c349`; so his tower chords (orbit-a `24`,
  orbit-b `56`, genus `80`) and the class-number chord `48` (`class_number_chord`, there `by sage`) are theorems about the
  certificates, and `Framework.FrameworkLevel.classNumber` is the dimension of a good certificate at each level
  (`classNumber_cert`).

The readings in his docstrings (forces, masses, `α⁻¹`) are his; here they are only the integers' sources.
-/

namespace RH.Thesis.Framework.Constants

open Matrix RH.Thesis.Framework.Brandt

/-! ## A. Walk counts, from the matrix -/

/-- `σ_k = tr B₂(167)^k`, defined from the tree's matrix. -/
def σ (k : ℕ) : ℤ := (B167 ^ k).trace

theorem σ_values : σ 1 = 4 ∧ σ 2 = 50 ∧ σ 3 = 34 ∧ σ 4 = 278 ∧ σ 5 = 284 ∧ σ 6 = 1844 := by
  simp only [σ, pow_one]
  exact ⟨b167_trace, b167_sq_trace, b167_cube_trace, b167_four_trace, b167_five_trace, b167_six_trace⟩

/-- `NB₆ = σ₆ − 10σ₄ + 24σ₂ − 8·15`, the non-backtracking six-walks. -/
def NB₆ : ℤ := σ 6 - 10 * σ 4 + 24 * σ 2 - 8 * 15

theorem NB₆_eq : NB₆ = 144 := by
  have := nb6_is_144
  simp only [NB₆, σ]
  linarith

/-! ## B. The framework integers, each with its source in the tree -/

abbrev n_c : ℕ := 3
abbrev b : ℕ := 7
abbrev β₀ : ℕ := 11
abbrev Z_A : ℕ := 12
abbrev Z_B : ℕ := 6
abbrev S : ℕ := 5
abbrev H_167 : ℕ := 15
abbrev rank_E8 : ℕ := 8
abbrev roots_E8 : ℕ := 240
abbrev dim_F4 : ℕ := 52
abbrev dim_G2 : ℕ := 14
abbrev dim_E6 : ℕ := 78
abbrev dim_E7_fund : ℕ := 56
abbrev h_E8 : ℕ := 30
abbrev n_e : ℕ := 107
abbrev L₈ : ℕ := 47
abbrev N_plus : ℕ := 13
abbrev H_197 : ℕ := 17
abbrev phi_F4 : ℕ := 48

/-- `n_c = 3` is the photon eigenvalue: every row of `B₂(167)` sums to `n_c` (the degree `2 + 1` of the isogeny graph). -/
theorem n_c_photon : B167 *ᵥ (fun _ => (1 : ℤ)) = fun _ => (n_c : ℤ) := by decide +kernel

/-- `H_167 = 15` is the number of supersingular classes at 167: the dimension of the tree's good certificate. -/
theorem H_167_cert : ∃ c : RH.FillM8.BrandtCert H_167, c.Good 167 := ⟨RH.FillM8.c167, RH.FillM8.good167⟩

/-- `H_197 = 17`, likewise at 197. -/
theorem H_197_cert : ∃ c : RH.FillM8.BrandtCert H_197, c.Good 197 := ⟨RH.FillM8.c197, RH.FillM8.good197_vendored⟩

/-- `β₀ = 11` is the number of Fricke-fixed cells at 167 and the class number `h(−167)` (`12·H(167) = 132`). -/
theorem β₀_fricke :
    RH.ThesisCh4.Cascade.fixCount RH.FillM8.c167 = β₀ ∧ RH.Gross23.hurwitz12 167 = 12 * β₀ := by
  constructor <;> decide +kernel

/-- `N₊ = 13 = (H + tr W)/2`, the dimension of the Fricke `+1` space at 167. -/
theorem N_plus_fricke : 2 * N_plus = H_167 + RH.ThesisCh4.Cascade.fixCount RH.FillM8.c167 := by decide +kernel

/-- `S = 5` is the discriminant of the golden polynomial `T² + T − 1`, and the extremality ratio `1/(d − 3)` equals
`1/S` exactly at `d = 8`. -/
theorem S_golden : (1 : ℤ) ^ 2 + 4 * 1 = S ∧
    ∀ d : ℕ, 4 ≤ d → (1 / ((d : ℝ) - 3) = 1 / (S : ℝ) ↔ d = 8) := by
  refine ⟨by norm_num, fun d hd => ?_⟩
  have := RH.ThesisCh4.golden_extremality_iff hd
  simpa using this

/-- `roots_E8 = 240`: the tree's E₈ roots. -/
theorem roots_E8_card : RH.Thesis.PackingE8.e8RootsDbl.card = roots_E8 := RH.Thesis.PackingE8.e8RootsDbl_card

/-- `h_E8 = 30`: the order of the tree's E₈ Coxeter element. -/
theorem h_E8_order : orderOf RH.Connect.E8Arithmetic.coxE8 = h_E8 := RH.Connect.E8Arithmetic.coxE8_orderOf_vendored

/-- `L₈ = 47`: the eighth Lucas number. -/
theorem L₈_lucas : lucas 8 = L₈ := by decide

/-- `Z_A · Z_B = 72 = tr B₃(167)²`. -/
theorem Z_A_mul_Z_B_trace : (B3_167 ^ 2).trace = Z_A * Z_B := by rw [b3_167_sq_trace]; rfl

/-! ## C. His cross-identities, proved -/

theorem Z_A_eq_nc_times : Z_A = n_c * (n_c + 1) := by decide
theorem Z_B_eq_nc_factorial : Z_B = Nat.factorial n_c := by decide
theorem Z_A_mul_Z_B : Z_A * Z_B = 72 := by decide
theorem NB₆_eq_Z_A_sq : NB₆ = (Z_A : ℤ) ^ 2 := by rw [NB₆_eq]; norm_num
theorem cavity_backbone : NB₆ - (b : ℤ) = 137 := by rw [NB₆_eq]; norm_num
theorem higgs_backbone : NB₆ - (β₀ : ℤ) = 133 := by rw [NB₆_eq]; norm_num
theorem proton_backbone : σ 3 * 54 = 1836 := by rw [σ_values.2.2.1]; norm_num
theorem pion_backbone : σ 4 - (S : ℤ) = 273 := by rw [σ_values.2.2.2.1]; norm_num
theorem z_boson_backbone : σ 2 + (L₈ : ℤ) = 97 := by rw [σ_values.2.1]; norm_num
theorem dim_G2_eq_two_b : dim_G2 = 2 * b := by decide
/-- `dim G₂ = 14 = H_167 − 1`, the genus of `X₀(167)` (one less than the number of supersingular classes). -/
theorem dim_G2_eq_genus : dim_G2 = H_167 - 1 := by decide
theorem β₀_from_orbit_b : σ 3 - 27 + 4 = (β₀ : ℤ) := by rw [σ_values.2.2.1]; norm_num
theorem n_e_forced : Z_A * n_c ^ 2 - 1 = n_e := by decide
theorem H_167_split : H_167 = 1 + 2 + 12 := by decide
theorem roots_per_curve : roots_E8 / H_167 = 4 ^ 2 := by decide
theorem isotropy : roots_E8 / rank_E8 = h_E8 := by decide
theorem N_plus_eq_ZA_plus_1 : N_plus = Z_A + 1 := by decide
theorem H_197_from_H167 : H_197 = H_167 + 2 := by decide
theorem phi_F4_eq_sigma1_ZA : phi_F4 = 4 * Z_A := by decide
theorem dim_E7_fund_eq_rank_b : dim_E7_fund = rank_E8 * b := by decide
theorem det_A_factored : (768 : ℤ) = phi_F4 * 4 ^ 2 := by decide

end RH.Thesis.Framework.Constants

namespace RH.Thesis.Framework.Substrate.Ch4

open RH.Thesis.Framework.Constants

/-! ## §4.1.2 Golden extremality (`GoldenExtremality.lean`) -/

def extremalityDisc (d : ℕ) : ℕ := d - 3
def spinCount (d : ℕ) : ℕ := (d - 2) / 2

theorem golden_unique : extremalityDisc 8 = 5 ∧ extremalityDisc 5 ≠ 5 ∧ extremalityDisc 16 ≠ 5 ∧
    extremalityDisc 24 ≠ 5 ∧ extremalityDisc 32 ≠ 5 := by decide
/-- **The join:** over `ℝ`, the extremality ratio is `1/5` exactly at `d = 8`, for every `d ≥ 4`. -/
theorem golden_unique_real (d : ℕ) (hd : 4 ≤ d) : 1 / ((d : ℝ) - 3) = 1 / 5 ↔ d = 8 :=
  RH.ThesisCh4.golden_extremality_iff hd
theorem golden_disc_eq_S : extremalityDisc 8 = S := by decide
theorem d5_disc_eq_q : extremalityDisc 5 = 2 := by decide
theorem spin_d8 : spinCount 8 = n_c := by decide
theorem spin_d16 : spinCount 16 = b := by decide
theorem spin_d24 : spinCount 24 = β₀ := by decide
theorem spin_d32 : spinCount 32 = n_c * S := by decide
theorem vertex_spin_d8 : 8 / 2 = spinCount 8 + 1 := by decide
theorem vertex_spin_d16 : 16 / 2 = spinCount 16 + 1 := by decide
theorem vertex_spin_d24 : 24 / 2 = spinCount 24 + 1 := by decide
theorem alpha_backbone : Z_A ^ 2 - b = 137 := by decide

/-! ## §4.3.5 The (3, 4, 5) triangle (`FCCPythagoras.lean`) -/

theorem pythagorean_345 : n_c ^ 2 + 4 ^ 2 = S ^ 2 := by decide
theorem area_eq_ZB : n_c * 4 / 2 = Z_B := by decide
theorem perimeter_eq_ZA : n_c + 4 + S = Z_A := by decide
theorem frustration_eq_b : Z_A - S = b := by decide
theorem fano_partition : n_c + 4 = b := by decide
theorem rank_E8_from_sigma1 : 2 * 4 = rank_E8 := by decide
theorem matter_prime : 2 * S + 1 = β₀ := by decide
theorem coxeter_E8 : 2 * Z_A + Z_B = 30 := by decide
theorem roots_E8_from_ZA : Z_A * (Z_A + 2 * 4) = roots_E8 := by decide
theorem half_ratio : Z_B * 2 = Z_A := by decide
theorem area_doubled_eq_perimeter : n_c * 4 = n_c + 4 + S := by decide
/-- **The join: "unique".** (3, 4, 5) is the only right triangle with integer sides whose doubled area is its perimeter,
over all integer triangles (`Cascade.three_four_five`). -/
theorem area_doubled_unique (a b c : ℤ) (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hp : a ^ 2 + b ^ 2 = c ^ 2)
    (hap : a * b = a + b + c) : a = 3 ∧ b = 4 ∧ c = 5 :=
  RH.ThesisCh4.Cascade.three_four_five a b c ha hab hc hp hap
theorem euler_cuboct : Z_A + (8 + Z_B) = 2 * Z_A + 2 := by decide
theorem face_split : 8 + Z_B = 14 := by decide
theorem plaquette_count : Z_A * 5040 = 60480 := by decide
theorem factorial_7 : (5040 : ℕ) = Nat.factorial 7 := by decide

/-! ## §4.1.5 BPT orbits (`BPTOrbits.lean`) -/

theorem bpt_r4_eq_sigma1 : (4 : ℤ) = σ 1 := by rw [σ_values.1]
theorem bpt_r9_eq_nc_sq : (9 : ℕ) = n_c ^ 2 := by decide
theorem orbit_gap : 9 - 1 = rank_E8 := by decide
theorem kepler_4 : 4 ^ 3 = 8 ^ 2 := by decide
theorem kepler_9 : 9 ^ 3 = 27 ^ 2 := by decide
theorem kepler_4_is_rank_E8 : (8 : ℕ) = rank_E8 := by decide
theorem kepler_9_is_nc_cubed : (27 : ℕ) = n_c ^ 3 := by decide
theorem period_at_4 : 8 + 1 = n_c ^ 2 := by decide
theorem period_at_9 : 27 + 1 = 4 * b := by decide
theorem period_ratio : 28 / 2 = 2 * b := by decide
theorem freq_retro_photon : (7 : ℕ) = b := by decide
theorem freq_pro_photon : (9 : ℕ) = n_c ^ 2 := by decide
theorem freq_retro_isco : (26 : ℕ) = 2 * 13 := by decide
theorem freq_pro_isco : (28 : ℕ) = 4 * b := by decide
theorem bpt_diff_nc : 4 - 1 = n_c := by decide

/-! ## §4.3.4 Collective closure (`CollectiveClosure.lean`) -/

theorem phase_period : Z_A ^ 2 - 1 = 143 := by decide
theorem phase_factored : (143 : ℕ) = β₀ * 13 := by decide
theorem coprime_3_143 : Nat.gcd n_c 143 = 1 := by decide
theorem photon_closure : Nat.lcm n_c 143 = 429 := by decide
theorem photon_factored : n_c * 143 = 429 := by decide
theorem electron_count : 4 * 107 = 428 := by decide
theorem one_short : 429 - 428 = 1 := by decide
theorem cavity_144 : Z_A ^ 2 = 144 := by decide

/-! ## §4.4.2 The tower (`TowerMcKay.lean`) -/

theorem dim_SU_at_nc : n_c ^ 2 - 1 = rank_E8 := by decide
theorem dim_SU_at_b : b ^ 2 - 1 = 48 := by decide
theorem dim_SU_at_beta0 : β₀ ^ 2 - 1 = 120 := by decide
theorem adj_SU4 : (n_c + 1) ^ 2 - 1 = H_167 := by decide
theorem adj_SU8 : (b + 1) ^ 2 - 1 = 63 := by decide
theorem adj_SU12 : (β₀ + 1) ^ 2 - 1 = 143 := by decide
theorem su4_branching : 1 + 14 = H_167 := by decide
theorem dim_G2_eq_2b : (14 : ℕ) = 2 * b := by decide
theorem leech_kissing : (196560 : ℕ) = roots_E8 * b * 9 * 13 := by decide
theorem barnes_wall : (4320 : ℕ) = roots_E8 * 18 := by decide
theorem h_E7 : Z_A + Z_B = 18 := by decide
theorem leech_multiplier : 196560 / roots_E8 = 819 := by decide
theorem multiplier_factors : (819 : ℕ) = b * 9 * 13 := by decide
/-- **The class-number chord, grounded:** `h(−167) + h(−788) + h(−263) + h(−1396) = 11 + 10 + 13 + 14 = 48`, from the tree's
Hurwitz class numbers. -/
theorem class_chord_48 :
    RH.Gross23.hurwitz12 167 / 12 + RH.Gross23.hurwitz12 788 / 12 + RH.Gross23.hurwitz12 263 / 12 +
      RH.Gross23.hurwitz12 1396 / 12 = 48 := by decide +kernel

end RH.Thesis.Framework.Substrate.Ch4

namespace RH.Thesis.Framework.Brandt

open RH.ThesisCh4.Cascade

/-! ## The cross-level Atkin–Lehner table (`CrossLevelAtkinLehner.lean`) -/

/-- A row of the cross-level Atkin–Lehner table: `(p, H, N₊, N₋, Tr)`. -/
structure ALRow where
  p : ℕ
  H : ℕ
  Nplus : ℕ
  Nminus : ℕ
  tr : ℤ
  deriving DecidableEq

/-- The four framework primes' Atkin–Lehner rows (his Sage-sourced table). -/
def alTable : List ALRow :=
  [⟨167, 15, 13, 2, 11⟩, ⟨197, 17, 11, 6, 5⟩, ⟨263, 23, 18, 5, 13⟩, ⟨349, 29, 18, 11, 7⟩]

theorem alTable_consistent :
    ∀ r ∈ alTable, r.Nplus + r.Nminus = r.H ∧ (r.Nplus : ℤ) - r.Nminus = r.tr := by decide

theorem alTable_primes : ∀ r ∈ alTable, Nat.Prime r.p := by
  intro r hr
  simp only [alTable, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> norm_num

/-- **The join: the table is the Fricke data of the tree's certificates.** `H` is the certificate's dimension, `Tr` the
number of Fricke-fixed cells, `N_± = (H ± Tr)/2` the dimensions of the Fricke eigenspaces. -/
theorem alTable_from_fricke :
    alTable = [⟨167, 15, (15 + fixCount RH.FillM8.c167) / 2, (15 - fixCount RH.FillM8.c167) / 2, fixCount RH.FillM8.c167⟩,
      ⟨197, 17, (17 + fixCount RH.FillM8.c197) / 2, (17 - fixCount RH.FillM8.c197) / 2, fixCount RH.FillM8.c197⟩,
      ⟨263, 23, (23 + fixCount RH.FillM8.c263) / 2, (23 - fixCount RH.FillM8.c263) / 2, fixCount RH.FillM8.c263⟩,
      ⟨349, 29, (29 + fixCount RH.ThesisCh4.c349) / 2, (29 - fixCount RH.ThesisCh4.c349) / 2,
        fixCount RH.ThesisCh4.c349⟩] := by
  decide +kernel

theorem hE7_is_Nplus_at_muon_and_tau : ∀ r ∈ alTable, (r.p = 263 ∨ r.p = 349) → r.Nplus = 18 := by decide
theorem Nminus_197_is_ZB : ∀ r ∈ alTable, r.p = 197 → r.Nminus = 6 := by decide
theorem alTable_traces : alTable.map (·.tr) = [11, 5, 13, 7] := by decide

/-! ## The four-level tower chords (`LevelSignatureTower.lean`), from the table -/

/-- **Orbit-a chord** `Σ N₋ = 2 + 6 + 5 + 11 = 24`. -/
theorem orbit_a_chord : (alTable.map (·.Nminus)).sum = 24 := by decide
/-- **Orbit-b chord** `Σ (N₊ − 1) = 12 + 10 + 17 + 17 = 56` (the `+1` space less the constants). -/
theorem orbit_b_chord : (alTable.map (fun r => r.Nplus - 1)).sum = 56 := by decide
/-- **Genus chord** `Σ (H − 1) = 14 + 16 + 22 + 28 = 80`. -/
theorem genus_chord : (alTable.map (fun r => r.H - 1)).sum = 80 := by decide
/-- **The class-number chord** (there `by sage`): `11 + 10 + 13 + 14 = 48`, the class numbers of the tree. -/
theorem class_number_chord :
    RH.Gross23.hurwitz12 167 / 12 + RH.Gross23.hurwitz12 788 / 12 + RH.Gross23.hurwitz12 263 / 12 +
      RH.Gross23.hurwitz12 1396 / 12 = 48 :=
  RH.Thesis.Framework.Substrate.Ch4.class_chord_48
/-- **The cross-level wiring** (there `by sage`): `h(−263) = N₊(167) = 13`. -/
theorem muon_class_number_is_vacuum_AL : RH.Gross23.hurwitz12 263 = 12 * ((15 + fixCount RH.FillM8.c167) / 2) := by
  decide +kernel
theorem tower_mod4_split : (167 % 4 = 3 ∧ 263 % 4 = 3) ∧ (197 % 4 = 1 ∧ 349 % 4 = 1) := by decide

end RH.Thesis.Framework.Brandt

namespace Framework.FrameworkLevel

/-- **`classNumber L` is the dimension of a good Brandt certificate of the tree at `primeOf L`**: 15, 17, 23, 29
supersingular classes at 167, 197, 263, 349. -/
theorem classNumber_cert (L : Framework.FrameworkLevel) :
    ∃ c : RH.FillM8.BrandtCert (classNumber L), c.Good (primeOf L) := by
  cases L
  · exact ⟨RH.FillM8.c167, RH.FillM8.good167⟩
  · exact ⟨RH.FillM8.c197, RH.FillM8.good197_vendored⟩
  · exact ⟨RH.FillM8.c263, RH.FillM8.good263⟩
  · exact ⟨RH.ThesisCh4.c349, RH.ThesisCh4.c349_good⟩

end Framework.FrameworkLevel
