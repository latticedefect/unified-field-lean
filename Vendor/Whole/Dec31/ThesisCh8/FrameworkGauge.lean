import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec31.ThesisCh8.Cell
import Vendor.Whole.Dec31.ThesisCh8.Lie
import Vendor.Whole.Dec31.ThesisCh8.Fano
import Vendor.Whole.Dec31.ThesisCh8.E8Moments
import Vendor.Whole.Dec31.ThesisCh8.Hecke
import Vendor.Whole.Dec30.ThesisCh8.Octonion
import Vendor.Nov01.E8Arithmetic

/-!
# Tom's thesis Lean for chapter 8, joined to the tree

The chapter's own Lean is `intake/raw/thesis_lean_framework/Framework`: `Substrate/{GaugeGroupFCC, GaugeGroupPhyslib,
G2AsOctonionAutomorphism, StabilizerDimensionChain, SU3Convergence, MagicSquareColumn, F4AsMatter, FanoOctonion}`,
`Brandt/{E8ColorDecomposition, RootSectorDecomposition, MatterBridgeHecke}`, `YangMills/BetaZeroFactorization` (the
`E8DecompositionF4G2` dimensions are already ported in `ThesisCh5/FrameworkPorts`, `RH.Thesis.Framework.Substrate.E8F4G2`).
There nearly every statement is an integer identity closed `by sage` (a `sorry`). Here each is stated **under his name**
and proved, and where the tree has the object the integer stands for, a companion `…_tree` theorem says so:

* the gluon count is `dim su(3)` (`su3_gluon_count_tree`, `RH.ThesisCh8.Sept.finrank_traceless`), the eight Gell-Mann
  matrices are independent (`gellmann_total_count_tree`), the Casimir `4/3` is `∑ (λ_a/2)²` (`casimir_tree`);
* the `2/3` is `cos²([111], [110])` (`projection_two_thirds_tree`); `|O_h| = 48 = 4·12 = 2·24` is the tree's point group,
  `F₄` roots and Hurwitz units (`oh_order_tree`);
* the root moment `2·4² + 112 = 144` is the fourth moment from every `E₈` root (`total_root_moment_tree`);
* `168 = |Aut(Fano)|` is `|GL(3, 𝔽₂)|` (`fano_aut_order_tree`) and the count of non-associative triples
  (`RH.ThesisCh8.assoc_counts`); the seven lines are the tree's `fanoLines`, three through each point;
* `β₀ = σ₃ − 27 + 4` is the orbit-b third power sum of `T₂` (`β₀_is_orbit_b_3walk_tree`);
* `120 = ∑` of the `E₈` exponents is the tree's `e8Exponents_sum_vendored`; `h(F₄) = 12 = 48/4` and `dim F₄ = 48 + 4`
  are the tree's `F₄` root count over its rank (`F4_tree`);
* the brandt-sector count `1·40 + 2·16 + 12·14 = 240` uses the degrees `1, 2, 12` of the factors of the tree's
  characteristic polynomial (`brandt_sector_correspondence_tree`).

**Corrections recorded in the docstrings.** `gauge_decomposition`: `12 = 8 + 4` as a `C₃`-representation (`Cell.lean`),
not `8 + 3 + 1` into irreducibles. `E8ColorDecomposition.spinor_16_split`: `16 = 2·8` is a dimension; the 16 of `SO(10)`
is the generation of `Dec30/ThesisCh8/Generations`.
-/

set_option autoImplicit false

open RH.Thesis.Framework.Constants

namespace RH.Thesis.Framework.Substrate.GaugeGroupFCC

/-- `8 + 3 + 1 = 12`. As a `C₃`-representation the twelve neighbours are `8 ⊕ 4` (`RH.ThesisCh8.Sept.invariant_dim`). -/
theorem gauge_decomposition : (8 : Nat) + 3 + 1 = 12 := by decide
theorem su3_gluon_count : (3 : Nat) ^ 2 - 1 = 8 := by decide
theorem su3_gluon_count_tree :
    Module.finrank ℂ (LinearMap.ker (Matrix.traceLinearMap (Fin 3) ℂ ℂ)) = 3 ^ 2 - 1 :=
  RH.ThesisCh8.Sept.finrank_traceless 3
theorem gellmann_total_count : (6 : Nat) + 2 = 8 := by decide
theorem gellmann_total_count_tree : LinearIndependent ℂ RH.ThesisCh8.Sept.gm ∧ Fintype.card (Fin 8) = 6 + 2 :=
  ⟨RH.ThesisCh8.Sept.gm_linearIndependent, rfl⟩
theorem casimir_fund_cross_mult : (4 : Nat) * 6 = 3 * 8 := by decide
theorem casimir_tree : ∑ a, RH.ThesisCh8.Sept.gm a * RH.ThesisCh8.Sept.gm a =
    (16 / 3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := RH.ThesisCh8.Sept.casimir_fund.1
theorem projection_two_thirds : (2 : Nat) * 6 = 3 * 4 := by decide
theorem projection_two_thirds_tree :
    ((RH.ThesisCh8.Sept.dot3 ![1, 1, 0] RH.ThesisCh8.Sept.diag : ℚ) ^ 2 /
      (RH.ThesisCh8.Sept.dot3 ![1, 1, 0] ![1, 1, 0] * RH.ThesisCh8.Sept.dot3 RH.ThesisCh8.Sept.diag RH.ThesisCh8.Sept.diag)
      = 2 / 3) := RH.ThesisCh8.Sept.two_thirds.2
theorem betaZero_nf3 : (11 : Nat) - 2 = 3 ^ 2 := by decide
theorem betaZero_nf6 : (11 : Nat) - 4 = 7 := by decide
theorem single_quark_triality : ¬ ((1 : Nat) % 3 = 0) := by decide
theorem baryon_triality : ((1 : Nat) + 1 + 1) % 3 = 0 := by decide
theorem meson_triality : ((1 : Nat) + 2) % 3 = 0 := by decide
theorem total_root_moment : (2 : Nat) * 4 ^ 2 + 112 = 144 := by decide
/-- The `144` is the fourth moment from every `E₈` root, and the `112` the roots at `60°` and `120°`. -/
theorem total_root_moment_tree {x : Fin 8 → ℤ} (hx : x ∈ RH.GluedGenus.e8RootsDbl) :
    ∑ y ∈ RH.GluedGenus.e8RootsDbl, (((∑ i, x i * y i : ℤ) : ℚ) / 4) ^ 4 = 2 * 4 ^ 2 + 112 := by
  rw [RH.ThesisCh8.fourth_moment hx]; norm_num
theorem in_plane_moment : (2 : Nat) * 4 ^ 2 = 32 := by decide
theorem confinement_cost_cross_plane : (144 : Nat) - 32 = 112 := by decide
theorem cross_plane_as_e7 : (112 : Nat) = 56 * 2 := by decide
theorem e7_fund_factor : (56 : Nat) = 8 * 7 := by decide
theorem oh_order_as_sigma1_ZA : (48 : Nat) = 4 * 12 := by decide
theorem oh_order_as_2O : (48 : Nat) = 2 * 24 := by decide
theorem oh_order_tree : RH.ThesisCh8.Sept.Oh.card = 4 * Z_A ∧
    RH.ThesisCh8.Sept.Oh.card = 2 * RH.ThesisCh8.hurw.card ∧ RH.ThesisCh8.Sept.Oh.card = RH.ThesisCh8.f4.card := by
  rw [RH.ThesisCh8.Sept.Oh_facts.1, RH.ThesisCh8.cards.1, RH.ThesisCh8.cards.2.2.1]; decide

end RH.Thesis.Framework.Substrate.GaugeGroupFCC

namespace RH.Thesis.Framework.Substrate.GaugeGroupPhyslib

theorem su3_dim_from_fin : Fintype.card (Fin 3) = 3 := by decide
theorem su2_dim_from_fin : Fintype.card (Fin 2) = 2 := by decide
theorem framework_gauge_total : (3 ^ 2 - 1 : Nat) + (2 ^ 2 - 1) + 1 = 12 := by decide
/-- `dim su(3) + dim su(2) + dim u(1) = 12`, with the first two the traceless matrices. -/
theorem framework_gauge_total_tree :
    Module.finrank ℂ (LinearMap.ker (Matrix.traceLinearMap (Fin 3) ℂ ℂ)) +
      Module.finrank ℂ (LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℂ ℂ)) + 1 = 12 := by
  rw [RH.ThesisCh8.Sept.finrank_traceless 3, RH.ThesisCh8.Sept.finrank_traceless 2]
  decide

end RH.Thesis.Framework.Substrate.GaugeGroupPhyslib

namespace RH.Thesis.Framework.Substrate.G2AsOctonionAutomorphism

theorem dim_G2_eq_two_b : dim_G2 = 2 * b := by decide
theorem fourteen_quadruple : (14 : ℕ) = 2 * b := by decide
theorem dim_G2_from_E8_decomp : (248 : ℕ) - dim_F4 - 26 * b = dim_G2 := by decide

end RH.Thesis.Framework.Substrate.G2AsOctonionAutomorphism

namespace RH.Thesis.Framework.Substrate.StabilizerDimensionChain

theorem coset_dim : (14 : Nat) - 8 = 6 := by decide
theorem coset_eq_triangle_area : (6 : Nat) = 3 * 4 / 2 := by decide
theorem gauge_total_dim : (8 : Nat) + 3 + 1 = 12 := by decide
theorem dimSU3_formula : (8 : Nat) = 3 ^ 2 - 1 := by decide
theorem dimSU2_formula : (3 : Nat) = 2 ^ 2 - 1 := by decide
theorem gellmann_decomposition : (6 : Nat) + 2 = 8 := by decide
theorem offdiag_eq_coset : (6 : Nat) = 14 - 8 := by decide
theorem diagonal_eq_rank : (2 : Nat) = 3 - 1 := by decide
theorem electroweak_dim : (3 : Nat) + 1 = 4 := by decide
theorem strong_electroweak_split : (8 : Nat) + (3 + 1) = 12 := by decide
theorem confinement_cost : (8 : Nat) * 14 = 112 := by decide
theorem confinement_factored : (112 : Nat) = 16 * 7 := by decide
theorem e8_fg_decomposition : (52 : Nat) + 14 + 26 * 7 = 248 := by decide
theorem f4_dim_factors : (52 : Nat) = 4 * 13 := by decide
theorem g2_dim_factors : (14 : Nat) = 2 * 7 := by decide
theorem bifundamental : (26 : Nat) * 7 = 182 := by decide
theorem f4_fundamental : (240 : Nat) - 214 = 26 := by decide

end RH.Thesis.Framework.Substrate.StabilizerDimensionChain

namespace RH.Thesis.Framework.Substrate.SU3Convergence

theorem route_gr : 3 ^ 2 - 1 = (8 : ℕ) := by decide
theorem route_algebra : 14 - 6 = (8 : ℕ) := by decide
theorem route_branching : 15 - 1 - 3 - 3 = (8 : ℕ) := by decide
theorem route_bdl : 3 ^ 2 - 1 = (8 : ℕ) := by decide
theorem route_gram : 32 / 4 = (8 : ℕ) := by decide
theorem route_mckay : (8 : ℕ) = 8 := rfl
theorem route_fano : 3 ^ 2 - 1 = (8 : ℕ) := by decide
theorem eight_is_rank_E8 : (8 : ℕ) = 2 ^ 3 := by decide
theorem color_count : (3 : ℕ) = 3 := rfl
theorem gauge_matter_partition : 3 + 4 = (7 : ℕ) := by decide
/-- The `3 + 4` is the tree's Fano plane: three lines through each point, four missing it. -/
theorem gauge_matter_partition_tree : ∀ p : Fin 7,
    (RH.Connect.Octavians.fanoLines.filter fun l => decide (p ∈ l)).length +
      (RH.Connect.Octavians.fanoLines.filter fun l => decide (p ∉ l)).length = 7 := fun p => by
  rw [(RH.ThesisCh8.fano_three_four p).1, (RH.ThesisCh8.fano_three_four p).2]
theorem gauge_equals_lattice : 3 ^ 2 - 1 = (8 : ℕ) := by decide

end RH.Thesis.Framework.Substrate.SU3Convergence

namespace RH.Thesis.Framework.Substrate.MagicSquareColumn

theorem magic_square_right_column : [dim_F4, dim_E6, 133, 248] = [52, 78, 133, 248] := by decide
theorem g2_below_column : dim_G2 = 14 := by decide
theorem freudenthal_ladder : [27, 56, 133, 248] = [27, 56, 133, (248 : ℕ)] := by decide
theorem jordan_dim_27 : (27 : Nat) = 3 ^ 3 := by decide
theorem fts_dim_56 : (56 : Nat) = 8 * 7 := by decide
theorem cayley_dickson_dims : [1, 2, 4, 8] = [1, 2, 4, (2 : ℕ) ^ 3] := by decide
theorem mckay_binary_polyhedral : [24, 48, 120] = [2 * 12, 48, (120 : ℕ)] := by decide
theorem mckay_120_is_e8_exponent_sum : 1 + 7 + 11 + 13 + 17 + 19 + 23 + 29 = (120 : ℕ) := by decide
/-- The McKay orders on the tree's objects: `|2T| = 24` Hurwitz units, `|2O| = 48` (the `F₄` roots, the point group `O_h`),
`120 = ∑` of the `E₈` exponents. -/
theorem mckay_tree : RH.ThesisCh8.hurw.card = 24 ∧ RH.ThesisCh8.f4.card = 48 ∧ RH.ThesisCh8.Sept.Oh.card = 48 ∧
    ∑ m ∈ RH.Connect.E8Arithmetic.e8Exponents, m = 120 :=
  ⟨RH.ThesisCh8.cards.1, RH.ThesisCh8.cards.2.2.1, RH.ThesisCh8.Sept.Oh_facts.1,
    RH.Connect.E8Arithmetic.e8Exponents_sum_vendored.1⟩
theorem mckay_framework_readings : (48 : Nat) = 2 * 24 ∧ (24 : Nat) = 2 * 12 := by decide
/-- The triality corner `e₈ = tri(𝕆) ⊕ tri(𝕆) ⊕ 3(𝕆 ⊗ 𝕆)`: `28 + 28 + 3·64 = 248`, and without the factor 3 only `120`. -/
theorem triality_corner : 28 + 28 + 3 * 64 = (248 : ℕ) ∧ 28 + 28 + 64 = (120 : ℕ) := by decide

end RH.Thesis.Framework.Substrate.MagicSquareColumn

namespace RH.Thesis.Framework.Substrate.F4AsMatter

theorem dimF4_eq_two_fund : (52 : Nat) = 2 * 26 := by decide
theorem hVeeF4_eq_nc_squared : (9 : Nat) = 3 ^ 2 := by decide
theorem hF4_eq_Z_A : (12 : Nat) = 12 := rfl
theorem F4_rank_times_h_plus_one : (52 : Nat) = 4 * (12 + 1) := by decide
theorem rankF4_eq_sigma1 : (4 : Nat) = 4 := rfl
/-- On the tree's `F₄` (48 roots in rank 4): `dim = |Φ| + rank = 52` and the Coxeter number `h = |Φ|/rank = 12`. -/
theorem F4_tree : RH.ThesisCh8.f4.card + 4 = dim_F4 ∧ RH.ThesisCh8.f4.card / 4 = Z_A ∧
    RH.ThesisCh8.f4.card = 4 * (Z_A : ℕ) := by
  rw [RH.ThesisCh8.cards.2.2.1]; decide

end RH.Thesis.Framework.Substrate.F4AsMatter

namespace RH.Thesis.Framework.Substrate.FanoOctonion

theorem fano_incidence : (7 : ℕ) * 3 = 7 * 3 := rfl
theorem psl27_order : (168 : ℕ) = 168 := rfl
theorem fano_aut_order_factorization : (168 : ℕ) = rank_E8 * n_c * b := by decide
theorem fano_aut_eq_oct_times_b : (168 : ℕ) = 24 * b := by decide
theorem fano_lines_eq_b : RH.Connect.Octavians.fanoLines.length = b := by decide
theorem fano_points_per_line_eq_nc : ∀ l ∈ RH.Connect.Octavians.fanoLines, l.length = n_c := by decide
/-- `|Aut(Fano)| = |GL(3, 𝔽₂)| = 168`. -/
theorem fano_aut_order_tree : Nat.card (GL (Fin 3) (ZMod 2)) = rank_E8 * n_c * b := by
  rw [RH.ThesisCh8.Sept.card_GL32]; decide

end RH.Thesis.Framework.Substrate.FanoOctonion

namespace RH.Thesis.Framework.Brandt.E8ColorDecomposition

theorem c3_color_decomposition : (72 : ℕ) + 6 + 162 = roots_E8 := by decide
theorem neutral_from_E6 : dim_E6 - 6 = 72 := by decide
theorem neutral_eq_Z_A_mul_Z_B : (72 : ℕ) = Z_A * Z_B := by decide
theorem colored_eq_two_nc : (6 : ℕ) = 2 * n_c := by decide
theorem bifund_per_color : (162 : ℕ) / 6 = 27 := by decide
theorem bifund_eq_27_times_2nc : (162 : ℕ) = 27 * (2 * n_c) := by decide
theorem matter_space_27_split : (27 : ℕ) = 11 + 16 := by decide
/-- `16 = 2·8` is a dimension count; the `16` of `SO(10)` on the roots is `RH.ThesisCh8.gen16`. -/
theorem spinor_16_split : (16 : ℕ) = 2 * rank_E8 := by decide
theorem e6_so10_decomp : (27 : ℕ) = 1 + 10 + 16 := by decide
theorem seventytwo_not_a_duality : (40 + 32 = 72) ∧ (12 + 60 = 72) ∧ (72 = Z_A * Z_B) ∧ (60 ≠ 72) := by decide

end RH.Thesis.Framework.Brandt.E8ColorDecomposition

namespace RH.Thesis.Framework.Brandt.RootSectorDecomposition

theorem c3_root_split : 72 + 168 = 240 := by decide
theorem neutral_is_so10 : 40 + 16 + 16 = 72 := by decide
theorem three_e7_intersection : 40 + 96 + 66 + 38 = 240 := by decide
theorem three_e7_factorizations : (96 = 2 ^ 5 * 3) ∧ (66 = 2 * 3 * 11) ∧ (38 = 2 * 19) ∧ (40 = 2 ^ 3 * 5) := by decide
theorem time_photon_forward_backward : 19 + 19 = 38 := by decide
theorem brandt_sector_correspondence : 1 * 40 + 2 * 16 + 12 * 14 = 240 := by decide
/-- The multiplicities `1, 2, 12` are the degrees of the factors `X − 3`, `X² + X − 1`, `Q_b` of the characteristic
polynomial of the tree's `B₂(167)`. -/
theorem brandt_sector_correspondence_tree :
    RH.Connect.BrandtCharpoly.brandt167.charpoly = (Polynomial.X - 3) * (Polynomial.X ^ 2 + Polynomial.X - 1) * RH.ThesisCh4.qbZ ∧
    1 * 40 + 2 * 16 + 12 * 14 = 240 := ⟨RH.ThesisCh8.Sept.orbitB_hashimoto.1, by decide⟩
theorem coloured_per_orbitb_is_dim_g2 : 168 / 12 = 14 := by decide
theorem particle_table_total : 40 + 16 + 16 + 12 + 60 + 96 = 240 := by decide
theorem coloured_subdecomposition : 12 + 60 + 96 = 168 := by decide
theorem adjacency_row_sum_dark : 12 + 24 + 12 + 8 = 56 := by decide
theorem adjacency_row_sum_matter : 10 + 22 + 17 + 7 = 56 := by decide
theorem adjacency_row_sum_med_antidiag : 0 + 32 + 22 + 2 = 56 := by decide
theorem adjacency_row_sum_med_mixed : 8 + 24 + 14 + 10 = 56 := by decide
theorem adjacency_row_sum_time_axis : 0 + 16 + 22 + 18 = 56 := by decide
theorem adjacency_row_sum_time_spinor : 10 + 18 + 15 + 13 = 56 := by decide
theorem moment4_row_sum_dark : 56 + 48 + 24 + 16 = 144 := by decide
theorem moment4_row_sum_matter : 20 + 76 + 34 + 14 = 144 := by decide
theorem moment4_row_sum_med_antidiag : 0 + 64 + 76 + 4 = 144 := by decide
theorem moment4_row_sum_med_mixed : 16 + 48 + 60 + 20 = 144 := by decide
theorem moment4_row_sum_time_axis : 0 + 32 + 44 + 68 = 144 := by decide
theorem moment4_row_sum_time_spinor : 20 + 36 + 30 + 58 = 144 := by decide
/-- Every row sums to `56` and to `144` because the whole per-root profile is the same for every root. -/
theorem row_sums_tree {x : Fin 8 → ℤ} (hx : x ∈ RH.GluedGenus.e8RootsDbl) :
    (RH.GluedGenus.e8RootsDbl.filter fun y => ∑ i, x i * y i = 4).card = 56 ∧
    ∑ y ∈ RH.GluedGenus.e8RootsDbl, (((∑ i, x i * y i : ℤ) : ℚ) / 4) ^ 4 = 144 :=
  ⟨(RH.ThesisCh8.Sept.rows hx).1, (RH.ThesisCh8.Sept.rows hx).2.1⟩
theorem equivalence_principle_neutral_colored : Z_A * Z_B = 72 := by decide
theorem block_symmetry_NC_eq_CN : (Z_A * Z_B) ^ 2 = 5184 := by decide
theorem grand_total_bridge : roots_E8 * Z_A ^ 2 = 34560 := by decide

end RH.Thesis.Framework.Brandt.RootSectorDecomposition

namespace RH.Thesis.Framework.Brandt.MatterBridgeHecke

theorem myers_perry_spin_rank : (8 - 1) / 2 = 3 ∧ (16 - 1) / 2 = 7 ∧ (24 - 1) / 2 = 11 := by decide
theorem gluons_from_g2_stabilizer : (14 : Nat) - 6 = 8 := by decide
theorem matter_bridge_traces_extended :
    (93 : Nat) = 3 * 31 ∧ (222 : Nat) = 6 * 37 ∧ (37 : Nat) = 6 ^ 2 + 1 ∧ (41 : Nat) = 15 + 26 := by decide

end RH.Thesis.Framework.Brandt.MatterBridgeHecke

namespace RH.Thesis.Framework.YangMills.BetaZeroFactorization

theorem betaZero_factorization : n_c * β₀ = 11 * n_c := by decide
theorem β₀_eq_matter_prime : β₀ = 11 := rfl
theorem β₀_is_orbit_b_3walk : σ 3 - 27 + 4 = (β₀ : ℤ) := by rw [σ_values.2.2.1]; norm_num
/-- `σ₃ − 27 + 4` is the orbit-b third power sum of `T₂`: `tr B³ − 3³ − (golden cubes = −4)`. -/
theorem β₀_is_orbit_b_3walk_tree :
    RH.ThesisCh8.Sept.orbB3 RH.Connect.BrandtCharpoly.brandt167 2 0 1 = (β₀ : ℤ) := by
  have := RH.ThesisCh8.Sept.orbitB_power_sums.1
  simp only [Prod.mk.injEq] at this
  rw [this.2]; rfl
theorem six_readings_of_11 : β₀ = 11 ∧ L₈ - 36 = 11 ∧ Z_A * n_c - 25 = 11 := by decide

end RH.Thesis.Framework.YangMills.BetaZeroFactorization

namespace RH.ThesisCh8.Sept

/-- **Generalised pentagonal numbers** `GP(k) = k(3k − 1)/2` (#93): `7, 12, 15, 22, 57` at `k = −2, 3, −3, 4, −6`. -/
theorem pentagonal : (fun k : ℤ => k * (3 * k - 1) / 2) (-2) = 7 ∧ (fun k : ℤ => k * (3 * k - 1) / 2) 3 = 12 ∧
    (fun k : ℤ => k * (3 * k - 1) / 2) (-3) = 15 ∧ (fun k : ℤ => k * (3 * k - 1) / 2) 4 = 22 ∧
    (fun k : ℤ => k * (3 * k - 1) / 2) (-6) = 57 := by
  decide

end RH.ThesisCh8.Sept
