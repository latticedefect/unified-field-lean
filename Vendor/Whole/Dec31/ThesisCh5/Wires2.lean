import Mathlib
import Vendor.Nov01.Connect167
import Vendor.Nov01.MassFormula
import Vendor.Nov01.RicciBrandt.BrandtMatrix167
import Vendor.Nov01.RicciBrandt.Ricci167
import Vendor.Whole.Dec14.Exchange167.Exchange167
import Vendor.Whole.Dec30.ThesisCh5.Network
import Vendor.Whole.Dec30.OpenEnd.SerreExchange
import Vendor.Whole.Dec31.ThesisCh4.FrameworkJoins3
import Vendor.Whole.Dec31.ThesisCh5.Wires
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 5 (September text): the wires, second batch — the network, Fricke, the Hecke algebra, the pencil

`dag/plans/2026-12-31_thesis_ch5_ch6_priorities.md` §2, in its order. Each theorem states the chapter's item and is proved by
the named tree theorem.

* **The network is the 2-isogeny graph** (items 6, 9): `B₂(167)[i, j]` counts the 2-isogenies from `E_i` to `E_j`, and row `i`
  is the factorisation of `Φ₂(j(E_i), Y)` over the supersingular `j`'s (`ThesisCh5.is_isogeny_graph`,
  `phi_two_correspondence`); the thesis's matrix, Sage's and the tree's are one (`same_matrix`,
  `FLT167.brandt167_eq_thesisB167`): `isogeny_graph`.
* **Its shape** (items 10, 12, 17, 18, 31, 33, 34, 176): rows sum to 3; `B ≠ Bᵀ`, with exactly the four asymmetric entries of the
  two chiral pairs `(0, 1)`, `(2, 11)`; the loops; detailed balance `π_i B_ij = π_j B_ji` with the Aut weights
  `m_i·|Aut_i| = 12` (`w = 2, 3` at `j = 1728, 0`, 1 at the other 13); Frobenius fixes 11 cells and swaps `(4 6)(7 8)`
  (`RicciBrandt`, `Exchange167`, `MassFormula`, `Connect167`): `network_shape`.
* **Fricke and Atkin–Lehner** (items 98, 170, 235, 240, 241, 261): `W` is an involution commuting with `B`; `W = +1` on the
  photon and orbit-b and `−1` on the golden pair (`Connect167.frobMat_sq`, `frobMat_comm`, `ThesisCh4.fricke_plus`,
  `fricke_minus`); `(N₊, N₋) = (13, 2), (11, 6), (18, 5), (18, 11)` at the four levels (`FrameworkJoins.alTable_from_fricke`):
  `fricke`.
* **The Hecke algebra** (items 101, 104, 136, 137, 217, 234): `T₂T₃ = T₃T₂`, `T₅T₇ = T₇T₅`, `T_{mn} = T_mT_n`,
  `T₂² = T₄ + 2`, regularity `q + 1`; `σ₁ … σ₆ = 4, 50, 34, 278, 284, 1844`; the orbit-b power sums `11`, `52`
  (`FrameworkJoins2`, `RicciBrandt`): `hecke_algebra`.
* **The pencil** (items 224, 229): `(I − uB + 2u²I)𝟏 = (1 − u)(1 − 2u)𝟏` (`Ricci167.pencil_photon_factor_167`), and every
  eigenvector of `B` is an eigenvector of the pencil with `1 − λu + 2u²` (`pencil_eigen_167`); Serre's averaged law
  `∫ −log(1 − 2√q cos θ u + qu²) dμ_q = ((q − 1)/2) log(1 − u²)` (`OpenEnd.SerreExchange.shells_averaged`): `pencil`.
-/

namespace RH.ThesisCh5.Wires2

open Matrix

/-! ## The isogeny graph and its shape -/

/-- **Items 6, 9: the network is the supersingular 2-isogeny graph at 167**, and the thesis's matrix is the tree's. -/
theorem isogeny_graph :
    (∀ i j : Fin 15, RH.Thesis.Framework.Brandt.B167 i j =
      ((Finset.univ.filter fun l => RH.Thesis.FLT167.isoNbr i l = j).card : ℤ)) ∧
    (∀ i : Fin 15, ModularCurve.fibrePoly ModularCurve.phiTwo (RH.Thesis.FLT167.ssJ i) =
      ∏ j, (Polynomial.X - Polynomial.C (RH.Thesis.FLT167.ssJ j)) ^ (RH.Thesis.Framework.Brandt.B167 i j).toNat) ∧
    RH.Thesis.Ramanujan167.brandt167 = RH.Thesis.Framework.Brandt.B167 ∧
    RH.Thesis.GoldenFive.brandt167 = RH.Thesis.Framework.Brandt.B167 :=
  ⟨RH.ThesisCh5.is_isogeny_graph, RH.ThesisCh5.phi_two_correspondence, RH.ThesisCh5.same_matrix.1,
    RH.ThesisCh5.same_matrix.2⟩

/-- **Items 10, 12, 18, 31, 33, 34, 176: the shape of the network.** -/
theorem network_shape :
    RH.Thesis.Framework.Brandt.B167 *ᵥ (fun _ => (1 : ℤ)) = (fun _ => (3 : ℤ)) ∧
    RH.Thesis.Framework.Brandt.B167 ≠ RH.Thesis.Framework.Brandt.B167.transpose ∧
    (RH.Thesis.Framework.Brandt.B167 0 1 = 2 ∧ RH.Thesis.Framework.Brandt.B167 1 0 = 1) ∧
    (RH.Thesis.Framework.Brandt.B167 11 2 = 3 ∧ RH.Thesis.Framework.Brandt.B167 2 11 = 1) ∧
    (∀ i j, RH.Thesis.Framework.Brandt.B167 i j ≠ RH.Thesis.Framework.Brandt.B167 j i ↔
      (i, j) ∈ ({(0, 1), (1, 0), (2, 11), (11, 2)} : Finset (Fin 15 × Fin 15))) ∧
    (∀ i j, RH.Exchange167.pi167 i * RH.Thesis.Framework.Brandt.B167 i j =
      RH.Exchange167.pi167 j * RH.Thesis.Framework.Brandt.B167 j i) ∧
    (∀ i, RH.Thesis.Ramanujan167.mass167 i * RH.Thesis.PackingMass.aut167 i = 12) ∧
    (RH.Exchange167.w 0 = 2 ∧ RH.Exchange167.w 11 = 3 ∧ (Finset.univ.filter fun i => RH.Exchange167.w i = 1).card = 13) ∧
    (Finset.univ.filter fun r => RH.Thesis.Ramanujan167.frob167 r = r).card = 11 ∧
    (RH.Thesis.Ramanujan167.frob167 4 = 6 ∧ RH.Thesis.Ramanujan167.frob167 6 = 4 ∧ RH.Thesis.Ramanujan167.frob167 7 = 8 ∧
      RH.Thesis.Ramanujan167.frob167 8 = 7) :=
  ⟨RH.Thesis.Framework.Brandt.b167_photon_eigenvector, RH.Thesis.Framework.Brandt.b167_not_symmetric,
    RH.Thesis.Framework.Brandt.b167_chiral_1728, RH.Thesis.Framework.Brandt.b167_chiral_0, RH.Exchange167.chiral_two,
    RH.Exchange167.detailed_balance_two, RH.Thesis.PackingMass.mass_aut167_vendored,
    ⟨RH.Exchange167.w_census.1, RH.Exchange167.w_census.2.1, RH.Exchange167.w_census.2.2.1⟩,
    RH.Thesis.FLT167.card_frob167_fixed, RH.Thesis.FLT167.frob167_swaps⟩

/-! ## Fricke and Atkin–Lehner -/

/-- **Items 98, 170, 235, 240, 241, 261: Fricke.** The Frobenius matrix is an involution commuting with `B`; `W = +1` on the
photon and orbit-b and `−1` on the golden pair; the four levels' Atkin–Lehner table is the certificates' Fricke data. -/
theorem fricke :
    RH.Thesis.FLT167.frobMat * RH.Thesis.FLT167.frobMat = 1 ∧
    RH.Thesis.FLT167.frobMat * RH.Thesis.Ramanujan167.brandt167 = RH.Thesis.Ramanujan167.brandt167 * RH.Thesis.FLT167.frobMat ∧
    RH.ThesisCh4.Wmat * (RH.Connect.BrandtCharpoly.brandt167 * RH.Connect.BrandtCharpoly.brandt167 +
      RH.Connect.BrandtCharpoly.brandt167 - 1) =
      RH.Connect.BrandtCharpoly.brandt167 * RH.Connect.BrandtCharpoly.brandt167 + RH.Connect.BrandtCharpoly.brandt167 - 1 ∧
    RH.ThesisCh4.Wmat * ((RH.Connect.BrandtCharpoly.brandt167 - 3 • 1) *
      RH.Connect.BrandtCharpoly.evalMat RH.Connect.BrandtCharpoly.qbCoeffs RH.Connect.BrandtCharpoly.brandt167) =
      -((RH.Connect.BrandtCharpoly.brandt167 - 3 • 1) *
        RH.Connect.BrandtCharpoly.evalMat RH.Connect.BrandtCharpoly.qbCoeffs RH.Connect.BrandtCharpoly.brandt167) ∧
    RH.Thesis.Framework.Brandt.alTable.map (·.tr) = [11, 5, 13, 7] :=
  ⟨RH.Thesis.FLT167.frobMat_sq, RH.Thesis.FLT167.frobMat_comm, RH.ThesisCh4.fricke_plus, RH.ThesisCh4.fricke_minus,
    RH.Thesis.Framework.Brandt.alTable_traces⟩

/-! ## The Hecke algebra -/

open RH.Thesis.Framework.Brandt in
/-- **Items 101, 104, 136, 137, 217, 234: the Hecke algebra at 167.** -/
theorem hecke_algebra :
    B167 * B3_167 = B3_167 * B167 ∧ B5_167 * B7_167 = B7_167 * B5_167 ∧ B15_167 = B3_167 * B5_167 ∧
      B14_167 = B167 * B7_167 ∧ B167 ^ 2 = B4_167 + (2 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ) ∧
      B5_167 *ᵥ (fun _ => (1 : ℤ)) = (fun _ => (6 : ℤ)) ∧ B7_167 *ᵥ (fun _ => (1 : ℤ)) = (fun _ => (8 : ℤ)) ∧
      (B167 ^ 3).trace - 27 + 4 = 11 ∧ (B167 ^ 5).trace - 243 + 11 = 52 ∧
      RH.Thesis.Framework.Constants.σ 1 = 4 ∧ RH.Thesis.Framework.Constants.σ 6 = 1844 :=
  ⟨t2_t3_commute, t5_t7_commute, t15_eq_t3_mul_t5, t14_eq_t2_mul_t7, t2_sq_eq_t4_plus_two, b5_167_six_regular,
    b7_167_eight_regular, p3b_is_beta0, p5b_is_dimF4, RH.Thesis.Framework.Constants.σ_values.1,
    RH.Thesis.Framework.Constants.σ_values.2.2.2.2.2⟩

/-! ## The pencil -/

open RH.Thesis.RicciBrandt167 RH.Thesis.IharaRicciOperator in
/-- **Items 224, 229: the Bass–Hashimoto pencil.** On the photon `I − uB + 2u²I` is `(1 − u)(1 − 2u)`; on every eigenvector of
`B` with eigenvalue `λ` it is `1 − λu + 2u²`; and Serre's averaged law over the Plancherel measure. -/
theorem pencil :
    (∀ u : ℂ, iharaPencil Bℂ 2 u *ᵥ (fun _ => (1 : ℂ)) = ((1 - u) * (1 - ((2 : ℕ) : ℂ) * u)) • (fun _ => (1 : ℂ))) ∧
    (∀ (v : Fin 15 → ℝ) (l : ℝ), RH.Thesis.Ramanujan167.brandt167.map (Int.cast : ℤ → ℝ) *ᵥ v = l • v → ∀ u : ℂ,
      iharaPencil Bℂ 2 u *ᵥ (fun i => (v i : ℂ)) = (1 - u * (l : ℂ) + 2 * u ^ 2) • (fun i => (v i : ℂ))) ∧
    ∀ q u : ℝ, 1 < q → |√q * u| < 1 →
      ∫ θ in (0 : ℝ)..Real.pi, -Real.log (1 - 2 * √q * Real.cos θ * u + q * u ^ 2) * RH.HeckeAngleLaw.plancherel q θ =
        (q - 1) / 2 * Real.log (1 - u ^ 2) :=
  ⟨pencil_photon_factor_167, fun v l hv u => pencil_eigen_167 v l hv u,
    fun _ _ hq hu => RH.OpenEnd.SerreExchange.shells_averaged hq hu⟩

end RH.ThesisCh5.Wires2
