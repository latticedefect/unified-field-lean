import Vendor.Whole.Dec24.SpectralShtuka.SpectralLattices
import Vendor.Whole.Dec24.WittSixteen.Witt

/-!
# SpectralWitt: the proof's shtuka picture on the lattices, with Witt's classification proved

`RH.WittSixteen.wittRank16` (`RH.D16Rung.WittRank16`, every even unimodular lattice of `ℚ¹⁶` is `E8 ⊕ E8` or `D16⁺`, from
the theta side `RH.WittSixteen.rootData_of_goodLat` and the root side `RH.WittRoots.witt_of_rootData`) removes the
hypothesis `hWitt` from `SpectralLattices` (Tom: "yes go after WittRank16").

* **The picture on the lattices' own counts** (`shtuka_picture_genus`, `shtuka_picture_5040_genus`): the shtuka picture of
  `RH.ProofStitch.shtuka_picture_proved` for `genusNbr` from `CountCL genusNbr`, `DeligneDelta ℓ` (or the 5040 mend), Δ's
  local Riemann hypothesis and Beal's admissibility on the class `p ≡ −1 (mod 691)`. `WardBalanced16 genusNbr` is now a
  theorem (`RH.WittSixteen.wardBalanced16`).
* **On the count of `E8 ⊕ E8`'s `D16⁺`-neighbours** (`nbCount_eq_ramanujan_genus`, `dvd_nbCount_genus`,
  `deligne_at_iff_genus_window`, `lehmer_at_iff_genus_count`): under `CountCL genusNbr` alone, the count is `405 N m(p)`, and
  Deligne and Lehmer at an odd `p` are the lattices' gap `691 t(p)` in the Ramanujan window and off its centre.
-/

set_option autoImplicit false

namespace RH.SpectralShtuka

open RH.Rank16Holonomy RH.GluedGenus RH.ShtukaFamily RH.PhaseIndependence RH.PhaseIndependence.Shtuka
open OAI.NumberTheory.Beal.Cyclic (Qbar)

/-! ## 41. The picture on the lattices, Witt proved -/

/-- **The proof's shtuka picture on the lattices' own neighbour counts**, from `CountCL`, `DeligneDelta ℓ`, Δ's local
Riemann hypothesis and Beal's admissibility on the class `p ≡ −1 (mod 691)`; Witt's classification is proved. -/
theorem shtuka_picture_genus (hC : CountCL RH.D16Rung.genusNbr) (ℓ : ℕ) [Fact ℓ.Prime] (hD : DeligneDelta ℓ)
    (hRH : ∀ p : ℕ, p.Prime →
      ∀ s : ℂ, RH.PhotonRenorm.heckePoly ((tau p : ℝ) / (p : ℝ) ^ 5) p s = 0 → s.re = 1 / 2)
    (hB : ∀ p : ℕ, p.Prime → (p : ZMod 691) = -1 → ∀ α β : Qbar, α + β = ((tau p : ℤ) : Qbar) →
      α * β = (((p : ℤ) ^ 11 : ℤ) : Qbar) → ∀ t ∈ ({α / β, β / α} : Finset Qbar), t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) :
    ShtukaPicture RH.D16Rung.genusNbr :=
  shtuka_picture_lattices RH.WittSixteen.wittRank16 hC ℓ hD hRH hB

/-- **The same through the 5040 mend.** -/
theorem shtuka_picture_5040_genus (hC : CountCL RH.D16Rung.genusNbr) (ℓ : ℕ) [Fact ℓ.Prime]
    (hdesc : QuadraticDescent (8 * 2) ℓ)
    (htr : ∀ D, Squarefree D → 0 < D →
      ∃ U : UnitaryGenus D, UnitaryTransfer (rank16 RH.D16Rung.genusNbr) U ∧ UnitaryHolonomy5040 ℓ U)
    (htw : Twist5040 ℓ (rank16 RH.D16Rung.genusNbr))
    (hRH : ∀ p : ℕ, p.Prime →
      ∀ s : ℂ, RH.PhotonRenorm.heckePoly ((tau p : ℝ) / (p : ℝ) ^ 5) p s = 0 → s.re = 1 / 2)
    (hB : ∀ p : ℕ, p.Prime → (p : ZMod 691) = -1 → ∀ α β : Qbar, α + β = ((tau p : ℤ) : Qbar) →
      α * β = (((p : ℤ) ^ 11 : ℤ) : Qbar) → ∀ t ∈ ({α / β, β / α} : Finset Qbar), t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) :
    ShtukaPicture RH.D16Rung.genusNbr :=
  shtuka_picture_5040_lattices RH.WittSixteen.wittRank16 hC ℓ hdesc htr htw hRH hB

/-! ## 42. The lattices' count, Witt proved -/

/-- **The `D16⁺`-neighbours of `E8 ⊕ E8` at an odd prime number `405 (1 + p + p² + p³)(1 + p¹¹ − τ(p))/691`**, with
integer quotient, under `CountCL` alone. -/
theorem nbCount_eq_ramanujan_genus (hC : CountCL RH.D16Rung.genusNbr) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (RH.D16Rung.nbCount p (RH.D16Rung.latA RH.D16Rung.H2) (RH.D16Rung.latA RH.CodeLadder.d16Gen) : ℤ) =
      405 * (1 + p + p ^ 2 + p ^ 3) * ((1 + (p : ℤ) ^ 11 - tau p) / 691) :=
  nbCount_eq_ramanujan RH.WittSixteen.wittRank16 hC hp hp2

/-- Under `CountCL`, `405 (1 + p + p² + p³)` divides the number of `D16⁺`-neighbours of `E8 ⊕ E8` at every odd prime. -/
theorem dvd_nbCount_genus (hC : CountCL RH.D16Rung.genusNbr) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    405 * (1 + p + p ^ 2 + p ^ 3) ∣
      RH.D16Rung.nbCount p (RH.D16Rung.latA RH.D16Rung.H2) (RH.D16Rung.latA RH.CodeLadder.d16Gen) :=
  dvd_nbCount RH.WittSixteen.wittRank16 hC hp hp2

/-- **Deligne at an odd `p` is the lattices' gap in the Ramanujan window**, under `CountCL` alone. -/
theorem deligne_at_iff_genus_window (hC : CountCL RH.D16Rung.genusNbr) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) ↔
      (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2 ≤ 691 * (cuspT RH.D16Rung.genusNbr p : ℝ) ∧
        691 * (cuspT RH.D16Rung.genusNbr p : ℝ) ≤ (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) + 1) ^ 2 :=
  deligne_at_iff_lattice_window RH.WittSixteen.wittRank16 hC hp hp2

/-- **Lehmer at an odd `p` is the lattices' gap off the window's centre**, under `CountCL` alone. -/
theorem lehmer_at_iff_genus_count (hC : CountCL RH.D16Rung.genusNbr) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    tau p ≠ 0 ↔ 691 * (cuspT RH.D16Rung.genusNbr p : ℚ) ≠ (1 + p + p ^ 2 + p ^ 3) * (1 + (p : ℚ) ^ 11) :=
  lehmer_at_iff_lattice_count RH.WittSixteen.wittRank16 hC hp hp2

end RH.SpectralShtuka
