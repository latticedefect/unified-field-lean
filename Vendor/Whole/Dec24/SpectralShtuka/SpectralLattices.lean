import Vendor.Whole.Dec24.SpectralShtuka.SpectralLehmer
import Vendor.Whole.Dec24.D16Rung.Reciprocity

/-!
# SpectralLattices: the proof's shtuka picture on the lattices' own neighbour counts

`RH.D16Rung.wardBalanced16_lattices` gives `WardBalanced16 genusNbr` for the counts of `p`-neighbours of `E8 ⊕ E8` and
`D16⁺` themselves (`RH.D16Rung.genusNbr`), from Kneser's row sums and reciprocity by double counting under the isometry
group, with Witt's classification in rank 16 (`RH.D16Rung.WittRank16`) as its named input. This file puts that on the
proof's shtuka picture and on `SpectralLehmer`'s readings of Ramanujan's 691 (Tom: "OKAY GREAT we are crushing it what
else?").

* **The picture on the lattices** (`shtuka_picture_lattices`, `shtuka_picture_5040_lattices`): the whole shtuka picture of
  `RH.ProofStitch.shtuka_picture_proved` for `genusNbr`, from Witt's classification, `CountCL genusNbr`, `DeligneDelta ℓ`
  (or the 5040 mend), Δ's local Riemann hypothesis and Beal's admissibility on the one class `p ≡ −1 (mod 691)`.
* **The count of `E8 ⊕ E8`'s `D16⁺`-neighbours is `405 N m(p)`** (`nbCount_eq_ramanujan`, `dvd_nbCount`), `N = 1 + p + p² + p³`
  and `m(p) = (1 + p¹¹ − τ(p))/691` Ramanujan's quotient, under Witt and `CountCL genusNbr`.
* **On the lattices' count, Ramanujan's congruence** at every odd `p ≢ −1 (mod 691)` (`ramanujan_of_lattices`), **Deligne
  at `p` is the gap `691 t(p)` of the lattices' own walk in the Ramanujan window** (`deligne_at_iff_lattice_window`;
  the gap is `RH.D16Rung.massGap_lattices_691`) and **Lehmer is that gap off the window's centre**
  (`lehmer_at_iff_lattice_count`).
-/

set_option autoImplicit false

namespace RH.SpectralShtuka

open RH.Rank16Holonomy RH.GluedGenus RH.ShtukaFamily RH.PhaseIndependence RH.PhaseIndependence.Shtuka
open OAI.NumberTheory.Beal.Cyclic (Qbar)

/-! ## 39. The picture on the lattices -/

section Lattices

/-- **The proof's shtuka picture on the lattices' own neighbour counts**, from Witt's classification, `CountCL`,
`DeligneDelta ℓ`, Δ's local Riemann hypothesis and Beal's admissibility on the class `p ≡ −1 (mod 691)`. -/
theorem shtuka_picture_lattices (hWitt : RH.D16Rung.WittRank16) (hC : CountCL RH.D16Rung.genusNbr)
    (ℓ : ℕ) [Fact ℓ.Prime] (hD : DeligneDelta ℓ)
    (hRH : ∀ p : ℕ, p.Prime →
      ∀ s : ℂ, RH.PhotonRenorm.heckePoly ((tau p : ℝ) / (p : ℝ) ^ 5) p s = 0 → s.re = 1 / 2)
    (hB : ∀ p : ℕ, p.Prime → (p : ZMod 691) = -1 → ∀ α β : Qbar, α + β = ((tau p : ℤ) : Qbar) →
      α * β = (((p : ℤ) ^ 11 : ℤ) : Qbar) → ∀ t ∈ ({α / β, β / α} : Finset Qbar), t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) :
    ShtukaPicture RH.D16Rung.genusNbr :=
  shtuka_picture_of_beal_class _ (RH.D16Rung.wardBalanced16_lattices hWitt) hC ℓ hD hRH hB

/-- **The same through the 5040 mend.** -/
theorem shtuka_picture_5040_lattices (hWitt : RH.D16Rung.WittRank16) (hC : CountCL RH.D16Rung.genusNbr)
    (ℓ : ℕ) [Fact ℓ.Prime] (hdesc : QuadraticDescent (8 * 2) ℓ)
    (htr : ∀ D, Squarefree D → 0 < D →
      ∃ U : UnitaryGenus D, UnitaryTransfer (rank16 RH.D16Rung.genusNbr) U ∧ UnitaryHolonomy5040 ℓ U)
    (htw : Twist5040 ℓ (rank16 RH.D16Rung.genusNbr))
    (hRH : ∀ p : ℕ, p.Prime →
      ∀ s : ℂ, RH.PhotonRenorm.heckePoly ((tau p : ℝ) / (p : ℝ) ^ 5) p s = 0 → s.re = 1 / 2)
    (hB : ∀ p : ℕ, p.Prime → (p : ZMod 691) = -1 → ∀ α β : Qbar, α + β = ((tau p : ℤ) : Qbar) →
      α * β = (((p : ℤ) ^ 11 : ℤ) : Qbar) → ∀ t ∈ ({α / β, β / α} : Finset Qbar), t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) :
    ShtukaPicture RH.D16Rung.genusNbr :=
  shtuka_picture_5040_of_beal_class _ (RH.D16Rung.wardBalanced16_lattices hWitt) hC ℓ hdesc htr htw hRH hB

end Lattices

/-! ## 40. The lattices' count and Ramanujan's 691 -/

section Count

/-- At an odd prime the rank-16 genus's `(0, 1)` entry is the lattices' count. -/
theorem rank16_nbr_odd {p : ℕ} (hp2 : p ≠ 2) :
    (rank16 RH.D16Rung.genusNbr).nbr p 0 1 = RH.D16Rung.genusNbr p 0 1 := by
  simp only [if_neg hp2]

/-- The rank-16 genus's `(0, 1)` entry at an odd prime is the number of `p`-neighbours of `E8 ⊕ E8` isometric to `D16⁺`,
under Witt's classification. -/
theorem rank16_nbr_eq_nbCount (hWitt : RH.D16Rung.WittRank16) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (rank16 RH.D16Rung.genusNbr).nbr p 0 1 =
      RH.D16Rung.nbCount p (RH.D16Rung.latA RH.D16Rung.H2) (RH.D16Rung.latA RH.CodeLadder.d16Gen) := by
  have := Fact.mk hp
  rw [rank16_nbr_odd hp2, RH.D16Rung.genusNbr_zero_one hWitt hp2]

/-- **The `D16⁺`-neighbours of `E8 ⊕ E8` at an odd prime number `405 N m(p)`**, `N = 1 + p + p² + p³` and
`m(p) = (1 + p¹¹ − τ(p))/691`, under Witt's classification and `CountCL`. -/
theorem nbCount_eq_ramanujan (hWitt : RH.D16Rung.WittRank16) (hC : CountCL RH.D16Rung.genusNbr) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) :
    (RH.D16Rung.nbCount p (RH.D16Rung.latA RH.D16Rung.H2) (RH.D16Rung.latA RH.CodeLadder.d16Gen) : ℤ) =
      405 * (1 + p + p ^ 2 + p ^ 3) * ((1 + (p : ℤ) ^ 11 - tau p) / 691) := by
  rw [← rank16_nbr_eq_nbCount hWitt hp hp2]
  exact nbr_eq_ramanujan hC hp hp2

/-- Under Witt's classification and `CountCL`, `405 (1 + p + p² + p³)` divides the number of `D16⁺`-neighbours of
`E8 ⊕ E8` at every odd prime. -/
theorem dvd_nbCount (hWitt : RH.D16Rung.WittRank16) (hC : CountCL RH.D16Rung.genusNbr) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) :
    405 * (1 + p + p ^ 2 + p ^ 3) ∣
      RH.D16Rung.nbCount p (RH.D16Rung.latA RH.D16Rung.H2) (RH.D16Rung.latA RH.CodeLadder.d16Gen) := by
  rw [← rank16_nbr_eq_nbCount hWitt hp hp2]
  exact dvd_nbr hC hp hp2

/-- **Ramanujan's congruence from the lattices' count**: `CountCL` for the counts of `E8 ⊕ E8` and `D16⁺` themselves gives
`691 ∣ 1 + p¹¹ − τ(p)` at every odd `p ≢ −1 (mod 691)`. -/
theorem ramanujan_of_lattices (hC : CountCL RH.D16Rung.genusNbr) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : (p : ZMod 691) ≠ -1) : (691 : ℤ) ∣ 1 + (p : ℤ) ^ 11 - tau p :=
  ramanujan_of_countCL hC hp hp2 h

/-- **Deligne at an odd `p` is the lattices' gap in the Ramanujan window**: under Witt's classification and `CountCL`,
`|τ(p)| ≤ 2p^{11/2}` exactly when the gap `691 t(p)` of the walk of `E8 ⊕ E8` and `D16⁺` themselves
(`RH.D16Rung.massGap_lattices_691`) lies in `[N(√(p¹¹) − 1)², N(√(p¹¹) + 1)²]`. -/
theorem deligne_at_iff_lattice_window (hWitt : RH.D16Rung.WittRank16) (hC : CountCL RH.D16Rung.genusNbr) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) :
    |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) ↔
      (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2 ≤ 691 * (cuspT RH.D16Rung.genusNbr p : ℝ) ∧
        691 * (cuspT RH.D16Rung.genusNbr p : ℝ) ≤ (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) + 1) ^ 2 :=
  deligne_at_iff_count_window (RH.D16Rung.wardBalanced16_lattices hWitt) hC hp hp2

/-- **Lehmer at an odd `p` is the lattices' gap off the window's centre** `N(1 + p¹¹)`. -/
theorem lehmer_at_iff_lattice_count (hWitt : RH.D16Rung.WittRank16) (hC : CountCL RH.D16Rung.genusNbr) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) :
    tau p ≠ 0 ↔ 691 * (cuspT RH.D16Rung.genusNbr p : ℚ) ≠ (1 + p + p ^ 2 + p ^ 3) * (1 + (p : ℚ) ^ 11) :=
  lehmer_at_iff_count (RH.D16Rung.wardBalanced16_lattices hWitt) hC hp hp2

end Count

end RH.SpectralShtuka
