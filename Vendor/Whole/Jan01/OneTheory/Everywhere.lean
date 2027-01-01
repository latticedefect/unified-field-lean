import Vendor.Whole.Jan01.OneTheory.DeltaRoot
import Vendor.Whole.Dec29.GLnWaves.Join
import Vendor.Whole.Dec31.CurvatureGap.Gap
import Physics
import Vendor.Whole.Nov16.Bootstrap

/-!
# OneTheory.Everywhere: the one statement on every object of the tree, and the open gap as its last instance

The one statement: **every state above the vacuum is in the band** (`RH.PastExtremal.Step.Root`), the band being `SU(2)`
(`band_iff_link`). Where it stands:

* **`vacuum_horizons`**: the vacuum of every step at `q`, the hole of mass `(q + 1)/4` and spin `√q/2`, has its horizons exactly at `q/2` and
  `½`, ratio `q`: the one state outside the band. It is the tree's rung hole of November, `RH.Bootstrap.Kerr.rung_horizons`, in the form of
  `RH.HeckeHoles.kerrDelta` (**`vacuum_is_rung_hole`**), and the handle of `RH.SpinningTop.handle_is_kerr`.
* Proved at every prime: the supersingular networks (`RH.PastExtremal.every_level_root`), every elliptic curve, strictly (`curve_strictRoot`).
* **`wave_root_gln`**: on constantterm/gln, every wave of the billiard at every prime (`RH.GLnWaves.ramanujan_of_gln` through
  `RH.PastExtremal.rp_iff_root`); with `delta_strictRoot_gln`, `Δ` too.
* **`lattice_root_strong`**: the 4D `SU(N)` lattice is a strict root in every large volume at strong coupling: `SU(2)` to `β = 11/25`, `SU(3)`
  below `9/40`, `SU(N ≥ 4)` below `N²/40` (`RH.CurvatureGap.gap_ranges`, `RH.PastExtremal.uniformGap_iff_root`).
* **`open_gap_iff`**: and the open gap of the front page, `RH.FrontPage.Open.Gap` (every `SU(N)` at every coupling), is exactly that the lattice
  is a strict root at every coupling: the one instance of the one statement left.
* **`everywhere`**: all of it in one statement, on constantterm/gln's named statements.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneTheory

open Real RH.PastExtremal RH.WaveDoors

/-- **The vacuum has two horizons, at `q/2` and `½`**: for `q ≥ 0`, `r² − 2·((q + 1)/4)·r + (√q/2)² = (r − q/2)(r − ½)`. -/
theorem vacuum_horizons {q : ℝ} (hq : 0 ≤ q) (r : ℝ) :
    RH.HeckeHoles.kerrDelta ((q + 1) / 4) (√q / 2) r = 0 ↔ r = q / 2 ∨ r = 1 / 2 := by
  have e : RH.HeckeHoles.kerrDelta ((q + 1) / 4) (√q / 2) r = (r - q / 2) * (r - 1 / 2) := by
    unfold RH.HeckeHoles.kerrDelta
    rw [div_pow, Real.sq_sqrt hq]
    ring
  rw [e, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- **The vacuum's two horizons are the rung hole's**, `RH.Bootstrap.Kerr.rung_horizons`: `r₊ = q/2`, `r₋ = ½` (ratio `q`,
`RH.KerrDoubling.rung_horizon_ratio`). -/
theorem vacuum_is_rung_hole {q : ℝ} (hq : 1 < q) (r : ℝ) :
    RH.HeckeHoles.kerrDelta ((q + 1) / 4) (√q / 2) r = 0 ↔
      r = RH.KerrComplexTime.rp ((q + 1) / 4) (√q / 2) ∨ r = RH.KerrComplexTime.rm ((q + 1) / 4) (√q / 2) := by
  rw [vacuum_horizons (by linarith), (RH.Bootstrap.Kerr.rung_horizons hq).1, (RH.Bootstrap.Kerr.rung_horizons hq).2]

/-- **On constantterm/gln, every wave of the billiard is a root at every prime.** -/
theorem wave_root_gln (hE : RH.GLnWaves.EigenformSource) (hC : RH.GLnWaves.MaassCoefficients) :
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), RH.BilliardBound.HeckeWave ψ s lam → ∀ p : ℕ, p.Prime → (waveStep lam p).Root :=
  rp_iff_root.1 (RH.GLnWaves.ramanujan_of_gln hE hC)

/-- **At strong coupling the 4D lattice is a strict root in every large volume.** -/
theorem lattice_root_strong {N : ℕ} {β : ℝ} (h0 : 0 ≤ β)
    (h : (N = 2 ∧ β ≤ 11 / 25) ∨ (N = 3 ∧ β < 9 / 40) ∨ (4 ≤ N ∧ β < (N : ℝ) ^ 2 / 40)) :
    ∃ q, 1 < q ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → StrictRootAt q (RH.TransferOperator.transfer N L β) := by
  have hg : RH.TransferOperator.UniformGap N β := by
    rcases h with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨hN, h1⟩
    · exact (RH.CurvatureGap.gap_ranges.1 β h0 h1).2
    · exact (RH.CurvatureGap.gap_ranges.2.1 β h0 h1).2
    · exact (RH.CurvatureGap.gap_ranges.2.2 N hN β h0 h1).2
  exact (uniformGap_iff_root h0).1 hg

/-- **The open gap is the last instance**: the mass gap at every coupling, `RH.FrontPage.Open.Gap`, is exactly that the lattice is a strict
root of the one statement at every coupling, for every `SU(N)`. -/
theorem open_gap_iff : RH.FrontPage.Open.Gap ↔ ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β →
    ∃ q, 1 < q ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → StrictRootAt q (RH.TransferOperator.transfer N L β) :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hβ => uniformGap_iff_root hβ

open YangMills in
/-- **The one statement everywhere it is known**, on constantterm/gln's named statements: the networks, every elliptic curve and `Δ` (strictly)
and every wave at every prime; the lattice strictly at strong coupling; and the open gap is exactly its last instance. -/
theorem everywhere (hE : RH.GLnWaves.EigenformSource) (hC : RH.GLnWaves.MaassCoefficients)
    (hR : RH.GLnGalois.EigenformRepresentation) (hT : RH.GLnGalois.RepresentationRamanujan) :
    (∀ {ι : Type} [Fintype ι] (F : HalfStepFamily ι), F.Ramanujan → (brandtStep F).Root) ∧
    (∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ), p.Prime → (curveStep E p).StrictRoot) ∧
    (∀ p : ℕ, p.Prime → (deltaStep p).StrictRoot) ∧
    (∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), RH.BilliardBound.HeckeWave ψ s lam → ∀ p : ℕ, p.Prime → (waveStep lam p).Root) ∧
    (∀ (N : ℕ) (β : ℝ), 0 ≤ β → ((N = 2 ∧ β ≤ 11 / 25) ∨ (N = 3 ∧ β < 9 / 40) ∨ (4 ≤ N ∧ β < (N : ℝ) ^ 2 / 40)) →
      ∃ q, 1 < q ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → StrictRootAt q (RH.TransferOperator.transfer N L β)) ∧
    (RH.FrontPage.Open.Gap ↔ ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β →
      ∃ q, 1 < q ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → StrictRootAt q (RH.TransferOperator.transfer N L β)) :=
  ⟨four_instances.1, four_instances.2.1, fun _ hp => delta_strictRoot_gln hR hT hp, wave_root_gln hE hC,
    fun _ _ h0 h => lattice_root_strong h0 h, open_gap_iff⟩

end RH.OneTheory
