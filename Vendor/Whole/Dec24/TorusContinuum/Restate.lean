import Vendor.Whole.Dec24.TorusContinuum.SO3Lattice
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.CylinderCorr

/-!
# The 2D tori under one name: genus one, the three lattice normalisations, the genus-`g` chain to `ζ`

* `genusHeat_one`, `genusXi_one`: genus one of `RH.YangMillsTheta.GenusZeta` is the torus of `AreaTransform`:
  `genusHeat 1 = heatTrace`, `genusXi 1 s = Γ(s) ζ(2s)`.
* `squareLattice_eq`, `heckeSquare_eq`: the square lattice of `LatticeZeta` and the Hecke-matched square of `HeckeLimit`
  are `RH.MigdalJoin.latticeZ` at their couplings, on the `(N + 1) × (N + 1)` torus.
* `cylConnGram_eq'`: Seth's exact connected Gram value on the cylinder, with his character hypothesis discharged by
  `YMCentre.Toy2D.openSU2CharacterStatements`.
* `genusLattice`, `tendsto_genusLattice`: the genus-`g` lattice with `N + 1` plaquettes at coupling `(N + 1)/(2t)`
  converges to `ymGenus g t`.
* `lattice_genus_zeta`: the genus-`g` form of `RH.YangMillsTheta.lattice_yangMills_zeta`: the glued lattices have a limit
  `Z(t)` at every area, the transform of `e^{−t} Z(t)` is `Γ(s) ζ(2s + 2g − 2)`, and every analytic continuation of it
  vanishes in the strip `1 − g < Re s < 3/2 − g` only on `Re s = 5/4 − g`.
* `lattice_genusSO3_zeta`: the same for the flux average, the SO(3) theory, with transform
  `(1 − 2^{−(2s+2g−2)}) Γ(s) ζ(2s + 2g − 2)`.

Why it is here: the same 2D torus is written four ways in the tree (`squareLattice`, `heckeSquare`, `latticeZ`,
`genusZ β 1`); these equalities let a result on one be read on the others, and the two bundles state the lattice-to-`ζ`
chain at every genus in one statement.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TorusContinuum

open Real Filter Topology RH.YangMillsTheta

/-! ## Genus one -/

theorem genusHeat_one : genusHeat 1 = heatTrace := by
  funext t
  simp only [genusHeat, heatTrace, ymGenus_one]

theorem genusHeatTwisted_one : genusHeatTwisted 1 = heatTraceTwisted := by
  funext t
  simp only [genusHeatTwisted, heatTraceTwisted, ymGenusTwisted_one]

theorem genusXi_one (s : ℂ) : genusXi 1 s = Complex.Gamma s * riemannZeta (2 * s) := by
  unfold genusXi
  rw [show 2 * s + 2 * ((1 : ℕ) : ℂ) - 2 = 2 * s by push_cast; ring]

/-! ## The three normalisations of the lattice torus -/

theorem squareLattice_eq (t : ℝ) (N : ℕ) :
    squareLattice t N = RH.MigdalJoin.latticeZ (((N : ℝ) + 1) ^ 2 / (2 * t)) (N + 1) (N + 1) := by
  unfold squareLattice RH.MigdalJoin.latticeZ
  simp only [Nat.add_sub_cancel]

theorem heckeSquare_eq (q : ℝ) (N : ℕ) :
    heckeSquare q N = RH.MigdalJoin.latticeZ (matchedCoupling q) (N + 1) (N + 1) := by
  unfold heckeSquare RH.MigdalJoin.latticeZ
  simp only [Nat.add_sub_cancel]

/-! ## Seth's cylinder, unconditionally -/

/-- **The exact connected Gram value on the cylinder**, uniform in the extent `n ≥ t`, with no hypothesis. -/
theorem cylConnGram_eq' {β : ℝ} (hβ : 0 < β) (L : ℕ) [NeZero L] (a : ℕ →₀ ℝ) {n t : ℕ} (ht : t ≤ n) :
    YMCentre.Toy2D.cylConnGram L β n a t =
      ∑ j ∈ a.support.erase 0, a j ^ 2 * YMCentre.Toy2D.cHat β (2 * j) ^ (L * t) :=
  YMCentre.Toy2D.cylConnGram_eq L YMCentre.Toy2D.openSU2CharacterStatements hβ a ht

/-! ## The genus-`g` chain to `ζ` -/

/-- The normalised closed surface of genus `g` with `N + 1` plaquettes at coupling `(N + 1)/(2t)`. -/
def genusLattice (g : ℕ) (t : ℝ) (N : ℕ) : ℝ :=
  genusZ (((N : ℝ) + 1) / (2 * t)) g N 0 / YMCentre.Toy2D.Zβ (((N : ℝ) + 1) / (2 * t)) ^ (N + 1)

/-- The same with the flux averaged: the SO(3) surface. -/
def genusLatticeSO3 (g : ℕ) (t : ℝ) (N : ℕ) : ℝ :=
  (genusZ (((N : ℝ) + 1) / (2 * t)) g N 0 + genusZ (((N : ℝ) + 1) / (2 * t)) g N 1) / 2 /
    YMCentre.Toy2D.Zβ (((N : ℝ) + 1) / (2 * t)) ^ (N + 1)

theorem tendsto_coupling {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => ((N : ℝ) + 1) / (2 * t)) atTop atTop :=
  (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_div_const (by positivity)

theorem area_const {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => (((N + 1 : ℕ) : ℝ)) / (2 * (((N : ℝ) + 1) / (2 * t)))) atTop (𝓝 t) := by
  refine tendsto_const_nhds.congr fun N => ?_
  have : (N : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

/-- **The genus-`g` lattices converge to the continuum theory in genus `g`.** -/
theorem tendsto_genusLattice (g : ℕ) {t : ℝ} (ht : 0 < t) :
    Tendsto (genusLattice g t) atTop (𝓝 (ymGenus g t)) :=
  tendsto_genus g (n := fun N => N) ht (tendsto_coupling ht) (area_const ht)

theorem tendsto_genusLatticeSO3 (g : ℕ) {t : ℝ} (ht : 0 < t) :
    Tendsto (genusLatticeSO3 g t) atTop (𝓝 (ymGenusSO3 g t)) :=
  tendsto_genusSO3 g (n := fun N => N) ht (tendsto_coupling ht) (area_const ht)

/-- **SU(2) lattice Yang–Mills in genus `g` and `ζ`.** The glued lattices have a limit `Z(t)` at every area `t > 0`; the
area transform of `e^{−t} Z(t)` is `Γ(s) ζ(2s + 2g − 2)` where it converges; every analytic continuation of it to the
plane without `3/2 − g, 0, −1, …` vanishes in `1 − g < Re s < 3/2 − g` only on `Re s = 5/4 − g`. -/
theorem lattice_genus_zeta (g : ℕ) : ∃ Z : ℝ → ℝ,
    (∀ t : ℝ, 0 < t → Tendsto (genusLattice g t) atTop (𝓝 (Z t))) ∧
    (∀ s : ℂ, 0 < s.re → 3 / 2 < s.re + g →
      mellin (fun t => ((rexp (-t) * Z t : ℝ) : ℂ)) s = Complex.Gamma s * riemannZeta (2 * s + 2 * g - 2)) ∧
    ∀ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (genusDomain g) →
      (∀ s : ℂ, 0 < s.re → 3 / 2 < s.re + g → Φ s = mellin (fun t => ((rexp (-t) * Z t : ℝ) : ℂ)) s) →
      ∀ s : ℂ, 1 - g < s.re → s.re < 3 / 2 - g → Φ s = 0 → s.re = 5 / 4 - g :=
  ⟨ymGenus g, fun _ ht => tendsto_genusLattice g ht, fun _ h0 hs => mellin_ymGenus g h0 hs,
    fun _ hΦ h _ h0 h1 hz => genus_zeros_on_line g hΦ h h0 h1 hz⟩

/-- **SO(3) lattice Yang–Mills in genus `g` and `ζ`**: the flux-averaged glued lattices have a limit `Z(t)` at every area,
and the transform of `e^{−t} Z(t)` is `(1 − 2^{−(2s+2g−2)}) Γ(s) ζ(2s + 2g − 2)`. -/
theorem lattice_genusSO3_zeta (g : ℕ) : ∃ Z : ℝ → ℝ,
    (∀ t : ℝ, 0 < t → Tendsto (genusLatticeSO3 g t) atTop (𝓝 (Z t))) ∧
    ∀ s : ℂ, 0 < s.re → 3 / 2 < s.re + g →
      mellin (fun t => ((rexp (-t) * Z t : ℝ) : ℂ)) s =
        (1 - 2 ^ (-(2 * s + 2 * g - 2))) * (Complex.Gamma s * riemannZeta (2 * s + 2 * g - 2)) := by
  refine ⟨ymGenusSO3 g, fun _ ht => tendsto_genusLatticeSO3 g ht, fun s h0 hs => ?_⟩
  rw [← mellin_genusHeatSO3 g h0 hs]
  congr 1
  funext t
  rw [genusHeatSO3_eq]

end RH.TorusContinuum
