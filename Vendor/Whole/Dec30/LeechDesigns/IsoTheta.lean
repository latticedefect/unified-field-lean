import Mathlib
import Vendor.Whole.Dec25.EichlerTheta.IsoFourier
import Vendor.Whole.Dec25.EichlerTheta.PolyTheta
import Vendor.Whole.Dec24.ThetaEveryRank.HarmThetaN

/-!
# The theta series of an even unimodular lattice with an isotropic weight `ℓ_a(v)ᵏ` of even degree is a modular form of weight `n/2 + k`; in odd degree its shell sums vanish

Tom, 2026-12-30: "Leech designs and Δ²". The first of six modules (`IsoTheta`, `Venkov`, `MinShell`, `Count`, `Design`, `Lehmer`); the found-table is in
`Lehmer.lean`.

Write `P ∈ isoSpan n k` for the span of `v ↦ (Σ aᵢ vᵢ)ᵏ`, `a ∈ ℂⁿ`, `Σ aᵢ² = 0`.

* **`iso_S`** (`L ⊂ ℝⁿ` even unimodular, the corpus' `EvenNormSq`, `Unimodular`; `n = 2w`; `k` even):
  `Θ_{L,P}(−1/τ) = τ^{w+k} Θ_{L,P}(τ)`, from Poisson summation with the Fourier transform of `ℓ_aᵏ e^{πi(−1/τ)‖v‖²}`
  (`RH.EichlerTheta.iso_transform_S`), covolume `1`, `L* = L`, `(τ/i)^{n/2} = τ^w` (`8 ∣ n`) and `(−τ)ᵏ = τᵏ` (`k` even).
* **`exists_isoForm`** (same hypotheses): `Θ_{L,P}` is a modular form of weight `w + k` for `SL₂(ℤ)` whose `q^m`
  coefficient is `Σ_{‖v‖² = 2m} P(v)`.
* **`sum_shell_zero`** (every lattice, `k ≥ 1`): the shell sum at `m = 0` is `P(0) = 0`, so with `exists_isoForm` the
  constant term vanishes.
* **`sum_shell_odd`** (every lattice, `k` odd): every shell sum vanishes (`v ↦ −v` permutes the shell, `P(−v) = −P(v)`).

What it does not say: nothing here is about a particular lattice, and nothing identifies the form; that is done for Leech in
`Venkov.lean`.

**Used by name.** `RH.EichlerTheta.iso_transform_S`, `norm_le_of_mem_isoSpan`, `isoSpan_neg`, `isoSpan_apply_zero`
(`EichlerTheta/IsoFourier.lean`); `wSeries_differentiableAt_pow`, `hasSum_wSeries_pow` (`EichlerTheta/PolyTheta.lean`);
`RH.ThetaEveryRank.exists_modularForm`, `wSeries`, `shell`, `mem_shell`, `shell_zero`, `wSeries_add_one`
(`ThetaEveryRank/Weighted.lean`); `RH.ThetaEveryRank.cpow_half` (`Hecke.lean`); `RH.WittSixteen.RankN.dvd_eight_of_theta`;
the corpus' `dualLattice_eq_of_integral_unimodular`, `integral_of_evenNormSq` — the same chain as
`RH.ThetaEveryRank.harm_S`, with the isotropic weight of any degree in place of the degree-2 one.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LeechDesigns

open SPPort.SpherePacking.RankN SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify RH.WittSixteen.RankN
open RH.ThetaEveryRank RH.EichlerTheta
open Complex UpperHalfPlane
open scoped MatrixGroups ModularForm

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-! ## 1. Odd degree -/

theorem neg_mem_shell (L : Submodule ℤ ℝⁿ) [DiscreteTopology L] {m : ℕ} {v : ℝⁿ} (hv : v ∈ shell L m) :
    -v ∈ shell L m := by
  rw [mem_shell] at hv ⊢
  exact ⟨neg_mem hv.1, by rw [norm_neg]; exact hv.2⟩

/-- **Odd degree**: `Σ_{‖v‖² = 2m} P(v) = 0`, since `v ↦ −v` permutes the shell and `P(−v) = −P(v)`. -/
theorem sum_shell_odd (L : Submodule ℤ ℝⁿ) [DiscreteTopology L] {k : ℕ} (hk : Odd k) {P : ℝⁿ → ℂ}
    (hP : P ∈ isoSpan n k) (m : ℕ) : ∑ v ∈ shell L m, P v = 0 := by
  have hneg : ∑ v ∈ shell L m, P v = ∑ v ∈ shell L m, P (-v) :=
    Finset.sum_nbij' (fun v => -v) (fun v => -v) (fun v hv => neg_mem_shell L hv) (fun v hv => neg_mem_shell L hv)
      (fun v _ => neg_neg v) (fun v _ => neg_neg v) (fun v _ => by rw [neg_neg])
  have hodd : ∀ v, P (-v) = -P v := fun v => by rw [isoSpan_neg hP, hk.neg_one_pow, neg_one_mul]
  rw [Finset.sum_congr rfl fun v _ => hodd v, Finset.sum_neg_distrib] at hneg
  have h2 : (2 : ℂ) * ∑ v ∈ shell L m, P v = 0 := by linear_combination hneg
  simpa using h2

/-! ## 2. Even degree: the modular form -/

variable (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]

/-- **The `S`-law in even degree**: `Θ_{L,P}(−1/τ) = τ^{w+k} Θ_{L,P}(τ)` for `L` even unimodular, `n = 2w`. -/
theorem iso_S (hE : EvenNormSq L) (hU : Unimodular L) {w : ℤ} (hw : (n : ℤ) = 2 * w) {k : ℕ} (hk : Even k)
    {P : ℝⁿ → ℂ} (hP : P ∈ isoSpan n k) {τ : ℂ} (hτ : 0 < τ.im) :
    wSeries L P (-1 / τ) = τ ^ (w + k) * wSeries L P τ := by
  have hcov : ZLattice.covolume L MeasureTheory.volume = 1 := by simpa [Unimodular] using hU
  have hdual : DualLattice L = L :=
    dualLattice_eq_of_integral_unimodular (L := L) (integral_of_evenNormSq (L := L) hE) hU
  have hτ0 : τ ≠ 0 := fun h0 => by simp [h0] at hτ
  rw [iso_transform_S L hP hτ, hcov, hdual, cpow_half (dvd_eight_of_theta L hE hU) hw, hk.neg_pow,
    zpow_add₀ hτ0, zpow_natCast]
  push_cast
  ring

/-- **The isotropic theta series is a modular form of weight `w + k`** for `SL₂(ℤ)`: for `L` even unimodular, `n = 2w`,
`k` even and `P ∈ isoSpan n k`, with `q^m` coefficient `Σ_{‖v‖² = 2m} P(v)`. -/
theorem exists_isoForm (hE : EvenNormSq L) (hU : Unimodular L) {w : ℤ} (hw : (n : ℤ) = 2 * w) {k : ℕ} (hk : Even k)
    {P : ℝⁿ → ℂ} (hP : P ∈ isoSpan n k) :
    ∃ f : ModularForm 𝒮ℒ (w + k), (∀ z : ℍ, f z = wSeries L P z) ∧
      ∀ m, (qExpansion 1 f).coeff m = ∑ v ∈ shell L m, P v := by
  obtain ⟨K, hK⟩ := norm_le_of_mem_isoSpan hP
  exact exists_modularForm (wSeries L P) (w + k) (wSeries_add_one L hE) (fun τ hτ => iso_S L hE hU hw hk hP hτ)
    (wSeries_differentiableAt_pow L hK) (hasSum_wSeries_pow L hE hK)

omit [IsZLattice ℝ L] in
/-- The shell at `m = 0`, for every lattice: `Σ_{‖v‖² = 0} P(v) = P(0) = 0` for `k ≥ 1`. -/
theorem sum_shell_zero {k : ℕ} (hk : k ≠ 0) {P : ℝⁿ → ℂ} (hP : P ∈ isoSpan n k) : ∑ v ∈ shell L 0, P v = 0 := by
  rw [shell_zero, Finset.sum_singleton, isoSpan_apply_zero hk hP]

end RH.LeechDesigns
