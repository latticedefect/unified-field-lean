import Mathlib
import Vendor.Whole.Dec30.LeechDesigns.IsoTheta
import Vendor.Whole.Dec14.LeechLattice.LeechLattice
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.LatticeInvariants
import Vendor.Whole.Dec29.DimensionVelocity.HarmonicTheta

/-!
# Venkov for the Leech lattice: every shell kills the isotropic weights of degree `≤ 11`, and degree 12 is `Δ²`

Tom, 2026-12-30: "Leech designs and Δ²". The second of six modules (`IsoTheta`, `Venkov`, `MinShell`, `Count`, `Design`, `Lehmer`); the found-table is in
`Lehmer.lean`.

For the Leech lattice `Λ` (`RH.LeechLattice.Λ`, the port's `LeechLattice`) and a weight `P ∈ isoSpan 24 k` (the span of
`v ↦ (Σ aᵢ vᵢ)ᵏ`, `a ∈ ℂ²⁴`, `Σ aᵢ² = 0`), write `S_m = {v ∈ Λ : ‖v‖² = 2m}` (`RH.ThetaEveryRank.shell Λ m`).

* **`leech_factor`**: for `k ≥ 2` even, `Θ_{Λ,P} = Σ_m (Σ_{S_m} P) q^m` (weight `12 + k`, `IsoTheta.exists_isoForm`) is `Δ · g`
  coefficientwise,
  with `g` a cusp form of weight `k`: the constant term of `g` is the `q¹` coefficient of `Θ_{Λ,P}`, the sum of `P` over the
  norm-2 vectors, and `Λ` has none (`RH.LeechLattice.leech_no_roots`).
* **`leech_harmonic_eq_zero`**: for `1 ≤ k ≤ 11` and for `k = 13, 14, 15`, `Σ_{S_m} P = 0` on every shell. Even `k < 12`
  and `k = 14`: there is no nonzero cusp form of weight `k` (`RH.ThetaEveryRank.noCusp_of`); odd `k`: `v ↦ −v`.
* **`leech_harmonic_twelve`**: for `k = 12`, `g = c Δ` (`CuspForm.exists_smul_discriminant_of_weight_eq_twelve`), so
  `Θ_{Λ,P} = c Δ²` and `Σ_{S_m} P = (Σ_{S_2} P) · d₂(m)`, `d₂(m)` the `q^m` coefficient of `Δ²` (`deltaSq`, `d2`), with
  `d₂(m) = Σ_{i ≤ m} τ(i) τ(m − i)` (`d2_eq`): `0, 0, 1, −48, 1080` at `m = 0, …, 4`.

Odd `k` holds on every lattice (`sum_shell_odd`) and `k = 2` on every even unimodular lattice of rank 24
(`RH.NiemeierClasses.Harm.shell_sum_harm_eq_zero`); what is Leech's own is `k = 4, 6, 8, 10, 14` and the law in degree 12.

A spherical `t`-design in the usual sense asks this of every harmonic polynomial of degree `≤ t`. The powers `ℓ_aᵏ`,
`a` isotropic, span the complex harmonic polynomials of degree `k` (classical, `n ≥ 2`), but that is not in the tree: the
port's `IsHarmonicDesign24` is over its real `Harm k`, and no theorem relates `isoSpan 24 k` to it. So the statements here
are in the isotropic form; for the minimal shell `S_2` the moment form is proved in `Design.lean`.

What it does not say: that the constant `Σ_{S_2} P` is nonzero for some isotropic `a` (that is `Count.lean`,
`sum_shell_two_ne_zero`, for `a = (1, i, 0, …, 0)`); and nothing about degrees `≥ 16`, where cusp forms of weight `k`
exist.

**Used by name.** `exists_isoForm`, `sum_shell_zero`, `sum_shell_odd` (`IsoTheta.lean`); `RH.ThetaEveryRank.noCusp_of`,
`shell`, `mem_shell`; `RH.LeechLattice.Λ`, `leech_no_roots`; `SPPort.SpherePacking.Dim24.leech_evenNormSq`,
`leech_unimodular`; `RH.HeckeTau.tau`, `RH.DimensionVelocity.HarmTheta.heckeTau_zero/one/two/three`; Mathlib's
`ModularForm.qExpansion_eq_qExpansion_discriminant_mul`, `CuspForm.discriminantEquiv`,
`CuspForm.exists_smul_discriminant_of_weight_eq_twelve`, `discriminant_qExpansion_coeff_one`. The method is
`RH.DimensionVelocity.HarmTheta.exists_qExpansion_thetaK_twelve` (`E8`: `Θ_12 = −210 Δ E₄`), here with `Λ` and `Δ²`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LeechDesigns

open SPPort.SpherePacking.RankN SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify RH.WittSixteen.RankN
open RH.ThetaEveryRank RH.EichlerTheta
open Complex UpperHalfPlane
open scoped MatrixGroups ModularForm

/-! ## 1. The Leech lattice in the every-rank terms -/

theorem leech_evenNormSq' : EvenNormSq (n := 24) RH.LeechLattice.Λ := SPPort.SpherePacking.Dim24.leech_evenNormSq

theorem leech_unimodular' : Unimodular (n := 24) RH.LeechLattice.Λ := SPPort.SpherePacking.Dim24.leech_unimodular

/-- **No vector of norm 2**: the shell `S_1` is empty. -/
theorem shell_one_eq_empty : shell RH.LeechLattice.Λ 1 = ∅ := by
  ext v
  simp only [Finset.notMem_empty, iff_false]
  intro hv
  rw [mem_shell] at hv
  have h : v ∈ {v : EuclideanSpace ℝ (Fin 24) | v ∈ RH.LeechLattice.Λ ∧ ‖v‖ ^ 2 = 2} :=
    ⟨hv.1, by rw [hv.2]; norm_num⟩
  rw [RH.LeechLattice.leech_no_roots] at h
  exact h

/-! ## 2. `Δ²` -/

/-- `Δ² ∈ S₂₄`. -/
def deltaSq : CuspForm 𝒮ℒ 24 :=
  CuspForm.ofMulDiscriminant (k := 24) (ModularForm.mcast (by norm_num) (CuspForm.toModularFormₗ CuspForm.discriminant))

theorem coe_deltaSq : (⇑deltaSq : ℍ → ℂ) = ⇑CuspForm.discriminant * ⇑CuspForm.discriminant := rfl

theorem qExpansion_deltaSq :
    qExpansion 1 deltaSq = qExpansion 1 ModularForm.discriminant * qExpansion 1 ModularForm.discriminant := by
  rw [coe_deltaSq, ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL CuspForm.discriminant
    CuspForm.discriminant, CuspForm.coe_discriminant]

/-- The `q`-coefficients of `Δ²`. -/
def d2 (m : ℕ) : ℂ := (qExpansion 1 deltaSq).coeff m

/-- **`d₂(m) = Σ_{i ≤ m} τ(i) τ(m − i)`.** -/
theorem d2_eq (m : ℕ) : d2 m = ∑ i ∈ Finset.range (m + 1), RH.HeckeTau.tau i * RH.HeckeTau.tau (m - i) := by
  rw [d2, qExpansion_deltaSq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

open RH.DimensionVelocity.HarmTheta in
theorem d2_zero : d2 0 = 0 := by simp [d2_eq, heckeTau_zero]

open RH.DimensionVelocity.HarmTheta in
theorem d2_one : d2 1 = 0 := by simp [d2_eq, Finset.sum_range_succ, heckeTau_zero]

open RH.DimensionVelocity.HarmTheta in
theorem d2_two : d2 2 = 1 := by simp [d2_eq, Finset.sum_range_succ, heckeTau_zero, heckeTau_one]

open RH.DimensionVelocity.HarmTheta in
theorem d2_three : d2 3 = -48 := by
  simp [d2_eq, Finset.sum_range_succ, heckeTau_zero, heckeTau_one, heckeTau_two]
  norm_num

open RH.DimensionVelocity.HarmTheta in
theorem d2_four : d2 4 = 1080 := by
  simp [d2_eq, Finset.sum_range_succ, heckeTau_zero, heckeTau_one, heckeTau_two, heckeTau_three]
  norm_num

/-! ## 3. `Θ_{Λ,P} = Δ · g` -/

variable {k : ℕ} {P : EuclideanSpace ℝ (Fin 24) → ℂ}

/-- **`Θ_{Λ,P} = Δ · g`** coefficientwise, `g` a cusp form of weight `k`, for `k ≥ 2` even. -/
theorem leech_factor (hk : Even k) (hk0 : k ≠ 0) (hP : P ∈ isoSpan 24 k) :
    ∃ g : ModularForm 𝒮ℒ k, (qExpansion 1 g).coeff 0 = 0 ∧
      ∀ m, ∑ v ∈ shell RH.LeechLattice.Λ m, P v = (qExpansion 1 ModularForm.discriminant * qExpansion 1 g).coeff m := by
  obtain ⟨f, -, hf⟩ := exists_isoForm RH.LeechLattice.Λ leech_evenNormSq' leech_unimodular' (w := 12) (by norm_num) hk hP
  have h0 : (qExpansion 1 f).coeff 0 = 0 := by rw [hf, sum_shell_zero RH.LeechLattice.Λ hk0 hP]
  have hq := ModularForm.qExpansion_eq_qExpansion_discriminant_mul f h0
  set g' := CuspForm.discriminantEquiv (ModularForm.toCuspForm f h0) with hg'
  let g : ModularForm 𝒮ℒ k := ModularForm.mcast (by ring) g'
  have hg : qExpansion 1 (g : ℍ → ℂ) = qExpansion 1 g' := rfl
  refine ⟨g, ?_, fun m => ?_⟩
  · have h1 := hf 1
    rw [shell_one_eq_empty, Finset.sum_empty, hq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self, Nat.sub_zero] at h1
    have ht0 : (qExpansion 1 ModularForm.discriminant).coeff 0 = 0 := RH.DimensionVelocity.HarmTheta.heckeTau_zero
    rw [ht0, zero_mul, zero_add, ModularForm.discriminant_qExpansion_coeff_one, one_mul] at h1
    rw [hg]
    exact h1
  · rw [← hf m, hq, hg]

/-! ## 4. Degrees `1, …, 11` and `13, 14, 15`: every shell sum vanishes -/

/-- **Every Leech shell kills the isotropic weights of degrees `1, …, 11` and `13, 14, 15`**: for `P ∈ isoSpan 24 k`,
`1 ≤ k ≤ 11` or `k ∈ {13, 14, 15}`, `Σ_{‖v‖² = 2m} P(v) = 0` for every `m`. -/
theorem leech_harmonic_eq_zero (hk1 : 1 ≤ k) (hk : k ≤ 11 ∨ k = 13 ∨ k = 14 ∨ k = 15) (hP : P ∈ isoSpan 24 k)
    (m : ℕ) : ∑ v ∈ shell RH.LeechLattice.Λ m, P v = 0 := by
  rcases Nat.even_or_odd k with he | ho
  · obtain ⟨g, hg0, hg⟩ := leech_factor he (by omega) hP
    have hcusp : ModularForm.IsCuspForm g := (ModularForm.isCuspForm_iff_coeffZero_eq_zero g).2 hg0
    have hlt : (k : ℤ) < 12 ∨ (k : ℤ) = 14 := by
      obtain ⟨r, hr⟩ := he
      omega
    have hz : g = 0 := noCusp_of hlt g hcusp
    rw [hg m, hz]
    simp [UpperHalfPlane.qExpansion_zero]
  · exact sum_shell_odd RH.LeechLattice.Λ ho hP m

/-! ## 5. Degree 12: `Θ_{Λ,P} = c Δ²` -/

/-- **`Θ_{Λ,P} = c Δ²` in degree 12**, at the level of `q`-expansions. -/
theorem leech_twelve_qExpansion (hP : P ∈ isoSpan 24 12) :
    ∃ c : ℂ, ∀ m, ∑ v ∈ shell RH.LeechLattice.Λ m, P v = c * d2 m := by
  obtain ⟨g, hg0, hg⟩ := leech_factor (k := 12) (by decide) (by norm_num) hP
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve (ModularForm.toCuspForm g hg0)
  have hfun : (⇑g : ℍ → ℂ) = ⇑(c • CuspForm.discriminant) := by
    rw [hc]
    rfl
  have hqg : qExpansion 1 g = c • qExpansion 1 ModularForm.discriminant := by
    rw [hfun, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, CuspForm.coe_discriminant]
  refine ⟨c, fun m => ?_⟩
  rw [hg m, hqg, mul_smul_comm, PowerSeries.coeff_smul, d2, qExpansion_deltaSq, smul_eq_mul]

/-- **Degree 12 is `Δ²`**: for `P ∈ isoSpan 24 12`, `Σ_{‖v‖² = 2m} P(v) = (Σ_{‖v‖² = 4} P(v)) · d₂(m)` for every `m`, `d₂(m)`
the `q^m` coefficient of `Δ²`. -/
theorem leech_harmonic_twelve (hP : P ∈ isoSpan 24 12) (m : ℕ) :
    ∑ v ∈ shell RH.LeechLattice.Λ m, P v = (∑ v ∈ shell RH.LeechLattice.Λ 2, P v) * d2 m := by
  obtain ⟨c, hc⟩ := leech_twelve_qExpansion hP
  rw [hc m, hc 2, d2_two, mul_one]

/-! ## 6. One isotropic vector -/

theorem isoForm_pow_mem {a : Fin 24 → ℂ} (ha : IsIso a) (k : ℕ) : (fun v => isoForm a v ^ k) ∈ isoSpan 24 k :=
  Submodule.subset_span ⟨a, ha, rfl⟩

/-- **`Σ_{‖v‖² = 2m} ℓ_a(v)ᵏ = 0`** for `a` isotropic, `1 ≤ k ≤ 11` or `k ∈ {13, 14, 15}`. -/
theorem leech_isoForm_eq_zero {a : Fin 24 → ℂ} (ha : IsIso a) (hk1 : 1 ≤ k)
    (hk : k ≤ 11 ∨ k = 13 ∨ k = 14 ∨ k = 15) (m : ℕ) :
    ∑ v ∈ shell RH.LeechLattice.Λ m, isoForm a v ^ k = 0 :=
  leech_harmonic_eq_zero hk1 hk (isoForm_pow_mem ha k) m

/-- **`Σ_{‖v‖² = 2m} ℓ_a(v)¹² = (Σ_{‖v‖² = 4} ℓ_a(v)¹²) · d₂(m)`** for `a` isotropic. -/
theorem leech_isoForm_twelve {a : Fin 24 → ℂ} (ha : IsIso a) (m : ℕ) :
    ∑ v ∈ shell RH.LeechLattice.Λ m, isoForm a v ^ 12 =
      (∑ v ∈ shell RH.LeechLattice.Λ 2, isoForm a v ^ 12) * d2 m :=
  leech_harmonic_twelve (isoForm_pow_mem ha 12) m

end RH.LeechDesigns
