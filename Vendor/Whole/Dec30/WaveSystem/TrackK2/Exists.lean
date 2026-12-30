import Vendor.Whole.Dec30.WaveSystem.TrackK2.Joint

/-!
# Wave system, Track K2, module 6: every eigenspace of `KopE²` on `cusp` holds an even Hecke–Maaß wave

Inside an eigenspace of `KopE²` on the cusp forms with eigenvalue `μ ≠ 0` (finite-dimensional, `finiteDimensional_eigenspace_PopC`)
the Laplacian `μ⁻¹ LopE ∘ KopE` and every `HopE p` act (they commute with `KopE`, and keep `cusp`: `LopE_mem_cusp`,
`HopE_mem_cusp_of_eigen`) and commute with each other (`KopE_HopE`, `LopE_HopE`, `HopE_comm`), so they have a common eigenvector
(`exists_common_eigenvector`). By module 5 it is an `EvenWave` with `EvenCoeffL2` and no escape of mass.

**The one named input.** Nothing here asserts that `cusp` holds a vector on which `KopE` is not zero. The results are unconditional
statements about every nonzero eigenspace (`evenWave_of_eigenvalue`), and, conditional only on `∃ f ∈ cusp, KopE f ≠ 0`, the
existence of an even wave (`exists_evenWave`). That hypothesis is the existence of an even Maaß cusp form for `SL₂(ℤ)`, which is
Selberg's theorem (through the trace formula or Weyl's law); it stays the named input.

**Hits used by name.**
* `BilliardBound/HeckeWave.lean`: **`exists_common_eigenvector`**, **`restrict_comm`**; template `exists_hecke_eigenfunction`
  (its `HopP`, the `Option`-indexed family, the choice of `λ_p`).
* `TrackJ1/Spectral.lean`: `PopC`, **`finiteDimensional_eigenspace_PopC`**, **`exists_cusp_eigen`**, **`smooth_of_eigen`**.
* `TrackJ1/CuspInvariant.lean`: **`KopE_mem_cusp`**.
* Modules 2 to 5: `LopE`, **`KopE_LopE`**, **`LopE_mem_cusp`**, `HopE`, **`KopE_HopE`**, **`LopE_HopE`**, **`HopE_comm`**,
  **`HopE_mem_cusp_of_eigen`**, **`noEscape_of_joint`**.
* Mathlib: `Submodule.finiteDimensional_of_le`, `Module.Finite.map`, `Module.End.exists_eigenvalue` (through
  `exists_common_eigenvector`), `Module.End.HasEigenvalue.exists_hasEigenvector`.

## Here

* `HopEP`: `HopE` as a function of the prime.
* **`exists_joint_in_eigenspace`**: a nonzero `x₀ ∈ cusp` with `KopE²x₀ = μx₀`, `μ ≠ 0`, gives `x` in the same eigenspace,
  `x ≠ 0`, with `μ⁻¹ LopE (KopE x) = νx` and `HopE p x = mu p · x` for every prime.
* **`evenWave_of_eigenvalue`**: for every eigenvalue `μ ≠ 0` of `KopE²` on `cusp`, there are `x` in its eigenspace and
  `r`, `mu` with `x = u` a.e. on the tile, `EvenWave u r mu`, `EvenCoeffL2 u`, and the no-escape bound, `u = μ⁻¹ psiE (KopE x)`.
* **`exists_evenWave`**: if `KopE f ≠ 0` for some `f ∈ cusp`, there are `u`, `r`, `mu` with `EvenWave u r mu`, `EvenCoeffL2 u` and
  the no-escape bound for every `Y ≥ 1`.

## What it teaches

The even cusp spectrum is built exactly as the odd one was on Hartnoll–Yang's table: a compact operator cuts `cusp` into finite
pieces, and on each piece the Laplacian and the Hecke algebra are commuting matrices. The difference between the sectors is only
where compactness comes from (the walls in the odd sector, the vanishing constant term in the even one). Once a vector exists,
everything the tree's even consumers ask of it holds with no further hypothesis.

## What is not here

* `cusp ≠ ⊥` (Selberg; the named input above).
* An even wave basis of all of `cusp` (the stretch target). The odd basis (`GravityLaw/WaveBasis/Basis.lean`) needs, in the even
  sector: `KopE k` for every profile `k : Prof` (here only `k = hb`); compactness of `(KopE k)²` on `cusp` for the family `kap t`
  (J1's `PopC_compact` is proved for `hb` alone); the even `eq_zero_of_Kop` (an `f ∈ cusp` killed by every `KopE (kap t)` is `0`);
  and the symmetry of `HopE` (the odd `heckeOp_symm` rests on the odd `coset_sum`), without which the joint eigenvectors of one
  eigenspace need not be orthogonal. None of the four is in the tree.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackK2

open MeasureTheory Set Filter
open UpperHalfPlane hiding I
open RH.BilliardBound (H tile)
open RH.WaveSystem.TrackC2 (psiE KopE)
open RH.GravityLaw.LimitsAreAreaProof (EvenWave)
open RH.GravityLaw.NoEscapeProof (EvenCoeffL2)
open scoped ENNReal

/-- The even Hecke operator of a prime, as a function of the prime. -/
noncomputable def HopEP (p : {p : ℕ // p.Prime}) : H →L[ℂ] H := @HopE p.1 ⟨p.2⟩

/-- **A joint eigenvector in every nonzero eigenspace of `KopE²` on `cusp`.** -/
theorem exists_joint_in_eigenspace {μ : ℂ} (hμ : μ ≠ 0) {x₀ : H} (hx₀ : x₀ ∈ RH.WaveSystem.cusp) (hx₀0 : x₀ ≠ 0)
    (he : KopE (KopE x₀) = μ • x₀) :
    ∃ (x : H) (ν : ℂ) (mu : ℕ → ℂ), x ∈ RH.WaveSystem.cusp ∧ x ≠ 0 ∧ KopE (KopE x) = μ • x ∧
      μ⁻¹ • LopE (KopE x) = ν • x ∧ ∀ (p : ℕ) [Fact p.Prime], HopE p x = mu p • x := by
  let V0 : Submodule ℂ H := Module.End.eigenspace ((KopE.comp KopE : H →L[ℂ] H) : Module.End ℂ H) μ
  let V : Submodule ℂ H := RH.WaveSystem.cusp ⊓ V0
  have hV : ∀ v : H, v ∈ V ↔ v ∈ RH.WaveSystem.cusp ∧ KopE (KopE v) = μ • v := fun v =>
    Submodule.mem_inf.trans (and_congr_right fun _ => Module.End.mem_eigenspace_iff)
  have hfd : FiniteDimensional ℂ V := by
    let E := Module.End.eigenspace RH.WaveSystem.TrackJ1.PopC.toLinearMap μ
    have : FiniteDimensional ℂ E := RH.WaveSystem.TrackJ1.finiteDimensional_eigenspace_PopC hμ
    have hle : V ≤ E.map RH.WaveSystem.cusp.subtype := by
      intro v hv
      rw [hV] at hv
      refine Submodule.mem_map.2 ⟨⟨v, hv.1⟩, ?_, rfl⟩
      rw [Module.End.mem_eigenspace_iff]
      exact Subtype.ext hv.2
    exact Submodule.finiteDimensional_of_le hle
  have hnt : Nontrivial V := by
    refine Submodule.nontrivial_iff_ne_bot.2 fun hb => hx₀0 ?_
    have : x₀ ∈ V := (hV _).2 ⟨hx₀, he⟩
    rw [hb, Submodule.mem_bot] at this
    exact this
  -- the Laplacian and the Hecke operators on the eigenspace
  let T : H →ₗ[ℂ] H := μ⁻¹ • ((LopE : H →ₗ[ℂ] H) ∘ₗ (KopE : H →ₗ[ℂ] H))
  have hT : ∀ v ∈ V, T v ∈ V := by
    intro v hv
    rw [hV] at hv ⊢
    show μ⁻¹ • LopE (KopE v) ∈ RH.WaveSystem.cusp ∧ KopE (KopE (μ⁻¹ • LopE (KopE v))) = μ • (μ⁻¹ • LopE (KopE v))
    refine ⟨RH.WaveSystem.cusp.smul_mem _ (LopE_mem_cusp (RH.WaveSystem.TrackJ1.KopE_mem_cusp hv.1)), ?_⟩
    rw [map_smul, map_smul, KopE_LopE, KopE_LopE, hv.2, map_smul, map_smul, smul_comm]
  have hH : ∀ (p : {p : ℕ // p.Prime}), ∀ v ∈ V, (HopEP p : H →ₗ[ℂ] H) v ∈ V := by
    intro p v hv
    have : Fact p.1.Prime := ⟨p.2⟩
    rw [hV] at hv ⊢
    show HopE p.1 v ∈ RH.WaveSystem.cusp ∧ KopE (KopE (HopE p.1 v)) = μ • HopE p.1 v
    exact ⟨HopE_mem_cusp_of_eigen p.1 hμ hv.1 hv.2, by rw [KopE_HopE, KopE_HopE, hv.2, map_smul]⟩
  have cTH : ∀ (p : {p : ℕ // p.Prime}) (v : H),
      T ((HopEP p : H →ₗ[ℂ] H) v) = (HopEP p : H →ₗ[ℂ] H) (T v) := by
    intro p v
    have : Fact p.1.Prime := ⟨p.2⟩
    show μ⁻¹ • LopE (KopE (HopE p.1 v)) = HopE p.1 (μ⁻¹ • LopE (KopE v))
    rw [KopE_HopE, LopE_HopE, map_smul]
  have cHH : ∀ (p q : {p : ℕ // p.Prime}) (v : H),
      (HopEP p : H →ₗ[ℂ] H) ((HopEP q : H →ₗ[ℂ] H) v) = (HopEP q : H →ₗ[ℂ] H) ((HopEP p : H →ₗ[ℂ] H) v) := by
    intro p q v
    have : Fact p.1.Prime := ⟨p.2⟩
    have : Fact q.1.Prime := ⟨q.2⟩
    exact HopE_comm p.1 q.1 v
  let B : Option {p : ℕ // p.Prime} → Module.End ℂ V
    | none => T.restrict hT
    | some p => (HopEP p : H →ₗ[ℂ] H).restrict (hH p)
  have hc : ∀ i j, B i ∘ₗ B j = B j ∘ₗ B i := by
    rintro (_ | p) (_ | q)
    · rfl
    · exact RH.BilliardBound.restrict_comm _ _ fun v => cTH q v
    · exact RH.BilliardBound.restrict_comm _ _ fun v => (cTH p v).symm
    · exact RH.BilliardBound.restrict_comm _ _ fun v => cHH p q v
  obtain ⟨v, hv0, hcv⟩ := RH.BilliardBound.exists_common_eigenvector B hc
  have hv0' : (v : H) ≠ 0 := fun h => hv0 (Subtype.ext h)
  obtain ⟨ν, hν⟩ := hcv none
  have hLv : μ⁻¹ • LopE (KopE (v : H)) = ν • (v : H) := by
    have h := congrArg Subtype.val hν
    simp only [B, LinearMap.coe_restrict_apply, Submodule.coe_smul] at h
    exact h
  have hvV := (hV v).1 v.2
  let mu : ℕ → ℂ := fun p => if hp : p.Prime then Classical.choose (hcv (some ⟨p, hp⟩)) else 0
  have hmu : ∀ (p : ℕ) [Fact p.Prime], HopE p (v : H) = mu p • (v : H) := by
    intro p _
    have hp : p.Prime := Fact.out
    have h := Classical.choose_spec (hcv (some ⟨p, hp⟩))
    have h2 := congrArg Subtype.val h
    simp only [B, LinearMap.coe_restrict_apply, Submodule.coe_smul] at h2
    simp only [mu, dif_pos hp]
    exact h2
  exact ⟨v, ν, mu, hvV.1, hv0', hvV.2, hLv, hmu⟩

/-- **Every nonzero eigenvalue of `KopE²` on `cusp` carries an even Hecke–Maaß wave**, with square-integrable coefficients and
no escape of mass. Unconditional: the hypothesis is the eigenvalue itself. -/
theorem evenWave_of_eigenvalue {μ : ℂ} (hμ : μ ≠ 0)
    (hev : Module.End.HasEigenvalue (RH.WaveSystem.TrackJ1.PopC : Module.End ℂ RH.WaveSystem.cusp) μ) :
    ∃ (x : H) (r : ℂ) (mu : ℕ → ℂ), x ∈ RH.WaveSystem.cusp ∧ x ≠ 0 ∧ KopE (KopE x) = μ • x ∧
      (x : ℍ → ℂ) =ᵐ[volume.restrict tile] (fun z => μ⁻¹ * psiE (KopE x) z) ∧
      EvenWave (fun z => μ⁻¹ * psiE (KopE x) z) r mu ∧ EvenCoeffL2 (fun z => μ⁻¹ * psiE (KopE x) z) ∧
      ∀ Y : ℝ, 1 ≤ Y → ∫⁻ z in tile ∩ {z : ℍ | Y < z.im}, ‖μ⁻¹ * psiE (KopE x) z‖ₑ ^ 2 ≤
        ENNReal.ofReal (2 ^ 32 * Y ^ (-(1 / 4 : ℝ))) * ∫⁻ z in tile, ‖μ⁻¹ * psiE (KopE x) z‖ₑ ^ 2 := by
  obtain ⟨y, hy⟩ := hev.exists_hasEigenvector
  have hy0 : (y : H) ≠ 0 := fun h => hy.2 (Subtype.ext h)
  have hye : KopE (KopE (y : H)) = μ • (y : H) := congrArg Subtype.val hy.apply_eq_smul
  obtain ⟨x, ν, mu, hx, hx0, hK, hL, hH⟩ := exists_joint_in_eigenspace hμ y.2 hy0 hye
  obtain ⟨r, hw, hc, hb⟩ := noEscape_of_joint hμ hx hx0 hK hL hH
  exact ⟨x, r, mu, hx, hx0, hK, (RH.WaveSystem.TrackJ1.smooth_of_eigen hμ hK).2.2, hw, hc, hb⟩

/-- **An even Hecke–Maaß wave exists as soon as `KopE` is not zero on `cusp`**, with `EvenCoeffL2` and no escape of mass. The
hypothesis is the existence of an even cusp form (Selberg), the one named input. -/
theorem exists_evenWave {f : H} (hf : f ∈ RH.WaveSystem.cusp) (hKf : KopE f ≠ 0) :
    ∃ (u : ℂ → ℂ) (r : ℂ) (mu : ℕ → ℂ), EvenWave u r mu ∧ EvenCoeffL2 u ∧
      ∀ Y : ℝ, 1 ≤ Y → ∫⁻ z in tile ∩ {z : ℍ | Y < z.im}, ‖u z‖ₑ ^ 2 ≤
        ENNReal.ofReal (2 ^ 32 * Y ^ (-(1 / 4 : ℝ))) * ∫⁻ z in tile, ‖u z‖ₑ ^ 2 := by
  obtain ⟨μ, x₀, hμ, hx₀, hx₀0, he⟩ := RH.WaveSystem.TrackJ1.exists_cusp_eigen hf hKf
  obtain ⟨x, ν, mu, hx, hx0, hK, hL, hH⟩ := exists_joint_in_eigenspace hμ hx₀ hx₀0 he
  obtain ⟨r, hw, hc, hb⟩ := noEscape_of_joint hμ hx hx0 hK hL hH
  exact ⟨_, r, mu, hw, hc, hb⟩

end RH.WaveSystem.TrackK2
