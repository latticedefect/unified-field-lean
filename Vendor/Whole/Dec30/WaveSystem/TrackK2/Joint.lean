import Vendor.Whole.Dec30.WaveSystem.TrackK2.HeckeCusp

/-!
# Wave system, Track K2, module 5: the joint eigenvectors in `cusp` are even Hecke–Maaß waves

A nonzero `x ∈ cusp` that is an eigenvector of `KopE²` (eigenvalue `μ ≠ 0`), of the Laplacian on that eigenspace
(`μ⁻¹ LopE (KopE x) = ν x`) and of every `HopE p` (`HopE p x = mu p · x`) is, a.e. on the tile, the smooth function
`u = μ⁻¹ psiE (KopE x)` of `smooth_of_eigen`, and `u` is an **`EvenWave u r mu`**, the structure of
`Vendor/Whole/Dec25/LimitsAreArea/Weyl.lean`. With `evenCoeffL2_eigen` it then satisfies `NoEscape`'s cusp bound
`even_cusp_le` with no hypothesis left: the mass of `u` above height `Y ≥ 1` is at most `2³² Y^{−1/4}` times its mass on the tile.

**Hits used by name.**
* `LimitsAreArea/Weyl.lean`: **`EvenWave`** (fields `smooth`, `ne`, `inv`, `even`, `lap`, `hecke`, `cusp`).
* `NoEscape/LevelEven.lean`: **`EvenCoeffL2`**, **`even_cusp_le`**.
* `EvenCoeff.lean`: **`evenCoeffL2_eigen`**, `eigen_fun_eq`, `smul_KopE_mem_cusp`, **`psiE_inv`**, **`psiE_negconj`**,
  **`psiE_ct_full`** (the `inv`, `even` and `cusp` fields).
* `TrackJ1/Spectral.lean`: **`smooth_of_eigen`** (the `smooth` field and `x = u` a.e. on the tile).
* `GravityLaw/WaveBasis/Joint.lean`: **`hypLap_eq_Lh`** (`hypLap ψ = −Lh ψ`). `BilliardBound`: `Lh`, `Lh_continuous`,
  `eq_of_ae`, `heckeOp`, `heckeOp_ae`, `continuous_heckeOp`; `RH.HeckeTau.coe_up`, `coe_down`; `RH.SelbergHalf.lap`.
* `ColeyProblems/RamanujanBianchi.lean`: **`heckeOp_even`**.
* `TrackC2/EvenExt.lean`: `EvenF.ae_eq`, `EE_ae`, `psiE_even`, `psiE_continuous`, `psiE_smooth`, `KopE_ae`.
* Modules 2 and 3: `LopE`, `LopE_ae`, `op2_even`, `op2E_eq`, `psiE_smooth2`, `HopE`, `HopE_ae`.
* Templates: `RH.BilliardBound.eigen_of_vector`, `wave_of_eigen`, `exists_hecke_eigenfunction` (the Hecke step).

## Here

* `KopE_inv_eigen`, `rep_of_eigen`: `KopE (μ⁻¹ KopE x) = x`, so `x = psiE (μ⁻¹ KopE x)` a.e. on the tile.
* **`lap_of_eigen`**: `Lh u = ν u` at every point, if `μ⁻¹ LopE (KopE x) = ν x`.
* **`hecke_of_eigen`**: `T_p u = c u` at every point, if `HopE p x = c x`.
* **`evenWave_of_joint`**: the joint eigenvector gives `EvenWave u r mu` with `r = ½ + √(¼ + ν)`.
* **`noEscape_of_joint`**: `EvenWave u r mu ∧ EvenCoeffL2 u ∧` the cusp bound of `even_cusp_le`, for every `Y ≥ 1`.

## What it teaches

Every field of an even Hecke–Maaß cusp form was already in the tree, spread over five tracks; what was missing was the operators
that make one vector carry all of them at once. Smoothness and the symmetries come from the smoothing kernel, the cusp
condition from J1, the coefficients from EvenCoeff, and the Laplace and Hecke equations from the commuting operators `LopE` and
`HopE`. An eigenvector of the commuting family is the wave; the a.e. identities on the tile become identities at every point
because both sides are continuous and even.

## What is not here

Existence of such a joint eigenvector (module 6), which needs only a nonzero `KopE f`, `f ∈ cusp`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackK2

open MeasureTheory Set Filter
open UpperHalfPlane hiding I
open RH.BilliardBound (H tile Lh Lh_continuous eq_of_ae heckeOp heckeOp_ae continuous_heckeOp op2)
open RH.WaveSystem.TrackC2 (EvenF EE even_EE psiE psiE_smooth psiE_even psiE_continuous KopE KopE_ae EE_ae)
open RH.GravityLaw.LimitsAreAreaProof (EvenWave)
open RH.GravityLaw.NoEscapeProof (EvenCoeffL2)
open scoped ENNReal MatrixGroups

variable {μ : ℂ} {x : H}

theorem KopE_inv_eigen (hμ : μ ≠ 0) (hK : KopE (KopE x) = μ • x) : KopE (μ⁻¹ • KopE x) = x := by
  rw [map_smul, hK, smul_smul, inv_mul_cancel₀ hμ, one_smul]

theorem rep_of_eigen (hμ : μ ≠ 0) (hK : KopE (KopE x) = μ • x) :
    (x : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => psiE (μ⁻¹ • KopE x) z := by
  have h := KopE_ae (μ⁻¹ • KopE x)
  rwa [KopE_inv_eigen hμ hK] at h

theorem even_const_mul (c : ℂ) (f : H) : EvenF fun z : ℍ => c * psiE f z := fun a z => by
  show c * psiE f ↑(a • z) = c * psiE f ↑z
  rw [show psiE f ↑(a • z) = psiE f ↑z from psiE_even f a z]

/-- **The Laplace equation**: if `μ⁻¹ LopE (KopE x) = ν x`, then `Lh u = ν u` at every point, `u = psiE (μ⁻¹ KopE x)`. -/
theorem lap_of_eigen {ν : ℂ} (hμ : μ ≠ 0) (hK : KopE (KopE x) = μ • x) (hL : μ⁻¹ • LopE (KopE x) = ν • x) (z : ℍ) :
    Lh (psiE (μ⁻¹ • KopE x)) z = ν * psiE (μ⁻¹ • KopE x) z := by
  set g : H := μ⁻¹ • KopE x with hg
  have hrep := rep_of_eigen hμ hK
  have hLg : LopE g = ν • x := by rw [hg, map_smul]; exact hL
  have h1 : op2 (EE g) =ᵐ[volume] fun z : ℍ => ν * psiE g z := by
    refine (op2_even (even_EE g)).ae_eq (even_const_mul ν g) ?_
    have h2 := LopE_ae g
    rw [hLg] at h2
    filter_upwards [h2, Lp.coeFn_smul ν x, hrep] with z h4 h5 h6
    rw [← h4, h5, Pi.smul_apply, h6, smul_eq_mul]
  rw [op2E_eq] at h1
  exact congrFun (eq_of_ae (Lh_continuous (psiE_smooth2 g)) (continuous_const.mul (psiE_continuous g)) h1) z

/-- **The Hecke equation**: if `HopE p x = c x`, then `T_p u = c u` at every point. -/
theorem hecke_of_eigen (p : ℕ) [Fact p.Prime] {c : ℂ} (hμ : μ ≠ 0) (hK : KopE (KopE x) = μ • x)
    (hH : HopE p x = c • x) (z : ℍ) :
    heckeOp p (fun w : ℍ => psiE (μ⁻¹ • KopE x) w) z = c * psiE (μ⁻¹ • KopE x) z := by
  set g : H := μ⁻¹ • KopE x with hg
  have hrep := rep_of_eigen hμ hK
  have hEx : EE x =ᵐ[volume] fun z : ℍ => psiE g z := EE_ae (psiE_even g) hrep
  have h1 : heckeOp p (fun w : ℍ => psiE g w) =ᵐ[volume.restrict tile] fun z : ℍ => c * psiE g z := by
    filter_upwards [ae_restrict_of_ae (heckeOp_ae p hEx), HopE_ae p x, Lp.coeFn_smul c x, hrep] with z a b d e
    rw [← a, ← b, hH, d, Pi.smul_apply, e, smul_eq_mul]
  have h2 := RH.WaveSystem.TrackC2.EvenF.ae_eq
    (RH.ColeyProblems.heckeOp_even p (G := fun w : ℍ => psiE g w) (psiE_even g)) (even_const_mul c g) h1
  exact congrFun (eq_of_ae (continuous_heckeOp p (psiE_continuous g)) (continuous_const.mul (psiE_continuous g)) h2) z

/-- **A joint eigenvector in `cusp` is an even Hecke–Maaß wave.** If `x ∈ cusp`, `x ≠ 0`, `KopE²x = μx` with `μ ≠ 0`,
`μ⁻¹ LopE (KopE x) = νx`, and `HopE p x = mu p · x` for every prime `p`, then `u = μ⁻¹ psiE (KopE x)` is an `EvenWave u r mu`. -/
theorem evenWave_of_joint {ν : ℂ} {mu : ℕ → ℂ} (hμ : μ ≠ 0) (hx : x ∈ RH.WaveSystem.cusp) (hx0 : x ≠ 0)
    (hK : KopE (KopE x) = μ • x) (hL : μ⁻¹ • LopE (KopE x) = ν • x)
    (hH : ∀ (p : ℕ) [Fact p.Prime], HopE p x = mu p • x) :
    ∃ r : ℂ, EvenWave (fun z => μ⁻¹ * psiE (KopE x) z) r mu := by
  rw [RH.WaveSystem.EvenCoeff.eigen_fun_eq]
  set g : H := μ⁻¹ • KopE x with hg
  have hgc : g ∈ RH.WaveSystem.cusp := RH.WaveSystem.EvenCoeff.smul_KopE_mem_cusp μ hx
  have hrep := rep_of_eigen hμ hK
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 4 + ν : ℂ) two_pos
  have hlap : RH.SelbergHalf.lap 2 (1 / 2 + r) = -ν := by
    unfold RH.SelbergHalf.lap
    push_cast
    linear_combination -hr
  refine ⟨1 / 2 + r, ⟨psiE_smooth g, ?_, RH.WaveSystem.EvenCoeff.psiE_inv g,
    RH.WaveSystem.EvenCoeff.psiE_negconj g, fun z => ?_, fun p hp z => ?_,
    RH.WaveSystem.EvenCoeff.psiE_ct_full hgc⟩⟩
  · by_contra hc
    push Not at hc
    refine hx0 (Lp.ext ?_)
    filter_upwards [hrep, Lp.coeFn_zero ℂ 2 (volume.restrict tile)] with z h1 h3
    rw [h1, hc z, h3]
    rfl
  · rw [RH.GravityLaw.WaveBasis.hypLap_eq_Lh, lap_of_eigen hμ hK hL z, hlap]
    ring
  · have : Fact p.Prime := ⟨hp⟩
    have h1 := hecke_of_eigen p hμ hK (hH p) z
    simp only [heckeOp, RH.HeckeTau.coe_up, RH.HeckeTau.coe_down, Int.cast_natCast] at h1
    exact h1

/-- **No escape of mass for every even cusp joint eigenform.** The wave of `evenWave_of_joint` has square-integrable
coefficients (`evenCoeffL2_eigen`), so `even_cusp_le` applies with no hypothesis: above height `Y ≥ 1` its mass on the tile is at
most `2³² Y^{−1/4}` times its whole mass on the tile. -/
theorem noEscape_of_joint {ν : ℂ} {mu : ℕ → ℂ} (hμ : μ ≠ 0) (hx : x ∈ RH.WaveSystem.cusp) (hx0 : x ≠ 0)
    (hK : KopE (KopE x) = μ • x) (hL : μ⁻¹ • LopE (KopE x) = ν • x)
    (hH : ∀ (p : ℕ) [Fact p.Prime], HopE p x = mu p • x) :
    ∃ r : ℂ, EvenWave (fun z => μ⁻¹ * psiE (KopE x) z) r mu ∧ EvenCoeffL2 (fun z => μ⁻¹ * psiE (KopE x) z) ∧
      ∀ Y : ℝ, 1 ≤ Y → ∫⁻ z in tile ∩ {z : ℍ | Y < z.im}, ‖μ⁻¹ * psiE (KopE x) z‖ₑ ^ 2 ≤
        ENNReal.ofReal (2 ^ 32 * Y ^ (-(1 / 4 : ℝ))) * ∫⁻ z in tile, ‖μ⁻¹ * psiE (KopE x) z‖ₑ ^ 2 := by
  obtain ⟨r, hw⟩ := evenWave_of_joint hμ hx hx0 hK hL hH
  have hc := RH.WaveSystem.EvenCoeff.evenCoeffL2_eigen μ hx
  exact ⟨r, hw, hc, fun Y hY => RH.GravityLaw.NoEscapeProof.even_cusp_le hw hc hY⟩

end RH.WaveSystem.TrackK2
