import Vendor.Whole.Dec30.WaveSystem.TrackE2.Smooth
import Vendor.Whole.Dec30.WaveSystem.TrackE2.Transform

/-!
# Layer 2c, Track E2: `Δ Ψ_P = Ψ_{P.lap}` in `L²`, and `Δ = ¼ + t²` in the Eisenstein transform (for the assembly)

**Tree hits used by name** (the found table is in `TrackE2/Transform.lean`).
* `RH.WaveSystem.eisCoeff`, `eisCoeff_eq` (`WaveSystem/Plancherel.lean`): `∫_tile conj E(·, ½ + it) Ψ_P = ½ eisT P t`,
  `t ≠ 0` (D1's `inner_Es_pseis`); `TrackD1.inner_one_pseis` (`⟪1, Ψ_P⟫ = ½ ĥ(1)`), `oneH`, `pseisH`.
* `TrackC2.Es` (`TrackC2/Symmetry.lean`): the Eisenstein series as a function on `ℍ`.
* `RH.BilliardBound.H` (`= L²(tile)`), `tile`.
* `pseisS`, `pseisS_smul`, `pseisS_ae_pseis`, `pseisH_ae_pseisS` (`TrackE2/Lattice.lean`); `C2_pseisS`, `lap_pseisS`
  (`TrackE2/Smooth.lean`); `eisT_lap`, `hhat_lap_one`, `plancherel_lap`, `inner_lap_symm`, `inner_lap_ge_norm`
  (`TrackE2/Transform.lean`).

**Here.**
* **`pseisH_lap_ae`**, `memLp_lap_pseisS`, **`toLp_lap_pseisS`**: `Δ pseisS P` is in `L²(tile)` and its class is
  `pseisH P.lap`: the Laplacian maps `Ψ_P` to `Ψ_{P.lap}` in `L²`.
* **`inner_one_lap`**: `⟪1, ΔΨ_P⟫ = 0`: `ΔΨ_P` has no constant part.
* **`eisCoeff_lap_pseisS`**: `∫_tile conj E(·, ½ + it) ΔΨ_P = (¼ + t²) ∫_tile conj E(·, ½ + it) Ψ_P` for `t ≠ 0`, with `Δ` the
  hyperbolic Laplacian of the smooth series: in the Eisenstein transform `Δ` is multiplication by `¼ + t²`.
* **`laplacian_eisenstein_transform`**: the statement for the assembly, collecting the above with
  `⟪Ψ_g, ΔΨ_h⟫ = (1/8π) ∫ (¼ + t²) eisT_h conj eisT_g`.
* **`lap1_iterate_pseisS`**, **`eisT_iterate`**: `Δⁿ pseisS P = pseisS (P.lapⁿ)` and `eisT (P.lapⁿ) = (¼ + t²)ⁿ eisT P`.

**What it teaches.** The Laplacian of the space of lattices, restricted to the functions built from the cusp (the
pseudo-Eisenstein series), is the ordinary operator `−y² d²/dy²` on the profile `h(y) = k(log y)`, that is `k′ − k″` in the
log-height, carried through the coset sum term by term because `Δ` commutes with the reflection group. The Mellin variable
`s` diagonalises `k′ − k″` with eigenvalue `s(1 − s)`, and on the critical line `s = ½ + it` that is `¼ + t²`: the bottom
of the continuous spectrum, `¼`, is the point where the two exponents `s` and `1 − s` meet. Nothing about `ζ` enters;
`|φ| = 1` on the line is used only for the isometry (E1).

**What is not here.** The isometric extension of the Eisenstein transform to the continuous subspace (Track E1) and the
closure of `Δ` from the span to its domain there (the assembly).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackE2

open MeasureTheory Complex
open UpperHalfPlane hiding I
open RH.BilliardBound (H tile W)
open RH.WaveSystem.TrackD1 (pseis pseisH oneH)
open RH.GravityLaw.ManyPoints (lap1 C2)
open scoped ComplexConjugate Real

/-- **`Δ Ψ_P` has the `L²` class `Ψ_{P.lap}`**, pointwise a.e. on the tile. -/
theorem pseisH_lap_ae (P : Profile) :
    (pseisH P.lap : ℍ → ℂ) =ᵐ[(volume : Measure ℍ).restrict tile] lap1 (pseisS P) := by
  filter_upwards [pseisH_ae_pseisS P.lap] with z hz
  rw [hz, lap_pseisS]

theorem memLp_lap_pseisS (P : Profile) : MemLp (lap1 (pseisS P)) 2 ((volume : Measure ℍ).restrict tile) :=
  (Lp.memLp (pseisH P.lap)).ae_eq (pseisH_lap_ae P)

/-- **The Laplacian maps `Ψ_P` to `Ψ_{P.lap}` in `L²(tile)`.** -/
theorem toLp_lap_pseisS (P : Profile) : ((memLp_lap_pseisS P).toLp _ : H) = pseisH P.lap := by
  refine Lp.ext ?_
  filter_upwards [(memLp_lap_pseisS P).coeFn_toLp, pseisH_lap_ae P] with z h1 h2
  rw [h1, h2]

/-- **`ΔΨ_P` has no constant part**: `⟪1, Ψ_{P.lap}⟫ = 0`. -/
theorem inner_one_lap (P : Profile) : inner ℂ oneH (pseisH P.lap) = 0 := by
  rw [TrackD1.inner_one_pseis, hhat_lap_one, mul_zero]

/-- **In the Eisenstein transform `Δ` is multiplication by `¼ + t²`**:
`∫_tile conj E(·, ½ + it) Δ pseisS P = (¼ + t²) ∫_tile conj E(·, ½ + it) pseisS P` for `t ≠ 0`. -/
theorem eisCoeff_lap_pseisS (P : Profile) {t : ℝ} (ht : t ≠ 0) :
    ∫ z in tile, conj (RH.WaveSystem.TrackC2.Es (1 / 2 + t * I) z) * lap1 (pseisS P) z =
      ((1 / 4 + t ^ 2 : ℝ) : ℂ) * ∫ z in tile, conj (RH.WaveSystem.TrackC2.Es (1 / 2 + t * I) z) * pseisS P z := by
  have e1 : ∫ z in tile, conj (RH.WaveSystem.TrackC2.Es (1 / 2 + t * I) z) * lap1 (pseisS P) z = eisCoeff P.lap t := by
    unfold eisCoeff
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (pseisS_ae_pseis P.lap)] with z hz
    rw [lap_pseisS, hz]
  have e2 : ∫ z in tile, conj (RH.WaveSystem.TrackC2.Es (1 / 2 + t * I) z) * pseisS P z = eisCoeff P t := by
    unfold eisCoeff
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (pseisS_ae_pseis P)] with z hz
    rw [hz]
  rw [e1, e2, eisCoeff_eq P.lap ht, eisCoeff_eq P ht, eisT_lap]
  ring

/-- **Layer 2c, the Laplacian on the pseudo-Eisenstein series, for the assembly.** For every profile `P`:
the smooth series `pseisS P` is `C²` and `W`-invariant with `L²` class `pseisH P`; `Δ pseisS P = pseisS P.lap` at every point,
so `ΔΨ_P` lies in `L²(tile)` with class `Ψ_{P.lap}`; in transforms `eisT P.lap = (¼ + t²) eisT P` and `ĥ_{P.lap}(1) = 0`; and
`⟪Ψ_g, ΔΨ_P⟫ = (1/8π) ∫ (¼ + t²) eisT_P conj eisT_g` for every profile `g`. -/
theorem laplacian_eisenstein_transform (P : Profile) :
    C2 (pseisS P) ∧ (∀ (g : W) (z : ℍ), pseisS P (g • z) = pseisS P z) ∧
      (pseisH P : ℍ → ℂ) =ᵐ[(volume : Measure ℍ).restrict tile] pseisS P ∧
      (∀ z : ℍ, lap1 (pseisS P) z = pseisS P.lap z) ∧
      ((memLp_lap_pseisS P).toLp _ : H) = pseisH P.lap ∧
      (∀ t : ℝ, eisT P.lap t = ((1 / 4 + t ^ 2 : ℝ) : ℂ) * eisT P t) ∧ hhat P.lap 1 = 0 ∧
      ∀ g : Profile, inner ℂ (pseisH g) ((memLp_lap_pseisS P).toLp _ : H) =
        (1 / (8 * π) : ℂ) * ∫ t : ℝ, ((1 / 4 + t ^ 2 : ℝ) : ℂ) * eisT P t * conj (eisT g t) :=
  ⟨C2_pseisS P, pseisS_smul P, pseisH_ae_pseisS P, lap_pseisS P, toLp_lap_pseisS P, eisT_lap P, hhat_lap_one P,
    fun g => by rw [toLp_lap_pseisS, plancherel_lap]⟩

/-! ## Iterates: `Δⁿ Ψ_P = Ψ_{P.lapⁿ}` and `(¼ + t²)ⁿ` in the transform -/

theorem lap1_pseisS_eq (P : Profile) : lap1 (pseisS P) = pseisS P.lap := funext (lap_pseisS P)

/-- **`Δⁿ pseisS P = pseisS (P.lapⁿ)`**, as functions on `ℍ`. -/
theorem lap1_iterate_pseisS (P : Profile) (n : ℕ) : lap1^[n] (pseisS P) = pseisS (Profile.lap^[n] P) := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, lap1_pseisS_eq, ih, ← Function.iterate_succ_apply]

/-- **`Δⁿ` is multiplication by `(¼ + t²)ⁿ`** in the Eisenstein transform. -/
theorem eisT_iterate (P : Profile) (n : ℕ) (t : ℝ) :
    eisT (Profile.lap^[n] P) t = ((1 / 4 + t ^ 2 : ℝ) : ℂ) ^ n * eisT P t := by
  induction n generalizing P with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, ih, eisT_lap, pow_succ]; ring

end RH.WaveSystem.TrackE2
