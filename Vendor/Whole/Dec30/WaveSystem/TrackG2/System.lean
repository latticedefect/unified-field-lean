import Vendor.Whole.Dec30.WaveSystem.TrackG2.Spaces
import Vendor.Nov01.Scattering

/-!
# Wave system, layer L5, Track G2, module 2: the Lax–Phillips system of the surface

**Hits used by name** (found-table in module 1).
* `Definitions/Def_RH_Triangle_Scattering.lean`: **`RH.Paths.Scattering.LaxPhillips`**, `LaxPhillips.K`, `LaxPhillips.Z`,
  `LaxPhillips.IsEigen`, `LaxPhillips.ModularSpectrum`.
* `Vendor/Nov01/Scattering.lean`: **`Z_add_vendored`**, **`norm_Z_le_vendored`**, **`eigen_re_nonpos_vendored`**,
  `norm_eigenmode_vendored`, **`rh_iff_LP_vertical_vendored`**, **`rh_iff_LP_decay_vendored`**.
* Track F2: `wave`, `wave_zero`, `wave_add`, `outRep`, `inRep`, `scat`, **`outRep_eq_scat`**.
* Track G1 (plan, L5): the statement of `scat_orth`, here the hypothesis **`ScatOrth`**.
* Module 1: `expL`, `Dp`, `Dm`, `mem_Dp`, `mem_Dm`, `Dp_closed`, `wave_mem_Dp`, `wave_mem_Dm`, `DmL2_eq_orth_orth`.

## Here

* **`ScatOrth`**: Track G1's orthogonality, `f ∈ DmL2ᗮ → g ∈ DmL2 → ⟪expL, g⟫ = 0 → ⟪f, scat g⟫ = 0`, with G1's binders.
* **`Dp_le_Dm_orth`**: `ScatOrth → Dp ≤ Dmᗮ`. For `x ∈ D₊`, `y ∈ D₋`: `⟪x, y⟫ = ⟪outRep x, outRep y⟫ = ⟪outRep x, scat (inRep y)⟫`,
  and `outRep x` is supported in `[0, ∞)`, `inRep y` in `(−∞, 0]` with `⟪expL, inRep y⟫ = 0`.
* **`surfaceLP h : LaxPhillips En`** with `U = wave`, `Dp`, `Dm`; `surfaceLP_U`, `surfaceLP_Dp`, `surfaceLP_Dm`.
* `continuous_U`: the wave group of the system is strongly continuous (`continuous_wave`).
* **`K h = (D₊ ⊔ D₋)ᗮ`**, **`Z h t x = P_K (wave t x)`**; `Z_mem_K`; `mem_K` (`K = D₊ᗮ ⊓ D₋ᗮ`); `comap_orthogonal` (a unitary carries
  orthogonal complements); **`mem_Dp_orth_iff`**: `x ⊥ D₊ ⟺ outRep x` is supported in `(−∞, 0]`; **`mem_Dm_orth_iff`**:
  `x ⊥ D₋ ⟺ inRep x ∈ (DmL2 ⊓ (ℂ expL)ᗮ)ᗮ`; **`mem_K_iff`**, the two together.
* The tree's general facts for the surface, by name: **`Z_add`** (the semigroup law on `K`), **`norm_Z_le`** (contraction),
  **`eigen_re_nonpos`**, `norm_eigenmode`, and, given the Lax–Phillips identification `ModularSpectrum` of this system,
  **`rh_iff_vertical`** and **`rh_iff_decay`**.

**Which theorems carry `ScatOrth`.** Every declaration of this module that mentions `surfaceLP`, `K` or `Z` takes `h : ScatOrth`:
it enters only through the field `orth`. `ScatOrth` itself, `LP_Z_mem_K`, `comap_orthogonal`, `mem_Dp_orth_iff`,
`mem_Dm_orth_iff` do not.
Module 6 (`Surface.lean`) discharges it with Track G1's `scat_orth`: `surface = surfaceLP scatOrth`.

## What is not here

The proof of `ScatOrth` (Track G1's `scat_orth`; module 6 plugs it in as `scatOrth` and builds `surface`). `K ≠ ⊥` and the
eigenvalues of `Z` (G1's stretch: resonance vectors in `K`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackG2

open MeasureTheory Set Filter Complex
open scoped InnerProductSpace ComplexConjugate Topology

open RH.WaveSystem.TrackB (L2R transl DmL2)
open RH.WaveSystem.TrackF2 (En wave inRep outRep scat)

/-! ## 1. The orthogonality, from Track G1's statement -/

/-- **Track G1's orthogonality** (`scat_orth`): for `f` supported in `[0, ∞)` and `g` supported in `(−∞, 0]` with
`⟪expL, g⟫ = 0`, `⟪f, scat g⟫ = 0`. The one constraint kills the residue of `φ(½ + it)` at `s = 1`. -/
def ScatOrth : Prop :=
  ∀ f g : L2R, f ∈ DmL2ᗮ → g ∈ DmL2 → ⟪expL, g⟫_ℂ = 0 → ⟪f, scat g⟫_ℂ = 0

/-- **`D₊ ⊥ D₋`**, from `ScatOrth`, `outRep = scat ∘ inRep` and unitarity of `outRep`. -/
theorem Dp_le_Dm_orth (h : ScatOrth) : Dp ≤ Dmᗮ := by
  intro x hx
  rw [Submodule.mem_orthogonal]
  intro y hy
  rw [mem_Dm] at hy
  have h0 := h _ _ (mem_Dp.1 hx) hy.1 hy.2
  rw [← TrackF2.outRep_eq_scat, LinearIsometryEquiv.inner_map_map] at h0
  exact inner_eq_zero_symm.mp h0

/-! ## 2. The Lax–Phillips system -/

/-- **The Lax–Phillips system of the modular surface** (continuous part): the free wave group on the spectral energy space,
the outgoing space `D₊ = outRep⁻¹(L²[0, ∞))`, the incoming space `D₋ = inRep⁻¹(L²(−∞, 0] ∩ expLᗮ)`. -/
def surfaceLP (h : ScatOrth) : RH.Paths.Scattering.LaxPhillips En where
  U := wave
  U_zero := TrackF2.wave_zero
  U_add := TrackF2.wave_add
  Dp := Dp
  Dm := Dm
  Dp_closed := Dp_closed
  outgoing _ ht _ hx := wave_mem_Dp ht hx
  incoming _ ht _ hx := wave_mem_Dm ht hx
  orth := Dp_le_Dm_orth h

variable (h : ScatOrth)

theorem surfaceLP_U : (surfaceLP h).U = wave := rfl

theorem surfaceLP_Dp : (surfaceLP h).Dp = Dp := rfl

theorem surfaceLP_Dm : (surfaceLP h).Dm = Dm := rfl

/-- **The interaction space** `K = (D₊ ⊔ D₋)ᗮ`. -/
abbrev K : Submodule ℂ En := (surfaceLP h).K

/-- **The Lax–Phillips compression** `Z(t) = P_K wave(t)`. -/
abbrev Z (t : ℝ) (x : En) : En := (surfaceLP h).Z t x

/-- The wave group of the system is strongly continuous (`continuous_wave`). -/
theorem continuous_U (x : En) : Continuous fun t => (surfaceLP h).U t x := TrackF2.continuous_wave x

theorem LP_Z_mem_K {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (L : RH.Paths.Scattering.LaxPhillips H) (t : ℝ) (x : H) : L.Z t x ∈ L.K :=
  Submodule.starProjection_apply_mem _ _

theorem Z_mem_K (t : ℝ) (x : En) : Z h t x ∈ K h := LP_Z_mem_K _ t x

theorem mem_K {x : En} : x ∈ K h ↔ x ∈ Dpᗮ ∧ x ∈ Dmᗮ := by
  show x ∈ (Dp ⊔ Dm)ᗮ ↔ _
  rw [← Submodule.inf_orthogonal, Submodule.mem_inf]

/-! ## 3. `K` in the two translation representations -/

/-- A unitary carries orthogonal complements: `(S.comap e)ᗮ = Sᗮ.comap e`. -/
theorem comap_orthogonal {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (e : E ≃ₗᵢ[ℂ] F) (S : Submodule ℂ F) :
    (S.comap e.toLinearEquiv.toLinearMap)ᗮ = Sᗮ.comap e.toLinearEquiv.toLinearMap := by
  ext x
  simp only [Submodule.mem_orthogonal, Submodule.mem_comap]
  constructor
  · intro hx f hf
    have h1 := hx (e.symm f) (by simpa using hf)
    rwa [← e.inner_map_map, e.apply_symm_apply] at h1
  · intro hx y hy
    rw [← e.inner_map_map]
    exact hx _ hy

/-- **`x ⊥ D₊` iff its outgoing representation is supported in `(−∞, 0]`.** -/
theorem mem_Dp_orth_iff {x : En} : x ∈ Dpᗮ ↔ outRep x ∈ DmL2 := by
  rw [Dp, comap_orthogonal, Submodule.mem_comap, ← DmL2_eq_orth_orth]
  rfl

/-- **`x ⊥ D₋` iff its incoming representation is orthogonal to `L²(−∞, 0] ∩ expLᗮ`.** -/
theorem mem_Dm_orth_iff {x : En} : x ∈ Dmᗮ ↔ inRep x ∈ (DmL2 ⊓ (ℂ ∙ expL)ᗮ)ᗮ := by
  rw [Dm, comap_orthogonal, Submodule.mem_comap]
  rfl

/-- **`K` in the two representations**: `x ∈ K` iff `outRep x` is supported in `(−∞, 0]` and `inRep x ⊥ L²(−∞, 0] ∩ expLᗮ`. -/
theorem mem_K_iff {x : En} : x ∈ K h ↔ outRep x ∈ DmL2 ∧ inRep x ∈ (DmL2 ⊓ (ℂ ∙ expL)ᗮ)ᗮ := by
  rw [mem_K, mem_Dp_orth_iff, mem_Dm_orth_iff]

/-! ## 4. The tree's general facts, for the surface -/

/-- **The semigroup law** `Z(t + s) = Z(t) Z(s)` on `K`, `s, t ≥ 0` (`Z_add_vendored`). -/
theorem Z_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {x : En} (hx : x ∈ K h) : Z h (t + s) x = Z h t (Z h s x) :=
  (surfaceLP h).Z_add_vendored hs ht hx

/-- **`Z(t)` is a contraction** (`norm_Z_le_vendored`). -/
theorem norm_Z_le (t : ℝ) (x : En) : ‖Z h t x‖ ≤ ‖x‖ :=
  (surfaceLP h).norm_Z_le_vendored t x

/-- **Every eigenvalue of the surface's Lax–Phillips semigroup has `Re μ ≤ 0`** (`eigen_re_nonpos_vendored`). -/
theorem eigen_re_nonpos {μ : ℂ} (hμ : (surfaceLP h).IsEigen μ) : μ.re ≤ 0 :=
  (surfaceLP h).eigen_re_nonpos_vendored hμ

theorem norm_eigenmode {μ : ℂ} {x : En} (hx : ∀ t : ℝ, 0 ≤ t → Z h t x = Complex.exp (μ * t) • x) {t : ℝ} (ht : 0 ≤ t) :
    ‖Z h t x‖ = Real.exp (μ.re * t) * ‖x‖ :=
  (surfaceLP h).norm_eigenmode_vendored hx ht

/-- **Given the Lax–Phillips identification of this system, RH ⟺ its spectrum lies on `Re μ = −¼`**
(`rh_iff_LP_vertical_vendored`). -/
theorem rh_iff_vertical (hL : (surfaceLP h).ModularSpectrum) :
    RiemannHypothesis ↔ ∀ μ : ℂ, (surfaceLP h).IsEigen μ → μ.re = -1 / 4 :=
  (surfaceLP h).rh_iff_LP_vertical_vendored hL

/-- **Given the identification, RH ⟺ every eigenmode of the surface decays like `e^{−t/4}`** (`rh_iff_LP_decay_vendored`). -/
theorem rh_iff_decay (hL : (surfaceLP h).ModularSpectrum) :
    RiemannHypothesis ↔ ∀ (μ : ℂ) (x : En), x ∈ K h → x ≠ 0 →
      (∀ t : ℝ, 0 ≤ t → Z h t x = Complex.exp (μ * t) • x) →
      ∀ t : ℝ, 0 ≤ t → ‖Z h t x‖ ≤ Real.exp (-t / 4) * ‖x‖ :=
  (surfaceLP h).rh_iff_LP_decay_vendored hL

end RH.WaveSystem.TrackG2
