import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Compactified.Hopf

/-!
# Concrete `ℓ = 1, κ_P = ∞` 3D `EAV` Georgi–Glashow Model (`GGLondonModel.lean`)

**Status:** `[AUTHOR: Antigravity — pending Claude 3-Lens review]` (`clay_complete = false`, `0` Clay seams `PROVED`).

Defines the **concrete** finite-volume 3D London-limit `SU(2)` Georgi–Glashow model (`ℓ = 1,
κ_P = ∞` endpoint of the `S-Class` deformed `ℤ³ × ℤ_ℓ` family with Eigen-Angle Villain `EAV`
plaquettes at `κ = β`) directly on `StatementsV3.SUN 2` and `StatementsV3.sunHaar 2`:

1. `tracelessOrbitMap V = V * iPauli3 * V⁻¹` satisfies `halfReTr (tracelessOrbitMap V) = 0`
   (`Tr Φ = 0`, the exact `κ_P = ∞` `S²` constraint).
2. `ggBoltzmann_gaugeInvariant`: exact invariance of the `EAV` Boltzmann weight under local `SUN 2`
   gauge transformations `ggGaugeAct`.
3. `unitary_temporalPlaq_halfReTr`: in unitary gauge (`Φ ≡ iPauli3`), `temporalPlaq` on `hopf a η ζ`
   has `halfReTr = cos(2 η)`, linking `ggBoltzmann` directly to `hopf_hop` (`m_W² = 4`).
4. **WARNING — DEFECTIVE / FALSE UNCONSTRAINED SURFACE (`A-6` / `C-2`):** `LocalGaugeInvObs` has a
   decorative `radius` (and lacks continuity/measurability), so `LatticePolyakovGap1` is **unconditionally
   false** (`PolyakovHonesty.not_latticePolyakovGap1`). Retained solely for downstream compatibility;
   superseded by `StrictLocalObs.StrictLocalGaugeInvObs` and the open target `StrictLatticePolyakovGap1`
   (`4 ≤ L` avoids `L ∈ {1, 2}` periodic wraparound coincidences, `A-12`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Compactified

open StatementsV3 MeasureTheory
open scoped Real BigOperators

/-- 3D periodic discrete torus `(ℤ / Lℤ)³` (matching `StatementsV3.LatticeSite`). -/
abbrev Site3 (L : ℕ) : Type := Fin 3 → ZMod L

/-- Oriented spatial links `(x, μ)` on `Site3 L`. -/
abbrev Link3 (L : ℕ) : Type := Site3 L × Fin 3

/-- Unit lattice shift `x + e_μ` on `Site3 L` (`Pi.single μ 1`, matching `StatementsV3`). -/
def shiftSite {L : ℕ} (x : Site3 L) (μ : Fin 3) : Site3 L :=
  x + Pi.single μ 1

lemma shiftSite_comm {L : ℕ} (x : Site3 L) (j k : Fin 3) :
    shiftSite (shiftSite x j) k = shiftSite (shiftSite x k) j := by
  simp only [shiftSite, add_right_comm]

/-- Translation `x + z` on `Site3 L`. -/
def addSite {L : ℕ} (x z : Site3 L) : Site3 L := fun i => x i + z i

/-- 1D shortest periodic distance on `ZMod L` (`min (val d) (L - val d)`). -/
def torusCoordDist (L : ℕ) (a b : ZMod L) : ℕ :=
  let d := (a - b).val
  min d (L - d)

/-- `ℓ¹` periodic torus distance on `Site3 L`. -/
def torusDist3 (L : ℕ) (x y : Site3 L) : ℝ :=
  ∑ i : Fin 3, (torusCoordDist L (x i) (y i) : ℝ)

theorem torusDist3_nonneg (L : ℕ) (x y : Site3 L) : 0 ≤ torusDist3 L x y :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- Spatial plaquette holonomy `U_{x,j} U_{x+e_j,k} U_{x+e_k,j}⁻¹ U_{x,k}⁻¹` in any group `G`. -/
def spatialPlaq {L : ℕ} {G : Type*} [Group G] (U : Link3 L → G) (x : Site3 L) (j k : Fin 3) : G :=
  U (x, j) * U (shiftSite x j, k) * (U (shiftSite x k, j))⁻¹ * (U (x, k))⁻¹

/-- The 3 positively oriented spatial plaquette planes `(0,1), (0,2), (1,2)` at `x`. -/
def spatialPlaqPlane {L : ℕ} {G : Type*} [Group G] (U : Link3 L → G) (x : Site3 L)
    (p : Fin 3) : G :=
  match p with
  | ⟨0, _⟩ => spatialPlaq U x 0 1
  | ⟨1, _⟩ => spatialPlaq U x 0 2
  | ⟨2, _⟩ => spatialPlaq U x 1 2

/-- Temporal (`ℤ₁`) plaquette holonomy `U_{x,μ} Φ(x + e_μ) U_{x,μ}⁻¹ Φ(x)⁻¹` in any group `G`. -/
def temporalPlaq {L : ℕ} {G : Type*} [Group G] (U : Link3 L → G) (Φ : Site3 L → G)
    (x : Site3 L) (μ : Fin 3) : G :=
  U (x, μ) * Φ (shiftSite x μ) * (U (x, μ))⁻¹ * (Φ x)⁻¹

/-- Conjugation invariance of `halfReTr` on `SUN 2` (from `StatementsV3.trace_conj_SUN`). -/
theorem halfReTr_conj (g A : SUN 2) : halfReTr (g * A * g⁻¹) = halfReTr A := by
  unfold halfReTr; rw [trace_conj_SUN]

theorem eavWeight_conj (b : ℝ) (g A : SUN 2) : eavWeight b (g * A * g⁻¹) = eavWeight b A := by
  unfold eavWeight classAngle; rw [halfReTr_conj]

/-- Adjoint orbit map `V ↦ V (i σ₃) V⁻¹ ∈ SUN 2` parametrizing the `tr = 0` two-sphere `S²`. -/
def tracelessOrbitMap (V : SUN 2) : SUN 2 := V * iPauli3 * V⁻¹

/-- Every element in the image of `tracelessOrbitMap` has `halfReTr = 0` (`κ_P = ∞` constraint). -/
theorem halfReTr_tracelessOrbitMap (V : SUN 2) : halfReTr (tracelessOrbitMap V) = 0 := by
  unfold tracelessOrbitMap; rw [halfReTr_conj]
  unfold halfReTr iPauli3
  simp [pauli3, Matrix.trace_fin_two]

/-- In unitary gauge (`Φ ≡ iPauli3`), `temporalPlaq` on `hopf a η ζ` has `halfReTr = cos(2 η)`. -/
theorem unitary_temporalPlaq_halfReTr (a η ζ : ℝ) :
    halfReTr (hopf a η ζ * iPauli3 * (hopf a η ζ)⁻¹ * iPauli3⁻¹) = Real.cos (2 * η) := by
  have hmat : ((hopf a η ζ * iPauli3 * (hopf a η ζ)⁻¹ * iPauli3⁻¹ : SUN 2) :
      Matrix (Fin 2) (Fin 2) ℂ) =
      hopfMat a η ζ * pauli3 * star (hopfMat a η ζ) * pauli3 := by
    change hopfMat a η ζ * (Complex.I • pauli3) * star (hopfMat a η ζ) *
        star (Complex.I • pauli3) = _
    have hstar : star (Complex.I • pauli3) = (-Complex.I) • pauli3 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3, Matrix.star_apply]
    rw [hstar]
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
    have hI : -Complex.I * Complex.I = (1 : ℂ) := by ring_nf; simp
    rw [hI, one_smul]
  unfold halfReTr
  rw [hmat]
  have hcomm : Matrix.trace (hopfMat a η ζ * pauli3 * star (hopfMat a η ζ) * pauli3) =
      Matrix.trace (pauli3 * (hopfMat a η ζ * pauli3 * star (hopfMat a η ζ))) :=
    Matrix.trace_mul_comm _ pauli3
  rw [hcomm]
  simpa only [Matrix.mul_assoc] using hopf_hop a η ζ

/-- Configuration space of 3D `SU(2)` London-limit Georgi–Glashow (`links × holonomies`). -/
abbrev GGConfig (L : ℕ) : Type := (Link3 L → SUN 2) × (Site3 L → SUN 2)

/-- Local `SU(2)` gauge transformation on `GGConfig L`. -/
def ggGaugeAct {L : ℕ} (g : Site3 L → SUN 2) (cfg : GGConfig L) : GGConfig L :=
  (fun e => g e.1 * cfg.1 e * (g (shiftSite e.1 e.2))⁻¹,
   fun x => g x * cfg.2 x * (g x)⁻¹)

/-- Lattice translation of `GGConfig L` by `z : Site3 L`. -/
def shiftGGConfig {L : ℕ} (z : Site3 L) (cfg : GGConfig L) : GGConfig L :=
  (fun e => cfg.1 (addSite e.1 z, e.2), fun x => cfg.2 (addSite x z))

/-- Concrete `EAV` Boltzmann weight on `GGConfig L` (`[NeZero L]`, `κ = b`, `κ_P = ∞`). -/
def ggBoltzmann (L : ℕ) [NeZero L] (b : ℝ) (cfg : GGConfig L) : ℝ :=
  (∏ x : Site3 L, ∏ p : Fin 3, eavWeight b (spatialPlaqPlane cfg.1 x p)) *
    (∏ e : Link3 L, eavWeight b (temporalPlaq cfg.1 cfg.2 e.1 e.2))

private lemma conj_plaq4 {G : Type*} [Group G] (a b c d u₁ u₂ u₃ u₄ : G) :
    (a * u₁ * b⁻¹) * (b * u₂ * c⁻¹) * (d * u₃ * c⁻¹)⁻¹ * (a * u₄ * d⁻¹)⁻¹ =
      a * (u₁ * u₂ * u₃⁻¹ * u₄⁻¹) * a⁻¹ := by group

private lemma conj_temp4 {G : Type*} [Group G] (a b u φ₁ φ₀ : G) :
    (a * u * b⁻¹) * (b * φ₁ * b⁻¹) * (a * u * b⁻¹)⁻¹ * (a * φ₀ * a⁻¹)⁻¹ =
      a * (u * φ₁ * u⁻¹ * φ₀⁻¹) * a⁻¹ := by group

/-- Exact local `SU(2)` gauge invariance of `ggBoltzmann`. -/
theorem ggBoltzmann_gaugeInvariant {L : ℕ} [NeZero L] (b : ℝ) (g : Site3 L → SUN 2)
    (cfg : GGConfig L) : ggBoltzmann L b (ggGaugeAct g cfg) = ggBoltzmann L b cfg := by
  have hspat : ∀ (x : Site3 L) (j k : Fin 3),
      eavWeight b (spatialPlaq (ggGaugeAct g cfg).1 x j k) =
        eavWeight b (spatialPlaq cfg.1 x j k) := by
    intro x j k
    have hconj : spatialPlaq (ggGaugeAct g cfg).1 x j k =
        g x * spatialPlaq cfg.1 x j k * (g x)⁻¹ := by
      dsimp [spatialPlaq, ggGaugeAct]
      rw [shiftSite_comm x j k]
      exact conj_plaq4 _ _ _ _ _ _ _ _
    rw [hconj, eavWeight_conj]
  have hplane : ∀ (x : Site3 L) (p : Fin 3),
      eavWeight b (spatialPlaqPlane (ggGaugeAct g cfg).1 x p) =
        eavWeight b (spatialPlaqPlane cfg.1 x p) := by
    intro x p
    rcases p with ⟨_ | _ | _ | n, hp⟩
    · exact hspat x 0 1
    · exact hspat x 0 2
    · exact hspat x 1 2
    · omega
  have htemp : ∀ (x : Site3 L) (μ : Fin 3),
      eavWeight b (temporalPlaq (ggGaugeAct g cfg).1 (ggGaugeAct g cfg).2 x μ) =
        eavWeight b (temporalPlaq cfg.1 cfg.2 x μ) := by
    intro x μ
    have hconj : temporalPlaq (ggGaugeAct g cfg).1 (ggGaugeAct g cfg).2 x μ =
        g x * temporalPlaq cfg.1 cfg.2 x μ * (g x)⁻¹ := by
      dsimp [temporalPlaq, ggGaugeAct]
      exact conj_temp4 _ _ _ _ _
    rw [hconj, eavWeight_conj]
  unfold ggBoltzmann
  simp only [hplane, htemp]

/-- Canonical product Haar × `S²`-orbit probability measure on `GGConfig L`. -/
def ggBaseMeasure (L : ℕ) [NeZero L] : Measure (GGConfig L) :=
  (Measure.pi fun _ : Link3 L => sunHaar 2).prod
    (Measure.pi fun _ : Site3 L => Measure.map tracelessOrbitMap (sunHaar 2))

/-- Unnormalized `EAV` Georgi–Glashow partition function on `Site3 L`. -/
def ggPartition (L : ℕ) [NeZero L] (b : ℝ) : ℝ :=
  ∫ cfg, ggBoltzmann L b cfg ∂(ggBaseMeasure L)

/-- Concrete `EAV` Georgi–Glashow expectation on `Site3 L`. -/
def ggExpect (L : ℕ) [NeZero L] (b : ℝ) (F : GGConfig L → ℝ) : ℝ :=
  (∫ cfg, F cfg * ggBoltzmann L b cfg ∂(ggBaseMeasure L)) / ggPartition L b

/-- Connected two-point expectation on `GGConfig L`. -/
def ggConn (L : ℕ) [NeZero L] (b : ℝ) (F G : GGConfig L → ℝ) : ℝ :=
  ggExpect L b (fun cfg => F cfg * G cfg) - ggExpect L b F * ggExpect L b G

/-- **DEFECTIVE / FALSE UNCONSTRAINED SURFACE (`A-6` / `C-2`, retained for compatibility):**
`radius` is decorative (unconstrained in `eval`) and `eval` lacks continuity/measurability; refuted via
`StrictLocalObs.antipodalPartner` in `PolyakovHonesty.not_latticePolyakovGap1`. Superseded by `StrictLocalObs.StrictLocalGaugeInvObs`. -/
structure LocalGaugeInvObs where
  radius : ℕ
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  eval : ∀ L : ℕ, GGConfig L → ℝ
  abs_le : ∀ (L : ℕ) (cfg : GGConfig L), |eval L cfg| ≤ bound
  gauge_inv : ∀ (L : ℕ) (g : Site3 L → SUN 2) (cfg : GGConfig L),
    eval L (ggGaugeAct g cfg) = eval L cfg

/-- Spatial translation of a local observable by `z : Site3 L`. -/
def shiftObs {L : ℕ} (z : Site3 L) (F : LocalGaugeInvObs) (cfg : GGConfig L) : ℝ :=
  F.eval L (shiftGGConfig z cfg)

/-- **DEFECTIVE / FALSE UNCONSTRAINED SURFACE (`A-6` / `C-2`, NOT a live target):**
Unconstrained decay statement over `LocalGaugeInvObs` (decorative `radius`), unconditionally refuted
(`¬ LatticePolyakovGap1`) in `PolyakovHonesty.not_latticePolyakovGap1`; superseded by `StrictLocalObs.StrictLatticePolyakovGap1` (**OPEN**). -/
def LatticePolyakovGap1 : Prop :=
  ∃ b₀ c : ℝ, 0 < b₀ ∧ 0 < c ∧
    ∀ b : ℝ, b₀ ≤ b →
      ∀ F G : LocalGaugeInvObs, ∃ K : ℝ, 0 ≤ K ∧
        ∀ (L : ℕ) (hL : 4 ≤ L), ∀ z : Site3 L,
          letI : NeZero L := ⟨by omega⟩
          |ggConn L b (F.eval L) (shiftObs z G)| ≤
            K * Real.exp (-Real.exp (-c * b) * torusDist3 L 0 z)

end YMCentre.Compactified
