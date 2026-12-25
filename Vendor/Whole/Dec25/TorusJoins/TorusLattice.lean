import Vendor.Whole.Dec24.GravityLaw.HoleTable
import Vendor.Whole.Dec24.EisensteinTorus.TorusEisenstein
import Vendor.Whole.Dec22.HartnollAdelic.RankinTheta

/-!
# The symmetry torus of a Gowdy space-time carries the Eisenstein theta lattice

A join between Root II's space-time and Root I's waves (`dag/plans/2026-12-25_big_picture.md` §5, C1).

**Used by name.**
* Gravity: the T³ Gowdy metric `RH.GravityLaw.Gowdy.gowdy P Q λ` and its line element `quad_gowdy`
  (`Vendor/Whole/Dec24/GravityLaw/Gowdy/Metric.lean`), `quad` (`Defs.lean`), the shape `RH.GravityLaw.Root.gowdyPt P Q r = Q + i e^(−P)`
  (`Root/Wave.lean`), `gowdy_isVacuum_iff`, `waveP`, `waveQ`, `density`, `flux` (`Gowdy/Ricci.lean`); the hole's fields `kerrP`, `kerrQ`,
  `kerrLam`, `kerr_interior_isVacuum` (`KerrInterior.lean`) and its shape `RH.GravityLaw.HoleTable.holeShape`, `holeShape_re_tendsto`,
  `holeShape_im_tendsto` (`HoleTable.lean`).
* Waves: `RH.Paths.Scattering.latQ z (m, n) = |mz + n|²/Im z`, `latQ_eq`, `latQ_nonneg`, `latTheta`, `latPair`, `eisStar`
  (`Vendor/Whole/Dec22/HartnollAdelic/EisensteinTheta.lean`); `RH.EisensteinTorus.hasSum_mellin_latTheta`, `eisStar_rho`,
  `su3Torus_eq_eisStar` (`Vendor/Whole/Dec24/EisensteinTorus/TorusEisenstein.lean`), `rho`, `latQ_rho` (`RhoLattice.lean`);
  `RH.BilliardBound.rsF`, `latThetaR`, `latTheta_eq_ofReal`, `HeckeWave.rankin_continuation`
  (`Vendor/Whole/Dec22/HartnollAdelic/RankinTheta.lean`).

**New here.**
* `torusVec (m, n) = n ∂_σ + m ∂_δ`, the period vector `(m, n)` of the symmetry torus.
* **`quad_torus`**: `g(n ∂_σ + m ∂_δ, n ∂_σ + m ∂_δ) = e^(−τ) · latQ z (m, n)` at `z = Q + i e^(−P)`, for every `P`, `Q`, `λ`
  and every point. The symmetry torus is the lattice `ℤ z + ℤ` of the tree's theta series, scaled by the area `e^(−τ)`.
* **`torusTheta_gowdy`**: the theta series of the torus's own period lattice is `latTheta z (e^(−τ) t)`.
* **`torusEpstein_gowdy`**: its completed Epstein zeta function, `Σ_{p ≠ 0} Γ(s) (π g(p, p))^(−s)`, is `2 e^(sτ) E*(z, s)` for
  `Re s > 1`; `torusEpstein_continues`: so it continues to `ℂ ∖ {0, 1}` with `s ↔ 1 − s` (the factor `e^(sτ)` aside).
* **`hole_torus`**: the same for the Kerr hole on the wedge of `KerrInterior` (`M < r < r₊`, `|cos θ| < (r − M)/k`, where the
  torus area is a time; not the whole interior), with `z` the hole's path `holeShape`; the torus is the one with unit periods in
  `σ = φ` and `δ = t`, an identification put in by `torusVec`; with
  `hole_torus_degenerates`, along the path the torus's shape runs to `−Ω₊` and its height to `0`.
* The corners: **`corner_rho`**, the constant Gowdy field of shape `ρ` is a vacuum space-time whose torus is the hexagonal lattice,
  `g = e^(−τ)(2/√3)(m² + mn + n²)`, its Epstein zeta is `L(η₀)` and the SU(3) Yang–Mills torus's transform is that Epstein zeta
  less its edge; **`corner_i`**, the constant field of shape `i` (Kasner's `v = 0`) has the square torus, `g = e^(−τ)(m² + n²)`.
* **`rsF_torus`**: the Rankin–Selberg theta average of a Hecke wave is the table average of `|ψ|²` against the theta series of the
  symmetry torus of the constant Gowdy field of shape `z` at `τ = 0`; `rankin_torus` the continuation from it.

**Triviality check.** `quad_torus` is a computation, but it is not true by construction: the two sides are defined in two files that do
not mention each other (the metric's `σδ` block and the theta series' form), and the identity fixes which period is `m` and which is
`n` (`v₂ = n`, `v₃ = m`). `torusTheta_gowdy` and `torusEpstein_gowdy` are consequences of it and of the tree's Mellin identity. The
Rankin–Selberg restatement `rsF_torus` is a rewording of the definition of `rsF` once the torus theta is identified: it is stated to
put the wave average in the space-time's words and adds no analytic content. The corners: neither the rotating hole nor any Kerr
interior sits at `ρ` or at `i` for long — its shape runs to the real point `−Ω₊` (`hole_torus_degenerates`); the configurations at the
corners are the homogeneous (constant-shape) Gowdy space-times, which is what `corner_rho` and `corner_i` say.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.TorusJoins

open Real Filter Set UpperHalfPlane RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Gowdy RH.GravityLaw.Root
  RH.Paths.Scattering
open scoped Topology

/-! ## 1. The identity -/

/-- The period vector `(m, n)` of the symmetry torus: `n ∂_σ + m ∂_δ`. -/
def torusVec (p : ℤ × ℤ) : Coord 4 := ![0, 0, (p.2 : ℝ), (p.1 : ℝ)]

theorem gowdyPt_re' (P Q : Coord 2 → ℝ) (r : Coord 2) : (gowdyPt P Q r).re = Q r := rfl

theorem gowdyPt_im' (P Q : Coord 2 → ℝ) (r : Coord 2) : (gowdyPt P Q r).im = Real.exp (-P r) := rfl

/-- **The symmetry torus of a Gowdy space-time carries the Eisenstein theta lattice.** For every `P`, `Q`, `λ` and every point `x`,
the Gowdy metric on the period vector `(m, n)` is `e^(−τ)` times the form `latQ z (m, n) = |mz + n|²/Im z` at `z = Q + i e^(−P)`. -/
theorem quad_torus (P Q lam : Coord 2 → ℝ) (x : Coord 4) (p : ℤ × ℤ) :
    quad (gowdy P Q lam) x (torusVec p) = Real.exp (-x 0) * latQ (gowdyPt P Q (base x)) p := by
  rw [quad_gowdy, latQ_eq, gowdyPt_re', gowdyPt_im']
  simp only [torusVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  have hE : Real.exp (-P (base x)) ≠ 0 := Real.exp_ne_zero _
  have h1 : Real.exp (P (base x)) = (Real.exp (-P (base x)))⁻¹ := by rw [Real.exp_neg, inv_inv]
  rw [h1]
  field_simp
  ring

/-- The theta series of the period lattice of the symmetry torus in the metric `g` at `x`: `Σ_{(m,n)} e^{−πt g(p, p)}`. -/
def torusTheta (g : MetricField 4) (x : Coord 4) (t : ℝ) : ℂ :=
  ∑' p : ℤ × ℤ, ((rexp (-π * t * quad g x (torusVec p)) : ℝ) : ℂ)

/-- **The torus's own theta series is the tree's lattice theta**, at the area-scaled time: `Θ_torus(t) = latTheta z (e^(−τ) t)`. -/
theorem torusTheta_gowdy (P Q lam : Coord 2 → ℝ) (x : Coord 4) (t : ℝ) :
    torusTheta (gowdy P Q lam) x t = latTheta (gowdyPt P Q (base x)) (Real.exp (-x 0) * t) := by
  unfold torusTheta latTheta
  refine tsum_congr fun p => ?_
  rw [quad_torus]
  congr 2
  ring

/-- `mellin (Θ_z − 1) s = 2 E*(z, s)` for `Re s > 1`. -/
theorem mellin_latTheta_eq (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t : ℝ => latTheta z t - 1) s = 2 * eisStar z s := by
  have h := ((latPair z).hasMellin (s := s) (by simpa [latPair] using hs)).2
  have h' : mellin (fun t => latTheta z t - 1) s = (latPair z).Λ s := h
  rw [h']
  unfold eisStar
  ring

/-- **The completed Epstein zeta function of the symmetry torus is the completed Eisenstein series**: for `Re s > 1`,
`Σ_{p ≠ 0} Γ(s) (π g(p, p))^(−s) = 2 e^{sτ} E*(z, s)`, `z = Q + i e^(−P)` the shape at `x`. -/
theorem torusEpstein_gowdy (P Q lam : Coord 2 → ℝ) (x : Coord 4) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : ℤ × ℤ => if p = 0 then 0 else
        Complex.Gamma s / (((π * quad (gowdy P Q lam) x (torusVec p) : ℝ)) : ℂ) ^ s)
      (2 * ((Real.exp (x 0) : ℝ) : ℂ) ^ s * eisStar (gowdyPt P Q (base x)) s) := by
  set z := gowdyPt P Q (base x) with hz
  have h1 := (RH.EisensteinTorus.hasSum_mellin_latTheta z hs).mul_left (((Real.exp (x 0) : ℝ) : ℂ) ^ s)
  rw [mellin_latTheta_eq z hs] at h1
  have hE : (((Real.exp (x 0)) : ℝ) : ℂ) ^ s * (((Real.exp (-x 0)) : ℝ) : ℂ) ^ s = 1 := by
    rw [← Complex.mul_cpow_ofReal_nonneg (Real.exp_pos _).le (Real.exp_pos _).le, ← Complex.ofReal_mul, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, Complex.ofReal_one, Complex.one_cpow]
  have hE0 : (((Real.exp (x 0)) : ℝ) : ℂ) ^ s ≠ 0 := left_ne_zero_of_mul_eq_one hE
  have hE' : (((Real.exp (-x 0)) : ℝ) : ℂ) ^ s = ((((Real.exp (x 0)) : ℝ) : ℂ) ^ s)⁻¹ :=
    eq_inv_of_mul_eq_one_right hE
  convert h1 using 1
  · funext p
    by_cases hp : p = 0
    · simp [hp]
    · rw [if_neg hp, if_neg hp, quad_torus, ← hz]
      have hQ : 0 < π * latQ z p := mul_pos Real.pi_pos (latQ_pos z hp)
      have hX : (((π * latQ z p : ℝ)) : ℂ) ^ s ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => (Complex.ofReal_ne_zero.2 hQ.ne') h.1
      have e : ((π * (Real.exp (-x 0) * latQ z p) : ℝ) : ℂ) = ((Real.exp (-x 0) : ℝ) : ℂ) * ((π * latQ z p : ℝ) : ℂ) := by
        push_cast; ring
      rw [e, Complex.mul_cpow_ofReal_nonneg (Real.exp_pos _).le hQ.le, hE']
      field_simp
  · ring

/-- The completed Epstein zeta function of the torus, `2 e^{sτ} E*(z, s)`, continued. -/
def torusEpstein (P Q : Coord 2 → ℝ) (x : Coord 4) (s : ℂ) : ℂ :=
  2 * ((Real.exp (x 0) : ℝ) : ℂ) ^ s * eisStar (gowdyPt P Q (base x)) s

/-- **It continues to `ℂ ∖ {0, 1}`**, with `e^{−sτ} Z(s)` invariant under `s ↦ 1 − s`. The residue clause is the residue of
`eisStar` at `s = 1`; the pole at `0` (`eisStar_residue_zero` in the tree) is not part of this statement. -/
theorem torusEpstein_continues (P Q : Coord 2 → ℝ) (x : Coord 4) :
    (∀ s : ℂ, s ≠ 0 → s ≠ 1 → DifferentiableAt ℂ (torusEpstein P Q x) s) ∧
    (∀ s : ℂ, ((Real.exp (x 0) : ℝ) : ℂ) ^ (-(1 - s)) * torusEpstein P Q x (1 - s) =
      ((Real.exp (x 0) : ℝ) : ℂ) ^ (-s) * torusEpstein P Q x s) ∧
    Tendsto (fun s : ℂ => (s - 1) * eisStar (gowdyPt P Q (base x)) s) (𝓝[≠] 1) (𝓝 (1 / 2)) := by
  have hc : ((Real.exp (x 0) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hpow : ∀ s : ℂ, ((Real.exp (x 0) : ℝ) : ℂ) ^ (-s) * ((Real.exp (x 0) : ℝ) : ℂ) ^ s = 1 := fun s => by
    rw [← Complex.cpow_add _ _ hc, neg_add_cancel, Complex.cpow_zero]
  refine ⟨fun s h0 h1 => ?_, fun s => ?_, eisStar_residue_one _⟩
  · unfold torusEpstein
    refine ((DifferentiableAt.const_cpow differentiableAt_id (Or.inl hc)).const_mul 2).mul
      (differentiableAt_eisStar _ h0 h1)
  · unfold torusEpstein
    rw [eisStar_one_sub]
    have e1 := hpow (1 - s)
    have e2 := hpow s
    calc ((Real.exp (x 0) : ℝ) : ℂ) ^ (-(1 - s)) * (2 * ((Real.exp (x 0) : ℝ) : ℂ) ^ (1 - s) *
          eisStar (gowdyPt P Q (base x)) s)
        = 2 * (((Real.exp (x 0) : ℝ) : ℂ) ^ (-(1 - s)) * ((Real.exp (x 0) : ℝ) : ℂ) ^ (1 - s)) *
          eisStar (gowdyPt P Q (base x)) s := by ring
      _ = 2 * (((Real.exp (x 0) : ℝ) : ℂ) ^ (-s) * ((Real.exp (x 0) : ℝ) : ℂ) ^ s) *
          eisStar (gowdyPt P Q (base x)) s := by rw [e1, e2]
      _ = _ := by ring

/-! ## 2. The hole -/

open RH.GravityLaw.KerrInterior RH.GravityLaw.HoleTable in
/-- **The symmetry torus of the rotating hole.** On the wedge of `KerrInterior` (`M < r < r₊`, `|cos θ| < (r − M)/k`) the Kerr
metric is the Gowdy metric of `kerrP`, `kerrQ`, `kerrLam`, a vacuum space-time; the three lattice clauses hold at every point
`x` (they are `quad_torus` and its corollaries for these fields); the torus with unit periods is `e^(−τ)` times the lattice of the hole's path `z = holeShape`, its theta
series is `latTheta z (e^(−τ) t)` and its completed Epstein zeta is `2 e^{sτ} E*(z, s)`. -/
theorem hole_torus {M a k : ℝ} (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) :
    IsVacuum (gowdy (kerrP M a k) (kerrQ M a k) (kerrLam M a k)) (base ⁻¹' wedge k) ∧
    (∀ (x : Coord 4) (p : ℤ × ℤ), quad (gowdy (kerrP M a k) (kerrQ M a k) (kerrLam M a k)) x (torusVec p) =
      Real.exp (-x 0) * latQ (holeShape M a k (base x)) p) ∧
    (∀ (x : Coord 4) (t : ℝ), torusTheta (gowdy (kerrP M a k) (kerrQ M a k) (kerrLam M a k)) x t =
      latTheta (holeShape M a k (base x)) (Real.exp (-x 0) * t)) ∧
    ∀ (x : Coord 4) {s : ℂ}, 1 < s.re →
      HasSum (fun p : ℤ × ℤ => if p = 0 then 0 else
          Complex.Gamma s / (((π * quad (gowdy (kerrP M a k) (kerrQ M a k) (kerrLam M a k)) x (torusVec p) : ℝ)) : ℂ) ^ s)
        (2 * ((Real.exp (x 0) : ℝ) : ℂ) ^ s * eisStar (holeShape M a k (base x)) s) :=
  ⟨kerr_interior_isVacuum hM hk hkM, fun x p => quad_torus _ _ _ x p, fun x t => torusTheta_gowdy _ _ _ x t,
    fun x _ hs => torusEpstein_gowdy _ _ _ x hs⟩

open RH.GravityLaw.KerrInterior RH.GravityLaw.HoleTable in
/-- **Along the path the hole's torus degenerates**: its shape runs to the real point `−Ω₊`, its height to `0`. -/
theorem hole_torus_degenerates {M a k Z₀ : ℝ} (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) :
    Tendsto (fun t => (holeShape M a k (pt t Z₀)).re) atTop (𝓝 (-RH.KerrComplexTime.omp M a)) ∧
    Tendsto (fun t => (holeShape M a k (pt t Z₀)).im) atTop (𝓝 0) :=
  ⟨holeShape_re_tendsto hM hk hkM hZ, holeShape_im_tendsto a hM hk hZ⟩

/-! ## 3. The corners -/

/-- The constant Gowdy field of shape `z`. -/
def constP (z : ℍ) : Coord 2 → ℝ := fun _ => -Real.log z.im

/-- The constant Gowdy field of shape `z`. -/
def constQ (z : ℍ) : Coord 2 → ℝ := fun _ => z.re

theorem gowdyPt_const (z : ℍ) (r : Coord 2) : gowdyPt (constP z) (constQ z) r = z := by
  apply UpperHalfPlane.ext
  apply Complex.ext
  · exact gowdyPt_re' _ _ r
  · show Real.exp (-(-Real.log z.im)) = z.im
    rw [neg_neg, Real.exp_log z.im_pos]

/-- **The constant Gowdy field of every shape is a vacuum space-time**, with `λ = 0`, at every point. -/
theorem const_isVacuum (z : ℍ) : IsVacuum (gowdy (constP z) (constQ z) (fun _ => 0)) Set.univ := by
  have hc : ∀ i, ∀ c : ℝ, coordPartial i (fun _ : Coord 2 => c) = fun _ => 0 := fun i c =>
    funext fun r => coordPartial_const _ _ _
  have h := (gowdy_isVacuum_iff (P := constP z) (Q := constQ z) (lam := fun _ => 0) isOpen_univ
    (fun r _ => contDiffAt_const) (fun r _ => contDiffAt_const) (fun r _ => contDiffAt_const)).2 ?_
  · simpa using h
  · have hP : ∀ i, coordPartial i (constP z) = fun _ => 0 := fun i => hc i _
    have hQ : ∀ i, coordPartial i (constQ z) = fun _ => 0 := fun i => hc i _
    refine ⟨fun r _ => ?_, fun r _ => ?_⟩
    · simp only [waveP, waveQ, hP, hQ, hc]; simp
    · simp only [density, flux, hP, hQ]; simp

/-- **The corner `ρ`: the hexagonal torus and the SU(3) Yang–Mills torus.** The constant Gowdy field of shape `ρ = e^{iπ/3}` is a
vacuum space-time; its symmetry torus is `g(p, p) = e^(−τ) (2/√3)(m² + mn + n²)`; for `Re s > 1` its completed Epstein zeta is
`2 e^{sτ} · 3 (√3/2π)^s Γ(s) L(η₀, s)`; and the area transform of the SU(3) torus is `(2π√3)^s/6 · e^{−sτ}` times that Epstein
zeta, less `Γ(s) 3^s ζ(2s)`. -/
theorem corner_rho :
    IsVacuum (gowdy (constP RH.EisensteinTorus.rho) (constQ RH.EisensteinTorus.rho) (fun _ => 0)) Set.univ ∧
    (∀ (x : Coord 4) (p : ℤ × ℤ),
      quad (gowdy (constP RH.EisensteinTorus.rho) (constQ RH.EisensteinTorus.rho) (fun _ => 0)) x (torusVec p) =
        Real.exp (-x 0) * (2 / Real.sqrt 3 * ((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 : ℤ) : ℝ))) ∧
    ∀ (x : Coord 4) {s : ℂ}, 1 < s.re →
      HasSum (fun p : ℤ × ℤ => if p = 0 then 0 else Complex.Gamma s / (((π *
          quad (gowdy (constP RH.EisensteinTorus.rho) (constQ RH.EisensteinTorus.rho) (fun _ => 0)) x (torusVec p) : ℝ)) : ℂ) ^ s)
        (2 * ((Real.exp (x 0) : ℝ) : ℂ) ^ s *
          (3 * ((Real.sqrt 3 / (2 * Real.pi) : ℝ) : ℂ) ^ s * Complex.Gamma s * RH.PhotonSector.Leta0 s)) ∧
      mellin (fun t => ((Real.exp (-t) * RH.SU3Torus.su3Torus t : ℝ) : ℂ)) s =
        ((2 * Real.pi * Real.sqrt 3 : ℝ) : ℂ) ^ s / 6 * ((Real.exp (x 0) : ℝ) : ℂ) ^ (-s) *
          (2 * ((Real.exp (x 0) : ℝ) : ℂ) ^ s * eisStar RH.EisensteinTorus.rho s) -
        Complex.Gamma s * 3 ^ s * riemannZeta (2 * s) := by
  refine ⟨const_isVacuum _, fun x p => ?_, fun x s hs => ⟨?_, ?_⟩⟩
  · rw [quad_torus, gowdyPt_const, RH.EisensteinTorus.latQ_rho]
  · have h := torusEpstein_gowdy (constP RH.EisensteinTorus.rho) (constQ RH.EisensteinTorus.rho) (fun _ => 0) x hs
    rwa [gowdyPt_const, RH.EisensteinTorus.eisStar_rho hs] at h
  · have hc : ((Real.exp (x 0) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    have hpow : ((Real.exp (x 0) : ℝ) : ℂ) ^ (-s) * ((Real.exp (x 0) : ℝ) : ℂ) ^ s = 1 := by
      rw [← Complex.cpow_add _ _ hc, neg_add_cancel, Complex.cpow_zero]
    rw [RH.EisensteinTorus.su3Torus_eq_eisStar hs]
    linear_combination (-(((2 * Real.pi * Real.sqrt 3 : ℝ) : ℂ) ^ s / 3 * eisStar RH.EisensteinTorus.rho s)) * hpow

/-- **The corner `i`: the square torus.** The constant Gowdy field of shape `i` (`P = Q = λ = 0`, Kasner's solution of velocity `0`) is
a vacuum space-time whose symmetry torus is `g(p, p) = e^(−τ)(m² + n²)`. -/
theorem corner_i :
    IsVacuum (gowdy (constP UpperHalfPlane.I) (constQ UpperHalfPlane.I) (fun _ => 0)) Set.univ ∧
    (∀ r, gowdyPt (constP UpperHalfPlane.I) (constQ UpperHalfPlane.I) r = UpperHalfPlane.I) ∧
    ∀ (x : Coord 4) (p : ℤ × ℤ),
      quad (gowdy (constP UpperHalfPlane.I) (constQ UpperHalfPlane.I) (fun _ => 0)) x (torusVec p) =
        Real.exp (-x 0) * ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) := by
  refine ⟨const_isVacuum _, gowdyPt_const _, fun x p => ?_⟩
  rw [quad_torus, gowdyPt_const, latQ_eq]
  simp [UpperHalfPlane.I_re, UpperHalfPlane.I_im]
  ring

/-! ## 4. The Rankin–Selberg integral against the torus -/

open RH.BilliardBound in
/-- **The Rankin–Selberg theta average of a wave is its average against the theta series of the symmetry torus**: `rsF ψ t`, the
integral over the table of `|ψ(z)|² Θ_z(t)`, is the integral of `|ψ(z)|²` against the theta series of the symmetry torus of the
constant Gowdy space-time of shape `z`, at `τ = 0`. -/
theorem rsF_torus (ψ : ℂ → ℂ) (t : ℝ) :
    rsF ψ t = ∫ z in tile, ‖ψ z‖ ^ 2 *
      (torusTheta (gowdy (constP z) (constQ z) (fun _ => 0)) (fun _ => 0) t).re := by
  unfold rsF
  refine MeasureTheory.setIntegral_congr_fun measurableSet_tile fun z _ => ?_
  rw [torusTheta_gowdy, gowdyPt_const, show Real.exp (-(fun _ : Fin 4 => (0 : ℝ)) 0) * t = t by simp,
    latTheta_eq_ofReal, Complex.ofReal_re]

open RH.BilliardBound in
/-- **The wave's Rankin–Selberg `L`-function from the torus average.** (The clause of `HeckeWave.rankin_continuation` saying
that `C n` are the wave's Fourier coefficients is not carried over: here `C` is only some sequence. Cite `rankin_continuation`
for the wave's own series.) With `F(t)` the table average of `|ψ|²` against the theta
series of the symmetry torus (`rsF_torus`), `R = Λ(F, F)/2` is holomorphic off `0, 1`, `R(1 − w) = R(w)`, `(w − 1) R(w) → ‖ψ‖²/2`,
and for real `σ > 1`, `R(σ) = Λ(2σ) ½ (2π)^{−σ} (∫ t^{σ−1}|K|²) Σ |C_n|² |n|^{−σ}` (`HeckeWave.rankin_continuation`). -/
theorem rankin_torus {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    (∀ t, rsF ψ t = ∫ z in tile, ‖ψ z‖ ^ 2 *
      (torusTheta (gowdy (constP z) (constQ z) (fun _ => 0)) (fun _ => 0) t).re) ∧
    ∃ C : ℤ → ℂ,
      (∀ w : ℂ, w ≠ 0 → w ≠ 1 → DifferentiableAt ℂ h.rsR w) ∧
      (∀ w : ℂ, h.rsR (1 - w) = h.rsR w) ∧
      Tendsto (fun w : ℂ => (w - 1) * h.rsR w) (𝓝[≠] 1) (𝓝 ((rsM ψ : ℂ) / 2)) ∧
      ∀ σ : ℝ, 1 < σ → h.rsR σ = completedRiemannZeta (2 * σ) *
        (((2 * π) ^ (-σ) * besselSq (s - 1 / 2) σ * (∑' n : ℤ, ‖C n‖ ^ 2 * |(n : ℝ)| ^ (-σ)) / 2 : ℝ) : ℂ) := by
  obtain ⟨C, -, h1, h2, h3, h4⟩ := h.rankin_continuation
  exact ⟨rsF_torus ψ, C, h1, h2, h3, h4⟩

end RH.TorusJoins

#print axioms RH.TorusJoins.quad_torus
#print axioms RH.TorusJoins.torusTheta_gowdy
#print axioms RH.TorusJoins.torusEpstein_gowdy
#print axioms RH.TorusJoins.torusEpstein_continues
#print axioms RH.TorusJoins.hole_torus
#print axioms RH.TorusJoins.hole_torus_degenerates
#print axioms RH.TorusJoins.const_isVacuum
#print axioms RH.TorusJoins.corner_rho
#print axioms RH.TorusJoins.corner_i
#print axioms RH.TorusJoins.rsF_torus
#print axioms RH.TorusJoins.rankin_torus
