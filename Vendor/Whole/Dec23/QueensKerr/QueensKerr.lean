import Vendor.Whole.Nov07.KerrComplexTime
import Vendor.Whole.Dec14.KerrCFT.KerrCFT
import Vendor.Whole.Dec14.FabricEntropy.FabricEntropy

/-!
# The geometry of Kerr's surfaces on the record's holes

Two papers from Queen's University compute the intrinsic geometry of a Kerr hole of mass `M` and spin `a`: Pelavas, Neary, Lake,
"Properties of the instantaneous ergo surface of a Kerr black hole" (gr-qc/0012052, "PNL"), and Abdelqader, Lake, "Invariant
characterization of the Kerr spacetime" (arXiv:1412.8757, "AL"). Their closed forms are definitions here (`ergoCurvature`,
`poleDeficit`, `horizonPoleCurvature`, `horizonArea`, `weyl`, `detectH`, `detectE`). `ErgoMetric.lean` takes the first two from the
Kerr metric and `HorizonMetric.lean` the third; the others are not derived from it. The theorems evaluate them on the record's holes: the hole of a Hecke eigenvalue `λ` at `q` has `M = λ/4`,
`a = √q/2`; the rung `D = q + 1` is the photon's hole `λ = q + 1`.

* **The ergosurface's total curvature is the temperature**: `8π r₊κ₊ = 8π r₋κ₋` (`ergoCurvature_kappa`), `4π T_R/T_L`
  (`ergoCurvature_temps`), `4π √(λ² − 4q)/λ` on the hole of `λ` (`ergoCurvature_hole`), zero exactly at the Ramanujan edge
  (`ergoCurvature_hole_eq_zero_iff`), `4π κ₋ = 4π (D − 2)/D` on a rung (`ergoCurvature_rung`).
* **The cone at each pole is the photon's cost**: `4π/(q + 1)` (`poleDeficit_photon`); curvature and cones add to `4π`
  (`curvature_add_deficits`).
* **The horizon embeds in Euclidean 3-space from the photon rung on**: PNL's bound `a/M ≤ √3/2` is `D ≥ 4`
  (`embeds_rung_iff`), so the prime `2` alone fails it (`embeds_prime_iff`). It is the sign of the horizon's curvature at its
  pole (`horizonPoleCurvature_nonneg_iff`), which on a rung is `4(D − 4)/((D − 1)D²)` (`horizonPoleCurvature_rung`).
* **The corner's bound is that sign**: `rh_iff_corner` ranges over `2 < D ≤ 4`, the rungs whose horizon has nonpositive curvature
  at its pole (`rh_iff_horizonPoleCurvature`).
* **The detectors are Hecke's polynomial**: AL's horizon detector vanishes at `r = μ/2` exactly when `μ² − λμ + q = 0`
  (`detectH_hole_eq_zero_iff`), the ergosurface detector with `q cos² θ` for `q` (`detectE_hole_eq_zero_iff`).
* **The Weyl invariant at the horizon's pole is a cube of the complex surface gravity**: `W₁ (κ₊ + iΩ₊)³ = 3/(4M r₊⁶)`
  (`weyl_pole`).
* **Matter's two ergosurfaces meet at the Satake angle** (`matter_ergosurfaces_meet_iff`).

On the proof path: joins `RH.KerrComplexTime`, `RH.KerrCFT` and `RH.FabricEntropy` to the geometry of the surfaces, and restates
the bound of `RH.KerrComplexTime.rh_iff_corner`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueensKerr

open Real RH.KerrComplexTime RH.KerrCFT RH.FabricEntropy RH.BoostRotation

/-! ## The papers' closed forms -/

/-- The total curvature of the ergosurface, `4π √(1 − (a/M)²)` (PNL (19)). -/
def ergoCurvature (M a : ℝ) : ℝ := 4 * π * √(1 - (a / M) ^ 2)

/-- The deficit angle of the cone at each pole of the ergosurface, `2π (1 − √(1 − (a/M)²))` (PNL (22)). -/
def poleDeficit (M a : ℝ) : ℝ := 2 * π * (1 - √(1 - (a / M) ^ 2))

/-- The Gauss curvature of the horizon at its pole, `2M r₊ (r₊² − 3a²)/(r₊² + a²)³` (half of PNL (16) at `θ = 0`). -/
def horizonPoleCurvature (M a : ℝ) : ℝ :=
  2 * M * rp M a * (rp M a ^ 2 - 3 * a ^ 2) / (rp M a ^ 2 + a ^ 2) ^ 3

/-- The horizon's area, `8π M² (1 + √(1 − (a/M)²))` (PNL (8), AL (13)). -/
def horizonArea (M a : ℝ) : ℝ := 8 * π * M ^ 2 * (1 + √(1 - (a / M) ^ 2))

/-- The complex Weyl invariant `48 M²/(r + i a c)⁶`, `c = cos θ` (AL (A.2)). -/
def weyl (M a r c : ℝ) : ℂ := 48 * (M : ℂ) ^ 2 / ((r : ℂ) + Complex.I * (a * c : ℝ)) ^ 6

/-- The horizon detector `Q₂ = a² (1 − c²) (r² − 2Mr + a²)/(M² (r² + a² c²))`, `c = cos θ` (AL (12)). -/
def detectH (M a r c : ℝ) : ℝ :=
  a ^ 2 * (1 - c ^ 2) * (r ^ 2 - 2 * M * r + a ^ 2) / (M ^ 2 * (r ^ 2 + a ^ 2 * c ^ 2))

/-- The ergosurface detector `Q₁ = (r² − a² c²)(r² − 2Mr + a² c²)/(M (r² + a² c²)^{3/2})`, `c = cos θ` (AL (11)). -/
def detectE (M a r c : ℝ) : ℝ :=
  (r ^ 2 - a ^ 2 * c ^ 2) * (r ^ 2 - 2 * M * r + a ^ 2 * c ^ 2) / (M * √(r ^ 2 + a ^ 2 * c ^ 2) ^ 3)

/-! ## The ergosurface's total curvature -/

/-- `√(1 − (a/M)²) = √(M² − a²)/M`: the root in the papers' formulas is half the distance of the horizons over the mass. -/
theorem sqrt_one_sub_sq {M : ℝ} (hM : 0 < M) (a : ℝ) : √(1 - (a / M) ^ 2) = D M a / M := by
  have h1 : 1 - (a / M) ^ 2 = (M ^ 2 - a ^ 2) / M ^ 2 := by field_simp
  rw [h1, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hM.le]; rfl

/-- **The total curvature of the ergosurface is radius times surface gravity**, `8π r₊κ₊ = 8π r₋κ₋`, the same at both
horizons. It vanishes with the Hawking temperature. -/
theorem ergoCurvature_kappa {M a : ℝ} (h : a < M) (ha : 0 < a) :
    ergoCurvature M a = 8 * π * (rp M a * kp M a) ∧ ergoCurvature M a = 8 * π * (rm M a * km M a) := by
  have hM : 0 < M := ha.trans h
  have hr : 0 < rp M a := by unfold rp; linarith [D_pos h ha.le]
  have hd : rp M a - rm M a = 2 * D M a := by unfold rp rm; ring
  have key : ergoCurvature M a = 8 * π * (rp M a * kp M a) := by
    rw [ergoCurvature, sqrt_one_sub_sq hM, kp, rp_sq_add h.le ha.le, hd]
    field_simp
    ring
  refine ⟨key, ?_⟩
  rw [key, mul_comm (rp M a), kappa_mul h ha, mul_comm (km M a)]

/-- **It is `4π` times the ratio of the Kerr/CFT temperatures**, `T_R/T_L`. -/
theorem ergoCurvature_temps {M a : ℝ} (hM : 0 < M) (ha : 0 < a) : ergoCurvature M a = 4 * π * (tR M a / tL M a) := by
  have hp : π ≠ 0 := Real.pi_ne_zero
  have h2 : rp M a - rm M a = 2 * D M a := by unfold rp rm; ring
  have h3 : rp M a + rm M a = 2 * M := rp_add_rm
  rw [ergoCurvature, sqrt_one_sub_sq hM, tR, tL, h2, h3, div_div_div_cancel_right₀ (by positivity),
    mul_div_mul_left _ _ two_ne_zero]

/-- **On the hole of a Hecke eigenvalue** `λ > 0` it is `4π √(λ² − 4q)/λ`: the root of Hecke's discriminant. -/
theorem ergoCurvature_hole {q lam : ℝ} (hq : 0 < q) (hl : 0 < lam) :
    ergoCurvature (lam / 4) (√q / 2) = 4 * π * (√(lam ^ 2 - 4 * q) / lam) := by
  rw [ergoCurvature, sqrt_one_sub_sq (by linarith), hole_D hq]
  field_simp

/-- **It vanishes exactly at the Ramanujan edge**: for a hole with horizons (`λ² ≥ 4q`), `T_S = 0` iff `λ² = 4q`. -/
theorem ergoCurvature_hole_eq_zero_iff {q lam : ℝ} (hq : 0 < q) (hl : 0 < lam) (h : 4 * q ≤ lam ^ 2) :
    ergoCurvature (lam / 4) (√q / 2) = 0 ↔ lam ^ 2 = 4 * q := by
  rw [ergoCurvature_hole hq hl, mul_eq_zero, or_iff_right (by positivity), div_eq_zero_iff, or_iff_left hl.ne',
    Real.sqrt_eq_zero (by linarith), sub_eq_zero]

/-- **At the photon** it is `4π (q − 1)/(q + 1)`, that is `4π` times the ratio of the right and left entropies. -/
theorem ergoCurvature_photon {q : ℝ} (hq : 1 < q) :
    ergoCurvature ((q + 1) / 4) (√q / 2) = 4 * π * ((q - 1) / (q + 1)) ∧
    ergoCurvature ((q + 1) / 4) (√q / 2) =
      4 * π * (entropyR ((q + 1) / 4) (√q / 2) / entropyL ((q + 1) / 4) (√q / 2)) := by
  have h : ergoCurvature ((q + 1) / 4) (√q / 2) = 4 * π * ((q - 1) / (q + 1)) := by
    rw [ergoCurvature_hole (by linarith) (by linarith), show (q + 1) ^ 2 - 4 * q = (q - 1) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  exact ⟨h, by rw [(photon_right_left hq.le).1, h]⟩

/-- **On the rung `D`** it is `4π` times the inner surface gravity, `4π (D − 2)/D`. -/
theorem ergoCurvature_rung {D : ℝ} (hD : 2 < D) :
    ergoCurvature (D / 4) (√(D - 1) / 2) = 4 * π * km (D / 4) (√(D - 1) / 2) ∧
    ergoCurvature (D / 4) (√(D - 1) / 2) = 4 * π * ((D - 2) / D) := by
  have h := (ergoCurvature_photon (q := D - 1) (by linarith)).1
  rw [show D - 1 + 1 = D by ring, show D - 1 - 1 = D - 2 by ring] at h
  exact ⟨by rw [(foldKerr_kappa hD).1, h], h⟩

/-! ## The cones at the poles -/

/-- **Curvature and cones add to `4π`**: PNL's Gauss–Bonnet count for the ergosurface, on their closed forms. -/
theorem curvature_add_deficits (M a : ℝ) : ergoCurvature M a + 2 * poleDeficit M a = 4 * π := by
  unfold ergoCurvature poleDeficit; ring

/-- **At the photon each cone has deficit `4π/(q + 1)`**: over the whole `4π` it is the photon's cost `1/(q + 1)`. -/
theorem poleDeficit_photon {q : ℝ} (hq : 1 < q) : poleDeficit ((q + 1) / 4) (√q / 2) = 4 * π * (1 / (q + 1)) := by
  have h := curvature_add_deficits ((q + 1) / 4) (√q / 2)
  have h' : poleDeficit ((q + 1) / 4) (√q / 2) = (4 * π - 4 * π * ((q - 1) / (q + 1))) / 2 := by
    rw [← (ergoCurvature_photon hq).1]; linarith
  have : q + 1 ≠ 0 := by linarith
  rw [h']
  field_simp
  ring

/-! ## The horizon in Euclidean 3-space -/

/-- `r₊² − 3a² = 2r₊ (2√(M² − a²) − M)`: the factor that carries the sign of the horizon's curvature at its pole. -/
theorem rp_sq_sub {M a : ℝ} (h : a ≤ M) (ha : 0 ≤ a) :
    rp M a ^ 2 - 3 * a ^ 2 = 2 * rp M a * (2 * D M a - M) := by
  have h1 := rp_mul_rm h ha
  have h2 := rp_sq_add h ha
  have h3 : rm M a = M - D M a := rfl
  rw [h3] at h1
  linear_combination h2 + 4 * h1

/-- **PNL's embedding bound is the sign of the curvature at the pole**: for `0 < a < M` the horizon's curvature at its pole is
nonnegative exactly when `a/M ≤ √3/2`. -/
theorem horizonPoleCurvature_nonneg_iff {M a : ℝ} (h : a < M) (ha : 0 < a) :
    0 ≤ horizonPoleCurvature M a ↔ a / M ≤ √3 / 2 := by
  have hM : 0 < M := ha.trans h
  have hD := D_pos h ha.le
  have hr : 0 < rp M a := by unfold rp; linarith
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have e : horizonPoleCurvature M a = 4 * M * rp M a ^ 2 / (rp M a ^ 2 + a ^ 2) ^ 3 * (2 * D M a - M) := by
    rw [horizonPoleCurvature, rp_sq_sub h.le ha.le]; ring
  have hs := D_sq h.le ha.le
  have l : M ≤ 2 * D M a ↔ 4 * a ^ 2 ≤ 3 * M ^ 2 := by
    rw [← sq_le_sq₀ hM.le (by positivity)]
    constructor <;> intro h' <;> nlinarith
  have k : a * 2 ≤ √3 * M ↔ 4 * a ^ 2 ≤ 3 * M ^ 2 := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, h3]
    constructor <;> intro h' <;> linarith
  rw [e, mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg, div_le_div_iff₀ hM two_pos, l, k]

/-- **On the rung `D` the horizon's curvature at its pole is `4(D − 4)/((D − 1)D²)`**, zero at the photon rung. -/
theorem horizonPoleCurvature_rung {D : ℝ} (hD : 2 < D) :
    horizonPoleCurvature (D / 4) (√(D - 1) / 2) = 4 * (D - 4) / ((D - 1) * D ^ 2) := by
  have hs : √(D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  have hr : rp (D / 4) (√(D - 1) / 2) = (D - 1) / 2 := (foldKerr_horizons hD).1
  have h1 : D - 1 ≠ 0 := by linarith
  have h2 : D ≠ 0 := by linarith
  have ha : (√(D - 1) / 2) ^ 2 = (D - 1) / 4 := by rw [div_pow, hs]; norm_num
  have h3 : ((D - 1) / 2) ^ 2 + (D - 1) / 4 = (D - 1) * D / 4 := by ring
  rw [horizonPoleCurvature, hr, ha, h3]
  field_simp
  ring

/-- The rungs `2 < D ≤ 4` are the ones whose horizon has nonpositive curvature at its pole. -/
theorem horizonPoleCurvature_rung_nonpos_iff {D : ℝ} (hD : 2 < D) :
    horizonPoleCurvature (D / 4) (√(D - 1) / 2) ≤ 0 ↔ D ≤ 4 := by
  rw [horizonPoleCurvature_rung hD, div_le_iff₀ (mul_pos (by linarith) (by positivity))]
  constructor <;> intro h <;> linarith

/-- **PNL's embedding bound holds on the rung `D` exactly from the photon rung on**: `a/M ≤ √3/2` iff `4 ≤ D`. -/
theorem embeds_rung_iff {D : ℝ} (hD : 2 < D) : (√(D - 1) / 2) / (D / 4) ≤ √3 / 2 ↔ 4 ≤ D := by
  have hs : √(D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  have hlt : √(D - 1) / 2 < D / 4 := by
    rw [← sq_lt_sq₀ (by positivity) (by positivity), div_pow, hs]
    nlinarith [sq_pos_of_pos (show (0 : ℝ) < D - 2 by linarith)]
  rw [← horizonPoleCurvature_nonneg_iff hlt (div_pos (Real.sqrt_pos.2 (by linarith)) two_pos),
    horizonPoleCurvature_rung hD, le_div_iff₀ (mul_pos (by linarith) (by positivity))]
  constructor <;> intro h <;> linarith

/-- **The prime `2` alone fails the bound**: the horizon of the photon's hole at a prime `p` meets `a/M ≤ √3/2` iff `p ≠ 2`. -/
theorem embeds_prime_iff {p : ℕ} (hp : p.Prime) : (√(p : ℝ) / 2) / (((p : ℝ) + 1) / 4) ≤ √3 / 2 ↔ p ≠ 2 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h := embeds_rung_iff (D := (p : ℝ) + 1) (by linarith)
  rw [add_sub_cancel_right] at h
  rw [h]
  constructor
  · rintro h' rfl; norm_num at h'
  · intro hne
    have : 3 ≤ p := by have := hp.two_le; omega
    have : (3 : ℝ) ≤ p := by exact_mod_cast this
    linarith

/-- **The corner's bound read on the horizon**: RH says that every rung whose horizon has nonpositive curvature at its pole is
definite. `rh_iff_corner` with `D ≤ 4` rewritten. -/
theorem rh_iff_horizonPoleCurvature : RiemannHypothesis ↔
    ∀ D : ℝ, 2 < D → horizonPoleCurvature (D / 4) (√(D - 1) / 2) ≤ 0 → RH.FoldOrbits.RungDefinite D := by
  rw [rh_iff_corner]
  exact forall_congr' fun D => forall_congr' fun h => by rw [horizonPoleCurvature_rung_nonpos_iff h]

/-- The papers' horizon area is the area of `RH.FabricEntropy`, whose quarter is the Cardy entropy. -/
theorem horizonArea_eq {M a : ℝ} (h : a ≤ M) (ha : 0 ≤ a) (hM : 0 < M) : horizonArea M a = area M a := by
  rw [horizonArea, sqrt_one_sub_sq hM, area, rp_sq_add h ha, rp]
  field_simp
  ring

/-! ## The curvature invariants -/

/-- **The Weyl invariant at the horizon's pole**: times the cube of the complex surface gravity `κ₊ + iΩ₊` it is
`3/(4M r₊⁶)`, a positive real. -/
theorem weyl_pole {M a : ℝ} (h : a < M) (ha : 0 < a) :
    weyl M a (rp M a) 1 * ((kp M a : ℂ) + Complex.I * omp M a) ^ 3 = 3 / (4 * M * (rp M a : ℂ) ^ 6) := by
  have hM : 0 < M := ha.trans h
  have hD := D_pos h ha.le
  have hr : 0 < rp M a := by unfold rp; linarith
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hrc : (rp M a : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hz : ((D M a : ℂ) + Complex.I * a) ≠ 0 := by
    intro e; have := congrArg Complex.re e; simp at this; exact hD.ne' this
  have e1 : ((rp M a : ℂ) + Complex.I * a) ^ 2 = 2 * rp M a * ((D M a : ℂ) + Complex.I * a) := by
    have hh : (rp M a) ^ 2 - a ^ 2 = 2 * rp M a * D M a := by
      have := D_sq h.le ha.le; unfold rp; nlinarith
    have hc : (rp M a : ℂ) ^ 2 - (a : ℂ) ^ 2 = 2 * rp M a * D M a := by exact_mod_cast hh
    linear_combination hc + (a : ℂ) ^ 2 * Complex.I_sq
  have e2 : (kp M a : ℂ) + Complex.I * omp M a = ((D M a : ℂ) + Complex.I * a) / (2 * M * rp M a) := by
    have := (complex_surface_gravity h ha).1
    field_simp at this ⊢
    linear_combination this
  have e6 : ((rp M a : ℂ) + Complex.I * a) ^ 6 = (2 * rp M a * ((D M a : ℂ) + Complex.I * a)) ^ 3 := by
    rw [← e1]; ring
  rw [weyl, mul_one, e6, e2]
  field_simp
  ring

/-- **The horizon detector on the hole of `λ`** at `r = μ/2`: `4q (1 − c²)(μ² − λμ + q)/(λ² (μ² + q c²))`. -/
theorem detectH_hole {q : ℝ} (hq : 0 < q) {lam μ : ℝ} (hl : lam ≠ 0) (hμ : μ ≠ 0) (c : ℝ) :
    detectH (lam / 4) (√q / 2) (μ / 2) c =
      4 * q * (1 - c ^ 2) * (μ ^ 2 - lam * μ + q) / (lam ^ 2 * (μ ^ 2 + q * c ^ 2)) := by
  have ha : (√q / 2) ^ 2 = q / 4 := by rw [div_pow, Real.sq_sqrt hq.le]; norm_num
  have h1 : μ ^ 2 + q * c ^ 2 ≠ 0 := by positivity
  have h2 : (μ / 2) ^ 2 + q / 4 * c ^ 2 = (μ ^ 2 + q * c ^ 2) / 4 := by ring
  rw [detectH, ha, h2]
  field_simp
  ring

/-- **The horizon detector vanishes at Hecke's roots**: off the axis, at `r = μ/2`, exactly when `μ² − λμ + q = 0`. -/
theorem detectH_hole_eq_zero_iff {q : ℝ} (hq : 0 < q) {lam μ c : ℝ} (hl : lam ≠ 0) (hμ : μ ≠ 0) (hc : c ^ 2 < 1) :
    detectH (lam / 4) (√q / 2) (μ / 2) c = 0 ↔ μ ^ 2 - lam * μ + q = 0 := by
  have h1 : lam ^ 2 * (μ ^ 2 + q * c ^ 2) ≠ 0 := by positivity
  have h2 : 4 * q * (1 - c ^ 2) ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
  rw [detectH_hole hq hl hμ, div_eq_zero_iff, or_iff_left h1, mul_eq_zero, or_iff_right h2]

/-- **The ergosurface detector vanishes at the roots of the same polynomial with `q c²` for `q`**, and on `μ² = q c²`. -/
theorem detectE_hole_eq_zero_iff {q : ℝ} (hq : 0 < q) {lam μ : ℝ} (hl : lam ≠ 0) (hμ : μ ≠ 0) (c : ℝ) :
    detectE (lam / 4) (√q / 2) (μ / 2) c = 0 ↔ μ ^ 2 = q * c ^ 2 ∨ μ ^ 2 - lam * μ + q * c ^ 2 = 0 := by
  have ha : (√q / 2) ^ 2 = q / 4 := by rw [div_pow, Real.sq_sqrt hq.le]; norm_num
  have h1 : 0 < (μ / 2) ^ 2 + q / 4 * c ^ 2 := by positivity
  have h2 : lam / 4 * √((μ / 2) ^ 2 + q / 4 * c ^ 2) ^ 3 ≠ 0 :=
    mul_ne_zero (by simpa using hl) (pow_ne_zero _ (Real.sqrt_pos.2 h1).ne')
  rw [detectE, ha, div_eq_zero_iff, or_iff_left h2, mul_eq_zero]
  constructor <;> rintro (h | h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

/-! ## Matter's hole -/

/-- **Matter's two ergosurfaces meet at the Satake angle**: on the hole of `λ = 2√q cos θ` the radii
`M ± √(M² − a² c²)` coincide exactly at `c² = cos² θ`, the real-angle side of `ergo_touch`. -/
theorem matter_ergosurfaces_meet_iff {q : ℝ} (hq : 0 < q) (θ c : ℝ) :
    (2 * √q * Real.cos θ / 4) ^ 2 - (√q / 2) ^ 2 * c ^ 2 = 0 ↔ c ^ 2 = Real.cos θ ^ 2 := by
  have hs : √q ^ 2 = q := Real.sq_sqrt hq.le
  have : (2 * √q * Real.cos θ / 4) ^ 2 - (√q / 2) ^ 2 * c ^ 2 = q / 4 * (Real.cos θ ^ 2 - c ^ 2) := by
    linear_combination (Real.cos θ ^ 2 - c ^ 2) / 4 * hs
  rw [this, mul_eq_zero]
  constructor
  · rintro (h | h) <;> linarith
  · intro h; right; linarith

end RH.QueensKerr
