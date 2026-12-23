import Vendor.Whole.Nov07.KerrComplexTime
import Vendor.Whole.Dec14.KerrCFT.KerrCFT
import Vendor.Whole.Dec14.FabricEntropy.FabricEntropy
open Real RH.KerrComplexTime RH.KerrCFT RH.FabricEntropy
namespace QueensCompare

/-- `√(1 − (a/M)²) = D/M`. -/
theorem slope {M a : ℝ} (hM : 0 < M) : √(1 - (a / M) ^ 2) = D M a / M := by
  have h1 : 1 - (a / M) ^ 2 = (M ^ 2 - a ^ 2) / M ^ 2 := by field_simp
  rw [h1, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hM.le]; rfl

/-- Curvature against temperature: `√(1 − (a/M)²) = 2 r₊ κ₊`, so `T_S = 8π r₊ κ₊`. -/
theorem slope_kappa {M a : ℝ} (h : a < M) (ha : 0 < a) : √(1 - (a / M) ^ 2) = 2 * rp M a * kp M a := by
  have hM : 0 < M := ha.trans h
  have hD := D_pos h ha.le
  have hr : 0 < rp M a := by unfold rp; linarith
  have hd : rp M a - rm M a = 2 * D M a := by unfold rp rm; ring
  rw [slope hM, kp, rp_sq_add h.le ha.le, hd]
  field_simp

/-- On the rung `D` it is the inner surface gravity. -/
theorem slope_rung {D : ℝ} (hD : 2 < D) :
    √(1 - ((√(D - 1) / 2) / (D / 4)) ^ 2) = km (D / 4) (√(D - 1) / 2) := by
  rw [(foldKerr_kappa hD).1]
  have hs : √(D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  have h : 1 - ((√(D - 1) / 2) / (D / 4)) ^ 2 = ((D - 2) / D) ^ 2 := by
    have : D ≠ 0 := by linarith
    field_simp
    nlinarith [hs]
  rw [h, Real.sqrt_sq (div_nonneg (by linarith) (by linarith))]

/-- Gauss curvature of the horizon at its pole, the paper's (16)/2 at `θ = 0`. -/
noncomputable def poleK (M a : ℝ) : ℝ := 2 * M * rp M a * (rp M a ^ 2 - 3 * a ^ 2) / (rp M a ^ 2 + a ^ 2) ^ 3

theorem poleK_rung {D : ℝ} (hD : 2 < D) : poleK (D / 4) (√(D - 1) / 2) = 4 * (D - 4) / ((D - 1) * D ^ 2) := by
  have hs : √(D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  have hr : rp (D / 4) (√(D - 1) / 2) = (D - 1) / 2 := (foldKerr_horizons hD).1
  have h1 : D - 1 ≠ 0 := by linarith
  have h2 : D ≠ 0 := by linarith
  have ha : (√(D - 1) / 2) ^ 2 = (D - 1) / 4 := by rw [div_pow, hs]; norm_num
  have h3 : ((D - 1) / 2) ^ 2 + (D - 1) / 4 = (D - 1) * D / 4 := by ring
  rw [poleK, hr, ha, h3]
  field_simp
  ring

theorem poleK_nonpos_iff {D : ℝ} (hD : 2 < D) : poleK (D / 4) (√(D - 1) / 2) ≤ 0 ↔ D ≤ 4 := by
  rw [poleK_rung hD, div_le_iff₀ (mul_pos (by linarith) (by positivity))]
  constructor <;> intro h <;> linarith

/-- `rh_iff_corner` with its bound `D ≤ 4` read as the sign of the horizon's polar curvature. -/
theorem rh_iff_poleK : RiemannHypothesis ↔
    ∀ D : ℝ, 2 < D → poleK (D / 4) (√(D - 1) / 2) ≤ 0 → RH.FoldOrbits.RungDefinite D := by
  rw [rh_iff_corner]
  exact forall_congr' fun D => forall_congr' fun h => by rw [poleK_nonpos_iff h]

/-- The complex Weyl invariant at the horizon's pole times the cube of the complex surface gravity is real. -/
theorem weyl_pole {M a : ℝ} (h : a < M) (ha : 0 < a) :
    48 * (M : ℂ) ^ 2 / ((rp M a : ℂ) + Complex.I * a) ^ 6 * ((kp M a : ℂ) + Complex.I * omp M a) ^ 3
      = 3 / (4 * M * (rp M a : ℂ) ^ 6) := by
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
  rw [e6, e2]
  field_simp
  ring

/-- The paper's horizon area (8) is `RH.FabricEntropy.area`. -/
theorem area_eq {M a : ℝ} (h : a ≤ M) (ha : 0 ≤ a) (hM : 0 < M) :
    8 * π * M ^ 2 * (1 + √(1 - (a / M) ^ 2)) = area M a := by
  rw [slope hM, area, rp_sq_add h ha, rp]; field_simp; ring

/-- The numerator of `Q₂` at `r = μ/2` is Hecke's polynomial; that of `Q₁` has `q cos² θ` for `q`. -/
theorem detectors {q : ℝ} (hq : 0 ≤ q) (lam μ c : ℝ) :
    (μ / 2) ^ 2 - 2 * (lam / 4) * (μ / 2) + (√q / 2) ^ 2 = (μ ^ 2 - lam * μ + q) / 4 ∧
    (μ / 2) ^ 2 - 2 * (lam / 4) * (μ / 2) + (√q / 2) ^ 2 * c ^ 2 = (μ ^ 2 - lam * μ + q * c ^ 2) / 4 := by
  have := Real.sq_sqrt hq
  constructor
  · linear_combination this / 4
  · linear_combination c ^ 2 * this / 4

/-- Matter's own hole: the two ergosurfaces meet exactly at the Satake angle. -/
theorem matter_closes {q : ℝ} (hq : 0 < q) (θ c : ℝ) :
    (2 * √q * Real.cos θ / 4) ^ 2 - (√q / 2) ^ 2 * c ^ 2 = 0 ↔ c ^ 2 = Real.cos θ ^ 2 := by
  have hs : √q ^ 2 = q := Real.sq_sqrt hq.le
  have : (2 * √q * Real.cos θ / 4) ^ 2 - (√q / 2) ^ 2 * c ^ 2 = q / 4 * (Real.cos θ ^ 2 - c ^ 2) := by
    linear_combination (Real.cos θ ^ 2 - c ^ 2) / 4 * hs
  rw [this, mul_eq_zero]
  constructor
  · rintro (h | h) <;> linarith
  · intro h; right; linarith

#print axioms slope_kappa
#print axioms slope_rung
#print axioms rh_iff_poleK
#print axioms weyl_pole
#print axioms area_eq
#print axioms detectors
#print axioms matter_closes
end QueensCompare
