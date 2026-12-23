import Vendor.Whole.Dec23.QueensKerr.HorizonMetric
import Vendor.Whole.Dec23.QueensKerr.StaticLimit

/-!
# The Myers–Perry metric in even dimensions, and its horizon

`myersPerry n` is the metric of the rotating hole in `2n + 2` spacetime dimensions with `n` spins (Myers and Perry 1986; Myers,
arXiv:1111.1903). A direction in the `n` spin planes held fixed and one common phase for them sweep, with `t`, `r` and the polar
angle `θ`, a four-dimensional slice (`myersPerry_slice`); for equal spins its metric is `mpSlice k`, `n = k + 1`:
`k = 0` is Kerr (`mpSlice_kerr`) and `k = 2` the eight-dimensional cell with three equal spins.

The outer horizon is parametrised by its radius `R`, with mass parameter `mpMass k R a = (R² + a²)^(k+1)/R`; it is the outer one when
`a² ≤ (2k + 1) R²`, with equality at the extremal spin.

* **The horizon is the same surface in every even dimension** (`mpHor_eq`): at a constant time the slice of the horizon is `oblE R a`,
  `oblG R a`. So its total curvature is `4π` (`mpHor_totalCurvature`), its curvature at the pole `(R² − 3a²)/(R² + a²)²`
  (`tendsto_gaussK_mpHor`), and it meets the embedding condition exactly when `3a² ≤ R²` (`mpHor_embeds_iff`).

On the proof path: carries the horizon of `HorizonMetric.lean` to the higher-dimensional holes of `RH.RungHoles`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QueensKerr

open Real Set Filter Topology

/-- The Myers–Perry metric in `2n + 2` dimensions with spins `a i`, on the tangent vector `(dt, dr, dm, dα, dφ)` at the radius `r` and
the direction cosines `m i` (`∑ m i² + α² = 1`): with `Π = ∏ (r² + a i²)`, `F = 1 − ∑ a i² m i²/(r² + a i²)`,
`−dt² + μr/(ΠF) (dt + ∑ a i m i² dφ i)² + ΠF/(Π − μr) dr² + ∑ (r² + a i²)(dm i² + m i² dφ i²) + r² dα²`. -/
def myersPerry (n : ℕ) (μ : ℝ) (a : Fin n → ℝ) (r : ℝ) (m : Fin n → ℝ) (dt dr : ℝ) (dm : Fin n → ℝ) (dα : ℝ)
    (dφ : Fin n → ℝ) : ℝ :=
  -dt ^ 2
    + μ * r / ((∏ i, (r ^ 2 + a i ^ 2)) * (1 - ∑ i, a i ^ 2 * m i ^ 2 / (r ^ 2 + a i ^ 2)))
        * (dt + ∑ i, a i * m i ^ 2 * dφ i) ^ 2
    + (∏ i, (r ^ 2 + a i ^ 2)) * (1 - ∑ i, a i ^ 2 * m i ^ 2 / (r ^ 2 + a i ^ 2)) / (∏ i, (r ^ 2 + a i ^ 2) - μ * r) * dr ^ 2
    + ∑ i, (r ^ 2 + a i ^ 2) * (dm i ^ 2 + m i ^ 2 * dφ i ^ 2) + r ^ 2 * dα ^ 2

/-- The metric of the slice for `k + 1` equal spins `a`, with `B = r² + a²` and `Σ = r² + a² cos²θ`:
`−dt² + μr/(BᵏΣ) (dt + a sin²θ dφ)² + BᵏΣ/(Bᵏ⁺¹ − μr) dr² + Σ dθ² + B sin²θ dφ²`. -/
def mpSlice (k : ℕ) (μ a r θ dt dr dθ dφ : ℝ) : ℝ :=
  -dt ^ 2 + μ * r / ((r ^ 2 + a ^ 2) ^ k * oblE r a θ) * (dt + a * sin θ ^ 2 * dφ) ^ 2
    + (r ^ 2 + a ^ 2) ^ k * oblE r a θ / ((r ^ 2 + a ^ 2) ^ (k + 1) - μ * r) * dr ^ 2
    + oblE r a θ * dθ ^ 2 + (r ^ 2 + a ^ 2) * sin θ ^ 2 * dφ ^ 2

/-- **The slice of the equal-spin metric**: at the direction `m i = sin θ · ν i`, `∑ ν i² = 1`, with `ν` fixed and all phases turning
together, the Myers–Perry metric is `mpSlice`, whatever `ν`. -/
theorem myersPerry_slice (k : ℕ) (μ a : ℝ) {r : ℝ} (hr : 0 < r) (ν : Fin (k + 1) → ℝ) (hν : ∑ i, ν i ^ 2 = 1)
    (θ dt dr dθ dφ : ℝ) :
    myersPerry (k + 1) μ (fun _ => a) r (fun i => sin θ * ν i) dt dr (fun i => cos θ * dθ * ν i) (-(sin θ * dθ)) (fun _ => dφ)
      = mpSlice k μ a r θ dt dr dθ dφ := by
  have hB : 0 < r ^ 2 + a ^ 2 := by positivity
  have hc := sin_sq_add_cos_sq θ
  have s1 : ∑ i, a ^ 2 * (sin θ * ν i) ^ 2 / (r ^ 2 + a ^ 2) = a ^ 2 * sin θ ^ 2 / (r ^ 2 + a ^ 2) := by
    rw [show a ^ 2 * sin θ ^ 2 / (r ^ 2 + a ^ 2) = a ^ 2 * sin θ ^ 2 / (r ^ 2 + a ^ 2) * ∑ i, ν i ^ 2 by rw [hν, mul_one],
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have s2 : ∑ i, a * (sin θ * ν i) ^ 2 * dφ = a * sin θ ^ 2 * dφ := by
    rw [show a * sin θ ^ 2 * dφ = a * sin θ ^ 2 * dφ * ∑ i, ν i ^ 2 by rw [hν, mul_one], Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have s3 : ∑ i, (r ^ 2 + a ^ 2) * ((cos θ * dθ * ν i) ^ 2 + (sin θ * ν i) ^ 2 * dφ ^ 2)
      = (r ^ 2 + a ^ 2) * (cos θ ^ 2 * dθ ^ 2 + sin θ ^ 2 * dφ ^ 2) := by
    rw [show (r ^ 2 + a ^ 2) * (cos θ ^ 2 * dθ ^ 2 + sin θ ^ 2 * dφ ^ 2)
      = (r ^ 2 + a ^ 2) * (cos θ ^ 2 * dθ ^ 2 + sin θ ^ 2 * dφ ^ 2) * ∑ i, ν i ^ 2 by rw [hν, mul_one], Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have s4 : (r ^ 2 + a ^ 2) ^ (k + 1) * (1 - a ^ 2 * sin θ ^ 2 / (r ^ 2 + a ^ 2)) = (r ^ 2 + a ^ 2) ^ k * oblE r a θ := by
    rw [oblE]; field_simp; linear_combination (-(a ^ 2) * (r ^ 2 + a ^ 2) ^ k * (r ^ 2 + a ^ 2)) * hc
  rw [myersPerry, mpSlice, s1, s2, s3]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [s4]
  have hE : oblE r a θ = r ^ 2 + a ^ 2 * cos θ ^ 2 := rfl
  linear_combination (r ^ 2 * dθ ^ 2) * hc - dθ ^ 2 * hE

/-- **One spin plane is Kerr**: `mpSlice 0` with mass parameter `2M` is the Kerr metric, with the phase reversed. -/
theorem mpSlice_kerr (M a : ℝ) {r : ℝ} (hr : 0 < r) (θ dt dr dθ dφ : ℝ) :
    mpSlice 0 (2 * M) a r θ dt dr dθ (-dφ) = kerr M a r θ dt dr dθ dφ := by
  have h := (oblE_pos hr a θ).ne'
  have hE : r ^ 2 + a ^ 2 * cos θ ^ 2 = oblE r a θ := rfl
  rw [mpSlice, kerr, hE, show (r ^ 2 + a ^ 2) ^ (0 + 1) - 2 * M * r = r ^ 2 - 2 * M * r + a ^ 2 by ring, pow_zero, one_mul]
  field_simp
  ring

/-! ## The horizon -/

variable {k : ℕ} {R a : ℝ}

/-- The slice's horizon at a constant time: the `dθ²` coefficient. -/
def mpHorE (k : ℕ) (R a θ : ℝ) : ℝ := mpSlice k (mpMass k R a) a R θ 0 0 1 0

/-- Its `dφ²` coefficient. -/
def mpHorG (k : ℕ) (R a θ : ℝ) : ℝ := mpSlice k (mpMass k R a) a R θ 0 0 0 1

/-- **The horizon is the same surface in every even dimension**: `oblE R a dθ² + oblG R a dφ²`, whatever `k`. -/
theorem mpHor_eq (k : ℕ) (hR : 0 < R) (a : ℝ) : mpHorE k R a = oblE R a ∧ mpHorG k R a = oblG R a := by
  constructor <;> funext θ
  · unfold mpHorE mpSlice; ring
  · have hS := oblE_pos hR a θ
    have hB : 0 < R ^ 2 + a ^ 2 := by positivity
    have hE : oblE R a θ = R ^ 2 + a ^ 2 * cos θ ^ 2 := rfl
    rw [mpHorG, mpSlice, mpMass_mul k hR a, oblG, oblF, mul_pow, div_pow, Real.sq_sqrt hS.le, pow_succ]
    field_simp
    rw [hE]
    linear_combination (a ^ 2 * sin θ ^ 2 * ((R ^ 2 + a ^ 2) ^ k) ^ 2 * (R ^ 2 + a ^ 2) ^ 2) * sin_sq_add_cos_sq θ

/-- **Its total curvature is `4π`.** -/
theorem mpHor_totalCurvature (k : ℕ) (hR : 0 < R) (a : ℝ) : totalCurvature (mpHorE k R a) (mpHorG k R a) = 4 * π := by
  rw [(mpHor_eq k hR a).1, (mpHor_eq k hR a).2, oblate_totalCurvature hR]

/-- **Its curvature at the pole** is `(R² − 3a²)/(R² + a²)²`. -/
theorem tendsto_gaussK_mpHor (k : ℕ) (hR : 0 < R) (a : ℝ) :
    Tendsto (gaussK (mpHorE k R a) (mpHorG k R a)) (𝓝[>] 0) (𝓝 ((R ^ 2 - 3 * a ^ 2) / (R ^ 2 + a ^ 2) ^ 2)) := by
  rw [(mpHor_eq k hR a).1, (mpHor_eq k hR a).2]; exact tendsto_gaussK_oblate hR a

/-- **It meets the embedding condition exactly when `3a² ≤ R²`**, the same bound in every even dimension. -/
theorem mpHor_embeds_iff (k : ℕ) (hR : 0 < R) (a : ℝ) : EmbedsR3 (mpHorE k R a) (mpHorG k R a) ↔ 3 * a ^ 2 ≤ R ^ 2 := by
  rw [(mpHor_eq k hR a).1, (mpHor_eq k hR a).2, oblate_embeds_iff hR]

end RH.QueensKerr
