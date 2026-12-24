import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.Kerr
import Theorems.Thm_YangMills_KerrOrbits_photonOrbit_of_angle
import Theorems.Thm_YangMills_KerrOrbits_orbit_param
import Theorems.Thm_YangMills_KerrOrbits_extremal_meet
import Theorems.Thm_YangMills_KerrOrbits_extremal_retrograde
import Theorems.Thm_YangMills_KerrOrbits_schwarzschild_orbit

/-!
# Circular photon orbits of Kerr from the geodesic equation

`orbit t₀ r₀ φ₀ α β` is the equatorial circle `s ↦ (t₀ + α s, r₀, π/2, φ₀ + β s)`. It is a null geodesic of the Boyer–Lindquist metric
for `α = 1` and some `β = Ω` exactly when `r₀ (r₀ − 3M)² = 4 a² M` (`photonOrbit_iff_BL`, off the horizons), the equation
`YangMills.KerrOrbits.PhotonOrbit`. In ingoing coordinates the same holds with no condition at the horizons (`photonOrbit_iff_In`), so
the extremal orbit at `r = M` is included. The angular velocity satisfies `(3 r₀² + a²) Ω² = 1` and `r₀³ Ω² = M (1 − a Ω)²`
(`photon_equations`).

On the proof path: turns the photon-orbit statements of `YangMills.KerrOrbits` into statements about geodesics of the metric.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrGeodesic

open Real Matrix Filter Topology RH.QueensKerr RH.GravityLaw.Horizon YangMills.KerrOrbits

variable {M a : ℝ}

/-- The equatorial circle of radius `r₀` run with constant velocity `α ∂_t + β ∂_φ`. -/
def orbit (t₀ r₀ φ₀ α β : ℝ) (s : ℝ) : Coord 4 := ![t₀ + α * s, r₀, π / 2, φ₀ + β * s]

theorem hasDerivAt_orbit (t₀ r₀ φ₀ α β s : ℝ) (i : Fin 4) :
    HasDerivAt (fun u => orbit t₀ r₀ φ₀ α β u i) (tphi α β i) s := by
  have h : ∀ c d : ℝ, HasDerivAt (fun u : ℝ => c + d * u) d s := fun c d =>
    (((hasDerivAt_id s).const_mul d).const_add c).congr_deriv (by simp)
  fin_cases i
  · exact h t₀ α
  · exact hasDerivAt_const s r₀
  · exact hasDerivAt_const s (π / 2)
  · exact h φ₀ β

theorem vel_orbit (t₀ r₀ φ₀ α β s : ℝ) : vel (orbit t₀ r₀ φ₀ α β) s = tphi α β :=
  funext fun i => (hasDerivAt_orbit t₀ r₀ φ₀ α β s i).deriv

theorem twiceDiff_orbit (t₀ r₀ φ₀ α β s : ℝ) : TwiceDiffAt (orbit t₀ r₀ φ₀ α β) s :=
  ⟨fun i => (hasDerivAt_orbit t₀ r₀ φ₀ α β s i).differentiableAt, fun i => by
    simp only [vel_orbit]; exact differentiableAt_const _⟩

/-- Where the metric does not change along the circle, the circle is a geodesic exactly when all partials of `g(χ, χ)` vanish on it. -/
theorem orbit_isGeodesicAt_iff {g : MetricField 4} {t₀ r₀ φ₀ α β s : ℝ} (hg : RegularAt g (orbit t₀ r₀ φ₀ α β s))
    (hc : ∀ u, g (orbit t₀ r₀ φ₀ α β u) = g (orbit t₀ r₀ φ₀ α β s)) :
    IsGeodesicAt g (orbit t₀ r₀ φ₀ α β) s ↔
      ∀ l, coordPartial l (fun q => quad g q (tphi α β)) (orbit t₀ r₀ φ₀ α β s) = 0 := by
  rw [isGeodesicAt_iff_momentum hg (twiceDiff_orbit _ _ _ _ _ _)]
  refine forall_congr' fun l => ?_
  have e : (fun u => mom g (orbit t₀ r₀ φ₀ α β) u l) = fun _ => mom g (orbit t₀ r₀ φ₀ α β) s l := by
    funext u; simp only [mom, vel_orbit, hc u]
  rw [e, vel_orbit]
  constructor
  · intro H; have := H.unique (hasDerivAt_const s _); linarith
  · intro H; rw [H, mul_zero]; exact hasDerivAt_const s _

theorem Sig_equator (a r : ℝ) : Sig a r (π / 2) = r ^ 2 := by simp [Sig]

/-- The radial force on the equatorial circle: `2 ((−(r − M) W² + 2 r β X) r − (−Δ W² + X²))/r³`. -/
def ringForce (M a r α β : ℝ) : ℝ := fBr M a r (π / 2) (tphi α β)

theorem fBθ_equator (M a r : ℝ) (v : Coord 4) : fBθ M a r (π / 2) v = 0 := by simp [fBθ]

/-- **An equatorial circle off the horizons is a geodesic of the Boyer–Lindquist metric exactly when its radial force vanishes.** -/
theorem orbit_BL_iff {t₀ r₀ φ₀ α β : ℝ} (hr : r₀ ≠ 0) (hD : Del M a r₀ ≠ 0) :
    IsGeodesic (kerrBL M a) (orbit t₀ r₀ φ₀ α β) ↔ ringForce M a r₀ α β = 0 := by
  have hp : ∀ s, orbit t₀ r₀ φ₀ α β s ∈ kerrDomain M a := fun s =>
    ⟨by simpa [orbit, Sig_equator] using hr, by simpa [orbit] using hD, by simp [orbit]⟩
  have hs : ∀ s, IsGeodesicAt (kerrBL M a) (orbit t₀ r₀ φ₀ α β) s ↔ ringForce M a r₀ α β = 0 := by
    intro s
    rw [orbit_isGeodesicAt_iff (regular_BL (hp s)) fun u => by simp [kerrBL, orbit]]
    have h1 := force_BL_r (hp s) (tphi α β)
    have h2 := force_BL_θ (hp s) (tphi α β)
    have e1 : coordPartial 1 (fun q => quad (kerrBL M a) q (tphi α β)) (orbit t₀ r₀ φ₀ α β s) = ringForce M a r₀ α β := by
      rw [h1]; simp [ringForce, orbit, tphi]
    have e2 : coordPartial 2 (fun q => quad (kerrBL M a) q (tphi α β)) (orbit t₀ r₀ φ₀ α β s) = 0 := by
      rw [h2]; simp [orbit, tphi, fBθ_equator]
    refine ⟨fun H => by rw [← e1]; exact H 1, fun H l => ?_⟩
    fin_cases l
    · exact force_BL_t M a _ _
    · exact e1.trans H
    · exact e2
    · exact force_BL_φ M a _ _
  rw [isGeodesic_iff]
  exact ⟨fun H => (hs 0).1 (H 0 trivial), fun H s _ => (hs s).2 H⟩

/-- **In ingoing coordinates the same holds at every radius `r₀ ≠ 0`, the horizons included.** -/
theorem orbit_In_iff {t₀ r₀ φ₀ α β : ℝ} (hr : r₀ ≠ 0) :
    IsGeodesic (kerrIn M a) (orbit t₀ r₀ φ₀ α β) ↔ ringForce M a r₀ α β = 0 := by
  have hS : ∀ s, Sig a (orbit t₀ r₀ φ₀ α β s 1) (orbit t₀ r₀ φ₀ α β s 2) ≠ 0 := fun s => by
    simpa [orbit, Sig_equator] using hr
  have hn : ∀ s, sin (orbit t₀ r₀ φ₀ α β s 2) ≠ 0 := fun s => by simp [orbit]
  have hs : ∀ s, IsGeodesicAt (kerrIn M a) (orbit t₀ r₀ φ₀ α β) s ↔ ringForce M a r₀ α β = 0 := by
    intro s
    rw [orbit_isGeodesicAt_iff (regular_In (hS s) (hn s)) fun u => by simp [kerrIn, orbit]]
    have h1 := force_In_r (M := M) (hS s) (hn s) (tphi α β)
    have h2 := force_In_θ (M := M) (hS s) (hn s) (tphi α β)
    have e1 : coordPartial 1 (fun q => quad (kerrIn M a) q (tphi α β)) (orbit t₀ r₀ φ₀ α β s) = ringForce M a r₀ α β := by
      rw [h1]; simp [ringForce, orbit, tphi]
    have e2 : coordPartial 2 (fun q => quad (kerrIn M a) q (tphi α β)) (orbit t₀ r₀ φ₀ α β s) = 0 := by
      rw [h2]; simp [orbit, tphi, fBθ_equator]
    refine ⟨fun H => by rw [← e1]; exact H 1, fun H l => ?_⟩
    fin_cases l
    · exact force_In_t M a _ _
    · exact e1.trans H
    · exact e2
    · exact force_In_φ M a _ _
  rw [isGeodesic_iff]
  exact ⟨fun H => (hs 0).1 (H 0 trivial), fun H s _ => (hs s).2 H⟩

/-- The norm of the velocity of the circle, in either coordinates. -/
def ringNorm (M a r α β : ℝ) : ℝ := fB M a r (π / 2) (tphi α β)

theorem quad_orbit_BL {t₀ r₀ φ₀ α β : ℝ} (hr : r₀ ≠ 0) (s : ℝ) :
    quad (kerrBL M a) (orbit t₀ r₀ φ₀ α β s) (vel (orbit t₀ r₀ φ₀ α β) s) = ringNorm M a r₀ α β := by
  rw [vel_orbit, quad_BL (by simpa [orbit, Sig_equator] using hr)]; simp [ringNorm, orbit, tphi]

theorem quad_orbit_In {t₀ r₀ φ₀ α β : ℝ} (hr : r₀ ≠ 0) (s : ℝ) :
    quad (kerrIn M a) (orbit t₀ r₀ φ₀ α β s) (vel (orbit t₀ r₀ φ₀ α β) s) = ringNorm M a r₀ α β := by
  rw [vel_orbit, quad_In (by simpa [orbit, Sig_equator] using hr)]; simp [ringNorm, orbit, tphi]

/-- The force and the norm of the circle through `r³ β² = M (α − a β)²` and `(3 r² + a²) β² − α²`. -/
theorem ring_eq {r : ℝ} (hr : r ≠ 0) (α β : ℝ) :
    ringForce M a r α β = 2 / r ^ 2 * (r ^ 3 * β ^ 2 - M * (α - a * β) ^ 2) ∧
      ringNorm M a r α β = (r ^ 2 + a ^ 2) * β ^ 2 - α ^ 2 + 2 * M / r * (α - a * β) ^ 2 := by
  constructor
  · simp only [ringForce, fBr, fW, fX, Del, Sig_equator, tphi]
    simp
    field_simp
    ring
  · simp only [ringNorm, fB, fW, fX, Del, Sig_equator, tphi]
    simp
    field_simp
    ring

/-- **The two equations of a circular photon orbit.** -/
theorem photon_equations {r Ω : ℝ} (hr : r ≠ 0) :
    (ringForce M a r 1 Ω = 0 ∧ ringNorm M a r 1 Ω = 0) ↔
      r ^ 3 * Ω ^ 2 = M * (1 - a * Ω) ^ 2 ∧ (3 * r ^ 2 + a ^ 2) * Ω ^ 2 = 1 := by
  obtain ⟨h1, h2⟩ := ring_eq (M := M) (a := a) hr 1 Ω
  rw [h1, h2]
  have h3 : 2 / r ^ 2 ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right h3, sub_eq_zero]
  refine and_congr_right fun H => ?_
  have e : 2 * M / r * (1 - a * Ω) ^ 2 = 2 * r ^ 2 * Ω ^ 2 := by
    field_simp; linear_combination -H
  rw [e]
  constructor <;> intro h <;> linear_combination h

/-- **The algebra of the photon orbit**: the two equations have a common solution `Ω` exactly on the tree's `PhotonOrbit`. -/
theorem photon_exists_iff {r : ℝ} (hr : r ≠ 0) :
    (∃ Ω, r ^ 3 * Ω ^ 2 = M * (1 - a * Ω) ^ 2 ∧ (3 * r ^ 2 + a ^ 2) * Ω ^ 2 = 1) ↔ PhotonOrbit M (a ^ 2) r := by
  unfold PhotonOrbit
  have hq : 0 < 3 * r ^ 2 + a ^ 2 := by positivity
  constructor
  · rintro ⟨Ω, h1, h2⟩
    have hΩ : Ω ≠ 0 := by rintro rfl; simp at h2
    have h3 : Ω * (3 * M * r ^ 2 + 2 * a ^ 2 * M - r ^ 3) = 2 * a * M := by
      apply mul_left_cancel₀ hΩ
      linear_combination M * h2 - h1
    have h4 : (3 * M * r ^ 2 + 2 * a ^ 2 * M - r ^ 3) ^ 2 = 4 * a ^ 2 * M ^ 2 * (3 * r ^ 2 + a ^ 2) := by
      have := congrArg (fun x => (3 * r ^ 2 + a ^ 2) * x ^ 2) h3
      linear_combination this - (3 * M * r ^ 2 + 2 * a ^ 2 * M - r ^ 3) ^ 2 * h2
    apply mul_left_cancel₀ (pow_ne_zero 3 hr)
    linear_combination h4
  · intro h
    set q := √(3 * r ^ 2 + a ^ 2) with hqd
    have hq0 : 0 < q := Real.sqrt_pos.2 hq
    have hq2 : q ^ 2 = 3 * r ^ 2 + a ^ 2 := Real.sq_sqrt hq.le
    set Q := 3 * M * r ^ 2 + 2 * a ^ 2 * M - r ^ 3 with hQ
    have h4 : (Q - 2 * a * M * q) * (Q + 2 * a * M * q) = 0 := by
      rw [hQ]; linear_combination r ^ 3 * h - 4 * a ^ 2 * M ^ 2 * hq2
    rcases mul_eq_zero.1 h4 with h5 | h5
    · refine ⟨1 / q, ?_, by rw [← hq2]; field_simp⟩
      field_simp
      rw [hQ] at h5
      linear_combination -h5 - M * hq2
    · refine ⟨-1 / q, ?_, by rw [← hq2]; field_simp⟩
      field_simp
      rw [hQ] at h5
      linear_combination -h5 - M * hq2

/-- The curve is a null geodesic: the geodesic equation at every parameter and `g(γ̇, γ̇) = 0`. -/
def IsNullGeodesic {n : ℕ} (g : MetricField n) (γ : ℝ → Coord n) : Prop :=
  IsGeodesic g γ ∧ ∀ s, quad g (γ s) (vel γ s) = 0

/-- The circle `s ↦ (s, r₀, π/2, Ω s)` is a null geodesic of the Boyer–Lindquist metric exactly when the two equations hold. -/
theorem nullOrbit_BL_iff {r₀ Ω : ℝ} (hr : r₀ ≠ 0) (hD : Del M a r₀ ≠ 0) :
    IsNullGeodesic (kerrBL M a) (fun s => ![s, r₀, π / 2, Ω * s]) ↔
      r₀ ^ 3 * Ω ^ 2 = M * (1 - a * Ω) ^ 2 ∧ (3 * r₀ ^ 2 + a ^ 2) * Ω ^ 2 = 1 := by
  have e : (fun s => ![s, r₀, π / 2, Ω * s]) = orbit 0 r₀ 0 1 Ω := by funext s; simp [orbit]
  rw [e, IsNullGeodesic, orbit_BL_iff hr hD, ← photon_equations hr]
  simp only [quad_orbit_BL hr, forall_const]

/-- The same in ingoing coordinates, at every radius. -/
theorem nullOrbit_In_iff {r₀ Ω : ℝ} (hr : r₀ ≠ 0) :
    IsNullGeodesic (kerrIn M a) (fun s => ![s, r₀, π / 2, Ω * s]) ↔
      r₀ ^ 3 * Ω ^ 2 = M * (1 - a * Ω) ^ 2 ∧ (3 * r₀ ^ 2 + a ^ 2) * Ω ^ 2 = 1 := by
  have e : (fun s => ![s, r₀, π / 2, Ω * s]) = orbit 0 r₀ 0 1 Ω := by funext s; simp [orbit]
  rw [e, IsNullGeodesic, orbit_In_iff hr, ← photon_equations hr]
  simp only [quad_orbit_In hr, forall_const]

/-- **The photon orbits of Kerr, Boyer–Lindquist coordinates**: off the horizons, the circle `s ↦ (s, r₀, π/2, Ω s)` is a null geodesic
for some `Ω` exactly when `r₀ (r₀ − 3M)² = 4 a² M`. -/
theorem photonOrbit_iff_BL {r₀ : ℝ} (hr : r₀ ≠ 0) (hD : Del M a r₀ ≠ 0) :
    (∃ Ω, IsNullGeodesic (kerrBL M a) fun s => ![s, r₀, π / 2, Ω * s]) ↔ PhotonOrbit M (a ^ 2) r₀ := by
  rw [← photon_exists_iff hr]; exact exists_congr fun Ω => nullOrbit_BL_iff hr hD

/-- **The photon orbits of Kerr, ingoing coordinates**: at every radius `r₀ ≠ 0`, horizons included. -/
theorem photonOrbit_iff_In {r₀ : ℝ} (hr : r₀ ≠ 0) :
    (∃ Ω, IsNullGeodesic (kerrIn M a) fun s => ![s, r₀, π / 2, Ω * s]) ↔ PhotonOrbit M (a ^ 2) r₀ := by
  rw [← photon_exists_iff hr]; exact exists_congr fun Ω => nullOrbit_In_iff hr

/-- **At a horizon the Boyer–Lindquist matrix is singular and Lean's inverse of it is `0`**, so there every circle satisfies the
equation `IsGeodesic` as written: this is why `photonOrbit_iff_BL` excludes `Δ = 0` and the horizon is treated in `kerrIn`. -/
theorem orbit_BL_horizon {t₀ r₀ φ₀ α β : ℝ} (hD : Del M a r₀ = 0) : IsGeodesic (kerrBL M a) (orbit t₀ r₀ φ₀ α β) := by
  intro s k
  have hdet : (kerrBL M a (orbit t₀ r₀ φ₀ α β s)).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero 1 fun j => by fin_cases j <;> simp [kerrBL, orbit, hD]
  have hi : inverseMetric (kerrBL M a) (orbit t₀ r₀ φ₀ α β s) = 0 :=
    Matrix.nonsing_inv_apply_not_isUnit _ (by rw [hdet]; exact not_isUnit_zero)
  have h2 : deriv (fun u => deriv (fun v => orbit t₀ r₀ φ₀ α β v k) u) s = 0 := by
    have e : (fun u => deriv (fun v => orbit t₀ r₀ φ₀ α β v k) u) = fun _ => tphi α β k :=
      funext fun u => (hasDerivAt_orbit t₀ r₀ φ₀ α β u k).deriv
    rw [e]; simp
  rw [h2]
  simp [christoffel, hi]

/-- **Without the condition `Δ ≠ 0` the equivalence for `kerrBL` is false**: at `a = 0`, `r₀ = 2M` the circle at rest satisfies the
equation and is null, and `r₀ (r₀ − 3M)² = 4a²M` fails. -/
theorem photonOrbit_iff_BL_false_at_horizon :
    ¬ ∀ M a r₀ : ℝ, 0 < M → 0 < r₀ →
      ((∃ Ω, IsNullGeodesic (kerrBL M a) fun s => ![s, r₀, π / 2, Ω * s]) ↔ PhotonOrbit M (a ^ 2) r₀) := by
  intro H
  have h := (H 1 0 2 one_pos two_pos).1 ⟨0, ?_⟩
  · unfold PhotonOrbit at h; norm_num at h
  · have e : (fun s : ℝ => ![s, 2, π / 2, 0 * s]) = orbit 0 2 0 1 0 := by funext s; simp [orbit]
    rw [e]
    refine ⟨orbit_BL_horizon (by unfold Del; norm_num), fun s => ?_⟩
    rw [quad_orbit_BL two_ne_zero, (ring_eq two_ne_zero 1 0).2]; norm_num

/-! ## The statements of `YangMills.KerrOrbits` as statements about geodesics -/

/-- `photonOrbit_of_angle`: if `a² = M² cos² 3φ`, `cos φ ≠ 0`, a photon circles at `r = 4M cos² φ`. -/
theorem geodesic_of_angle (hM : 0 < M) {φ : ℝ} (h : cos (3 * φ) ^ 2 = a ^ 2 / M ^ 2) (hc : cos φ ≠ 0) :
    ∃ Ω, IsNullGeodesic (kerrIn M a) fun s => ![s, 4 * M * cos φ ^ 2, π / 2, Ω * s] :=
  (photonOrbit_iff_In (by positivity)).2 (photonOrbit_of_angle hM.ne' h)

/-- **Every circular photon orbit of a hole with `a² ≤ M²` is at `r = 4M cos² φ` with `cos² 3φ = a²/M²`.** -/
theorem angle_of_geodesic (hM : 0 < M) (ha : a ^ 2 ≤ M ^ 2) {r₀ : ℝ} (hr : r₀ ≠ 0)
    (h : ∃ Ω, IsNullGeodesic (kerrIn M a) fun s => ![s, r₀, π / 2, Ω * s]) :
    ∃ φ, r₀ = 4 * M * cos φ ^ 2 ∧ cos (3 * φ) ^ 2 = a ^ 2 / M ^ 2 := by
  have h1 := (photonOrbit_iff_In hr).1 h
  unfold PhotonOrbit at h1
  have h2 : 0 ≤ r₀ := by
    by_contra hn
    push Not at hn
    have h3 : 0 < (r₀ - 3 * M) ^ 2 := by
      have : r₀ - 3 * M ≠ 0 := by intro h'; linarith
      positivity
    nlinarith [mul_neg_of_neg_of_pos hn h3, mul_nonneg (sq_nonneg a) hM.le]
  have h4 : r₀ ≤ 4 * M := by
    by_contra hn
    push Not at hn
    have h5 : (r₀ - 4 * M) * (r₀ - M) ^ 2 ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_right ha hM.le]
    have h6 : 0 < (r₀ - 4 * M) * (r₀ - M) ^ 2 := mul_pos (by linarith) (by
      have : 0 < r₀ - M := by linarith
      positivity)
    linarith
  have h7 : 0 ≤ r₀ / (4 * M) := by positivity
  have h8 : r₀ / (4 * M) ≤ 1 := by rw [div_le_one (by positivity)]; exact h4
  have h9 : cos (arccos √(r₀ / (4 * M))) ^ 2 = r₀ / (4 * M) := by
    rw [cos_arccos (by linarith [Real.sqrt_nonneg (r₀ / (4 * M))]) (Real.sqrt_le_one.2 h8), Real.sq_sqrt h7]
  refine ⟨arccos √(r₀ / (4 * M)), by rw [h9]; field_simp, ?_⟩
  generalize arccos √(r₀ / (4 * M)) = φ at *
  have h10 : r₀ = 4 * M * cos φ ^ 2 := by rw [h9]; field_simp
  rw [cos_three_mul, eq_div_iff (by positivity)]
  rw [h10] at h1
  apply mul_left_cancel₀ (show 4 * M ≠ 0 by positivity)
  linear_combination h1

/-- `orbit_param`: for the hole whose horizons are `x = g e^τ`, `y = g e^{−τ}` (mass `(x + y)/2`, spin squared `xy`), a real angle with
`cos² 3φ · cosh² τ = 1` gives a circular null geodesic at `r = 4M cos² φ`. -/
theorem geodesic_of_param {g : ℝ} (hg : 0 < g) (τ φ : ℝ) (h : cos (3 * φ) ^ 2 * cosh τ ^ 2 = 1) (hc : cos φ ≠ 0)
    (ha : a ^ 2 = spinSq (g * exp τ) (g * exp (-τ))) :
    ∃ Ω, IsNullGeodesic (kerrIn (mass (g * exp τ) (g * exp (-τ))) a)
      fun s => ![s, 4 * mass (g * exp τ) (g * exp (-τ)) * cos φ ^ 2, π / 2, Ω * s] := by
  have hM : 0 < mass (g * exp τ) (g * exp (-τ)) := by unfold mass; positivity
  refine (photonOrbit_iff_In (by positivity)).2 ?_
  rw [ha]; exact orbit_param hg τ φ h

/-- `extremal_meet`: at `a = M` the horizon generator at `r = M` is itself a circular null geodesic, in ingoing coordinates; its angular
velocity is the horizon's, `1/(2M)`. -/
theorem geodesic_extremal_meet (hM : 0 < M) :
    kerrHorizon M (M ^ 2) M = 0 ∧ IsNullGeodesic (kerrIn M M) fun s => ![s, M, π / 2, 1 / (2 * M) * s] := by
  refine ⟨(extremal_meet M).1, (nullOrbit_In_iff hM.ne').2 ⟨?_, ?_⟩⟩ <;> field_simp <;> ring

/-- `extremal_retrograde`, with the angular velocity: at `a = M` the circle at `r = 4M` is a null geodesic exactly for `Ω = −1/(7M)`, so
it runs against the hole and its coordinate period over `2π` is `7M`. -/
theorem geodesic_extremal_retrograde (hM : 0 < M) (Ω : ℝ) :
    IsNullGeodesic (kerrBL M M) (fun s => ![s, 4 * M, π / 2, Ω * s]) ↔ Ω = -(1 / (7 * M)) := by
  have hD : Del M M (4 * M) ≠ 0 := by
    have : Del M M (4 * M) = 9 * M ^ 2 := by unfold Del; ring
    rw [this]; positivity
  rw [nullOrbit_BL_iff (by positivity) hD]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : (M * Ω) ^ 2 = 1 / 49 := by linear_combination h2 / 49
    have h4 : M * (1 - 2 * (M * Ω) - 63 * (M * Ω) ^ 2) = 0 := by linear_combination -h1
    have h5 : 1 - 2 * (M * Ω) - 63 * (M * Ω) ^ 2 = 0 := (mul_eq_zero.1 h4).resolve_left hM.ne'
    have h6 : M * Ω = -(1 / 7) := by linarith
    field_simp; linarith
  · rintro rfl
    constructor <;> field_simp <;> ring

/-- `schwarzschild_orbit`: at zero spin a photon circles at `r₀` exactly for `r₀ = 3M`. -/
theorem schwarzschild_photon_iff {r₀ : ℝ} (hr : r₀ ≠ 0) :
    (∃ Ω, IsNullGeodesic (kerrIn M 0) fun s => ![s, r₀, π / 2, Ω * s]) ↔ r₀ = 3 * M := by
  rw [photonOrbit_iff_In hr]
  constructor
  · intro h
    unfold PhotonOrbit at h
    have : r₀ * (r₀ - 3 * M) ^ 2 = 0 := by linear_combination h
    have := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left hr)
    linarith
  · rintro rfl
    have := schwarzschild_orbit M
    simpa using this

/-- The same in Boyer–Lindquist coordinates, away from `r₀ = 2M`. -/
theorem schwarzschild_photon_iff_BL {r₀ : ℝ} (hr : r₀ ≠ 0) (h2 : r₀ ≠ 2 * M) :
    (∃ Ω, IsNullGeodesic (kerrBL M 0) fun s => ![s, r₀, π / 2, Ω * s]) ↔ r₀ = 3 * M := by
  have hD : Del M 0 r₀ ≠ 0 := by
    have : Del M 0 r₀ = r₀ * (r₀ - 2 * M) := by unfold Del; ring
    rw [this]; exact mul_ne_zero hr (sub_ne_zero.2 h2)
  rw [photonOrbit_iff_BL hr hD, ← photonOrbit_iff_In hr, schwarzschild_photon_iff hr]

end RH.GravityLaw.KerrGeodesic
