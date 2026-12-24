import Vendor.Whole.Dec24.GravityLaw.MyersPerryVacuum.Charts

/-!
# The horizon function is where the Killing generator is null

The fields `s ∂_t + ∑ ω_i ∂_{φ_i}` with constant coefficients are Killing for the Myers–Perry metric (`isKilling_orbit`). At the
radius `r` the one with `ω_i = −a_i/(r² + a_i²)` has length `−F (Π − μ r)/Π` (`quad_generator`), so it is null exactly where the
horizon function `Π − μ r` vanishes, and timelike exactly where it is positive. Without naming the angular velocities: `Π = μ r` at
`r` exactly when some Killing combination `∂_t + ∑ Ω_i ∂_{φ_i}` is null in every direction (`horizon_iff_exists_null`), those `Ω_i` are then unique
(`omega_unique`), and exactly when the metric degenerates on the span of the Killing fields (`orbit_degenerate_iff`).

On the proof path: the tree's horizon radii, `mpMass` for equal spins and `rp` for Kerr, are the zeros of a length taken from the
metric (`horizonFn_mpMass`, `horizonFn_kerr`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.MyersPerryVacuum

open scoped BigOperators Matrix Topology
open Matrix RH.QueensKerr Real

variable {n : ℕ}

/-- The vector `s ∂_t + ∑ ω_i ∂_{φ_i}`. -/
def orbit (s : ℝ) (ω : Fin n → ℝ) : Coord (2 + (n + n)) := vec s 0 0 ω

/-- The angular velocities `Ω_i = −a_i/(r² + a_i²)` at the radius `r`. -/
def mpOm (a : Fin n → ℝ) (r : ℝ) (i : Fin n) : ℝ := -a i / (r ^ 2 + a i ^ 2)

/-- **The time translation and the rotations of all the planes are symmetries.** -/
theorem isKilling_orbit (μ : ℝ) (a : Fin n → ℝ) (c : SphereChart n) (s : ℝ) (ω : Fin n → ℝ) :
    IsKilling (mpMetric μ a c) (fun _ => orbit s ω) Set.univ := by
  have same : ∀ (q : Coord (2 + (n + n))) (k : Fin (2 + (n + n))) (x : ℝ), k ≠ iR n → (∀ j, k ≠ iY j) →
      mpMetric μ a c (Function.update q k x) = mpMetric μ a c q := fun q k x h1 h2 => by
    have e1 : Function.update q k x (iR n) = q (iR n) := Function.update_of_ne (Ne.symm h1) _ _
    have e2 : lat (Function.update q k x) = lat q := funext fun j => Function.update_of_ne (Ne.symm (h2 j)) _ _
    unfold mpMetric; rw [e1, e2]
  refine Horizon.isKilling_const _ fun k hk i j q x => ?_
  have h : mpMetric μ a c (Function.update q k x) = mpMetric μ a c q := by
    induction k using casesD with
    | hT => exact same q _ x iT_ne_iR iT_ne_iY
    | hR => exact absurd (by simp [orbit]) hk
    | hY l => exact absurd (by simp [orbit]) hk
    | hF l => exact same q _ x (iF_ne_iR l) (iF_ne_iY l)
  rw [h]

/-- The length of a Killing combination in terms of the tree's form. -/
theorem quad_orbit (μ : ℝ) (a : Fin n → ℝ) (c : SphereChart n) (p : Coord (2 + (n + n))) (s : ℝ) (ω : Fin n → ℝ) :
    quad (mpMetric μ a c) p (orbit s ω) =
      myersPerry n μ a (p (iR n)) (fun i => c.m i (lat p)) s 0 (fun _ => 0) 0 ω := by
  have h0 : lat (orbit s ω) = (0 : Coord n) := funext fun j => by simp [lat, orbit]
  rw [quad_mpMetric, h0]; simp [orbit]

/-- The length of the generator, at any direction of the sphere. -/
theorem myersPerry_generator (μ : ℝ) (a : Fin n → ℝ) {r : ℝ} (hr : r ≠ 0) {m : Fin n → ℝ} {α : ℝ} (hu : ∑ i, m i ^ 2 + α ^ 2 = 1) :
    myersPerry n μ a r m 1 0 (fun _ => 0) 0 (mpOm a r) = -(mpF a r m * horizonFn μ a r / ∏ i, (r ^ 2 + a i ^ 2)) := by
  have hP := fun j => (quadPos hr (a j)).ne'
  have hF := (mpF_pos (a := a) hr hu).ne'
  have hQ := prod_ne a hr
  have e4 : ∑ i, a i ^ 2 * m i ^ 2 / (r ^ 2 + a i ^ 2) = 1 - mpF a r m := by rw [mpF]; ring
  have e1 : ∑ i, a i * m i ^ 2 * mpOm a r i = -(1 - mpF a r m) := by
    rw [← e4, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by have := hP i; rw [mpOm]; field_simp
  have e2 : ∑ i, (r ^ 2 + a i ^ 2) * ((0 : ℝ) ^ 2 + m i ^ 2 * mpOm a r i ^ 2) = 1 - mpF a r m := by
    rw [← e4]
    exact Finset.sum_congr rfl fun i _ => by have := hP i; rw [mpOm]; field_simp; ring
  rw [myersPerry, e1, e2, e4, horizonFn]
  generalize (∏ i, (r ^ 2 + a i ^ 2)) = Q at *
  rw [show 1 - (1 - mpF a r m) = mpF a r m by ring]
  generalize mpF a r m = F at *
  field_simp
  ring

/-- **The length of the Killing generator is the horizon function**: `g(ξ, ξ) = −F (Π − μ r)/Π` with
`ξ = ∂_t − ∑ a_i/(r² + a_i²) ∂_{φ_i}`. -/
theorem quad_generator (μ : ℝ) (a : Fin n → ℝ) (c : SphereChart n) {p : Coord (2 + (n + n))} (hp : lat p ∈ c.W) (hr : p (iR n) ≠ 0) :
    quad (mpMetric μ a c) p (orbit 1 (mpOm a (p (iR n)))) =
      -(mpF a (p (iR n)) (fun i => c.m i (lat p)) * horizonFn μ a (p (iR n)) / ∏ i, (p (iR n) ^ 2 + a i ^ 2)) := by
  rw [quad_orbit, myersPerry_generator μ a hr (c.unit _ hp)]

/-- **The Killing generator is null exactly where the horizon function vanishes.** -/
theorem generator_null_iff (μ : ℝ) (a : Fin n → ℝ) (c : SphereChart n) {p : Coord (2 + (n + n))} (hp : lat p ∈ c.W) (hr : p (iR n) ≠ 0) :
    quad (mpMetric μ a c) p (orbit 1 (mpOm a (p (iR n)))) = 0 ↔ horizonFn μ a (p (iR n)) = 0 := by
  rw [quad_generator μ a c hp hr, neg_eq_zero, div_eq_zero_iff, or_iff_left (prod_ne a hr), mul_eq_zero,
    or_iff_right (mpF_pos hr (c.unit _ hp)).ne']

/-- **It is timelike exactly where the horizon function is positive.** -/
theorem generator_timelike_iff (μ : ℝ) (a : Fin n → ℝ) (c : SphereChart n) {p : Coord (2 + (n + n))} (hp : lat p ∈ c.W)
    (hr : p (iR n) ≠ 0) :
    quad (mpMetric μ a c) p (orbit 1 (mpOm a (p (iR n)))) < 0 ↔ 0 < horizonFn μ a (p (iR n)) := by
  have hQ : 0 < ∏ i, (p (iR n) ^ 2 + a i ^ 2) := Finset.prod_pos fun i _ => quadPos hr (a i)
  rw [quad_generator μ a c hp hr, neg_lt_zero, div_pos_iff_of_pos_right hQ, mul_pos_iff_of_pos_left (mpF_pos hr (c.unit _ hp))]

/-- **The horizon without its angular velocities**: `Π = μ r` at the radius `r` exactly when one Killing combination
`∂_t + ∑ Ω_i ∂_{φ_i}` is null there in every direction. -/
theorem horizon_iff_exists_null (μ : ℝ) (a : Fin n → ℝ) {r : ℝ} (hr : r ≠ 0) :
    horizonFn μ a r = 0 ↔ ∃ Ω : Fin n → ℝ, ∀ (m : Fin n → ℝ) (α : ℝ), ∑ i, m i ^ 2 + α ^ 2 = 1 →
      myersPerry n μ a r m 1 0 (fun _ => 0) 0 Ω = 0 := by
  constructor
  · intro h
    exact ⟨mpOm a r, fun m α hu => by rw [myersPerry_generator μ a hr hu, h]; simp⟩
  · rintro ⟨Ω, h⟩
    have h1 := h 0 1 (by simp)
    have hQ := prod_ne a hr
    simp only [myersPerry, Pi.zero_apply] at h1
    simp at h1
    rw [horizonFn]
    have h2 : μ * r / ∏ i, (r ^ 2 + a i ^ 2) = 1 := by linarith
    rw [div_eq_one_iff_eq hQ] at h2
    linarith

/-- **The angular velocities of the horizon are determined by the metric**: a Killing combination null in every direction at a
radius with `Π = μ r` has `Ω_i = −a_i/(r² + a_i²)`. -/
theorem omega_unique (μ : ℝ) (a : Fin n → ℝ) {r : ℝ} (hr : r ≠ 0) (hh : horizonFn μ a r = 0) {Ω : Fin n → ℝ}
    (h : ∀ (m : Fin n → ℝ) (α : ℝ), ∑ i, m i ^ 2 + α ^ 2 = 1 → myersPerry n μ a r m 1 0 (fun _ => 0) 0 Ω = 0) :
    Ω = mpOm a r := by
  funext j
  have hP := (quadPos hr (a j)).ne'
  have hQ := prod_ne a hr
  have h1 := h (Pi.single j 1) 0 (by simp [Pi.single_apply])
  have s1 : ∀ f : Fin n → ℝ, ∑ i, f i * (Pi.single j (1 : ℝ) : Fin n → ℝ) i ^ 2 = f j := fun f => by
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]; simp
  have e1 : ∑ i, a i ^ 2 * (Pi.single j (1 : ℝ) : Fin n → ℝ) i ^ 2 / (r ^ 2 + a i ^ 2) = a j ^ 2 / (r ^ 2 + a j ^ 2) := by
    rw [← s1 fun i => a i ^ 2 / (r ^ 2 + a i ^ 2)]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, a i * (Pi.single j (1 : ℝ) : Fin n → ℝ) i ^ 2 * Ω i = a j * Ω j := by
    rw [← s1 fun i => a i * Ω i]; exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : ∑ i, (r ^ 2 + a i ^ 2) * ((0 : ℝ) ^ 2 + (Pi.single j (1 : ℝ) : Fin n → ℝ) i ^ 2 * Ω i ^ 2) = (r ^ 2 + a j ^ 2) * Ω j ^ 2 := by
    rw [← s1 fun i => (r ^ 2 + a i ^ 2) * Ω i ^ 2]; exact Finset.sum_congr rfl fun i _ => by ring
  have hμ : μ * r = ∏ i, (r ^ 2 + a i ^ 2) := by rw [horizonFn] at hh; linarith
  rw [myersPerry, e1, e2, e3, hμ] at h1
  have hF : 1 - a j ^ 2 / (r ^ 2 + a j ^ 2) = r ^ 2 / (r ^ 2 + a j ^ 2) := by field_simp; ring
  rw [hF] at h1
  have h2 : (a j + (r ^ 2 + a j ^ 2) * Ω j) ^ 2 = 0 := by
    have h3 : (a j + (r ^ 2 + a j ^ 2) * Ω j) ^ 2 = r ^ 2 * (-1 ^ 2 +
        (∏ i, (r ^ 2 + a i ^ 2)) / ((∏ i, (r ^ 2 + a i ^ 2)) * (r ^ 2 / (r ^ 2 + a j ^ 2))) * (1 + a j * Ω j) ^ 2
        + (∏ i, (r ^ 2 + a i ^ 2)) * (r ^ 2 / (r ^ 2 + a j ^ 2)) / (∏ i, (r ^ 2 + a i ^ 2) - ∏ i, (r ^ 2 + a i ^ 2)) * 0 ^ 2
        + (r ^ 2 + a j ^ 2) * Ω j ^ 2 + r ^ 2 * 0 ^ 2) := by
      generalize (∏ i, (r ^ 2 + a i ^ 2)) = Q at *
      field_simp; ring
    rw [h3, h1, mul_zero]
  have h4 := pow_eq_zero_iff (two_ne_zero) |>.1 h2
  rw [mpOm, eq_div_iff hP]; linarith

/-- The metric between two Killing combinations. -/
theorem orbit_form (μ : ℝ) (a : Fin n → ℝ) (c : SphereChart n) (p : Coord (2 + (n + n))) (s s' : ℝ) (ω ω' : Fin n → ℝ) :
    orbit s ω ⬝ᵥ (mpMetric μ a c p *ᵥ orbit s' ω') = -(s * s')
      + μ * p (iR n) / ((∏ i, (p (iR n) ^ 2 + a i ^ 2)) * mpF a (p (iR n)) fun i => c.m i (lat p))
        * ((s + ∑ i, a i * c.m i (lat p) ^ 2 * ω i) * (s' + ∑ i, a i * c.m i (lat p) ^ 2 * ω' i))
      + ∑ i, (p (iR n) ^ 2 + a i ^ 2) * (c.m i (lat p) ^ 2 * (ω i * ω' i)) := by
  -- polarisation of the quadratic form
  have pol : ∀ v w : Coord (2 + (n + n)), v ⬝ᵥ (mpMetric μ a c p *ᵥ w) =
      1 / 2 * (quad (mpMetric μ a c) p (v + w) - quad (mpMetric μ a c) p v - quad (mpMetric μ a c) p w) := fun v w => by
    have hsy : w ⬝ᵥ (mpMetric μ a c p *ᵥ v) = v ⬝ᵥ (mpMetric μ a c p *ᵥ w) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mpMetric_symm μ a c p, dotProduct_comm]
    simp only [quad, mulVec_add, dotProduct_add, add_dotProduct]
    rw [hsy]; ring
  have hadd : orbit s ω + orbit s' ω' = orbit (s + s') (fun i => ω i + ω' i) := by
    funext i; induction i using casesD <;> simp [orbit]
  rw [pol, hadd, quad_orbit, quad_orbit, quad_orbit]
  simp only [myersPerry, mpF]
  have e1 : ∑ i, a i * c.m i (lat p) ^ 2 * (ω i + ω' i) = ∑ i, a i * c.m i (lat p) ^ 2 * ω i + ∑ i, a i * c.m i (lat p) ^ 2 * ω' i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, (p (iR n) ^ 2 + a i ^ 2) * ((0 : ℝ) ^ 2 + c.m i (lat p) ^ 2 * (ω i + ω' i) ^ 2) =
      ∑ i, (p (iR n) ^ 2 + a i ^ 2) * ((0 : ℝ) ^ 2 + c.m i (lat p) ^ 2 * ω i ^ 2) + ∑ i, (p (iR n) ^ 2 + a i ^ 2) * ((0 : ℝ) ^ 2 + c.m i (lat p) ^ 2 * ω' i ^ 2)
        + 2 * ∑ i, (p (iR n) ^ 2 + a i ^ 2) * (c.m i (lat p) ^ 2 * (ω i * ω' i)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2]; ring

/-- **The horizon is where the orbits of the symmetries become null surfaces**: off the axes, the metric restricted to the span of the
Killing fields `∂_t`, `∂_{φ_i}` is degenerate exactly where `Π = μ r`. -/
theorem orbit_degenerate_iff (μ : ℝ) (a : Fin n → ℝ) (c : SphereChart n) {p : Coord (2 + (n + n))} (hp : lat p ∈ c.W) (hr : p (iR n) ≠ 0)
    (hm : ∀ i, c.m i (lat p) ≠ 0) :
    (∃ (s : ℝ) (ω : Fin n → ℝ), (s, ω) ≠ 0 ∧ ∀ (s' : ℝ) (ω' : Fin n → ℝ), orbit s ω ⬝ᵥ (mpMetric μ a c p *ᵥ orbit s' ω') = 0) ↔
      horizonFn μ a (p (iR n)) = 0 := by
  have hP := fun j => (quadPos hr (a j)).ne'
  have hF := (mpF_pos (a := a) hr (c.unit _ hp)).ne'
  have hQ := prod_ne a hr
  set r := p (iR n) with hrdef
  set m := fun i => c.m i (lat p) with hmdef
  have gen : ∀ (s' : ℝ) (ω' : Fin n → ℝ), orbit 1 (mpOm a r) ⬝ᵥ (mpMetric μ a c p *ᵥ orbit s' ω') =
      -(horizonFn μ a r / ∏ i, (r ^ 2 + a i ^ 2)) * (s' + ∑ i, a i * c.m i (lat p) ^ 2 * ω' i) := by
    intro s' ω'
    have e1 : ∑ i, a i * c.m i (lat p) ^ 2 * mpOm a r i = mpF a r m - 1 := by
      rw [mpF, sub_sub_cancel_left, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by have := hP i; simp only [mpOm, hmdef]; field_simp
    have e2 : ∑ i, (r ^ 2 + a i ^ 2) * (c.m i (lat p) ^ 2 * (mpOm a r i * ω' i)) = -∑ i, a i * c.m i (lat p) ^ 2 * ω' i := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by have := hP i; rw [mpOm]; field_simp
    rw [orbit_form, e1, e2, horizonFn]
    generalize (∏ i, (r ^ 2 + a i ^ 2)) = Q at *
    generalize mpF a r m = F at *
    field_simp; ring
  have comm : ∀ v w : Coord (2 + (n + n)), v ⬝ᵥ (mpMetric μ a c p *ᵥ w) = w ⬝ᵥ (mpMetric μ a c p *ᵥ v) := fun v w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, mpMetric_symm μ a c p, dotProduct_comm]
  constructor
  · rintro ⟨s, ω, hne, h⟩
    by_contra hΔ
    have h1 := h 1 (mpOm a r)
    rw [comm, gen] at h1
    have h2 : s + ∑ i, a i * c.m i (lat p) ^ 2 * ω i = 0 :=
      (mul_eq_zero.1 h1).resolve_left (neg_ne_zero.2 (div_ne_zero hΔ hQ))
    have hs : s = 0 := by
      have h3 := h 1 0
      rw [orbit_form, h2] at h3; simpa using h3
    refine hne (Prod.ext hs (funext fun j => ?_))
    have h3 := h 0 (Pi.single j 1)
    have e : ∑ i, (p (iR n) ^ 2 + a i ^ 2) * (c.m i (lat p) ^ 2 * (ω i * (Pi.single j (1 : ℝ) : Fin n → ℝ) i)) =
        (r ^ 2 + a j ^ 2) * (c.m j (lat p) ^ 2 * ω j) := by
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]; simp [hrdef]
    rw [orbit_form, h2, e] at h3
    simpa [hP j, hm j] using h3
  · intro hΔ
    exact ⟨1, mpOm a r, fun h => one_ne_zero (congrArg Prod.fst h), fun s' ω' => by rw [gen, hΔ]; simp⟩

/-! ## The radii of the tree -/

-- Restated from `.lake/ym_gap/YMGap/MyersPerryHecke.lean:64` (`MyersPerryHecke.mpEven`), which is not a module of this build.
/-- The horizon function of an even-dimensional hole in the squares of its spins, `∏ (r² + s i) − μ r`: the polynomial that the
record joins to Hecke's quadratic. -/
def mpEven {n : ℕ} (s : Fin n → ℝ) (μ r : ℝ) : ℝ := (∏ i, (r ^ 2 + s i)) - μ * r

/-- **The record's horizon polynomial is read off the metric**: it vanishes exactly where the Killing generator of the Myers–Perry metric is
null. -/
theorem mpEven_eq_zero_iff (μ : ℝ) (a : Fin n → ℝ) (c : SphereChart n) {p : Coord (2 + (n + n))} (hp : lat p ∈ c.W)
    (hr : p (iR n) ≠ 0) :
    mpEven (fun i => a i ^ 2) μ (p (iR n)) = 0 ↔ quad (mpMetric μ a c) p (orbit 1 (mpOm a (p (iR n)))) = 0 :=
  (generator_null_iff μ a c hp hr).symm

/-- The tree's mass parameter `mpMass k R a` for `k + 1` equal spins puts a zero of the horizon function at `R`. -/
theorem horizonFn_mpMass (k : ℕ) {R : ℝ} (hR : 0 < R) (a : ℝ) : horizonFn (mpMass k R a) (fun _ : Fin (k + 1) => a) R = 0 := by
  rw [horizonFn, mpMass_mul k hR a]; simp

/-- For Kerr the horizon function vanishes exactly at the tree's `r₊` and `r₋`. -/
theorem horizonFn_kerr {M a : ℝ} (h : a ≤ M) (ha : 0 ≤ a) (r : ℝ) :
    horizonFn (2 * M) (fun _ : Fin 1 => -a) r = 0 ↔ r = RH.KerrComplexTime.rm M a ∨ r = RH.KerrComplexTime.rp M a := by
  have e : horizonFn (2 * M) (fun _ : Fin 1 => -a) r = r ^ 2 - 2 * M * r + a ^ 2 := by
    rw [horizonFn, Fin.prod_univ_one]; ring
  rw [e, RH.KerrComplexTime.delta_eq h ha, mul_eq_zero, sub_eq_zero, sub_eq_zero]

end RH.GravityLaw.MyersPerryVacuum
