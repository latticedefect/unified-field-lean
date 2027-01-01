import Vendor.Whole.Dec25.ColeyProblems.KerrMetric
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# The mass and the spin of a hole, read off its curvature at one point

Ricci's tensor of a hole is zero whatever its mass and its spin (`kerr_isVacuum`): both are in the ten numbers of the curvature that Ricci does not see (`RH.CascadeBoxes.vacuum_ten`).

**Already here**, under the names `Ψ₂` and `weyl`: `RH.HoleComplexTime.weyl`, `Ψ₂ = −M/(r − i a cos θ)³`, a formula; `RH.ColeyProblems.kerr_kretschmann_weyl`, which ties its square to the metric (`K = 48 Re Ψ₂²`); and, for the hole in imaginary
time, both hands of the whole curvature, `−(M ± N)/(r ± (N + α cos θ))³` (`RH.DiracTwistor.hands_curvature`, `hand_values`).

Here, for the hole in real time, from the Riemann tensor of the tree's metric `kerrCos M a`:

* `meridian g p`: the sectional curvature of the plane of `r` and `cos θ`. `turning g p`: the curvature that couples that plane with the plane of `t` and `φ`, over the volume. **`reads_weyl`**: `meridian + i · turning = Ψ₂`, itself and not its square.
* **`same_hole`**: outside both outer horizons, at the same `r` and `cos θ ≠ 0`, two holes with the same `Ψ₂` have the same mass and the same spin. **`same_hole_curvature`**: so the two curvatures, with Ricci zero for both, tell the holes apart. On the equator
  (`equator_blind`) `Ψ₂ = −M/r³` for every spin. **`hidden_twin`**: where `a cos θ = √3 r`, which is always inside (`twin_is_inside`), the hole has the same `Ψ₂` as a hole at rest of the mass `−M/8`, so "outside" cannot be left out.
* **`read_all`**: with the change of `Ψ₂` along `r` beside it, one point gives everything: `r − i a cos θ = −3Ψ₂/Ψ₂'` and `M = 27Ψ₂⁴/Ψ₂'³`.
* **`mass_then_spin`**: far away `r³Ψ₂ → −M`, and what is left, times `r`, tends to `−3iJ cos θ`, with `J = Ma`. `sphere_reads_mass`: for the hole at rest, with or without a cosmological constant, `M = r³(K − H²)/2` with `K` the curvature of the plane that
  touches the sphere. That formula is from Emad Mostaque's `physics` (`Derivations/MassReading.lean`, `static`); here it is read off the tree's `kerrAnsatz`.

**What it teaches.** The two hands do read mass and spin as one complex number, but it is not `M + iJ`. The mass is the strength, the spin is the place: `M` at the complex distance `r − i a cos θ`. What makes the mass itself complex is the twist `N` (`hand_values`:
`M ± N`, one for each hand), not the spin. `J` appears only one power of `r` later, as a dipole does beside a charge.

**Triviality check.** `reads_weyl` compares two components of a computed Riemann tensor with a formula written down elsewhere. `same_hole` is not the injectivity of a cube: the cube is not injective, and `hidden_twin` is the failure.
The results are classical (Newman and Penrose; Kinnersley); new are the proofs for the tree's metric.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ClosedSums

open Real Filter Topology RH.GravityLaw RH.GravityLaw.KerrVacuum RH.GravityLaw.Calculus
open RH.HoleComplexTime (weyl)
open RH.GravityLaw.Identities (riemannLow)

/-- The sectional curvature of the plane of two directions `i`, `j` of the chart. -/
def sect (g : MetricField 4) (i j : Fin 4) (p : Coord 4) : ℝ := riemannLow g i j i j p / (g p i i * g p j j - g p i j ^ 2)

/-- The sectional curvature of the meridian plane, of `r` and `cos θ`. -/
def meridian (g : MetricField 4) (p : Coord 4) : ℝ := sect g 1 2 p

/-- The curvature that couples the meridian plane with the plane of `t` and `φ`, over the volume. -/
def turning (g : MetricField 4) (p : Coord 4) : ℝ := -(riemannLow g 1 2 0 3 p / √(-(g p).det))

variable {M a M' a' : ℝ}

theorem low_kerr {h : ℝ → ℝ} {p : Coord 4} (hp : p ∈ ansatzDomain a h) (hh : ContDiffAt ℝ 2 h (p 1)) (l k i j : Fin 4) :
    riemannLow (kerrAnsatz a h) l k i j p = ∑ m, kerrAnsatz a h p l m * RmT a (p 1) (p 2) (Sg a p) (Dl a h p) (vv p) (h (p 1)) (deriv h (p 1)) (deriv (deriv h) (p 1)) i j m k := by
  rw [riemannLow]; exact Finset.sum_congr rfl fun m _ => by rw [riemann_kerrAnsatz hp hh]

/-- The plane of `r` and `cos θ`, in numbers. -/
theorem meridian_kerr {p : Coord 4} (hp : p ∈ ansatzDomain a (kerrH M)) : meridian (kerrCos M a) p = -(M * p 1 * (p 1 ^ 2 - 3 * (a * p 2) ^ 2)) / (p 1 ^ 2 + (a * p 2) ^ 2) ^ 3 := by
  have hh : ContDiffAt ℝ 2 (kerrH M) (p 1) := contDiffAt_const.mul contDiffAt_id
  have R := rel hp
  have hS : p 1 ^ 2 + (a * p 2) ^ 2 = Sg a p := by rw [Sg]; ring
  rw [meridian, sect, kerrCos, low_kerr hp hh, hS, deriv_kerrH, deriv_const, Fin.sum_univ_four]
  have e1 : kerrAnsatz a (kerrH M) p 1 0 = 0 := rfl
  have e2 : kerrAnsatz a (kerrH M) p 1 2 = 0 := rfl
  have e3 : kerrAnsatz a (kerrH M) p 1 3 = 0 := rfl
  have e4 : kerrAnsatz a (kerrH M) p 1 1 = Sg a p / Dl a (kerrH M) p := rfl
  have e5 : kerrAnsatz a (kerrH M) p 2 2 = Sg a p / vv p := rfl
  have e6 : RmT a (p 1) (p 2) (Sg a p) (Dl a (kerrH M) p) (vv p) (kerrH M (p 1)) (2 * M) 0 1 2 1 2 =
      (2 * M * p 1 * Sg a p + 2 * Sg a p * kerrH M (p 1) - 4 * p 1 ^ 2 * kerrH M (p 1)) / (2 * Sg a p ^ 2 * vv p) := rfl
  rw [e1, e2, e3, e4, e5, e6]
  have S0 := R.S0; have D0 := R.D0; have v0 := R.v0
  have hs : Sg a p = p 1 ^ 2 + a ^ 2 * p 2 ^ 2 := rfl
  simp only [kerrH] at *
  field_simp
  rw [hs]; ring

/-- The coupling of the two planes, in numbers. -/
theorem turning_kerr {p : Coord 4} (hp : p ∈ ansatzDomain a (kerrH M)) : turning (kerrCos M a) p = -(M * (a * p 2) * (3 * p 1 ^ 2 - (a * p 2) ^ 2)) / (p 1 ^ 2 + (a * p 2) ^ 2) ^ 3 := by
  have hh : ContDiffAt ℝ 2 (kerrH M) (p 1) := contDiffAt_const.mul contDiffAt_id
  have R := rel hp
  have hS : p 1 ^ 2 + (a * p 2) ^ 2 = Sg a p := by rw [Sg]; ring
  have Sp : 0 < Sg a p := lt_of_le_of_ne (by rw [Sg]; positivity) (Ne.symm R.S0)
  have hd : √(-(kerrAnsatz a (kerrH M) p).det) = Sg a p := by rw [det_kerrAnsatz hp, neg_neg, Real.sqrt_sq Sp.le]
  rw [turning, kerrCos, hd, low_kerr hp hh, hS, deriv_kerrH, deriv_const, Fin.sum_univ_four]
  have e1 : kerrAnsatz a (kerrH M) p 1 0 = 0 := rfl
  have e2 : kerrAnsatz a (kerrH M) p 1 2 = 0 := rfl
  have e3 : kerrAnsatz a (kerrH M) p 1 3 = 0 := rfl
  have e4 : kerrAnsatz a (kerrH M) p 1 1 = Sg a p / Dl a (kerrH M) p := rfl
  have e6 : RmT a (p 1) (p 2) (Sg a p) (Dl a (kerrH M) p) (vv p) (kerrH M (p 1)) (2 * M) 0 0 3 1 2 =
      -(p 2 * a * Dl a (kerrH M) p * (2 * M * Sg a p - 4 * p 1 * kerrH M (p 1)) / (2 * Sg a p ^ 3)) := rfl
  rw [e1, e2, e3, e4, e6]
  have S0 := R.S0; have D0 := R.D0
  have hs : Sg a p = p 1 ^ 2 + a ^ 2 * p 2 ^ 2 := rfl
  simp only [kerrH] at *
  field_simp
  rw [hs]; ring

theorem weyl_parts (M a r θ : ℝ) (h0 : r ^ 2 + (a * cos θ) ^ 2 ≠ 0) :
    weyl M a r θ = ((-(M * r * (r ^ 2 - 3 * (a * cos θ) ^ 2)) / (r ^ 2 + (a * cos θ) ^ 2) ^ 3 : ℝ) : ℂ) +
      ((-(M * (a * cos θ) * (3 * r ^ 2 - (a * cos θ) ^ 2)) / (r ^ 2 + (a * cos θ) ^ 2) ^ 3 : ℝ) : ℂ) * Complex.I := by
  unfold weyl
  obtain ⟨c, hc⟩ : ∃ c, c = a * cos θ := ⟨_, rfl⟩
  rw [← hc] at h0 ⊢
  have hz : ((r : ℂ) - Complex.I * (c : ℝ)) * ((r : ℂ) + Complex.I * (c : ℝ)) = ((r ^ 2 + c ^ 2 : ℝ) : ℂ) := by push_cast; linear_combination (-(c : ℂ) ^ 2) * Complex.I_sq
  have hn : ((r ^ 2 + c ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0
  have h1 : ((r : ℂ) - Complex.I * (c : ℝ)) ≠ 0 := fun h => hn (by rw [← hz, h, zero_mul])
  have h2 : ((r : ℂ) + Complex.I * (c : ℝ)) ≠ 0 := fun h => hn (by rw [← hz, h, mul_zero])
  have e : -(M : ℂ) / ((r : ℂ) - Complex.I * (c : ℝ)) ^ 3 = -(M : ℂ) * ((r : ℂ) + Complex.I * (c : ℝ)) ^ 3 / ((r ^ 2 + c ^ 2 : ℝ) : ℂ) ^ 3 := by
    rw [← hz]; field_simp
  rw [e, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_pow, div_mul_eq_mul_div, ← add_div]
  congr 1
  push_cast
  linear_combination (-(M : ℂ) * (3 * r * c ^ 2 + c ^ 3 * Complex.I)) * Complex.I_sq

/-- **The curvature of the metric reads `Ψ₂`**: the meridian's own curvature is its real part, and the coupling with the plane of `t` and `φ` its imaginary part. -/
theorem reads_weyl {q : Coord 4} (hq : q ∈ Horizon.kerrDomain M a) :
    (meridian (kerrCos M a) (cosChart q) : ℂ) + (turning (kerrCos M a) (cosChart q) : ℂ) * Complex.I = weyl M a (q 1) (q 2) := by
  have hp := cosChart_mapsTo M a hq
  rw [meridian_kerr hp, turning_kerr hp, weyl_parts _ _ _ _ (by have := hq.1; rw [Horizon.Sig] at this; rwa [mul_pow])]
  rfl

/-! ## Two holes with the same reading -/

/-- The numbers behind it: a mass at the distance `r − ic` with `|c| ≤ r` is known from `M/(r − ic)³`. -/
theorem cube_reads {r c d : ℝ} (hr : 0 < r) (hM : 0 < M) (hM' : 0 < M') (hc : |c| ≤ r) (hd : |d| ≤ r)
    (h : (M : ℂ) * ((r : ℂ) - Complex.I * d) ^ 3 = M' * ((r : ℂ) - Complex.I * c) ^ 3) : M = M' ∧ c = d := by
  -- the product of the one distance with the mirror of the other
  have hz : ((r : ℂ) - Complex.I * d) * ((r : ℂ) + Complex.I * c) = ((r ^ 2 + c * d : ℝ) : ℂ) + ((r * (c - d) : ℝ) : ℂ) * Complex.I := by
    push_cast; linear_combination (-(c : ℂ) * d) * Complex.I_sq
  have hn : ((r : ℂ) - Complex.I * c) * ((r : ℂ) + Complex.I * c) = ((r ^ 2 + c ^ 2 : ℝ) : ℂ) := by push_cast; linear_combination (-(c : ℂ) ^ 2) * Complex.I_sq
  have h3 : (M : ℂ) * (((r ^ 2 + c * d : ℝ) : ℂ) + ((r * (c - d) : ℝ) : ℂ) * Complex.I) ^ 3 = ((M' * (r ^ 2 + c ^ 2) ^ 3 : ℝ) : ℂ) := by
    rw [← hz, Complex.ofReal_mul, Complex.ofReal_pow, ← hn]; linear_combination ((r : ℂ) + Complex.I * c) ^ 3 * h
  have hX : 0 ≤ r ^ 2 + c * d := by
    have c2 : c ^ 2 ≤ r ^ 2 := by rw [← sq_abs c]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
    have d2 : d ^ 2 ≤ r ^ 2 := by rw [← sq_abs d]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    nlinarith [sq_nonneg (c + d)]
  obtain ⟨X, eX⟩ : ∃ X, X = r ^ 2 + c * d := ⟨_, rfl⟩
  obtain ⟨Y, eY⟩ : ∃ Y, Y = r * (c - d) := ⟨_, rfl⟩
  rw [← eX] at hX
  rw [← eX, ← eY, show ((X : ℂ) + (Y : ℂ) * Complex.I) ^ 3 = ((X ^ 3 - 3 * X * Y ^ 2 : ℝ) : ℂ) + ((3 * X ^ 2 * Y - Y ^ 3 : ℝ) : ℂ) * Complex.I by
    push_cast; linear_combination (3 * X * Y ^ 2 + Y ^ 3 * Complex.I : ℂ) * Complex.I_sq] at h3
  have hre := congrArg Complex.re h3
  have him := congrArg Complex.im h3
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add] at hre him
  have pos : 0 < M' * (r ^ 2 + c ^ 2) ^ 3 := by positivity
  have hY : Y = 0 := by
    by_contra hY
    have h4 : 3 * X ^ 2 = Y ^ 2 := by
      have : Y * (3 * X ^ 2 - Y ^ 2) = 0 := by have := (mul_eq_zero.1 him).resolve_left hM.ne'; linear_combination this
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hY)
    rw [← h4] at hre
    have : 0 ≤ M * X ^ 3 := by positivity
    nlinarith
  have hcd : c = d := by rw [hY] at eY; exact sub_eq_zero.1 ((mul_eq_zero.1 eY.symm).resolve_left hr.ne')
  refine ⟨?_, hcd⟩
  rw [hY, eX, ← hcd] at hre
  have p3 : 0 < (r ^ 2 + c ^ 2) ^ 3 := by positivity
  exact mul_right_cancel₀ p3.ne' (by linear_combination hre)

theorem dist_ne {r : ℝ} (hr : r ≠ 0) (c : ℝ) : (r : ℂ) - Complex.I * (c : ℝ) ≠ 0 := fun h => hr (by simpa using congrArg Complex.re h)

/-- The outer horizon is at least at `M`, so outside it the spin times the cosine is less than `r`. -/
theorem outside {q : Coord 4} (hM : 0 < M) (ha : |a| ≤ M) (hq : q ∈ blExterior M a) : 0 < q 1 ∧ |a * cos (q 2)| ≤ q 1 := by
  have h := hq.1
  have := Real.sqrt_nonneg (M ^ 2 - a ^ 2)
  refine ⟨by linarith, ?_⟩
  rw [abs_mul]
  nlinarith [abs_cos_le_one (q 2), abs_nonneg a, abs_nonneg (cos (q 2))]

/-- **One component of the curvature at one point tells the mass and the spin**: outside both outer horizons and off the equator, two holes with the same `Ψ₂` at the same place are the same hole. -/
theorem same_hole {q : Coord 4} (hM : 0 < M) (ha : |a| ≤ M) (hM' : 0 < M') (ha' : |a'| ≤ M') (hq : q ∈ blExterior M a) (hq' : q ∈ blExterior M' a') (h0 : cos (q 2) ≠ 0) :
    weyl M a (q 1) (q 2) = weyl M' a' (q 1) (q 2) ↔ M = M' ∧ a = a' := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  obtain ⟨hr, h1⟩ := outside hM ha hq
  obtain ⟨-, h2⟩ := outside hM' ha' hq'
  rw [weyl, weyl, div_eq_div_iff (pow_ne_zero 3 (dist_ne hr.ne' _)) (pow_ne_zero 3 (dist_ne hr.ne' _))] at h
  obtain ⟨e1, e2⟩ := cube_reads hr hM hM' h1 h2 (by linear_combination -h)
  exact ⟨e1, mul_right_cancel₀ h0 e2⟩

/-- **The mass and the spin are in what Ricci does not see**: for both holes Ricci's tensor is zero at the place, and two components of the whole curvature there agree exactly when the holes are the same. -/
theorem same_hole_curvature {q : Coord 4} (hM : 0 < M) (ha : 0 ≤ a) (haM : a ≤ M) (hM' : 0 < M') (ha' : 0 ≤ a') (haM' : a' ≤ M') (hq : q ∈ blExterior M a) (hq' : q ∈ blExterior M' a') (h0 : cos (q 2) ≠ 0) :
    (∀ k j, ricci (kerrCos M a) k j (cosChart q) = 0 ∧ ricci (kerrCos M' a') k j (cosChart q) = 0) ∧
    (meridian (kerrCos M a) (cosChart q) = meridian (kerrCos M' a') (cosChart q) ∧ turning (kerrCos M a) (cosChart q) = turning (kerrCos M' a') (cosChart q) ↔ M = M' ∧ a = a') := by
  have d := blExterior_subset hM ha haM hq
  have d' := blExterior_subset hM' ha' haM' hq'
  refine ⟨fun k j => ⟨kerr_isVacuum M a _ (cosChart_mapsTo M a d) k j, kerr_isVacuum M' a' _ (cosChart_mapsTo M' a' d') k j⟩, ?_⟩
  rw [← same_hole hM (by rwa [abs_of_nonneg ha]) hM' (by rwa [abs_of_nonneg ha']) hq hq' h0, ← reads_weyl d, ← reads_weyl d']
  refine ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun h => ?_⟩
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  exact ⟨h1, h2⟩

/-- **On the equator the spin is not in `Ψ₂`.** -/
theorem equator_blind (M a r : ℝ) {θ : ℝ} (h : cos θ = 0) : weyl M a r θ = ((-M / r ^ 3 : ℝ) : ℂ) := by rw [weyl, h]; push_cast; simp

/-- **Inside there is a twin**: where `a cos θ = √3 r`, the hole has the `Ψ₂` of a hole at rest with the mass `−M/8`. -/
theorem hidden_twin (M : ℝ) {a r θ : ℝ} (hr : r ≠ 0) (h : a * cos θ = √3 * r) : weyl M a r θ = weyl (-(M / 8)) 0 r θ := by
  have s : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have e : ((r : ℂ) - Complex.I * ((√3 * r : ℝ) : ℂ)) ^ 3 = -8 * (r : ℂ) ^ 3 := by
    push_cast
    linear_combination (3 * (r : ℂ) ^ 3 * (√3 : ℝ) ^ 2 - Complex.I * (r : ℂ) ^ 3 * (√3 : ℝ) ^ 3) * Complex.I_sq + (-3 * (r : ℂ) ^ 3 + Complex.I * (r : ℂ) ^ 3 * (√3 : ℝ)) * s
  rw [weyl, weyl, h, e]
  push_cast
  simp only [zero_mul, mul_zero, sub_zero]
  field_simp

/-- The twin is never outside. -/
theorem twin_is_inside {q : Coord 4} (hM : 0 < M) (ha : |a| ≤ M) (hq : q ∈ blExterior M a) : a * cos (q 2) ≠ √3 * q 1 := fun h => by
  obtain ⟨hr, h1⟩ := outside hM ha hq
  rw [h, abs_of_nonneg (by positivity)] at h1
  have : 1 < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  nlinarith

/-! ## With the change along `r`, and far away -/

theorem hasDerivAt_weyl (M a : ℝ) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) : HasDerivAt (fun r => weyl M a r θ) (3 * M / ((r : ℂ) - Complex.I * (a * cos θ : ℝ)) ^ 4) r := by
  have h0 := dist_ne hr (a * cos θ)
  have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) - Complex.I * (a * cos θ : ℝ)) 1 r := (hasDerivAt_id r).ofReal_comp.sub_const _
  refine ((hasDerivAt_const r (-(M : ℂ))).div (h1.pow 3) (pow_ne_zero 3 h0)).congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  push_cast; ring

/-- **One point and the change along `r` give everything**, the place as well: the distance `r − i a cos θ` is `−3Ψ₂/Ψ₂'` and the mass `27Ψ₂⁴/Ψ₂'³`. -/
theorem read_all (hM : M ≠ 0) (a : ℝ) {r : ℝ} (hr : r ≠ 0) (θ : ℝ) :
    -3 * weyl M a r θ / deriv (fun r => weyl M a r θ) r = (r : ℂ) - Complex.I * (a * cos θ : ℝ) ∧ 27 * weyl M a r θ ^ 4 / deriv (fun r => weyl M a r θ) r ^ 3 = M := by
  have h0 := dist_ne hr (a * cos θ)
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM
  rw [(hasDerivAt_weyl M a hr θ).deriv, weyl]
  constructor
  · field_simp
  · field_simp; ring

/-- **Far away the mass is read first and the spin one power of `r` later**: `r³Ψ₂ → −M`, and `r (r³Ψ₂ + M) → −3iJ cos θ` with `J = Ma`. -/
theorem mass_then_spin (M a θ : ℝ) :
    Tendsto (fun r : ℝ => (r : ℂ) ^ 3 * weyl M a r θ) atTop (𝓝 (-(M : ℂ))) ∧
    Tendsto (fun r : ℝ => (r : ℂ) * ((r : ℂ) ^ 3 * weyl M a r θ + M)) atTop (𝓝 (-3 * Complex.I * ((M * a : ℝ) : ℂ) * (cos θ : ℝ))) := by
  obtain ⟨k, hk⟩ : ∃ k : ℂ, k = Complex.I * (a * cos θ : ℝ) := ⟨_, rfl⟩
  have i0 : Tendsto (fun r : ℝ => ((r : ℂ))⁻¹) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    simpa [Function.comp_def] using this
  have u0 : Tendsto (fun r : ℝ => 1 - k * ((r : ℂ))⁻¹) atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub (i0.const_mul k)
  constructor
  · have h : Tendsto (fun r : ℝ => -(M : ℂ) / (1 - k * ((r : ℂ))⁻¹) ^ 3) atTop (𝓝 (-(M : ℂ) / 1 ^ 3)) := tendsto_const_nhds.div (u0.pow 3) (by norm_num)
    rw [one_pow, div_one] at h
    refine h.congr' ((eventually_gt_atTop 0).mono fun r hr => ?_)
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have h0 := dist_ne hr.ne' (a * cos θ)
    rw [← hk] at h0
    beta_reduce
    unfold weyl
    rw [← hk]
    have h1 : 1 - k * ((r : ℂ))⁻¹ = (r - k) / r := by field_simp
    rw [h1]; field_simp
  · have h : Tendsto (fun r : ℝ => -(M : ℂ) * k * (3 - 3 * (k * ((r : ℂ))⁻¹) + (k * ((r : ℂ))⁻¹) ^ 2) / (1 - k * ((r : ℂ))⁻¹) ^ 3) atTop (𝓝 (-(M : ℂ) * k * (3 - 3 * (k * 0) + (k * 0) ^ 2) / 1 ^ 3)) :=
      ((((tendsto_const_nhds.sub ((i0.const_mul k).const_mul 3)).add ((i0.const_mul k).pow 2)).const_mul _).div (u0.pow 3) (by norm_num))
    have e : -(M : ℂ) * k * (3 - 3 * (k * 0) + (k * 0) ^ 2) / 1 ^ 3 = -3 * Complex.I * ((M * a : ℝ) : ℂ) * (cos θ : ℝ) := by rw [hk]; push_cast; ring
    rw [e] at h
    refine h.congr' ((eventually_gt_atTop 0).mono fun r hr => ?_)
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have h0 := dist_ne hr.ne' (a * cos θ)
    rw [← hk] at h0
    beta_reduce
    unfold weyl
    rw [← hk]
    have h1 : 1 - k * ((r : ℂ))⁻¹ = (r - k) / r := by field_simp
    rw [h1]; field_simp; ring

/-- **For the hole at rest the mass is read off the plane that touches the sphere**, with a cosmological constant or without: `M = r³ (K − H²)/2`. -/
theorem sphere_reads_mass (M H : ℝ) {p : Coord 4} (hp : p ∈ ansatzDomain 0 fun s => 2 * M * s + H ^ 2 * s ^ 4) :
    M = p 1 ^ 3 * (sect (kerrAnsatz 0 fun s => 2 * M * s + H ^ 2 * s ^ 4) 2 3 p - H ^ 2) / 2 := by
  have hh : ContDiffAt ℝ 2 (fun s : ℝ => 2 * M * s + H ^ 2 * s ^ 4) (p 1) := by fun_prop
  have R := rel hp
  have S0 := R.S0
  have v0 := R.v0
  have hs : Sg 0 p = p 1 ^ 2 := by rw [Sg]; ring
  rw [hs] at S0
  have r0 : p 1 ≠ 0 := fun h => S0 (by rw [h]; ring)
  have hD : Dl 0 (fun s => 2 * M * s + H ^ 2 * s ^ 4) p = p 1 ^ 2 - (2 * M * p 1 + H ^ 2 * p 1 ^ 4) := by rw [Dl]; ring
  rw [sect, low_kerr hp hh, Fin.sum_univ_four]
  simp only [RmT, R23, ent67, ent68, ent66, ent65, kerrAnsatz, hs]
  entries
  rw [hD]
  field_simp
  ring_nf

end RH.ClosedSums
