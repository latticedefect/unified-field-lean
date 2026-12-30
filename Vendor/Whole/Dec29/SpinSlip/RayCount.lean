import Vendor.Whole.Dec29.SpinSlip.PullSwap
import Vendor.Whole.Dec25.PenroseSky.Sky
import Vendor.Whole.Dec24.GravityLaw.Linearised.Spin

/-!
# What counts as light, counted by its rays

**Status: speculative and exploratory** as far as `α` goes (Tom, 2026-12-29, on all the `α` work). The theorems are proved mathematics. No value of `α` is derived.

Tom, 2026-12-29: "What counts as light", "Recount the kinds of light using the tree's own cells and codes; 102 are needed, not 12"; then "you should read the reader and get some more idea's bro sort of cooked as the kids say", "we have lot of penrose ray stuff".

**What the tree had**, used here by name.
* Penrose's sky: a ray of light is a point `w` of the sphere, and an observer who starts to move sees it at `e^η w` (`RH.PenroseSky.boost_sky`, `direction`).
* The relative difference as a velocity with a rapidity (`RH.DimensionVelocity.velocity_eq_tanh`), and the two sides of light (`PullSwap.lean`).
* For each ray the photon has two ways to swing, and so has the graviton (`RH.GravityLaw.Linearised.finrank_photon`, `finrank_graviton`), whose swings are the photon's squared.
* Twistor functions, which live on the rays, give the massless fields of every spin (`RH.DiracTwistor.every_spin`). A ray does not ask what goes along it.

**1. The two sides are two patches of the sky.**
* **`ray_moves`**: a ray at the height `z` over the equator goes to `(z + v)/(1 + z v)`, `v = tanh η`: Einstein's rule on the sky.
* `patch_eq`: the rays above the height `v` fill the part `(1 − v)/2` of the sky (Archimedes).
* **`rays_two_sides`**: for the observer with the velocity of the relative difference of `D` and `D'`, the half of all light that was ahead is crowded into the part `D'/(D + D')` of the sky, and the half that was behind fills `D/(D + D')`. So the two sides of light, dimension and pull, are what the two halves of light look like to one who moves.

**2. The pull is a loss of swings.**
* **`swings`**: in `D` dimensions a ray of light has `D − 2` ways to swing. **`pull_swings`**: the pull `4 − D` is two less that. Light is balanced where it swings two ways.
* **`gravity_takes_two`**: in the tree's gravity each of `n` kinds of light is pulled by `2/n`, so all of them together lose two swings, whatever `n` is: as many as the graviton has.

**3. The count.** Say that gravity takes its two swings from all that shares them, `K` kinds with two swings each (put in). **`shared_two`**: then each is pulled by `2/K`, the two sides are `2K − 1` to one, and `1/α` rests at `cK/2`.
* **`rays_on_ray`**: on the tree's fixed ray (`btv_fixed_ray`) all that is massless makes `K = 8 n₁` kinds, half of them bosons and half fermions; for the standard model's twelve it is `96`.
* **`more_light_more_matter`**: if there are `N` times as many kinds of light and each brings its matter, the ray is kept, and `1/α` grows as `N²` and not as `N`. So `102` was asked with the matter held fixed.

**In numbers, outside Lean**, for hypercharge at Planck's scale, where `55.5` is needed.

| what counts | kinds | `1/α_Y` |
|---|---|---|
| light alone | 12 | 6.4 |
| three copies of light, the matter as it is | 36 | 19 |
| `D₄`'s, as light alone | 28 | 15 |
| all that is massless and seen, with right-handed neutrinos | 62 | 33 |
| **all that is massless on the fixed ray** | **96** | **50.9** |
| three copies of light, each with its matter | 36 | 57.3 |
| `E₈`'s, as light alone | 248 | 132 |

**None of them is a result.** By rays the count is `96`, `8` in a hundred short, which is four `e`-folds of the scale and more than the running is uncertain by. Three copies come within `3` in a hundred, but the tree's cell at rest has them count six and not three (`copies_six`), which gives `115`; and each copy would need forty-eight more
Weyl fermions that nobody has seen. About ten counts were tried, spread from `6` to `132`; luck alone would put about one of them within ten parts in a hundred of `55.5`, and there are two. The `96` also gives up the published strength of the pull (`PullSource.lean`) for a principle: it needs `κ = 1/16π` where the paper has `1/2π` (`kappa_of_count`).

**What it teaches.** The better question is not how many kinds of light there are but who shares gravity's two swings. By rays it is everything massless, and that is the first count that comes near without new copies of anything seen.

**Triviality check.** `ray_moves` is the addition of velocities on Penrose's sky and `patch_eq` is Archimedes; that the two patches are `D` and `D'` is what `PullSwap.lean` calls the two sides, read there from a different place. `swings` is a count in linear algebra. `gravity_takes_two` is `n · 2/n = 2`, and that the `2` is the graviton's is a reading: it comes out of `4π/n₁` and `1/2π`, and no reason is given.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinSlip

open Real Set MeasureTheory Filter Topology
open YangMills.SurfaceGravity (velocity)
open RH.PenroseSky (direction sky boost_sky)

/-! ## The sky -/

/-- **Einstein's rule on the sky**: an observer who starts to move along the axis with the rapidity `η` sees the ray at the height `z` go to `(z + v)/(1 + z v)`, `v = tanh η`. -/
theorem ray_moves (η : ℝ) (w : ℂ) : direction (sky (RH.PenroseSky.boost (η : ℂ)) w) 2 = (direction w 2 + tanh η) / (1 + direction w 2 * tanh η) := by
  have hN := Complex.normSq_nonneg w
  have hE := exp_pos η
  have e1 : Complex.normSq (Complex.exp (η : ℂ) * w) = exp η ^ 2 * Complex.normSq w := by
    rw [map_mul, ← Complex.ofReal_exp, Complex.normSq_ofReal, sq]
  have e2 : tanh η = (exp η ^ 2 - 1) / (exp η ^ 2 + 1) := by
    rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg]; field_simp
  have d : ∀ u : ℂ, direction u 2 = (Complex.normSq u - 1) / (Complex.normSq u + 1) := fun u => rfl
  rw [boost_sky, d, d, e1, e2]
  set N := Complex.normSq w
  set E := exp η
  have h1 : E ^ 2 * N + 1 ≠ 0 := by positivity
  have h2 : N + 1 ≠ 0 := by positivity
  have h3 : E ^ 2 + 1 ≠ 0 := by positivity
  have h4 : 1 + (N - 1) / (N + 1) * ((E ^ 2 - 1) / (E ^ 2 + 1)) = 2 * (E ^ 2 * N + 1) / ((N + 1) * (E ^ 2 + 1)) := by field_simp; ring
  rw [h4]; field_simp; ring

/-- The part of the sky above the height `v`: the circle at the angle `θ` from the pole has the length `2π sin θ`. -/
def patch (v : ℝ) : ℝ := (∫ θ in (0 : ℝ)..arccos v, 2 * π * sin θ) / ∫ θ in (0 : ℝ)..π, 2 * π * sin θ

theorem patch_eq {v : ℝ} (h1 : -1 ≤ v) (h2 : v ≤ 1) : patch v = (1 - v) / 2 := by
  have := pi_pos.ne'
  rw [patch, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_sin, integral_sin, cos_arccos h1 h2, cos_zero, cos_pi]
  field_simp; ring

/-- **The two sides of light are two patches of the sky.** To the observer whose velocity is the relative difference of `D` and `D'`, a ray was ahead exactly when it is now above the height of that velocity; those rays, half of all, are crowded into the part `D'/(D + D')`, and the other half fills `D/(D + D')`. -/
theorem rays_two_sides {D D' : ℝ} (h : 0 < D) (h' : 0 < D') :
    (∀ w, 0 < direction w 2 ↔ velocity D D' < direction (sky (RH.PenroseSky.boost (RH.BoostRotation.rapidity (D / D') : ℝ)) w) 2) ∧ patch 0 = 1 / 2 ∧
      patch (velocity D D') = D' / (D + D') ∧ 1 - patch (velocity D D') = D / (D + D') := by
  have hs : 0 < D + D' := by positivity
  have hv := (RH.DimensionVelocity.velocity_eq_tanh h h').1
  have a1 : velocity D D' < 1 := by rw [velocity, div_lt_one hs]; linarith
  have a2 : -1 < velocity D D' := by rw [velocity, lt_div_iff₀ hs]; linarith
  have hp : patch (velocity D D') = D' / (D + D') := by rw [patch_eq a2.le a1.le, velocity]; field_simp; ring
  refine ⟨fun w => ?_, by rw [patch_eq (by norm_num) (by norm_num)]; norm_num, hp, by rw [hp]; field_simp; ring⟩
  rw [ray_moves, ← hv]
  set v := velocity D D'
  have hN := Complex.normSq_nonneg w
  have hz : direction w 2 = (Complex.normSq w - 1) / (Complex.normSq w + 1) := rfl
  have z1 : direction w 2 < 1 := by rw [hz, div_lt_one (by linarith)]; linarith
  have z2 : -1 ≤ direction w 2 := by rw [hz, le_div_iff₀ (by linarith)]; linarith
  have hd : 0 < 1 + direction w 2 * v := by
    rcases le_total 0 v with hv0 | hv0
    · nlinarith [mul_le_mul_of_nonneg_right z2 hv0]
    · nlinarith [mul_le_mul_of_nonpos_right z1.le hv0]
  have hq : 0 < 1 - v ^ 2 := by nlinarith
  rw [lt_div_iff₀ hd]
  constructor <;> intro hh
  · nlinarith [mul_pos hh hq]
  · by_contra hc
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hc)) hq.le]

/-! ## The swings of a ray -/

/-- The amplitudes across a ray `k`. -/
def acrossRay {D : ℕ} (k : Fin D → ℂ) : Submodule ℂ (Fin D → ℂ) := LinearMap.ker (∑ i, k i • (LinearMap.proj i : (Fin D → ℂ) →ₗ[ℂ] ℂ))

/-- **A ray of light in `D` dimensions has `D − 2` ways to swing**: the amplitudes across it, less the one along it, which is no light. For `D = 4` that is the tree's `finrank_photon`. -/
theorem swings {D : ℕ} {k : Fin D → ℂ} (h0 : k ≠ 0) (hk : ∑ i, k i * k i = 0) : Module.finrank ℂ (acrossRay k ⧸ (ℂ ∙ k).submoduleOf (acrossRay k)) = D - 2 := by
  set φ : (Fin D → ℂ) →ₗ[ℂ] ℂ := ∑ i, k i • (LinearMap.proj i : (Fin D → ℂ) →ₗ[ℂ] ℂ) with hφ
  have hap : ∀ a, φ a = ∑ i, k i * a i := fun a => by simp [hφ, LinearMap.sum_apply]
  obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by by_contra hc; push Not at hc; exact h0 (funext hc)
  have hne : φ ≠ 0 := fun h => hj (by have := congrArg (fun f => f (Pi.single j 1)) h; simpa [hap, Pi.single_apply] using this)
  have hr : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.2 (LinearMap.surjective hne)
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h1
  have hle : (ℂ ∙ k) ≤ acrossRay k := by
    rw [Submodule.span_singleton_le_iff_mem]
    show φ k = 0
    rw [hap, hk]
  have h2 : Module.finrank ℂ ((ℂ ∙ k).submoduleOf (acrossRay k)) = 1 := by
    rw [(Submodule.submoduleOfEquivOfLe hle).finrank_eq, finrank_span_singleton h0]
  have h3 := Submodule.finrank_quotient_add_finrank ((ℂ ∙ k).submoduleOf (acrossRay k))
  have h4 : Module.finrank ℂ (acrossRay k ⧸ (ℂ ∙ k).submoduleOf (acrossRay k)) + 1 = Module.finrank ℂ (LinearMap.ker φ) := (congrArg (_ + ·) h2).symm.trans h3
  have h5 : 1 + Module.finrank ℂ (LinearMap.ker φ) = D := h1
  omega

/-- **The pull is what light lacks of two swings.** -/
theorem pull_swings (D : ℝ) : pullOf D = 2 - (D - 2) ∧ (pullOf D = 0 ↔ D - 2 = 2) := by
  rw [pullOf]; exact ⟨by ring, by constructor <;> intro h <;> linarith⟩

open RH.GravityLaw.Linearised in
/-- **Gravity takes two swings, whatever the number of kinds of light**: each of `n` kinds is pulled by `2/n` (`pull_of_lights`), so together they lose two, as many as the graviton has; and `2n − 2` are left of the photons' `2n`. -/
theorem gravity_takes_two {k : Fin 4 → ℝ} (hk : IsNull k) {n : ℝ} (hn : 0 < n) :
    n * (2 / n) = Module.finrank ℂ (Graviton (toC k)) ∧ n * (Module.finrank ℂ (Photon (toC k)) - 2 / n) = 2 * n - 2 := by
  rw [finrank_graviton hk, finrank_photon hk]; push_cast
  constructor <;> field_simp

/-! ## The count -/

/-- **If `K` kinds share gravity's two swings alike**, each is pulled by `2/K`, the two sides stand as `2K − 1` to one, the crowded patch of the sky is one swing out of the `2K`, and `1/α` rests at `cK/2`. -/
theorem shared_two {K p D : ℝ} (hK : 1 / 2 < K) (h : K * p = 2) (hD : pullOf D = p) :
    p = 2 / K ∧ D / pullOf D = 2 * K - 1 ∧ patch (velocity D (pullOf D)) = 1 / (2 * K) ∧ ∀ c : ℝ, c / pullOf D = c * K / 2 := by
  have hK0 : 0 < K := by linarith
  have e : p = 2 / K := by rw [eq_div_iff hK0.ne', mul_comm]; exact h
  have hp : 0 < p := by rw [e]; positivity
  have hD2 : D = 4 - p := by rw [pullOf] at hD; linarith
  have hD0 : 0 < D := by rw [hD2, e, sub_pos, div_lt_iff₀ hK0]; linarith
  have hp' : 0 < pullOf D := by rw [hD]; exact hp
  refine ⟨e, (lights_relative hK0 (hD.trans e)).1, ?_, fun c => by rw [hD, e]; field_simp⟩
  rw [(rays_two_sides hD0 hp').2.2.1, hD, show D + p = 4 by rw [hD2]; ring, e]; field_simp; norm_num

/-- **On the tree's fixed ray everything massless is eight times light**: with two swings for each vector, each Weyl spinor and each four-derivative scalar there are `8 n₁` kinds, as many bosons as fermions; for twelve kinds of light, `96`. -/
theorem rays_on_ray {n1 nh n0 n0' : ℚ} (h1 : n0 - 2 * nh + 2 * n1 + 2 * n0' = 0) (h2 : 3 / 2 * n0 + 9 / 2 * nh + 18 * n1 - 12 * n0' = 0) (h3 : -(1 / 2) * n0 - 11 / 4 * nh - 31 * n1 + 14 * n0' = 0) :
    n1 + nh + n0' + n0 / 2 = 8 * n1 ∧ n1 + n0' + n0 / 2 = nh ∧ (n1 = 12 → n1 + nh + n0' + n0 / 2 = 96) := by
  obtain ⟨a, b, c⟩ := (RH.HartnollTurok.btv_fixed_ray n1 nh n0 n0').1 ⟨h1, h2, h3⟩
  refine ⟨by rw [a, b, c]; ring, by rw [a, b, c]; ring, fun h => by rw [a, b, c, h]; norm_num⟩

/-- **How strongly light must feel gravity for a count**: gravity's strength on the ray is `4π/n₁` (`newton_of_lights`), so `K` kinds share its two swings exactly for `κ = n₁/(2πK)`. For light alone that is the published `1/2π`; for all that is massless it is `1/16π`. -/
theorem kappa_of_count {n K κ : ℝ} (hn : 0 < n) (hK : 0 < K) : (K * (κ * (4 * π / n)) = 2 ↔ κ = n / (2 * π * K)) ∧ n / (2 * π * n) = 1 / (2 * π) ∧ n / (2 * π * (8 * n)) = 1 / (16 * π) := by
  have := pi_pos.ne'
  refine ⟨?_, by field_simp, by field_simp; norm_num⟩
  rw [eq_div_iff (by positivity)]
  constructor
  · intro h; field_simp at h; linarith
  · intro h; field_simp; linarith

/-- **More light brings more matter**: `N` times the fields are on the fixed ray when the fields are, and if the seas' rate grows with them the strength `c n/2` grows as `N²`. -/
theorem more_light_more_matter {n1 nh n0 n0' : ℚ} (h : nh = 4 * n1 ∧ n0' = 3 * n1 ∧ n0 = 0) (N : ℚ) (c n M : ℝ) :
    (N * nh = 4 * (N * n1) ∧ N * n0' = 3 * (N * n1) ∧ N * n0 = 0) ∧ M * c * (M * n) / 2 = M ^ 2 * (c * n / 2) := by
  obtain ⟨a, b, d⟩ := h
  exact ⟨⟨by rw [a]; ring, by rw [b]; ring, by rw [d]; ring⟩, by ring⟩

end RH.SpinSlip

end
