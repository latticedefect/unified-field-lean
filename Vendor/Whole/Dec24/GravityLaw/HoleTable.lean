import Vendor.Whole.Dec24.GravityLaw.KerrVelocity
import Vendor.Whole.Dec24.GravityLaw.Root.Wave
import Vendor.Whole.Nov22.HeckeTouch.HawkingRungs
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-!
# The hole on the table: where the shape of the rotating hole goes

The shape of the hole's symmetry torus at `(τ, Z)` is a point `z = Q + i e^(−P)` of the half-plane (`gowdyPt` of `Root/Wave.lean`, with
the fields `kerrP`, `kerrQ` of `KerrInterior.lean`). The table of the billiard is `tile`, and its copies are the sets `g⁻¹(tile)`, `g`
in the reflection group `W`, the maps of `ℍ` induced by `GL₂(ℤ)` (`BilliardBound/ReflectionGroup.lean`). Throughout `0 < M`, `0 < k`,
`k² = M² − a²`, `|Z₀| < k`, and the path is `τ ↦ (τ, Z₀)`.

* `holeShape`, `holeShape_re`, `holeShape_im_eq`: the real part is `Q`, the imaginary part `e^(−τ)/g_φφ`. **`holeShape_eq_torus`**: on the
  wedge it is `torusX + i torusY` of `KerrTorus.lean`. `holeShape_normSq`: `|z|² = g_tt/g_φφ`.
* **The end.** `holeShape_re_tendsto`: `Re z → −Ω₊`. `holeShape_im_tendsto`, `holeShape_im_scaled`: `Im z → 0`, and
  `e^τ Im z → 1/g_φφ(r₊, Z₀/k)`. `holeShape_re_rate`: `e^(2τ)(Re z + Ω₊)` has a finite limit. **`holeShape_slope_tendsto`**,
  **`holeShape_dist_vertical`**: `(Re z + Ω₊)/Im z → 0`, and the hyperbolic distance to the point of the vertical geodesic at `−Ω₊` of the same
  height tends to `0`.
* **The speed.** `holeSpeed_eq`: `√(P_τ² + e^(2P) Q_τ²)` is the hyperbolic speed of the path; **`holeSpeed_tendsto`**: it tends to `1`.
* **The half circle.** `holeShape_normSq_tendsto`, **`holeShape_infDist_circle`**: for `a > 0`, `|z|²/Ω₊² → 1`, and the hyperbolic distance
  from the shape to the half circle `|z| = Ω₊` tends to `0`.
* **The copies.** **`one_copy_locally`**: if `g` puts the shape at `r₀` in the table, it does so on a rectangle of the wedge with `r₀` inside.
  `badSet_closed_in_wedge`: the points of the wedge whose shape is in no copy form a closed subset of the wedge.
  `volume_noCopy`: the points of `ℍ` in no copy are a null set (`isFundamentalDomain_tile`). **`volume_badSet`**: for `a ≠ 0` the points of
  the wedge whose shape is in no copy are a null set too, and `exists_copy_of_open`: they contain no open part of the wedge.
  **`badSet_schwarzschild`**: for `a = 0` they are the whole wedge, the shape stays on the wall `Re z = 0`.
* **`leaves_every_copy`**: if `Ω₊` is irrational, for every `g` the path is outside the copy `g⁻¹(tile)` from some time on.
* **The rung of a prime**, `M = (p + 1)/4`, `a = √p/2`. `rung_k`, `rung_omp`: `k = (p − 1)/4` and `Ω₊ = 2/(√p (p + 1))`.
  **`rung_omp_irrational`**: it is irrational. **`rung_hyperbolic`**: from Pell's equation `x² − 4p(p + 1)² y² = 1`, an integer matrix of
  determinant `1` and trace greater than `2` that fixes `−Ω₊` and `Ω₊`; its image under `rho` maps the half circle to itself and moves each of
  its points by `2 arcosh(trace/2)`.
* **`rung_closed_path`**: the hole of a prime tends to that half circle, which a `g ≠ 1` of `W` translates along itself: on the table it
  is a closed geodesic. `rung_leaves_every_copy`: its path leaves every copy of the table for good.

What is not here: which copies the path passes through and in what order, that is the sequence of its bounces; the primitive element of
`W` along the half circle, and so the length of the closed geodesic counted once; the path when `Ω₊` is rational, which ends in a cusp;
the inner wedge of `KerrMirror.lean`. The rectangles of `one_copy_locally` are local in `Z`, and `ClassicalLimit` of `Root/Wave.lean` asks for
fields periodic in space whose points lie in one copy at every point of the circle; the hole's fields are not put in that form.

On the proof path: it says on which part of the hole the hypothesis "the points stay in one copy of the table" of `ClassicalLimit` can hold,
and that at the horizon it fails for every fixed copy when `Ω₊` is irrational.
-/

set_option autoImplicit false

-- as in `KerrInterior.lean`: with these two global instances `simp` cannot decide an equation of indices.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.HoleTable

open Real Filter Set UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Gowdy
  RH.GravityLaw.KerrInterior RH.GravityLaw.KerrVelocity RH.GravityLaw.Root
open RH.KerrComplexTime (omp rp)
open scoped Topology MatrixGroups

variable {M a k Z₀ : ℝ} {q : Coord 2}

/-! ## 1. The shape -/

/-- **The shape of the hole** at `(τ, Z)`: the point of the half-plane of its symmetry torus. -/
def holeShape (M a k : ℝ) (r : Coord 2) : ℍ := gowdyPt (kerrP M a k) (kerrQ M a k) r

theorem holeShape_re (M a k : ℝ) (r : Coord 2) : (holeShape M a k r).re = kerrQ M a k r := rfl

theorem holeShape_im (M a k : ℝ) (r : Coord 2) : (holeShape M a k r).im = exp (-kerrP M a k r) := rfl

/-- The imaginary part of the shape is `e^(−τ)/g_φφ`. -/
theorem holeShape_im_eq (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hq : q ∈ wedge k) :
    (holeShape M a k q).im = exp (-q 0) / gff M a (rK M k q) (cK k q) := by
  rw [holeShape_im, kerrP, neg_add, exp_add, exp_neg (log _), exp_log (gff_pos a hM hk hq)]
  ring

open RH.GravityLaw.KerrTorus in
theorem torusY_pos_wedge (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ wedge k) :
    0 < torusY M a (rK M k q) (thK k q) := by
  obtain ⟨-, -, hsu, -, hst, -, -⟩ := trig hk hq
  refine torusY_pos ?_ hst (sig_pos a hM hk hq) (bigA_pos a hM hk hq)
  have h := hDelta hkM q
  have h2 : 0 < k ^ 2 * sin (uK k q) ^ 2 := by positivity
  show rK M k q ^ 2 - 2 * M * rK M k q + a ^ 2 < 0
  linarith

open RH.GravityLaw.KerrTorus in
/-- **On the wedge the shape is that of the symmetry torus**: `torusX + i torusY` of `KerrTorus.lean`. -/
theorem holeShape_eq_torus (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ wedge k) :
    (holeShape M a k q : ℂ) = ⟨torusX M a (rK M k q) (thK k q), torusY M a (rK M k q) (thK k q)⟩ := by
  apply Complex.ext
  · exact kerrQ_eq_torusX a hM hk hq
  · show exp (-kerrP M a k q) = _
    rw [kerrP_eq_torusY a hM hk hkM hq, neg_neg, exp_log (torusY_pos_wedge a hM hk hkM hq)]

/-- `|z|² = g_tt/g_φφ`: with `Re z = g_tφ/g_φφ`, the shape is the quadratic form of the Killing block. -/
theorem holeShape_normSq (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hq : q ∈ wedge k) :
    Complex.normSq (holeShape M a k q) = gtt M a (rK M k q) (cK k q) / gff M a (rK M k q) (cK k q) := by
  have hF := (gff_pos a hM hk hq).ne'
  have hdet := killing_det a hM hk hkM hq
  have hi := holeShape_im_eq a hM hk hq
  have e : Complex.normSq (holeShape M a k q) = (holeShape M a k q).re ^ 2 + (holeShape M a k q).im ^ 2 := by
    rw [Complex.normSq_apply]; simp only [coe_re, coe_im]; ring
  rw [e, hi, holeShape_re, kerrQ]
  field_simp
  linarith

/-! ## 2. The end of the path -/

theorem eventually_wedge_path (hZ : |Z₀| < k) : ∀ᶠ t in atTop, pt t Z₀ ∈ wedge k :=
  (tendsto_center Z₀).eventually (eventually_wedge hZ)

/-- The real part of the shape tends to `−Ω₊`. -/
theorem holeShape_re_tendsto (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) :
    Tendsto (fun t => (holeShape M a k (pt t Z₀)).re) atTop (𝓝 (-omp M a)) := kerrQ_tendsto hM hk hkM hZ

theorem gff_end_pos (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hZ : |Z₀| < k) : 0 < gff M a (M + k) (Z₀ / k) :=
  gff_pos' a hM (by linarith) (ratio_lt hk hZ)

/-- `e^τ Im z → 1/g_φφ(r₊, Z₀/k)`. -/
theorem holeShape_im_scaled (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hZ : |Z₀| < k) :
    Tendsto (fun t => exp t * (holeShape M a k (pt t Z₀)).im) atTop (𝓝 (1 / gff M a (M + k) (Z₀ / k))) := by
  have h := (Real.continuous_exp.tendsto _).comp (kerrP_sub_tendsto a hM hk hZ).neg
  rw [exp_neg, exp_log (gff_end_pos a hM hk hZ), ← one_div] at h
  refine h.congr fun t => ?_
  simp only [Function.comp, holeShape_im]
  rw [← exp_add]
  congr 1
  ring

/-- The imaginary part of the shape tends to `0`. -/
theorem holeShape_im_tendsto (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hZ : |Z₀| < k) :
    Tendsto (fun t => (holeShape M a k (pt t Z₀)).im) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.mul (holeShape_im_scaled a hM hk hZ)
  rw [zero_mul] at h
  refine h.congr fun t => ?_
  rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]

/-- `e^(2τ) (Re z + Ω₊)` has a limit, the derivative of `qS` in `e^(−2τ)` at the horizon. -/
theorem holeShape_re_rate (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) :
    Tendsto (fun t => exp (2 * t) * ((holeShape M a k (pt t Z₀)).re + omp M a)) atTop
      (𝓝 (deriv (fun s => qS M a k (pt s Z₀)) 0)) := by
  have hc : ContDiff ℝ 1 fun s : ℝ => pt s Z₀ := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact contDiff_id
    · exact contDiff_const
  have hd : DifferentiableAt ℝ (fun s => qS M a k (pt s Z₀)) 0 :=
    (ContDiffAt.comp (g := qS M a k) (f := fun s : ℝ => pt s Z₀) (0 : ℝ) (contDiffAt_qS a hM hk hZ (m := 1))
      hc.contDiffAt).differentiableAt one_ne_zero
  have hs : Tendsto (fun t : ℝ => exp (-2 * t)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => (exp_pos _).ne'⟩
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.pow 2
    rw [zero_pow two_ne_zero] at h
    refine h.congr fun t => ?_
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  refine ((hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt).comp hs).congr' ((eventually_wedge_path hZ).mono fun t ht => ?_)
  have e : kerrQ M a k (pt t Z₀) = qS M a k (pt (exp (-2 * t)) Z₀) := kerrQ_eq_smooth M a hk ht
  simp only [Function.comp, slope_def_field, sub_zero, holeShape_re]
  rw [e, qS_zero hM hk hkM hZ, sub_neg_eq_add, div_eq_mul_inv, ← exp_neg, mul_comm]
  congr 2
  ring

/-- **The path is asymptotic to the vertical geodesic at `−Ω₊`**: `(Re z + Ω₊)/Im z → 0`. -/
theorem holeShape_slope_tendsto (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) :
    Tendsto (fun t => ((holeShape M a k (pt t Z₀)).re + omp M a) / (holeShape M a k (pt t Z₀)).im) atTop (𝓝 0) := by
  have hg := gff_end_pos a hM hk hZ
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.mul (holeShape_re_rate hM hk hkM hZ)).div
    (holeShape_im_scaled a hM hk hZ) (one_div_pos.2 hg).ne'
  rw [zero_mul, zero_div] at h
  refine h.congr fun t => ?_
  have hy := (holeShape M a k (pt t Z₀)).im_pos.ne'
  have e : exp (-t) * (exp (2 * t) * ((holeShape M a k (pt t Z₀)).re + omp M a)) =
      exp t * ((holeShape M a k (pt t Z₀)).re + omp M a) := by
    rw [← mul_assoc, ← exp_add]
    congr 2
    ring
  simp only [Pi.div_apply]
  rw [e, mul_div_mul_left _ _ (exp_pos t).ne']

/-- If `cosh` of a distance tends to `1`, the distance tends to `0`. -/
theorem tendsto_dist_of_cosh {ι : Type*} {l : Filter ι} {f g : ι → ℍ}
    (h : Tendsto (fun i => cosh (dist (f i) (g i))) l (𝓝 1)) : Tendsto (fun i => dist (f i) (g i)) l (𝓝 0) := by
  have h2 : Tendsto (fun i => √(2 * (cosh (dist (f i) (g i)) - 1))) l (𝓝 0) := by
    have := (((h.sub_const 1).const_mul 2)).sqrt
    simpa using this
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h2
  refine Real.le_sqrt_of_sq_le ?_
  have hs : dist (f i) (g i) / 2 ≤ sinh (dist (f i) (g i) / 2) := self_le_sinh_iff.2 (by positivity)
  have hc : cosh (dist (f i) (g i)) = 1 + 2 * sinh (dist (f i) (g i) / 2) ^ 2 := by
    have := cosh_two_mul (dist (f i) (g i) / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), cosh_sq'] at this
    linarith
  have h0 : 0 ≤ dist (f i) (g i) / 2 := by positivity
  nlinarith

/-- The point of the vertical geodesic at `x` at the height of `z`. -/
def foot (x : ℝ) (z : ℍ) : ℍ := ⟨⟨x, z.im⟩, z.im_pos⟩

theorem foot_re (x : ℝ) (z : ℍ) : (foot x z).re = x := rfl

theorem foot_im (x : ℝ) (z : ℍ) : (foot x z).im = z.im := rfl

/-- **The hyperbolic distance from the shape to the vertical geodesic at `−Ω₊` tends to `0`.** -/
theorem holeShape_dist_vertical (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) :
    Tendsto (fun t => dist (holeShape M a k (pt t Z₀)) (foot (-omp M a) (holeShape M a k (pt t Z₀)))) atTop (𝓝 0) := by
  apply tendsto_dist_of_cosh
  have h := (((holeShape_slope_tendsto hM hk hkM hZ).pow 2).div_const 2).const_add 1
  rw [zero_pow two_ne_zero, zero_div, add_zero] at h
  refine h.congr fun t => ?_
  have hy := (holeShape M a k (pt t Z₀)).im_pos.ne'
  rw [cosh_dist', foot_re, foot_im]
  field_simp
  ring

/-! ## 3. The speed -/

/-- The hyperbolic speed of the path `τ ↦ holeShape (τ, Z)`. -/
def holeSpeed (M a k : ℝ) (r : Coord 2) : ℝ :=
  √(coordPartial 0 (kerrP M a k) r ^ 2 + exp (2 * kerrP M a k r) * coordPartial 0 (kerrQ M a k) r ^ 2)

theorem hasDerivAt_path {F : Coord 2 → ℝ} {t x : ℝ} (hF : DifferentiableAt ℝ F (pt t x)) :
    HasDerivAt (fun s => F (pt s x)) (coordPartial 0 F (pt t x)) t := by
  have h1 : HasDerivAt (fun s : ℝ => pt s x) (Pi.single (0 : Fin 2) (1 : ℝ)) t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · simpa using! hasDerivAt_id t
    · simpa using! hasDerivAt_const t x
  exact hF.hasFDerivAt.comp_hasDerivAt t h1

/-- It is the Euclidean speed of the point divided by its height. -/
theorem holeSpeed_eq (a : ℝ) (hM : 0 < M) (hk : 0 < k) {t x : ℝ} (hq : pt t x ∈ wedge k) :
    holeSpeed M a k (pt t x) = √(deriv (fun s => (holeShape M a k (pt s x)).re) t ^ 2 +
      deriv (fun s => (holeShape M a k (pt s x)).im) t ^ 2) / (holeShape M a k (pt t x)).im := by
  have h1 := hasDerivAt_path ((contDiffAt_kerrQ a hM hk hq (m := 1)).differentiableAt one_ne_zero)
  have h2 := (hasDerivAt_path ((contDiffAt_kerrP a hM hk hq (m := 1)).differentiableAt one_ne_zero)).neg.exp
  have e1 : deriv (fun s => (holeShape M a k (pt s x)).re) t = coordPartial 0 (kerrQ M a k) (pt t x) := h1.deriv
  have e2 : deriv (fun s => (holeShape M a k (pt s x)).im) t =
      exp (-kerrP M a k (pt t x)) * -coordPartial 0 (kerrP M a k) (pt t x) := h2.deriv
  have hE : exp (kerrP M a k (pt t x)) * exp (-kerrP M a k (pt t x)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [e1, e2, holeShape_im, holeSpeed, eq_div_iff (exp_pos _).ne']
  have hs : exp (-kerrP M a k (pt t x)) = √(exp (-kerrP M a k (pt t x)) ^ 2) := (Real.sqrt_sq (exp_pos _).le).symm
  conv_lhs => rw [hs]
  rw [← Real.sqrt_mul (by positivity), two_mul, exp_add]
  congr 1
  linear_combination (coordPartial 0 (kerrQ M a k) (pt t x)) ^ 2 *
    (exp (kerrP M a k (pt t x)) * exp (-kerrP M a k (pt t x)) + 1) * hE

/-- **The hyperbolic speed of the hole's path tends to `1`.** -/
theorem holeSpeed_tendsto (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) :
    Tendsto (fun t => holeSpeed M a k (pt t Z₀)) atTop (𝓝 1) := by
  have h := (((kerr_freeLimit hM hk hkM hZ).velP.pow 2).add ((kerr_freeLimit hM hk hkM hZ).velQ.pow 2)).sqrt
  simp only [one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_one] at h
  refine (h.comp (tendsto_center Z₀)).congr fun t => ?_
  simp only [Function.comp, holeSpeed]
  rw [two_mul, exp_add]
  congr 1
  ring

/-! ## 4. The half circle -/

/-- The half circle `|z| = Ω₊` of `ℍ`, the geodesic with ends `−Ω₊` and `Ω₊`. -/
def horizonCircle (M a : ℝ) : Set ℍ := {z | Complex.normSq z = omp M a ^ 2}

theorem normSq_eq (z : ℍ) : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.normSq_apply]; simp only [coe_re, coe_im]; ring

theorem omp_pos (ha : 0 < a) : 0 < omp M a := by unfold omp; positivity

/-- `|z|²/Ω₊² → 1` along the path. -/
theorem holeShape_normSq_tendsto (ha : 0 < a) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) :
    Tendsto (fun t => Complex.normSq (holeShape M a k (pt t Z₀)) / omp M a ^ 2) atTop (𝓝 1) := by
  have h := (((holeShape_re_tendsto hM hk hkM hZ).pow 2).add ((holeShape_im_tendsto a hM hk hZ).pow 2)).div_const
    (omp M a ^ 2)
  rw [neg_sq, zero_pow two_ne_zero, add_zero, div_self (pow_pos (omp_pos ha) 2).ne'] at h
  exact h.congr fun t => by rw [normSq_eq]

/-- A point of the half circle of radius `w` near the end `−w`, at about the height `y`. -/
def arcPt (w y : ℝ) (hw : 0 < w) (hy : 0 < y) : ℍ :=
  ⟨⟨-w * (1 - (y / (2 * w)) ^ 2) / (1 + (y / (2 * w)) ^ 2), y / (1 + (y / (2 * w)) ^ 2)⟩, by
    show 0 < y / (1 + (y / (2 * w)) ^ 2); positivity⟩

theorem arcPt_re {w y : ℝ} (hw : 0 < w) (hy : 0 < y) :
    (arcPt w y hw hy).re = -w * (1 - (y / (2 * w)) ^ 2) / (1 + (y / (2 * w)) ^ 2) := rfl

theorem arcPt_im {w y : ℝ} (hw : 0 < w) (hy : 0 < y) : (arcPt w y hw hy).im = y / (1 + (y / (2 * w)) ^ 2) := rfl

theorem arcPt_normSq {w y : ℝ} (hw : 0 < w) (hy : 0 < y) : Complex.normSq (arcPt w y hw hy) = w ^ 2 := by
  rw [normSq_eq, arcPt_re, arcPt_im]
  have h : (1 + (y / (2 * w)) ^ 2) ≠ 0 := by positivity
  obtain ⟨s, hs⟩ : ∃ s, y / (2 * w) = s := ⟨_, rfl⟩
  have hy' : y = s * (2 * w) := by rw [← hs]; field_simp
  rw [hs] at h ⊢
  rw [hy']
  field_simp
  ring

theorem cosh_dist_arcPt {w : ℝ} (hw : 0 < w) (z : ℍ) :
    cosh (dist z (arcPt w z.im hw z.im_pos)) =
      ((z.re + w) / z.im - z.im / (2 * w) / (1 + (z.im / (2 * w)) ^ 2)) ^ 2 * (1 + (z.im / (2 * w)) ^ 2) / 2 +
        ((1 + (z.im / (2 * w)) ^ 2) + 1 / (1 + (z.im / (2 * w)) ^ 2)) / 2 := by
  have hy := z.im_pos
  rw [cosh_dist', arcPt_re, arcPt_im]
  have h : (1 + (z.im / (2 * w)) ^ 2) ≠ 0 := by positivity
  obtain ⟨s, hs⟩ : ∃ s, z.im / (2 * w) = s := ⟨_, rfl⟩
  have hy' : z.im = s * (2 * w) := by rw [← hs]; field_simp
  have hs0 : s ≠ 0 := by rw [← hs]; positivity
  rw [hs] at h ⊢
  rw [hy']
  field_simp
  ring

/-- **The shape of the hole tends to the half circle `|z| = Ω₊`** in the hyperbolic distance. -/
theorem holeShape_dist_arcPt (ha : 0 < a) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) :
    Tendsto (fun t => dist (holeShape M a k (pt t Z₀))
      (arcPt (omp M a) (holeShape M a k (pt t Z₀)).im (omp_pos ha) (holeShape M a k (pt t Z₀)).im_pos)) atTop (𝓝 0) := by
  apply tendsto_dist_of_cosh
  have hs := (holeShape_im_tendsto a hM hk hZ).div_const (2 * omp M a)
  rw [zero_div] at hs
  have h1 : Tendsto (fun t => 1 + ((holeShape M a k (pt t Z₀)).im / (2 * omp M a)) ^ 2) atTop (𝓝 1) := by
    simpa using (hs.pow 2).const_add 1
  have h := ((((holeShape_slope_tendsto hM hk hkM hZ).sub (hs.div h1 one_ne_zero)).pow 2).mul h1).div_const 2 |>.add
    ((h1.add ((tendsto_const_nhds (x := (1 : ℝ))).div h1 one_ne_zero)).div_const 2)
  norm_num at h
  refine h.congr fun t => ?_
  rw [cosh_dist_arcPt]
  simp

/-- The same with the distance to the set. -/
theorem holeShape_infDist_circle (ha : 0 < a) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k) :
    Tendsto (fun t => Metric.infDist (holeShape M a k (pt t Z₀)) (horizonCircle M a)) atTop (𝓝 0) :=
  squeeze_zero (fun _ => Metric.infDist_nonneg) (fun _ => Metric.infDist_le_dist_of_mem (arcPt_normSq _ _))
    (holeShape_dist_arcPt ha hM hk hkM hZ)

/-! ## 5. The copies of the table -/

theorem continuousAt_holeShape (a : ℝ) (hM : 0 < M) (hk : 0 < k) (hq : q ∈ wedge k) : ContinuousAt (holeShape M a k) q := by
  rw [isEmbedding_coe.continuousAt_iff]
  have h1 := (contDiffAt_kerrQ a hM hk hq (m := 0)).continuousAt
  have h2 := (contDiffAt_kerrP a hM hk hq (m := 0)).continuousAt.neg.rexp
  have h : ContinuousAt (fun r => ((kerrQ M a k r : ℝ) : ℂ) + ((exp (-kerrP M a k r) : ℝ) : ℂ) * Complex.I) q :=
    (Complex.continuous_ofReal.continuousAt.comp h1).add
      ((Complex.continuous_ofReal.continuousAt.comp h2).mul continuousAt_const)
  refine h.congr (Eventually.of_forall fun r => ?_)
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    show _ = kerrQ M a k r
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    show _ = exp (-kerrP M a k r)
    ring

/-- The points of the wedge whose shape a given `g` puts in the table form an open set. -/
theorem isOpen_copy (a : ℝ) (hM : 0 < M) (hk : 0 < k) (g : W) : IsOpen {r | r ∈ wedge k ∧ g • holeShape M a k r ∈ tile} := by
  rw [isOpen_iff_mem_nhds]
  rintro r ⟨hr, hg⟩
  have hc : ContinuousAt (fun r => g • holeShape M a k r) r := (continuousAt_holeShape a hM hk hr).const_smul g
  exact inter_mem ((isOpen_wedge k).mem_nhds hr) (hc.preimage_mem_nhds (isOpen_tile.mem_nhds hg))

/-- **The hole is locally in one copy of the table**: if the shape at `r₀` lies in the copy `g⁻¹(tile)`, so does the shape at every
point of a rectangle of the wedge with `r₀` inside. -/
theorem one_copy_locally (a : ℝ) (hM : 0 < M) (hk : 0 < k) {r₀ : Coord 2} (hr : r₀ ∈ wedge k) {g : W}
    (hg : g • holeShape M a k r₀ ∈ tile) :
    ∃ τ₀ τ₁ x₀ x₁ : ℝ, r₀ 0 ∈ Ioo τ₀ τ₁ ∧ r₀ 1 ∈ Ioo x₀ x₁ ∧ ∀ τ ∈ Icc τ₀ τ₁, ∀ x ∈ Icc x₀ x₁,
      pt τ x ∈ wedge k ∧ g • gowdyPt (kerrP M a k) (kerrQ M a k) (pt τ x) ∈ tile := by
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((isOpen_copy a hM hk g).mem_nhds ⟨hr, hg⟩)
  refine ⟨r₀ 0 - ε, r₀ 0 + ε, r₀ 1 - ε, r₀ 1 + ε, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  intro τ hτ x hx
  refine hb ((dist_pi_le_iff hε.le).2 fun i => ?_)
  fin_cases i
  · exact abs_le.2 ⟨by simpa using by linarith [hτ.1], by simpa using by linarith [hτ.2]⟩
  · exact abs_le.2 ⟨by simpa using by linarith [hx.1], by simpa using by linarith [hx.2]⟩

/-- The points of the half-plane in no copy of the table. -/
def noCopy : Set ℍ := {z | ∀ g : W, g • z ∉ tile}

theorem isClosed_noCopy : IsClosed noCopy := by
  have : noCopy = ⋂ g : W, (fun z => g • z) ⁻¹' tileᶜ := by ext z; simp [noCopy]
  rw [this]
  exact isClosed_iInter fun g => isOpen_tile.isClosed_compl.preimage (continuous_const_smul g)

/-- They are a null set of the half-plane: `isFundamentalDomain_tile`. -/
theorem volume_noCopy : MeasureTheory.volume noCopy = 0 := by
  have h := isFundamentalDomain_tile.ae_covers
  rw [MeasureTheory.ae_iff] at h
  convert h using 2
  ext z
  simp [noCopy]

/-- The points of the wedge at which the shape of the hole is in no copy of the table. -/
def badSet (M a k : ℝ) : Set (Coord 2) := {r | r ∈ wedge k ∧ holeShape M a k r ∈ noCopy}

/-- **`badSet` is closed in the wedge.** -/
theorem badSet_closed_in_wedge (a : ℝ) (hM : 0 < M) (hk : 0 < k) : ∃ C : Set (Coord 2), IsClosed C ∧ badSet M a k = wedge k ∩ C := by
  refine ⟨(⋃ g : W, {r | r ∈ wedge k ∧ g • holeShape M a k r ∈ tile})ᶜ,
    (isOpen_iUnion fun g => isOpen_copy a hM hk g).isClosed_compl, ?_⟩
  ext r
  simp only [badSet, noCopy, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_iUnion, not_exists, not_and]
  exact ⟨fun h => ⟨h.1, fun g _ => h.2 g⟩, fun h => ⟨h.1, fun g => h.2 g h.1⟩⟩

/-! ### The action in real coordinates -/

/-- The real coordinates of `s z`, `s` in `SL₂(ℤ)`, times `|Cz + D|²`. -/
theorem moeb (s : SL(2, ℤ)) (z : ℍ) :
    0 < ((s 1 0 : ℝ) * z.re + s 1 1) ^ 2 + ((s 1 0 : ℝ) * z.im) ^ 2 ∧
      (s • z).im * (((s 1 0 : ℝ) * z.re + s 1 1) ^ 2 + ((s 1 0 : ℝ) * z.im) ^ 2) = z.im ∧
      (s • z).re * (((s 1 0 : ℝ) * z.re + s 1 1) ^ 2 + ((s 1 0 : ℝ) * z.im) ^ 2) =
        ((s 0 0 : ℝ) * z.re + s 0 1) * ((s 1 0 : ℝ) * z.re + s 1 1) + (s 0 0 : ℝ) * s 1 0 * z.im ^ 2 ∧
      Complex.normSq (s • z : ℍ) * (((s 1 0 : ℝ) * z.re + s 1 1) ^ 2 + ((s 1 0 : ℝ) * z.im) ^ 2) =
        ((s 0 0 : ℝ) * z.re + s 0 1) ^ 2 + ((s 0 0 : ℝ) * z.im) ^ 2 := by
  have hdet : (s 0 0 : ℝ) * s 1 1 - s 0 1 * s 1 0 = 1 := by
    have h := s.2
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  have hy := z.im_pos
  have hq : 0 < ((s 1 0 : ℝ) * z.re + s 1 1) ^ 2 + ((s 1 0 : ℝ) * z.im) ^ 2 := by
    by_cases hc : (s 1 0 : ℝ) = 0
    · rw [hc] at hdet ⊢
      have : (s 1 1 : ℝ) ≠ 0 := by rintro h; rw [h] at hdet; norm_num at hdet
      have := sq_pos_of_ne_zero this
      simpa using this
    · positivity
  have hcoe := coe_specialLinearGroup_apply s z
  have hne : ((s 1 0 : ℝ) : ℂ) * z + ((s 1 1 : ℝ) : ℂ) ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    have e1 : (s 1 0 : ℝ) * z.re + s 1 1 = 0 := by simpa using h1
    have e2 : (s 1 0 : ℝ) * z.im = 0 := by simpa using h2
    rw [e1, e2] at hq
    norm_num at hq
  have key : ((s • z : ℍ) : ℂ) * (((s 1 0 : ℝ) : ℂ) * z + ((s 1 1 : ℝ) : ℂ)) = ((s 0 0 : ℝ) : ℂ) * z + ((s 0 1 : ℝ) : ℂ) := by
    rw [hcoe]
    exact div_mul_cancel₀ _ hne
  have h1 := congrArg Complex.re key
  have h2 := congrArg Complex.im key
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, coe_re,
    coe_im] at h1 h2
  refine ⟨hq, ?_, ?_, ?_⟩
  · linear_combination ((s 1 0 : ℝ) * z.re + s 1 1) * h2 - (s 1 0 : ℝ) * z.im * h1 + z.im * hdet
  · linear_combination ((s 1 0 : ℝ) * z.re + s 1 1) * h1 + (s 1 0 : ℝ) * z.im * h2
  · rw [normSq_eq]
    linear_combination ((s • z).re * ((s 1 0 : ℝ) * z.re + s 1 1) - (s • z).im * ((s 1 0 : ℝ) * z.im) +
        ((s 0 0 : ℝ) * z.re + s 0 1)) * h1 +
      ((s • z).re * ((s 1 0 : ℝ) * z.im) + (s • z).im * ((s 1 0 : ℝ) * z.re + s 1 1) + (s 0 0 : ℝ) * z.im) * h2

/-- A point in no copy of the table lies on a geodesic `α|z|² + β Re z + γ = 0` with integers `β² − 4αγ = 4`: a wall. -/
theorem form_of_noCopy {z : ℍ} (hz : z ∈ noCopy) : ∃ α β γ : ℤ, β ^ 2 - 4 * α * γ = 4 ∧
    (α : ℝ) * Complex.normSq z + β * z.re + γ = 0 := by
  obtain ⟨g, hg⟩ := exists_mem_closed z
  have hw : g • z ∈ wallSet := hg.resolve_left (hz g)
  obtain ⟨s, h⟩ := W_cases g
  have hs : (∃ e : ℤ, (s • z).re = e / 2) ∨ Complex.normSq (s • z : ℍ) = 1 := by
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h z] at hw <;> rcases hw with h1 | h1 | h1
    · exact Or.inl ⟨0, by rw [h1]; simp⟩
    · exact Or.inl ⟨1, by rw [h1]; simp⟩
    · exact Or.inr h1
    · rw [J_re] at h1
      exact Or.inl ⟨0, by push_cast; linarith⟩
    · rw [J_re] at h1
      exact Or.inl ⟨-1, by push_cast; linarith⟩
    · rw [J_normSq] at h1
      exact Or.inr h1
  have hdet : s 0 0 * s 1 1 - s 0 1 * s 1 0 = 1 := by
    have h := s.2
    rwa [Matrix.det_fin_two] at h
  obtain ⟨-, -, hre, hn⟩ := moeb s z
  rw [normSq_eq z]
  rcases hs with ⟨e, he⟩ | h1
  · refine ⟨2 * (s 0 0 * s 1 0) - e * s 1 0 ^ 2, 2 * (s 0 0 * s 1 1 + s 0 1 * s 1 0) - 2 * e * s 1 0 * s 1 1,
      2 * (s 0 1 * s 1 1) - e * s 1 1 ^ 2, ?_, ?_⟩
    · linear_combination 4 * (s 0 0 * s 1 1 - s 0 1 * s 1 0 + 1) * hdet
    · rw [he] at hre
      push_cast
      linear_combination -2 * hre
  · refine ⟨s 0 0 ^ 2 - s 1 0 ^ 2, 2 * (s 0 0 * s 0 1 - s 1 0 * s 1 1), s 0 1 ^ 2 - s 1 1 ^ 2, ?_, ?_⟩
    · linear_combination 4 * (s 0 0 * s 1 1 - s 0 1 * s 1 0 + 1) * hdet
    · rw [h1] at hn
      push_cast
      linear_combination -hn

/-- A point of the imaginary axis is in no copy of the table: the reflection in the axis fixes it. -/
theorem noCopy_of_re_zero {z : ℍ} (hz : z.re = 0) : z ∈ noCopy := by
  intro g hg
  obtain ⟨j, hj, hjz⟩ := exists_W_J
  have hfix : j • z = z := by
    rw [hjz]
    apply UpperHalfPlane.ext
    rw [coe_J_smul]
    apply Complex.ext <;> simp [hz]
  have h1 : (g * j * g⁻¹) • (g • z) = g • z := by rw [← mul_smul, inv_mul_cancel_right, mul_smul, hfix]
  have h2 : g * j * g⁻¹ = 1 := eq_one_of_mem_tile hg (by rw [h1]; exact hg)
  have h3 : j = 1 := by
    rw [mul_inv_eq_one] at h2
    exact mul_eq_left.1 h2
  rw [h3, chi_one] at hj
  norm_num at hj

/-- **The hole that does not rotate is never in a copy of the table**: for `a = 0` the shape stays on the wall `Re z = 0`. -/
theorem badSet_schwarzschild (M k : ℝ) : badSet M 0 k = wedge k := by
  refine Subset.antisymm (fun r hr => hr.1) fun r hr => ⟨hr, noCopy_of_re_zero ?_⟩
  simp [holeShape_re, kerrQ, gtf]

/-! ### For a rotating hole the walls are met on a null set -/

/-- The equation of a wall in the coordinates `(c, r) = (cos θ, r)`, a polynomial of degree at most `4` in `r`. -/
def wallPoly (M a α β γ c r : ℝ) : ℝ :=
  γ * (1 - c ^ 2) * r ^ 4 + (-α + γ * (1 - c ^ 2) * (a ^ 2 + a ^ 2 * c ^ 2)) * r ^ 2 +
    (2 * M * α - 2 * β * M * a * (1 - c ^ 2) + 2 * γ * M * a ^ 2 * (1 - c ^ 2) ^ 2) * r +
    (-α * a ^ 2 * c ^ 2 + γ * (1 - c ^ 2) * a ^ 4 * c ^ 2)

theorem wallPoly_eq (M a α β γ c r : ℝ) (hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0) :
    wallPoly M a α β γ c r = (α * gtt M a r c + β * gtf M a r c + γ * gff M a r c) * (r ^ 2 + a ^ 2 * c ^ 2) := by
  have h1 := div_mul_cancel₀ (2 * M * r) hS
  have h2 := div_mul_cancel₀ (-(a * (2 * M * r) * (1 - c ^ 2))) hS
  have h3 := div_mul_cancel₀ (a ^ 2 * (2 * M * r) * (1 - c ^ 2)) hS
  unfold wallPoly gtt gtf gff
  linear_combination -α * h1 - β * h2 - γ * (1 - c ^ 2) * h3

open Polynomial in
theorem finite_wall (hM : M ≠ 0) (ha : a ≠ 0) {α β γ c : ℝ} (hd : β ^ 2 - 4 * α * γ ≠ 0) (hc : 1 - c ^ 2 ≠ 0) :
    {r : ℝ | wallPoly M a α β γ c r = 0}.Finite := by
  let p : ℝ[X] := C (γ * (1 - c ^ 2)) * X ^ 4 + C (-α + γ * (1 - c ^ 2) * (a ^ 2 + a ^ 2 * c ^ 2)) * X ^ 2 +
    C (2 * M * α - 2 * β * M * a * (1 - c ^ 2) + 2 * γ * M * a ^ 2 * (1 - c ^ 2) ^ 2) * X +
    C (-α * a ^ 2 * c ^ 2 + γ * (1 - c ^ 2) * a ^ 4 * c ^ 2)
  have hp : p ≠ 0 := by
    intro h
    have h4 : p.coeff 4 = γ * (1 - c ^ 2) := by simp only [p, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
    have h2 : p.coeff 2 = -α + γ * (1 - c ^ 2) * (a ^ 2 + a ^ 2 * c ^ 2) := by
      simp only [p, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
    have h1 : p.coeff 1 = 2 * M * α - 2 * β * M * a * (1 - c ^ 2) + 2 * γ * M * a ^ 2 * (1 - c ^ 2) ^ 2 := by
      simp only [p, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]; norm_num
    rw [h, coeff_zero] at h4 h2 h1
    have hγ : γ = 0 := (mul_eq_zero.1 h4.symm).resolve_right hc
    have hα : α = 0 := by rw [hγ] at h2; linarith
    have hβ : β = 0 := by
      rw [hγ, hα] at h1
      have : β * (2 * M * a * (1 - c ^ 2)) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (by positivity)
    exact hd (by rw [hα, hβ]; ring)
  refine (p.roots.toFinset.finite_toSet).subset fun r hr => ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
  have e : p.eval r = wallPoly M a α β γ c r := by simp [p, wallPoly]
  rw [e]
  exact hr

open MeasureTheory in
theorem volume_wall (hM : M ≠ 0) (ha : a ≠ 0) {α β γ : ℝ} (hd : β ^ 2 - 4 * α * γ ≠ 0) :
    volume {x : Coord 2 | wallPoly M a α β γ (x 0) (x 1) = 0} = 0 := by
  have hcl : IsClosed {x : ℝ × ℝ | wallPoly M a α β γ x.1 x.2 = 0} := by
    refine isClosed_eq ?_ continuous_const
    unfold wallPoly
    fun_prop
  have e : {x : Coord 2 | wallPoly M a α β γ (x 0) (x 1) = 0} =
      MeasurableEquiv.finTwoArrow ⁻¹' {x : ℝ × ℝ | wallPoly M a α β γ x.1 x.2 = 0} := rfl
  rw [e, (volume_preserving_finTwoArrow ℝ).measure_preimage hcl.measurableSet.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.measure_prod_null hcl.measurableSet]
  have h0 : ∀ᵐ c : ℝ, c ∉ ({1, -1} : Set ℝ) := measure_eq_zero_iff_ae_notMem.1 ((Set.toFinite ({1, -1} : Set ℝ)).measure_zero volume)
  filter_upwards [h0] with c hc
  refine (finite_wall hM ha hd ?_).measure_zero _
  intro h
  refine hc ?_
  have : (1 - c) * (1 + c) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · left; linarith
  · right; show c = -1; linarith

/-- The inverse of the area-time chart, `(cos θ, r) ↦ (τ, Z)`. -/
def unchart (M k : ℝ) (x : Coord 2) : Coord 2 :=
  pt (-log (√(k ^ 2 - (x 1 - M) ^ 2) * √(1 - x 0 ^ 2))) ((x 1 - M) * x 0)

theorem unchart_eq (M : ℝ) (hk : 0 < k) (hq : q ∈ wedge k) : unchart M k (pt (cK k q) (rK M k q)) = q := by
  obtain ⟨-, -, hsu, -, hst, hR, hZ⟩ := trig hk hq
  have e1 : k ^ 2 - (rK M k q - M) ^ 2 = (k * sin (uK k q)) ^ 2 := by
    unfold rK
    linear_combination -k ^ 2 * sin_sq_add_cos_sq (uK k q)
  unfold unchart
  rw [pt_zero, pt_one, e1, hV, Real.sqrt_sq (mul_pos hk hsu).le, Real.sqrt_sq hst.le, ← hR, log_exp, neg_neg]
  have e2 : (rK M k q - M) * cK k q = q 1 := by
    rw [hZ]
    unfold rK cK
    ring
  rw [e2, pt_eta]

/-- The image of the wedge in the coordinates `(cos θ, r)`. -/
def box (M k : ℝ) : Set (Coord 2) := {x | 0 < k ^ 2 - (x 1 - M) ^ 2 ∧ 0 < 1 - x 0 ^ 2}

theorem differentiableOn_unchart (M k : ℝ) : DifferentiableOn ℝ (unchart M k) (box M k) := by
  intro x hx
  obtain ⟨h1, h2⟩ := hx
  have d0 : DifferentiableAt ℝ (fun x : Coord 2 => x 0) x := differentiableAt_apply 0 x
  have d1 : DifferentiableAt ℝ (fun x : Coord 2 => x 1) x := differentiableAt_apply 1 x
  refine (differentiableAt_pi.2 fun i => ?_).differentiableWithinAt
  fin_cases i
  · show DifferentiableAt ℝ (fun x : Coord 2 => -log (√(k ^ 2 - (x 1 - M) ^ 2) * √(1 - x 0 ^ 2))) x
    refine (DifferentiableAt.log (f := fun x : Coord 2 => √(k ^ 2 - (x 1 - M) ^ 2) * √(1 - x 0 ^ 2)) ?_ (mul_pos (sqrt_pos.2 h1) (sqrt_pos.2 h2)).ne').neg
    exact (((differentiableAt_const _).sub ((d1.sub_const M).pow 2)).sqrt h1.ne').mul
      (((differentiableAt_const _).sub (d0.pow 2)).sqrt h2.ne')
  · exact (d1.sub_const M).mul d0

open MeasureTheory in
/-- **For a rotating hole the points of the wedge in no copy of the table are a null set.** -/
theorem volume_badSet (ha : a ≠ 0) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) :
    volume (badSet M a k) = 0 := by
  let S : Set (Coord 2) := ⋃ n : {n : ℤ × ℤ × ℤ // n.2.1 ^ 2 - 4 * n.1 * n.2.2 = 4},
    {x : Coord 2 | wallPoly M a n.1.1 n.1.2.1 n.1.2.2 (x 0) (x 1) = 0}
  have hS : volume S = 0 := by
    refine measure_iUnion_null fun n => volume_wall hM.ne' ha ?_
    have h : ((n.1.2.1 : ℝ)) ^ 2 - 4 * n.1.1 * n.1.2.2 = 4 := by exact_mod_cast n.2
    rw [h]
    norm_num
  have h0 : volume (unchart M k '' (S ∩ box M k)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((differentiableOn_unchart M k).mono inter_subset_right) (measure_mono_null inter_subset_left hS)
  refine measure_mono_null (fun q hq => ?_) h0
  obtain ⟨hw, hn⟩ := hq
  obtain ⟨α, β, γ, hd, hf⟩ := form_of_noCopy hn
  obtain ⟨-, -, hsu, -, hst, -, -⟩ := trig hk hw
  refine ⟨pt (cK k q) (rK M k q), ⟨mem_iUnion.2 ⟨⟨(α, β, γ), hd⟩, ?_⟩, ?_, ?_⟩, unchart_eq M hk hw⟩
  · show wallPoly M a α β γ (cK k q) (rK M k q) = 0
    have hF := (gff_pos a hM hk hw).ne'
    rw [holeShape_normSq a hM hk hkM hw, holeShape_re, kerrQ] at hf
    rw [wallPoly_eq _ _ _ _ _ _ _ (sig_pos a hM hk hw).ne']
    have : (α : ℝ) * gtt M a (rK M k q) (cK k q) + β * gtf M a (rK M k q) (cK k q) + γ * gff M a (rK M k q) (cK k q) = 0 := by
      field_simp at hf
      linarith
    rw [this, zero_mul]
  · show 0 < k ^ 2 - (rK M k q - M) ^ 2
    have e1 : k ^ 2 - (rK M k q - M) ^ 2 = (k * sin (uK k q)) ^ 2 := by
      unfold rK
      linear_combination -k ^ 2 * sin_sq_add_cos_sq (uK k q)
    rw [e1]
    positivity
  · show 0 < 1 - cK k q ^ 2
    rw [hV]
    positivity

open MeasureTheory in
/-- **A rotating hole is in one copy of the table near points of every open part of the wedge.** -/
theorem exists_copy_of_open (ha : a ≠ 0) (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) {U : Set (Coord 2)}
    (hU : IsOpen U) (hne : (U ∩ wedge k).Nonempty) : ∃ r ∈ U ∩ wedge k, ∃ g : W, g • holeShape M a k r ∈ tile := by
  by_contra h
  push Not at h
  have h1 : U ∩ wedge k ⊆ badSet M a k := fun r hr => ⟨hr.2, h r hr⟩
  exact ((hU.inter (isOpen_wedge k)).measure_pos volume hne).ne' (measure_mono_null h1 (volume_badSet ha hM hk hkM))

/-! ### The path leaves every copy -/

/-- **If `Ω₊` is irrational the path leaves every copy of the table for good.** -/
theorem leaves_every_copy (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (hZ : |Z₀| < k)
    (hirr : Irrational (omp M a)) (g : W) : ∀ᶠ t in atTop, g • holeShape M a k (pt t Z₀) ∉ tile := by
  obtain ⟨s, h⟩ := W_cases g
  have him : ∀ z : ℍ, (g • z).im = (s • z).im := fun z => by
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h]
    · rw [h, J_im]
  have hx := holeShape_re_tendsto hM hk hkM hZ
  have hy := holeShape_im_tendsto a hM hk hZ
  have hq := (((hx.const_mul (s 1 0 : ℝ)).add_const (s 1 1 : ℝ)).pow 2).add ((hy.const_mul (s 1 0 : ℝ)).pow 2)
  rw [mul_zero, zero_pow two_ne_zero, add_zero] at hq
  have hpos : 0 < ((s 1 0 : ℝ) * -omp M a + s 1 1) ^ 2 := by
    refine sq_pos_of_ne_zero fun h0 => ?_
    have hdet : s 0 0 * s 1 1 - s 0 1 * s 1 0 = 1 := by
      have h := s.2
      rwa [Matrix.det_fin_two] at h
    by_cases hc : s 1 0 = 0
    · rw [hc] at h0 hdet
      have : (s 1 1 : ℝ) = 0 := by simpa using h0
      have h1 : s 1 1 = 0 := by exact_mod_cast this
      rw [h1] at hdet
      norm_num at hdet
    · refine hirr ⟨(s 1 1 : ℚ) / s 1 0, ?_⟩
      have hc' : (s 1 0 : ℝ) ≠ 0 := by exact_mod_cast hc
      push_cast
      rw [div_eq_iff hc']
      linarith
  have hlt := (hy.sub (hq.div_const 2)).eventually (gt_mem_nhds (show 0 - ((s 1 0 : ℝ) * -omp M a + s 1 1) ^ 2 / 2 < 0 by linarith))
  refine hlt.mono fun t ht hmem => ?_
  obtain ⟨q0, h1, -, -⟩ := moeb s (holeShape M a k (pt t Z₀))
  have hn := hmem.2.2
  rw [normSq_eq] at hn
  have hi := (g • holeShape M a k (pt t Z₀)).im_pos
  have h2 : 1 / 2 < (s • holeShape M a k (pt t Z₀)).im := by
    rw [← him]
    nlinarith [hmem.1, hmem.2.1]
  nlinarith

/-! ## 6. The rung of a prime -/

/-- For the rung of `p`, `k = (p − 1)/4`, the half difference of the horizons `p/2` and `1/2`. -/
theorem rung_k {p : ℝ} (hp : 1 < p) :
    ((p - 1) / 4) ^ 2 = ((p + 1) / 4) ^ 2 - (√p / 2) ^ 2 ∧
      (p - 1) / 4 = (rp ((p + 1) / 4) (√p / 2) - RH.KerrComplexTime.rm ((p + 1) / 4) (√p / 2)) / 2 := by
  constructor
  · rw [div_pow √p, Real.sq_sqrt (by linarith)]
    ring
  · rw [(RH.Bootstrap.Kerr.rung_horizons hp).1, (RH.Bootstrap.Kerr.rung_horizons hp).2]
    ring

/-- **`Ω₊ = 2/(√p (p + 1))`** for the rung of `p`: `RH.HawkingRungs.omg` at `D = p + 1`. -/
theorem rung_omp {p : ℝ} (hp : 1 < p) : omp ((p + 1) / 4) (√p / 2) = 2 / (√p * (p + 1)) := by
  have h := RH.HawkingRungs.omg_eq_kerr (D := p + 1) (by linarith)
  rw [add_sub_cancel_right] at h
  rw [show omp ((p + 1) / 4) (√p / 2) = _ from h, RH.HawkingRungs.omg, add_sub_cancel_right, mul_comm]

theorem rung_omp_sq {p : ℝ} (hp : 1 < p) : omp ((p + 1) / 4) (√p / 2) ^ 2 * (p * (p + 1) ^ 2) = 4 := by
  have h : √p ^ 2 = p := Real.sq_sqrt (by linarith)
  have h1 : p + 1 ≠ 0 := by linarith
  have h2 : p ≠ 0 := by linarith
  rw [rung_omp hp, div_pow, mul_pow, h]
  field_simp
  norm_num

/-- **It is irrational** for a prime `p`. -/
theorem rung_omp_irrational {p : ℕ} (hp : p.Prime) : Irrational (omp (((p : ℝ) + 1) / 4) (√p / 2)) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hs : 0 < √(p : ℝ) := Real.sqrt_pos.2 (by linarith)
  rintro ⟨x, hx⟩
  rw [rung_omp h1] at hx
  refine hp.irrational_sqrt ⟨2 / (x * (p + 1)), ?_⟩
  push_cast
  rw [hx]
  have : (p : ℝ) + 1 ≠ 0 := by linarith
  field_simp

theorem not_isSquare_rung {p : ℕ} (hp : p.Prime) : ¬IsSquare (4 * (p * (p + 1) ^ 2) : ℤ) := by
  rintro ⟨n, hn⟩
  have h1 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hn' : (4 : ℝ) * (p * (p + 1) ^ 2) = n * n := by exact_mod_cast hn
  refine hp.irrational_sqrt ⟨|(n : ℚ)| / (2 * (p + 1)), ?_⟩
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq h1.le (by positivity)]
  push_cast
  have := abs_mul_abs_self (n : ℝ)
  field_simp
  nlinarith

/-- An integer matrix of determinant `1`, in `GL₂(ℤ)`. -/
def gl (A B C D : ℤ) (h : A * D - B * C = 1) : GL (Fin 2) ℤ :=
  Matrix.SpecialLinearGroup.toGL ⟨!![A, B; C, D], by rw [Matrix.det_fin_two_of]; exact h⟩

theorem gl_val (A B C D : ℤ) (h : A * D - B * C = 1) : (gl A B C D h).val = !![A, B; C, D] := rfl

theorem rho_gl {A B C D : ℤ} (h : A * D - B * C = 1) (z : ℍ) : 0 < ((C : ℝ) * z.re + D) ^ 2 + ((C : ℝ) * z.im) ^ 2 ∧
    (rho (gl A B C D h) z).im * (((C : ℝ) * z.re + D) ^ 2 + ((C : ℝ) * z.im) ^ 2) = z.im ∧
      (rho (gl A B C D h) z).re * (((C : ℝ) * z.re + D) ^ 2 + ((C : ℝ) * z.im) ^ 2) =
        ((A : ℝ) * z.re + B) * ((C : ℝ) * z.re + D) + (A : ℝ) * C * z.im ^ 2 ∧
      Complex.normSq (rho (gl A B C D h) z : ℍ) * (((C : ℝ) * z.re + D) ^ 2 + ((C : ℝ) * z.im) ^ 2) =
        ((A : ℝ) * z.re + B) ^ 2 + ((A : ℝ) * z.im) ^ 2 := by
  have hs : (gl A B C D h).val.det = 1 := by rw [gl_val, Matrix.det_fin_two_of]; exact h
  rw [rho_of_det_one hs]
  exact moeb ⟨!![A, B; C, D], by rw [Matrix.det_fin_two_of]; exact h⟩ z

/-- A matrix `(A, B; C, A)` with `B = C w²` maps the half circle `|z| = w` to itself and moves its points by `2 arcosh A`. -/
theorem circle_translation {A B C : ℤ} (h : A * A - B * C = 1) {w : ℝ} (hB : (B : ℝ) = C * w ^ 2) :
    (rho (gl A B C A h) '' {z : ℍ | Complex.normSq z = w ^ 2} = {z : ℍ | Complex.normSq z = w ^ 2}) ∧
      ∀ z : ℍ, Complex.normSq z = w ^ 2 → cosh (dist z (rho (gl A B C A h) z)) = 2 * (A : ℝ) ^ 2 - 1 := by
  have hdet : (A : ℝ) * A - B * C = 1 := by exact_mod_cast h
  have key : ∀ z : ℍ, Complex.normSq (rho (gl A B C A h) z : ℍ) = w ^ 2 ↔ Complex.normSq z = w ^ 2 := by
    intro z
    obtain ⟨hq, -, -, hn⟩ := rho_gl h z
    rw [normSq_eq z]
    generalize Complex.normSq (rho (gl A B C A h) z : ℍ) = N at *
    have e : (N - w ^ 2) * (((C : ℝ) * z.re + A) ^ 2 + ((C : ℝ) * z.im) ^ 2) = z.re ^ 2 + z.im ^ 2 - w ^ 2 := by
      rw [sub_mul, hn, hB]
      rw [hB] at hdet
      linear_combination (z.re ^ 2 + z.im ^ 2 - w ^ 2) * hdet
    constructor <;> intro h1
    · rw [h1, sub_self, zero_mul] at e
      linarith
    · rw [h1, sub_self] at e
      have := (mul_eq_zero.1 e).resolve_right hq.ne'
      linarith
  constructor
  · ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (key x).2 hx
    · intro hz
      refine ⟨(rho (gl A B C A h)).symm z, (key _).1 ?_, Equiv.apply_symm_apply _ z⟩
      rw [Equiv.apply_symm_apply]
      exact hz
  · intro z hz
    obtain ⟨hq, hi, hr, -⟩ := rho_gl h z
    have hn := (key z).2 hz
    rw [normSq_eq] at hz hn
    have hy := z.im_pos
    have hy' := (rho (gl A B C A h) z).im_pos
    rw [cosh_dist', div_eq_iff (by positivity)]
    generalize (rho (gl A B C A h) z).im = v at *
    generalize (rho (gl A B C A h) z).re = u at *
    have hv : v = z.im / (((C : ℝ) * z.re + A) ^ 2 + ((C : ℝ) * z.im) ^ 2) := by rw [eq_div_iff hq.ne']; exact hi
    have h2 : (z.re - u) ^ 2 + z.im ^ 2 + v ^ 2 = 2 * w ^ 2 - 2 * z.re * u := by linear_combination hz + hn
    rw [h2]
    refine mul_right_cancel₀ hq.ne' ?_
    rw [hB] at hdet hr
    linear_combination (-2 * z.re) * hr - 2 * z.im * (2 * (A : ℝ) ^ 2 - 1) * hi +
      (2 * (C : ℝ) ^ 2 * w ^ 2 - 2 * z.re * A * C - 2 * ((A : ℝ) ^ 2 + (C : ℝ) ^ 2 * w ^ 2)) * hz - 2 * z.im ^ 2 * hdet

/-- **The end of the hole's path is fixed by a hyperbolic element of `GL₂(ℤ)`**, for the rung of a prime `p`: there are integers with
`AD − BC = 1`, `C ≠ 0` and trace greater than `2` such that `z ↦ (Az + B)/(Cz + D)` fixes `−Ω₊` and `Ω₊`, and its image under `rho`
maps the half circle `|z| = Ω₊` to itself and moves each of its points by `2 arcosh((A + D)/2)`. -/
theorem rung_hyperbolic {p : ℕ} (hp : p.Prime) : ∃ (A B C D : ℤ) (h : A * D - B * C = 1), C ≠ 0 ∧ 2 < A + D ∧
    (∀ x₀ : ℝ, x₀ = -omp (((p : ℝ) + 1) / 4) (√p / 2) ∨ x₀ = omp (((p : ℝ) + 1) / 4) (√p / 2) →
      (A : ℝ) * x₀ + B = x₀ * (C * x₀ + D)) ∧
    rho (gl A B C D h) '' horizonCircle (((p : ℝ) + 1) / 4) (√p / 2) = horizonCircle (((p : ℝ) + 1) / 4) (√p / 2) ∧
    ∀ z ∈ horizonCircle (((p : ℝ) + 1) / 4) (√p / 2),
      dist z (rho (gl A B C D h) z) = 2 * Real.arcosh (((A : ℝ) + D) / 2) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hO := rung_omp_sq h1
  have hpos : (0 : ℤ) < 4 * (p * (p + 1) ^ 2) := by have := hp.pos; positivity
  obtain ⟨s, hx, hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hpos (not_isSquare_rung hp)
  have hprop := s.prop
  have hdet : s.x * s.x - 4 * s.y * (p * (p + 1) ^ 2 * s.y) = 1 := by linear_combination hprop
  have hB : ((4 * s.y : ℤ) : ℝ) = ((p * (p + 1) ^ 2 * s.y : ℤ) : ℝ) * omp (((p : ℝ) + 1) / 4) (√p / 2) ^ 2 := by
    push_cast
    linear_combination -(s.y : ℝ) * hO
  obtain ⟨hc, hd⟩ := circle_translation hdet hB
  refine ⟨s.x, 4 * s.y, p * (p + 1) ^ 2 * s.y, s.x, hdet, ?_, by linarith, ?_, hc, fun z hz => ?_⟩
  · have := hp.pos
    positivity
  · intro x₀ hx₀
    have hsq : x₀ ^ 2 = omp (((p : ℝ) + 1) / 4) (√p / 2) ^ 2 := by rcases hx₀ with h | h <;> rw [h]; ring
    rw [hB, ← hsq]
    ring
  · have hA : (1 : ℝ) ≤ s.x := by exact_mod_cast hx.le
    have e : ((s.x : ℝ) + s.x) / 2 = s.x := by ring
    rw [e]
    refine Real.cosh_strictMonoOn.injOn dist_nonneg (mul_nonneg zero_le_two (Real.arcosh_nonneg hA)) ?_
    show cosh _ = cosh _
    rw [hd z hz, cosh_two_mul, cosh_sq', add_comm (1 : ℝ), ← sub_eq_zero]
    have h3 := Real.cosh_sq_sub_sinh_sq (Real.arcosh s.x)
    rw [Real.cosh_arcosh hA] at h3
    linarith

/-! ## 7. The closed path -/

/-- **The hole of a prime falls onto a closed geodesic of the table.** For the rung of a prime `p` and every `|Z₀| < (p − 1)/4`: there is
`g` in the group `W` of the table, different from `1`, that maps the half circle `|z| = Ω₊` to itself and moves each of its points by
the same length `ℓ > 0`; and as `τ → ∞`, `|z|²/Ω₊² → 1`, `Im z → 0` and the hyperbolic distance from the shape to the half circle
tends to `0`. -/
theorem rung_closed_path {p : ℕ} (hp : p.Prime) (hZ : |Z₀| < ((p : ℝ) - 1) / 4) :
    (∃ (g : W) (ℓ : ℝ), 0 < ℓ ∧ g ≠ 1 ∧ chi g = 1 ∧
      (fun z : ℍ => g • z) '' horizonCircle (((p : ℝ) + 1) / 4) (√p / 2) = horizonCircle (((p : ℝ) + 1) / 4) (√p / 2) ∧
      ∀ z ∈ horizonCircle (((p : ℝ) + 1) / 4) (√p / 2), dist z (g • z) = ℓ) ∧
    Tendsto (fun t => Complex.normSq (holeShape (((p : ℝ) + 1) / 4) (√p / 2) (((p : ℝ) - 1) / 4) (pt t Z₀)) /
      omp (((p : ℝ) + 1) / 4) (√p / 2) ^ 2) atTop (𝓝 1) ∧
    Tendsto (fun t => (holeShape (((p : ℝ) + 1) / 4) (√p / 2) (((p : ℝ) - 1) / 4) (pt t Z₀)).im) atTop (𝓝 0) ∧
    Tendsto (fun t => Metric.infDist (holeShape (((p : ℝ) + 1) / 4) (√p / 2) (((p : ℝ) - 1) / 4) (pt t Z₀))
      (horizonCircle (((p : ℝ) + 1) / 4) (√p / 2))) atTop (𝓝 0) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have ha : 0 < √(p : ℝ) / 2 := by positivity
  have hM : 0 < ((p : ℝ) + 1) / 4 := by positivity
  have hk : 0 < ((p : ℝ) - 1) / 4 := by linarith
  have hkM := (rung_k h1).1
  refine ⟨?_, holeShape_normSq_tendsto ha hM hk hkM hZ, holeShape_im_tendsto _ hM hk hZ, holeShape_infDist_circle ha hM hk hkM hZ⟩
  obtain ⟨A, B, C, D, h, -, ht, -, hc, hd⟩ := rung_hyperbolic hp
  have hℓ : 0 < 2 * Real.arcosh (((A : ℝ) + D) / 2) := by
    have : (2 : ℝ) < A + D := by exact_mod_cast ht
    exact mul_pos two_pos (Real.arcosh_pos (by linarith))
  refine ⟨⟨rho (gl A B C D h), _, rfl⟩, _, hℓ, fun h0 => ?_, ?_, hc, hd⟩
  · have hz := arcPt_normSq (omp_pos (M := ((p : ℝ) + 1) / 4) ha) one_pos
    have h2 := hd _ hz
    have h3 : rho (gl A B C D h) = 1 := congrArg Subtype.val h0
    rw [h3, Equiv.Perm.one_apply, dist_self] at h2
    exact hℓ.ne h2
  · rw [chi_eq rfl, gl_val, Matrix.det_fin_two_of, h]
    norm_num

/-- **The hole of a prime stays in no copy of the table**: its path leaves every copy for good. -/
theorem rung_leaves_every_copy {p : ℕ} (hp : p.Prime) (hZ : |Z₀| < ((p : ℝ) - 1) / 4) (g : W) :
    ∀ᶠ t in atTop, g • holeShape (((p : ℝ) + 1) / 4) (√p / 2) (((p : ℝ) - 1) / 4) (pt t Z₀) ∉ tile := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact leaves_every_copy (by positivity) (by linarith) (rung_k h1).1 hZ (rung_omp_irrational hp) g

end RH.GravityLaw.HoleTable
