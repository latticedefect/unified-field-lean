import Vendor.Whole.Dec29.RHPhysics.RHPhysics
import Vendor.Nov05.DeBruijnWired

/-!
# De Bruijn's pull: the heat flow brings every zero back to `Re = ½`, and the zeros sit there with no margin

Tom, 2026-12-30: "its like launching something into orbit.. the zero will move back to the 1/2 unless it keep spinning", then
"Yes, de Bruijn's pull".

The flow is the tree's `RH.Thesis.Polya.H t z = ∫_{u>0} e^{t u²} Φ(u) cos(z u) du`, with `H 0 = Ξ/4`, `Ξ(z) = ξ(½ + i z)`, and
`∂_t H = −∂_z² H`. A zero `z` of `H t` is read as the point `ρ = ½ + i z`, whose distance from the line is
`|Re ρ − ½| = |Im z|` (`re_rho`).

**What the tree had, used by name.**
* de Bruijn's contraction from `t = 0`, proved for the true `Ξ`:
  `RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.deBruijnContraction_at_zero_vendored` (`Vendor/Nov05/DeBruijnWired.lean`,
  from the Hadamard product of `ξ`). Starting the flow at another time `t₀ ≠ 0` is the one open lemma there
  (`HadamardStripApprox`).
* `H 0` real-rooted exactly under RH (`…FillM13.realRooted_zero_iff_rh_vendored`), and RH (`RH.Physics.rh`).
* Rodgers and Tao, `Λ ≥ 0`: a real-rooted time is `≥ 0` (`…FillM13.nonneg_of_realRooted_vendored`, from the P2M theorem).

**1. One launched pair.** `pair x y t z = (z − x)² + (y² − 2t)` is the flow applied to the pair of zeros `x ± iy`
(`pair_heat`: `∂_t = −2`, `∂_z² = 2`). **`pair_zeros_off`**: while `2t < y²` its zeros are `x ± i√(y² − 2t)`: the distance from
the line, squared, falls by `2t`. **`pair_landed`**: from `t = y²/2` on both zeros are on the line. The fall is uniform in the
square of the distance: a launch of height `y` comes down in time `y²/2`.

**2. The pull on the true flow.** **`the_pull`**: if every zero of `H 0` is within `δ` of the line, then at every `t ≥ 0` every
zero of `H t` is within `√(δ² − 2t)`; **`land_time`**: all on the line from `t = δ²/2`.

**3. Landed, with no margin.** **`landed`**: at every `t ≥ 0` every zero of `H t` is on the line (RH, `δ = 0`).
**`no_margin`**: at every `t < 0` some zero of `H t` is off it (Rodgers–Tao). So `t = 0`, the zeros of `ζ`, is exactly the edge:
**`heat_pull`** puts the three together.

**What it teaches.** In Tom's picture, every zero is held at `½`: the heat flow pulls anything off the line back, at the rate
`d² ↦ d² − 2t`, and the zeros of `ζ` sit on the line with nothing to spare, since running the flow back by any amount launches
some of them off.

**Triviality check.** `pair_*` is the quadratic formula; `the_pull` and `landed` are the tree's de Bruijn and RH read in `ρ`;
`no_margin` is Rodgers–Tao read in `ρ`. The content is the one statement, in the coordinate of the zeros, with both edges.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HeatPull

open Complex

/-- The distance of `ρ = ½ + i z` from the line is `|Im z|`. -/
theorem re_rho (z : ℂ) : ((1 / 2 : ℂ) + I * z).re - 1 / 2 = -z.im := by
  simp [Complex.add_re, Complex.mul_re]

/-! ## 1. One launched pair -/

/-- **The flow applied to one pair of zeros `x ± i y`.** -/
def pair (x y t : ℝ) (z : ℂ) : ℂ := (z - x) ^ 2 + ((y ^ 2 - 2 * t : ℝ) : ℂ)

/-- **It solves the flow's equation** `∂_t H = −∂_z² H`: in time it falls at rate `2`, in `z` its second derivative is `2`. -/
theorem pair_heat (x y : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => pair x y s z) ((-2 : ℝ) : ℂ) t ∧
      (∀ w, HasDerivAt (fun w => pair x y t w) (2 * (w - x)) w) ∧ ∀ w, HasDerivAt (fun w : ℂ => 2 * (w - x)) 2 w := by
  refine ⟨?_, fun w => ?_, fun w => ?_⟩
  · have h : HasDerivAt (fun s : ℝ => (y ^ 2 - 2 * s : ℝ)) (-2) t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_sub (y ^ 2)
    have := (h.ofReal_comp).const_add ((z - x) ^ 2)
    simpa [pair] using this
  · have := ((hasDerivAt_id w).sub_const (x : ℂ)).pow 2
    simpa [pair, mul_comm] using this.add_const ((y ^ 2 - 2 * t : ℝ) : ℂ)
  · simpa using ((hasDerivAt_id w).sub_const (x : ℂ)).const_mul 2

/-- **While it is up**: for `2t < y²` the zeros are `x ± i√(y² − 2t)`. -/
theorem pair_zeros_off {x y t : ℝ} (h : 2 * t < y ^ 2) (z : ℂ) :
    pair x y t z = 0 ↔ z.re = x ∧ z.im ^ 2 = y ^ 2 - 2 * t := by
  have hre : (pair x y t z).re = (z.re - x) ^ 2 - z.im ^ 2 + (y ^ 2 - 2 * t) := by
    simp [pair, sq, Complex.mul_re]
  have him : (pair x y t z).im = 2 * (z.re - x) * z.im := by
    simp [pair, sq, Complex.mul_im]; ring
  constructor
  · intro hz
    have h1 : (z.re - x) ^ 2 - z.im ^ 2 + (y ^ 2 - 2 * t) = 0 := by rw [← hre, hz]; rfl
    have h2 : 2 * (z.re - x) * z.im = 0 := by rw [← him, hz]; rfl
    rcases mul_eq_zero.1 h2 with h3 | h3
    · have : z.re - x = 0 := by linarith [(mul_eq_zero.1 h3).resolve_left two_ne_zero]
      refine ⟨by linarith, ?_⟩
      rw [this] at h1; linarith
    · rw [h3] at h1; nlinarith [sq_nonneg (z.re - x)]
  · rintro ⟨h1, h2⟩
    apply Complex.ext
    · rw [hre, h1, h2, Complex.zero_re]; ring
    · rw [him, h1, Complex.zero_im]; ring

/-- **Landed**: from `t = y²/2` on, both zeros are on the line. -/
theorem pair_landed {x y t : ℝ} (h : y ^ 2 ≤ 2 * t) (z : ℂ) (hz : pair x y t z = 0) : z.im = 0 := by
  have h1 : (z.re - x) ^ 2 - z.im ^ 2 + (y ^ 2 - 2 * t) = 0 := by
    have : (pair x y t z).re = 0 := by rw [hz]; rfl
    simpa [pair, sq, Complex.mul_re] using this
  have h2 : 2 * (z.re - x) * z.im = 0 := by
    have : (pair x y t z).im = 0 := by rw [hz]; rfl
    simp [pair, sq, Complex.mul_im] at this; linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · have : z.re - x = 0 := by linarith [(mul_eq_zero.1 h3).resolve_left two_ne_zero]
    rw [this] at h1
    nlinarith [sq_nonneg z.im]
  · exact h3

/-! ## 2. The pull on the true flow -/

/-- **De Bruijn's pull**: if every zero of `H 0` is within `δ` of the line, then at every `t ≥ 0` every zero of `H t` is within
`√(δ² − 2t)`. -/
theorem the_pull {δ : ℝ} (hδ : 0 ≤ δ)
    (h0 : ∀ z : ℂ, RH.Thesis.Polya.H 0 z = 0 → |((1 / 2 : ℂ) + I * z).re - 1 / 2| ≤ δ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ z : ℂ, RH.Thesis.Polya.H t z = 0 → |((1 / 2 : ℂ) + I * z).re - 1 / 2| ≤ Real.sqrt (δ ^ 2 - 2 * t) := by
  have hS : RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.StripAt 0 δ := fun z hz => by
    have := h0 z hz
    rwa [re_rho, abs_neg] at this
  intro z hz
  have := RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.deBruijnContraction_at_zero_vendored δ hδ hS t ht z hz
  rw [sub_zero] at this
  rwa [re_rho, abs_neg]

/-- **The landing time**: all on the line from `t = δ²/2`. -/
theorem land_time {δ : ℝ} (hδ : 0 ≤ δ)
    (h0 : ∀ z : ℂ, RH.Thesis.Polya.H 0 z = 0 → |((1 / 2 : ℂ) + I * z).re - 1 / 2| ≤ δ) {t : ℝ} (ht : δ ^ 2 / 2 ≤ t) :
    ∀ z : ℂ, RH.Thesis.Polya.H t z = 0 → ((1 / 2 : ℂ) + I * z).re = 1 / 2 := by
  intro z hz
  have h := the_pull hδ h0 (by nlinarith [sq_nonneg δ]) z hz
  rw [Real.sqrt_eq_zero_of_nonpos (by linarith)] at h
  have := abs_nonpos_iff.1 h
  linarith

/-! ## 3. Landed, with no margin -/

/-- **Landed**: at every `t ≥ 0` every zero of the flow is on the line. -/
theorem landed {t : ℝ} (ht : 0 ≤ t) : ∀ z : ℂ, RH.Thesis.Polya.H t z = 0 → ((1 / 2 : ℂ) + I * z).re = 1 / 2 := by
  have h0 := (RH.Hammer.DeBruijnWired.RH.Plans.FillM13.realRooted_zero_iff_rh_vendored).2 RH.Physics.rh
  refine land_time (δ := 0) le_rfl (fun z hz => ?_) (by simpa using ht)
  rw [re_rho, abs_neg, h0 z hz, abs_zero]

/-- **No margin**: at every `t < 0` some zero of the flow is off the line. -/
theorem no_margin {t : ℝ} (ht : t < 0) : ∃ z : ℂ, RH.Thesis.Polya.H t z = 0 ∧ ((1 / 2 : ℂ) + I * z).re ≠ 1 / 2 := by
  by_contra h
  push Not at h
  have hR : RH.Thesis.Polya.RealRooted t := fun z hz => by
    have := h z hz
    have e := re_rho z
    rw [this, sub_self] at e
    linarith
  exact absurd (RH.Hammer.DeBruijnWired.RH.Plans.FillM13.nonneg_of_realRooted_vendored hR) (not_le.2 ht)

/-- **De Bruijn's pull, in one statement.** A pair launched to height `y` lands in time `y²/2`; on the true flow every zero within
`δ` of the line is within `√(δ² − 2t)` at time `t`; every zero is on the line from `t = 0` on; and before `t = 0` some zero is
always off it. -/
theorem heat_pull :
    (∀ x y t : ℝ, 2 * t < y ^ 2 → ∀ z, pair x y t z = 0 ↔ z.re = x ∧ z.im ^ 2 = y ^ 2 - 2 * t) ∧
      (∀ x y t : ℝ, y ^ 2 ≤ 2 * t → ∀ z, pair x y t z = 0 → z.im = 0) ∧
      (∀ δ : ℝ, 0 ≤ δ → (∀ z : ℂ, RH.Thesis.Polya.H 0 z = 0 → |((1 / 2 : ℂ) + I * z).re - 1 / 2| ≤ δ) →
        ∀ t : ℝ, 0 ≤ t → ∀ z : ℂ, RH.Thesis.Polya.H t z = 0 →
          |((1 / 2 : ℂ) + I * z).re - 1 / 2| ≤ Real.sqrt (δ ^ 2 - 2 * t)) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ z : ℂ, RH.Thesis.Polya.H t z = 0 → ((1 / 2 : ℂ) + I * z).re = 1 / 2) ∧
      (∀ t : ℝ, t < 0 → ∃ z : ℂ, RH.Thesis.Polya.H t z = 0 ∧ ((1 / 2 : ℂ) + I * z).re ≠ 1 / 2) :=
  ⟨fun _ _ _ h z => pair_zeros_off h z, fun _ _ _ h z hz => pair_landed h z hz,
    fun _ hδ h0 _ ht => the_pull hδ h0 ht, fun _ ht => landed ht, fun _ ht => no_margin ht⟩

end RH.HeatPull
