import Vendor.Whole.Dec29.SpinSlip.RayCount
import Vendor.Whole.Dec25.PenroseFocusing.Focusing
import Vendor.Whole.Dec18.TurokCmHartnollMp.SelbergHalf

/-!
# The pull from Penrose's focusing of light, with no number from a paper

**Status: speculative and exploratory** as far as `α` goes (Tom, 2026-12-29, on all the `α` work). The theorems are proved mathematics. No value of `α` is derived.

Tom, 2026-12-29: "all thre if you can": the three ray ideas. This is the second, "Get the pull from Penrose's focusing of light rays instead of a number from a paper".

**What the tree had**, used here by name. Raychaudhuri's equation for a bundle of light, `θ' = −θ²/2 − 2σ² − R`, and Penrose's focusing (`RH.PenroseFocusing.penrose_focusing`). The eigenvalue `s(D − 1 − s)` of `y^s` on hyperbolic space (`RH.SelbergHalf.lap`), and that it is real only on the line or on the axis (`lap_real_iff`). That
a vacuum does not focus light (`RH.PenroseFocusing.ricci_on_null`). `RayCount.lean`: the pull is what a ray lacks of two swings.

**The join.** Let `s` be the length along the ray. In empty space a bundle opens over two directions, its area as `s²`. Say that light sees as many directions as the bundle opens over: area as `s^w`, `w = 2 − pull` (put in).
* **`beam_opens`**: a bundle whose width goes as `s^σ` obeys Raychaudhuri's equation without shear exactly when the focusing is `R s² = 2σ(1 − σ)`, twice the tree's `lap` of the hyperbolic plane. So a bundle of light that is focused alike at every scale is the wave `y^σ`.
* **`pull_is_focusing`**: with the pull `p = 2 − 2σ` that is `R s² = p(2 − p)/2`. The pull is the focusing.
* **`empty_two_or_four`**: where nothing focuses, `p` is `0` or `2`: light sees four dimensions or two, and nothing between. The two is Carlip's dimension at short distances, which is in Tom's notes.
* **`focus_swaps`**: `p` and `2 − p` have one focusing: the functional equation `σ ↦ 1 − σ` again.
* **`beam_trapped`**, **`trapped_on_line`**: past `R s² = ½` no power is real. The exponent has real part `½`, and the bundle comes to a focus again and again, at scales in one ratio `e^(π/γ)`. **Light on the critical line is trapped light.** `quarter_edge`: the edge is `p = 1`, three dimensions.

**How strong it is.** `focus_count_free`: gravity's strength on the tree's ray is `4π/n₁` and the energy of `n₁` kinds of light is `n₁` times that of one, so the focusing does not know `n₁`. The vacuum's own energy does not focus light at all. So the pull has to come from something that goes along the rays.
*In numbers, outside Lean*: light with the temperature `1/2πs` that belongs to a horizon of the size `s` (put in) gives `R s² = 8/45 = 0.178`, the pull `0.197`, and `1/α_Y = 5.4`. Needed: the pull `0.0196`, `R s² = 0.0194`. **Ten times too strong, and by this way no count of lights makes it weaker.** With the matter's radiation on top
`R s²` is over `½`, and light would be trapped.

**What it teaches.** The published `2/n₁` and Penrose's focusing do not agree on what weakens the pull: the first falls with the number of lights, the second does not. And the number theory comes in by itself: the exponents of a focused bundle are `σ` and `1 − σ`, with the line `½` as the edge between light that gets away and light that is trapped.

**Put in:** that the directions light sees are those its bundle opens over; no shear; focusing alike at every scale.

**Triviality check.** `beam_opens` is Euler's equation `s² f″ = −φ f`; that its exponents are the tree's weights of a wave is the same algebra met twice. No zero of `ζ` is involved.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinSlip

open Real Set Filter Topology

/-- The expansion of a bundle whose width goes as `s^σ`, so its area as `s^(2σ)`. -/
def opening (σ s : ℝ) : ℝ := 2 * σ / s

/-- It is the rate at which the logarithm of the area grows. -/
theorem opening_is_area {σ s : ℝ} (hs : 0 < s) : HasDerivAt (fun s => log ((s ^ σ) ^ 2)) (opening σ s) s := by
  have h : HasDerivAt (fun s => 2 * σ * log s) (2 * σ * s⁻¹) s := (hasDerivAt_log hs.ne').const_mul (2 * σ)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv (by rw [opening, div_eq_mul_inv])
  filter_upwards [lt_mem_nhds hs] with r hr
  rw [log_pow, log_rpow hr]; push_cast; ring

/-- **A bundle opens as `s^σ` exactly when it is focused by `2σ(1 − σ)/s²`**: Raychaudhuri's equation, in the form of the tree's `penrose_focusing`, without shear; and `σ(1 − σ)` is the eigenvalue of the wave `y^σ` on the hyperbolic plane. -/
theorem beam_opens (σ r : ℝ) :
    ((∀ s, 0 < s → HasDerivAt (opening σ) (-(opening σ s ^ 2) / 2 - 2 * (0 : ℝ) ^ 2 - r / s ^ 2) s) ↔ r = 2 * (σ * (1 - σ))) ∧ ((σ * (1 - σ) : ℝ) : ℂ) = RH.SelbergHalf.lap 2 (σ : ℂ) := by
  have hd : ∀ s : ℝ, 0 < s → HasDerivAt (opening σ) (-(2 * σ) / s ^ 2) s := fun s hs => by
    refine ((hasDerivAt_inv hs.ne').const_mul (2 * σ)).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
    · field_simp
    · exact Eventually.of_forall fun r => by rw [opening, div_eq_mul_inv]
  refine ⟨⟨fun h => ?_, fun h s hs => (hd s hs).congr_deriv ?_⟩, ?_⟩
  · have h1 := (hd 1 one_pos).unique (h 1 one_pos)
    simp only [opening, div_one, one_pow] at h1
    linarith
  · rw [h, opening]; field_simp; ring
  · rw [RH.SelbergHalf.lap]; push_cast; ring

/-- **The pull is the focusing**: light that sees the `2σ` directions its bundle opens over is pulled by `p = 2 − 2σ`, and the focusing is `p(2 − p)/2`. -/
theorem pull_is_focusing {D σ : ℝ} (h : D - 2 = 2 * σ) : pullOf D = 2 - 2 * σ ∧ 2 * (σ * (1 - σ)) = pullOf D * (2 - pullOf D) / 2 := by
  have e : pullOf D = 2 - 2 * σ := by rw [pullOf]; linarith
  exact ⟨e, by rw [e]; ring⟩

/-- **Where nothing focuses, light sees four dimensions or two.** -/
theorem empty_two_or_four (D : ℝ) : pullOf D * (2 - pullOf D) / 2 = 0 ↔ D = 4 ∨ D = 2 := by
  rw [div_eq_zero_iff, or_iff_left (two_ne_zero' ℝ), mul_eq_zero, pullOf]
  constructor <;> rintro (h | h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

/-- **Two pulls have one focusing**, `p` and `2 − p`, and only two: the functional equation `σ ↦ 1 − σ`. -/
theorem focus_swaps (p p' : ℝ) : p * (2 - p) / 2 = p' * (2 - p') / 2 ↔ p' = p ∨ p' = 2 - p := by
  constructor
  · intro h
    have h1 : (p' - p) * (p' - (2 - p)) = 0 := by linear_combination 2 * h
    rcases mul_eq_zero.1 h1 with h2 | h2
    · left; linarith
    · right; linarith
  · rintro (rfl | rfl) <;> ring

/-- **The edge**: a pull has at most the focusing `½`, and that only at `p = 1`, where light sees three dimensions. -/
theorem quarter_edge (p : ℝ) : p * (2 - p) / 2 ≤ 1 / 2 ∧ (p * (2 - p) / 2 = 1 / 2 ↔ p = 1) := by
  refine ⟨by nlinarith [sq_nonneg (p - 1)], fun h => ?_, fun h => by rw [h]; norm_num⟩
  have : (p - 1) ^ 2 = 0 := by linarith
  linarith [pow_eq_zero_iff two_ne_zero |>.1 this]

/-- **Every focusing has its exponents on the axis or on the critical line**: the focusing `2σ(1 − σ)` is real exactly when `σ` is real or has the real part `½`; and past `½` it is on the line. -/
theorem trapped_on_line (σ : ℂ) : ((2 * RH.SelbergHalf.lap 2 σ).im = 0 ↔ σ.re = 1 / 2 ∨ σ.im = 0) ∧ ((2 * RH.SelbergHalf.lap 2 σ).im = 0 → 1 / 2 < (2 * RH.SelbergHalf.lap 2 σ).re → σ.re = 1 / 2 ∧ σ.im ≠ 0) := by
  have h2 : RH.FoldOrbits.spinAxis 2 = 1 / 2 := by rw [RH.FoldOrbits.spinAxis]; norm_num
  have him : (2 * RH.SelbergHalf.lap 2 σ).im = 2 * (RH.SelbergHalf.lap 2 σ).im := by simp
  have hre : (2 * RH.SelbergHalf.lap 2 σ).re = 2 * (RH.SelbergHalf.lap 2 σ).re := by simp
  have h1 : (2 * RH.SelbergHalf.lap 2 σ).im = 0 ↔ σ.re = 1 / 2 ∨ σ.im = 0 := by
    rw [him, mul_eq_zero, or_iff_right two_ne_zero, RH.SelbergHalf.lap_real_iff, h2]
  refine ⟨h1, fun h h3 => ?_⟩
  rw [hre, RH.SelbergHalf.lap_re, h2] at h3
  have hne : σ.im ≠ 0 := fun h0 => by rw [h0] at h3; nlinarith [sq_nonneg (σ.re - 1 / 2)]
  exact ⟨(h1.1 h).resolve_right hne, hne⟩

/-- The width of a bundle focused by `2(¼ + γ²)/s²`: `√s cos(γ log s)`. -/
def caught (γ s : ℝ) : ℝ := √s * cos (γ * log s)

/-- **Light focused harder than the edge is trapped**: its bundle has the width `√s cos(γ log s)`, which obeys `f″ = −(¼ + γ²) f/s²`, and it comes to a focus at every scale `e^((π/2 + kπ)/γ)`, again and again, in one ratio. -/
theorem beam_trapped {γ : ℝ} (hγ : 0 < γ) :
    (∃ f' : ℝ → ℝ, ∀ s, 0 < s → HasDerivAt (caught γ) (f' s) s ∧ HasDerivAt f' (-((1 / 4 + γ ^ 2) * caught γ s / s ^ 2)) s) ∧ (∀ k : ℕ, caught γ (exp ((π / 2 + k * π) / γ)) = 0) ∧
      ∀ k : ℕ, exp ((π / 2 + (k + 1 : ℕ) * π) / γ) = exp (π / γ) * exp ((π / 2 + k * π) / γ) := by
  refine ⟨⟨fun s => (1 / 2 * cos (γ * log s) - γ * sin (γ * log s)) / √s, fun s hs => ?_⟩, fun k => ?_, fun k => ?_⟩
  · have hq := sqrt_pos.2 hs
    have hq2 : √s ^ 2 = s := sq_sqrt hs.le
    have h1 : HasDerivAt (fun s => √s) (1 / (2 * √s)) s := hasDerivAt_sqrt hs.ne'
    have hl : HasDerivAt (fun s => γ * log s) (γ * s⁻¹) s := (hasDerivAt_log hs.ne').const_mul γ
    constructor
    · refine (h1.mul hl.cos).congr_deriv ?_
      rw [← hq2]; field_simp; rw [sqrt_sq hq.le]; ring
    · refine (((hl.cos.const_mul (1 / 2)).fun_sub (hl.sin.const_mul γ)).fun_div h1 hq.ne').congr_deriv ?_
      rw [caught]
      have hs' : s = √s * √s := (mul_self_sqrt hs.le).symm
      set q := √s
      set C := cos (γ * log s)
      set S := sin (γ * log s)
      rw [hs']; field_simp; ring
  · rw [caught, log_exp, mul_div_cancel₀ _ hγ.ne', show π / 2 + k * π = k * π + π / 2 by ring, cos_add_pi_div_two, sin_nat_mul_pi, neg_zero, mul_zero]
  · rw [← exp_add]; congr 1; push_cast; ring

/-- **The focusing does not know the number of lights**: with gravity's strength `4π/n` at every scale (`newton_of_lights`) and `n` times the energy `e/s⁴` of one kind along the ray, `8πG` times the energy is `32π² e/s²`. -/
theorem focus_count_free {n s : ℝ} (hn : 0 < n) (hs : 0 < s) (e : ℝ) : 8 * π * (4 * π / n * s ^ 2) * (n * (e / s ^ 4)) = 32 * π ^ 2 * e / s ^ 2 := by
  field_simp; ring

end RH.SpinSlip

end
