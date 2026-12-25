import Vendor.Whole.Dec25.ToricCode.SlabDoubling
import Vendor.Whole.Dec25.ToricCode.FluxSwap
import Vendor.Whole.Dec24.CentreFlux.SpectralBox

/-!
# The slab on the lattice: an area law for the flux in the twist plane, from one box

`SlabDoubling.lean` is the statement for an abstract box with a flux sector. Here it is the 4D Wilson lattice: `SU(N)`, a
central `z` with `z² = 1`, `β ≥ 0`, the box `t × a × b × c` of `RH.OneBox.boxZ` and its sector of odd flux
`RH.OneBox.fluxZ` through the plane of the first two sides.

* `fluxBox_boxZ`: the pair is a `FluxBox`. The one fact that was not in the tree is the exchange of the two sides of the
  twist plane on a box with unequal sides, `fluxZ_swap` (`FluxSwap.lean`).
* **`flux_slab_area`**: one box `M × 2M × b × c` with `Z(2M, 2M, b, c)/Z(M, 2M, b, c)² ≥ 1 − v`, `v ≤ 1/16`, gives
  `fluxZ/boxZ ≤ (8/15)^{4^k}` on `2^k M × 2^{k+1} M × b × c`, for every `k`.
* `flux_slab_area_exp`: the same as `e^{−ρ · T · A}` with `T`, `A` the two sides of the twist plane and
  `ρ = log (15/8) / (2M²)`.
* **`flux_slab_of_smallBox`**: where the one-box input `RH.OneBox.SmallBox N β` holds, with its box `L₀`: on the slab of
  transverse sides `2L₀`, `fluxZ/boxZ ≤ (8/15)^{4^k}` on `2^k L₀ × 2^{k+1} L₀ × 2L₀ × 2L₀`.
* `flux_slab_small_coupling`: for `0 ≤ β ≤ 1/20000` this holds with `L₀ = 3` and no hypothesis
  (`RH.CentreFlux.smallBox_rate`), so the statements are not empty.
* `twisted_boxZ`: the `twisted` of `SlabDoubling.lean` is the twisted trace of the box, so
  `FluxBox.transverse_identity` and `transverse_double` are statements about the lattice's own twisted partition function.

What is not here: the transverse sides are fixed. The rate for each unit of area is `log (15/8)/(2L₀²)` on the slab of
thickness `2L₀`, and nothing here keeps it from falling as the slab gets thicker; that is the ratio of the twisted purity
to the untwisted one in `FluxBox.transverse_double`, which the tree does not bound. So this is not the area law of the
box whose four sides grow together (`TwistArea.lean` has that at strong coupling).

On the proof path: link 5's input now gives more than decay in the side (`SheetRoot.lean`): it gives an area law for the
flux in the twist plane on every slab of the box's own thickness.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open StatementsV3 RH.OneBox

variable (N : ℕ) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1)

/-- **The lattice's boxes with their sector of odd flux are a `FluxBox`.** -/
theorem fluxBox_boxZ {β : ℝ} (hβ : 0 ≤ β) : FluxBox (boxZ N β) (fluxZ N hz hz2 β) where
  box := box_boxZ N hβ
  nonneg t a b c ht := fluxZ_nonneg hβ ht a b c
  lt_half t a b c ht := by
    have : NeZero t := ⟨by omega⟩
    rw [boxZ_eq_sec N hz hz2]
    linarith [fluxZ_lt (hz := hz) (hz2 := hz2) (β := β) t a b c]
  sq_le t a b c ht :=
    ((boxTwist N hz hz2 β a b c).spectral_sec (siteKernel_symm _ β) (siteKernel_nonneg _ hβ) (s := -1)
      (by norm_num)).sq_le ht
  swap₁ t a b c ht ha := by
    have : NeZero t := ⟨by omega⟩
    have : NeZero a := ⟨by omega⟩
    exact fluxZ_swap N hz hz2 β t a b c

/-- The `twisted` of the abstract statement is the twisted trace of the box. -/
theorem twisted_boxZ (β : ℝ) (t a b c : ℕ) [NeZero t] :
    twisted (boxZ N β) (fluxZ N hz hz2 β) t a b c = (boxTwist N hz hz2 β a b c).tw t := by
  unfold twisted
  rw [boxZ_eq_sec N hz hz2, Twist.tw_eq_sec]
  unfold fluxZ noFluxZ
  ring

/-- **The slab.** One box `M × 2M × b × c` whose doubling defect is at most `v ≤ 1/16` gives the weight of the odd flux at
most `(8/15)^(4^k)` after `k` doublings of both sides of the twist plane, the transverse sides `b`, `c` fixed. -/
theorem flux_slab_area {β : ℝ} (hβ : 0 ≤ β) {M b c : ℕ} (hM : 2 ≤ M) {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 16)
    (hp : 1 - v ≤ boxZ N β (2 * M) (2 * M) b c / boxZ N β M (2 * M) b c ^ 2) (k : ℕ) :
    fluxZ N hz hz2 β (2 ^ k * M) (2 * (2 ^ k * M)) b c / boxZ N β (2 ^ k * M) (2 * (2 ^ k * M)) b c ≤
      ((8 : ℝ) / 15) ^ (4 ^ k) :=
  (fluxBox_boxZ N hz hz2 hβ).slab_area_le hM hv0 hv hp k

/-- `(8/15)^(4^k)` is `e^{−ρ T A}` with `T = 2^k M`, `A = 2^{k+1} M` and `ρ = log (15/8) / (2M²)`. -/
theorem slab_pow_eq_exp {M : ℕ} (hM : 2 ≤ M) (k : ℕ) :
    ((8 : ℝ) / 15) ^ (4 ^ k) =
      Real.exp (-(Real.log (15 / 8) / (2 * (M : ℝ) ^ 2) * (((2 ^ k * M : ℕ) : ℝ) * ((2 * (2 ^ k * M) : ℕ) : ℝ)))) := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have e : Real.log (15 / 8) / (2 * (M : ℝ) ^ 2) * (((2 ^ k * M : ℕ) : ℝ) * ((2 * (2 ^ k * M) : ℕ) : ℝ)) =
      ((4 ^ k : ℕ) : ℝ) * Real.log (15 / 8) := by
    push_cast
    rw [show (4 : ℝ) ^ k = (2 ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    field_simp
  rw [e, ← mul_neg, Real.exp_nat_mul, ← Real.log_inv, Real.exp_log (by norm_num)]
  norm_num

/-- **The slab, as an area law**: `fluxZ/boxZ ≤ e^{−ρ T A}` with `T`, `A` the sides of the twist plane. -/
theorem flux_slab_area_exp {β : ℝ} (hβ : 0 ≤ β) {M b c : ℕ} (hM : 2 ≤ M) {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 16)
    (hp : 1 - v ≤ boxZ N β (2 * M) (2 * M) b c / boxZ N β M (2 * M) b c ^ 2) (k : ℕ) :
    fluxZ N hz hz2 β (2 ^ k * M) (2 * (2 ^ k * M)) b c / boxZ N β (2 ^ k * M) (2 * (2 ^ k * M)) b c ≤
      Real.exp (-(Real.log (15 / 8) / (2 * (M : ℝ) ^ 2) * (((2 ^ k * M : ℕ) : ℝ) * ((2 * (2 ^ k * M) : ℕ) : ℝ)))) := by
  rw [← slab_pow_eq_exp hM k]
  exact flux_slab_area N hz hz2 hβ hM hv0 hv hp k

/-- The defect of a box is nonnegative. -/
theorem boxDefect_nonneg' {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) : 0 ≤ boxDefect N β L₀ := by
  have h1 := ((box_boxZ N hβ).spec (2 * L₀) (2 * L₀) (2 * L₀)).sq_le hL₀
  have h2 : 0 < boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := (box_boxZ N hβ).pos _ _ _ _
  unfold boxDefect
  rw [sub_nonneg, div_le_one (by positivity)]
  exact h1

/-- **From the defect of one box**: if `boxDefect N β L₀ ≤ 1/16`, the weight of the odd flux on the slab of transverse sides
`2L₀` is at most `(8/15)^(4^k)` on `2^k L₀ × 2^{k+1} L₀ × 2L₀ × 2L₀`. -/
theorem flux_slab_of_boxDefect {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (h : boxDefect N β L₀ ≤ 1 / 16) (k : ℕ) :
    fluxZ N hz hz2 β (2 ^ k * L₀) (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀) /
        boxZ N β (2 ^ k * L₀) (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀) ≤ ((8 : ℝ) / 15) ^ (4 ^ k) :=
  flux_slab_area N hz hz2 hβ hL₀ (boxDefect_nonneg' N hβ hL₀) h (by unfold boxDefect; linarith) k

/-- **Where the one-box input holds, the flux obeys an area law in the twist plane on the slab of the box's thickness.** -/
theorem flux_slab_of_smallBox {β : ℝ} (hβ : 0 ≤ β) (h : SmallBox N β) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ k : ℕ,
      fluxZ N hz hz2 β (2 ^ k * L₀) (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀) /
          boxZ N β (2 ^ k * L₀) (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀) ≤ ((8 : ℝ) / 15) ^ (4 ^ k) := by
  obtain ⟨L₀, hL₀, hlt⟩ := h
  exact ⟨L₀, hL₀, fun k => flux_slab_of_boxDefect N hz hz2 hβ hL₀ (by linarith) k⟩

/-- **At strong coupling it holds with no hypothesis**: for `0 ≤ β ≤ 1/20000` there is such a box. -/
theorem flux_slab_small_coupling {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 20000) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ k : ℕ,
      fluxZ N hz hz2 β (2 ^ k * L₀) (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀) /
          boxZ N β (2 ^ k * L₀) (2 * (2 ^ k * L₀)) (2 * L₀) (2 * L₀) ≤ ((8 : ℝ) / 15) ^ (4 ^ k) :=
  flux_slab_of_smallBox N hz hz2 hβ (RH.CentreFlux.smallBox_rate N hβ h)

end RH.ToricCode
