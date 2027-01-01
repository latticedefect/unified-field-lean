import Vendor.Whole.Dec29.TwistedTorus.Gap
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# The one-loop purity of the twisted box, exactly: a product of `tanh²`, with the volume cancelled

Tom, 2026-12-31: "see if you can prove the M gap with all our stuff", "the determinitn work is the most important", then "Compute it".

At weak coupling the twisted box is one over a determinant (`RH.TwistedTorus.box_limit`, `sector_limit`), and the one-box criterion asks for the
purity `Z(2t)/Z(t)²` of that box (`RH.TwistedTorus.Box2.purity`, `box_passes`). `lap_purity` bounds it below by `1 − 4|Y|(1 + √m)^{−t}`. Here it is
computed exactly.

* **`circ_purity`**: for one eigenvalue `α > 0`, with `y > 1` the root of `y² + 1 = y(α + 2)`:
  `det(circ t α)² / det(circ 2t α) = ((yᵗ − 1)/(yᵗ + 1))²`, that is `tanh²(t θ/2)` with `θ = log y = arccosh(1 + α/2)`.
* **`lap_purity_exact`**: for every positive definite slice Laplacian `A`, `(det lap t A)² / det lap (2t) A = ∏ᵢ ((yᵢᵗ − 1)/(yᵢᵗ + 1))²` over its
  eigenvalues. The volume term `t Σᵢ log yᵢ` of `log det` cancels exactly; what is left is a product of numbers below `1`, each tending to `1` as
  `e^{−2tθᵢ}`.
* **`det_purity_exact`**: so the twisted box's own purity `detB(t)²/detB(2t)` is that product over the three colours' Laplacians.
* **`sectors_one_loop`**: the two electric flux sectors have the same one-loop limit (`sector_limit` at `s = 1` and `s = −1`): the determinant does
  not see the flux.
* **`tunnelling`**: the splitting of the two flux sectors is a tunnelling: `Zs(1) − Zs(−1) = Z1` lies in `[0, e^{−βδ}]` for one `δ > 0` and every
  `β ≥ 0` (`Zs_eq`, `Z1_small`: the second unit of twist costs a fixed action), while each sector's own weight is `1/det` over the power `wS(β)^N`
  of `β` (`sector_limit`). **`tunnelling_relative`**: on the scale of the one-loop weight the splitting tends to `0`.

**What it teaches.** The determinant route measures the box's purity exactly, and the volume drops out of it: `u = 1 − ∏ tanh²(t θᵢ/2)` is small once
`t` is a few times the longest correlation length `1/θ_min ≈ l/2` (`θ_min ≥ arccosh(1 + 2/l²)`), whatever the number of sites enters through the product.
But at one loop the flux-to-vacuum ratio is exactly `1`: the splitting of the flux sectors is not a determinant effect but a tunnelling, at most
`e^{−βδ}` against a weight polynomial in `1/β`. So the open step of the mass gap (flux against vacuum in one doubling, as the box grows) is about the
tunnelling rate `δ` and how it behaves with the size, beyond every Gaussian determinant.

**Not here.** The gap on `ℝ⁴`. The value of `δ` (from compactness in `Z1_small`, not computed) and its dependence on `l`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneLoop

open Matrix Real Finset Filter Topology RH.TwistedTorus

/-- **One eigenvalue: the purity is `((yᵗ − 1)/(yᵗ + 1))²`.** -/
theorem circ_purity {t : ℕ} (ht : 0 < t) {α y : ℝ} (hy : 1 < y) (h : y ^ 2 + 1 = y * (α + 2)) :
    (circ t α).det ^ 2 / (circ (2 * t) α).det = ((y ^ t - 1) / (y ^ t + 1)) ^ 2 := by
  have hy0 : 0 < y := by linarith
  rw [det_circ ht hy0 h, det_circ (by omega) hy0 h]
  have e : y ^ (2 * t) = (y ^ t) ^ 2 := by rw [← pow_mul, mul_comm]
  have h1 : 1 < y ^ t := one_lt_pow₀ hy ht.ne'
  rw [e]
  generalize y ^ t = z at h1 ⊢
  have hz0 : z ≠ 0 := by linarith
  have hz1 : z - 1 ≠ 0 := by linarith
  have hz2 : z + 1 ≠ 0 := by linarith
  have e2 : z ^ 2 - 1 = (z - 1) * (z + 1) := by ring
  rw [e2]
  field_simp

/-- The root `y > 1` of `y² + 1 = y(α + 2)` for `α > 0`. -/
def yOf (α : ℝ) : ℝ := if h : 0 < α then Classical.choose (exists_root_y h) else 2

theorem yOf_spec {α : ℝ} (h : 0 < α) : 1 < yOf α ∧ yOf α ^ 2 + 1 = yOf α * (α + 2) := by
  rw [yOf, dif_pos h]
  obtain ⟨h1, h2⟩ := Classical.choose_spec (exists_root_y h)
  exact ⟨by have := sqrt_pos.2 h; linarith, h2⟩

section

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **The purity of a slice Laplacian, exactly.** -/
theorem lap_purity_exact {t : ℕ} (ht : 0 < t) {A : Matrix Y Y ℝ} (hA : A.PosDef) :
    (lap t A).det ^ 2 / (lap (2 * t) A).det =
      ∏ i, ((yOf (hA.isHermitian.eigenvalues i) ^ t - 1) / (yOf (hA.isHermitian.eigenvalues i) ^ t + 1)) ^ 2 := by
  rw [det_lap t hA.isHermitian, det_lap (2 * t) hA.isHermitian, ← prod_pow, ← prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  obtain ⟨h1, h2⟩ := yOf_spec (hA.eigenvalues_pos i)
  exact circ_purity ht h1 h2

/-- Each factor is below `1` and tends to `1` with the time. -/
theorem factor_bounds {t : ℕ} (ht : 0 < t) {y : ℝ} (hy : 1 < y) :
    0 < ((y ^ t - 1) / (y ^ t + 1)) ^ 2 ∧ ((y ^ t - 1) / (y ^ t + 1)) ^ 2 < 1 ∧
      1 - 4 / y ^ t ≤ ((y ^ t - 1) / (y ^ t + 1)) ^ 2 := by
  have h1 : 1 < y ^ t := one_lt_pow₀ hy ht.ne'
  set z := y ^ t with hz
  have hz0 : 0 < z := by linarith
  have hq : 0 < (z - 1) / (z + 1) := div_pos (by linarith) (by linarith)
  have hq1 : (z - 1) / (z + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  refine ⟨by positivity, by nlinarith, ?_⟩
  rw [div_pow, le_div_iff₀ (by positivity)]
  rw [show 1 - 4 / z = (z - 4) / z by field_simp]
  rw [div_mul_eq_mul_div, div_le_iff₀ hz0]
  nlinarith [sq_nonneg (z - 1), sq_nonneg z]

end

/-- **The twisted box's purity, exactly**: the product over the three colours and their eigenvalues. -/
theorem det_purity_exact {t a l : ℕ} [NeZero t] [NeZero a] [NeZero l] :
    detB t a l ^ 2 / detB (2 * t) a l =
      ∏ c : Fin 3, ∏ i, ((yOf ((Am_pos (a := a) (l := l) c).isHermitian.eigenvalues i) ^ t - 1) /
        (yOf ((Am_pos (a := a) (l := l) c).isHermitian.eigenvalues i) ^ t + 1)) ^ 2 := by
  rw [detB, detB, ← prod_pow, ← prod_div_distrib]
  exact prod_congr rfl fun c _ => lap_purity_exact (NeZero.pos t) (Am_pos c)

/-- **The two flux sectors have the same one-loop limit.** -/
theorem sectors_one_loop {t a l : ℕ} [NeZero t] [NeZero a] [NeZero l] :
    Tendsto (fun β => wS β ^ Fintype.card (BX t a l) * Zs l β 1 t a) atTop
        (𝓝 ((√(2 * π) ^ 12) ^ Fintype.card (BX t a l) / detB t a l)) ∧
      Tendsto (fun β => wS β ^ Fintype.card (BX t a l) * Zs l β (-1) t a) atTop
        (𝓝 ((√(2 * π) ^ 12) ^ Fintype.card (BX t a l) / detB t a l)) :=
  ⟨sector_limit (by norm_num), sector_limit (by norm_num)⟩

/-- **The flux splitting is a tunnelling**: at most `e^{−βδ}`. -/
theorem tunnelling {t a l : ℕ} [NeZero t] [NeZero a] [NeZero l] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β, 0 ≤ β →
      0 ≤ Zs l β 1 t a - Zs l β (-1) t a ∧ Zs l β 1 t a - Zs l β (-1) t a ≤ exp (-(β * δ)) := by
  obtain ⟨δ, hδ, h⟩ := Z1_small (t := t) (a := a) (l := l)
  refine ⟨δ, hδ, fun β hβ => ?_⟩
  have ht : 1 ≤ t := NeZero.one_le
  have e : Zs l β 1 t a - Zs l β (-1) t a = Z1 l β t a := by
    rw [Zs_eq β (by norm_num) ht, Zs_eq β (by norm_num) ht]; ring
  rw [e]; exact h β hβ

/-- **On the one-loop scale the splitting vanishes.** -/
theorem tunnelling_relative {t a l : ℕ} [NeZero t] [NeZero a] [NeZero l] :
    Tendsto (fun β => wS β ^ Fintype.card (BX t a l) * (Zs l β 1 t a - Zs l β (-1) t a)) atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := sectors_one_loop (t := t) (a := a) (l := l)
  have := h1.sub h2
  rw [sub_self] at this
  exact this.congr fun β => by ring

end RH.OneLoop
