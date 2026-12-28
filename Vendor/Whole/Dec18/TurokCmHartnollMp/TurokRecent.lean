import Vendor.Whole.Dec18.TurokCmHartnollMp.FriedmannBilliard

/-!
# Turok's recent papers on the record's one quadratic

Hartnoll–Yang's two conformal weights and Boyle–Turok's two turning points are the two roots of one quadratic
(`RH.HartnollTurok`, `RH.FriedmannBilliard`). Turok's recent papers were read with their numbered equations:
arXiv:2609.11750 (quadratic gravity), arXiv:2608.12210 (the four-derivative scalar), arXiv:2607.00096 (ghost parity),
arXiv:2606.18128 (the free boundary), arXiv:2509.09346 (the fixed point) and arXiv:2412.09558 (black mirrors). The
statements here are the ones about that quadratic: its discriminant, its two roots, its double root, and the swap.

* **The discriminant.**
  - `cubic_vertex` (2608.12210 eq. 5, 7): on `p₃ = −p₁ − p₂` the cubic vertex of the four-derivative scalar is
    `2(p₁·p₂)² − 2p₁²p₂²`, half the discriminant `(3κ)² − 4λr` of the form with `λ = p₁²`, `3κ = 2p₁·p₂`, `r = p₂²`.
  - `beta_dewitt`, `dewitt_disc`: Hartnoll–Yang's exponents lie on the hyperboloid `β₁β₂ + β₂β₃ + β₃β₁ = s²` (their
    eq. 2–4), and in Turok's parameters that quadratic is minus the discriminant.
* **The two roots carry opposite signs.**
  - `two_pole`, `ghost_pole` (2609.11750 eq. 58, 64): `1/((X − α)(X − β))` is the difference of the two poles; for
    `k²(k² + M²)` these are the graviton and the ghost.
  - `ghost_swap` (2607.00096 eq. 15, 16): the ghost symmetry carries `Ω = e^{λφ}/λ` to the other null field.
* **The double root is the perfect square.**
  - `perfect_square_line` (2608.12210 eq. 3, 49, 72): `−½(X + λY)²` is the line `λ₃ = −λ`, `λ₄ = −½λ₃²`.
  - `mirror_coordinate` (2412.09558 eq. 2, 3, 25): with `r = 2m(1 + (σ/4m)²)` the horizon function is
    `(2m/r)(σ/4m)²`, a perfect square in `σ`, and the mirror `σ ↦ −σ` fixes the horizon.
  - `mirror_radial` (eq. 44): the mirror's radial equation is the record's horizon function `kerrDelta m q r` minus
    `Λr⁴`, and at `m = 0` it is the Friedmann polynomial `turning (−Λ) (−⅓) q²` at `A = r²`.
  - `mirror_period` (eq. 20): for Kerr, `2(r₊² + a²)/Δ′(r₊) = 2M r₊/(r₊ − M)`.
* **The free boundary against the billiard** (2606.18128).
  - `radiation_free` (eq. 8), `power_law_free` (eq. 6, 17), `free_iff_w`: `K μ̄ = α t^{3α − 1}` tends to zero when
    `3α > 1`, which is `w < 1`.
  - `kasner_not_free` (eq. 9): for Kasner exponents with sum one, `K μ̄ = pᵢ` for every `t`, and some `pᵢ` is not
    zero, with `K` and `μ̄` entered by hand. Turok's condition excludes the epochs of Hartnoll–Yang's billiard, which is the
    paper's own claim and is proved from the metric in `RH.FreeBoundary.epoch_not_free`; it excludes more than the billiard,
    since the stiff isotropic universe sits on the same edge `∑ p = 1` (`RH.FreeBoundary.stiff_not_free`).
-/

set_option autoImplicit false

namespace RH.TurokRecent

open RH.Vesica (β₁ β₂ β₃)
open RH.SheetSwap (turning)

/-! ## 1. The four-derivative scalar (arXiv:2608.12210) -/

/-- **The cubic vertex is half a discriminant** (eq. 5, 7). For a symmetric bilinear form `B` and `p₃ = −p₁ − p₂`:
`p₁·p₂ p₃² + p₁·p₃ p₂² + p₂·p₃ p₁² = 2(p₁·p₂)² − 2p₁²p₂² = ((2p₁·p₂)² − 4p₁²p₂²)/2`. -/
theorem cubic_vertex {V : Type*} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hB : ∀ x y, B x y = B y x)
    (p₁ p₂ : V) :
    B p₁ p₂ * B (-p₁ - p₂) (-p₁ - p₂) + B p₁ (-p₁ - p₂) * B p₂ p₂ + B p₂ (-p₁ - p₂) * B p₁ p₁ =
        2 * B p₁ p₂ ^ 2 - 2 * (B p₁ p₁ * B p₂ p₂) ∧
      2 * B p₁ p₂ ^ 2 - 2 * (B p₁ p₁ * B p₂ p₂) = ((2 * B p₁ p₂) ^ 2 - 4 * B p₁ p₁ * B p₂ p₂) / 2 := by
  refine ⟨?_, by ring⟩
  simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply]
  rw [hB p₂ p₁]
  ring

/-- **The perfect square is a line in the two couplings** (eq. 3, 49, 72): `−½(X + λY)² = −½X² + λ₃ XY + λ₄ Y²` with
`λ₃ = −λ` and `λ₄ = −½λ₃²`. -/
theorem perfect_square_line (X Y lam : ℝ) :
    -(1 / 2) * (X + lam * Y) ^ 2 = -(1 / 2) * X ^ 2 + -lam * (Y * X) + -(1 / 2) * (-lam) ^ 2 * Y ^ 2 := by
  ring

/-! ## 2. Ghost parity (arXiv:2607.00096, arXiv:2609.11750) -/

/-- **The ghost symmetry exchanges the two null fields** (2607.00096 eq. 15, 16): with `W = □φ + λ(∂φ)² > 0`, the
image `φ′ = −φ + λ⁻¹ ln W` has `e^{λφ′}/λ = e^{−λφ} W/λ`. -/
theorem ghost_swap {lam φ W : ℝ} (hl : lam ≠ 0) (hW : 0 < W) :
    Real.exp (lam * (-φ + Real.log W / lam)) / lam = Real.exp (-(lam * φ)) * W / lam := by
  have h : lam * (-φ + Real.log W / lam) = -(lam * φ) + Real.log W := by
    field_simp
  rw [h, Real.exp_add, Real.exp_log hW]

/-- **The two roots of a quadratic enter its inverse with opposite signs**:
`1/((X − α)(X − β)) = (1/(α − β))(1/(X − α) − 1/(X − β))`. -/
theorem two_pole {X α β : ℝ} (hα : X ≠ α) (hβ : X ≠ β) (hαβ : α ≠ β) :
    1 / ((X - α) * (X - β)) = 1 / (α - β) * (1 / (X - α) - 1 / (X - β)) := by
  have h1 : X - α ≠ 0 := sub_ne_zero.2 hα
  have h2 : X - β ≠ 0 := sub_ne_zero.2 hβ
  have h3 : α - β ≠ 0 := sub_ne_zero.2 hαβ
  field_simp
  ring

/-- **The graviton and the ghost** (2609.11750 eq. 58, 64): `1/(k²(k² + M²)) = (1/M²)(1/k² − 1/(k² + M²))`. -/
theorem ghost_pole {k2 M2 : ℝ} (hk : k2 ≠ 0) (hM : M2 ≠ 0) (hkM : k2 + M2 ≠ 0) :
    1 / (k2 * (k2 + M2)) = 1 / M2 * (1 / k2 - 1 / (k2 + M2)) := by
  field_simp
  ring

/-! ## 3. The free boundary (arXiv:2606.18128) -/

/-- Eq. 8: for radiation, `a = t^{1/2}`, `K = 1/(2t)`, `μ̄ = t^{3/2}`: `K μ̄ = ½ t^{1/2}`. -/
theorem radiation_free {t : ℝ} (ht : 0 < t) : 1 / (2 * t) * t ^ (3 / 2 : ℝ) = 1 / 2 * t ^ (1 / 2 : ℝ) := by
  have h : t ^ (3 / 2 : ℝ) = t * t ^ (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht, Real.rpow_one]
  rw [h]
  field_simp

/-- **A power law satisfies the free boundary condition when `3α > 1`** (eq. 6, 17): `α t^{3α − 1} → 0` as
`t ↓ 0`. -/
theorem power_law_free {α : ℝ} (h : 1 < 3 * α) :
    Filter.Tendsto (fun t : ℝ => α * t ^ (3 * α - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have he : 0 < 3 * α - 1 := by linarith
  have h0 : Filter.Tendsto (fun t : ℝ => t ^ (3 * α - 1)) (nhds 0) (nhds 0) := by
    have := (Real.continuous_rpow_const he.le).tendsto 0
    rwa [Real.zero_rpow he.ne'] at this
  have h1 := (h0.const_mul α).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa using h1

/-- With `α = 2/(3(1 + w))` and `w > −1`, the condition `3α > 1` is `w < 1`. -/
theorem free_iff_w {w : ℝ} (hw : -1 < w) : 1 < 3 * (2 / (3 * (1 + w))) ↔ w < 1 := by
  have h : 0 < 1 + w := by linarith
  rw [show 3 * (2 / (3 * (1 + w))) = 2 / (1 + w) by field_simp, lt_div_iff₀ h]
  constructor <;> intro h' <;> linarith

/-- **Kasner does not** (eq. 9): for exponents with `p₁ + p₂ + p₃ = 1`, `K μ̄ = (pᵢ/t) t^{p₁ + p₂ + p₃} = pᵢ` for
every `t > 0`, and some `pᵢ` is not zero. This is the component identity: `K` and `μ̄` are entered by hand and the failed limit
is not stated. From the metric, with the limit, it is `RH.FreeBoundary.epoch_not_free`; a power law is free exactly when
`∑ p > 1` (`RH.FreeBoundary.kasner_free_iff`). -/
theorem kasner_not_free {p₁ p₂ p₃ : ℝ} (hp : p₁ + p₂ + p₃ = 1) :
    (∀ t : ℝ, 0 < t → ∀ p : ℝ, p / t * t ^ (p₁ + p₂ + p₃) = p) ∧ (p₁ ≠ 0 ∨ p₂ ≠ 0 ∨ p₃ ≠ 0) := by
  constructor
  · intro t ht p
    rw [hp, Real.rpow_one]
    field_simp
  · by_contra h
    have h1 : p₁ = 0 := by
      by_contra h1
      exact h (Or.inl h1)
    have h2 : p₂ = 0 := by
      by_contra h2
      exact h (Or.inr (Or.inl h2))
    have h3 : p₃ = 0 := by
      by_contra h3
      exact h (Or.inr (Or.inr h3))
    rw [h1, h2, h3] at hp
    norm_num at hp

/-- **Hartnoll–Yang's exponents lie on a hyperboloid** (their eq. 2–4): `β₁β₂ + β₂β₃ + β₃β₁ = s²`. -/
theorem beta_dewitt {s x y : ℝ} (hy : y ≠ 0) :
    β₁ s x y * β₂ s x y + β₂ s x y * β₃ s x y + β₃ s x y * β₁ s x y = s ^ 2 := by
  unfold β₁ β₂ β₃
  field_simp
  ring

/-- In Turok's parameters the same quadratic is minus the discriminant:
`3κ(2λ − 3κ) + (2λ − 3κ)(2r − 3κ) + (2r − 3κ)3κ = 4λr − (3κ)²`. -/
theorem dewitt_disc (lam κ r : ℝ) :
    3 * κ * (2 * lam - 3 * κ) + (2 * lam - 3 * κ) * (2 * r - 3 * κ) + (2 * r - 3 * κ) * (3 * κ) =
      4 * lam * r - (3 * κ) ^ 2 := by
  ring

/-! ## 4. Black mirrors (arXiv:2412.09558) -/

/-- **The mirror coordinate** (eq. 2, 3, 25): with `r(σ) = 2m(1 + (σ/4m)²)`, `1 − 2m/r = (2m/r)(σ/4m)²`, and
`r(−σ) = r(σ)`. -/
theorem mirror_coordinate {m : ℝ} (hm : 0 < m) (σ : ℝ) :
    1 - 2 * m / (2 * m * (1 + (σ / (4 * m)) ^ 2)) =
        2 * m / (2 * m * (1 + (σ / (4 * m)) ^ 2)) * (σ / (4 * m)) ^ 2 ∧
      2 * m * (1 + (-σ / (4 * m)) ^ 2) = 2 * m * (1 + (σ / (4 * m)) ^ 2) := by
  have h : (1 + (σ / (4 * m)) ^ 2) ≠ 0 := by positivity
  constructor
  · field_simp
    ring
  · ring

/-- **The mirror's radial equation is the horizon function** (eq. 44): `r²(1 − 2m/r + q²/r² − Λr²)` is
`kerrDelta m q r − Λr⁴`, and it is Turok's Friedmann polynomial `turning (−Λ) (−⅓) q²` at `A = r²` minus `2mr`. -/
theorem mirror_radial {r : ℝ} (hr : r ≠ 0) (m q Λ : ℝ) :
    r ^ 2 * (1 - 2 * m / r + q ^ 2 / r ^ 2 - Λ * r ^ 2) = RH.HeckeHoles.kerrDelta m q r - Λ * r ^ 4 ∧
      r ^ 2 * (1 - 2 * m / r + q ^ 2 / r ^ 2 - Λ * r ^ 2) = turning (-Λ) (-(1 / 3)) (q ^ 2) (r ^ 2) - 2 * m * r := by
  unfold RH.HeckeHoles.kerrDelta turning
  constructor
  · field_simp
  · field_simp
    ring

/-- **The mirror's period for Kerr** (eq. 20 with `Ξ = 1`, `Δ = r² − 2Mr + a²`): `2(r₊² + a²)/Δ′(r₊)` is
`2M r₊/(r₊ − M)`. -/
theorem mirror_period {M a : ℝ} (h : a < M) (ha : 0 < a) :
    2 * (RH.KerrComplexTime.rp M a ^ 2 + a ^ 2) / (2 * RH.KerrComplexTime.rp M a - 2 * M) =
      2 * M * RH.KerrComplexTime.rp M a / (RH.KerrComplexTime.rp M a - M) := by
  have hgt := RH.KerrComplexTime.rp_gt_rm h ha
  have hs := RH.KerrComplexTime.rp_add_rm (M := M) (a := a)
  have hd : RH.KerrComplexTime.rp M a - M ≠ 0 := by
    intro h0
    linarith
  rw [RH.KerrComplexTime.rp_sq_add h.le ha.le]
  field_simp

end RH.TurokRecent
