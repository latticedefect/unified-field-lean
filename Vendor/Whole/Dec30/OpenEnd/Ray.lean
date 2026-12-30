import Vendor.Whole.Dec30.OpenEnd.Echo
import Vendor.Whole.Dec14.HeckeGauge.HeckeGauge
import Vendor.Whole.Dec25.HoleComplexTime.HeatAndSpin
import Vendor.Nov01.Scattering

/-!
# The echo off Serre's ray is the scattering matrix of `𝔽_q(t)`: `S(s) = ξ(2s − 1)/ξ(2s)`

Tom, 2026-12-30: "the scattering and the feynman", "get it into lean and see how it connects".

The tree of `PGL₂` over `𝔽_q((1/t))` is `(q + 1)`-regular. Divided by `GL₂(𝔽_q[t])` it becomes a ray `Λ₀, Λ₁, Λ₂, …` (Nagao;
Serre, *Trees*, II.1.6): the `q + 1` neighbours of `Λ₀` all lie over `Λ₁`, and for `k ≥ 1` the vertex `Λₖ` has `q` neighbours over
`Λₖ₋₁` and one over `Λₖ₊₁`. A function on the tree that the group does not move is a function `g` on the ray, and the Hecke
operator (sum over neighbours) is `SerreRay`: `E g₀ = (q + 1) g₁`, `E gₖ₊₁ = q gₖ + gₖ₊₂`.

* `serre_rescale`: with `t² = q` and `gₖ = tᵏ fₖ`, these are the equations of `Echo.lean`'s open network with one cell, no hops
  inside it (`H = 0`), the hop `κ = (q + 1) t` from the cell to the end and the hop `t` along the end. **The ray is a one-cell
  network with one open end.** `D_ray`: its determinant is `D(w) = E − (q + 1) t w`.
* **`ray_echo`**: every wave of the ray has the echo `S (1 − q z²) = q − z²` (from `RH.OpenEnd.echo`). `ray_wave`: it exists.
* `ray_serre`, `serre_unique`: `gₖ = tᵏ (z⁻ᵏ + S zᵏ)` is the eigenfunction of the Hecke operator on the ray at `E = t (z + z⁻¹)`,
  and every eigenfunction is a multiple of it. **`ray_constant_term`**, **`ray_eisenstein`**: at `t = q^{1/2}`, `z = q^{1/2 − s}`
  it is `(qˢ)ᵏ + S (q^{1−s})ᵏ = yˢ + S y^{1−s}` with `y = qᵏ`, the shape of the constant term of the Eisenstein series on the
  modular surface (`RH.Paths.Scattering.eisensteinE_constantTerm_vendored`: `∫₀¹ E(x + iy, s) dx = yˢ + φ(s) y^{1−s}`).
* `zetaFq`, `xiFq`: the zeta function of `𝔽_q(t)`, `ζ(w) = 1/((1 − q^{−w})(1 − q^{1−w}))`, and its completion
  `ξ(w) = q^{−w} ζ(w)`. `zetaFq_heat`: `ζ(w) = 1/(heat(q^w) · heat(q^{w−1}))`, the heats of `RH.HoleComplexTime.heatC`
  (Riemann's `ζ` is `∏ₚ 1/heat(pˢ)`, `RH.HoleComplexTime.zeta_is_heat`). `xiFq_one_sub`: `ξ(1 − w) = ξ(w)`, for every `w`.
* **`ray_zeta`**: `(q − z²)/(1 − q z²) = ξ(2s − 1)/ξ(2s) = q ζ(2s − 1)/ζ(2s)` at `z = q^{1/2 − s}`. The echo of the ray is
  `rayPhi q s = ξ(2s − 1)/ξ(2s)`, the same formula as `RH.Paths.Scattering.phi s = Λ(2s − 1)/Λ(2s)` with `ξ` in place of `Λ`.
* `rayPhi_one_sub`: `S(1 − s) = S(s)⁻¹`, unconditionally (as `RH.Paths.Scattering.phi_one_sub_vendored`). `ray_half`:
  `S = −1` at `z = 1` (as `RH.Paths.Scattering.tendsto_phi_half_vendored`). **`ray_unit`**, `rayPhi_unit`: `|S| = 1` on
  `Re s = ½` (from `RH.OpenEnd.echo_unit`; as `RH.Paths.Scattering.norm_phi_critical_vendored`). `ray_photon`: the bound state
  at `z = t⁻¹`, `E = q + 1`, is the pole of `S` at `s = 1`, and its wave is constant on the tree.
* `ray_echo_heat`: `S = −z⁻² heat(q z⁻²)/heat(q z²)`, a ratio of two heats at mirror points.
* `norm_ray_den_sq`: `|1 − q e^{2iθ}|² = q² letter(1/q, θ)`. **`ray_plancherel`**: the Hecke angle law (Kesten–McKay) is
  `μ_q(θ) = Haar(θ) (1 + 1/q) q² / |1 − q e^{2iθ}|²`; **`ray_plancherel_D`**: `= Haar(θ)(1 + 1/q) q³ / |D(e^{iθ})|²`. The
  Plancherel law is Haar's measure over the squared size of the echo's determinant. `ray_km`: the Kazakov–Migdal determinant on
  one loop at fugacity `1/q` (`RH.HeckeGauge.km_loop_det`) is `((1 − 1/q)² |1 − q e^{2iθ}|²/q²)²`.
* `two_echoes`: the ray and the modular surface, side by side: both echoes have `S(1 − s) = S(s)⁻¹` and `|S| = 1` on
  `Re s = ½`.

**What it teaches.** The scattering matrix of the function field `𝔽_q(t)` is the echo of a one-cell network with one open end,
and nothing more: `S = −D(z⁻¹)/D(z)` with `D(w) = E − (q + 1) t w`. Its pole at `s = 1` is the network's bound state (the constant
function, the vacuum of `RH.OpenEnd.photon_bound`), its functional equation is the mirror `z ↔ z⁻¹`, its size one on `Re s = ½` is
`det (conj A) = conj (det A)`, and `1/|D|²` is the Hecke angle law. These are the Harish-Chandra `c`-function facts for the tree
(`S = c(z⁻¹)/c(z)`, Plancherel `= 1/|c|²`), here read off `Echo.lean`'s determinant.

**Triviality check.** Each statement is a short computation: `D_ray` is a `1 × 1` determinant, `ray_zeta` is algebra in
`Y = q^{−2s}`, `ray_plancherel` is `norm_heatC_sq` rewritten. The function-field Eisenstein series and its scattering matrix are
classical (Harder; for the tree, Efrat and Lubotzky). What is ours is the reading: the ray is a case of `Echo.lean`, so the
function field's `φ`, the Hecke angle law, the heats of `HeatAndSpin` and the Kazakov–Migdal letter are one determinant.

What is not here: the Eisenstein series as a sum over the group (only its restriction to the ray, as the unique eigenfunction
with this leading term), and genus above `0` (where `ζ` has zeros and `S` has poles off `Re s = 1`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenEnd

open Matrix

/-! ## The ray is a one-cell network with one open end -/

/-- **The ray's determinant**: one cell, no hops inside, `D(w) = E − κ w`. -/
theorem D_ray (κ E w : ℂ) : D (0 : Matrix Unit Unit ℂ) () κ E w = E - κ * w := by
  rw [D, det_unique]
  simp [A, P]

/-- **The echo of the ray**: every wave of the ray, with the hop `(q + 1) t` into the end, has `S (1 − q z²) = q − z²`. -/
theorem ray_echo {q t z S : ℂ} {ψ : Unit → ℂ} (ht : t ≠ 0) (hz : z ≠ 0)
    (h : Wave (0 : Matrix Unit Unit ℂ) () ((q + 1) * t) (t * (z + z⁻¹)) z 1 S ψ) :
    S * (1 - q * z ^ 2) = q - z ^ 2 := by
  have e := echo h
  rw [D_ray, D_ray] at e
  have hw : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  have h0 : t * (S * (1 - q * z ^ 2) - (q - z ^ 2)) = 0 := by
    linear_combination z * e - (t * S - t * q) * hw
  exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left ht)

/-- **The ray's wave**: away from `q z² = 1`, one unit sent in comes back as `(q − z²)/(1 − q z²)`. -/
theorem ray_wave {q t z : ℂ} (hz : z ≠ 0) (hd : 1 - q * z ^ 2 ≠ 0) :
    Wave (0 : Matrix Unit Unit ℂ) () ((q + 1) * t) (t * (z + z⁻¹)) z 1 ((q - z ^ 2) / (1 - q * z ^ 2))
      (fun _ => 1 + (q - z ^ 2) / (1 - q * z ^ 2)) := by
  refine ⟨rfl, fun i => ?_⟩
  rw [if_pos (Subsingleton.elim i ()), zero_mulVec, Pi.zero_apply, zero_add]
  have hS : (q - z ^ 2) / (1 - q * z ^ 2) * (1 - q * z ^ 2) = q - z ^ 2 := div_mul_cancel₀ _ hd
  have hw : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  linear_combination t * z⁻¹ * hS - (t * z - q * t * ((q - z ^ 2) / (1 - q * z ^ 2)) * z) * hw

/-! ## Serre's ray -/

/-- **The Hecke operator on Serre's ray** at the eigenvalue `E`: `E g₀ = (q + 1) g₁` and `E gₖ₊₁ = q gₖ + gₖ₊₂`. -/
def SerreRay (q E : ℂ) (g : ℕ → ℂ) : Prop :=
  E * g 0 = (q + 1) * g 1 ∧ ∀ k, E * g (k + 1) = q * g k + g (k + 2)

/-- **Serre's ray is the open network**: with `gₖ = tᵏ fₖ`, `t² = q`, the ray's equations are the cell's equation with the hop
`(q + 1) t` and the end's equations with the hop `t`. -/
theorem serre_rescale {q t E : ℂ} (ht : t ^ 2 = q) (ht0 : t ≠ 0) (f : ℕ → ℂ) :
    SerreRay q E (fun k => t ^ k * f k) ↔
      (E * f 0 = (q + 1) * t * f 1 ∧ ∀ k, E * f (k + 1) = t * f k + t * f (k + 2)) := by
  unfold SerreRay
  simp only [pow_zero, one_mul, pow_one]
  refine and_congr ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩ (forall_congr' fun k => ?_)
  constructor
  · intro h
    apply mul_left_cancel₀ (pow_ne_zero (k + 1) ht0)
    linear_combination h - t ^ k * f k * ht
  · intro h
    linear_combination t ^ (k + 1) * h + t ^ k * f k * ht

/-- **The eigenfunction on the ray**: with the echo `S`, `gₖ = tᵏ (z⁻ᵏ + S zᵏ)` is an eigenfunction of the Hecke operator on
Serre's ray at `E = t (z + z⁻¹)`. -/
theorem ray_serre {q t z S : ℂ} (ht : t ^ 2 = q) (ht0 : t ≠ 0) (hz : z ≠ 0) (hS : S * (1 - q * z ^ 2) = q - z ^ 2) :
    SerreRay q (t * (z + z⁻¹)) (fun k => t ^ k * (z⁻¹ ^ k + S * z ^ k)) := by
  rw [serre_rescale ht ht0]
  refine ⟨?_, fun k => ?_⟩
  · have hw : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
    simp only [pow_zero, pow_one, mul_one]
    linear_combination t * z⁻¹ * hS - (t * z - q * t * S * z) * hw
  · have e := lead_wave (t := t) (a := 1) (b := S) hz k
    linear_combination e

/-- **An eigenfunction on the ray is fixed by its value at `Λ₀`.** -/
theorem serre_unique {q E : ℂ} (hq : q + 1 ≠ 0) {g h : ℕ → ℂ} (hg : SerreRay q E g) (hh : SerreRay q E h)
    (h0 : g 0 = h 0) : g = h := by
  have key : ∀ k, g k = h k ∧ g (k + 1) = h (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨h0, ?_⟩
      have e : (q + 1) * (g 1 - h 1) = 0 := by linear_combination hh.1 - hg.1 + E * h0
      exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left hq)
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have e1 := hg.2 k
      have e2 := hh.2 k
      linear_combination e2 - e1 + E * ih.2 - q * ih.1
  funext k
  exact (key k).1

/-- **In the variable `s`**: at `t = q^{1/2}`, `z = q^{1/2 − s}` the eigenfunction is `(qˢ)ᵏ + S (q^{1−s})ᵏ`, that is
`yˢ + S y^{1−s}` with `y = qᵏ`. -/
theorem ray_constant_term {q s S : ℂ} (hq : q ≠ 0) (k : ℕ) :
    (q ^ ((1 : ℂ) / 2)) ^ k * ((q ^ ((1 : ℂ) / 2 - s))⁻¹ ^ k + S * (q ^ ((1 : ℂ) / 2 - s)) ^ k) =
      (q ^ s) ^ k + S * (q ^ (1 - s)) ^ k := by
  have h1 : q ^ ((1 : ℂ) / 2) * (q ^ ((1 : ℂ) / 2 - s))⁻¹ = q ^ s := by
    rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ hq]
    congr 1
    ring
  have h2 : q ^ ((1 : ℂ) / 2) * q ^ ((1 : ℂ) / 2 - s) = q ^ (1 - s) := by
    rw [← Complex.cpow_add _ _ hq]
    congr 1
    ring
  rw [← h1, ← h2, mul_pow, mul_pow]
  ring

theorem sqrt_sq_cpow (q : ℂ) : (q ^ ((1 : ℂ) / 2)) ^ 2 = q := by
  rw [← Complex.cpow_nat_mul]
  norm_num

/-! ## The zeta function of `𝔽_q(t)` -/

/-- The zeta function of `𝔽_q(t)`: `ζ(w) = 1/((1 − q^{−w})(1 − q^{1−w}))`. -/
def zetaFq (q w : ℂ) : ℂ := ((1 - q ^ (-w)) * (1 - q ^ (1 - w)))⁻¹

/-- Its completion (genus `0`): `ξ(w) = q^{−w} ζ(w)`. -/
def xiFq (q w : ℂ) : ℂ := q ^ (-w) * zetaFq q w

/-- **The zeta function of `𝔽_q(t)` is two inverse heats**: `ζ(w) = 1/(heat(q^w) · heat(q^{w−1}))`, the place at infinity and
the whole affine line. -/
theorem zetaFq_heat (q w : ℂ) :
    zetaFq q w = (RH.HoleComplexTime.heatC (q ^ w) * RH.HoleComplexTime.heatC (q ^ (w - 1)))⁻¹ := by
  rw [zetaFq, RH.HoleComplexTime.heatC, RH.HoleComplexTime.heatC, ← Complex.cpow_neg, ← Complex.cpow_neg, neg_sub]

theorem cpow_ne_zero' {q : ℂ} (hq : q ≠ 0) (w : ℂ) : q ^ w ≠ 0 := fun h =>
  hq ((Complex.cpow_eq_zero_iff q w).1 h).1

/-- **The functional equation of `𝔽_q(t)`**: `ξ(1 − w) = ξ(w)`, for every `w`. -/
theorem xiFq_one_sub {q : ℂ} (hq : q ≠ 0) (w : ℂ) : xiFq q (1 - w) = xiFq q w := by
  set X := q ^ w with hX
  have hX0 : X ≠ 0 := cpow_ne_zero' hq w
  have a1 : q ^ (-(1 - w)) = X * q⁻¹ := by
    rw [show -(1 - w) = w + -1 by ring, Complex.cpow_add _ _ hq, Complex.cpow_neg_one]
  have a2 : q ^ (1 - (1 - w)) = X := by rw [show (1 : ℂ) - (1 - w) = w by ring]
  have a3 : q ^ (-w) = X⁻¹ := Complex.cpow_neg q w
  have a4 : q ^ (1 - w) = q * X⁻¹ := by
    rw [show (1 : ℂ) - w = 1 + -w by ring, Complex.cpow_add _ _ hq, Complex.cpow_one, Complex.cpow_neg]
  unfold xiFq zetaFq
  rw [a1, a2, a3, a4]
  have e1 : (1 - X * q⁻¹) * (1 - X) = q⁻¹ * ((q - X) * (1 - X)) := by field_simp
  have e2 : (1 - X⁻¹) * (1 - q * X⁻¹) = X⁻¹ ^ 2 * ((q - X) * (1 - X)) := by field_simp; ring
  rw [e1, e2]
  generalize (q - X) * (1 - X) = W
  rw [mul_inv, mul_inv, inv_inv]
  generalize W⁻¹ = Z
  field_simp

/-- **The echo of the ray as a function of `s`**: `S(s) = ξ(2s − 1)/ξ(2s)`. -/
def rayPhi (q s : ℂ) : ℂ := xiFq q (2 * s - 1) / xiFq q (2 * s)

/-- **The ray's echo is the scattering matrix of `𝔽_q(t)`**: at `z = q^{1/2 − s}`,
`(q − z²)/(1 − q z²) = ξ(2s − 1)/ξ(2s) = q ζ(2s − 1)/ζ(2s)`, wherever `q^{1−2s} ≠ 1`. -/
theorem ray_zeta {q s : ℂ} (hq : q ≠ 0) (hd : 1 - q ^ (1 - 2 * s) ≠ 0) :
    (q - (q ^ ((1 : ℂ) / 2 - s)) ^ 2) / (1 - q * (q ^ ((1 : ℂ) / 2 - s)) ^ 2) = rayPhi q s ∧
      rayPhi q s = q * zetaFq q (2 * s - 1) / zetaFq q (2 * s) := by
  set Y := q ^ (-(2 * s)) with hY
  have hY0 : Y ≠ 0 := cpow_ne_zero' hq _
  have hz : (q ^ ((1 : ℂ) / 2 - s)) ^ 2 = q * Y := by
    rw [← Complex.cpow_nat_mul, show ((2 : ℕ) : ℂ) * (1 / 2 - s) = 1 + -(2 * s) by push_cast; ring,
      Complex.cpow_add _ _ hq, Complex.cpow_one]
  have h1 : q ^ (-(2 * s - 1)) = q * Y := by
    rw [show -(2 * s - 1) = 1 + -(2 * s) by ring, Complex.cpow_add _ _ hq, Complex.cpow_one]
  have h2 : q ^ (1 - (2 * s - 1)) = q ^ 2 * Y := by
    rw [show (1 : ℂ) - (2 * s - 1) = 2 + -(2 * s) by ring, Complex.cpow_add _ _ hq, Complex.cpow_two]
  have h3 : q ^ (1 - 2 * s) = q * Y := by
    rw [show (1 : ℂ) - 2 * s = 1 + -(2 * s) by ring, Complex.cpow_add _ _ hq, Complex.cpow_one]
  rw [h3] at hd
  unfold rayPhi xiFq zetaFq
  rw [hz, h1, h2, h3, ← hY]
  clear_value Y
  constructor
  · by_cases h0 : 1 - q ^ 2 * Y = 0
    · have h0' : 1 - q * (q * Y) = 0 := by linear_combination h0
      rw [h0', h0, mul_zero, _root_.inv_zero, mul_zero, zero_div, div_zero]
    · have h0' : 1 - q * (q * Y) ≠ 0 := by intro h; apply h0; linear_combination h
      by_cases hY1 : 1 - Y = 0
      · have : q - q * Y = 0 := by linear_combination q * hY1
        rw [this, hY1, zero_mul, _root_.inv_zero, mul_zero, zero_div, div_zero]
      · field_simp
  · rw [show q * Y * ((1 - q * Y) * (1 - q ^ 2 * Y))⁻¹ = Y * (q * ((1 - q * Y) * (1 - q ^ 2 * Y))⁻¹) by ring,
      mul_div_mul_left _ _ hY0]

/-- **The functional equation of the ray's echo**: `S(1 − s) = S(s)⁻¹`, for every `s`. -/
theorem rayPhi_one_sub {q : ℂ} (hq : q ≠ 0) (s : ℂ) : rayPhi q (1 - s) = (rayPhi q s)⁻¹ := by
  unfold rayPhi
  rw [show 2 * (1 - s) - 1 = 1 - 2 * s by ring, show 2 * (1 - s) = 1 - (2 * s - 1) by ring, xiFq_one_sub hq,
    xiFq_one_sub hq, inv_div]

/-- **At the centre the ray sends back `−1`**: at `z = 1` the echo is `−1`. -/
theorem ray_half {q : ℂ} (hq : q ≠ 1) : (q - 1 ^ 2) / (1 - q * 1 ^ 2) = -1 := by
  have : 1 - q ≠ 0 := sub_ne_zero.2 (Ne.symm hq)
  rw [one_pow, mul_one, div_eq_iff this]
  ring

/-! ## Probability is kept on `Re s = ½` -/

/-- **The ray's echo has size one on the circle** (`RH.OpenEnd.echo_unit` on the one-cell network). -/
theorem ray_unit {q t z : ℂ} (hq : (starRingEnd ℂ) q = q) (ht : (starRingEnd ℂ) t = t) (ht0 : t ≠ 0) (hz : ‖z‖ = 1)
    (hd : 1 - q * z ^ 2 ≠ 0) : ‖(q - z ^ 2) / (1 - q * z ^ 2)‖ = 1 := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  refine echo_unit (H := 0) (c := ()) (κ := (q + 1) * t) (E := t * (z + z⁻¹)) (fun i j => by simp)
    (by rw [map_mul, map_add, map_one, hq, ht]) (energy_real ht hz) hz ?_ (ray_wave hz0 hd)
  rw [D_ray]
  have e : t * (z + z⁻¹) - (q + 1) * t * z = t * z⁻¹ * (1 - q * z ^ 2) := by field_simp; ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero ht0 (inv_ne_zero hz0)) hd

/-- **The ray's echo has size one on `Re s = ½`**, as `|φ(½ + iτ)| = 1` on the modular surface. -/
theorem rayPhi_unit {q : ℝ} (hq : 1 < q) (τ : ℝ) (hd : 1 - (q : ℂ) ^ (1 - 2 * (1 / 2 + τ * Complex.I)) ≠ 0) :
    ‖rayPhi q (1 / 2 + τ * Complex.I)‖ = 1 := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  rw [← (ray_zeta hq0 hd).1]
  have hz : ‖(q : ℂ) ^ ((1 : ℂ) / 2 - (1 / 2 + τ * Complex.I))‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp
  have hd' : 1 - (q : ℂ) * ((q : ℂ) ^ ((1 : ℂ) / 2 - (1 / 2 + τ * Complex.I))) ^ 2 ≠ 0 := by
    intro h
    have h1 : (q : ℂ) * ((q : ℂ) ^ ((1 : ℂ) / 2 - (1 / 2 + τ * Complex.I))) ^ 2 = 1 := by linear_combination -h
    have h2 := congrArg norm h1
    rw [norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_real, norm_one, Real.norm_eq_abs,
      abs_of_pos (by linarith)] at h2
    linarith
  exact ray_unit (Complex.conj_ofReal q) (Complex.conj_ofReal 1) one_ne_zero hz hd'

/-- **The bound state is the pole at `s = 1`**: at `z = t⁻¹` (`s = 1`) and `E = q + 1` the ray's determinant vanishes, and the
wave, nothing in and one unit out, is constant on the tree. -/
theorem ray_photon {q t : ℂ} (ht : t ^ 2 = q) (ht0 : t ≠ 0) :
    D (0 : Matrix Unit Unit ℂ) () ((q + 1) * t) (t * (t⁻¹ + t⁻¹⁻¹)) t⁻¹ = 0 ∧ t * (t⁻¹ + t⁻¹⁻¹) = q + 1 ∧
      SerreRay q (q + 1) (fun k => t ^ k * (0 * t⁻¹⁻¹ ^ k + 1 * t⁻¹ ^ k)) ∧
      (fun k => t ^ k * (0 * t⁻¹⁻¹ ^ k + 1 * t⁻¹ ^ k)) = fun _ => (1 : ℂ) := by
  have hE : t * (t⁻¹ + t⁻¹⁻¹) = q + 1 := by rw [inv_inv]; field_simp; linear_combination ht
  have hc : (fun k : ℕ => t ^ k * (0 * t⁻¹⁻¹ ^ k + 1 * t⁻¹ ^ k)) = fun _ => (1 : ℂ) := by
    funext k
    rw [zero_mul, zero_add, one_mul, ← mul_pow, mul_inv_cancel₀ ht0, one_pow]
  refine ⟨?_, hE, ?_, hc⟩
  · rw [D_ray, hE]
    field_simp
    ring
  · rw [hc]
    exact ⟨by ring, fun _ => by ring⟩

/-- **The echo is a ratio of two heats at mirror points**: `S = −z⁻² heat(q z⁻²)/heat(q z²)`. -/
theorem ray_echo_heat {q z : ℂ} (hq : q ≠ 0) (hz : z ≠ 0) :
    (q - z ^ 2) / (1 - q * z ^ 2) =
      -(z⁻¹ ^ 2) * RH.HoleComplexTime.heatC (q * z⁻¹ ^ 2) / RH.HoleComplexTime.heatC (q * z ^ 2) := by
  unfold RH.HoleComplexTime.heatC
  by_cases h0 : 1 - q * z ^ 2 = 0
  · have h1 : 1 - (q * z ^ 2)⁻¹ = 0 := by
      have : q * z ^ 2 = 1 := by linear_combination -h0
      rw [this, inv_one, sub_self]
    rw [h0, h1, div_zero, div_zero]
  · have h1 : q * z ^ 2 - 1 ≠ 0 := by intro h; apply h0; linear_combination -h
    field_simp
    ring

/-! ## The Hecke angle law is Haar's measure over `|D|²` -/

open RH.HeckeAngleLaw in
/-- **`|1 − q e^{2iθ}|² = q² · letter(1/q, θ)`**: the echo's denominator on the circle is the Hecke angle law's letter. -/
theorem norm_ray_den_sq {q : ℝ} (hq : q ≠ 0) (θ : ℝ) :
    ‖1 - (q : ℂ) * Complex.exp (2 * θ * Complex.I)‖ ^ 2 = q ^ 2 * letter q⁻¹ θ := by
  set x := (q : ℂ) * Complex.exp (2 * θ * Complex.I) with hx
  have hx0 : x ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hq) (Complex.exp_ne_zero _)
  have e : 1 - x = -x * RH.HoleComplexTime.heatC x := by
    rw [RH.HoleComplexTime.heatC]
    field_simp
    ring
  have hn : ‖Complex.exp (2 * θ * Complex.I)‖ = 1 := by
    rw [show (2 * (θ : ℂ) * Complex.I) = ((2 * θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [e, norm_mul, norm_neg, mul_pow, hx, RH.HoleComplexTime.norm_heatC_sq, norm_mul, hn, mul_one, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, letter]

open RH.HeckeAngleLaw in
/-- **The Hecke angle law over the echo's denominator**: `μ_q(θ) = Haar(θ)(1 + 1/q) q² / |1 − q e^{2iθ}|²`. -/
theorem ray_plancherel {q : ℝ} (hq : 1 < q) (θ : ℝ) :
    plancherel q θ = haar θ * (1 + q⁻¹) * q ^ 2 / ‖1 - (q : ℂ) * Complex.exp (2 * θ * Complex.I)‖ ^ 2 := by
  have hq0 : q ≠ 0 := by linarith
  have hl := letter_pos (abs_inv_lt_one hq) θ
  rw [norm_ray_den_sq hq0, plancherel, law]
  field_simp

open RH.HeckeAngleLaw in
/-- **The Hecke angle law is Haar's measure over `|D|²`**: with `t = √q`, `z = e^{iθ}`, the ray's determinant has
`|D(z)|² = q |1 − q e^{2iθ}|²`, so `μ_q(θ) = Haar(θ)(1 + 1/q) q³ / |D(e^{iθ})|²`. -/
theorem ray_plancherel_D {q : ℝ} (hq : 1 < q) (θ : ℝ) :
    ‖D (0 : Matrix Unit Unit ℂ) () ((q + 1) * (√q : ℝ)) ((√q : ℝ) * (Complex.exp (θ * Complex.I) +
        (Complex.exp (θ * Complex.I))⁻¹)) (Complex.exp (θ * Complex.I))‖ ^ 2 =
        q * ‖1 - (q : ℂ) * Complex.exp (2 * θ * Complex.I)‖ ^ 2 ∧
      plancherel q θ = haar θ * (1 + q⁻¹) * q ^ 3 / ‖D (0 : Matrix Unit Unit ℂ) () ((q + 1) * (√q : ℝ))
        ((√q : ℝ) * (Complex.exp (θ * Complex.I) + (Complex.exp (θ * Complex.I))⁻¹)) (Complex.exp (θ * Complex.I))‖ ^ 2 := by
  have hq0 : q ≠ 0 := by linarith
  set z := Complex.exp (θ * Complex.I) with hzdef
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hzn : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hz2 : z ^ 2 = Complex.exp (2 * θ * Complex.I) := by
    rw [hzdef, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  have hsq : ((√q : ℝ) : ℂ) ^ 2 = q := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  have e : ((√q : ℝ) : ℂ) * (z + z⁻¹) - (q + 1) * ((√q : ℝ) : ℂ) * z =
      ((√q : ℝ) : ℂ) * z⁻¹ * (1 - q * z ^ 2) := by
    field_simp
    ring
  have hD : ‖D (0 : Matrix Unit Unit ℂ) () ((q + 1) * (√q : ℝ)) ((√q : ℝ) * (z + z⁻¹)) z‖ ^ 2 =
      q * ‖1 - (q : ℂ) * Complex.exp (2 * θ * Complex.I)‖ ^ 2 := by
    rw [D_ray, e, norm_mul, norm_mul, norm_inv, hzn, inv_one, mul_one, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (by linarith), hz2]
  refine ⟨hD, ?_⟩
  rw [hD, ray_plancherel hq θ, norm_ray_den_sq hq0]
  have hl := letter_pos (abs_inv_lt_one hq) θ
  field_simp

open RH.HeckeAngleLaw in
/-- **Wilson's vacuum factor on one loop is the echo's denominator**: the Kazakov–Migdal determinant on the one-loop graph at
fugacity `1/q` and holonomy angle `θ` is `((1 − 1/q)² |1 − q e^{2iθ}|²/q²)²`. -/
theorem ray_km {q : ℝ} (hq : q ≠ 0) (θ : ℝ) :
    (RH.IharaKM.kmMass (κ := Fin 2 × Fin 2) RH.HeckeGauge.loopGraph ((q⁻¹ : ℝ) : ℂ) -
        ((q⁻¹ : ℝ) : ℂ) • RH.IharaKM.A RH.HeckeGauge.loopGraph (fun _ => RH.IharaKM.linkAd (RH.HeckeGauge.torus θ))).det =
      (((1 - q⁻¹) ^ 2 * (‖1 - (q : ℂ) * Complex.exp (2 * θ * Complex.I)‖ ^ 2 / q ^ 2)) ^ 2 : ℝ) := by
  have h := RH.HeckeGauge.km_loop_det q⁻¹ θ
  rw [norm_ray_den_sq hq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hq)]
  convert h

/-! ## Two echoes -/

/-- **Two echoes, one law.** The ray of `𝔽_q[t]` and the modular surface: both scattering matrices satisfy
`S(1 − s) = S(s)⁻¹` for every `s` and have size one on `Re s = ½` (for the ray, away from the points where `q^{−2iτ} = 1`). -/
theorem two_echoes {q : ℝ} (hq : 1 < q) :
    (∀ s, rayPhi q (1 - s) = (rayPhi q s)⁻¹) ∧
      (∀ τ : ℝ, 1 - (q : ℂ) ^ (1 - 2 * (1 / 2 + τ * Complex.I)) ≠ 0 → ‖rayPhi q (1 / 2 + τ * Complex.I)‖ = 1) ∧
      (∀ s, RH.Paths.Scattering.phi (1 - s) = (RH.Paths.Scattering.phi s)⁻¹) ∧
      (∀ τ : ℝ, ‖RH.Paths.Scattering.phi (1 / 2 + τ * Complex.I)‖ = 1) :=
  ⟨rayPhi_one_sub (Complex.ofReal_ne_zero.2 (by linarith)), rayPhi_unit hq,
    RH.Paths.Scattering.phi_one_sub_vendored, RH.Paths.Scattering.norm_phi_critical_vendored⟩

end RH.OpenEnd
