import Mathlib.Analysis.Complex.CauchyIntegral
import Vendor.Whole.Dec30.OpenEnd.Resonances167

/-!
# The SSH winding of §17.3, and the winding of the Ihara factor: it jumps `2 → 0` at `σ = ½` exactly for a Ramanujan mode

Tom, 2026-12-30: "All five — Pentagon, Dehn–Niven, hexagonal zeta, SSH winding and 12-vertex closure".

`docs/DERIVATION_CHAIN_CLEAN.md` §17.3.1–17.3.2 (lines 34039–34123) takes the SSH loop `h(k) = σ + (1 − σ)e^{−ik}`: winding `−1`
for `σ < ½`, `0` for `σ > ½`. Tom's later paper ("Riemann Hypothesis as Vacuum Stability — The Confluence on `B₂(167)`", §3, the
topological face) takes the same count for the Ihara factor `P(u) = qu² − λu + 1` round `|u| = q^{−σ}`: `2` for `σ < ½`, `0` for
`σ > ½`, the duality `ν(σ) + ν(1 − σ) = 2`, the Eisenstein walls at `σ = 0` and `σ = 1`, checked on the fourteen cusp eigenvalues
of `B₂(167)` (script 84). His Lean, `intake/raw/thesis_rh/lean_rh_v428/ClassicalRH/Confluence/WindingFace.lean`, proves the root
side, and says so: "no contour integral, no `Complex.circleIntegral` index is constructed here". Here the index is the contour
integral itself.

* `wind g r = (2πi)⁻¹ ∮_{|z| = r} g`, for `g` a logarithmic derivative. **`wind_root`**: for `(z − w)⁻¹` it is `1` inside and `0`
  outside (Cauchy).
* **`ssh_winding`**: the SSH loop `h(w) = σ + (1 − σ)w` has root `−σ/(1 − σ)`, and its winding round `|w| = 1` is `1` for `σ < ½`,
  `0` for `σ > ½` (in `w = e^{−ik}` the loop runs the other way, the chain's `−1`).
* `iharaLog_split`, **`wind_two_roots`**: off its roots `P'/P` is the sum of the two root poles, so the winding is the number of
  roots inside.
* **`ihara_winding`**, `ihara_winding_sigma`, **`winding_duality`**: for `λ² ≤ 4q` the roots `(λ ± i√(4q − λ²))/2q` lie on
  `|u| = 1/√q`, and the winding round `|u| = q^{−σ}` is `2` for `σ < ½`, `0` for `σ > ½`, with `ν(σ) + ν(1 − σ) = 2`.
* **`halfway`**: for `λ² > 4q` the roots are real, of product `1/q` and unequal sizes; the circle `|u| = 1/√q` misses them and the
  winding there is `1`. **`ramanujan_iff_no_halfway`**: `λ² ≤ 4q` exactly when the winding never takes the value `1` on a circle
  that misses the roots. The integer cannot stop halfway exactly for a Ramanujan mode.
* **`bulk_edge`**: the half-infinite SSH chain has a normalisable state of zero energy exactly when the bulk loop winds once.
  The state is `aₙ = w₀ⁿ` on one sublattice, the bulk root to the power of the site (`edge_root`, `edge_zero_mode`), every zero
  mode is it (`zero_mode_eq`), and it is normalisable exactly when `σ < ½` (`edge_summable_iff`): Hatsugai's correspondence for
  this chain, the "edge states" of §17.3.3.
* **`cusp_winding`**: every cusp mode of `B₂(167)` (`RH.OpenEnd.Resonances.cusp_ramanujan`) jumps `2 → 0` exactly at `σ = ½`.
  **`photon_walls`**: the photon, eigenvalue `3`, has `P = (1 − u)(1 − 2u)`, and its walls are `σ = 0` and `σ = 1`: winding `2`,
  then `1` across the strip, then `0`.

**What it teaches.** Tom's "zeros as edge states, an integer cannot jump halfway" is, for each local factor, the Ramanujan bound
and nothing less: the index jumps by two at `σ = ½` when the two roots share a circle, and stops at `1` across a window when they do
not. At `167` the fourteen cusp modes jump at the critical line and the photon walls the strip at `0` and `1`, the strip's anatomy in
three integer jumps.

**Triviality check.** `wind_root` is Cauchy's integral; the rest is two roots, Vieta and `|x₁ x₂| = 1/q`. What does not follow, as
the tree's reading of the chain says (`intake/raw/plans_2026-11-21/drh_challenge/DERIVATION_READING.md` row 14): no map takes `ζ`
to the SSH loop, and `σ` in `h` is a hopping parameter. The winding of a local factor is the Ramanujan bound of that mode (Eichler,
Deligne), a statement prime by prime, and not the zeros of `ζ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenEnd.Winding

open Complex Metric
open scoped Real

/-- The winding number round `|z| = r` of a function whose logarithmic derivative is `g`: `(2πi)⁻¹ ∮ g`. -/
def wind (g : ℂ → ℂ) (r : ℝ) : ℂ := (2 * π * I)⁻¹ * ∮ z in C(0, r), g z

/-- **One root**: `(2πi)⁻¹ ∮_{|z| = r} (z − w)⁻¹ dz` is `1` for `|w| < r` and `0` for `|w| > r`. -/
theorem wind_root {w : ℂ} {r : ℝ} (hr : 0 < r) (hw : ‖w‖ ≠ r) :
    wind (fun z => (z - w)⁻¹) r = if ‖w‖ < r then 1 else 0 := by
  unfold wind
  split_ifs with h
  · rw [circleIntegral.integral_sub_inv_of_mem_ball (by rwa [mem_ball, dist_zero_right])]
    exact inv_mul_cancel₀ Complex.two_pi_I_ne_zero
  · have h' : r < ‖w‖ := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hw)
    have hne : ∀ z ∈ closedBall (0 : ℂ) r, z - w ≠ 0 := fun z hz e => by
      rw [mem_closedBall, dist_zero_right] at hz
      rw [sub_eq_zero] at e
      rw [e] at hz
      linarith
    have h0 : (∮ z in C(0, r), (z - w)⁻¹) = 0 :=
      Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable (f := fun z => (z - w)⁻¹) hr.le
        Set.countable_empty ((continuousOn_id.sub continuousOn_const).inv₀ hne)
        (fun z hz => (differentiableAt_id.sub_const w).inv (hne z (ball_subset_closedBall hz.1)))
    dsimp only
    rw [h0, mul_zero]

/-! ## 1. The SSH loop -/

/-- The SSH loop of §17.3 in `w = e^{−ik}`, `h(w) = σ + (1 − σ) w`: its logarithmic derivative `h'/h`. -/
def sshLog (σ : ℝ) (w : ℂ) : ℂ := (1 - σ) / (σ + (1 - σ) * w)

/-- The root of the SSH loop, `w₀ = −σ/(1 − σ)`. -/
def sshRoot (σ : ℝ) : ℂ := ((-σ / (1 - σ) : ℝ) : ℂ)

theorem sshLog_eq {σ : ℝ} (h1 : σ < 1) : sshLog σ = fun w => (w - sshRoot σ)⁻¹ := by
  funext w
  have hs : (1 : ℂ) - σ ≠ 0 := by
    rw [sub_ne_zero]
    intro e
    have := congrArg Complex.re e
    simp at this
    linarith
  have e : (σ : ℂ) + (1 - σ) * w = (1 - σ) * (w - sshRoot σ) := by
    unfold sshRoot
    push_cast
    field_simp
    ring
  unfold sshLog
  rw [e, div_mul_cancel_left₀ hs]

/-- **The SSH winding**: round `|w| = 1` the loop `σ + (1 − σ) w` winds once for `σ < ½` and not at all for `σ > ½`. -/
theorem ssh_winding {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ < 1) (hh : σ ≠ 1 / 2) :
    wind (sshLog σ) 1 = if σ < 1 / 2 then 1 else 0 := by
  have hpos : 0 < 1 - σ := sub_pos.2 h1
  rw [sshLog_eq h1]
  have hn : ‖sshRoot σ‖ = σ / (1 - σ) := by
    unfold sshRoot
    rw [Complex.norm_real, Real.norm_eq_abs, neg_div, abs_neg, abs_of_nonneg (div_nonneg h0 hpos.le)]
  have hiff : σ / (1 - σ) < 1 ↔ σ < 1 / 2 := by
    rw [div_lt_one hpos]
    constructor <;> intro h <;> linarith
  have hne : ‖sshRoot σ‖ ≠ 1 := by
    rw [hn]
    intro e
    rw [div_eq_one_iff_eq hpos.ne'] at e
    apply hh
    linarith
  rw [wind_root one_pos hne, hn]
  by_cases h : σ < 1 / 2
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg (fun k => h (hiff.1 k)), if_neg h]

/-! ## 2. The Ihara factor -/

/-- The logarithmic derivative of the Ihara factor `P(u) = q u² − λ u + 1`. -/
def iharaLog (q a : ℝ) (u : ℂ) : ℂ := (2 * (q : ℂ) * u - a) / ((q : ℂ) * u ^ 2 - a * u + 1)

/-- `P(u) = q (u − x)(u − y)` when `x + y = λ/q` and `xy = 1/q`. -/
theorem ihara_factor {q a : ℝ} (hq : q ≠ 0) {x y : ℂ} (hs : x + y = ((a / q : ℝ) : ℂ)) (hp : x * y = ((1 / q : ℝ) : ℂ))
    (u : ℂ) : (q : ℂ) * u ^ 2 - a * u + 1 = q * ((u - x) * (u - y)) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hs' : (q : ℂ) * (x + y) = a := by rw [hs]; push_cast; field_simp
  have hp' : (q : ℂ) * (x * y) = 1 := by rw [hp]; push_cast; field_simp
  linear_combination u * hs' - hp'

/-- **Off its roots `P'/P` is the sum of the two root poles.** -/
theorem iharaLog_split {q a : ℝ} (hq : q ≠ 0) {x y u : ℂ} (hs : x + y = ((a / q : ℝ) : ℂ))
    (hp : x * y = ((1 / q : ℝ) : ℂ)) (hx : u ≠ x) (hy : u ≠ y) : iharaLog q a u = (u - x)⁻¹ + (u - y)⁻¹ := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hs' : (q : ℂ) * (x + y) = a := by rw [hs]; push_cast; field_simp
  have hux : u - x ≠ 0 := sub_ne_zero.2 hx
  have huy : u - y ≠ 0 := sub_ne_zero.2 hy
  have hnum : (2 * (q : ℂ) * u - a) = q * ((u - x) + (u - y)) := by linear_combination hs'
  unfold iharaLog
  rw [hnum, ihara_factor hq hs hp]
  field_simp
  ring

/-- **The winding of the Ihara factor counts its roots inside the circle.** -/
theorem wind_two_roots {q a r : ℝ} (hq : q ≠ 0) (hr : 0 < r) {x y : ℂ} (hs : x + y = ((a / q : ℝ) : ℂ))
    (hp : x * y = ((1 / q : ℝ) : ℂ)) (hx : ‖x‖ ≠ r) (hy : ‖y‖ ≠ r) :
    wind (iharaLog q a) r = (if ‖x‖ < r then 1 else 0) + (if ‖y‖ < r then 1 else 0) := by
  have off : ∀ {w z : ℂ}, ‖w‖ ≠ r → z ∈ sphere (0 : ℂ) r → z ≠ w := fun hw hz e => by
    rw [mem_sphere, dist_zero_right] at hz
    exact hw (by rw [← e]; exact hz)
  have hcongr : (∮ z in C(0, r), iharaLog q a z) = ∮ z in C(0, r), ((z - x)⁻¹ + (z - y)⁻¹) :=
    circleIntegral.integral_congr hr.le fun z hz => iharaLog_split hq hs hp (off hx hz) (off hy hz)
  have ci : ∀ w : ℂ, ‖w‖ ≠ r → CircleIntegrable (fun z => (z - w)⁻¹) 0 r := fun w hw =>
    ContinuousOn.circleIntegrable hr.le ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz =>
      sub_ne_zero.2 (off hw hz))
  rw [← wind_root hr hx, ← wind_root hr hy]
  unfold wind
  rw [hcongr, circleIntegral.integral_add (ci x hx) (ci y hy), mul_add]

/-- `√(4q − λ²)`. -/
def tR (q a : ℝ) : ℝ := √(4 * q - a ^ 2)

/-- The roots of a Ramanujan mode, `(λ ± i√(4q − λ²))/2q`. -/
def rootR (q a s : ℝ) : ℂ := ⟨a / (2 * q), s * tR q a / (2 * q)⟩

theorem rootR_vieta {q a : ℝ} (hq : 0 < q) (ha : a ^ 2 ≤ 4 * q) :
    rootR q a 1 + rootR q a (-1) = ((a / q : ℝ) : ℂ) ∧ rootR q a 1 * rootR q a (-1) = ((1 / q : ℝ) : ℂ) := by
  have ht : tR q a ^ 2 = 4 * q - a ^ 2 := Real.sq_sqrt (by linarith)
  have hq0 : q ≠ 0 := hq.ne'
  constructor
  · apply Complex.ext <;> simp [rootR] <;> field_simp <;> ring
  · apply Complex.ext <;> simp [rootR, Complex.mul_re, Complex.mul_im] <;> field_simp
    · linear_combination ht
    · ring

theorem rootR_norm {q a : ℝ} (hq : 0 < q) (ha : a ^ 2 ≤ 4 * q) {s : ℝ} (hs : s ^ 2 = 1) : ‖rootR q a s‖ = 1 / √q := by
  have ht : tR q a ^ 2 = 4 * q - a ^ 2 := Real.sq_sqrt (by linarith)
  have hq0 : q ≠ 0 := hq.ne'
  have hst : (s * tR q a) ^ 2 = 4 * q - a ^ 2 := by rw [mul_pow, hs, ht, one_mul]
  have e : Complex.normSq (rootR q a s) = q⁻¹ := by
    rw [rootR, Complex.normSq_mk, show a / (2 * q) * (a / (2 * q)) + s * tR q a / (2 * q) * (s * tR q a / (2 * q))
      = (a ^ 2 + (s * tR q a) ^ 2) / (4 * q ^ 2) by ring, hst]
    field_simp
    ring
  rw [Complex.norm_def, e, Real.sqrt_inv, one_div]

/-- **A Ramanujan mode winds twice inside the critical circle and not at all outside.** -/
theorem ihara_winding {q a r : ℝ} (hq : 0 < q) (ha : a ^ 2 ≤ 4 * q) (hr : 0 < r) (hrc : r ≠ 1 / √q) :
    wind (iharaLog q a) r = if 1 / √q < r then 2 else 0 := by
  obtain ⟨hs, hp⟩ := rootR_vieta hq ha
  have n1 := rootR_norm hq ha (s := 1) (by norm_num)
  have n2 := rootR_norm hq ha (s := -1) (by norm_num)
  rw [wind_two_roots hq.ne' hr hs hp (by rw [n1]; exact Ne.symm hrc) (by rw [n2]; exact Ne.symm hrc), n1, n2]
  split_ifs <;> norm_num

theorem inv_sqrt_eq_rpow {q : ℝ} (hq : 0 < q) : 1 / √q = q ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hq.le, one_div]

/-- **Round `|u| = q^{−σ}` the winding is `2` for `σ < ½` and `0` for `σ > ½`.** -/
theorem ihara_winding_sigma {q a σ : ℝ} (hq : 1 < q) (ha : a ^ 2 ≤ 4 * q) (hσ : σ ≠ 1 / 2) :
    wind (iharaLog q a) (q ^ (-σ)) = if σ < 1 / 2 then 2 else 0 := by
  have hq0 : 0 < q := by linarith
  have hlt : 1 / √q < q ^ (-σ) ↔ σ < 1 / 2 := by
    rw [inv_sqrt_eq_rpow hq0, Real.rpow_lt_rpow_left_iff hq]
    constructor <;> intro h <;> linarith
  have hne : q ^ (-σ) ≠ 1 / √q := by
    rw [inv_sqrt_eq_rpow hq0]
    intro e
    rcases lt_or_gt_of_ne hσ with h | h
    · have := (Real.rpow_lt_rpow_left_iff hq).2 (show -(1 / 2 : ℝ) < -σ by linarith)
      linarith
    · have := (Real.rpow_lt_rpow_left_iff hq).2 (show -σ < -(1 / 2 : ℝ) by linarith)
      linarith
  rw [ihara_winding hq0 ha (Real.rpow_pos_of_pos hq0 _) hne]
  by_cases h : σ < 1 / 2
  · rw [if_pos (hlt.2 h), if_pos h]
  · rw [if_neg (fun k => h (hlt.1 k)), if_neg h]

/-- **The winding duality** `ν(σ) + ν(1 − σ) = 2`, `σ ≠ ½`. -/
theorem winding_duality {q a σ : ℝ} (hq : 1 < q) (ha : a ^ 2 ≤ 4 * q) (hσ : σ ≠ 1 / 2) :
    wind (iharaLog q a) (q ^ (-σ)) + wind (iharaLog q a) (q ^ (-(1 - σ))) = 2 := by
  rw [ihara_winding_sigma hq ha hσ, ihara_winding_sigma hq ha (fun e => hσ (by linarith))]
  by_cases h : σ < 1 / 2
  · rw [if_pos h, if_neg (by linarith)]
    norm_num
  · rw [if_neg h, if_pos (by rcases lt_or_gt_of_ne hσ with k | k <;> linarith)]
    norm_num

/-! ## 3. Not Ramanujan: the integer stops halfway -/

/-- `√(λ² − 4q)`. -/
def tN (q a : ℝ) : ℝ := √(a ^ 2 - 4 * q)

/-- The real roots of a mode past the bound, `(λ ± √(λ² − 4q))/2q`. -/
def rootN (q a s : ℝ) : ℂ := (((a + s * tN q a) / (2 * q) : ℝ) : ℂ)

/-- **Past the bound the winding round the critical circle is `1`, and that circle misses the roots.** -/
theorem halfway {q a : ℝ} (hq : 0 < q) (ha : 4 * q < a ^ 2) :
    (∀ u : ℂ, ‖u‖ = 1 / √q → (q : ℂ) * u ^ 2 - a * u + 1 ≠ 0) ∧ wind (iharaLog q a) (1 / √q) = 1 := by
  have ht : tN q a ^ 2 = a ^ 2 - 4 * q := Real.sq_sqrt (by linarith)
  have ht0 : 0 < tN q a := Real.sqrt_pos.2 (by linarith)
  have hq0 : q ≠ 0 := hq.ne'
  have h2q : 0 < 2 * q := by linarith
  have hs : rootN q a 1 + rootN q a (-1) = ((a / q : ℝ) : ℂ) := by
    unfold rootN
    rw [← Complex.ofReal_add]
    congr 1
    rw [← add_div, show a + 1 * tN q a + (a + -1 * tN q a) = 2 * a by ring]
    field_simp
  have hp : rootN q a 1 * rootN q a (-1) = ((1 / q : ℝ) : ℂ) := by
    unfold rootN
    rw [← Complex.ofReal_mul]
    congr 1
    rw [div_mul_div_comm, show (a + 1 * tN q a) * (a + -1 * tN q a) = a ^ 2 - tN q a ^ 2 by ring, ht]
    field_simp
    ring
  have nu : ‖rootN q a 1‖ = |a + tN q a| / (2 * q) := by
    rw [rootN, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos h2q, one_mul]
  have nv : ‖rootN q a (-1)‖ = |a - tN q a| / (2 * q) := by
    rw [rootN, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos h2q, neg_one_mul, ← sub_eq_add_neg]
  have hr : 0 < 1 / √q := by positivity
  have huv : ‖rootN q a 1‖ * ‖rootN q a (-1)‖ = (1 / √q) * (1 / √q) := by
    rw [← norm_mul, hp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_div_comm, one_mul,
      Real.mul_self_sqrt hq.le]
  have hne : ‖rootN q a 1‖ ≠ ‖rootN q a (-1)‖ := by
    rw [nu, nv]
    intro e
    have e2 := congrArg (· ^ 2) ((div_left_inj' h2q.ne').1 e)
    simp only [sq_abs] at e2
    have hat : a * tN q a = 0 := by linarith
    rcases mul_eq_zero.1 hat with h | h
    · rw [h] at ha
      nlinarith
    · linarith
  have hur : ‖rootN q a 1‖ ≠ 1 / √q := fun e => hne (by
    rw [e] at huv ⊢
    exact (mul_left_cancel₀ hr.ne' huv).symm)
  have hvr : ‖rootN q a (-1)‖ ≠ 1 / √q := fun e => hne (by
    rw [e] at huv ⊢
    exact mul_right_cancel₀ hr.ne' huv)
  refine ⟨fun w hw hw0 => ?_, ?_⟩
  · rw [ihara_factor hq0 hs hp, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hw0
    rcases hw0 with h | h | h
    · exact (by exact_mod_cast hq0 : (q : ℂ) ≠ 0) h
    · exact hur (by rw [← hw, h])
    · exact hvr (by rw [← hw, h])
  · rw [wind_two_roots hq0 hr hs hp hur hvr]
    have n1 := norm_nonneg (rootN q a 1)
    have n2 := norm_nonneg (rootN q a (-1))
    rcases lt_or_gt_of_ne hur with h | h
    · have : 1 / √q < ‖rootN q a (-1)‖ := by nlinarith
      rw [if_pos h, if_neg (by linarith)]
      norm_num
    · have : ‖rootN q a (-1)‖ < 1 / √q := by nlinarith
      rw [if_neg (by linarith), if_pos this]
      norm_num

/-- **Ramanujan exactly when the winding never stops at `1`** on a circle that misses the roots. -/
theorem ramanujan_iff_no_halfway {q a : ℝ} (hq : 0 < q) :
    a ^ 2 ≤ 4 * q ↔
      ∀ r : ℝ, 0 < r → (∀ u : ℂ, ‖u‖ = r → (q : ℂ) * u ^ 2 - a * u + 1 ≠ 0) → wind (iharaLog q a) r ≠ 1 := by
  constructor
  · intro ha r hr hmiss
    obtain ⟨hs, hp⟩ := rootR_vieta hq ha
    have hrc : r ≠ 1 / √q := by
      intro e
      apply hmiss (rootR q a 1) (by rw [rootR_norm hq ha (by norm_num), e])
      rw [ihara_factor hq.ne' hs hp, sub_self, zero_mul, mul_zero]
    rw [ihara_winding hq ha hr hrc]
    split_ifs <;> norm_num
  · intro h
    by_contra ha
    obtain ⟨hmiss, hw⟩ := halfway hq (not_le.1 ha)
    exact h _ (by positivity) hmiss hw

/-! ## 4. At 167 -/

/-- **Every cusp mode of `B₂(167)` winds `2` below the critical line and `0` above it.** -/
theorem cusp_winding (i : Fin 15) (h3 : RH.GapSurvival.spec167 i ≠ 3) {σ : ℝ} (hσ : σ ≠ 1 / 2) :
    wind (iharaLog 2 (RH.GapSurvival.spec167 i)) (2 ^ (-σ)) = if σ < 1 / 2 then 2 else 0 := by
  have h := RH.OpenEnd.Resonances.cusp_ramanujan i h3
  refine ihara_winding_sigma one_lt_two ?_ hσ
  have k : |RH.GapSurvival.spec167 i| ^ 2 ≤ (2 * √2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num)] at k
  linarith

/-- **The photon's walls**: `1 − 3u + 2u² = (1 − u)(1 − 2u)`; round `|u| = 2^{−σ}` its winding is `2` for `σ < 0`, `1` for
`0 < σ < 1`, `0` for `σ > 1`. -/
theorem photon_walls {σ : ℝ} (h0 : σ ≠ 0) (h1 : σ ≠ 1) :
    wind (iharaLog 2 3) (2 ^ (-σ)) = (if σ < 0 then 1 else 0) + (if σ < 1 then 1 else 0) := by
  have hs : (1 : ℂ) + (1 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by push_cast; norm_num
  have hp : (1 : ℂ) * (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
  have n1 : ‖(1 : ℂ)‖ = (2 : ℝ) ^ (0 : ℝ) := by simp
  have n2 : ‖(1 / 2 : ℂ)‖ = (2 : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]
    simp
  have lt : ∀ y : ℝ, (2 : ℝ) ^ y < 2 ^ (-σ) ↔ σ < -y := fun y => by
    rw [Real.rpow_lt_rpow_left_iff one_lt_two]
    constructor <;> intro h <;> linarith
  have ne : ∀ y : ℝ, σ ≠ -y → (2 : ℝ) ^ y ≠ 2 ^ (-σ) := fun y hy e => by
    rcases lt_or_gt_of_ne hy with h | h
    · have := (lt y).2 h
      rw [e] at this
      exact lt_irrefl _ this
    · have := (Real.rpow_lt_rpow_left_iff one_lt_two).2 (show -σ < y by linarith)
      rw [e] at this
      exact lt_irrefl _ this
  rw [wind_two_roots (q := 2) (a := 3) two_ne_zero (Real.rpow_pos_of_pos two_pos _)
    (show (1 : ℂ) + (1 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) from hs) (show (1 : ℂ) * (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) from hp)
    (by rw [n1]; exact ne 0 (by simpa using h0)) (by rw [n2]; exact ne (-1) (by simpa using h1)), n1, n2]
  simp only [lt, neg_zero, neg_neg]

/-! ## 5. The edge of the SSH chain: bulk-edge correspondence -/

/-- The half-infinite SSH chain `A₀ B₀ A₁ B₁ …` of §17.3: the hop inside a cell (`Aₙ–Bₙ`) is `σ`, the hop between cells
(`Bₙ–Aₙ₊₁`) is `1 − σ`. Its Hamiltonian at an `A` site, from the amplitudes `b` on the `B` sites. -/
def sshA (σ : ℝ) (b : ℕ → ℝ) : ℕ → ℝ
  | 0 => σ * b 0
  | n + 1 => σ * b (n + 1) + (1 - σ) * b n

/-- The Hamiltonian at a `B` site, from the amplitudes `a` on the `A` sites. -/
def sshB (σ : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ := σ * a n + (1 - σ) * a (n + 1)

/-- A state of zero energy: `Hψ = 0` at every site. -/
def ZeroMode (σ : ℝ) (a b : ℕ → ℝ) : Prop := (∀ n, sshA σ b n = 0) ∧ ∀ n, sshB σ a n = 0

/-- The edge state: `aₙ = w₀ⁿ` on the `A` sites, `w₀ = −σ/(1 − σ)`, and nothing on the `B` sites. -/
def edge (σ : ℝ) (n : ℕ) : ℝ := (-σ / (1 - σ)) ^ n

/-- **The edge state decays as the powers of the bulk loop's root** (`sshRoot`). -/
theorem edge_root (σ : ℝ) (n : ℕ) : (edge σ n : ℂ) = sshRoot σ ^ n := by
  rw [edge, sshRoot, Complex.ofReal_pow]

/-- The edge state has zero energy. -/
theorem edge_zero_mode {σ : ℝ} (h1 : σ < 1) : ZeroMode σ (edge σ) 0 := by
  have hs : (1 : ℝ) - σ ≠ 0 := (sub_pos.2 h1).ne'
  have hr : (1 - σ) * (-σ / (1 - σ)) = -σ := by field_simp
  refine ⟨fun n => ?_, fun n => ?_⟩
  · cases n <;> simp [sshA]
  · unfold sshB edge
    rw [pow_succ]
    linear_combination (-σ / (1 - σ)) ^ n * hr

/-- **Every zero mode is the edge state**: no amplitude on the `B` sites, and `aₙ = a₀ w₀ⁿ`. -/
theorem zero_mode_eq {σ : ℝ} (h1 : σ < 1) {a b : ℕ → ℝ} (h : ZeroMode σ a b) :
    (∀ n, b n = 0) ∧ ∀ n, a n = a 0 * edge σ n := by
  have hs : (1 : ℝ) - σ ≠ 0 := (sub_pos.2 h1).ne'
  refine ⟨fun n => ?_, fun n => ?_⟩
  · by_cases hσ : σ = 0
    · have k := h.1 (n + 1)
      simp only [sshA, hσ, zero_mul, zero_add, sub_zero, one_mul] at k
      exact k
    · induction n with
      | zero =>
        have k := h.1 0
        simp only [sshA] at k
        exact (mul_eq_zero.1 k).resolve_left hσ
      | succ n ih =>
        have k := h.1 (n + 1)
        simp only [sshA, ih, mul_zero, add_zero] at k
        exact (mul_eq_zero.1 k).resolve_left hσ
  · induction n with
    | zero => simp [edge]
    | succ n ih =>
      have k := h.2 n
      unfold sshB at k
      have step : a (n + 1) = -σ / (1 - σ) * a n := by
        field_simp
        linear_combination k
      rw [step, ih, edge, edge, pow_succ]
      ring

/-- **The edge state is normalisable exactly when `σ < ½`.** -/
theorem edge_summable_iff {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ < 1) : Summable (fun n => edge σ n ^ 2) ↔ σ < 1 / 2 := by
  have hp : 0 < (1 - σ) ^ 2 := pow_pos (sub_pos.2 h1) 2
  have e : (fun n => edge σ n ^ 2) = fun n => ((-σ / (1 - σ)) ^ 2) ^ n := by
    funext n
    rw [edge, ← pow_mul, mul_comm, pow_mul]
  rw [e, summable_geometric_iff_norm_lt_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), neg_div, neg_sq, div_pow,
    div_lt_one hp]
  constructor <;> intro h <;> nlinarith

/-- **Bulk-edge correspondence for the SSH chain**: the half-infinite chain has a normalisable state of zero energy exactly when
the bulk loop winds once. -/
theorem bulk_edge {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ < 1) (hh : σ ≠ 1 / 2) :
    (∃ a b : ℕ → ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ZeroMode σ a b ∧ Summable (fun n => a n ^ 2) ∧ Summable (fun n => b n ^ 2)) ↔
      wind (sshLog σ) 1 = 1 := by
  rw [ssh_winding h0 h1 hh]
  constructor
  · rintro ⟨a, b, hne, hz, ha, -⟩
    obtain ⟨hb, hae⟩ := zero_mode_eq h1 hz
    have ha0 : a 0 ≠ 0 := by
      intro e
      rcases hne with k | k
      · exact k (funext fun n => by rw [hae n, e, zero_mul]; rfl)
      · exact k (funext fun n => hb n)
    have hs : Summable (fun n => edge σ n ^ 2) := by
      refine (ha.mul_left ((a 0)⁻¹ ^ 2)).congr fun n => ?_
      rw [hae n, mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha0, one_pow, one_mul]
    rw [if_pos ((edge_summable_iff h0 h1).1 hs)]
  · intro hw
    have hlt : σ < 1 / 2 := by
      by_contra hc
      rw [if_neg hc] at hw
      exact zero_ne_one hw
    refine ⟨edge σ, 0, Or.inl fun e => ?_, edge_zero_mode h1, (edge_summable_iff h0 h1).2 hlt, by simpa using summable_zero⟩
    have k := congrFun e 0
    simp [edge] at k

end RH.OpenEnd.Winding
