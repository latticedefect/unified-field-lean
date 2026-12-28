import Vendor.Whole.Dec24.GravityLaw.Kasner.Epochs
import Vendor.Whole.Dec18.TurokCmHartnollMp.TurokRecent

/-!
# Every epoch of the billiard violates Turok's free boundary condition

Tom, 2026-12-28: "Lean: every billiard epoch violates Turok's free boundary, from kasner_not_free".

**What was there.** Tzanavaris, Boyle and Turok's free boundary condition (arXiv:2606.18128, eq. 6) asks that `K^i_j μ_t → 0` as
`t ↓ 0`, with `K` the extrinsic curvature of the slices `t = const` and `μ_t` their volume density; the paper says this excludes
Kasner and BKL. In the tree: `RH.TurokRecent.kasner_not_free` (for `p₁ + p₂ + p₃ = 1`, `(pᵢ/t) t^{p₁+p₂+p₃} = pᵢ` for every `t > 0`,
and some `pᵢ ≠ 0`), `power_law_free` and `free_iff_w` (an isotropic power law `α t^{3α−1} → 0` when `3α > 1`), with `K` and `μ`
entered by hand. The billiard's epochs: `RH.BilliardBound.kasner u` with `∑ pᵢ = 1` (`kasner_sum`), and the Kasner metric
`diag(−1, t^{2pᵢ})` is a vacuum solution exactly on the Kasner circle (`RH.GravityLaw.Kasner.kasner_isVacuum_iff`,
`kasner_epoch_isVacuum`). The two had not been joined (`literature/papers/tzanavaris2026freeboundary.md`).

**In Lean.**
* `mixedK`, `volDensity`, `freeQuantity`: `K^i_i = ½ g^{ii} ∂_t g_{ii}`, `μ_t = √(g₁₁ g₂₂ g₃₃)` and `K^i_i μ_t`, read off a metric
  `−dt² + g_{ii}(t) dxᵢ²` on the time axis; `SatisfiesFreeBoundary g`: `K^i_i μ_t → 0` as `t ↓ 0` for every `i`.
* **`kasner_mixedK`**, **`kasner_volDensity`**, **`kasner_freeQuantity`**: for the power-law metric `diag(−1, t^{2pᵢ})`,
  `K^i_i = pᵢ/t`, `μ_t = t^{∑p}` and `K^i_i μ_t = pᵢ t^{∑p − 1}`, computed from the metric.
* **`kasner_free_iff`**: a power-law metric satisfies the free boundary condition exactly when `p = 0` or `∑ pᵢ > 1`.
* **`epoch_freeQuantity`**: on every billiard epoch, `K^i_i μ_t = pᵢ` at every `t > 0`, by `kasner_not_free`.
* **`epoch_not_free`**: every epoch `kasner u` of the billiard is a vacuum solution of Einstein's equations and violates the free
  boundary condition. **`history_not_free`**: so does every epoch `kasner (bkl^[n] u)` of every BKL history.
* **`radiation_free_metric`**, **`stiff_not_free`**: the flat radiation universe `diag(−1, t, t, t)` satisfies the condition; the
  stiff isotropic universe `diag(−1, t^{2/3}, t^{2/3}, t^{2/3})`, which is not an epoch of the billiard, violates it too.
* **`isotropic_freeQuantity`**: for `pᵢ = α`, `K^i_i μ_t = α t^{3α − 1}`, the expression of `power_law_free`.

**What it says.** For power laws the free boundary is the condition `∑ pᵢ > 1`, and the vacuum Kasner circle sits exactly on its
edge `∑ pᵢ = 1`, where `K^i_i μ_t` is the constant `pᵢ`, never zero for all three. So Turok's bang and Hartnoll and Yang's billiard
exclude each other: every epoch of every history violates the condition, from Einstein's equations. The exclusion is not exactly the
billiard: the stiff isotropic universe sits on the same edge and fails too.

**Triviality check.** `epoch_freeQuantity` is `kasner_not_free` once `K` and `μ` are computed from the metric; the computation from
`kasnerMetric` (a derivative of `t^{2pᵢ}` and a square root of a product) is what is new, together with the `iff`. Not put in: that
the metric's own `K^i_i μ_t` is `pᵢ t^{∑p−1}`, and the dichotomy at `∑ p = 1`. The extrinsic curvature is the slice's for unit
lapse and zero shift, on the time axis; the metric depends on `t` only. **Not here:** inhomogeneous or non-diagonal metrics; the
paper's functions `pᵢ(x)`; the full mixmaster solution between epochs.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FreeBoundary

open RH.GravityLaw RH.GravityLaw.Kasner Filter Topology

/-! ## The free boundary quantity of a metric -/

/-- The point `(t, 0, 0, 0)` of the time axis. -/
def onAxis (t : ℝ) : Coord 4 := Fin.cons t 0

/-- The mixed extrinsic curvature `K^i_i = ½ g^{ii} ∂_t g_{ii}` of the slice `t = const` of `−dt² + g_{ii}(t) dxᵢ²`, on the axis. -/
def mixedK (g : MetricField 4) (i : Fin 3) (t : ℝ) : ℝ :=
  (g (onAxis t) i.succ i.succ)⁻¹ * deriv (fun s => g (onAxis s) i.succ i.succ) t / 2

/-- The volume density `μ_t = √(g₁₁ g₂₂ g₃₃)` of the slice. -/
def volDensity (g : MetricField 4) (t : ℝ) : ℝ := √(∏ i : Fin 3, g (onAxis t) i.succ i.succ)

/-- Turok's free boundary quantity `K^i_i μ_t`. -/
def freeQuantity (g : MetricField 4) (i : Fin 3) (t : ℝ) : ℝ := mixedK g i t * volDensity g t

/-- **The free boundary condition** (arXiv:2606.18128, eq. 6): `K^i_i μ_t → 0` as `t ↓ 0`, for every `i`. -/
def SatisfiesFreeBoundary (g : MetricField 4) : Prop := ∀ i : Fin 3, Tendsto (freeQuantity g i) (𝓝[>] 0) (𝓝 0)

/-! ## The power-law metrics -/

theorem kasner_entry (p : Fin 3 → ℝ) (i : Fin 3) (t : ℝ) : kasnerMetric p (onAxis t) i.succ i.succ = t ^ (2 * p i) := by
  simp [kasnerMetric, onAxis]

/-- **`K^i_i = pᵢ/t`** for `diag(−1, t^{2pᵢ})`. -/
theorem kasner_mixedK (p : Fin 3 → ℝ) (i : Fin 3) {t : ℝ} (ht : 0 < t) : mixedK (kasnerMetric p) i t = p i / t := by
  have hf : (fun s => kasnerMetric p (onAxis s) i.succ i.succ) = fun s => s ^ (2 * p i) :=
    funext fun s => kasner_entry p i s
  rw [mixedK, hf, kasner_entry, Real.deriv_rpow_const, Real.rpow_sub ht, Real.rpow_one]
  have : 0 < t ^ (2 * p i) := Real.rpow_pos_of_pos ht _
  field_simp

/-- **`μ_t = t^{∑p}`** for `diag(−1, t^{2pᵢ})`. -/
theorem kasner_volDensity (p : Fin 3 → ℝ) {t : ℝ} (ht : 0 < t) : volDensity (kasnerMetric p) t = t ^ (∑ i, p i) := by
  rw [volDensity, Fin.prod_univ_three]
  simp only [kasner_entry]
  rw [← Real.rpow_add ht, ← Real.rpow_add ht, Fin.sum_univ_three,
    show 2 * p 0 + 2 * p 1 + 2 * p 2 = (p 0 + p 1 + p 2) * 2 by ring, Real.rpow_mul ht.le, Real.rpow_two,
    Real.sqrt_sq (Real.rpow_pos_of_pos ht _).le]

/-- **`K^i_i μ_t = pᵢ t^{∑p − 1}`** for `diag(−1, t^{2pᵢ})`. -/
theorem kasner_freeQuantity (p : Fin 3 → ℝ) (i : Fin 3) {t : ℝ} (ht : 0 < t) :
    freeQuantity (kasnerMetric p) i t = p i * t ^ (∑ j, p j - 1) := by
  rw [freeQuantity, kasner_mixedK p i ht, kasner_volDensity p ht, Real.rpow_sub ht, Real.rpow_one]
  ring

/-- A function equal to a nonzero constant on `t > 0` does not tend to `0` as `t ↓ 0`. -/
theorem not_tendsto_zero_of_const {f : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0) (h : ∀ t, 0 < t → f t = c) :
    ¬ Tendsto f (𝓝[>] 0) (𝓝 0) := by
  intro hf
  have h2 : Tendsto f (𝓝[>] 0) (𝓝 c) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => (h t ht).symm)
  exact hc (tendsto_nhds_unique h2 hf)

/-- **The free boundary condition for power laws**: `diag(−1, t^{2pᵢ})` satisfies it exactly when `p = 0` or `∑ pᵢ > 1`. -/
theorem kasner_free_iff (p : Fin 3 → ℝ) : SatisfiesFreeBoundary (kasnerMetric p) ↔ p = 0 ∨ 1 < ∑ i, p i := by
  constructor
  · intro hF
    by_contra hcon
    rw [not_or, not_lt] at hcon
    obtain ⟨hp0, hs⟩ := hcon
    obtain ⟨i, hi⟩ : ∃ i, p i ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hp0 (funext hall)
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), |p i| ≤ |freeQuantity (kasnerMetric p) i t| := by
      have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 := eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds one_pos)
      filter_upwards [h1, self_mem_nhdsWithin] with t ht1 ht0
      rw [kasner_freeQuantity p i ht0, abs_mul]
      have hpow : 1 ≤ t ^ (∑ j, p j - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1.le (by linarith)
      rw [abs_of_pos (by linarith : (0 : ℝ) < t ^ (∑ j, p j - 1))]
      nlinarith [abs_nonneg (p i)]
    have habs : Tendsto (fun t => |freeQuantity (kasnerMetric p) i t|) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hF i).abs
    have hle : |p i| ≤ 0 := ge_of_tendsto habs hev
    exact hi (abs_nonpos_iff.1 hle)
  · rintro (rfl | hs) i
    · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
      rw [kasner_freeQuantity _ i ht]
      simp
    · have he : 0 < ∑ j, p j - 1 := by linarith
      have h0 : Tendsto (fun t : ℝ => t ^ (∑ j, p j - 1)) (𝓝 0) (𝓝 0) := by
        have := (Real.continuous_rpow_const he.le).tendsto 0
        rwa [Real.zero_rpow he.ne'] at this
      have h1 := ((h0.const_mul (p i)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      rw [mul_zero] at h1
      exact h1.congr' (eventually_nhdsWithin_of_forall fun t ht => (kasner_freeQuantity p i ht).symm)

/-! ## The billiard's epochs -/

/-- **On every epoch `K^i_i μ_t = pᵢ`**, at every `t > 0`: `kasner_not_free` with `K` and `μ` computed from the metric. -/
theorem epoch_freeQuantity (u : ℝ) (i : Fin 3) {t : ℝ} (ht : 0 < t) :
    freeQuantity (kasnerMetric (RH.BilliardBound.kasner u)) i t = RH.BilliardBound.kasner u i := by
  have hsum : RH.BilliardBound.kasner u 0 + RH.BilliardBound.kasner u 1 + RH.BilliardBound.kasner u 2 = 1 := by
    simpa [Fin.sum_univ_three] using RH.BilliardBound.kasner_sum u
  have h := (RH.TurokRecent.kasner_not_free hsum).1 t ht (RH.BilliardBound.kasner u i)
  rw [freeQuantity, kasner_mixedK _ i ht, kasner_volDensity _ ht, Fin.sum_univ_three]
  exact h

/-- **Every epoch of the billiard is a vacuum solution of Einstein's equations that violates Turok's free boundary condition.** -/
theorem epoch_not_free (u : ℝ) :
    IsVacuum (kasnerMetric (RH.BilliardBound.kasner u)) future ∧
      ¬ SatisfiesFreeBoundary (kasnerMetric (RH.BilliardBound.kasner u)) := by
  refine ⟨kasner_epoch_isVacuum u, fun hF => ?_⟩
  have hsum : RH.BilliardBound.kasner u 0 + RH.BilliardBound.kasner u 1 + RH.BilliardBound.kasner u 2 = 1 := by
    simpa [Fin.sum_univ_three] using RH.BilliardBound.kasner_sum u
  rcases (RH.TurokRecent.kasner_not_free hsum).2 with h | h | h
  · exact not_tendsto_zero_of_const h (fun t ht => epoch_freeQuantity u 0 ht) (hF 0)
  · exact not_tendsto_zero_of_const h (fun t ht => epoch_freeQuantity u 1 ht) (hF 1)
  · exact not_tendsto_zero_of_const h (fun t ht => epoch_freeQuantity u 2 ht) (hF 2)

/-- **So does every epoch of every BKL history.** -/
theorem history_not_free (u : ℝ) (n : ℕ) :
    IsVacuum (kasnerMetric (RH.BilliardBound.kasner (RH.BilliardBound.bkl^[n] u))) future ∧
      ¬ SatisfiesFreeBoundary (kasnerMetric (RH.BilliardBound.kasner (RH.BilliardBound.bkl^[n] u))) :=
  epoch_not_free _

/-! ## Radiation, stiff matter and Turok's power laws -/

/-- **For `pᵢ = α`, `K^i_i μ_t = α t^{3α − 1}`**: the expression of `RH.TurokRecent.power_law_free`, now from the metric. -/
theorem isotropic_freeQuantity (α : ℝ) (i : Fin 3) {t : ℝ} (ht : 0 < t) :
    freeQuantity (kasnerMetric fun _ => α) i t = α * t ^ (3 * α - 1) := by
  rw [kasner_freeQuantity _ i ht, Fin.sum_univ_three]
  ring_nf

/-- **The flat radiation universe `diag(−1, t, t, t)` satisfies the free boundary condition.** -/
theorem radiation_free_metric : SatisfiesFreeBoundary (kasnerMetric fun _ => (1 / 2 : ℝ)) := by
  rw [kasner_free_iff]
  right
  simp
  norm_num

/-- **The stiff isotropic universe violates it too**: `pᵢ = ⅓`, `∑ pᵢ = 1`, and it is not a vacuum epoch. -/
theorem stiff_not_free : ¬ SatisfiesFreeBoundary (kasnerMetric fun _ => (1 / 3 : ℝ)) ∧
    ¬ IsVacuum (kasnerMetric fun _ => (1 / 3 : ℝ)) future := by
  constructor
  · rw [kasner_free_iff]
    rintro (h | h)
    · have := congrFun h 0
      norm_num at this
    · simp at h
  · rw [kasner_isVacuum_iff]
    rintro (h | ⟨-, h⟩)
    · have := congrFun h 0
      norm_num at this
    · simp at h
      norm_num at h

end RH.FreeBoundary
