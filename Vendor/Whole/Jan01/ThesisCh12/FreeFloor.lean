import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec28.FreeBoundary.EpochsNotFree
import Vendor.Whole.Jan01.ThesisCh12.Bounce

/-!
# Thesis chapter 12 (September text), §12.1.6a: the dust bounce satisfies Turok's free boundary condition

The tree's `RH.FreeBoundary.SatisfiesFreeBoundary` is Tzanavaris, Boyle and Turok's condition (arXiv:2606.18128, eq. 6),
`K^i_i μ_t → 0` as `t ↓ 0`, read off a diagonal metric `−dt² + g_{ii}(t) dxᵢ²` (`Dec28/FreeBoundary`: every Kasner epoch of
the billiard violates it, the flat radiation universe satisfies it). The chapter's §12.1.6a asks the same of its regular
floor: at finite `a` the condition forces `H = 0`, and its effective dust bounce has `Ha³ = (3/2)CMt → 0`.

Here, on the tree's definition: the flat metric `diag(−1, V(t)^{2/3}, V(t)^{2/3}, V(t)^{2/3})` with the exact bounce volume
`V(t) = S/M + (9/4)CMt²` of `RH.ThesisCh12.Bounce.vol` has `K^i_i = V̇/(3V) = H` (`bounce_mixedK`), `μ_t = V`
(`bounce_volDensity`), `K^i_i μ_t = (3/2)CMt` (`bounce_freeQuantity`), and **satisfies the free boundary condition**
(`bounce_free`). So the regular floor is compatible with the condition where the singular epochs are not. Conditional, as
the chapter says, on the inserted negative stiff source; it is not a derivation of that source.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh12.FreeFloor

open RH.GravityLaw RH.FreeBoundary RH.ThesisCh12.Bounce Filter Topology

/-- The flat bounce metric `diag(−1, V^{2/3}, V^{2/3}, V^{2/3})`. -/
def bounceMetric (C M S : ℝ) : MetricField 4 := fun x =>
  Matrix.diagonal (Fin.cons (-1) fun _ => vol C M S (x 0) ^ (2 / 3 : ℝ) : Fin 4 → ℝ)

theorem bounce_entry (C M S : ℝ) (i : Fin 3) (t : ℝ) :
    bounceMetric C M S (onAxis t) i.succ i.succ = vol C M S t ^ (2 / 3 : ℝ) := by
  simp [bounceMetric, onAxis]

variable {C M S : ℝ} (hC : 0 ≤ C) (hM : 0 < M) (hS : 0 < S)
include hC hM hS

theorem vol_pos (t : ℝ) : 0 < vol C M S t := by unfold vol; positivity

/-- **`K^i_i = V̇/(3V)`**, the Hubble rate. -/
theorem bounce_mixedK (i : Fin 3) (t : ℝ) :
    mixedK (bounceMetric C M S) i t = (9 / 2 * C * M * t) / (3 * vol C M S t) := by
  have hV := vol_pos hC hM hS t
  have hf : (fun s => bounceMetric C M S (onAxis s) i.succ i.succ) = fun s => vol C M S s ^ (2 / 3 : ℝ) :=
    funext fun s => bounce_entry C M S i s
  have hd : HasDerivAt (fun s => vol C M S s ^ (2 / 3 : ℝ))
      (9 / 2 * C * M * t * (2 / 3) * vol C M S t ^ ((2 / 3 : ℝ) - 1)) t :=
    (hasDerivAt_vol C M S t).rpow_const (Or.inl hV.ne')
  rw [mixedK, hf, hd.deriv, bounce_entry, Real.rpow_sub_one hV.ne']
  have : 0 < vol C M S t ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hV _
  field_simp <;> ring

/-- **`μ_t = V`**. -/
theorem bounce_volDensity (t : ℝ) : volDensity (bounceMetric C M S) t = vol C M S t := by
  have hV := vol_pos hC hM hS t
  rw [volDensity, Fin.prod_univ_three]
  simp only [bounce_entry]
  rw [← Real.rpow_add hV, ← Real.rpow_add hV, show (2 / 3 : ℝ) + 2 / 3 + 2 / 3 = 2 by norm_num, Real.rpow_two,
    Real.sqrt_sq hV.le]

/-- **`K^i_i μ_t = (3/2)CMt`**. -/
theorem bounce_freeQuantity (i : Fin 3) (t : ℝ) : freeQuantity (bounceMetric C M S) i t = 3 / 2 * C * M * t := by
  have hV := vol_pos hC hM hS t
  rw [freeQuantity, bounce_mixedK hC hM hS, bounce_volDensity hC hM hS]
  field_simp <;> ring

/-- **The dust bounce satisfies the free boundary condition.** -/
theorem bounce_free : SatisfiesFreeBoundary (bounceMetric C M S) := by
  intro i
  have h : Tendsto (fun t : ℝ => 3 / 2 * C * M * t) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => 3 / 2 * C * M * t) (𝓝 0) (𝓝 (3 / 2 * C * M * 0)) :=
      ((continuous_const.mul continuous_id).tendsto 0)
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine h.congr' (Eventually.of_forall fun t => ?_)
  rw [bounce_freeQuantity hC hM hS]

end RH.ThesisCh12.FreeFloor
