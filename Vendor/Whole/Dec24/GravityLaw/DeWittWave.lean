import Vendor.Whole.Dec24.GravityLaw.DeWittWave.Separation
import Vendor.Whole.Dec22.HartnollAdelic.WaveCount
import Vendor.Whole.Dec22.HartnollAdelic.RankinAverage
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Solutions of the Wheeler–DeWitt equation with the wall condition

`wdwWave ψ s₀` is the function on the scale factors that is `s^(−s₀) ψ(x + iy)` in the polar coordinates of the DeWitt form.

* `wdwWave_solves`: for a Hecke wave `ψ` of the table with spectral parameter `s₀` it solves `wdwOp Ψ = 0` on the nappe.
* `wdwWave_tendsto_wall`: from inside the chamber it tends to `0` at every point other than the apex of the walls `β₁ = 0`,
  `β₁ = β₂`, `β₂ = β₃`, the null ray where the first two meet included.
* `wdwWave_linearIndependent`: Hecke waves orthogonal on the tile give functions linearly independent on the chamber.
* `exists_wdw_solutions`: the infinite sequence of such solutions.
* `wdw_time`: in the time variable each is `s^(−½) e^(−iγ log s)` with `γ = Im s₀`, so its modulus is `s^(−½) |ψ|`.

On the proof path: it makes the table's Hecke waves, until here eigenfunctions of the hyperbolic Laplacian, solutions of the
Wheeler–DeWitt equation, with `Re s₀ = ½` read as the rate `s^(−½)` in the time variable.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.DeWittWave

open RH.GravityLaw Filter Set MeasureTheory
open scoped Topology
open RH.WallLattice (betaVec)
open RH.Paths.Scattering (hypLap)
open RH.BilliardBound (upper isOpen_upper mem_upper table tile HeckeWave Walls)
open scoped UpperHalfPlane

/-- The function on the scale factors that is `s^(−s₀) ψ(x + iy)` in polar coordinates. -/
def wdwWave (ψ : ℂ → ℂ) (s₀ : ℂ) (v : Coord 3) : ℂ :=
  (sOf v : ℂ) ^ (-s₀) * ψ (xOf v + yOf v * Complex.I)

variable {ψ : ℂ → ℂ} {s₀ : ℂ} {lam : ℕ → ℂ}

/-- In polar coordinates it is `s^(−s₀) ψ(x + iy)`. -/
theorem wdwWave_polar (ψ : ℂ → ℂ) (s₀ : ℂ) {s x y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    wdwWave ψ s₀ (betaVec s x y) = (s : ℂ) ^ (-s₀) * ψ (x + y * Complex.I) := by
  rw [wdwWave, sOf_betaVec hs hy, xOf_betaVec hs hy, yOf_betaVec hs hy]

/-! ## 1. Smoothness and the equation -/

/-- It is smooth on the nappe when `ψ` is smooth on the upper half plane. -/
theorem wdwWave_contDiffOn (hψ : ∀ n : ℕ, ContDiffOn ℝ n ψ upper) (s₀ : ℂ) (n : ℕ) :
    ContDiffOn ℝ n (wdwWave ψ s₀) nappe := by
  have hsm : ContDiffOn ℝ n sOf nappe := sOf_contDiffOn.of_le le_top
  have hd : ∀ v ∈ nappe, v 0 + v 1 ≠ 0 := fun v hv => (nappe_add_pos hv).ne'
  have hx : ContDiffOn ℝ n xOf nappe := ContDiffOn.div (by fun_prop) (by fun_prop) hd
  have hy : ContDiffOn ℝ n yOf nappe := hsm.div (by fun_prop) hd
  have hc : ∀ {f : Coord 3 → ℝ}, ContDiffOn ℝ n f nappe → ContDiffOn ℝ n (fun v => (f v : ℂ)) nappe :=
    fun hf => Complex.ofRealCLM.contDiff.comp_contDiffOn hf
  have h1 : ContDiffOn ℝ n (fun v => (sOf v : ℂ) ^ (-s₀)) nappe := by
    refine ((hc (hsm.log fun v hv => (sOf_pos hv).ne')).mul contDiffOn_const (g := fun _ => -s₀)).cexp.congr ?_
    intro v hv
    show (sOf v : ℂ) ^ (-s₀) = Complex.exp ((Real.log (sOf v) : ℂ) * -s₀)
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (sOf_pos hv).ne'), Complex.ofReal_log (sOf_pos hv).le]
  exact h1.mul ((hψ n).comp ((hc hx).add ((hc hy).mul contDiffOn_const)) fun v hv => mem_upper (yOf_pos hv))

theorem HeckeWave.hypLap_eq (h : HeckeWave ψ s₀ lam) : ∀ z ∈ upper, hypLap ψ z = s₀ * (1 - s₀) * ψ z := by
  intro z hz
  have := h.lap ⟨z, hz⟩
  unfold RH.SelbergHalf.lap at this
  norm_num at this
  exact this

/-- **A Hecke wave of the table gives a solution of the Wheeler–DeWitt equation** on the nappe. -/
theorem wdwWave_solves (h : HeckeWave ψ s₀ lam) : ∀ v ∈ nappe, wdwOp (wdwWave ψ s₀) v = 0 := by
  obtain ⟨p, hp, hne⟩ := h.ne
  refine (separation (R := fun s : ℝ => (s : ℂ) ^ (-s₀)) (by exact_mod_cast wdwWave_contDiffOn h.smooth s₀ 2)
    (fun s x y hs hy => wdwWave_polar ψ s₀ hs hy) ⟨1, one_pos, by simp⟩ ⟨_, mem_upper hp.2.2.1, hne⟩).2
    ⟨s₀ * (1 - s₀), HeckeWave.hypLap_eq h, (radialEq_pow s₀).1⟩

/-! ## 2. The walls -/

/-- The boundary of the chamber on its three walls, without the apex: `0 ≤ v₀ ≤ v₁ ≤ v₂`, `v ≠ 0`, with one equality. -/
def wallPoint (v : Coord 3) : Prop :=
  0 ≤ v 0 ∧ v 0 ≤ v 1 ∧ v 1 ≤ v 2 ∧ v ≠ 0 ∧ (v 0 = 0 ∨ v 0 = v 1 ∨ v 1 = v 2)

/-- On the walls inside the nappe the function is `0`. -/
theorem wdwWave_wall (hw : Walls ψ) (s₀ : ℂ) {v : Coord 3} (hv : wallPoint v) (hn : v ∈ nappe) :
    wdwWave ψ s₀ v = 0 := by
  obtain ⟨h0, h1, h2, -, h3⟩ := hv
  have hs := sOf_pos hn
  have hy := yOf_pos hn
  have hsy : 0 < sOf v / yOf v := div_pos hs hy
  have e := betaVec_unpolar hn
  have hW := walls_iff (x := xOf v) hs hy
  rw [e] at hW
  have e0 : v 0 = sOf v / yOf v * xOf v := by
    conv_lhs => rw [← e]
    rw [betaVec_zero]; ring
  have e1 : v 1 = sOf v / yOf v * (1 - xOf v) := by
    conv_lhs => rw [← e]
    rw [betaVec_one]; ring
  have e2 : v 2 = sOf v / yOf v * (xOf v * (xOf v - 1) + yOf v ^ 2) := by
    conv_lhs => rw [← e]
    rw [betaVec_two]; ring
  have k0 : 0 ≤ xOf v := by
    rw [e0] at h0
    exact nonneg_of_mul_nonneg_right h0 hsy
  have k1 : xOf v ≤ 1 / 2 := by
    rw [e0, e1] at h1
    linarith [le_of_mul_le_mul_left h1 hsy]
  have k2 : 1 ≤ xOf v ^ 2 + yOf v ^ 2 := by
    rw [e1, e2] at h2
    nlinarith [le_of_mul_le_mul_left h2 hsy]
  have := hw (xOf v) (yOf v) k0 k1 hy k2 (h3.imp hW.1.1 (Or.imp hW.2.1.1 hW.2.2.1))
  rw [wdwWave, this, mul_zero]

/-- The modulus of `s^(−s₀)` for `Re s₀ = ½`. -/
theorem norm_time {s : ℝ} (hs : 0 < s) (h : s₀.re = 1 / 2) : ‖(s : ℂ) ^ (-s₀)‖ = s ^ (-(1 / 2) : ℝ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hs, Complex.neg_re, h]

/-- Near the null ray: with `d = v₀ + v₁` small, `|Ψ| ≤ D · d^(−½) e^(−π √(v₂) d^(−½))` on the chamber. -/
theorem wdwWave_cusp_bound (h : HeckeWave ψ s₀ lam) : ∃ D : ℝ, 0 ≤ D ∧ ∀ v ∈ chamber, v 0 + v 1 ≤ v 2 →
    ‖wdwWave ψ s₀ v‖ ≤ D * ((√(v 0 + v 1))⁻¹ * Real.exp (-(Real.pi * √(v 2)) * (√(v 0 + v 1))⁻¹)) := by
  obtain ⟨D, hD0, hD⟩ := h.cusp_decay
  refine ⟨D, hD0, fun v hv hle => ?_⟩
  have hn := chamber_subset hv
  have hd := nappe_add_pos hn
  have hs := sOf_pos hn
  have hy := yOf_pos hn
  have hv2 : 0 < v 2 := by linarith
  have hsd : 0 < √(v 0 + v 1) := Real.sqrt_pos.2 hd
  -- `y ≥ √v₂ / √d`
  have hylb : √(v 2) * (√(v 0 + v 1))⁻¹ ≤ yOf v := by
    have h1 : √(v 2) * √(v 0 + v 1) ≤ sOf v := by
      rw [← Real.sqrt_mul hv2.le]
      refine Real.sqrt_le_sqrt ?_
      nlinarith [mul_pos hv.1 (hv.1.trans hv.2.1)]
    have h2 : √(v 0 + v 1) * √(v 0 + v 1) = v 0 + v 1 := Real.mul_self_sqrt hd.le
    rw [yOf, le_div_iff₀ hd]
    calc √(v 2) * (√(v 0 + v 1))⁻¹ * (v 0 + v 1) = √(v 2) * (√(v 0 + v 1))⁻¹ * (√(v 0 + v 1) * √(v 0 + v 1)) := by
          rw [h2]
      _ = √(v 2) * √(v 0 + v 1) := by field_simp
      _ ≤ sOf v := h1
  have hy1 : 1 ≤ yOf v := by
    refine le_trans ?_ hylb
    rw [← div_eq_mul_inv, one_le_div hsd]
    exact Real.sqrt_le_sqrt hle
  have hb := hD (xOf v) (yOf v) hy1
  -- `s^(−½) √y = d^(−½)`
  have hsq : sOf v ^ (-(1 / 2) : ℝ) * √(yOf v) = (√(v 0 + v 1))⁻¹ := by
    rw [Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow, yOf, Real.sqrt_div hs.le]
    have : √(sOf v) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
    field_simp
  rw [wdwWave, norm_mul, norm_time hs h.half]
  calc sOf v ^ (-(1 / 2) : ℝ) * ‖ψ (xOf v + yOf v * Complex.I)‖
      ≤ sOf v ^ (-(1 / 2) : ℝ) * (D * (√(yOf v) * Real.exp (-Real.pi * yOf v))) := by gcongr
    _ = D * ((√(v 0 + v 1))⁻¹ * Real.exp (-Real.pi * yOf v)) := by rw [← hsq]; ring
    _ ≤ _ := by
      have he : -Real.pi * yOf v ≤ -(Real.pi * √(v 2)) * (√(v 0 + v 1))⁻¹ := by
        have := mul_le_mul_of_nonneg_left hylb Real.pi_pos.le
        linarith
      have := Real.exp_le_exp.2 he
      gcongr

/-- **The wall condition**: from inside the chamber the solution tends to `0` at every point of the three walls but the apex. -/
theorem wdwWave_tendsto_wall (h : HeckeWave ψ s₀ lam) {v : Coord 3} (hv : wallPoint v) :
    Tendsto (wdwWave ψ s₀) (𝓝[chamber] v) (𝓝 0) := by
  by_cases hn : v ∈ nappe
  · have hc := ((wdwWave_contDiffOn h.smooth s₀ 0).continuousOn.continuousAt (isOpen_nappe.mem_nhds hn)).tendsto
    rw [wdwWave_wall h.walls s₀ hv hn] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  · obtain ⟨h0, h1, h2, hne, -⟩ := hv
    -- off the nappe a wall point is on the null ray `(0, 0, c)`, `c > 0`
    have hv2 : 0 < v 2 := by
      rcases (h0.trans (h1.trans h2)).eq_or_lt with h3 | h3
      · exact absurd (funext fun i => by fin_cases i <;> simp <;> linarith) hne
      · exact h3
    have hv1 : v 1 = 0 := by
      by_contra hc
      have h1' : 0 < v 1 := lt_of_le_of_ne (h0.trans h1) (Ne.symm hc)
      refine hn ⟨?_, ?_⟩
      · rw [dewitt_eq]
        nlinarith [mul_nonneg h0 h1'.le, mul_pos h1' hv2, mul_nonneg hv2.le h0]
      · rw [Fin.sum_univ_three]
        linarith
    have hv0 : v 0 = 0 := by linarith
    obtain ⟨D, hD0, hD⟩ := wdwWave_cusp_bound h
    set k : ℝ := Real.pi * √(v 2 / 2) with hk
    have hkpos : 0 < k := by positivity
    have hsum : Tendsto (fun u : Coord 3 => √(u 0 + u 1)) (𝓝[chamber] v) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hct : Continuous fun u : Coord 3 => √(u 0 + u 1) := by fun_prop
        have := (hct.tendsto v).mono_left (nhdsWithin_le_nhds (s := chamber))
        simpa [hv0, hv1] using this
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact Real.sqrt_pos.2 (nappe_add_pos (chamber_subset hu))
    have hlim : Tendsto (fun u : Coord 3 => D * ((√(u 0 + u 1))⁻¹ * Real.exp (-k * (√(u 0 + u 1))⁻¹)))
        (𝓝[chamber] v) (𝓝 0) := by
      have h3 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 k hkpos).comp (tendsto_inv_nhdsGT_zero.comp hsum)
      simpa using h3.const_mul D
    refine squeeze_zero_norm' ?_ hlim
    have ev1 : ∀ᶠ u in 𝓝 v, v 2 / 2 < u 2 :=
      (continuous_apply (2 : Fin 3)).continuousAt.eventually (lt_mem_nhds (by linarith))
    have ev2 : ∀ᶠ u in 𝓝 v, u 0 + u 1 < v 2 / 2 := by
      have hct : Continuous fun u : Coord 3 => u 0 + u 1 := by fun_prop
      refine hct.continuousAt.eventually (gt_mem_nhds ?_)
      show v 0 + v 1 < v 2 / 2
      rw [hv0, hv1]
      linarith
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ev1, nhdsWithin_le_nhds ev2] with u hu hu1 hu2
    refine (hD u hu (by linarith)).trans ?_
    have hpos : 0 < √(u 0 + u 1) := Real.sqrt_pos.2 (nappe_add_pos (chamber_subset hu))
    have hkle : k ≤ Real.pi * √(u 2) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu1.le) Real.pi_pos.le
    gcongr

/-- **The apex is not such a point**: the solution does not tend to `0` there, since along a ray of the chamber its modulus is
`s^(−½) |ψ|` with `s → 0`. -/
theorem wdwWave_apex (h : HeckeWave ψ s₀ lam) : ¬ Tendsto (wdwWave ψ s₀) (𝓝[chamber] 0) (𝓝 0) := by
  intro h0
  obtain ⟨p, hp, hne⟩ := h.ne
  have hγ : Tendsto (fun s : ℝ => betaVec s p.1 p.2) (𝓝[>] 0) (𝓝[chamber] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · refine tendsto_pi_nhds.2 fun i => ?_
      have := ((hasDerivAt_s 0 p.1 p.2 i).continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      convert this using 2
      fin_cases i <;> simp
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (betaVec_mem_chamber hs hp.2.2.1).2 hp
  have h1 := (h0.comp hγ).norm
  rw [norm_zero] at h1
  have h2 : Tendsto (fun s : ℝ => s ^ (-(1 / 2) : ℝ) * ‖ψ (p.1 + p.2 * Complex.I)‖) (𝓝[>] 0) atTop :=
    (tendsto_rpow_neg_nhdsGT_zero (by norm_num)).atTop_mul_const (norm_pos_iff.2 hne)
  refine not_tendsto_nhds_of_tendsto_atTop h2 0 (h1.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  show ‖wdwWave ψ s₀ (betaVec s p.1 p.2)‖ = _
  rw [wdwWave_polar ψ s₀ hs hp.2.2.1, norm_mul, norm_time hs h.half]

/-! ## 3. Linear independence -/

theorem tile_betaVec {z : ℍ} (hz : z ∈ tile) : betaVec 1 z.re z.im ∈ chamber := by
  refine (betaVec_mem_chamber one_pos z.im_pos).2 ⟨hz.1, hz.2.1, z.im_pos, ?_⟩
  have h := hz.2.2
  rw [Complex.normSq_apply] at h
  show 1 < (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2
  nlinarith

theorem HeckeWave.integrable_sq (h : HeckeWave ψ s₀ lam) :
    Integrable (fun z : ℍ => ‖ψ z‖ ^ 2) (volume.restrict tile) := by
  refine ⟨(h.continuous_upper.norm.pow 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun z => ?_)) h.lintegral_tile_ne_top.lt_top
  rw [enorm_pow, enorm_norm]

/-- The mass of a Hecke wave on the tile, as an integral, is not zero. -/
theorem HeckeWave.integral_sq_ne_zero (h : HeckeWave ψ s₀ lam) :
    ∫ z in tile, (starRingEnd ℂ) (ψ z) * ψ z ≠ 0 := by
  have e : ∀ z : ℍ, (starRingEnd ℂ) (ψ z) * ψ z = ((‖ψ z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [e]
  rw [integral_complex_ofReal]
  intro h0
  have h1 : ∫ z in tile, ‖ψ z‖ ^ 2 = 0 := by exact_mod_cast h0
  rw [integral_eq_zero_iff_of_nonneg (fun z => by positivity) (HeckeWave.integrable_sq h)] at h1
  refine h.lintegral_tile_ne_zero ?_
  rw [lintegral_congr_ae (g := fun _ => 0), lintegral_zero]
  filter_upwards [h1] with z hz
  have : ‖ψ z‖ = 0 := by simpa using hz
  rw [← ofReal_norm, this]
  simp

/-- **Hecke waves orthogonal on the tile give solutions linearly independent on the chamber.** -/
theorem wdwWave_linearIndependent {ψ : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {lam : ℕ → ℕ → ℂ}
    (h : ∀ j, HeckeWave (ψ j) (s j) (lam j))
    (ho : ∀ i j, i ≠ j → ∫ z in tile, (starRingEnd ℂ) (ψ i z) * ψ j z = 0) :
    LinearIndependent ℂ fun j => chamber.domRestrict (wdwWave (ψ j) (s j)) := by
  classical
  rw [linearIndependent_iff']
  intro S g hg i hi
  have h0 : ∀ z ∈ tile, ∑ j ∈ S, g j * ψ j z = 0 := by
    intro z hz
    have h1 := congrFun hg ⟨betaVec 1 z.re z.im, tile_betaVec hz⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul, Pi.zero_apply] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [wdwWave_polar _ _ one_pos z.im_pos, Complex.ofReal_one, Complex.one_cpow, one_mul]
    congr 2
    exact (Complex.re_add_im (z : ℂ)).symm
  have hint : ∀ j, Integrable (fun z : ℍ => (starRingEnd ℂ) (ψ i z) * ψ j z) (volume.restrict tile) := by
    intro j
    refine Integrable.mono' ((HeckeWave.integrable_sq (h i)).add (HeckeWave.integrable_sq (h j)))
      ((Complex.continuous_conj.comp (h i).continuous_upper).mul (h j).continuous_upper).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [norm_mul, RCLike.norm_conj]
    show ‖ψ i z‖ * ‖ψ j z‖ ≤ ‖ψ i z‖ ^ 2 + ‖ψ j z‖ ^ 2
    nlinarith [sq_nonneg (‖ψ i z‖ - ‖ψ j z‖), sq_nonneg (‖ψ i z‖), sq_nonneg (‖ψ j z‖)]
  have h2 : ∫ z in tile, ∑ j ∈ S, g j * ((starRingEnd ℂ) (ψ i z) * ψ j z) = 0 := by
    rw [setIntegral_congr_fun (g := fun _ => (0 : ℂ)) RH.BilliardBound.isOpen_tile.measurableSet, integral_zero]
    intro z hz
    show ∑ j ∈ S, g j * ((starRingEnd ℂ) (ψ i z) * ψ j z) = 0
    calc _ = (starRingEnd ℂ) (ψ i z) * ∑ j ∈ S, g j * ψ j z := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [h0 z hz, mul_zero]
  rw [integral_finsetSum _ fun j _ => (hint j).const_mul (g j)] at h2
  simp_rw [integral_const_mul] at h2
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [ho i j hj.symm, mul_zero]) (fun hc => absurd hi hc)] at h2
  exact (mul_eq_zero.1 h2).resolve_right (HeckeWave.integral_sq_ne_zero (h i))

/-! ## 4. The solutions -/

/-- **Solutions of the Wheeler–DeWitt equation with the wall condition.** There is a sequence of functions `Ψ_j` of the three
scale factors, linearly independent on the chamber `0 < β₁ < β₂ < β₃`, each smooth with `wdwOp Ψ_j = 0` there, tending to `0`
from inside at each of the walls `β₁ = 0`, `β₁ = β₂`, `β₂ = β₃` (away from the apex), and equal to `s^(−s_j) ψ_j(x + iy)` in
the coordinates, with `ψ_j` a Hecke wave of the table and `Re s_j = ½`. -/
theorem exists_wdw_solutions : ∃ (Ψ : ℕ → Coord 3 → ℂ) (ψ : ℕ → ℂ → ℂ) (s : ℕ → ℂ) (lam : ℕ → ℕ → ℂ),
    (∀ j, HeckeWave (ψ j) (s j) (lam j) ∧ (s j).re = 1 / 2 ∧
      (∀ n : ℕ, ContDiffOn ℝ n (Ψ j) chamber) ∧
      (∀ v ∈ chamber, wdwOp (Ψ j) v = 0) ∧
      (∀ v, wallPoint v → Tendsto (Ψ j) (𝓝[chamber] v) (𝓝 0)) ∧
      ∀ t x y : ℝ, 0 < t → 0 < y → Ψ j (betaVec t x y) = (t : ℂ) ^ (-s j) * ψ j (x + y * Complex.I)) ∧
    LinearIndependent ℂ fun j => chamber.domRestrict (Ψ j) := by
  obtain ⟨ψ, s, lam, h, ho⟩ := RH.BilliardBound.exists_heckeWave_seq
  exact ⟨fun j => wdwWave (ψ j) (s j), ψ, s, lam,
    fun j => ⟨h j, (h j).half, fun n => (wdwWave_contDiffOn (h j).smooth (s j) n).mono chamber_subset,
      fun v hv => wdwWave_solves (h j) v (chamber_subset hv), fun v hv => wdwWave_tendsto_wall (h j) hv,
      fun t x y ht hy => wdwWave_polar (ψ j) (s j) ht hy⟩,
    wdwWave_linearIndependent h ho⟩

/-! ## 5. The time variable -/

/-- **The time dependence**: for `Re s₀ = ½` and `γ = Im s₀`, `s^(−s₀) = s^(−½) e^(−iγ log s)`: modulus `s^(−½)`, phase
`−γ log s`. -/
theorem time_factor {s : ℝ} (hs : 0 < s) (h : s₀.re = 1 / 2) :
    (s : ℂ) ^ (-s₀) = ((s ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * Complex.exp (((-(s₀.im * Real.log s) : ℝ) : ℂ) * Complex.I) := by
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have e : s₀ = ((1 / 2 : ℝ) : ℂ) + (s₀.im : ℂ) * Complex.I := by
    rw [← h]; exact (Complex.re_add_im s₀).symm
  rw [Complex.ofReal_cpow hs.le, Complex.cpow_def_of_ne_zero hsC, Complex.cpow_def_of_ne_zero hsC, ← Complex.exp_add,
    ← Complex.ofReal_log hs.le]
  congr 1
  conv_lhs => rw [e]
  push_cast
  ring

/-- **Every such solution decays as the inverse square root of the time variable**: `|Ψ(β(s, x, y))| = s^(−½) |ψ(x + iy)|`,
its time factor is `s^(−½) e^(−iγ log s)` with `γ = Im s₀` and `γ² ≥ 4π² − ¼`, it is at most `B s^(−½)` for one `B` on the
nappe, and it tends to `0` as `s → ∞` at each point of the upper half plane. -/
theorem wdw_time (h : HeckeWave ψ s₀ lam) :
    (∀ s x y : ℝ, 0 < s → 0 < y → wdwWave ψ s₀ (betaVec s x y) =
      ((s ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) * Complex.exp (((-(s₀.im * Real.log s) : ℝ) : ℂ) * Complex.I) *
        ψ (x + y * Complex.I)) ∧
    (∀ s x y : ℝ, 0 < s → 0 < y →
      ‖wdwWave ψ s₀ (betaVec s x y)‖ = s ^ (-(1 / 2) : ℝ) * ‖ψ (x + y * Complex.I)‖) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ v ∈ nappe, ‖wdwWave ψ s₀ v‖ ≤ B * sOf v ^ (-(1 / 2) : ℝ)) ∧
    (∀ x y : ℝ, 0 < y → Tendsto (fun s : ℝ => wdwWave ψ s₀ (betaVec s x y)) atTop (𝓝 0)) ∧
    4 * Real.pi ^ 2 - 1 / 4 ≤ s₀.im ^ 2 := by
  have hn : ∀ s x y : ℝ, 0 < s → 0 < y →
      ‖wdwWave ψ s₀ (betaVec s x y)‖ = s ^ (-(1 / 2) : ℝ) * ‖ψ (x + y * Complex.I)‖ := fun s x y hs hy => by
    rw [wdwWave_polar ψ s₀ hs hy, norm_mul, norm_time hs h.half]
  refine ⟨fun s x y hs hy => by rw [wdwWave_polar ψ s₀ hs hy, time_factor hs h.half], hn, ?_, ?_, ?_⟩
  · obtain ⟨B, hB0, hB⟩ := h.bounded
    refine ⟨B, hB0, fun v hv => ?_⟩
    rw [wdwWave, norm_mul, norm_time (sOf_pos hv) h.half, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB ⟨_, mem_upper (yOf_pos hv)⟩) (Real.rpow_nonneg (sOf_pos hv).le _)
  · intro x y hy
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := (tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).mul_const ‖ψ (x + y * Complex.I)‖
    rw [zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    exact (hn s x y hs hy).symm
  · exact (RH.BilliardBound.wave_on_half_line (by exact_mod_cast h.smooth 2) h.walls h.finite_energy h.ne
      (fun q hq => h.lap ⟨q.1 + q.2 * Complex.I, mem_upper hq.2.2.1⟩)).2.2

end RH.GravityLaw.DeWittWave
