import Vendor.Whole.Jan01.PairWaves.Source
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The field that a source sends out along the light cone solves the wave equation with that source

No Green's function of the wave equation, and none of the Laplacian, was in the tree. This file has the one of the wave equation in three dimensions of space.

* `Src`: a smooth function of time and place that is zero outside a fixed region of space, for all times.
* `Ret f (t, x) = ∫ f(t − |z|, x − z)/|z| dz`: what arrives at `x` at the time `t`, each piece late by its distance.
* **`ret_d`**: derivatives pass to the source. `ret_smooth`: the field is smooth, also inside the source.
* **`ret_wave`**: `−∂_t² u + Δu = −4π f` at every event, for `u = Ret f`.

**How.** The cone `|z|` is replaced by `√(|z|² + s²)`, where everything is smooth, and the integrand is a divergence up to two terms with `s²` in them (`flow_div`). One of them goes to `0` and the other to `4π f`, by the change of variable `z = s w` and `∫ 3 (1 + |w|²)^(−5/2) dw = 4π` (`four_pi`).

**Triviality check.** Kirchhoff's retarded potential is known. The theorem is at every event, with no distributions.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology MeasureTheory Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Linearised
open scoped ContDiff

/-! ## 1. The cone, made smooth -/

/-- `√(|z|² + s²)`. -/
def rho (s : ℝ) (z : Coord 3) : ℝ := √(z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + s ^ 2)

theorem rho_zero (z : Coord 3) : rho 0 z = radius z := by simp [rho, radius]

theorem rho_sq (s : ℝ) (z : Coord 3) : rho s z ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)

theorem rho_nonneg (s : ℝ) (z : Coord 3) : 0 ≤ rho s z := Real.sqrt_nonneg _

theorem rho_pos {s : ℝ} (hs : 0 < s) (z : Coord 3) : 0 < rho s z := Real.sqrt_pos.2 (by positivity)

theorem radius_le_rho (s : ℝ) (z : Coord 3) : radius z ≤ rho s z := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])

theorem norm_le_radius (z : Coord 3) : ‖z‖ ≤ radius z := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => Real.abs_le_sqrt ?_
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]

theorem rho_smul {s : ℝ} (hs : 0 < s) (w : Coord 3) : rho s (s • w) = s * rho 1 w := by
  rw [rho, rho, ← Real.sqrt_sq hs.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
  congr 1; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem rho_continuous : Continuous fun x : ℝ × Coord 3 => rho x.1 x.2 := by unfold rho; fun_prop

theorem contDiff_rho {s : ℝ} (hs : 0 < s) : ContDiff ℝ ∞ (rho s) := by
  refine ContDiff.sqrt (by fun_prop) fun z => ?_
  positivity

theorem d_rho {s : ℝ} (hs : 0 < s) (i : Fin 3) (z : Coord 3) : coordPartial i (rho s) z = z i * (rho s z)⁻¹ := by
  have hc : ∀ j : Fin 3, DifferentiableAt ℝ (fun x : Coord 3 => x j) z := fun j => by fun_prop
  have hd : DifferentiableAt ℝ (fun x : Coord 3 => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + s ^ 2) z := by fun_prop
  have hq : coordPartial i (fun x : Coord 3 => x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + s ^ 2) z = 2 * z i := by
    rw [coordPartial_add (((hc 0).fun_pow 2 |>.fun_add ((hc 1).fun_pow 2)).fun_add ((hc 2).fun_pow 2)) (differentiableAt_const _), coordPartial_add ((hc 0).fun_pow 2 |>.fun_add ((hc 1).fun_pow 2)) ((hc 2).fun_pow 2),
      coordPartial_add ((hc 0).fun_pow 2) ((hc 1).fun_pow 2), coordPartial_pow (hc 0), coordPartial_pow (hc 1), coordPartial_pow (hc 2), coordPartial_const]
    fin_cases i <;> simp
  have hp : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + s ^ 2 ≠ 0 := by positivity
  have hs' := Real.hasDerivAt_sqrt hp
  change coordPartial i (fun y => √(y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + s ^ 2)) z = _
  rw [coordPartial_real_comp hs'.differentiableAt hd, hs'.deriv, hq]
  have := (rho_pos hs z).ne'
  rw [rho] at this ⊢
  field_simp

/-- Space into space and time, at the time 0. -/
def inc : Coord 3 →L[ℝ] Coord 4 := ContinuousLinearMap.pi (Fin.cons 0 fun i => ContinuousLinearMap.proj i)

theorem inc_zero (z : Coord 3) : inc z 0 = 0 := rfl
theorem inc_succ (z : Coord 3) (i : Fin 3) : inc z i.succ = z i := rfl

theorem inc_single (i : Fin 3) : inc (Pi.single i 1) = Pi.single i.succ 1 := by
  funext a
  refine Fin.cases ?_ (fun j => ?_) a
  · rw [inc_zero, Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm]
  · rw [inc_succ]
    by_cases h : j = i
    · subst h; simp
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h' => h (Fin.succ_injective _ h')]

/-- The event `(√(|z|² + s²), z)`. For `s = 0` it is on the light cone. -/
def tip (s : ℝ) (z : Coord 3) : Coord 4 := rho s z • Pi.single 0 1 + inc z

theorem tip_zero (s : ℝ) (z : Coord 3) : tip s z 0 = rho s z := by simp [tip, inc_zero]
theorem tip_succ (s : ℝ) (z : Coord 3) (i : Fin 3) : tip s z i.succ = z i := by simp [tip, inc_succ]

theorem space_tip (p : Coord 4) (s : ℝ) (z : Coord 3) : space (p - tip s z) = space p - z := by
  funext i; show (p - tip s z) i.succ = p i.succ - z i; rw [Pi.sub_apply, tip_succ]

theorem tip_continuous : Continuous fun x : ℝ × Coord 3 => tip x.1 x.2 := (rho_continuous.smul continuous_const).add (inc.continuous.comp continuous_snd)

theorem tip_smul {s : ℝ} (hs : 0 < s) (w : Coord 3) : tip s (s • w) = s • tip 1 w := by
  rw [tip, tip, rho_smul hs, smul_add, smul_smul, map_smul]

/-! ## 2. Sources -/

/-- A smooth function of time and place that is zero outside one bounded region of space at all times. -/
structure Src (f : Coord 4 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  supp : ∃ a : ℝ, ∀ q, f q ≠ 0 → ‖space q‖ ≤ a

section src
variable {f g : Coord 4 → ℝ}

theorem fderiv_supp {a : ℝ} (h : ∀ q, f q ≠ 0 → ‖space q‖ ≤ a) (q : Coord 4) (hq : fderiv ℝ f q ≠ 0) : ‖space q‖ ≤ a := by
  by_contra hc
  rw [not_le] at hc
  have e : f =ᶠ[𝓝 q] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const (space.continuous.norm)).mem_nhds hc] with r hr
    by_contra h0; exact absurd (h r h0) (not_le.2 hr)
  exact hq (by rw [e.fderiv_eq]; simp)

theorem Src.dir (hf : Src f) (y : Coord 4) : Src fun q => fderiv ℝ f q y := by
  obtain ⟨a, ha⟩ := hf.supp
  exact ⟨(hf.smooth.fderiv_right (by simp)).clm_apply contDiff_const, a, fun q hq => fderiv_supp ha q fun h => hq (by rw [h]; rfl)⟩

theorem Src.d (hf : Src f) (a : Fin 4) : Src (coordPartial a f) := hf.dir _

theorem Src.add (hf : Src f) (hg : Src g) : Src fun q => f q + g q := by
  obtain ⟨a, ha⟩ := hf.supp; obtain ⟨b, hb⟩ := hg.supp
  refine ⟨hf.smooth.add hg.smooth, max a b, fun q hq => ?_⟩
  by_cases h : f q = 0
  · exact (hb q fun h' => hq (by rw [h, h', add_zero])).trans (le_max_right _ _)
  · exact (ha q h).trans (le_max_left _ _)

/-- A source times any smooth function is a source. -/
theorem Src.mul (hf : Src f) {w : Coord 4 → ℝ} (hw : ContDiff ℝ ∞ w) : Src fun q => w q * f q := by
  obtain ⟨a, ha⟩ := hf.supp
  exact ⟨hw.mul hf.smooth, a, fun q hq => ha q (right_ne_zero_of_mul hq)⟩

theorem Src.smul (hf : Src f) (c : ℝ) : Src fun q => c * f q := hf.mul contDiff_const

theorem Src.zero : Src fun _ => 0 := ⟨contDiff_const, 0, fun _ h => absurd rfl h⟩

theorem Src.sum {ι : Type*} (s : Finset ι) {F : ι → Coord 4 → ℝ} (h : ∀ i ∈ s, Src (F i)) : Src fun q => ∑ i ∈ s, F i q := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Src.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Src.diff (hf : Src f) : Differentiable ℝ f := hf.smooth.differentiable (by simp)

/-- One bound for a source, on all the cones from events near `p`. -/
theorem cone_bound {V : Type*} [NormedAddCommGroup V] {h : Coord 4 → V} (hc : Continuous h) {a : ℝ} (ha : ∀ q, h q ≠ 0 → ‖space q‖ ≤ a) (p : Coord 4) :
    ∃ B C : ℝ, 0 ≤ C ∧ ∀ p' ∈ Metric.closedBall p 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, ‖h (p' - tip s z)‖ ≤ C ∧ (h (p' - tip s z) ≠ 0 → ‖z‖ ≤ B) := by
  have hz : ∀ p' ∈ Metric.closedBall p 1, ∀ s z, h (p' - tip s z) ≠ 0 → ‖z‖ ≤ ‖p‖ + 1 + a := fun p' hp s z h0 => by
    have h1 := ha _ h0
    rw [space_tip] at h1
    have h2 : ‖space p'‖ ≤ ‖p'‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm p' i.succ
    have h3 : ‖p'‖ ≤ ‖p‖ + 1 := by
      have : ‖p' - p‖ ≤ 1 := by rw [← dist_eq_norm]; exact hp
      linarith [norm_le_norm_add_norm_sub' p' p]
    have h4 : ‖z‖ ≤ ‖space p'‖ + ‖space p' - z‖ := by
      have := norm_sub_le (space p') (space p' - z); rwa [sub_sub_cancel] at this
    linarith
  have hK : IsCompact (Metric.closedBall p 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Coord 3) (‖p‖ + 1 + a))) := (isCompact_closedBall p 1).prod (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hF : Continuous fun x : Coord 4 × ℝ × Coord 3 => h (x.1 - tip x.2.1 x.2.2) := hc.comp (continuous_fst.sub (tip_continuous.comp continuous_snd))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨‖p‖ + 1 + a, max C 0, le_max_right _ _, fun p' hp s hs z => ⟨?_, hz p' hp s z⟩⟩
  by_cases h0 : h (p' - tip s z) = 0
  · rw [h0, norm_zero]; exact le_max_right _ _
  · exact (hC (p', s, z) ⟨hp, hs, mem_closedBall_zero_iff.2 (hz p' hp s z h0)⟩).trans (le_max_left _ _)

end src

/-! ## 3. What arrives -/

/-- **The retarded field**: what arrives at the event `p` from the source `f`, each piece late by its distance and weaker by it. -/
def Ret (f : Coord 4 → ℝ) (p : Coord 4) : ℝ := ∫ z : Coord 3, (radius z)⁻¹ * f (p - tip 0 z)

theorem inv_radius_le (z : Coord 3) : (radius z)⁻¹ ≤ ‖z‖⁻¹ := by
  by_cases h : z = 0
  · subst h; simp [radius]
  · exact inv_anti₀ (norm_pos_iff.2 h) (norm_le_radius z)

/-- `1/|z|` can be integrated over a bounded region. -/
theorem int_inv (B C : ℝ) : Integrable fun z : Coord 3 => (Metric.closedBall (0 : Coord 3) B).indicator (fun z => C * ‖z‖⁻¹) z := by
  have h := (integrable_fun_norm_addHaar (E := Coord 3) volume (f := (Iic B).indicator fun r => C * r⁻¹)).2 (by
    have e : EqOn (fun y : ℝ => y ^ (Module.finrank ℝ (Coord 3) - 1) • (Iic B).indicator (fun r => C * r⁻¹) y) ((Iic B).indicator fun y => C * y) (Ioi 0) := fun y hy => by
      have hy : 0 < y := hy
      by_cases h : y ∈ Iic B
      · simp only [indicator_of_mem h, Module.finrank_fin_fun, smul_eq_mul]; norm_num; field_simp
      · simp only [indicator_of_notMem h, smul_zero]
    rw [integrableOn_congr_fun e measurableSet_Ioi, IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn, Measure.restrict_restrict measurableSet_Iic]
    have : Iic B ∩ Ioi 0 ⊆ Icc 0 B := fun y hy => ⟨hy.2.le, hy.1⟩
    exact ((continuous_const.mul continuous_id).integrableOn_Icc).mono_set this)
  refine h.congr (.of_forall fun z => ?_)
  beta_reduce
  by_cases hz : ‖z‖ ≤ B
  · rw [indicator_of_mem (show z ∈ Metric.closedBall (0 : Coord 3) B from mem_closedBall_zero_iff.2 hz)]; exact indicator_of_mem (show ‖z‖ ∈ Iic B from hz) _
  · rw [indicator_of_notMem (show z ∉ Metric.closedBall (0 : Coord 3) B from fun h => hz (mem_closedBall_zero_iff.1 h))]; exact indicator_of_notMem (show ‖z‖ ∉ Iic B from hz) _

theorem radius_measurable : Measurable radius := by unfold radius; fun_prop

theorem tip_cont (s : ℝ) : Continuous (tip s) := tip_continuous.comp (Continuous.prodMk_right s)

section ret
variable {f : Coord 4 → ℝ}

theorem ret_hasFDerivAt (hf : Src f) (p : Coord 4) :
    Integrable (fun z : Coord 3 => (radius z)⁻¹ • fderiv ℝ f (p - tip 0 z)) ∧ HasFDerivAt (Ret f) (∫ z : Coord 3, (radius z)⁻¹ • fderiv ℝ f (p - tip 0 z)) p := by
  obtain ⟨a, ha⟩ := hf.supp
  obtain ⟨B, C, C0, h⟩ := cone_bound (hf.smooth.continuous_fderiv (by simp)) (fderiv_supp ha) p
  obtain ⟨B', C', C0', h'⟩ := cone_bound hf.smooth.continuous ha p
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have bd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {u : Coord 4 → V} {B C : ℝ}, (∀ p' ∈ Metric.closedBall p 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, ‖u (p' - tip s z)‖ ≤ C ∧ (u (p' - tip s z) ≠ 0 → ‖z‖ ≤ B)) →
      ∀ p' ∈ Metric.closedBall p 1, ∀ z, ‖(radius z)⁻¹ • u (p' - tip 0 z)‖ ≤ (Metric.closedBall (0 : Coord 3) B).indicator (fun z => C * ‖z‖⁻¹) z := fun {V} _ _ {u B C} h p' hp z => by
    obtain ⟨h1, h2⟩ := h p' hp 0 z0 z
    have r0 : 0 ≤ (radius z)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    by_cases hz : ‖z‖ ≤ B
    · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hz), norm_smul, Real.norm_of_nonneg r0, mul_comm]
      exact mul_le_mul h1 (inv_radius_le z) r0 ((norm_nonneg _).trans h1)
    · have : u (p' - tip 0 z) = 0 := by by_contra h0; exact hz (h2 h0)
      rw [indicator_of_notMem fun h => hz (mem_closedBall_zero_iff.1 h), this, smul_zero, norm_zero]
  have mf : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [SecondCountableTopology V] {u : Coord 4 → V}, Continuous u → ∀ p', AEStronglyMeasurable (fun z : Coord 3 => (radius z)⁻¹ • u (p' - tip 0 z)) := fun {V} _ _ _ {u} hu p' =>
    radius_measurable.inv.aestronglyMeasurable.smul (hu.comp (continuous_const.sub (tip_cont 0))).aestronglyMeasurable
  have pp : p ∈ Metric.closedBall p 1 := Metric.mem_closedBall_self zero_le_one
  have i1 := (int_inv B C).mono' (mf (hf.smooth.continuous_fderiv (by simp)) p) (.of_forall (bd h p pp))
  have i0 := (int_inv B' C').mono' (mf hf.smooth.continuous p) (.of_forall (bd h' p pp))
  refine ⟨i1, hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun p z => (radius z)⁻¹ * f (p - tip 0 z)) (F' := fun p z => (radius z)⁻¹ • fderiv ℝ f (p - tip 0 z)) (Metric.closedBall_mem_nhds p one_pos) (.of_forall fun p' => mf hf.smooth.continuous p') i0 i1.1 (.of_forall fun z p' hp => bd h p' hp z) (int_inv B C) (.of_forall fun z p' _ => ?_)⟩
  have := (hf.diff (p' - tip 0 z)).hasFDerivAt.comp p' ((hasFDerivAt_id p').sub_const (tip 0 z))
  exact this.const_mul _

theorem ret_dir (hf : Src f) (y p : Coord 4) : fderiv ℝ (Ret f) p y = Ret (fun q => fderiv ℝ f q y) p := by
  obtain ⟨h1, h2⟩ := ret_hasFDerivAt hf p
  rw [h2.fderiv, ContinuousLinearMap.integral_apply h1]
  rfl

/-- **Derivatives pass to the source.** -/
theorem ret_d (hf : Src f) (a : Fin 4) (p : Coord 4) : coordPartial a (Ret f) p = Ret (coordPartial a f) p := ret_dir hf _ p

/-- **The retarded field is smooth**, inside the source as well. -/
theorem ret_smooth (hf : Src f) : ContDiff ℝ ∞ (Ret f) := by
  refine contDiff_infty.2 fun n => ?_
  induction n generalizing f with
  | zero => exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun p => (ret_hasFDerivAt hf p).2.continuousAt)
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by push_cast; rfl, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun p => (ret_hasFDerivAt hf p).2.differentiableAt, by simp, fun y => ?_⟩
    have e : (fun p => fderiv ℝ (Ret f) p y) = Ret fun q => fderiv ℝ f q y := funext fun p => ret_dir hf y p
    rw [e]; exact ih (hf.dir y)

theorem ret_int (hf : Src f) (p : Coord 4) : Integrable fun z : Coord 3 => (radius z)⁻¹ * f (p - tip 0 z) := by
  obtain ⟨a, ha⟩ := hf.supp
  obtain ⟨B, C, C0, h⟩ := cone_bound hf.smooth.continuous ha p
  refine (int_inv B C).mono' (radius_measurable.inv.aestronglyMeasurable.mul (hf.smooth.continuous.comp (continuous_const.sub (tip_cont 0))).aestronglyMeasurable) (.of_forall fun z => ?_)
  obtain ⟨h1, h2⟩ := h p (Metric.mem_closedBall_self zero_le_one) 0 ⟨le_rfl, zero_le_one⟩ z
  have r0 : 0 ≤ (radius z)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  by_cases hz : ‖z‖ ≤ B
  · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hz), norm_mul, Real.norm_of_nonneg r0, mul_comm]
    exact mul_le_mul h1 (inv_radius_le z) r0 C0
  · have : f (p - tip 0 z) = 0 := by by_contra h0; exact hz (h2 h0)
    rw [indicator_of_notMem fun h => hz (mem_closedBall_zero_iff.1 h), this, mul_zero, norm_zero]

theorem ret_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) {F : ι → Coord 4 → ℝ} (h : ∀ i ∈ s, Src (F i)) (p : Coord 4) : Ret (fun q => ∑ i ∈ s, c i * F i q) p = ∑ i ∈ s, c i * Ret (F i) p := by
  simp only [Ret, Finset.mul_sum, ← integral_const_mul]
  rw [← integral_finsetSum s fun i hi => (ret_int (h i hi) p).const_mul (c i)]
  exact integral_congr_ae (.of_forall fun z => Finset.sum_congr rfl fun i _ => by ring)

end ret

/-! ## 4. The divergence -/

section flow
variable {f : Coord 4 → ℝ} {s : ℝ}

theorem d_cone {g : Coord 4 → ℝ} (hg : Differentiable ℝ g) (hs : 0 < s) (p : Coord 4) (i : Fin 3) (z : Coord 3) :
    coordPartial i (fun z => g (p - tip s z)) z = -(coordPartial i.succ g (p - tip s z) + coordPartial 0 g (p - tip s z) * (z i * (rho s z)⁻¹)) := by
  have h1 : HasFDerivAt (rho s) (fderiv ℝ (rho s) z) z := ((contDiff_rho hs).differentiable (by simp) z).hasFDerivAt
  have h2 : HasFDerivAt (tip s) ((fderiv ℝ (rho s) z).smulRight (Pi.single 0 1 : Coord 4) + inc) z := (h1.smul_const _).add inc.hasFDerivAt
  have h3 := (hg (p - tip s z)).hasFDerivAt.comp z (h2.const_sub p)
  have h4 : fderiv ℝ (rho s) z (Pi.single i 1) = z i * (rho s z)⁻¹ := d_rho hs i z
  show fderiv ℝ (g ∘ fun z => p - tip s z) z (Pi.single i 1) = _
  rw [h3.fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, add_apply, ContinuousLinearMap.smulRight_apply, h4, inc_single, map_neg, map_add, map_smul, smul_eq_mul, coordPartial]
  ring

theorem cone_diff {g : Coord 4 → ℝ} (hg : ContDiff ℝ ∞ g) (hs : 0 < s) (p : Coord 4) : ContDiff ℝ ∞ fun z => g (p - tip s z) :=
  hg.comp (contDiff_const.sub (((contDiff_rho hs).smul contDiff_const).add inc.contDiff))

theorem inv_rho_diff (hs : 0 < s) : ContDiff ℝ ∞ fun z => (rho s z)⁻¹ := (contDiff_rho hs).inv fun z => (rho_pos hs z).ne'

theorem d_inv_rho (hs : 0 < s) (i : Fin 3) (z : Coord 3) : coordPartial i (fun z => (rho s z)⁻¹) z = -(z i * (rho s z)⁻¹ ^ 3) := by
  have h0 := (rho_pos hs z).ne'
  rw [coordPartial_inv ((contDiff_rho hs).differentiable (by simp) z) h0, d_rho hs]
  field_simp

/-- The flow whose divergence is the wave equation along the cone. -/
def flow (f : Coord 4 → ℝ) (s : ℝ) (p : Coord 4) (i : Fin 3) (z : Coord 3) : ℝ :=
  -(coordPartial i.succ f (p - tip s z) * (rho s z)⁻¹) + coordPartial 0 f (p - tip s z) * (z i * (rho s z)⁻¹ ^ 2) + f (p - tip s z) * (z i * (rho s z)⁻¹ ^ 3)

/-- The main part of the divergence. -/
def main (f : Coord 4 → ℝ) (s : ℝ) (p : Coord 4) (z : Coord 3) : ℝ :=
  (∑ i : Fin 3, coordPartial i.succ (coordPartial i.succ f) (p - tip s z)) * (rho s z)⁻¹ - coordPartial 0 (coordPartial 0 f) (p - tip s z) * ((z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) * (rho s z)⁻¹ ^ 3)

theorem flow_div (hf : Src f) (hs : 0 < s) (p : Coord 4) (z : Coord 3) :
    ∑ i, coordPartial i (flow f s p i) z = main f s p z + 3 * s ^ 2 * (coordPartial 0 f (p - tip s z) * (rho s z)⁻¹ ^ 4) + 3 * s ^ 2 * (f (p - tip s z) * (rho s z)⁻¹ ^ 5) := by
  have h0 := (rho_pos hs z).ne'
  have hu : DifferentiableAt ℝ (fun z => (rho s z)⁻¹) z := (inv_rho_diff hs).differentiable (by simp) z
  have hx : ∀ i : Fin 3, DifferentiableAt ℝ (fun z : Coord 3 => z i) z := fun i => by fun_prop
  have hg : ∀ {g : Coord 4 → ℝ}, Src g → DifferentiableAt ℝ (fun z => g (p - tip s z)) z := fun hg => (cone_diff hg.smooth hs p).differentiable (by simp) z
  have each : ∀ i, coordPartial i (flow f s p i) z = coordPartial i.succ (coordPartial i.succ f) (p - tip s z) * (rho s z)⁻¹ - coordPartial 0 (coordPartial 0 f) (p - tip s z) * (z i ^ 2 * (rho s z)⁻¹ ^ 3)
      + coordPartial 0 f (p - tip s z) * ((rho s z)⁻¹ ^ 2 - 3 * z i ^ 2 * (rho s z)⁻¹ ^ 4) + f (p - tip s z) * ((rho s z)⁻¹ ^ 3 - 3 * z i ^ 2 * (rho s z)⁻¹ ^ 5) := fun i => by
    have c : coordPartial i.succ (coordPartial 0 f) (p - tip s z) = coordPartial 0 (coordPartial i.succ f) (p - tip s z) := coordPartial_comm (by exact_mod_cast (contDiff_infty.1 hf.smooth 2).contDiffAt) _ _
    have a1 := (hg (hf.d i.succ)).fun_mul hu
    have a2 := (hg (hf.d 0)).fun_mul ((hx i).fun_mul (hu.fun_pow 2))
    have a3 := (hg hf).fun_mul ((hx i).fun_mul (hu.fun_pow 3))
    show coordPartial i (fun z => -(coordPartial i.succ f (p - tip s z) * (rho s z)⁻¹) + coordPartial 0 f (p - tip s z) * (z i * (rho s z)⁻¹ ^ 2) + f (p - tip s z) * (z i * (rho s z)⁻¹ ^ 3)) z = _
    rw [coordPartial_add (a1.fun_neg.fun_add a2) a3, coordPartial_add a1.fun_neg a2, coordPartial_neg, coordPartial_mul (hg (hf.d i.succ)) hu, coordPartial_mul (hg (hf.d 0)) ((hx i).fun_mul (hu.fun_pow 2)), coordPartial_mul (hg hf) ((hx i).fun_mul (hu.fun_pow 3)),
      coordPartial_mul (hx i) (hu.fun_pow 2), coordPartial_mul (hx i) (hu.fun_pow 3), coordPartial_pow hu, coordPartial_pow hu, d_inv_rho hs, d_cone (hf.d i.succ).diff hs, d_cone (hf.d 0).diff hs, d_cone hf.diff hs, coordPartial_coord, c]
    simp; ring
  have q : (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) * (rho s z)⁻¹ ^ 2 = 1 - s ^ 2 * (rho s z)⁻¹ ^ 2 := by
    have := rho_sq s z
    have h2 : rho s z ^ 2 * (rho s z)⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
    linear_combination (rho s z)⁻¹ ^ 2 * (-this) + h2
  simp only [each, Fin.sum_univ_three, main]
  linear_combination (-3 * coordPartial 0 f (p - tip s z) * (rho s z)⁻¹ ^ 2 - 3 * f (p - tip s z) * (rho s z)⁻¹ ^ 3) * q

/-- The integral of a derivative of a smooth function that is zero far away is zero. -/
theorem integral_d {g : Coord 3 → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (i : Fin 3) : Integrable (coordPartial i g) ∧ ∫ z, coordPartial i g z = 0 := by
  have hd : Continuous fun z => fderiv ℝ g z (Pi.single i 1) := (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h1 : Integrable fun z => fderiv ℝ g z (Pi.single i 1) := hd.integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) _)
  refine ⟨h1, ?_⟩
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Coord 3))) (f := fun _ => (1 : ℝ)) (g := g) (v := Pi.single i 1) (by simp) (by simpa using h1) (by simpa using hg.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun z _ => hg.differentiable one_ne_zero z)
  show ∫ z, fderiv ℝ g z (Pi.single i 1) = 0
  simpa using h

theorem cone_compact {V : Type*} [NormedAddCommGroup V] {g : Coord 4 → V} {a : ℝ} (ha : ∀ q, g q ≠ 0 → ‖space q‖ ≤ a) (p : Coord 4) (s : ℝ) {h : Coord 3 → ℝ} (hh : ∀ z, g (p - tip s z) = 0 → h z = 0) : HasCompactSupport h := by
  refine HasCompactSupport.intro (isCompact_closedBall (space p) a) fun z hz => hh z ?_
  by_contra h0
  have := ha _ h0
  rw [space_tip, ← dist_eq_norm, dist_comm] at this
  exact hz this

theorem src_supp (hf : Src f) : ∃ a : ℝ, (∀ q, f q ≠ 0 → ‖space q‖ ≤ a) ∧ (∀ i q, coordPartial i f q ≠ 0 → ‖space q‖ ≤ a) ∧ ∀ i j q, coordPartial i (coordPartial j f) q ≠ 0 → ‖space q‖ ≤ a := by
  obtain ⟨a, ha⟩ := hf.supp
  have h1 : ∀ i q, coordPartial i f q ≠ 0 → ‖space q‖ ≤ a := fun i q hq => fderiv_supp ha q fun h => hq (by rw [coordPartial, h]; rfl)
  exact ⟨a, ha, h1, fun i j q hq => fderiv_supp (h1 j) q fun h => hq (by rw [coordPartial, h]; rfl)⟩

theorem piece_int {g : Coord 4 → ℝ} (hg : Src g) (hs : 0 < s) (p : Coord 4) {w : Coord 3 → ℝ} (hw : Continuous w) : Integrable fun z => g (p - tip s z) * w z := by
  obtain ⟨a, ha⟩ := hg.supp
  exact ((cone_diff hg.smooth hs p).continuous.mul hw).integrable_of_hasCompactSupport (cone_compact ha p s fun z h => by show g (p - tip s z) * w z = 0; rw [h, zero_mul])

theorem main_int (hf : Src f) (hs : 0 < s) (p : Coord 4) : Integrable (main f s p) := by
  have u := (inv_rho_diff hs).continuous
  have h1 := piece_int (Src.sum Finset.univ fun (i : Fin 3) _ => (hf.d i.succ).d i.succ) hs p u
  have h2 := piece_int ((hf.d 0).d 0) hs p (w := fun z => (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) * (rho s z)⁻¹ ^ 3) (by fun_prop)
  exact h1.sub h2

/-- The three pieces add to zero for every `s > 0`. -/
theorem pieces (hf : Src f) (hs : 0 < s) (p : Coord 4) : (∫ z, main f s p z) + 3 * s ^ 2 * (∫ z, coordPartial 0 f (p - tip s z) * (rho s z)⁻¹ ^ 4) + 3 * s ^ 2 * (∫ z, f (p - tip s z) * (rho s z)⁻¹ ^ 5) = 0 := by
  have u := (inv_rho_diff hs).continuous
  have i2 := piece_int (hf.d 0) hs p (w := fun z => (rho s z)⁻¹ ^ 4) (u.pow 4)
  have i3 := piece_int hf hs p (w := fun z => (rho s z)⁻¹ ^ 5) (u.pow 5)
  have j : Integrable fun z => main f s p z + 3 * s ^ 2 * (coordPartial 0 f (p - tip s z) * (rho s z)⁻¹ ^ 4) := (main_int hf hs p).add (i2.const_mul _)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (main_int hf hs p) (i2.const_mul _), ← integral_add j (i3.const_mul _)]
  rw [← integral_congr_ae (.of_forall fun z => flow_div hf hs p z)]
  obtain ⟨a, h0, h1, -⟩ := src_supp hf
  have un := inv_rho_diff hs
  have sm : ∀ i, ContDiff ℝ ∞ (flow f s p i) := fun i => by
    have x : ContDiff ℝ ∞ fun z : Coord 3 => z i := by fun_prop
    exact (((cone_diff (hf.d i.succ).smooth hs p).mul un).neg.add ((cone_diff (hf.d 0).smooth hs p).mul (x.mul (un.pow 2)))).add ((cone_diff hf.smooth hs p).mul (x.mul (un.pow 3)))
  have cs : ∀ i, HasCompactSupport (flow f s p i) := fun i => by
    refine HasCompactSupport.intro (isCompact_closedBall (space p) a) fun z hz => ?_
    have far : ∀ {g : Coord 4 → ℝ}, (∀ q, g q ≠ 0 → ‖space q‖ ≤ a) → g (p - tip s z) = 0 := fun hg => by
      by_contra h
      have := hg _ h
      rw [space_tip, ← dist_eq_norm, dist_comm] at this
      exact hz this
    simp only [flow, far h0, far (h1 _), zero_mul, neg_zero, add_zero]
  rw [integral_finsetSum _ fun i _ => (integral_d (by exact_mod_cast contDiff_infty.1 (sm i) 1) (cs i) i).1]
  exact Finset.sum_eq_zero fun i _ => (integral_d (by exact_mod_cast contDiff_infty.1 (sm i) 1) (cs i) i).2

end flow

/-! ## 5. The number `4π` -/

theorem inv_rho_le (w : Coord 3) : (rho 1 w)⁻¹ ≤ 2 * (1 + ‖w‖)⁻¹ := by
  have h1 : 1 ≤ rho 1 w := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)])
  have h2 := (norm_le_radius w).trans (radius_le_rho 1 w)
  have h3 : 0 < 1 + ‖w‖ := by positivity
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by linarith) h3]; linarith

theorem int_pow {k : ℕ} (hk : 4 ≤ k) : Integrable fun w : Coord 3 => (rho 1 w)⁻¹ ^ k := by
  have h := (integrable_one_add_norm (E := Coord 3) (μ := volume) (r := 4) (by simp; norm_num)).const_mul (2 ^ 4)
  refine h.mono' ((inv_rho_diff one_pos).continuous.pow k).aestronglyMeasurable (.of_forall fun w => ?_)
  have h0 : 0 ≤ (rho 1 w)⁻¹ := inv_nonneg.2 (rho_nonneg _ _)
  have h1 : (rho 1 w)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]))
  rw [Real.norm_of_nonneg (pow_nonneg h0 k)]
  calc (rho 1 w)⁻¹ ^ k ≤ (rho 1 w)⁻¹ ^ 4 := pow_le_pow_of_le_one h0 h1 hk
    _ ≤ (2 * (1 + ‖w‖)⁻¹) ^ 4 := pow_le_pow_left₀ h0 (inv_rho_le w) 4
    _ = 2 ^ 4 * (1 + ‖w‖) ^ (-(4 : ℝ)) := by rw [mul_pow, Real.rpow_neg (by positivity), inv_pow]; norm_cast

/-- **The number of the sphere**: `∫ 3 (1 + |w|²)^(−5/2) dw = 4π`. -/
theorem four_pi : ∫ w : Coord 3, 3 * (rho 1 w)⁻¹ ^ 5 = 4 * Real.pi := by
  have mp := PiLp.volume_preserving_ofLp (Fin 3)
  have e1 : ∫ w : Coord 3, 3 * (rho 1 w)⁻¹ ^ 5 = ∫ x : EuclideanSpace ℝ (Fin 3), 3 * (√(‖x‖ ^ 2 + 1))⁻¹ ^ 5 := by
    have h := mp.integral_comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding fun w : Coord 3 => 3 * (rho 1 w)⁻¹ ^ 5
    rw [← h]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have : rho 1 (WithLp.ofLp x) = √(‖x‖ ^ 2 + 1) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, rho]; simp [sq_abs]
    simp only [this]
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun r : ℝ => (r * (√(r ^ 2 + 1))⁻¹) ^ 3) (x ^ 2 * (3 * (√(x ^ 2 + 1))⁻¹ ^ 5)) x := fun x _ => by
    have p0 : x ^ 2 + 1 ≠ 0 := by positivity
    have s0 : √(x ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have sq : √(x ^ 2 + 1) ^ 2 = x ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have h0 : HasDerivAt (fun y : ℝ => y ^ 2 + 1) (2 * x) x := by simpa using (hasDerivAt_pow 2 x).add_const 1
    have h1 : HasDerivAt (fun y : ℝ => (√(y ^ 2 + 1))⁻¹) (-(x * (√(x ^ 2 + 1))⁻¹ ^ 3)) x := ((h0.sqrt p0).fun_inv s0).congr_deriv (by field_simp)
    have hu : (√(x ^ 2 + 1))⁻¹ ^ 2 * (x ^ 2 + 1) = 1 := by rw [inv_pow, sq, inv_mul_cancel₀ p0]
    refine (((hasDerivAt_id' x).fun_mul h1).fun_pow 3).congr_deriv ?_
    generalize (√(x ^ 2 + 1))⁻¹ = u at hu
    push_cast
    linear_combination (-3 * x ^ 2 * u ^ 3) * hu
  have lim : Tendsto (fun r : ℝ => (r * (√(r ^ 2 + 1))⁻¹) ^ 3) atTop (𝓝 1) := by
    have h1 : Tendsto (fun r : ℝ => √(1 + (r⁻¹) ^ 2)) atTop (𝓝 1) := by
      have := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_add 1
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp this
    have h2 := (h1.inv₀ one_ne_zero).pow 3
    rw [inv_one, one_pow] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    congr 1
    have : √(r ^ 2 + 1) = r * √(1 + (r⁻¹) ^ 2) := by
      rw [← Real.sqrt_sq hr.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le]; congr 1; field_simp
    rw [this, mul_inv, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have e2 : ∫ y in Ioi (0 : ℝ), y ^ 2 * (3 * (√(y ^ 2 + 1))⁻¹ ^ 5) = 1 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun x _ => by positivity) lim]; simp
  have h := integral_fun_norm_addHaar (E := EuclideanSpace ℝ (Fin 3)) volume fun r => 3 * (√(r ^ 2 + 1))⁻¹ ^ 5
  rw [e1, h]
  have v : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 1) = Real.pi * 4 / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three]; simp [ENNReal.toReal_ofReal, show (0 : ℝ) ≤ Real.pi * 4 / 3 by positivity]
  simp only [finrank_euclideanSpace, Fintype.card_fin, v, smul_eq_mul, nsmul_eq_mul, show 3 - 1 = 2 from rfl]
  rw [e2]; push_cast; ring

/-! ## 6. The limit -/

section limit
variable {f : Coord 4 → ℝ}

/-- The change of variable `z = s w`. -/
theorem scaled {g : Coord 4 → ℝ} {s : ℝ} (hs : 0 < s) (p : Coord 4) (k : ℕ) : ∫ z, g (p - tip s z) * (rho s z)⁻¹ ^ k = s ^ 3 * (s⁻¹ ^ k * ∫ w, g (p - tip s (s • w)) * (rho 1 w)⁻¹ ^ k) := by
  have h := Measure.integral_comp_smul (volume : Measure (Coord 3)) (fun z => g (p - tip s z) * (rho s z)⁻¹ ^ k) s
  have e : ∀ w, g (p - tip s (s • w)) * (rho s (s • w))⁻¹ ^ k = s⁻¹ ^ k * (g (p - tip s (s • w)) * (rho 1 w)⁻¹ ^ k) := fun w => by rw [rho_smul hs, mul_inv, mul_pow]; ring
  simp only [e, integral_const_mul] at h
  rw [h, Module.finrank_fin_fun, abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

theorem swept_cont {g : Coord 4 → ℝ} (hg : Continuous g) (p : Coord 4) : Continuous (Function.uncurry fun (s : ℝ) (w : Coord 3) => g (p - tip s (s • w))) := by
  have h1 : Continuous fun x : ℝ × Coord 3 => (x.1, x.1 • x.2) := by fun_prop
  have h2 : Continuous fun x : ℝ × Coord 3 => tip x.1 (x.1 • x.2) := tip_continuous.comp h1
  exact hg.comp (continuous_const.sub h2)

theorem scaled_limit {g : Coord 4 → ℝ} (hg : Src g) (p : Coord 4) {W : Coord 3 → ℝ} (hW : Integrable W) (cW : Continuous W) (W0 : ∀ w, 0 ≤ W w) : Tendsto (fun s : ℝ => ∫ w, g (p - tip s (s • w)) * W w) (𝓝[>] 0) (𝓝 (g p * ∫ w : Coord 3, W w)) := by
  obtain ⟨a, ha⟩ := hg.supp
  obtain ⟨B, C, C0, h⟩ := cone_bound hg.smooth.continuous ha p
  have ct := swept_cont hg.smooth.continuous p
  rw [← integral_const_mul]
  generalize hG : (fun (s : ℝ) (w : Coord 3) => g (p - tip s (s • w))) = G at ct
  have hG' : ∀ s w, g (p - tip s (s • w)) = G s w := fun s w => congrFun (congrFun hG s) w
  simp only [hG']
  refine tendsto_integral_filter_of_dominated_convergence (fun w => C * W w) (.of_forall fun s => ?_) ?_ (hW.const_mul C) (.of_forall fun w => ?_)
  · exact ((ct.uncurry_left s).mul cW).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
    refine .of_forall fun w => ?_
    rw [norm_mul, Real.norm_of_nonneg (W0 w), ← hG']
    exact mul_le_mul_of_nonneg_right (h p (Metric.mem_closedBall_self zero_le_one) s ⟨hs.1.le, hs.2⟩ _).1 (W0 w)
  · refine Tendsto.mul_const _ ?_
    have t := ((ct.uncurry_right w).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have z : tip 0 ((0 : ℝ) • w) = 0 := by rw [zero_smul, tip, rho_zero, map_zero]; simp [radius]
    rwa [← hG', z, sub_zero] at t

theorem pow_cont (k : ℕ) : Continuous fun w : Coord 3 => (rho 1 w)⁻¹ ^ k := (inv_rho_diff one_pos).continuous.pow k

theorem pow_pos' (k : ℕ) (w : Coord 3) : 0 ≤ (rho 1 w)⁻¹ ^ k := pow_nonneg (inv_nonneg.2 (rho_nonneg 1 w)) k

/-- The wave operator. -/
def box (f : Coord 4 → ℝ) (q : Coord 4) : ℝ := ∑ c, sg c * coordPartial c (coordPartial c f) q

theorem box_eq (f : Coord 4 → ℝ) (q : Coord 4) : box f q = (∑ i : Fin 3, coordPartial i.succ (coordPartial i.succ f) q) - coordPartial 0 (coordPartial 0 f) q := by
  rw [box, Fin.sum_univ_succ]; simp [sg]; ring

theorem main_limit (hf : Src f) (p : Coord 4) : Tendsto (fun s : ℝ => ∫ z, main f s p z) (𝓝[>] 0) (𝓝 (Ret (box f) p)) := by
  have hL : Src fun q => ∑ i : Fin 3, coordPartial i.succ (coordPartial i.succ f) q := Src.sum Finset.univ fun i _ => (hf.d i.succ).d i.succ
  have hT := (hf.d 0).d 0
  obtain ⟨a, ha⟩ := hL.supp
  obtain ⟨a', ha'⟩ := hT.supp
  obtain ⟨B, C, C0, h⟩ := cone_bound hL.smooth.continuous ha p
  obtain ⟨B', C', C0', h'⟩ := cone_bound hT.smooth.continuous ha' p
  have pp : p ∈ Metric.closedBall p 1 := Metric.mem_closedBall_self zero_le_one
  refine tendsto_integral_filter_of_dominated_convergence (fun z => (Metric.closedBall (0 : Coord 3) B).indicator (fun z => C * ‖z‖⁻¹) z + (Metric.closedBall (0 : Coord 3) B').indicator (fun z => C' * ‖z‖⁻¹) z) ?_ ?_ ((int_inv B C).add (int_inv B' C')) ?_
  · filter_upwards [self_mem_nhdsWithin] with s hs using (main_int hf hs p).1
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    have z0 : ∀ᵐ z : Coord 3, z ≠ 0 := compl_mem_ae_iff.2 (measure_singleton (0 : Coord 3))
    filter_upwards [z0] with z hz
    have rp : 0 < rho s z := rho_pos hs.1 z
    have n0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    have ul : (rho s z)⁻¹ ≤ ‖z‖⁻¹ := inv_anti₀ n0 ((norm_le_radius z).trans (radius_le_rho s z))
    have u0 : 0 ≤ (rho s z)⁻¹ := inv_nonneg.2 rp.le
    have q0 : 0 ≤ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by positivity
    have q1 : (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) * (rho s z)⁻¹ ^ 3 ≤ (rho s z)⁻¹ := by
      have e : (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) * (rho s z)⁻¹ ^ 2 ≤ 1 := by
        rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity), rho_sq]; nlinarith [sq_nonneg s]
      calc _ = (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) * (rho s z)⁻¹ ^ 2 * (rho s z)⁻¹ := by ring
        _ ≤ 1 * (rho s z)⁻¹ := mul_le_mul_of_nonneg_right e u0
        _ = _ := one_mul _
    have bd : ∀ {u : Coord 4 → ℝ} {B C w : ℝ}, 0 ≤ C → (∀ p' ∈ Metric.closedBall p 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, ‖u (p' - tip s z)‖ ≤ C ∧ (u (p' - tip s z) ≠ 0 → ‖z‖ ≤ B)) → 0 ≤ w → w ≤ ‖z‖⁻¹ →
        ‖u (p - tip s z) * w‖ ≤ (Metric.closedBall (0 : Coord 3) B).indicator (fun z => C * ‖z‖⁻¹) z := fun {u B C w} C0 h w0 wl => by
      obtain ⟨h1, h2⟩ := h p pp s hs' z
      by_cases hb : ‖z‖ ≤ B
      · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hb), norm_mul, Real.norm_of_nonneg w0]
        exact mul_le_mul h1 wl w0 C0
      · have : u (p - tip s z) = 0 := by by_contra h0; exact hb (h2 h0)
        rw [indicator_of_notMem fun h => hb (mem_closedBall_zero_iff.1 h), this, zero_mul, norm_zero]
    exact (norm_sub_le _ _).trans (add_le_add (bd (u := fun q => ∑ i : Fin 3, coordPartial i.succ (coordPartial i.succ f) q) C0 h u0 ul) (bd (u := coordPartial 0 (coordPartial 0 f)) C0' h' (mul_nonneg q0 (pow_nonneg u0 3)) (q1.trans ul)))
  · have z0 : ∀ᵐ z : Coord 3, z ≠ 0 := compl_mem_ae_iff.2 (measure_singleton (0 : Coord 3))
    filter_upwards [z0] with z hz
    have r0 : rho 0 z ≠ 0 := by rw [rho_zero]; exact radius_ne hz
    have cr : ContinuousAt (fun s : ℝ => (rho s z)⁻¹) 0 := (rho_continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.inv₀ r0
    have ct : Continuous fun s : ℝ => p - tip s z := continuous_const.sub (tip_continuous.comp (continuous_id.prodMk continuous_const))
    have c : ContinuousAt (fun s : ℝ => main f s p z) 0 := ((hL.smooth.continuous.comp ct).continuousAt.mul cr).sub ((hT.smooth.continuous.comp ct).continuousAt.mul (continuousAt_const.mul (cr.pow 3)))
    have t := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have e : main f 0 p z = (radius z)⁻¹ * box f (p - tip 0 z) := by
      have q : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = rho 0 z ^ 2 := by rw [rho_sq]; ring
      rw [main, box_eq, q, ← rho_zero]; field_simp
    rwa [e] at t

/-- **The retarded field solves the wave equation with its source**: `−∂_t² u + Δu = −4π f`, at every event, inside the source and outside. -/
theorem ret_wave (hf : Src f) (p : Coord 4) : box (Ret f) p = -(4 * Real.pi * f p) := by
  have e : box (Ret f) p = Ret (box f) p := by
    have h : ∀ c, coordPartial c (coordPartial c (Ret f)) p = Ret (coordPartial c (coordPartial c f)) p := fun c => by
      rw [show coordPartial c (Ret f) = Ret (coordPartial c f) from funext fun q => ret_d hf c q, ret_d (hf.d c)]
    show ∑ c, sg c * coordPartial c (coordPartial c (Ret f)) p = Ret (fun q => ∑ c, sg c * coordPartial c (coordPartial c f) q) p
    rw [ret_sum Finset.univ sg fun c _ => (hf.d c).d c]
    exact Finset.sum_congr rfl fun c _ => by rw [h]
  rw [e]
  have id0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have l2 := (id0.const_mul 3).mul (scaled_limit (hf.d 0) p (int_pow le_rfl) (pow_cont 4) (pow_pos' 4))
  have l3 := (scaled_limit hf p (int_pow (k := 5) (by norm_num)) (pow_cont 5) (pow_pos' 5)).const_mul 3
  have l := ((main_limit hf p).add l2).add l3
  have z : Tendsto (fun s : ℝ => (∫ z, main f s p z) + 3 * s * (∫ w, coordPartial 0 f (p - tip s (s • w)) * (rho 1 w)⁻¹ ^ 4) + 3 * ∫ w, f (p - tip s (s • w)) * (rho 1 w)⁻¹ ^ 5) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs : 0 < s := hs
    have h := pieces hf hs p
    rw [scaled hs, scaled hs] at h
    rw [← h]; field_simp
  have u := tendsto_nhds_unique l z
  have fp : 3 * (f p * ∫ w : Coord 3, (rho 1 w)⁻¹ ^ 5) = 4 * Real.pi * f p := by rw [← four_pi, integral_const_mul]; ring
  rw [fp] at u
  linarith

end limit

end RH.PairWaves

end

#print axioms RH.PairWaves.ret_d
#print axioms RH.PairWaves.ret_smooth
#print axioms RH.PairWaves.four_pi
#print axioms RH.PairWaves.ret_wave
