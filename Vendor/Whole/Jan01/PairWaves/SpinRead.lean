import Vendor.Whole.Jan01.PairWaves.SpinFlux

/-!
# The spin of a body, read on a shell

Tom, 2027-01-02: "Derive the spin".

* **`green_shell`**: `1/r` from the place of the body picks out the value there of every function that stands still and is flat but in the shell. It comes from `ret_wave`, the tree's solution of the wave equation with a source. **`dipole`**: the slope of `1/r` picks out the slope.
* `whirl s k`: the drag `2 s × ∇k` of a spin `s`; for `k = 1/r` it is `−2 s × x/r³`. `half_turning`: its turning in a shell is the sum of the drag against `Δ(F x_l)`.
* **`spin_flux`**: that is `16π s`.

**What it teaches.** The cutoff need not be round, and the body need not be in the middle: the spin that is read is the same. `16π` is the number that goes with the momentum `16π m v` (`own_mom`), so one rule reads both.

**Triviality check.** Gauss's law for a magnet: the moment is read on any surface round it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology MeasureTheory Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Linearised
open scoped ContDiff

/-! ## 1. Fields that stand still -/

/-- The sum of the second changes in space. -/
def lap3 (f : Coord 4 → ℝ) (q : Coord 4) : ℝ := ∑ i : Fin 3, coordPartial i.succ (coordPartial i.succ f) q

theorem smooth_d {f : Coord 4 → ℝ} (hf : ContDiff ℝ ∞ f) (a : Fin 4) : ContDiff ℝ ∞ (coordPartial a f) := (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem comm_d {f : Coord 4 → ℝ} (hf : ContDiff ℝ ∞ f) (a b : Fin 4) : coordPartial a (coordPartial b f) = coordPartial b (coordPartial a f) := funext fun q => Covariance.coordPartial_comm ((hf.contDiffAt (x := q)).of_le two_top) a b

/-- What stands still is the same at all times. -/
theorem still_same {f : Coord 4 → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : ∀ q, coordPartial 0 f q = 0) (s t : ℝ) (y : Coord 3) : f (ev s y) = f (ev t y) := by
  have e : ∀ u, HasDerivAt (fun u : ℝ => ev u y) (Pi.single 0 1) u := fun u => by
    have := ((hasDerivAt_id' u).smul_const (Pi.single 0 1 : Coord 4)).add_const (inc y)
    rw [one_smul] at this; exact this
  have d : ∀ u, HasDerivAt (fun u : ℝ => f (ev u y)) 0 u := fun u => by
    have := ((hf.differentiable (by simp) (ev u y)).hasFDerivAt).comp_hasDerivAt u (e u)
    exact this.congr_deriv (h0 _)
  exact is_const_of_deriv_eq_zero (fun u => (d u).differentiableAt) (fun u => (d u).deriv) s t

theorem still_d {f : Coord 4 → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : ∀ q, coordPartial 0 f q = 0) (a : Fin 4) (q : Coord 4) : coordPartial 0 (coordPartial a f) q = 0 := by
  rw [comm_d hf, show coordPartial 0 f = fun _ => 0 from funext h0]; exact coordPartial_const _ _ _

section shell
variable {z : ℝ → Coord 3} {ρ τ t : ℝ}

/-- **`1/r` picks out the value where the body is**, for every field that stands still and is flat but in the shell. -/
theorem green_shell (hz : ContDiff ℝ ∞ z) (hρ : 0 < ρ) (ht : |t| < 2 * τ) (hτ : 0 < τ) {L : Coord 4 → ℝ} (hL : Src L) (still : ∀ q, coordPartial 0 L q = 0)
    (shell : ∀ q : Coord 4, ‖space q‖ < ρ ∨ 2 * ρ < ‖space q‖ → ∀ i : Fin 3, coordPartial i.succ (coordPartial i.succ L) q = 0) :
    slice (fun q => lap3 L q * (annul ρ τ q * farK z q)) t = -(4 * Real.pi * L (ev t (z t))) := by
  rw [← ret_box hL (ev t (z t)), ret_at]
  refine (integral_congr_ae (.of_forall fun y => ?_)).symm
  have t00 : ∀ q, coordPartial 0 (coordPartial 0 L) q = 0 := still_d hL.smooth still 0
  have same : ∀ i : Fin 3, coordPartial i.succ (coordPartial i.succ L) (ev (t - radius (z t - y)) y) = coordPartial i.succ (coordPartial i.succ L) (ev t y) := fun i =>
    still_same ((hL.d _).d _).smooth (still_d (hL.d _).smooth (still_d hL.smooth still _) _) _ _ y
  simp only [box_eq, t00, sub_zero, same]
  change (radius (z t - y))⁻¹ * lap3 L (ev t y) = lap3 L (ev t y) * (annul ρ τ (ev t y) * farK z (ev t y))
  by_cases hy : ‖y‖ < ρ ∨ 2 * ρ < ‖y‖
  · have zz : lap3 L (ev t y) = 0 := Finset.sum_eq_zero fun i _ => shell _ (by rwa [space_ev]) i
    rw [zz]; ring
  · push Not at hy
    have w1 : annul ρ τ (ev t y) = 1 := (annul_one hρ hτ (by rw [ev_zero]; exact ht) (by rw [space_ev]; linarith [hy.1]) (by rw [space_ev]; linarith [hy.2])).self_of_nhds
    have rk : farK z (ev t y) = (radius (z t - y))⁻¹ := by
      rw [(far_radius z _).2, space_ev, ev_zero]; congr 1; unfold radius; congr 1; simp only [Pi.sub_apply]; ring
    rw [w1, rk]; ring

/-- The place in the direction `l`, with the lid on. -/
def lever (ρ : ℝ) (l : Fin 3) (q : Coord 4) : ℝ := lid ρ q * q l.succ

theorem place_smooth (a : Fin 4) : ContDiff ℝ ∞ fun q : Coord 4 => q a := contDiff_apply ℝ ℝ a

theorem lever_src (hρ : 0 < ρ) (l : Fin 3) : Src (lever ρ l) := by
  have := (lid_src hρ).mul (place_smooth l.succ)
  exact (by unfold lever; simpa only [mul_comm] using this)

theorem lever_d (ρ : ℝ) (l : Fin 3) (a : Fin 4) (q : Coord 4) : coordPartial a (lever ρ l) q = coordPartial a (lid ρ) q * q l.succ + lid ρ q * if a = l.succ then 1 else 0 := by
  have := Covariance.coordPartial_mul a ((lid_smooth ρ).differentiable (by simp) q) ((place_smooth l.succ).differentiable (by simp) q)
  rw [coordPartial_coord] at this
  exact this

/-- **The slope of `1/r` picks out the slope where the body is.** -/
theorem dipole (hz : ContDiff ℝ ∞ z) (hρ : 0 < ρ) (ht : |t| < 2 * τ) (hτ : 0 < τ) (hp : ∀ s, |s| ≤ 3 * τ → ‖z s‖ ≤ 2 / 5 * ρ) (inside : ‖z t‖ ≤ 2 / 5 * ρ) (l b : Fin 3) :
    slice (fun q => lap3 (lever ρ l) q * coordPartial b.succ (fun q => annul ρ τ q * farK z q) q) t = if b = l then 4 * Real.pi else 0 := by
  have K : Src fun q => annul ρ τ q * farK z q := annul_src hρ hτ fun q h0 h1 _ => farK_smooth hz (far_ne fun e => by
    have := hp (q 0) h0; rw [← e] at this; linarith)
  have X := lever_src hρ l
  have Xs : ∀ q, coordPartial 0 (lever ρ l) q = 0 := fun q => by rw [lever_d, lid_still, if_neg (Fin.succ_ne_zero l).symm]; ring
  have ls : ContDiff ℝ ∞ (lap3 (lever ρ l)) := ContDiff.sum fun i _ => ((X.d _).d _).smooth
  rw [slice_parts K ls b t]
  have e : coordPartial b.succ (lap3 (lever ρ l)) = lap3 (coordPartial b.succ (lever ρ l)) := by
    funext q
    unfold lap3
    rw [coordPartial_sum Finset.univ (fun i _ => ((X.d i.succ).d i.succ).diff q) b.succ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [comm_d (X.d i.succ).smooth b.succ i.succ, comm_d X.smooth b.succ i.succ]
  have nil : ∀ q : Coord 4, ∀ c : ℝ, coordPartial b.succ (lever ρ l) =ᶠ[𝓝 q] (fun _ => c) → ∀ i : Fin 3, coordPartial i.succ (coordPartial i.succ (coordPartial b.succ (lever ρ l))) q = 0 := fun q c h i => by
    have e1 : coordPartial i.succ (coordPartial b.succ (lever ρ l)) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [h.eventuallyEq_nhds] with y hy
      rw [Covariance.coordPartial_congr _ hy, coordPartial_const]
    rw [Covariance.coordPartial_congr _ e1, coordPartial_const]
  have G := green_shell hz hρ ht hτ (X.d b.succ) (still_d X.smooth Xs b.succ) fun q hq i => by
    rcases hq with h | h
    · refine nil q (if b.succ = l.succ then 1 else 0) ?_ i
      filter_upwards [space_cont.continuousAt.eventually (gt_mem_nhds h)] with y hy
      rw [lever_d, lid_d_zero hρ (.inl hy), lid_in hρ hy.le]; ring
    · refine nil q 0 ?_ i
      filter_upwards [space_cont.continuousAt.eventually (lt_mem_nhds h)] with y hy
      rw [lever_d, lid_d_zero hρ (.inr hy), lid_out hρ hy.le]; ring
  rw [e, G, lever_d, lid_d_zero hρ (.inl (by rw [space_ev]; linarith)), lid_in hρ (by rw [space_ev]; linarith)]
  simp only [Fin.succ_inj]; split_ifs <;> ring

/-! ## 2. The field of a spin -/

/-- The drag of a spin `s` with the distance `k` for `1/r`: `2 s × ∇k`. -/
def whirl (s : Coord 3) (k : Coord 4 → ℝ) (i : Fin 3) (q : Coord 4) : ℝ := 2 * (s (i + 1) * coordPartial (i + 2).succ k q - s (i + 2) * coordPartial (i + 1).succ k q)

theorem whirl_src {k : Coord 4 → ℝ} (hk : Src k) (s : Coord 3) (i : Fin 3) : Src (whirl s k i) := (src_sub ((hk.d _).smul _) ((hk.d _).smul _)).smul 2

/-- What the turning of a drag `A` is, place by place. -/
def turnOf (F : Coord 4 → ℝ) (A : Fin 3 → Coord 4 → ℝ) (n : Fin 3) (q : Coord 4) : ℝ :=
  ((∑ j : Fin 3, coordPartial j.succ F q * -(q (n + 1).succ * coordPartial j.succ (A (n + 2)) q)) + coordPartial (n + 1).succ F q * A (n + 2) q) -
    ((∑ j : Fin 3, coordPartial j.succ F q * -(q (n + 2).succ * coordPartial j.succ (A (n + 1)) q)) + coordPartial (n + 2).succ F q * A (n + 1) q)

theorem half_src {F A : Coord 4 → ℝ} (hF : ContDiff ℝ ∞ F) (hA : Src A) (l : Fin 3) : Src fun q => (∑ j : Fin 3, coordPartial j.succ F q * -(q l.succ * coordPartial j.succ A q)) + coordPartial l.succ F q * A q := by
  refine (Src.sum _ fun j _ => ?_).add (hA.mul (smooth_d hF _))
  have := (hA.d j.succ).mul (((smooth_d hF j.succ).mul (place_smooth l.succ)).neg)
  refine (by simpa using this : Src fun q => -(coordPartial j.succ F q * q l.succ * coordPartial j.succ A q)) |> fun h => ?_
  exact (by simpa only [mul_neg, mul_assoc] using h)

theorem half_turning {A : Coord 4 → ℝ} (hA : Src A) (l : Fin 3) (ρ t : ℝ) :
    slice (fun q => (∑ j : Fin 3, coordPartial j.succ (lid ρ) q * -(q l.succ * coordPartial j.succ A q)) + coordPartial l.succ (lid ρ) q * A q) t = slice (fun q => lap3 (lever ρ l) q * A q) t := by
  have F := lid_smooth ρ
  have w : ∀ j : Fin 3, ContDiff ℝ ∞ fun q => -(coordPartial j.succ (lid ρ) q * q l.succ) := fun j => ((smooth_d F j.succ).mul (place_smooth l.succ)).neg
  have a : ∀ j : Fin 3, Src fun q => -(coordPartial j.succ (lid ρ) q * q l.succ) * coordPartial j.succ A q := fun j => (hA.d _).mul (w j)
  have e : (fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * -(q l.succ * coordPartial j.succ A q)) = fun q => ∑ j : Fin 3, -(coordPartial j.succ (lid ρ) q * q l.succ) * coordPartial j.succ A q := funext fun q => Finset.sum_congr rfl fun j _ => by ring
  have e' : (fun q => (∑ j : Fin 3, coordPartial j.succ (lid ρ) q * -(q l.succ * coordPartial j.succ A q)) + coordPartial l.succ (lid ρ) q * A q) = fun q => (∑ j : Fin 3, -(coordPartial j.succ (lid ρ) q * q l.succ) * coordPartial j.succ A q) + coordPartial l.succ (lid ρ) q * A q := funext fun q => by rw [show (∑ j : Fin 3, coordPartial j.succ (lid ρ) q * -(q l.succ * coordPartial j.succ A q)) = _ from congrFun e q]
  have b : ∀ j : Fin 3, Src fun q => coordPartial j.succ (fun q => -(coordPartial j.succ (lid ρ) q * q l.succ)) q * A q := fun j => hA.mul (smooth_d (w j) _)
  rw [e', slice_add (Src.sum _ fun j _ => a j) (hA.mul (smooth_d F _)), slice_sum _ fun j _ => a j, Finset.sum_congr rfl fun j _ => slice_parts hA (w j) j t, Finset.sum_neg_distrib, ← slice_sum _ fun j _ => b j, ← slice_neg,
    ← slice_add (by have := (Src.sum Finset.univ fun j _ => b j).smul (-1); simpa using this) (hA.mul (smooth_d F _))]
  congr 1; funext q
  have d1 : ∀ j : Fin 3, coordPartial j.succ (fun q => -(coordPartial j.succ (lid ρ) q * q l.succ)) q = -(coordPartial j.succ (coordPartial j.succ (lid ρ)) q * q l.succ + coordPartial j.succ (lid ρ) q * if j = l then 1 else 0) := fun j => by
    have := Covariance.coordPartial_mul j.succ ((smooth_d F j.succ).differentiable (by simp) q) ((place_smooth l.succ).differentiable (by simp) q)
    rw [coordPartial_coord] at this; simp only [Fin.succ_inj] at this
    rw [← this, show (fun q => -(coordPartial j.succ (lid ρ) q * q l.succ)) = fun q => (-1 : ℝ) * (coordPartial j.succ (lid ρ) q * q l.succ) from funext fun q => by ring, coordPartial_const_mul]; ring
  have d2 : ∀ j : Fin 3, coordPartial j.succ (coordPartial j.succ (lever ρ l)) q = coordPartial j.succ (coordPartial j.succ (lid ρ)) q * q l.succ + 2 * (coordPartial j.succ (lid ρ) q * if j = l then 1 else 0) := fun j => by
    rw [show coordPartial j.succ (lever ρ l) = fun q => coordPartial j.succ (lid ρ) q * q l.succ + lid ρ q * (if j.succ = l.succ then 1 else 0) from funext fun q => lever_d ρ l j.succ q]
    have h1 := (smooth_d F j.succ).differentiable (by simp) q
    have h2 := (place_smooth l.succ).differentiable (by simp) q
    have h3 := F.differentiable (by simp) q
    rw [coordPartial_add (h1.fun_mul h2) (h3.mul_const _), Covariance.coordPartial_mul j.succ h1 h2, coordPartial_coord, show (fun q => lid ρ q * (if j.succ = l.succ then (1 : ℝ) else 0)) = fun q => (if j.succ = l.succ then (1 : ℝ) else 0) * lid ρ q from funext fun q => mul_comm _ _, coordPartial_const_mul]
    simp only [Fin.succ_inj]; ring
  simp only [lap3, d1, d2, Fin.sum_univ_three]
  fin_cases l <;> simp <;> ring

/-- **The turning of the drag of a spin is `16π` times the spin.** -/
theorem spin_flux (hz : ContDiff ℝ ∞ z) (hρ : 0 < ρ) (ht : |t| < 2 * τ) (hτ : 0 < τ) (hp : ∀ s, |s| ≤ 3 * τ → ‖z s‖ ≤ 2 / 5 * ρ) (inside : ‖z t‖ ≤ 2 / 5 * ρ) (s : Coord 3) (n : Fin 3) :
    slice (turnOf (lid ρ) (whirl s fun q => annul ρ τ q * farK z q) n) t = 16 * Real.pi * s n := by
  have K : Src fun q => annul ρ τ q * farK z q := annul_src hρ hτ fun q h0 h1 _ => farK_smooth hz (far_ne fun e => by
    have := hp (q 0) h0; rw [← e] at this; linarith)
  have A := fun i => whirl_src K s i
  have F := lid_smooth ρ
  have one : ∀ l i : Fin 3, slice (fun q => lap3 (lever ρ l) q * whirl s (fun q => annul ρ τ q * farK z q) i q) t = 2 * (s (i + 1) * (if i + 2 = l then 4 * Real.pi else 0) - s (i + 2) * if i + 1 = l then 4 * Real.pi else 0) := fun l i => by
    have ls : ContDiff ℝ ∞ (lap3 (lever ρ l)) := ContDiff.sum fun i _ => (((lever_src hρ l).d _).d _).smooth
    have D := fun b => dipole hz hρ ht hτ hp inside l b
    have P : ∀ b : Fin 3, Src fun q => lap3 (lever ρ l) q * coordPartial b.succ (fun q => annul ρ τ q * farK z q) q := fun b => (K.d _).mul ls
    have e : (fun q => lap3 (lever ρ l) q * whirl s (fun q => annul ρ τ q * farK z q) i q) = fun q => 2 * s (i + 1) * (lap3 (lever ρ l) q * coordPartial (i + 2).succ (fun q => annul ρ τ q * farK z q) q) - 2 * s (i + 2) * (lap3 (lever ρ l) q * coordPartial (i + 1).succ (fun q => annul ρ τ q * farK z q) q) := funext fun q => by rw [whirl]; ring
    rw [e, slice_sub ((P _).smul _) ((P _).smul _), slice_mul, slice_mul, D, D]; ring
  have sp : slice (turnOf (lid ρ) (whirl s fun q => annul ρ τ q * farK z q) n) t = _ := slice_sub (half_src F (A (n + 2)) (n + 1)) (half_src F (A (n + 1)) (n + 2)) t
  rw [sp, half_turning (A _), half_turning (A _), one, one]
  fin_cases n <;> simp <;> ring
end shell

end RH.PairWaves

end

#print axioms RH.PairWaves.green_shell
#print axioms RH.PairWaves.dipole
#print axioms RH.PairWaves.half_turning
#print axioms RH.PairWaves.spin_flux
