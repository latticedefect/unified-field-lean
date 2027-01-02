import Vendor.Whole.Jan01.PairWaves.SpinKept

/-!
# A spin that moves has no momentum of its own, if its field is counted in full

**Draft of 2027-01-02, not built yet**: nothing here is proved until it compiles. It is not in `Vendor.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology MeasureTheory Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Linearised
open scoped ContDiff

/-! ## 1. The field of a spin on a path, with its delay -/

/-- The velocity of the path, as a number of time and place. -/
def speedOf (z : ℝ → Coord 3) (j : Fin 3) (q : Coord 4) : ℝ := velV z j.succ (q 0)

/-- **The field of a spin `s` on the path `z`, in full**: the drag `2 s × ∇(1/r + ½ ∂_t²r)`, with the delay, and the stress `−v_j A_i − v_i A_j` of a drag `A` that is carried along. -/
def spinOwn (s : Coord 3) (z : ℝ → Coord 3) : Fin 4 → Fin 4 → Coord 4 → ℝ :=
  Fin.cases (Fin.cases (fun q => -∑ k, speedOf z k q * whirl s (farK z) k q) fun j q => whirl s (fun q => farK z q + 1 / 2 * coordPartial 0 (coordPartial 0 (farS z)) q) j q)
    fun i => Fin.cases (fun q => whirl s (fun q => farK z q + 1 / 2 * coordPartial 0 (coordPartial 0 (farS z)) q) i q)
      fun j q => -(speedOf z j q * whirl s (farK z) i q + speedOf z i q * whirl s (farK z) j q) + if i = j then ∑ k, speedOf z k q * whirl s (farK z) k q else 0

section full
variable {z : ℝ → Coord 3} {q : Coord 4}

theorem speed_smooth (hz : ContDiff ℝ ∞ z) (j : Fin 3) : ContDiff ℝ ∞ (speedOf z j) := clocked_smooth (velV_smooth hz j.succ)

theorem speed_space (z : ℝ → Coord 3) (j : Fin 3) {a : Fin 4} (ha : a ≠ 0) (q : Coord 4) : coordPartial a (speedOf z j) q = 0 := by
  have := clocked_d (g := velV z j.succ) a q; rwa [if_neg ha] at this

theorem whirlAt_smooth {k : Coord 4 → ℝ} (hk : ContDiffAt ℝ ∞ k q) (s : Coord 3) (i : Fin 3) : ContDiffAt ℝ ∞ (whirl s k i) q := by
  have d : ∀ b, ContDiffAt ℝ ∞ (coordPartial b k) q := fun b => contDiffAt_coordPartial hk (by simp) b
  exact contDiffAt_const.mul ((contDiffAt_const.mul (d _)).sub (contDiffAt_const.mul (d _)))

theorem whirlAt_d {k : Coord 4 → ℝ} (hk : ContDiffAt ℝ ∞ k q) (s : Coord 3) (i : Fin 3) (a : Fin 4) : coordPartial a (whirl s k i) q = 2 * (s (i + 1) * coordPartial a (coordPartial (i + 2).succ k) q - s (i + 2) * coordPartial a (coordPartial (i + 1).succ k) q) := by
  have d := fun b => differentiableAt_coordPartial (hk.of_le two_inf) b
  change coordPartial a (fun q => 2 * (s (i + 1) * coordPartial (i + 2).succ k q - s (i + 2) * coordPartial (i + 1).succ k q)) q = _
  rw [coordPartial_const_mul, coordPartial_sub ((d _).const_mul _) ((d _).const_mul _), coordPartial_const_mul, coordPartial_const_mul]

/-- A drag of this kind has no outflow. -/
theorem whirl_div {k : Coord 4 → ℝ} (hk : ContDiffAt ℝ ∞ k q) (s : Coord 3) : coordPartial 1 (whirl s k 0) q + coordPartial 2 (whirl s k 1) q + coordPartial 3 (whirl s k 2) q = 0 := by
  have c := fun a b => Covariance.coordPartial_comm (hk.of_le two_inf) a b
  rw [whirlAt_d hk, whirlAt_d hk, whirlAt_d hk]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
    show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl]
  rw [c 2 1, c 3 1, c 3 2]; ring

theorem late_smooth (hz : ContDiff ℝ ∞ z) (h : far2 z q ≠ 0) : ContDiffAt ℝ ∞ (fun q => farK z q + 1 / 2 * coordPartial 0 (coordPartial 0 (farS z)) q) q :=
  (farK_smooth hz h).add (contDiffAt_const.mul (contDiffAt_coordPartial (contDiffAt_coordPartial (farS_smooth hz h) (m := ∞) (by simp) 0) (m := ∞) (by simp) 0))

theorem spinOwn_smooth (hz : ContDiff ℝ ∞ z) (h : far2 z q ≠ 0) (s : Coord 3) (a b : Fin 4) : ContDiffAt ℝ ∞ (spinOwn s z a b) q := by
  have W := whirlAt_smooth (farK_smooth hz h) s
  have V := fun j => (speed_smooth hz j).contDiffAt (x := q)
  have L := whirlAt_smooth (late_smooth hz h) s
  have D : ContDiffAt ℝ ∞ (fun q => ∑ k, speedOf z k q * whirl s (farK z) k q) q := ContDiffAt.sum fun k _ => (V k).mul (W k)
  refine Fin.cases (Fin.cases D.neg (fun j => L j) b) (fun i => Fin.cases (L i) (fun j => ?_) b) a
  refine (((V j).mul (W i)).add ((V i).mul (W j))).neg.add ?_
  split_ifs
  · exact D
  · exact contDiffAt_const

/-- **Its density of momentum**: the change of the stress in time, and the slope of the drag. -/
theorem spinOwn_mom (hz : ContDiff ℝ ∞ z) (h : far2 z q ≠ 0) (s : Coord 3) (i j : Fin 3) :
    mom0 i.succ j.succ (fun x a b => coordPartial x (spinOwn s z a b) q) = -coordPartial 0 (fun q => speedOf z j q * whirl s (farK z) i q + speedOf z i q * whirl s (farK z) j q) q - coordPartial j.succ (whirl s (fun q => farK z q + 1 / 2 * coordPartial 0 (coordPartial 0 (farS z)) q) i) q := by
  have W := fun i => (whirlAt_smooth (farK_smooth hz h) s i).differentiableAt (by simp)
  have V := fun j => (speed_smooth hz j).contDiffAt (x := q) |>.differentiableAt (by simp)
  have dv := whirl_div (late_smooth hz h) s
  obtain ⟨d, hd⟩ : ∃ d : Coord 4 → ℝ, d = fun q => ∑ k, speedOf z k q * whirl s (farK z) k q := ⟨_, rfl⟩
  have D : DifferentiableAt ℝ d q := by rw [hd]; exact DifferentiableAt.fun_sum fun k _ => (V k).fun_mul (W k)
  have st : ∀ i j : Fin 3, coordPartial 0 (spinOwn s z i.succ j.succ) q = -coordPartial 0 (fun q => speedOf z j q * whirl s (farK z) i q + speedOf z i q * whirl s (farK z) j q) q + if i = j then coordPartial 0 d q else 0 := fun i j => by
    have e : spinOwn s z i.succ j.succ = fun q => (-1 : ℝ) * (speedOf z j q * whirl s (farK z) i q + speedOf z i q * whirl s (farK z) j q) + (if i = j then (1 : ℝ) else 0) * d q := funext fun q => by
      show -(_ + _) + (if i = j then _ else _) = _; rw [hd]; split_ifs <;> ring
    rw [e, coordPartial_add ((((V j).fun_mul (W i)).fun_add ((V i).fun_mul (W j))).const_mul _) (D.const_mul _), coordPartial_const_mul, coordPartial_const_mul]; split_ifs <;> ring
  have tt : coordPartial 0 (spinOwn s z 0 0) q = -coordPartial 0 d q := by
    have e : spinOwn s z 0 0 = fun q => (-1 : ℝ) * d q := funext fun q => by show -_ = _; rw [hd]; ring
    rw [e, coordPartial_const_mul]; ring
  have dd : coordPartial 0 d q = coordPartial 0 (fun q => speedOf z 0 q * whirl s (farK z) 0 q) q + coordPartial 0 (fun q => speedOf z 1 q * whirl s (farK z) 1 q) q + coordPartial 0 (fun q => speedOf z 2 q * whirl s (farK z) 2 q) q := by
    rw [hd, show (fun q => ∑ k, speedOf z k q * whirl s (farK z) k q) = fun q => speedOf z 0 q * whirl s (farK z) 0 q + speedOf z 1 q * whirl s (farK z) 1 q + speedOf z 2 q * whirl s (farK z) 2 q from funext fun q => Fin.sum_univ_three _,
      coordPartial_add (((V 0).fun_mul (W 0)).fun_add ((V 1).fun_mul (W 1))) ((V 2).fun_mul (W 2)), coordPartial_add ((V 0).fun_mul (W 0)) ((V 1).fun_mul (W 1))]
  have two : ∀ k, coordPartial 0 (fun q => speedOf z k q * whirl s (farK z) k q + speedOf z k q * whirl s (farK z) k q) q = 2 * coordPartial 0 (fun q => speedOf z k q * whirl s (farK z) k q) q := fun k => by
    rw [coordPartial_add ((V k).fun_mul (W k)) ((V k).fun_mul (W k))]; ring
  have s1 := st 0 0; have s2 := st 1 1; have s3 := st 2 2
  rw [two, if_pos rfl] at s1 s2 s3
  have e1 : coordPartial 0 (spinOwn s z 1 1) q = _ := s1
  have e2 : coordPartial 0 (spinOwn s z 2 2) q = _ := s2
  have e3 : coordPartial 0 (spinOwn s z 3 3) q = _ := s3
  have f : coordPartial 1 (spinOwn s z 0 1) q + coordPartial 2 (spinOwn s z 0 2) q + coordPartial 3 (spinOwn s z 0 3) q = 0 := dv
  have g : coordPartial j.succ (spinOwn s z i.succ 0) q = coordPartial j.succ (whirl s (fun q => farK z q + 1 / 2 * coordPartial 0 (coordPartial 0 (farS z)) q) i) q := rfl
  simp only [mom0, barS, spur, st i j, e1, e2, e3, tt, f, g, Fin.succ_inj]
  split_ifs <;> linarith [dd]
end full

/-! ## 2. Its momentum is nought -/

section shell
variable {z : ℝ → Coord 3} {ρ τ t : ℝ}

/-- The density of the momentum of a spin on a path, with the distance `k` for `1/r` and `r` for the distance. -/
def spinFlow (z : ℝ → Coord 3) (F : Coord 4 → ℝ) (s : Coord 3) (k r : Coord 4 → ℝ) (i : Fin 3) (q : Coord 4) : ℝ :=
  ∑ j : Fin 3, coordPartial j.succ F q * (-coordPartial 0 (fun q => speedOf z j q * whirl s k i q + speedOf z i q * whirl s k j q) q - coordPartial j.succ (whirl s (fun q => k q + 1 / 2 * coordPartial 0 (coordPartial 0 r) q) i) q)

theorem flat_outside (hρ : 0 < ρ) (b : Fin 4) {q : Coord 4} (hq : ‖space q‖ < ρ ∨ 2 * ρ < ‖space q‖) : coordPartial b (lid ρ) =ᶠ[𝓝 q] fun _ => 0 := by
  rcases hq with h | h
  · filter_upwards [space_cont.continuousAt.eventually (gt_mem_nhds h)] with w hw using lid_d_zero hρ (.inl hw) b
  · filter_upwards [space_cont.continuousAt.eventually (lt_mem_nhds h)] with w hw using lid_d_zero hρ (.inr hw) b

/-- The slope of the lid, against `1/r`. -/
theorem lid_slope (hz : ContDiff ℝ ∞ z) (hρ : 0 < ρ) (ht : |t| < 2 * τ) (hτ : 0 < τ) (inside : ‖z t‖ ≤ 2 / 5 * ρ) (b : Fin 3) : slice (fun q => lap3 (coordPartial b.succ (lid ρ)) q * (annul ρ τ q * farK z q)) t = 0 := by
  have F := lid_smooth ρ
  have G := green_shell hz hρ ht hτ ((lid_src hρ).d b.succ) (still_d F (lid_still ρ) b.succ) fun q hq i => by
    have e := flat_outside hρ b.succ hq
    have e1 : coordPartial i.succ (coordPartial b.succ (lid ρ)) =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [e.eventuallyEq_nhds] with y hy
      rw [Covariance.coordPartial_congr _ hy, coordPartial_const]
    rw [Covariance.coordPartial_congr _ e1, coordPartial_const]
  rw [G, lid_d_zero hρ (.inl (by rw [space_ev]; linarith))]; ring

/-- By parts twice, for the sum of the second changes. -/
theorem lap_parts {g w : Coord 4 → ℝ} (hg : Src g) (hw : ContDiff ℝ ∞ w) (t : ℝ) : slice (fun q => lap3 w q * g q) t = slice (fun q => w q * lap3 g q) t := by
  have a : ∀ i : Fin 3, Src fun q => coordPartial i.succ (coordPartial i.succ w) q * g q := fun i => hg.mul (smooth_d (smooth_d hw _) _)
  have b : ∀ i : Fin 3, Src fun q => w q * coordPartial i.succ (coordPartial i.succ g) q := fun i => ((hg.d _).d _).mul hw
  rw [show (fun q => lap3 w q * g q) = fun q => ∑ i : Fin 3, coordPartial i.succ (coordPartial i.succ w) q * g q from funext fun q => Finset.sum_mul _ _ _, show (fun q => w q * lap3 g q) = fun q => ∑ i : Fin 3, w q * coordPartial i.succ (coordPartial i.succ g) q from funext fun q => Finset.mul_sum _ _ _,
    slice_sum _ fun i _ => a i, slice_sum _ fun i _ => b i]
  exact Finset.sum_congr rfl fun i _ => (slice_parts2 hg hw i i t).symm

/-- **A spin on a path has no momentum of its own**, whatever the path: what the change of its stress gives, its delay takes. -/
theorem spin_flow (hz : ContDiff ℝ ∞ z) (hρ : 0 < ρ) (ht : |t| < 2 * τ) (hτ : 0 < τ) (hp : ∀ s, |s| ≤ 3 * τ → ‖z s‖ ≤ 2 / 5 * ρ) (s : Coord 3) (i : Fin 3) :
    Src (spinFlow z (lid ρ) s (fun q => annul ρ τ q * farK z q) (fun q => annul ρ τ q * farS z q) i) ∧ slice (spinFlow z (lid ρ) s (fun q => annul ρ τ q * farK z q) (fun q => annul ρ τ q * farS z q) i) t = 0 := by
  have off' : ∀ q : Coord 4, |q 0| ≤ 3 * τ → 9 / 20 * ρ ≤ ‖space q‖ → far2 z q ≠ 0 := fun q h0 h1 => far_ne fun e => by
    have := hp (q 0) h0; rw [← e] at this; linarith
  have K : Src fun q => annul ρ τ q * farK z q := annul_src hρ hτ fun q h0 h1 _ => farK_smooth hz (off' q h0 h1)
  have R : Src fun q => annul ρ τ q * farS z q := annul_src hρ hτ fun q h0 h1 _ => farS_smooth hz (off' q h0 h1)
  have inside : ∀ u, |u| < 2 * τ → ‖z u‖ ≤ 2 / 5 * ρ := fun u hu => hp u (by linarith)
  have slope := fun b => lid_slope (ρ := ρ) (τ := τ) hz hρ ht hτ (inside t ht) b
  -- what holds in the shell
  have shell : ∀ q : Coord 4, |q 0| < 2 * τ → ρ ≤ ‖space q‖ → ‖space q‖ ≤ 2 * ρ → (coordPartial 0 (fun q => annul ρ τ q * farK z q) q = -∑ j : Fin 3, speedOf z j q * coordPartial j.succ (fun q => annul ρ τ q * farK z q) q) ∧
      lap3 (coordPartial 0 (coordPartial 0 fun q => annul ρ τ q * farS z q)) q = 2 * coordPartial 0 (coordPartial 0 fun q => annul ρ τ q * farK z q) q := fun q h0 h1 h2 => by
    have fn := off' q (by linarith) (by linarith)
    have one : annul ρ τ =ᶠ[𝓝 q] fun _ => 1 := annul_one hρ hτ h0 (by linarith) (by linarith)
    have eK : (fun q => annul ρ τ q * farK z q) =ᶠ[𝓝 q] farK z := by filter_upwards [one] with p hp; rw [hp, one_mul]
    have eS : (fun q => annul ρ τ q * farS z q) =ᶠ[𝓝 q] farS z := by filter_upwards [one] with p hp; rw [hp, one_mul]
    constructor
    · have v : ∀ j : Fin 3, speedOf z j q = velC z j q := fun j => by fin_cases j <;> rfl
      obtain ⟨d1, d2, d3, d0⟩ := far2_half hz q
      rw [Covariance.coordPartial_congr _ eK, Fin.sum_univ_three, Covariance.coordPartial_congr _ eK, Covariance.coordPartial_congr _ eK, Covariance.coordPartial_congr _ eK, v, v, v, (far_d hz fn _).2, (far_d hz fn _).2, (far_d hz fn _).2, (far_d hz fn _).2,
        show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl, d0, d1, d2, d3]
      unfold onto; ring
    · have l := lapl_dist hz fn
      have e0 := coordPartial_eventuallyEq (coordPartial_eventuallyEq eS 0) 0
      rw [lap3, Fin.sum_univ_three]
      rw [Covariance.coordPartial_congr _ (coordPartial_eventuallyEq e0 _), Covariance.coordPartial_congr _ (coordPartial_eventuallyEq e0 _), Covariance.coordPartial_congr _ (coordPartial_eventuallyEq e0 _), Covariance.coordPartial_congr _ (coordPartial_eventuallyEq eK 0)]
      exact l
  obtain ⟨k, hk⟩ : ∃ k, k = fun q => annul ρ τ q * farK z q := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = fun q => annul ρ τ q * farS z q := ⟨_, rfl⟩
  rw [← hk, ← hr] at shell; rw [← hk] at K slope ⊢; rw [← hr] at R ⊢
  have F := lid_smooth ρ
  have dF := fun a => smooth_d F a
  have V := fun j => speed_smooth hz j
  have W := fun i => whirl_src K s i
  have r2 : Src (coordPartial 0 (coordPartial 0 r)) := (R.d 0).d 0
  have kr : Src fun q => k q + 1 / 2 * coordPartial 0 (coordPartial 0 r) q := K.add (r2.smul _)
  have L := fun i => whirl_src kr s i
  have U : ∀ i j : Fin 3, Src fun q => speedOf z j q * whirl s k i q + speedOf z i q * whirl s k j q := fun i j => ((W i).mul (V j)).add ((W j).mul (V i))
  have nn : ∀ {f : Coord 4 → ℝ}, Src f → Src fun q => -f q := fun hf => by simpa using hf.smul (-1)
  have sh0 : ∀ {u : ℝ} (_ : |u| < 2 * τ) (y : Coord 3) (b : Fin 4), coordPartial b (lid ρ) (ev u y) = 0 ∨ (ρ ≤ ‖space (ev u y)‖ ∧ ‖space (ev u y)‖ ≤ 2 * ρ) := fun {u} _ y b => by
    by_cases hy : ‖space (ev u y)‖ < ρ ∨ 2 * ρ < ‖space (ev u y)‖
    · exact .inl (lid_d_zero hρ hy b)
    · push Not at hy; exact .inr hy
  -- the flow along the path
  have f_src : ∀ b : Fin 3, Src fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * (speedOf z j q * coordPartial b.succ k q) := fun b => Src.sum _ fun j _ => ((K.d _).mul (V j)).mul (dF _)
  have g_src : ∀ b : Fin 3, Src fun q => coordPartial b.succ (lid ρ) q * coordPartial 0 k q := fun b => (K.d 0).mul (dF _)
  have turn : ∀ (b : Fin 3) {u : ℝ}, |u| < 2 * τ → slice (fun q => coordPartial b.succ (lid ρ) q * coordPartial 0 k q) u = -slice (fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * (speedOf z j q * coordPartial b.succ k q)) u := fun b u hu => by
    have e1 : slice (fun q => coordPartial b.succ (lid ρ) q * coordPartial 0 k q) u = slice (fun q => ∑ j : Fin 3, -velV z j.succ u * (coordPartial b.succ (lid ρ) q * coordPartial j.succ k q)) u := by
      refine integral_congr_ae (.of_forall fun y => ?_)
      show coordPartial b.succ (lid ρ) (ev u y) * coordPartial 0 k (ev u y) = ∑ j : Fin 3, -velV z j.succ u * (coordPartial b.succ (lid ρ) (ev u y) * coordPartial j.succ k (ev u y))
      rcases sh0 hu y b.succ with h | h
      · rw [h]; simp
      · rw [(shell _ (by rw [ev_zero]; exact hu) h.1 h.2).1]; simp only [speedOf, ev_zero, Fin.sum_univ_three]; ring
    have sw : ∀ j : Fin 3, slice (fun q => coordPartial b.succ (lid ρ) q * coordPartial j.succ k q) u = slice (fun q => coordPartial j.succ (lid ρ) q * coordPartial b.succ k q) u := fun j => by
      have := swirl K F b j u; rw [slice_sub ((K.d _).mul (dF _)) ((K.d _).mul (dF _))] at this; linarith
    have e2 : slice (fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * (speedOf z j q * coordPartial b.succ k q)) u = slice (fun q => ∑ j : Fin 3, velV z j.succ u * (coordPartial j.succ (lid ρ) q * coordPartial b.succ k q)) u := by
      refine integral_congr_ae (.of_forall fun y => Finset.sum_congr rfl fun j _ => ?_)
      show coordPartial j.succ (lid ρ) (ev u y) * (speedOf z j (ev u y) * coordPartial b.succ k (ev u y)) = _
      rw [speedOf, ev_zero]; ring
    rw [e1, e2, slice_sum _ fun j _ => ((K.d _).mul (dF _)).smul _, slice_sum _ fun j _ => ((K.d _).mul (dF _)).smul _, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [slice_mul, slice_mul, sw]; ring
  have near : ∀ᶠ u in 𝓝 t, |u| < 2 * τ := (continuous_abs.continuousAt (x := t)).eventually (gt_mem_nhds ht)
  have dturn : ∀ b : Fin 3, slice (coordPartial 0 fun q => coordPartial b.succ (lid ρ) q * coordPartial 0 k q) t = -slice (coordPartial 0 fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * (speedOf z j q * coordPartial b.succ k q)) t := fun b =>
    (hasDerivAt_slice (g_src b) t).unique (((hasDerivAt_slice (f_src b) t).fun_neg).congr_of_eventuallyEq (near.mono fun u hu => turn b hu))
  have tF : ∀ (b : Fin 4) q, coordPartial 0 (coordPartial b (lid ρ)) q = 0 := still_d F (lid_still ρ)
  -- the delay
  have late : ∀ b : Fin 3, slice (fun q => lap3 (lid ρ) q * coordPartial b.succ (coordPartial 0 (coordPartial 0 r)) q) t = 2 * slice (coordPartial 0 fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * (speedOf z j q * coordPartial b.succ k q)) t := fun b => by
    have ls : ContDiff ℝ ∞ (lap3 (lid ρ)) := ContDiff.sum fun i _ => smooth_d (smooth_d F _) _
    have cm : coordPartial b.succ (lap3 (lid ρ)) = lap3 (coordPartial b.succ (lid ρ)) := funext fun q => by
      unfold lap3
      rw [coordPartial_sum Finset.univ (fun i _ => (smooth_d (smooth_d F i.succ) i.succ).differentiable (by simp) q) b.succ]
      exact Finset.sum_congr rfl fun i _ => by rw [comm_d (smooth_d F i.succ) b.succ i.succ, comm_d F b.succ i.succ]
    rw [slice_parts r2 ls b t, cm, lap_parts r2 (dF _)]
    have e : slice (fun q => coordPartial b.succ (lid ρ) q * lap3 (coordPartial 0 (coordPartial 0 r)) q) t = slice (fun q => 2 * coordPartial 0 (fun q => coordPartial b.succ (lid ρ) q * coordPartial 0 k q) q) t := by
      refine integral_congr_ae (.of_forall fun y => ?_)
      show coordPartial b.succ (lid ρ) (ev t y) * lap3 (coordPartial 0 (coordPartial 0 r)) (ev t y) = 2 * coordPartial 0 (fun q => coordPartial b.succ (lid ρ) q * coordPartial 0 k q) (ev t y)
      rw [Covariance.coordPartial_mul 0 ((dF _).differentiable (by simp) _) ((K.d 0).diff _), tF, zero_mul, zero_add]
      rcases sh0 ht y b.succ with h | h
      · rw [h]; ring
      · rw [(shell _ (by rw [ev_zero]; exact ht) h.1 h.2).2]; ring
    rw [e, slice_mul, dturn]; ring
  -- the three parts
  have S1 : slice (fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * coordPartial 0 (fun q => speedOf z j q * whirl s k i q + speedOf z i q * whirl s k j q) q) t =
      2 * (s (i + 1) * slice (coordPartial 0 fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * (speedOf z j q * coordPartial (i + 2).succ k q)) t - s (i + 2) * slice (coordPartial 0 fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * (speedOf z j q * coordPartial (i + 1).succ k q)) t) := by
    have u_src : Src fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * (speedOf z i q * whirl s k j q) := Src.sum _ fun j _ => ((W j).mul (V i)).mul (dF _)
    have u0 : slice (fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * (speedOf z i q * whirl s k j q)) = fun _ => 0 := funext fun u => by
      have a1 := swirl K F 0 1 u; have a2 := swirl K F 0 2 u; have a3 := swirl K F 1 2 u
      simp only [show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl] at a1 a2 a3
      have sw : ∀ a b : Fin 4, Src fun q => coordPartial a (lid ρ) q * coordPartial b k q - coordPartial b (lid ρ) q * coordPartial a k q := fun a b => src_sub ((K.d _).mul (dF _)) ((K.d _).mul (dF _))
      have e : slice (fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * (speedOf z i q * whirl s k j q)) u = slice (fun q => 2 * velV z i.succ u * ((s 2 * -(coordPartial 1 (lid ρ) q * coordPartial 2 k q - coordPartial 2 (lid ρ) q * coordPartial 1 k q) + s 1 * (coordPartial 1 (lid ρ) q * coordPartial 3 k q - coordPartial 3 (lid ρ) q * coordPartial 1 k q)) +
          s 0 * -(coordPartial 2 (lid ρ) q * coordPartial 3 k q - coordPartial 3 (lid ρ) q * coordPartial 2 k q))) u := by
        refine integral_congr_ae (.of_forall fun y => ?_)
        show ∑ j : Fin 3, coordPartial j.succ (lid ρ) (ev u y) * (speedOf z i (ev u y) * whirl s k j (ev u y)) = _
        simp only [Fin.sum_univ_three, whirl, speedOf, ev_zero, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
          show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl]; ring
      rw [e, slice_mul, slice_add (((nn (sw 1 2)).smul _).add ((sw 1 3).smul _)) ((nn (sw 2 3)).smul _), slice_add ((nn (sw 1 2)).smul _) ((sw 1 3).smul _), slice_mul, slice_mul, slice_mul, slice_neg, slice_neg, a1, a2, a3]; ring
    have u1 : slice (coordPartial 0 fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * (speedOf z i q * whirl s k j q)) t = 0 := by
      have := hasDerivAt_slice u_src t; rw [u0] at this; exact this.unique (hasDerivAt_const t _)
    have e : slice (fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * coordPartial 0 (fun q => speedOf z j q * whirl s k i q + speedOf z i q * whirl s k j q) q) t =
        slice (fun q => 2 * (s (i + 1) * coordPartial 0 (fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * (speedOf z j q * coordPartial (i + 2).succ k q)) q - s (i + 2) * coordPartial 0 (fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * (speedOf z j q * coordPartial (i + 1).succ k q)) q) +
          coordPartial 0 (fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * (speedOf z i q * whirl s k j q)) q) t := by
      congr 1; funext q
      have sum0 : ∀ {f : Fin 3 → Coord 4 → ℝ}, (∀ j, Src (f j)) → coordPartial 0 (fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * f j q) q = ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * coordPartial 0 (f j) q := fun {f} hf => by
        rw [coordPartial_sum Finset.univ (fun j _ => ((hf j).mul (dF _)).diff q) 0]
        exact Finset.sum_congr rfl fun j _ => by rw [Covariance.coordPartial_mul 0 ((dF _).differentiable (by simp) q) ((hf j).diff q), tF, zero_mul, zero_add]
      rw [sum0 (f := fun j q => speedOf z j q * coordPartial (i + 2).succ k q) (fun j => (K.d _).mul (V j)), sum0 (f := fun j q => speedOf z j q * coordPartial (i + 1).succ k q) (fun j => (K.d _).mul (V j)), sum0 (f := fun j q => speedOf z i q * whirl s k j q) (fun j => (W j).mul (V i))]
      have one : ∀ j : Fin 3, coordPartial 0 (fun q => speedOf z j q * whirl s k i q + speedOf z i q * whirl s k j q) q = 2 * (s (i + 1) * coordPartial 0 (fun q => speedOf z j q * coordPartial (i + 2).succ k q) q - s (i + 2) * coordPartial 0 (fun q => speedOf z j q * coordPartial (i + 1).succ k q) q) + coordPartial 0 (fun q => speedOf z i q * whirl s k j q) q := fun j => by
        rw [coordPartial_add (((W i).mul (V j)).diff q) (((W j).mul (V i)).diff q)]; congr 1
        rw [show (fun q => speedOf z j q * whirl s k i q) = fun q => 2 * (s (i + 1) * (speedOf z j q * coordPartial (i + 2).succ k q) - s (i + 2) * (speedOf z j q * coordPartial (i + 1).succ k q)) from funext fun q => by rw [whirl]; ring,
          coordPartial_const_mul, coordPartial_sub ((((K.d _).mul (V j)).smul _).diff q) ((((K.d _).mul (V j)).smul _).diff q), coordPartial_const_mul, coordPartial_const_mul]
      simp only [one, Fin.sum_univ_three]; ring
    rw [e, slice_add ((src_sub (((f_src _).d 0).smul _) (((f_src _).d 0).smul _)).smul _) (u_src.d 0), u1, add_zero, slice_mul, slice_sub (((f_src _).d 0).smul _) (((f_src _).d 0).smul _), slice_mul, slice_mul]
  have S2 : slice (fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * coordPartial j.succ (whirl s (fun q => k q + 1 / 2 * coordPartial 0 (coordPartial 0 r) q) i) q) t =
      -(2 * (s (i + 1) * slice (coordPartial 0 fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * (speedOf z j q * coordPartial (i + 2).succ k q)) t - s (i + 2) * slice (coordPartial 0 fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * (speedOf z j q * coordPartial (i + 1).succ k q)) t)) := by
    have ls : ContDiff ℝ ∞ (lap3 (lid ρ)) := ContDiff.sum fun i _ => smooth_d (smooth_d F _) _
    have cm : ∀ b : Fin 3, coordPartial b.succ (lap3 (lid ρ)) = lap3 (coordPartial b.succ (lid ρ)) := fun b => funext fun q => by
      unfold lap3
      rw [coordPartial_sum Finset.univ (fun i _ => (smooth_d (smooth_d F i.succ) i.succ).differentiable (by simp) q) b.succ]
      exact Finset.sum_congr rfl fun i _ => by rw [comm_d (smooth_d F i.succ) b.succ i.succ, comm_d F b.succ i.succ]
    have a1 : slice (fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * coordPartial j.succ (whirl s (fun q => k q + 1 / 2 * coordPartial 0 (coordPartial 0 r) q) i) q) t = -slice (fun q => lap3 (lid ρ) q * whirl s (fun q => k q + 1 / 2 * coordPartial 0 (coordPartial 0 r) q) i q) t := by
      rw [slice_sum _ fun j _ => ((L i).d _).mul (dF _), Finset.sum_congr rfl fun j _ => slice_parts (L i) (dF _) j t, Finset.sum_neg_distrib,
        show (fun q => lap3 (lid ρ) q * whirl s (fun q => k q + 1 / 2 * coordPartial 0 (coordPartial 0 r) q) i q) = fun q => ∑ j : Fin 3, coordPartial j.succ (coordPartial j.succ (lid ρ)) q * whirl s (fun q => k q + 1 / 2 * coordPartial 0 (coordPartial 0 r) q) i q from funext fun q => Finset.sum_mul _ _ _,
        slice_sum _ fun j _ => (L i).mul (smooth_d (dF _) _)]
    have a2 : ∀ b : Fin 3, slice (fun q => lap3 (lid ρ) q * coordPartial b.succ k q) t = 0 := fun b => by rw [slice_parts K ls b t, cm, slope, neg_zero]
    have kd : ∀ b : Fin 3, coordPartial b.succ (fun q => k q + 1 / 2 * coordPartial 0 (coordPartial 0 r) q) = fun q => coordPartial b.succ k q + 1 / 2 * coordPartial b.succ (coordPartial 0 (coordPartial 0 r)) q := fun b => funext fun q => by
      rw [coordPartial_add (K.diff q) ((r2.diff q).const_mul _), coordPartial_const_mul]
    have x1 : ∀ b : Fin 3, Src fun q => lap3 (lid ρ) q * coordPartial b.succ k q := fun b => (K.d _).mul ls
    have x2 : ∀ b : Fin 3, Src fun q => lap3 (lid ρ) q * coordPartial b.succ (coordPartial 0 (coordPartial 0 r)) q := fun b => (r2.d _).mul ls
    have x3 : ∀ b : Fin 3, Src fun q => lap3 (lid ρ) q * coordPartial b.succ k q + 1 / 2 * (lap3 (lid ρ) q * coordPartial b.succ (coordPartial 0 (coordPartial 0 r)) q) := fun b => (x1 b).add ((x2 b).smul _)
    have a3 : slice (fun q => lap3 (lid ρ) q * whirl s (fun q => k q + 1 / 2 * coordPartial 0 (coordPartial 0 r) q) i q) t =
        slice (fun q => 2 * (s (i + 1) * (lap3 (lid ρ) q * coordPartial (i + 2).succ k q + 1 / 2 * (lap3 (lid ρ) q * coordPartial (i + 2).succ (coordPartial 0 (coordPartial 0 r)) q)) - s (i + 2) * (lap3 (lid ρ) q * coordPartial (i + 1).succ k q + 1 / 2 * (lap3 (lid ρ) q * coordPartial (i + 1).succ (coordPartial 0 (coordPartial 0 r)) q)))) t := by
      congr 1; funext q; rw [whirl, kd, kd]; ring
    rw [a1, a3, slice_mul, slice_sub ((x3 _).smul _) ((x3 _).smul _), slice_mul, slice_mul, slice_add (x1 _) ((x2 _).smul _), slice_add (x1 _) ((x2 _).smul _), slice_mul, slice_mul, a2, a2, late, late]; ring
  have p1 : Src fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * coordPartial 0 (fun q => speedOf z j q * whirl s k i q + speedOf z i q * whirl s k j q) q := Src.sum _ fun j _ => ((U i j).d 0).mul (dF _)
  have p2 : Src fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * coordPartial j.succ (whirl s (fun q => k q + 1 / 2 * coordPartial 0 (coordPartial 0 r) q) i) q := Src.sum _ fun j _ => ((L i).d _).mul (dF _)
  have e : spinFlow z (lid ρ) s k r i = fun q => -(∑ j : Fin 3, coordPartial j.succ (lid ρ) q * coordPartial 0 (fun q => speedOf z j q * whirl s k i q + speedOf z i q * whirl s k j q) q) - ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * coordPartial j.succ (whirl s (fun q => k q + 1 / 2 * coordPartial 0 (coordPartial 0 r) q) i) q := funext fun q => by
    rw [spinFlow, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  exact ⟨src_sub (nn p1) p2, by rw [slice_sub (nn p1) p2, slice_neg, S1, S2]; ring⟩
end shell

end RH.PairWaves

end

#print axioms RH.PairWaves.spinOwn_mom
#print axioms RH.PairWaves.lid_slope
#print axioms RH.PairWaves.spin_flow
