import Vendor.Whole.Jan01.PairWaves.TideForce

/-!
# The force on a spin in the tide of the others, as one flux

**Draft of 2027-01-02, not built yet**: nothing here is proved until it compiles. It is not in `Vendor.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology MeasureTheory Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Linearised
open scoped ContDiff

section point
variable {T : Fin 4 → Fin 4 → Mat4} {k : Coord 4 → ℝ} {q : Coord 4}

theorem curl2_swap (P : Fin 4 → Fin 4 → ℝ) : curl2 P 1 1 = 0 ∧ curl2 P 2 2 = 0 ∧ curl2 P 3 3 = 0 ∧ curl2 P 2 1 = -curl2 P 1 2 ∧ curl2 P 3 1 = -curl2 P 1 3 ∧ curl2 P 3 2 = -curl2 P 2 3 := by
  unfold curl2; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- The curl of the others' drag near the event is `curlB`. -/
theorem curl_tide (h : Tide T) (q : Coord 4) : curl2 (fun c a => tide1 T q c 0 a) 1 2 = curlB T 2 q ∧ curl2 (fun c a => tide1 T q c 0 a) 1 3 = -curlB T 1 q ∧ curl2 (fun c a => tide1 T q c 0 a) 2 3 = curlB T 0 q := by
  have z : ∀ d a b, T d 0 a b = 0 := fun d a b => by rw [h.comm, h.time]
  simp only [curl2, tide1, Matrix.of_apply, Fin.sum_univ_four, z, curlB, slopeB, Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
    show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem dragK_d (hk : ContDiff ℝ ∞ k) (s : Coord 3) (c : Fin 4) (i : Fin 3) (q : Coord 4) : coordPartial c (dragK s k i.succ) q = 2 * (s (i + 1) * coordPartial c (coordPartial (i + 2).succ k) q - s (i + 2) * coordPartial c (coordPartial (i + 1).succ k) q) := by
  have d := fun b => (smooth_d hk b).differentiable (by simp) q
  change coordPartial c (fun q => 2 * (s (i + 1) * coordPartial (i + 2).succ k q - s (i + 2) * coordPartial (i + 1).succ k q)) q = _
  rw [coordPartial_const_mul, coordPartial_sub ((d _).const_mul _) ((d _).const_mul _), coordPartial_const_mul, coordPartial_const_mul]

theorem dragK_dd (hk : ContDiff ℝ ∞ k) (s : Coord 3) (c e : Fin 4) (i : Fin 3) (q : Coord 4) :
    coordPartial c (coordPartial e (dragK s k i.succ)) q = 2 * (s (i + 1) * coordPartial c (coordPartial e (coordPartial (i + 2).succ k)) q - s (i + 2) * coordPartial c (coordPartial e (coordPartial (i + 1).succ k)) q) := by
  have d := fun b => (smooth_d (smooth_d hk b) e).differentiable (by simp) q
  rw [show coordPartial e (dragK s k i.succ) = fun q => 2 * (s (i + 1) * coordPartial e (coordPartial (i + 2).succ k) q - s (i + 2) * coordPartial e (coordPartial (i + 1).succ k) q) from funext fun q => dragK_d hk s e i q]
  rw [coordPartial_const_mul, coordPartial_sub ((d _).const_mul _) ((d _).const_mul _), coordPartial_const_mul, coordPartial_const_mul]

theorem potK_d (hk : ContDiff ℝ ∞ k) (s : Coord 3) (c : Fin 4) (q : Coord 4) : coordPartial c (potK s k) q = -2 * ∑ m : Fin 3, s m * coordPartial c (coordPartial m.succ k) q := by
  have d : ∀ m ∈ (Finset.univ : Finset (Fin 3)), DifferentiableAt ℝ (fun q => s m * coordPartial m.succ k q) q := fun m _ => ((smooth_d hk _).differentiable (by simp) q).const_mul _
  unfold potK
  rw [coordPartial_const_mul, coordPartial_sum Finset.univ d c]; simp only [coordPartial_const_mul]

/-- **What the two drags do at a place without a source**: the product's part, less the stress of the curls. -/
theorem tide_point (h : Tide T) (hk : ContDiff ℝ ∞ k) (s : Coord 3) (lap : ∀ᶠ p in 𝓝 q, lap3 k p = 0) (i j : Fin 3) :
    2 * einS (fun a b => bil (tide0 T q) (tide1 T q) T (offM fun a => dragK s k a q) (fun c => offM (dr1 (dragK s k) q c)) (fun c d => offM (dr2 (dragK s k) q c d)) a b) i.succ j.succ =
      2 * einS (ricSum (prodD (tide0 T q) (tide1 T q) T (fun a => dragK s k a q) (dr1 (dragK s k) q) (dr2 (dragK s k) q))) i.succ j.succ -
        (curlB T i q * coordPartial j.succ (potK s k) q + curlB T j q * coordPartial i.succ (potK s k) q - if i = j then ∑ k' : Fin 3, curlB T k' q * coordPartial k'.succ (potK s k) q else 0) := by
  have r1 : (0 : Fin 3) + 1 = 1 := rfl
  have r2 : (0 : Fin 3) + 2 = 2 := rfl
  have r3 : (1 : Fin 3) + 1 = 2 := rfl
  have r4 : (1 : Fin 3) + 2 = 0 := rfl
  have r5 : (2 : Fin 3) + 1 = 0 := rfl
  have r6 : (2 : Fin 3) + 2 = 1 := rfl
  have t1 : (0 : Fin 3).succ = 1 := rfl
  have t2 : (1 : Fin 3).succ = 2 := rfl
  have t3 : (2 : Fin 3).succ = 3 := rfl
  have G := tide_still h q
  have W0 : ∀ q, dragK s k 0 q = 0 := fun _ => rfl
  have cmk : ∀ a b, coordPartial a (coordPartial b k) q = coordPartial b (coordPartial a k) q := fun a b => congrFun (comm_d hk a b) q
  have c12 : ∀ a b c, coordPartial a (coordPartial b (coordPartial c k)) q = coordPartial b (coordPartial a (coordPartial c k)) q := fun a b c => congrFun (comm_d (smooth_d hk c) a b) q
  have c23 : ∀ a b c, coordPartial a (coordPartial b (coordPartial c k)) q = coordPartial a (coordPartial c (coordPartial b k)) q := fun a b c => by rw [comm_d hk b c]
  have H : StillH (dr1 (dragK s k) q) (dr2 (dragK s k) q) := by
    refine ⟨fun c d a => ?_, fun a => by rw [dr1, if_pos rfl], fun d a => by rw [dr2, if_pos rfl]⟩
    unfold dr2
    refine Fin.cases ?_ (fun a' => ?_) a
    · rw [show dragK s k 0 = fun _ => 0 from rfl, show ∀ c, coordPartial c (fun _ : Coord 4 => (0 : ℝ)) = fun _ => 0 from fun c => funext fun q => coordPartial_const _ _ _, coordPartial_const, show ∀ c, coordPartial c (fun _ : Coord 4 => (0 : ℝ)) = fun _ => 0 from fun c => funext fun q => coordPartial_const _ _ _, coordPartial_const]
      split_ifs <;> rfl
    · rw [dragK_dd hk, dragK_dd hk, c12 c d, c12 c d]; split_ifs <;> rfl
  have lap0 : coordPartial 1 (coordPartial 1 k) q + coordPartial 2 (coordPartial 2 k) q + coordPartial 3 (coordPartial 3 k) q = 0 := by
    have := lap.self_of_nhds; rw [lap3, Fin.sum_univ_three] at this; exact this
  have lapd : ∀ b, coordPartial 1 (coordPartial 1 (coordPartial b k)) q + coordPartial 2 (coordPartial 2 (coordPartial b k)) q + coordPartial 3 (coordPartial 3 (coordPartial b k)) q = 0 := fun b => by
    have e : coordPartial b (lap3 k) q = 0 := by rw [Covariance.coordPartial_congr b (show lap3 k =ᶠ[𝓝 q] fun _ => 0 from lap), coordPartial_const]
    have d : ∀ i ∈ (Finset.univ : Finset (Fin 3)), DifferentiableAt ℝ (coordPartial (Fin.succ i) (coordPartial (Fin.succ i) k)) q := fun i _ => (smooth_d (smooth_d hk _) _).differentiable (by simp) q
    have e' := coordPartial_sum Finset.univ d b
    rw [Fin.sum_univ_three, show (fun q => ∑ i : Fin 3, coordPartial (Fin.succ i) (coordPartial (Fin.succ i) k) q) = lap3 k from rfl, e] at e'
    rw [e', t1, t2, t3, c23 1 1 b, c12 1 b 1, c23 2 2 b, c12 2 b 2, c23 3 3 b, c12 3 b 3]
  have l1 := lapd 1; have l2 := lapd 2; have l3 := lapd 3
  have q2 : ∀ (c d : Fin 4) (a : Fin 3), c ≠ 0 → d ≠ 0 → dr2 (dragK s k) q c d a.succ = 2 * (s (a + 1) * coordPartial c (coordPartial d (coordPartial (a + 2).succ k)) q - s (a + 2) * coordPartial c (coordPartial d (coordPartial (a + 1).succ k)) q) := fun c d a hc hd => by
    rw [dr2, if_neg hc, if_neg hd, dragK_dd hk]
  have q1 : ∀ (c : Fin 4) (a : Fin 3), c ≠ 0 → dr1 (dragK s k) q c a.succ = 2 * (s (a + 1) * coordPartial c (coordPartial (a + 2).succ k) q - s (a + 2) * coordPartial c (coordPartial (a + 1).succ k) q) := fun c a hc => by
    rw [dr1, if_neg hc, dragK_d hk]
  have q2a := fun c d hc hd => q2 c d 0 hc hd; have q2b := fun c d hc hd => q2 c d 1 hc hd; have q2c := fun c d hc hd => q2 c d 2 hc hd
  have q1a := fun c hc => q1 c 0 hc; have q1b := fun c hc => q1 c 1 hc; have q1c := fun c hc => q1 c 2 hc
  simp only [r1, r2, r3, r4, r5, r6, t1, t2, t3] at q2a q2b q2c q1a q1b q1c
  have n1 : (1 : Fin 4) ≠ 0 := by decide
  have n2 : (2 : Fin 4) ≠ 0 := by decide
  have n3 : (3 : Fin 4) ≠ 0 := by decide
  have dh : ∀ j, j ≠ 0 → (dr2 (dragK s k) q 1 j 1 - dr2 (dragK s k) q 1 1 j) + (dr2 (dragK s k) q 2 j 2 - dr2 (dragK s k) q 2 2 j) + (dr2 (dragK s k) q 3 j 3 - dr2 (dragK s k) q 3 3 j) = 0 := fun j hj => by
    obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj
    obtain rfl | rfl | rfl : j' = 0 ∨ j' = 1 ∨ j' = 2 := by fin_cases j' <;> simp
    all_goals
      simp only [t1, t2, t3, q2a _ _ n1 n1, q2a _ _ n2 n2, q2a _ _ n3 n3, q2a _ _ n1 n2, q2a _ _ n1 n3, q2b _ _ n1 n1, q2b _ _ n2 n2, q2b _ _ n3 n3, q2b _ _ n2 n1, q2b _ _ n2 n3, q2c _ _ n1 n1, q2c _ _ n2 n2, q2c _ _ n3 n3, q2c _ _ n3 n1, q2c _ _ n3 n2]
      simp only [c12 2 1, c12 3 1, c12 3 2, c23 _ 2 1, c23 _ 3 1, c23 _ 3 2] at l1 l2 l3 ⊢
    · linear_combination (-(2 * s 1)) * l3 + 2 * s 2 * l2
    · linear_combination (-(2 * s 2)) * l1 + 2 * s 0 * l3
    · linear_combination (-(2 * s 0)) * l2 + 2 * s 1 * l1
  have B := fun {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) => still_space (A := fun a => dragK s k a q) G H h.empty dh ha hb
  obtain ⟨B0, R0⟩ := still_time (A := fun a => dragK s k a q) G H
  obtain ⟨f12, f13, f23⟩ := curl_tide h q
  obtain ⟨f11, f22, f33, f21, f31, f32⟩ := curl2_swap fun c a => tide1 T q c 0 a
  obtain ⟨F11, F22, F33, F21, F31, F32⟩ := curl2_swap (dr1 (dragK s k) q)
  have F12 : curl2 (dr1 (dragK s k) q) 1 2 = coordPartial 3 (potK s k) q := by
    rw [curl2, q1b 1 n1, q1a 2 n2, potK_d hk, Fin.sum_univ_three, t1, t2, t3]; simp only [cmk 2 1, cmk 3 1, cmk 3 2]; linear_combination (2 * s 2) * lap0
  have F13 : curl2 (dr1 (dragK s k) q) 1 3 = -coordPartial 2 (potK s k) q := by
    rw [curl2, q1c 1 n1, q1a 3 n3, potK_d hk, Fin.sum_univ_three, t1, t2, t3]; simp only [cmk 2 1, cmk 3 1, cmk 3 2]; linear_combination (-(2 * s 1)) * lap0
  have F23 : curl2 (dr1 (dragK s k) q) 2 3 = coordPartial 1 (potK s k) q := by
    rw [curl2, q1c 2 n2, q1b 3 n3, potK_d hk, Fin.sum_univ_three, t1, t2, t3]; simp only [cmk 2 1, cmk 3 1, cmk 3 2]; linear_combination (2 * s 0) * lap0
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  all_goals obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  all_goals
    simp only [t1, t2, t3, einS, spur, B n1 n1, B n2 n2, B n3 n3, B n1 n2, B n1 n3, B n2 n1, B n2 n3, B n3 n1, B n3 n2, B0, R0, f11, f22, f33, f21, f31, f32, f12, f13, f23, F11, F22, F33, F21, F31, F32, F12, F13, F23, Fin.sum_univ_three, Fin.reduceEq, if_true, if_false]
    ring
end point

/-! ## The flux -/

section flux
variable {T : Fin 4 → Fin 4 → Mat4} {z : ℝ → Coord 3} {ρ τ t : ℝ}

theorem push_src {H : MetricField 4} {F : Coord 4 → ℝ} (h : Held H) (hF : ContDiff ℝ ∞ F) (i : Fin 3) : Src (pushed F H i.succ) := by
  have := Src.sum Finset.univ fun (j : Fin 3) _ => (h.left_src i.succ j.succ).mul (smooth_d hF j.succ)
  simp only [Fin.sum_univ_three] at this; exact this

theorem prod_point {W : Fin 4 → Coord 4 → ℝ} {F : Coord 4 → ℝ} (h : Tide T) (hW : ∀ a, Src (W a)) (i : Fin 3) (y : Coord 3) :
    ∑ j : Fin 3, coordPartial j.succ F (ev t y) * (2 * einS (ricSum (prodD (tide0 T (ev t y)) (tide1 T (ev t y)) T (fun a => W a (ev t y)) (dr1 W (ev t y)) (dr2 W (ev t y)))) i.succ j.succ) = pushed F (prodField T W t) i.succ (ev t y) := by
  have l : (fun k j => linRicci (eta 4) (prodField T W t) k j (ev t y)) = ricSum (prodD (tide0 T (ev t y)) (tide1 T (ev t y)) T (fun a => W a (ev t y)) (dr1 W (ev t y)) (dr2 W (ev t y))) := by
    funext k j
    have := congrFun (congrFun (congrFun (lin_ric (prodField T W t) (ev t y)) k) j) (ev t y)
    rw [this]; congr 1; funext x y' a b
    rw [prod_dd h hW, space_ev]
  rw [pushed, l, Fin.sum_univ_three]; rfl

/-- The density of the force of the tide `T` on a spin `s` with the distance `k` for `1/r`. -/
def tideForce (T : Fin 4 → Fin 4 → Mat4) (F : Coord 4 → ℝ) (s : Coord 3) (k : Coord 4 → ℝ) (i : Fin 3) (q : Coord 4) : ℝ :=
  ∑ j : Fin 3, coordPartial j.succ F q * (2 * einS (fun a b => bil (tide0 T q) (tide1 T q) T (offM fun a => dragK s k a q) (fun c => offM (dr1 (dragK s k) q c)) (fun c d => offM (dr2 (dragK s k) q c d)) a b) i.succ j.succ)

/-- **The force of the tide on a spin, as a flux through the shell**: `−8π` times the spin times the slope of the curl of the others' drag. It does not ask for the form of the shell, nor where in it the body is. -/
theorem tide_flux (h : Tide T) (hz : ContDiff ℝ ∞ z) (hρ : 0 < ρ) (ht : |t| < 2 * τ) (hτ : 0 < τ) (hp : ∀ s, |s| ≤ 3 * τ → ‖z s‖ ≤ 2 / 5 * ρ) (inside : ‖z t‖ ≤ 2 / 5 * ρ) (s : Coord 3) (i : Fin 3) :
    Integrable (fun y : Coord 3 => tideForce T (lid ρ) s (fun q => annul ρ τ q * farK z q) i (ev t y)) ∧ slice (tideForce T (lid ρ) s (fun q => annul ρ τ q * farK z q) i) t = -(8 * Real.pi * ∑ l, s l * slopeB T i l) := by
  have K : Src fun q => annul ρ τ q * farK z q := annul_src hρ hτ fun q h0 h1 _ => farK_smooth hz (far_ne fun e => by
    have := hp (q 0) h0; rw [← e] at this; linarith)
  have N := stress_flux h hz hρ ht hτ hp inside s i
  obtain ⟨k, hk⟩ : ∃ k, k = fun q => annul ρ τ q * farK z q := ⟨_, rfl⟩
  rw [← hk] at K N ⊢
  have F := lid_smooth ρ
  have W : ∀ a, Src (dragK s k a) := fun a => by
    refine Fin.cases Src.zero (fun i => ?_) a
    exact whirl_src K s i
  have X : Src (potK s k) := (Src.sum Finset.univ fun m _ => (K.d m.succ).smul (s m)).smul (-2)
  have P := prod_push (t := t) h W F (lid_still ρ) i
  have Ns : Src fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * (curlB T i q * coordPartial j.succ (potK s k) q + curlB T j q * coordPartial i.succ (potK s k) q - if i = j then ∑ k' : Fin 3, curlB T k' q * coordPartial k'.succ (potK s k) q else 0) := by
    refine Src.sum _ fun j _ => Src.mul (src_sub (((X.d _).mul (curlB_smooth i)).add ((X.d _).mul (curlB_smooth j))) ?_) (smooth_d F _)
    split_ifs
    · exact Src.sum _ fun k' _ => (X.d _).mul (curlB_smooth k')
    · exact Src.zero
  have Pi : Integrable fun y : Coord 3 => ∑ j : Fin 3, coordPartial j.succ (lid ρ) (ev t y) * (2 * einS (ricSum (prodD (tide0 T (ev t y)) (tide1 T (ev t y)) T (fun a => dragK s k a (ev t y)) (dr1 (dragK s k) (ev t y)) (dr2 (dragK s k) (ev t y)))) i.succ j.succ) := by
    have := slice_int (push_src (prod_held (T := T) (t := t) W) F i) t
    exact this.congr (.of_forall fun y => (prod_point h W i y).symm)
  have Ni := slice_int Ns t
  have pt : ∀ y, tideForce T (lid ρ) s k i (ev t y) = (∑ j : Fin 3, coordPartial j.succ (lid ρ) (ev t y) * (2 * einS (ricSum (prodD (tide0 T (ev t y)) (tide1 T (ev t y)) T (fun a => dragK s k a (ev t y)) (dr1 (dragK s k) (ev t y)) (dr2 (dragK s k) (ev t y)))) i.succ j.succ)) -
      ∑ j : Fin 3, coordPartial j.succ (lid ρ) (ev t y) * (curlB T i (ev t y) * coordPartial j.succ (potK s k) (ev t y) + curlB T j (ev t y) * coordPartial i.succ (potK s k) (ev t y) - if i = j then ∑ k' : Fin 3, curlB T k' (ev t y) * coordPartial k'.succ (potK s k) (ev t y) else 0) := fun y => by
    rw [tideForce, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hy : ‖y‖ < ρ ∨ 2 * ρ < ‖y‖
    · rw [lid_d_zero hρ (by rwa [space_ev]) j.succ]; ring
    · push Not at hy
      have one : ∀ᶠ p in 𝓝 (ev t y), annul ρ τ =ᶠ[𝓝 p] fun _ => 1 := (annul_one hρ hτ (by rw [ev_zero]; exact ht) (by rw [space_ev]; linarith [hy.1]) (by rw [space_ev]; linarith [hy.2])).eventuallyEq_nhds
      have fn : far2 z (ev t y) ≠ 0 := far_ne (by
        rw [space_ev, ev_zero]; intro e; have := inside; rw [← e] at this; linarith [hy.1])
      have lap : ∀ᶠ p in 𝓝 (ev t y), lap3 k p = 0 := by
        filter_upwards [one, far_open hz fn] with p h1 h2
        have e : k =ᶠ[𝓝 p] farK z := by rw [hk]; filter_upwards [h1] with q hq; rw [hq, one_mul]
        have l := (lapl_far hz h2).1
        rw [lap3, Fin.sum_univ_three]
        rw [Covariance.coordPartial_congr _ (coordPartial_eventuallyEq e _), Covariance.coordPartial_congr _ (coordPartial_eventuallyEq e _), Covariance.coordPartial_congr _ (coordPartial_eventuallyEq e _)]; exact l
      rw [tide_point h K.smooth s lap i j]; ring
  refine ⟨(Pi.sub Ni).congr (.of_forall fun y => (pt y).symm), ?_⟩
  have e : slice (tideForce T (lid ρ) s k i) t = _ := (integral_congr_ae (.of_forall pt)).trans (integral_sub Pi Ni)
  rw [e]
  have P' : ∫ y : Coord 3, ∑ j : Fin 3, coordPartial j.succ (lid ρ) (ev t y) * (2 * einS (ricSum (prodD (tide0 T (ev t y)) (tide1 T (ev t y)) T (fun a => dragK s k a (ev t y)) (dr1 (dragK s k) (ev t y)) (dr2 (dragK s k) (ev t y)))) i.succ j.succ) = 0 := P
  have N' : ∫ y : Coord 3, ∑ j : Fin 3, coordPartial j.succ (lid ρ) (ev t y) * (curlB T i (ev t y) * coordPartial j.succ (potK s k) (ev t y) + curlB T j (ev t y) * coordPartial i.succ (potK s k) (ev t y) - if i = j then ∑ k' : Fin 3, curlB T k' (ev t y) * coordPartial k'.succ (potK s k) (ev t y) else 0) = 8 * Real.pi * ∑ l, s l * slopeB T i l := N
  rw [P', N', zero_sub]
end flux

end RH.PairWaves

end

#print axioms RH.PairWaves.curl_tide
#print axioms RH.PairWaves.tide_point
#print axioms RH.PairWaves.tide_flux
