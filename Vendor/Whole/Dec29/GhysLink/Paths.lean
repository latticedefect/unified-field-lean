import Vendor.Whole.Dec29.GhysLink.Lattice

/-!
# Gauss's integral along a path of lattices

Tom, 2026-12-29: "Prove Ghys's step".

* `om x v`: Gauss's integral with the trefoil of one line element `v` at `x`; so `I x knot` is `om` added up along `x` (`I_om`).
* `Jp c`: the same along a path of bases `c` from the time `0` to `1`, run through so that it starts and stops gently (`Pf`).
* **`square`**: round the edge of a square of lattices the integral is zero, because the edge can be drawn together to a point (`I_const`).
* `F a b`: the integral along the straight path from `a` to `b`. **`F_add`**, **`F_path`** (every path from `a` to `b` has the same), **`F_deck`** (a change of basis of all lattices does not matter).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GhysLink

open Set MeasureTheory Filter Topology Matrix RH.HopfLink

/-- Gauss's integral with the trefoil of the line element `v` at `x`. -/
def om (x v : V4) : ℝ := ∫ u in (0 : ℝ)..2 * Real.pi, E x v (knot u) (deriv knot u)

theorem I_om (x : ℝ → V4) : 4 * Real.pi * I x knot = ∫ t in (0 : ℝ)..2 * Real.pi, om (x t) (deriv x t) := by
  have := Real.pi_pos
  rw [I, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]; rfl

theorem dst_smul (x : V4) (c : ℝ) (v : V4) : dst x (c • v) = c • dst x v := by
  funext i; fin_cases i <;> simp [dst] <;> ring

theorem om_smul (x : V4) (c : ℝ) (v : V4) : om x (c • v) = c * om x v := by
  rw [om, om, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [E, dst_smul, W]
  rw [show det3 (st x - st (knot u)) (c • dst x v) (dst (knot u) (deriv knot u)) = c * det3 (st x - st (knot u)) (dst x v) (dst (knot u) (deriv knot u)) by simp only [det3, Pi.smul_apply, smul_eq_mul]; ring, mul_div_assoc]

theorem om_zero (x : V4) : om x 0 = 0 := by have := om_smul x 0 0; simpa using this
theorem om_neg (x v : V4) : om x (-v) = -om x v := by have := om_smul x (-1) v; simpa using this

theorem om_meas {x : ℝ → V4} (hx : Loop x) : Measurable fun t => om (x t) (deriv x t) := by
  have m := ((E_meas hx knot_loop).stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))))
  simp only [om, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  exact m.measurable

/-- It is bounded along a closed curve off the knot. -/
theorem om_bounded {x : ℝ → V4} (hx : Loop x) (d : ∀ t u, x t ≠ knot u) : ∃ C, ∀ t, ‖om (x t) (deriv x t)‖ ≤ C := by
  have cG : Continuous fun q : Unit × ℝ × ℝ => √(deriv x q.2.1 ⬝ᵥ deriv x q.2.1) * √(deriv knot q.2.2 ⬝ᵥ deriv knot q.2.2) / d4 (x q.2.1) (knot q.2.2) := by
    have a : Continuous fun q : Unit × ℝ × ℝ => q.2.1 := continuous_fst.comp continuous_snd
    have b : Continuous fun q : Unit × ℝ × ℝ => q.2.2 := continuous_snd.comp continuous_snd
    have x' := hx.smooth.continuous_deriv le_rfl
    have k' := knot_loop.smooth.continuous_deriv le_rfl
    refine Continuous.div (Continuous.mul ?_ ?_) (d4_cont.comp ((hx.smooth.continuous.comp a).prodMk (knot_loop.smooth.continuous.comp b))) fun q => (d4_pos (d _ _)).ne'
    · exact Real.continuous_sqrt.comp (dot_self_cont.comp (x'.comp a))
    · exact Real.continuous_sqrt.comp (dot_self_cont.comp (k'.comp b))
  obtain ⟨C, hC0, hC⟩ := near_le cG ()
  have hC := hC.self_of_nhds
  have on : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ‖om (x t) (deriv x t)‖ ≤ C * |2 * Real.pi - 0| := fun t ht =>
    intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => (E_le (hx.unit t) (knot_unit u) (hx.orth t) (knot_loop.orth u) (d t u)).trans (hC t ht u (by rw [uIoc_of_le Real.two_pi_pos.le] at hu; exact Ioc_subset_Icc_self hu))
  refine ⟨C * |2 * Real.pi - 0|, fun t => ?_⟩
  have per : Function.Periodic (fun t => om (x t) (deriv x t)) (2 * Real.pi) := fun t => by
    have : deriv x (t + 2 * Real.pi) = deriv x t := by rw [← deriv_comp_add_const x (2 * Real.pi) t]; congr 1; exact funext hx.closed
    simp only [hx.closed, this]
  obtain ⟨s, hs, e⟩ := per.exists_mem_Ico₀ Real.two_pi_pos t
  rw [e]; exact on s ⟨hs.1, hs.2.le⟩

theorem om_int {x : ℝ → V4} (hx : Loop x) (d : ∀ t u, x t ≠ knot u) (a b : ℝ) : IntervalIntegrable (fun t => om (x t) (deriv x t)) volume a b := by
  obtain ⟨C, hC⟩ := om_bounded hx d
  exact (intervalIntegrable_const (c := C)).mono_fun (om_meas hx).aestronglyMeasurable (Eventually.of_forall fun t => (hC t).trans (le_abs_self C))

/-! ## 1. Gentle starts and stops -/

/-- A smooth step: `0` up to `−1/2`, `1` from `1/2` on. -/
def Hs (x : ℝ) : ℝ := Real.smoothTransition (x + 1 / 2)
theorem Hs_zero {x : ℝ} (h : x ≤ -(1 / 2)) : Hs x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
theorem Hs_one {x : ℝ} (h : 1 / 2 ≤ x) : Hs x = 1 := Real.smoothTransition.one_of_one_le (by linarith)
theorem Hs_mem (x : ℝ) : Hs x ∈ Icc (0 : ℝ) 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
theorem Hs_smooth : ContDiff ℝ 2 Hs := (Real.smoothTransition.contDiff (n := 2)).comp (contDiff_id.add contDiff_const)

/-- The profile: from `0` at `−π/4` to `1` at `π/4`. -/
def Pf (s : ℝ) : ℝ := Hs (Real.sin s)
theorem Pf_smooth : ContDiff ℝ 2 Pf := Hs_smooth.comp Real.contDiff_sin

theorem half_lt : (1 : ℝ) / 2 < √2 / 2 := by have := Real.one_lt_sqrt_two; linarith

/-- The speed of a curve in a smooth family is continuous. -/
theorem slice_cont {G : ℝ × ℝ → V4} {S : Set ℝ} (h : ∀ p ∈ S, ∀ t, ContDiffAt ℝ 2 G (p, t)) :
    (Continuous fun q : S × ℝ => G (q.1, q.2)) ∧ Continuous fun q : S × ℝ => deriv (fun t => G (q.1, t)) q.2 := by
  have inc : Continuous fun q : S × ℝ => ((q.1 : ℝ), q.2) := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  refine ⟨continuous_iff_continuousAt.2 fun q => ContinuousAt.comp (g := G) (h q.1 q.1.2 q.2).continuousAt inc.continuousAt, ?_⟩
  have e : (fun q : S × ℝ => deriv (fun t => G (q.1, t)) q.2) = fun q : S × ℝ => fderiv ℝ G (q.1, q.2) (0, 1) := funext fun q =>
    (((h q.1 q.1.2 q.2).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 (q.1 : ℝ)).prodMk (hasDerivAt_id q.2))).deriv
  rw [e]
  refine continuous_iff_continuousAt.2 fun q => ?_
  have f : ContinuousAt (fderiv ℝ G) ((q.1 : ℝ), q.2) := ((h q.1 q.1.2 q.2).fderiv_right (m := 1) (by norm_num)).continuousAt
  exact (ContinuousAt.comp (x := q) (f := fun q : S × ℝ => ((q.1 : ℝ), q.2)) (g := fderiv ℝ G) f inc.continuousAt).clm_apply continuousAt_const

/-- The integral along a path of bases. -/
def Jp (c : ℝ → ℂ × ℂ) : ℝ := ∫ s in (-(Real.pi / 4))..Real.pi / 4, om (Om (c (Pf s))) (deriv (fun s => Om (c (Pf s))) s)

theorem Jp_const (b : ℂ × ℂ) : Jp (fun _ => b) = 0 := by simp only [Jp, deriv_const, om_zero, intervalIntegral.integral_zero]

/-- **Round the edge of a square of lattices the integral is zero.** -/
theorem square {Ψ : ℝ × ℝ → ℂ × ℂ} (hΨ : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 Ψ q ∧ Ψ q ∈ Bas) :
    Jp (fun y => Ψ (1, y)) - Jp (fun x => Ψ (x, 1)) - Jp (fun y => Ψ (0, y)) + Jp (fun x => Ψ (x, 0)) = 0 := by
  have hπ := Real.pi_pos
  let G : ℝ × ℝ → V4 := fun q => Om (Ψ (q.1 * Hs (Real.cos q.2), q.1 * Hs (Real.sin q.2)))
  have mem : ∀ p ∈ Icc (0 : ℝ) 1, ∀ t, (p * Hs (Real.cos t), p * Hs (Real.sin t)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun p hp t => by
    have a := Hs_mem (Real.cos t); have b := Hs_mem (Real.sin t)
    exact ⟨⟨mul_nonneg hp.1 a.1, mul_le_one₀ hp.2 a.1 a.2⟩, ⟨mul_nonneg hp.1 b.1, mul_le_one₀ hp.2 b.1 b.2⟩⟩
  have smG : ∀ p ∈ Icc (0 : ℝ) 1, ∀ t, ContDiffAt ℝ 2 G (p, t) := fun p hp t => by
    have i : ContDiff ℝ 2 fun q : ℝ × ℝ => (q.1 * Hs (Real.cos q.2), q.1 * Hs (Real.sin q.2)) :=
      (contDiff_fst.mul (Hs_smooth.comp (Real.contDiff_cos.comp contDiff_snd))).prodMk (contDiff_fst.mul (Hs_smooth.comp (Real.contDiff_sin.comp contDiff_snd)))
    have k := hΨ _ (mem p hp t)
    exact ContDiffAt.comp (p, t) (g := Om) (Om_smooth k.2) (ContDiffAt.comp (p, t) (g := Ψ) k.1 i.contDiffAt)
  have L : ∀ p : Icc (0 : ℝ) 1, Loop fun t => G (p, t) := fun p =>
    { smooth := contDiff_iff_contDiffAt.2 fun t => (ContDiffAt.comp t (g := G) (smG p p.2 t) (contDiff_const.prodMk contDiff_id).contDiffAt).of_le (by norm_num)
      closed := fun t => by simp only [G, Real.cos_add_two_pi, Real.sin_add_two_pi]
      unit := fun t => Om_unit (hΨ _ (mem p p.2 t)).2 }
  have off : ∀ (p : Icc (0 : ℝ) 1) t u, G (p, t) ≠ knot u := fun p t u => Om_off (hΨ _ (mem p p.2 t)).2 u
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨c1, c2⟩ := slice_cont smG
  have k := I_const (P := Icc (0 : ℝ) 1) (X := fun p t => G (p, t)) (Y := fun _ => knot) L (fun _ => knot_loop) c1 c2 (knot_loop.smooth.continuous.comp continuous_snd) ((knot_loop.smooth.continuous_deriv le_rfl).comp continuous_snd) off ⟨1, by simp⟩ ⟨0, by simp⟩
  have z : I (fun t => G (((⟨0, by simp⟩ : Icc (0 : ℝ) 1) : ℝ), t)) knot = 0 := by
    have : (fun t => G (((⟨0, by simp⟩ : Icc (0 : ℝ) 1) : ℝ), t)) = fun _ => Om (Ψ (0, 0)) := funext fun t => by simp [G]
    rw [this]; exact I_still _ _
  rw [z] at k
  set x : ℝ → V4 := fun t => Om (Ψ (Hs (Real.cos t), Hs (Real.sin t))) with hx
  have xe : (fun t => G (((⟨1, by simp⟩ : Icc (0 : ℝ) 1) : ℝ), t)) = x := funext fun t => by simp [G, hx]
  rw [xe] at k
  have Lx : Loop x := by rw [← xe]; exact L ⟨1, by simp⟩
  have dx : ∀ t u, x t ≠ knot u := fun t u => by have := off ⟨1, by simp⟩ t u; rwa [show G (((⟨1, by simp⟩ : Icc (0 : ℝ) 1) : ℝ), t) = x t from congrFun xe t] at this
  -- the four edges
  have tot : ∫ t in (0 : ℝ)..2 * Real.pi, om (x t) (deriv x t) = 0 := by rw [← I_om, k, mul_zero]
  have per : Function.Periodic (fun t => om (x t) (deriv x t)) (2 * Real.pi) := fun t => by
    have : deriv x (t + 2 * Real.pi) = deriv x t := by rw [← deriv_comp_add_const x (2 * Real.pi) t]; congr 1; exact funext Lx.closed
    simp only [Lx.closed, this]
  have sh := per.intervalIntegral_add_eq 0 (-(Real.pi / 4))
  rw [zero_add, tot, show -(Real.pi / 4) + 2 * Real.pi = 7 * (Real.pi / 4) by ring] at sh
  have ii := om_int Lx dx
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii _ (Real.pi / 4)) (ii _ _), ← intervalIntegral.integral_add_adjacent_intervals (ii (Real.pi / 4) (3 * (Real.pi / 4))) (ii _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (ii (3 * (Real.pi / 4)) (5 * (Real.pi / 4))) (ii _ _)] at sh
  -- on an edge the curve is a side of the square
  have side : ∀ {a b : ℝ} {y : ℝ → V4}, a ≤ b → (∀ t ∈ Icc a b, x =ᶠ[𝓝 t] y) → ∫ t in a..b, om (x t) (deriv x t) = ∫ t in a..b, om (y t) (deriv y t) := fun {a b y} hab h =>
    intervalIntegral.integral_congr fun t ht => by rw [uIcc_of_le hab] at ht; simp only [(h t ht).eq_of_nhds, (h t ht).deriv_eq]
  have back : ∀ {y : ℝ → V4} (c a b : ℝ), ∫ t in a..b, om (y (c - t)) (deriv (fun t => y (c - t)) t) = -∫ s in (c - b)..(c - a), om (y s) (deriv y s) := fun {y} c a b => by
    have e : ∀ t, deriv (fun t => y (c - t)) t = -deriv y (c - t) := fun t => deriv_comp_const_sub y c t
    simp only [e, om_neg, intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_comp_sub_left (fun s => om (y s) (deriv y s)) c]
  have cc := Real.continuous_cos
  have cs := Real.continuous_sin
  have h12 := half_lt
  have cosb : ∀ {t : ℝ}, -(Real.pi / 4) ≤ t → t ≤ Real.pi / 4 → √2 / 2 ≤ Real.cos t := fun {t} h1 h2 => by
    rw [← Real.cos_pi_div_four, ← Real.cos_abs t]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith) (abs_le.2 ⟨h1, h2⟩)
  have e1 : ∫ t in (-(Real.pi / 4))..Real.pi / 4, om (x t) (deriv x t) = Jp fun y => Ψ (1, y) := by
    refine side (by linarith) fun t ht => ?_
    have := cosb ht.1 ht.2
    filter_upwards [cc.continuousAt.eventually (lt_mem_nhds (show 1 / 2 < Real.cos t by linarith))] with s hs
    simp only [hx, Hs_one hs.le]; rfl
  have e2 : ∫ t in (Real.pi / 4)..3 * (Real.pi / 4), om (x t) (deriv x t) = -Jp fun x => Ψ (x, 1) := by
    rw [side (y := fun t => Om (Ψ (Pf (Real.pi / 2 - t), 1))) (by linarith) fun t ht => ?_, back (y := fun s => Om (Ψ (Pf s, 1))), Jp]
    · congr 2 <;> ring
    · have : √2 / 2 ≤ Real.sin t := by rw [← Real.cos_pi_div_two_sub]; exact cosb (by linarith [ht.2]) (by linarith [ht.1])
      filter_upwards [cs.continuousAt.eventually (lt_mem_nhds (show 1 / 2 < Real.sin t by linarith))] with s hs
      simp only [hx, Hs_one hs.le, Pf, Real.sin_pi_div_two_sub]
  have e3 : ∫ t in (3 * (Real.pi / 4))..5 * (Real.pi / 4), om (x t) (deriv x t) = -Jp fun y => Ψ (0, y) := by
    rw [side (y := fun t => Om (Ψ (0, Pf (Real.pi - t)))) (by linarith) fun t ht => ?_, back (y := fun s => Om (Ψ (0, Pf s))), Jp]
    · congr 2 <;> ring
    · have : √2 / 2 ≤ -Real.cos t := by rw [← Real.cos_sub_pi]; exact cosb (by linarith [ht.1]) (by linarith [ht.2])
      filter_upwards [cc.continuousAt.eventually (gt_mem_nhds (show Real.cos t < -(1 / 2) by linarith))] with s hs
      simp only [hx, Hs_zero hs.le, Pf, Real.sin_pi_sub]
  have e4 : ∫ t in (5 * (Real.pi / 4))..7 * (Real.pi / 4), om (x t) (deriv x t) = Jp fun x => Ψ (x, 0) := by
    have sc : ∀ t, Real.sin (t - 3 * (Real.pi / 2)) = Real.cos t := fun t => by
      rw [show t - 3 * (Real.pi / 2) = t + Real.pi / 2 - 2 * Real.pi by ring, Real.sin_sub_two_pi, Real.sin_add_pi_div_two]
    rw [side (y := fun t => Om (Ψ (Pf (t - 3 * (Real.pi / 2)), 0))) (by linarith) fun t ht => ?_, Jp]
    · have e : ∀ t, deriv (fun t => Om (Ψ (Pf (t - 3 * (Real.pi / 2)), 0))) t = deriv (fun s => Om (Ψ (Pf s, 0))) (t - 3 * (Real.pi / 2)) := fun t => deriv_comp_sub_const (fun s => Om (Ψ (Pf s, 0))) (3 * (Real.pi / 2)) t
      simp only [e]
      rw [intervalIntegral.integral_comp_sub_right (fun s => om (Om (Ψ (Pf s, 0))) (deriv (fun s => Om (Ψ (Pf s, 0))) s)) (3 * (Real.pi / 2))]
      congr 1 <;> ring
    · have : √2 / 2 ≤ -Real.sin t := by
        have k : -Real.sin t = Real.cos (t - 3 * (Real.pi / 2)) := by rw [show t - 3 * (Real.pi / 2) = t + Real.pi / 2 - 2 * Real.pi by ring, Real.cos_sub_two_pi, Real.cos_add_pi_div_two]
        rw [k]; exact cosb (by linarith [ht.1]) (by linarith [ht.2])
      filter_upwards [cs.continuousAt.eventually (gt_mem_nhds (show Real.sin t < -(1 / 2) by linarith))] with s hs
      simp only [hx, Hs_zero hs.le, Pf, sc]
  rw [e1, e2, e3, e4] at sh
  linarith

/-! ## 2. From one basis to another -/

/-- The straight path from `a` to `b`. -/
def seg (a b : ℂ × ℂ) (x : ℝ) : ℂ × ℂ := a + x • (b - a)

theorem seg_mem {a b : ℂ × ℂ} (ha : a ∈ Bas) (hb : b ∈ Bas) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : seg a b x ∈ Bas := Bas_convex.add_smul_sub_mem ha hb hx

/-- The integral along the straight path. -/
def F (a b : ℂ × ℂ) : ℝ := Jp (seg a b)

/-- **From `a` to `b` to `c` is from `a` to `c`.** -/
theorem F_add {a b c : ℂ × ℂ} (ha : a ∈ Bas) (hb : b ∈ Bas) (hc : c ∈ Bas) : F a b + F b c = F a c := by
  have k := square (Ψ := fun q => a + q.1 • ((b - a) + q.2 • (c - b))) fun q hq => ⟨ContDiff.contDiffAt (by fun_prop), by
    have m : seg b c q.2 ∈ Bas := seg_mem hb hc hq.2
    have := seg_mem ha m hq.1
    convert this using 1; simp only [seg]; module⟩
  have e1 : (fun y : ℝ => a + (1 : ℝ) • ((b - a) + y • (c - b))) = seg b c := funext fun y => by simp only [seg]; module
  have e2 : (fun x : ℝ => a + x • ((b - a) + (1 : ℝ) • (c - b))) = seg a c := funext fun x => by simp only [seg]; module
  have e3 : (fun y : ℝ => a + (0 : ℝ) • ((b - a) + y • (c - b))) = fun _ => a := funext fun y => by module
  have e4 : (fun x : ℝ => a + x • ((b - a) + (0 : ℝ) • (c - b))) = seg a b := funext fun x => by simp only [seg]; module
  simp only at k
  rw [e1, e2, e3, e4, Jp_const] at k
  simp only [F]; linarith

theorem F_self (a : ℂ × ℂ) : F a a = 0 := by
  have : seg a a = fun _ => a := funext fun x => by simp [seg]
  rw [F, this, Jp_const]

theorem F_neg {a b : ℂ × ℂ} (ha : a ∈ Bas) (hb : b ∈ Bas) : F b a = -F a b := by
  have := F_add ha hb ha; rw [F_self] at this; linarith

/-- **Every path from `a` to `b` has the same integral.** -/
theorem F_path {c : ℝ → ℂ × ℂ} (hc : ∀ x ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 c x ∧ c x ∈ Bas) : Jp c = F (c 0) (c 1) := by
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have k := square (Ψ := fun q => c q.1 + q.2 • (seg (c 0) (c 1) q.1 - c q.1)) fun q hq => by
    have h1 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => c q.1) q := ContDiffAt.comp q (g := c) (hc q.1 hq.1).1 contDiffAt_fst
    have h2 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => seg (c 0) (c 1) q.1) q := ContDiff.contDiffAt (by unfold seg; fun_prop)
    exact ⟨h1.add (contDiffAt_snd.smul (h2.sub h1)), Bas_convex.add_smul_sub_mem (hc q.1 hq.1).2 (seg_mem (hc 0 z0).2 (hc 1 z1).2 hq.1) hq.2⟩
  have e1 : (fun y : ℝ => c 1 + y • (seg (c 0) (c 1) 1 - c 1)) = fun _ => c 1 := funext fun y => by simp [seg]
  have e2 : (fun x : ℝ => c x + (1 : ℝ) • (seg (c 0) (c 1) x - c x)) = seg (c 0) (c 1) := funext fun x => by simp
  have e3 : (fun y : ℝ => c 0 + y • (seg (c 0) (c 1) 0 - c 0)) = fun _ => c 0 := funext fun y => by simp [seg]
  have e4 : (fun x : ℝ => c x + (0 : ℝ) • (seg (c 0) (c 1) x - c x)) = c := funext fun x => by simp
  simp only at k
  rw [e1, e2, e3, e4, Jp_const, Jp_const] at k
  rw [F]; linarith

theorem Pf_mem (s : ℝ) : Pf s ∈ Icc (0 : ℝ) 1 := Hs_mem _

/-- **A change of basis of all lattices does not matter.** -/
theorem F_deck {A : ℂ × ℂ → ℂ × ℂ} (hA : ∀ b ∈ Bas, ContDiffAt ℝ 2 A b ∧ A b ∈ Bas ∧ Om (A b) = Om b) {a b : ℂ × ℂ} (ha : a ∈ Bas) (hb : b ∈ Bas) : F (A a) (A b) = F a b := by
  have k := F_path (c := fun x => A (seg a b x)) fun x hx => by
    have m := seg_mem ha hb hx
    exact ⟨ContDiffAt.comp x (g := A) (hA _ m).1 (ContDiff.contDiffAt (by unfold seg; fun_prop)), (hA _ m).2.1⟩
  have e0 : seg a b 0 = a := by simp [seg]
  have e1 : seg a b 1 = b := by simp [seg]
  rw [e0, e1] at k
  rw [← k, F, Jp, Jp]
  have : (fun s => Om (A (seg a b (Pf s)))) = fun s => Om (seg a b (Pf s)) := funext fun s => (hA _ (seg_mem ha hb (Pf_mem s))).2.2
  simp only [this, (hA _ (seg_mem ha hb (Pf_mem _))).2.2]

theorem F_T {a b : ℂ × ℂ} (ha : a ∈ Bas) (hb : b ∈ Bas) : F (sT a) (sT b) = F a b := F_deck (fun b h => ⟨sT_smooth b, sT_mem h, Om_T b⟩) ha hb
theorem F_S {a b : ℂ × ℂ} (ha : a ∈ Bas) (hb : b ∈ Bas) : F (sS a) (sS b) = F a b := F_deck (fun _ h => ⟨sS_smooth h, sS_mem h, Om_S h⟩) ha hb

/-! ## 3. A closed path of lattices -/

theorem Pf_ends : Pf (-(Real.pi / 4)) = 0 ∧ Pf (Real.pi / 4) = 1 := by
  have := half_lt
  exact ⟨Hs_zero (by rw [Real.sin_neg, Real.sin_pi_div_four]; linarith), Hs_one (by rw [Real.sin_pi_div_four]; linarith)⟩

theorem Pf_mono : MonotoneOn Pf (Icc (-(Real.pi / 4)) (Real.pi / 4)) := fun a ha b hb h => by
  have := Real.pi_pos
  have k : Real.sin a ≤ Real.sin b := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ha.1]) (by linarith [hb.2]) h
  exact Real.smoothTransition.monotone (by linarith)

/-- **A closed path of lattices**: if the basis at `t + 2π` is another basis of the lattice at `t`, Gauss's integral with the trefoil is the integral from the first basis to the last. -/
theorem I_path {β : ℝ → ℂ × ℂ} (hβ : ∀ t, ContDiffAt ℝ 2 β t ∧ β t ∈ Bas) (cl : ∀ t, Om (β (t + 2 * Real.pi)) = Om (β t)) : Loop (fun t => Om (β t)) ∧ 4 * Real.pi * I (fun t => Om (β t)) knot = F (β 0) (β (2 * Real.pi)) := by
  have hπ := Real.pi_pos
  have sm : ∀ t, ContDiffAt ℝ 2 (fun t => Om (β t)) t := fun t => ContDiffAt.comp t (g := Om) (Om_smooth (hβ t).2) (hβ t).1
  have L : Loop fun t => Om (β t) := ⟨contDiff_iff_contDiffAt.2 fun t => (sm t).of_le (by norm_num), cl, fun t => Om_unit (hβ t).2⟩
  refine ⟨L, ?_⟩
  set x : ℝ → V4 := fun t => Om (β t) with hx
  have k := F_path (c := fun s => β (2 * Real.pi * s)) fun s _ => ⟨ContDiffAt.comp s (g := β) (hβ _).1 (ContDiff.contDiffAt (by fun_prop)), (hβ _).2⟩
  simp only [mul_zero, mul_one] at k
  rw [I_om, ← k, Jp]
  set f : ℝ → ℝ := fun s => 2 * Real.pi * Pf s with hf
  have df : ∀ s, HasDerivAt f (deriv f s) s := fun s => ((contDiff_const.mul Pf_smooth).differentiable (by norm_num) s).hasDerivAt
  have e : ∀ s, om (Om (β (2 * Real.pi * Pf s))) (deriv (fun s => Om (β (2 * Real.pi * Pf s))) s) = deriv f s • om (x (f s)) (deriv x (f s)) := fun s => by
    have : HasDerivAt (fun s => Om (β (2 * Real.pi * Pf s))) (deriv f s • deriv x (f s)) s := HasDerivAt.scomp s (g₁ := x) (L.has (f s)) (df s)
    rw [this.deriv, om_smul, smul_eq_mul]
  simp only [e]
  have h4 : -(Real.pi / 4) ≤ Real.pi / 4 := by linarith
  have mono : MonotoneOn f (Icc (-(Real.pi / 4)) (Real.pi / 4)) := fun a ha b hb h => mul_le_mul_of_nonneg_left (Pf_mono ha hb h) (by positivity)
  have im : f '' Icc (-(Real.pi / 4)) (Real.pi / 4) = Icc 0 (2 * Real.pi) := by
    have c : ContinuousOn f (Icc (-(Real.pi / 4)) (Real.pi / 4)) := (continuous_const.mul Pf_smooth.continuous).continuousOn
    have f0 : f (-(Real.pi / 4)) = 0 := by simp only [hf, Pf_ends.1, mul_zero]
    have f1 : f (Real.pi / 4) = 2 * Real.pi := by simp only [hf, Pf_ends.2, mul_one]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, _, rfl⟩
      have := Pf_mem s
      exact ⟨mul_nonneg (by positivity) this.1, mul_le_of_le_one_right (by positivity) this.2⟩
    · have := intermediate_value_Icc h4 c
      rwa [f0, f1] at this
  have cv := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Icc (fun s _ => (df s).hasDerivWithinAt) mono fun t => om (x t) (deriv x t)
  rw [im] at cv
  rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le h4, ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, cv]

end RH.GhysLink
