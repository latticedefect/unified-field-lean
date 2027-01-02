import Vendor.Whole.Jan01.ShrinkingPair.OneLaw

/-!
# The electron's wave near a charged hole: less comes back than was sent, by one exact number

Tom, 2027-01-02: "Yes, go", to the electron at the charged hole, which has spin. Near the edge of a hole with as much charge as mass the electron's wave has two parts,

`a' = −i(1 − L/x) a − (ν/x) b`,  `b' = i(1 − L/x) b − (ν̄/x) a`,

with `x` large at the edge and small far out, `L` the charge of the electron times the hole's mass, and `ν = k ± imM`, `k = 1, 2, 3, …` how it turns (`ElectronHole.lean` has this from Dirac's equation). `a` falls into the edge and `b` comes out of it. `u² = L² − |ν|²`.

* `Two.kept`: what falls less what comes out is the same everywhere. `two_split`: far out it is what goes in less what comes back, the waves `x^(iu)` and `x^(−iu)`.
* **`falls_far`**: a wave that only falls in at the edge has, far out, two sizes that are known: `(e^(2πL) − e^(−2πu))/D` in and `(e^(2πL) − e^(2πu))/D` back, `D = e^(2πu) − e^(−2πu)`, for one that falls. Every such wave, exactly.
* **`comes_back_less`**: so `1 − N` of it comes back, **`N = (e^(2πu) − e^(−2πu))/(e^(2πL) − e^(−2πu))`** (`numberE`), and `0 < N < 1`. `falling_exist`: there are such waves.
* `spin_law`, **`spin_number`**: it is the one law of `OneLaw.lean`, with the powers `±iu` and `l = −L`.

**How it is proved.** As in `HalfTurn.lean` and `ThroatWave.lean`: one solution for a complex distance, an integral, followed half-way round. At the two ends of the half-turn it is the wave for `L` and the wave for `−L`, each simple at the edge, where what flows is known.

**What it teaches.** Without spin the number is `(e^(2πu) − e^(−2πu))/(e^(2πL) + e^(−2πu))` and `1 + N` comes back. With spin one sign is turned, in `N` and in what comes back. The sign in `N` comes from the powers: they are `1/2 ± iu` without spin and `±iu` with it, and a full turn of `x^(1/2)` is `−1`.

**Triviality check.** Chen, Sun and Tang, 2015 (arXiv:1510.00141), by Whittaker's functions. New in the tree.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.SpinWave

open Complex MeasureTheory Set Filter Topology Matrix RH.ShrinkingPair.HalfTurn RH.ShrinkingPair.ThroatWave RH.ShrinkingPair.OneLaw
open RH.GravityLaw.Bogoliubov (integrableOn_rpow_exp gammaLaplace)

local macro "fsr" : tactic => `(tactic| first | (field_simp; done) | (field_simp; ring))

/-! ## 1. The two parts -/

/-- **The electron's wave near the edge.** `a` falls in, `b` comes out. -/
structure Two (L : ℝ) (ν : ℂ) (a b : ℝ → ℂ) : Prop where
  fall : ∀ x, 0 < x → HasDerivAt a (-I * ((1 - L / x : ℝ) : ℂ) * a x - ν / x * b x) x
  rise : ∀ x, 0 < x → HasDerivAt b (I * ((1 - L / x : ℝ) : ℂ) * b x - star ν / x * a x) x

/-- How much of the far wave `x^(iv)` is in it, for `v = u` and for `v = −u`. -/
def goes (L u : ℝ) (ν : ℂ) (v : ℝ) (a b : ℝ → ℂ) (x : ℝ) : ℝ := ‖I * ((L + v : ℝ) : ℂ) * a x - ν * b x‖ ^ 2 / (2 * u * (L + v))

section law
variable {L u : ℝ} {ν : ℂ} {a b c d : ℝ → ℂ}

/-- **What falls less what comes out is the same everywhere.** -/
theorem Two.kept (h : Two L ν a b) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : ‖a x‖ ^ 2 - ‖b x‖ ^ 2 = ‖a y‖ ^ 2 - ‖b y‖ ^ 2 := by
  have key : star (a x) * a x - star (b x) * b x = star (a y) * a y - star (b y) * b y := const_pos (f := fun x => star (a x) * a x - star (b x) * b x) (fun x hx => by
    refine (((h.fall x hx).star.mul (h.fall x hx)).sub ((h.rise x hx).star.mul (h.rise x hx))).congr_deriv ?_
    simp only [star_def, map_sub, map_mul, map_neg, map_div₀, conj_ofReal, conj_I, conj_conj]
    ring) hx hy
  rw [star_self, star_self, star_self, star_self, ← ofReal_sub, ← ofReal_sub] at key
  exact ofReal_injective key

/-- Two waves keep their determinant. -/
theorem Two.cross (h : Two L ν a b) (h' : Two L ν c d) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : a x * d x - b x * c x = a y * d y - b y * c y := by
  refine const_pos (f := fun x => a x * d x - b x * c x) (fun x hx => ?_) hx hy
  refine (((h.fall x hx).mul (h'.rise x hx)).sub ((h.rise x hx).mul (h'.fall x hx))).congr_deriv ?_
  ring

/-- Turned over, what falls comes out. -/
theorem Two.mirror (h : Two L ν a b) : Two L ν (fun x => star (b x)) fun x => star (a x) := by
  constructor
  · intro x hx
    refine (h.rise x hx).star.congr_deriv ?_
    simp only [star_def, map_sub, map_mul, map_div₀, conj_ofReal, conj_I, conj_conj]
  · intro x hx
    refine (h.fall x hx).star.congr_deriv ?_
    simp only [star_def, map_sub, map_mul, map_neg, map_div₀, conj_ofReal, conj_I, neg_neg]

theorem size_part (ν z w : ℂ) (r : ℝ) : ‖I * (r : ℂ) * z - ν * w‖ ^ 2 = r ^ 2 * ‖z‖ ^ 2 + ‖ν‖ ^ 2 * ‖w‖ ^ 2 - 2 * r * (I * z * star (ν * w)).re := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, star_def, conj_re, conj_im]
  ring

theorem in_out (hu : 0 < u) (huL : u < L) (hν : ‖ν‖ ^ 2 = L ^ 2 - u ^ 2) (z w : ℂ) :
    ‖z‖ ^ 2 - ‖w‖ ^ 2 = ‖I * ((L + u : ℝ) : ℂ) * z - ν * w‖ ^ 2 / (2 * u * (L + u)) - ‖I * ((L + -u : ℝ) : ℂ) * z - ν * w‖ ^ 2 / (2 * u * (L + -u)) := by
  have h1 : L + u ≠ 0 := by linarith
  have h2 : L + -u ≠ 0 := by linarith
  have h3 := hu.ne'
  rw [size_part, size_part, hν, show L ^ 2 - u ^ 2 = (L + u) * (L + -u) by ring]
  generalize (I * z * star (ν * w)).re = X
  have e1 : ((L + u) ^ 2 * ‖z‖ ^ 2 + (L + u) * (L + -u) * ‖w‖ ^ 2 - 2 * (L + u) * X) / (2 * u * (L + u)) = ((L + u) * ‖z‖ ^ 2 + (L + -u) * ‖w‖ ^ 2 - 2 * X) / (2 * u) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]; ring
  have e2 : ((L + -u) ^ 2 * ‖z‖ ^ 2 + (L + u) * (L + -u) * ‖w‖ ^ 2 - 2 * (L + -u) * X) / (2 * u * (L + -u)) = ((L + -u) * ‖z‖ ^ 2 + (L + u) * ‖w‖ ^ 2 - 2 * X) / (2 * u) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]; ring
  rw [e1, e2, ← sub_div, eq_div_iff (by positivity)]
  ring

/-- **Far out it is what goes in less what comes back.** -/
theorem two_split (hu : 0 < u) (huL : u < L) (hν : ‖ν‖ ^ 2 = L ^ 2 - u ^ 2) (x : ℝ) : ‖a x‖ ^ 2 - ‖b x‖ ^ 2 = goes L u ν u a b x - goes L u ν (-u) a b x := in_out hu huL hν _ _

end law

/-! ## 2. Integrals, near and far -/

/-- How large the integral is, for every `a`. -/
theorem J_le' {a c ζ : ℂ} {σ κ τ : ℝ} (ha : a.re = σ) (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hτ2 : τ < σ) (hc : c.re = -κ - τ) (h : 0 ≤ ζ.re) (h0 : ζ ≠ 0) :
    ‖J a c ζ‖ ≤ Real.exp (Real.pi * |c.im|) * (∫ s in Ioi (0 : ℝ), s ^ ((σ - τ) - 1) * Real.exp (-(1 * s))) * ‖ζ‖ ^ (-κ) := by
  have n0 : 0 < ‖ζ‖ := norm_pos_iff.2 h0
  have i0 := (integrableOn_rpow_exp (s := (σ - τ) - 1) (by linarith) one_pos).const_mul (Real.exp (Real.pi * |c.im|) * ‖ζ‖ ^ (-κ))
  have e : Real.exp (Real.pi * |c.im|) * (∫ s in Ioi (0 : ℝ), s ^ ((σ - τ) - 1) * Real.exp (-(1 * s))) * ‖ζ‖ ^ (-κ) = ∫ s in Ioi (0 : ℝ), Real.exp (Real.pi * |c.im|) * ‖ζ‖ ^ (-κ) * (s ^ ((σ - τ) - 1) * Real.exp (-(1 * s))) := by
    rw [integral_const_mul]; ring
  rw [e]
  refine norm_integral_le_of_norm_le i0 ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
  have hs' : (0 : ℝ) < s := hs
  obtain ⟨g1, g2⟩ := norm_add_ge h hs'.le
  have n1 : 0 < ‖ζ + s‖ := n0.trans_le g1
  have b1 := pow_le (z := ζ + s) (c := c) (norm_pos_iff.1 n1)
  have b2 : ‖ζ + s‖ ^ c.re ≤ ‖ζ‖ ^ (-κ) * s ^ (-τ) := by
    rw [hc, sub_eq_add_neg, Real.rpow_add n1]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos n0 g1 (by linarith)) (Real.rpow_le_rpow_of_nonpos hs' g2 (by linarith)) (Real.rpow_nonneg n1.le _) (Real.rpow_nonneg n0.le _)
  rw [J_norm a c ζ hs', ha]
  have e2 : s ^ ((σ - τ) - 1) = s ^ (σ - 1) * s ^ (-τ) := by rw [← Real.rpow_add hs']; congr 1; ring
  rw [e2]
  have b3 := b1.trans (mul_le_mul_of_nonneg_right b2 (Real.exp_pos _).le)
  calc s ^ (σ - 1) * Real.exp (-(1 * s)) * ‖(ζ + s) ^ c‖ ≤ s ^ (σ - 1) * Real.exp (-(1 * s)) * (‖ζ‖ ^ (-κ) * s ^ (-τ) * Real.exp (Real.pi * |c.im|)) := mul_le_mul_of_nonneg_left b3 (by positivity)
    _ = _ := by ring

/-- **How the integral goes at the edge**: as `ζ^c Γ(a)`, on both rays. -/
theorem J_far {A C : ℂ} (hA : 0 < A.re) (hC : C.re ≤ 0) {σ : ℝ} (hσ : σ ^ 2 = 1) : Tendsto (fun x => (ray σ x) ^ (-C) * J A C (ray σ x)) atTop (𝓝 (Gamma A)) := by
  have hG : Gamma A = ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (A - 1) * (cexp (-(s : ℂ)) * 1) := by
    have h1 := gammaLaplace (c := 1) hA (by rw [one_re]; norm_num)
    rw [one_cpow, one_mul] at h1
    rw [← h1]
    exact integral_congr_ae (Eventually.of_forall fun s => by simp only [one_mul, mul_one])
  have key : Tendsto (fun x => ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (A - 1) * (cexp (-(s : ℂ)) * (1 + s / ray σ x) ^ C)) atTop (𝓝 (Gamma A)) := by
    rw [hG]
    refine tendsto_integral_filter_of_dominated_convergence (fun s : ℝ => s ^ (A.re - 1) * Real.exp (-(1 * s)) * (1 ^ C.re * Real.exp (Real.pi * |C.im|))) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun x => Measurable.aestronglyMeasurable (by fun_prop)
    · filter_upwards [eventually_gt_atTop 0] with x hx
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs
      have hs' : (0 : ℝ) < s := hs
      obtain ⟨_, r1⟩ := split_power (ray_re σ x).ge (ray_ne hσ hx) hs'.le C
      have n1 : (1 : ℝ) ≤ ‖1 + (s : ℂ) / ray σ x‖ := r1.trans ((le_abs_self _).trans (abs_re_le_norm _))
      rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hs', Complex.norm_exp, sub_re, one_re, neg_re, ofReal_re, one_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (pow_le_of one_pos n1 hC) (by positivity)
    · exact (integrableOn_rpow_exp (by linarith) one_pos).mul_const _
    · refine Eventually.of_forall fun s => ?_
      have h1 : Tendsto (fun x : ℝ => (1 : ℂ) + s / ray σ x) atTop (𝓝 1) := by
        have h2 : Tendsto (fun x : ℝ => (s : ℂ) / ray σ x) atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
          have h3 : Tendsto (fun x : ℝ => |s| / (2 * x)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
          refine h3.congr' ?_
          filter_upwards [eventually_gt_atTop 0] with x hx
          rw [norm_div, ray_norm hσ hx, norm_real, Real.norm_eq_abs]
        simpa using h2.const_add 1
      have h4 : Tendsto (fun x : ℝ => (1 + (s : ℂ) / ray σ x) ^ C) atTop (𝓝 1) := by
        have := h1.cpow (tendsto_const_nhds (x := C)) (Or.inl (by rw [one_re]; norm_num))
        rwa [one_cpow] at this
      exact (h4.const_mul _).const_mul _
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hz := ray_ne hσ hx
  rw [HalfTurn.J, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  show (s : ℂ) ^ (A - 1) * (cexp (-(s : ℂ)) * (1 + s / ray σ x) ^ C) = (ray σ x) ^ (-C) * ((s : ℂ) ^ (A - 1) * (cexp (-(s : ℂ)) * (ray σ x + s) ^ C))
  rw [(split_power (ray_re σ x).ge hz (le_of_lt hs) C).1]
  have e : (ray σ x) ^ (-C) * (ray σ x) ^ C = 1 := by rw [← cpow_add _ _ hz, neg_add_cancel, cpow_zero]
  linear_combination (-((s : ℂ) ^ (A - 1) * (cexp (-(s : ℂ)) * (1 + s / ray σ x) ^ C))) * e

/-- **Half-way round, near the far end, nothing changes**, for anything that grows slowly there and whose slope does. -/
theorem arc_any {Q Q1 : ℂ → ℂ} {C : ℝ} (C0 : 0 ≤ C) (hQ : ∀ ζ : ℂ, 0 ≤ ζ.re → ζ ≠ 0 → HasDerivAt Q (Q1 ζ) ζ)
    (hC : ∀ ζ : ℂ, 0 ≤ ζ.re → ζ ≠ 0 → ‖ζ‖ ≤ 1 → ‖Q ζ‖ ≤ C * ‖ζ‖ ^ (-(1 / 4) : ℝ) ∧ ‖Q1 ζ‖ ≤ C * ‖ζ‖ ^ (-(1 / 4) : ℝ)) :
    Tendsto (fun r : ℝ => ‖Q (r * I)‖ ^ 2 - ‖Q (-(r * I))‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have bd : ∀ r : ℝ, 0 < r → r ≤ 1 → |‖Q (r * I)‖ ^ 2 - ‖Q (-(r * I))‖ ^ 2| ≤ 2 * Real.pi * C ^ 2 * r ^ (1 / 2 : ℝ) := fun r hr hr1 => by
    set g : ℝ → ℂ := fun θ => r * cexp (θ * I) with hg
    have gn : ∀ θ, ‖g θ‖ = r := fun θ => by rw [hg]; show ‖(r : ℂ) * cexp (θ * I)‖ = r; rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg hr.le]
    have gz : ∀ θ, g θ ≠ 0 := fun θ => norm_pos_iff.1 (by rw [gn]; exact hr)
    have gr : ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), 0 ≤ (g θ).re := fun θ hθ => by
      show 0 ≤ ((r : ℂ) * cexp (θ * I)).re
      rw [re_ofReal_mul, exp_ofReal_mul_I_re]
      exact mul_nonneg hr.le (Real.cos_nonneg_of_mem_Icc hθ)
    have gd : ∀ θ, HasDerivAt g (g θ * I) θ := fun θ => by
      have h2 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 θ := (hasDerivAt_id θ).ofReal_comp
      exact ((h2.mul_const I).cexp.const_mul (r : ℂ)).congr_deriv (by show _ = (r : ℂ) * cexp (θ * I) * I; ring)
    have hd : ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), HasDerivWithinAt (fun θ => Q (g θ)) (Q1 (g θ) * (g θ * I)) (Icc (-(Real.pi / 2)) (Real.pi / 2)) θ := fun θ hθ =>
      ((hQ _ (gr θ hθ) (gz θ)).comp θ (gd θ)).hasDerivWithinAt
    have hb : ∀ θ ∈ Ico (-(Real.pi / 2)) (Real.pi / 2), ‖Q1 (g θ) * (g θ * I)‖ ≤ C * r ^ (-(1 / 4) : ℝ) * r := fun θ hθ => by
      have h1 := (hC (g θ) (gr θ ⟨hθ.1, hθ.2.le⟩) (gz θ) (by rw [gn]; exact hr1)).2
      rw [gn] at h1
      rw [norm_mul, norm_mul (g θ), norm_I, mul_one, gn]
      exact mul_le_mul_of_nonneg_right h1 hr.le
    have pi0 := Real.pi_pos
    have key := norm_image_sub_le_of_norm_deriv_le_segment' hd hb (Real.pi / 2) ⟨by linarith, le_rfl⟩
    have ge1 : g (Real.pi / 2) = r * I := by show (r : ℂ) * cexp (((Real.pi / 2 : ℝ) : ℂ) * I) = r * I; rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; push_cast; ring
    have ge2 : g (-(Real.pi / 2)) = -(r * I) := by show (r : ℂ) * cexp (((-(Real.pi / 2) : ℝ) : ℂ) * I) = -(r * I); rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; push_cast; ring
    have s1 := (hC (g (Real.pi / 2)) (gr _ ⟨by linarith, le_rfl⟩) (gz _) (by rw [gn]; exact hr1)).1
    have s2 := (hC (g (-(Real.pi / 2))) (gr _ ⟨le_rfl, by linarith⟩) (gz _) (by rw [gn]; exact hr1)).1
    rw [gn, ge1] at s1
    rw [gn, ge2] at s2
    simp only [ge1, ge2] at key
    rw [show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring] at key
    have t1 : |‖Q (r * I)‖ - ‖Q (-(r * I))‖| ≤ C * r ^ (-(1 / 4) : ℝ) * r * Real.pi := (abs_norm_sub_norm_le _ _).trans key
    have t2 : |‖Q (r * I)‖ + ‖Q (-(r * I))‖| ≤ 2 * (C * r ^ (-(1 / 4) : ℝ)) := by rw [abs_of_nonneg (by positivity)]; linarith
    rw [show ‖Q (r * I)‖ ^ 2 - ‖Q (-(r * I))‖ ^ 2 = (‖Q (r * I)‖ - ‖Q (-(r * I))‖) * (‖Q (r * I)‖ + ‖Q (-(r * I))‖) by ring, abs_mul]
    refine (mul_le_mul t1 t2 (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    have e : r ^ (1 / 2 : ℝ) = r ^ (-(1 / 4) : ℝ) * r ^ (-(1 / 4) : ℝ) * r := by
      nth_rewrite 4 [← Real.rpow_one r]
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; norm_num
    rw [e]; ring
  have lim : Tendsto (fun r : ℝ => 2 * Real.pi * C ^ 2 * r ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => r ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 (0 ^ (1 / 2 : ℝ))) := (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at h1
    have h2 : Tendsto (fun r : ℝ => 2 * Real.pi * C ^ 2 * r ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 (2 * Real.pi * C ^ 2 * 0)) := (h1.mono_left nhdsWithin_le_nhds).const_mul _
    rwa [mul_zero] at h2
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with r hr
  rw [Real.norm_eq_abs]
  exact bd r hr.1 hr.2

/-! ## 3. One solution, for a complex distance -/

section wave
variable (L u : ℝ) (ν : ℂ)

def pa : ℂ := 1 + ((u - L : ℝ) : ℂ) * I

def pc : ℂ := -1 + ((u + L : ℝ) : ℂ) * I

theorem pa_re : (pa L u).re = 1 := by rw [pa, add_re, one_re, re_ofReal_mul, I_re, mul_zero, add_zero]

theorem pc_re : (pc L u).re = -1 := by rw [pc, add_re, neg_re, one_re, re_ofReal_mul, I_re, mul_zero, add_zero]

/-- The part that is small at the edge. -/
def B0 (ζ : ℂ) : ℂ := cexp (-ζ / 2) * (ζ ^ (-((u : ℂ) * I)) * J (pa L u) (pc L u) ζ)

/-- The part that is not. -/
def A0 (ζ : ℂ) : ℂ := (star ν)⁻¹ * (cexp (-ζ / 2) * (ζ ^ (-((u : ℂ) * I)) * ((ζ + ((u - L : ℝ) : ℂ) * I) * J (pa L u) (pc L u) ζ - pc L u * (ζ * J (pa L u) (pc L u - 1) ζ))))

variable {L u ν} {ζ : ℂ}

theorem signs : 0 < (pa L u).re ∧ (pc L u).re ≤ 0 ∧ (pc L u - 1).re ≤ 0 := by
  rw [sub_re, one_re, pa_re, pc_re]; norm_num

theorem power_deriv (c : ℂ) (h : 0 ≤ ζ.re) (h0 : ζ ≠ 0) : HasDerivAt (fun z : ℂ => z ^ c) (c * (ζ ^ c * ζ⁻¹)) ζ := by
  have := (hasDerivAt_id ζ).cpow_const (c := c) (slit h h0)
  refine this.congr_deriv ?_
  simp only [id, mul_one]
  rw [cpow_sub _ _ h0, cpow_one, div_eq_mul_inv]

theorem B0_deriv (hν : ν ≠ 0) (h : 0 ≤ ζ.re) (h0 : ζ ≠ 0) : HasDerivAt (B0 L u) ((1 / 2 - I * L / ζ) * B0 L u ζ - star ν / ζ * A0 L u ν ζ) ζ := by
  obtain ⟨g1, g2, g3⟩ := signs (L := L) (u := u)
  have d1 := power_deriv (-((u : ℂ) * I)) h h0
  have d2 := J_deriv g1 g2 h h0
  have d : HasDerivAt (B0 L u) (cexp (-ζ / 2) * (-1 / 2) * (ζ ^ (-((u : ℂ) * I)) * J (pa L u) (pc L u) ζ) + cexp (-ζ / 2) * (-((u : ℂ) * I) * (ζ ^ (-((u : ℂ) * I)) * ζ⁻¹) * J (pa L u) (pc L u) ζ + ζ ^ (-((u : ℂ) * I)) * (pc L u * J (pa L u) (pc L u - 1) ζ))) ζ := (exp_half ζ).mul (d1.mul d2)
  refine d.congr_deriv ?_
  have hz : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ h0
  have hn : star ν * (star ν)⁻¹ = 1 := mul_inv_cancel₀ (star_ne_zero.2 hν)
  rw [B0, A0, ofReal_sub]
  generalize J (pa L u) (pc L u) ζ = J0
  generalize J (pa L u) (pc L u - 1) ζ = J1
  generalize ζ ^ (-((u : ℂ) * I)) = Z
  generalize cexp (-ζ / 2) = E
  generalize (star ν)⁻¹ = n at *
  generalize star ν = m at *
  simp only [div_eq_mul_inv]
  generalize ζ⁻¹ = z at *
  generalize pc L u = C
  linear_combination (z * E * Z * ((ζ + ((u : ℂ) - L) * I) * J0 - C * (ζ * J1))) * hn + (E * Z * (J0 - C * J1)) * hz

theorem A0_deriv (hν : ν ≠ 0) (hμ : ν * star ν = (L : ℂ) ^ 2 - (u : ℂ) ^ 2) (h : 0 ≤ ζ.re) (h0 : ζ ≠ 0) : HasDerivAt (A0 L u ν) ((-1 / 2 + I * L / ζ) * A0 L u ν ζ - ν / ζ * B0 L u ζ) ζ := by
  obtain ⟨g1, g2, g3⟩ := signs (L := L) (u := u)
  have d1 := power_deriv (-((u : ℂ) * I)) h h0
  have d2 := J_deriv g1 g2 h h0
  have d3 := J_deriv g1 g3 h h0
  have hE := J_eq g1 g2 h h0
  have d4 : HasDerivAt (fun ζ : ℂ => (ζ + ((u - L : ℝ) : ℂ) * I) * J (pa L u) (pc L u) ζ) (1 * J (pa L u) (pc L u) ζ + (ζ + ((u - L : ℝ) : ℂ) * I) * (pc L u * J (pa L u) (pc L u - 1) ζ)) ζ := ((hasDerivAt_id ζ).add_const _).mul d2
  have d5 : HasDerivAt (fun ζ : ℂ => ζ * J (pa L u) (pc L u - 1) ζ) (1 * J (pa L u) (pc L u - 1) ζ + ζ * ((pc L u - 1) * J (pa L u) (pc L u - 1 - 1) ζ)) ζ := (hasDerivAt_id ζ).mul d3
  have d6 : HasDerivAt (fun ζ : ℂ => (ζ + ((u - L : ℝ) : ℂ) * I) * J (pa L u) (pc L u) ζ - pc L u * (ζ * J (pa L u) (pc L u - 1) ζ)) ((1 * J (pa L u) (pc L u) ζ + (ζ + ((u - L : ℝ) : ℂ) * I) * (pc L u * J (pa L u) (pc L u - 1) ζ)) - pc L u * (1 * J (pa L u) (pc L u - 1) ζ + ζ * ((pc L u - 1) * J (pa L u) (pc L u - 1 - 1) ζ))) ζ := d4.sub (d5.const_mul (pc L u))
  have d : HasDerivAt (A0 L u ν) ((star ν)⁻¹ * (cexp (-ζ / 2) * (-1 / 2) * (ζ ^ (-((u : ℂ) * I)) * ((ζ + ((u - L : ℝ) : ℂ) * I) * J (pa L u) (pc L u) ζ - pc L u * (ζ * J (pa L u) (pc L u - 1) ζ))) + cexp (-ζ / 2) * (-((u : ℂ) * I) * (ζ ^ (-((u : ℂ) * I)) * ζ⁻¹) * ((ζ + ((u - L : ℝ) : ℂ) * I) * J (pa L u) (pc L u) ζ - pc L u * (ζ * J (pa L u) (pc L u - 1) ζ)) + ζ ^ (-((u : ℂ) * I)) * ((1 * J (pa L u) (pc L u) ζ + (ζ + ((u - L : ℝ) : ℂ) * I) * (pc L u * J (pa L u) (pc L u - 1) ζ)) - pc L u * (1 * J (pa L u) (pc L u - 1) ζ + ζ * ((pc L u - 1) * J (pa L u) (pc L u - 1 - 1) ζ)))))) ζ :=
    ((exp_half ζ).mul (d1.mul d6)).const_mul _
  refine d.congr_deriv ?_
  have hz : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ h0
  have hn : star ν * (star ν)⁻¹ = 1 := mul_inv_cancel₀ (star_ne_zero.2 hν)
  rw [A0, B0]
  generalize J (pa L u) (pc L u) ζ = J0 at *
  generalize J (pa L u) (pc L u - 1) ζ = J1 at *
  generalize J (pa L u) (pc L u - 1 - 1) ζ = J2 at *
  generalize ζ ^ (-((u : ℂ) * I)) = Z
  generalize cexp (-ζ / 2) = E
  generalize (star ν)⁻¹ = n at *
  generalize star ν = k at *
  simp only [div_eq_mul_inv]
  generalize ζ⁻¹ = z at *
  rw [pa, pc] at hE
  rw [pc]
  push_cast at hE ⊢
  linear_combination (-(n * E * Z * (-1 + ((u : ℂ) + L) * I))) * hE - (n * E * Z * (((u : ℂ) + L) * I) * (J0 - (-1 + ((u : ℂ) + L) * I) * J1)) * hz + (n * E * Z * z * J0) * hμ - (n * E * Z * z * J0 * ((u : ℂ) ^ 2 - (L : ℂ) ^ 2)) * I_sq - (ν * z * E * Z * J0) * hn

/-- How much of the far wave `ζ^(iv)` is in it, without the power. -/
def Q (L u : ℝ) (ν : ℂ) (v : ℝ) (ζ : ℂ) : ℂ := ζ ^ (-((v : ℂ) * I)) * (I * ((L + v : ℝ) : ℂ) * A0 L u ν ζ - ν * B0 L u ζ)

def Q1 (L u : ℝ) (ν : ℂ) (v : ℝ) (ζ : ℂ) : ℂ := ζ ^ (-((v : ℂ) * I)) * (-(1 / 2) * (I * ((L + v : ℝ) : ℂ) * A0 L u ν ζ + ν * B0 L u ζ))

theorem Q_deriv {v : ℝ} (hv : v ^ 2 = u ^ 2) (hν : ν ≠ 0) (hμ : ν * star ν = (L : ℂ) ^ 2 - (u : ℂ) ^ 2) (h : 0 ≤ ζ.re) (h0 : ζ ≠ 0) : HasDerivAt (Q L u ν v) (Q1 L u ν v ζ) ζ := by
  have d1 := power_deriv (-((v : ℂ) * I)) h h0
  have d2 : HasDerivAt (fun ζ => I * ((L + v : ℝ) : ℂ) * A0 L u ν ζ - ν * B0 L u ζ) (I * ((L + v : ℝ) : ℂ) * ((-1 / 2 + I * L / ζ) * A0 L u ν ζ - ν / ζ * B0 L u ζ) - ν * ((1 / 2 - I * L / ζ) * B0 L u ζ - star ν / ζ * A0 L u ν ζ)) ζ := ((A0_deriv hν hμ h h0).const_mul _).sub ((B0_deriv hν h h0).const_mul _)
  refine (d1.mul d2).congr_deriv ?_
  have hv' : (v : ℂ) ^ 2 = (u : ℂ) ^ 2 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) hv
  rw [Q1]
  generalize A0 L u ν ζ = a
  generalize B0 L u ζ = b
  generalize ζ ^ (-((v : ℂ) * I)) = Y
  generalize star ν = k at *
  simp only [div_eq_mul_inv]
  generalize ζ⁻¹ = z at *
  push_cast
  linear_combination (Y * z * a * ((L : ℂ) + v) * (L - v)) * I_sq + (Y * z * a) * hμ + (Y * z * a) * hv'

/-- Near the far end the two parts grow slowly. -/
theorem slow (L u : ℝ) (ν : ℂ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ ζ : ℂ, 0 ≤ ζ.re → ζ ≠ 0 → ‖ζ‖ ≤ 1 → ‖A0 L u ν ζ‖ ≤ K * ‖ζ‖ ^ (-(1 / 4) : ℝ) ∧ ‖B0 L u ζ‖ ≤ K * ‖ζ‖ ^ (-(1 / 4) : ℝ) := by
  set K := ∫ s in Ioi (0 : ℝ), s ^ ((1 - 3 / 4 : ℝ) - 1) * Real.exp (-(1 * s)) with hK
  have K0 : 0 ≤ K := integral_nonneg_of_ae (by filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with s hs; exact mul_nonneg (Real.rpow_nonneg (le_of_lt hs) _) (Real.exp_pos _).le)
  set C0 := Real.exp (Real.pi * |(pc L u).im|) * K with hC0
  set C1 := Real.exp (Real.pi * |(pc L u - 1).im|) * K with hC1
  have C00 : 0 ≤ C0 := by positivity
  have C10 : 0 ≤ C1 := by positivity
  set eu := Real.exp (Real.pi * |u|) with heu
  have eu0 : 0 < eu := Real.exp_pos _
  refine ⟨‖(star ν)⁻¹‖ * (eu * ((1 + |u - L|) * C0 + ‖pc L u‖ * C1)) + eu * C0, by positivity, fun ζ h h0 h1 => ?_⟩
  have r0 : 0 < ‖ζ‖ := norm_pos_iff.2 h0
  set t := ‖ζ‖ ^ (-(1 / 4) : ℝ) with ht
  have t0 : 0 < t := Real.rpow_pos_of_pos r0 _
  have j0 : ‖J (pa L u) (pc L u) ζ‖ ≤ C0 * t := J_le' (pa_re L u) (κ := 1 / 4) (τ := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by rw [pc_re]; norm_num) h h0
  have j1 : ‖ζ * J (pa L u) (pc L u - 1) ζ‖ ≤ C1 * t := by
    have h2 := J_le' (pa_re L u) (c := pc L u - 1) (κ := 5 / 4) (τ := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by rw [sub_re, one_re, pc_re]; norm_num) h h0
    have e : t = ‖ζ‖ * ‖ζ‖ ^ (-(5 / 4) : ℝ) := by
      rw [ht]; nth_rewrite 2 [← Real.rpow_one ‖ζ‖]; rw [← Real.rpow_add r0]; norm_num
    rw [norm_mul, e]
    calc ‖ζ‖ * ‖J (pa L u) (pc L u - 1) ζ‖ ≤ ‖ζ‖ * (C1 * ‖ζ‖ ^ (-(5 / 4) : ℝ)) := mul_le_mul_of_nonneg_left h2 r0.le
      _ = _ := by ring
  have ex : ‖cexp (-ζ / 2)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have : (-ζ / 2).re = -ζ.re / 2 := by rw [show -ζ / 2 = (((1 / 2 : ℝ)) : ℂ) * (-ζ) by push_cast; ring, re_ofReal_mul, neg_re]; ring
    rw [this]; linarith
  have z1 : ‖ζ ^ (-((u : ℂ) * I))‖ ≤ eu := by
    have := pow_le (z := ζ) (c := -((u : ℂ) * I)) h0
    rwa [neg_re, neg_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im, mul_zero, neg_zero, Real.rpow_zero, one_mul, mul_one, abs_neg] at this
  constructor
  · have b1 : ‖(ζ + ((u - L : ℝ) : ℂ) * I) * J (pa L u) (pc L u) ζ - pc L u * (ζ * J (pa L u) (pc L u - 1) ζ)‖ ≤ (1 + |u - L|) * (C0 * t) + ‖pc L u‖ * (C1 * t) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul (pc L u)]
      have b2 : ‖ζ + ((u - L : ℝ) : ℂ) * I‖ ≤ 1 + |u - L| := by
        refine (norm_add_le _ _).trans (add_le_add h1 ?_)
        rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
      gcongr
    rw [A0, norm_mul, norm_mul, norm_mul]
    calc ‖(star ν)⁻¹‖ * (‖cexp (-ζ / 2)‖ * (‖ζ ^ (-((u : ℂ) * I))‖ * ‖(ζ + ((u - L : ℝ) : ℂ) * I) * J (pa L u) (pc L u) ζ - pc L u * (ζ * J (pa L u) (pc L u - 1) ζ)‖))
        ≤ ‖(star ν)⁻¹‖ * (1 * (eu * ((1 + |u - L|) * (C0 * t) + ‖pc L u‖ * (C1 * t)))) := by gcongr
      _ = ‖(star ν)⁻¹‖ * (eu * ((1 + |u - L|) * C0 + ‖pc L u‖ * C1)) * t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) t0.le
  · rw [B0, norm_mul, norm_mul]
    calc ‖cexp (-ζ / 2)‖ * (‖ζ ^ (-((u : ℂ) * I))‖ * ‖J (pa L u) (pc L u) ζ‖) ≤ 1 * (eu * (C0 * t)) := by gcongr
      _ = eu * C0 * t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) t0.le

/-- **Near the far end, half-way round, the parts are the same.** -/
theorem Q_arc {v : ℝ} (hv : v ^ 2 = u ^ 2) (hν : ν ≠ 0) (hμ : ν * star ν = (L : ℂ) ^ 2 - (u : ℂ) ^ 2) : Tendsto (fun x : ℝ => ‖Q L u ν v (ray (-1) x)‖ ^ 2 - ‖Q L u ν v (ray 1 x)‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K, K0, hK⟩ := slow L u ν
  set ev := Real.exp (Real.pi * |v|) with hev
  have ev0 : 0 < ev := Real.exp_pos _
  have H := arc_any (Q := Q L u ν v) (Q1 := Q1 L u ν v) (C := ev * ((|L + v| + ‖ν‖) * K)) (by positivity) (fun ζ h h0 => Q_deriv hv hν hμ h h0) fun ζ h h0 h1 => by
    obtain ⟨k1, k2⟩ := hK ζ h h0 h1
    have r0 : 0 < ‖ζ‖ := norm_pos_iff.2 h0
    have t0 : 0 < ‖ζ‖ ^ (-(1 / 4) : ℝ) := Real.rpow_pos_of_pos r0 _
    generalize ‖ζ‖ ^ (-(1 / 4) : ℝ) = t at *
    have z1 : ‖ζ ^ (-((v : ℂ) * I))‖ ≤ ev := by
      have := pow_le (z := ζ) (c := -((v : ℂ) * I)) h0
      rwa [neg_re, neg_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im, mul_zero, neg_zero, Real.rpow_zero, one_mul, mul_one, abs_neg] at this
    have p1 : ‖I * ((L + v : ℝ) : ℂ) * A0 L u ν ζ‖ ≤ |L + v| * (K * t) := by
      rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]; gcongr
    have p2 : ‖ν * B0 L u ζ‖ ≤ ‖ν‖ * (K * t) := by rw [norm_mul]; gcongr
    constructor
    · rw [Q, norm_mul]
      calc ‖ζ ^ (-((v : ℂ) * I))‖ * ‖I * ((L + v : ℝ) : ℂ) * A0 L u ν ζ - ν * B0 L u ζ‖ ≤ ev * (|L + v| * (K * t) + ‖ν‖ * (K * t)) := mul_le_mul z1 ((norm_sub_le _ _).trans (add_le_add p1 p2)) (norm_nonneg _) ev0.le
        _ = _ := by ring
    · rw [Q1, norm_mul, norm_mul, show ‖(-(1 / 2) : ℂ)‖ = 1 / 2 by rw [norm_neg]; norm_num]
      have p3 := (norm_add_le (I * ((L + v : ℝ) : ℂ) * A0 L u ν ζ) (ν * B0 L u ζ)).trans (add_le_add p1 p2)
      have p4 := norm_nonneg (I * ((L + v : ℝ) : ℂ) * A0 L u ν ζ + ν * B0 L u ζ)
      calc ‖ζ ^ (-((v : ℂ) * I))‖ * (1 / 2 * ‖I * ((L + v : ℝ) : ℂ) * A0 L u ν ζ + ν * B0 L u ζ‖) ≤ ev * (|L + v| * (K * t) + ‖ν‖ * (K * t)) := mul_le_mul z1 (by linarith) (by positivity) ev0.le
        _ = _ := by ring
  have h1 : Tendsto (fun x : ℝ => 2 * x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x : ℝ => 2 * x) (𝓝 0) (𝓝 (2 * 0)) := tendsto_id.const_mul 2
      rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have : (0 : ℝ) < x := hx
      show (0 : ℝ) < 2 * x
      linarith
  refine (H.comp h1).congr fun x => ?_
  have r1 : ((2 * x : ℝ) : ℂ) * I = ray (-1) x := by rw [ray]; push_cast; ring
  have r2 : -(((2 * x : ℝ) : ℂ) * I) = ray 1 x := by rw [ray]; push_cast; ring
  show ‖Q L u ν v (((2 * x : ℝ) : ℂ) * I)‖ ^ 2 - ‖Q L u ν v (-(((2 * x : ℝ) : ℂ) * I))‖ ^ 2 = _
  rw [r2, r1]

/-! ## 4. On the two rays, and at the edge -/

theorem ray_pow {σ x : ℝ} (hσ : σ ^ 2 = 1) (hx : 0 < x) (v : ℝ) : ‖(ray σ x) ^ (-((v : ℂ) * I))‖ ^ 2 = Real.exp (-(σ * (Real.pi * v))) := by
  rw [norm_cpow_of_ne_zero (ray_ne hσ hx), neg_re, neg_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im, mul_zero, neg_zero, Real.rpow_zero, mul_one, ray_arg hσ hx, one_div, ← Real.exp_neg, ← Real.exp_nat_mul]
  congr 1; push_cast; ring

/-- **On the one ray it is the electron's wave for `L`.** -/
theorem on_two (hν : ν ≠ 0) (hμ : ν * star ν = (L : ℂ) ^ 2 - (u : ℂ) ^ 2) : Two L ν (fun x => A0 L u ν (ray (-1) x)) fun x => B0 L u (ray (-1) x) := by
  have key : ∀ x : ℝ, 0 < x → ((-(2 * (-1)) : ℝ) : ℂ) * I * (ray (-1) x)⁻¹ = (x : ℂ)⁻¹ := fun x hx => by
    have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
    rw [ray]; push_cast
    have := I_ne_zero
    field_simp
  constructor
  · intro x hx
    refine ((A0_deriv hν hμ (ray_re (-1) x).ge (ray_ne (by norm_num) hx)).comp x (ray_deriv (-1) x)).congr_deriv ?_
    have k := key x hx
    push_cast at k ⊢
    simp only [div_eq_mul_inv]
    linear_combination (I * L * A0 L u ν (ray (-1) x) - ν * B0 L u (ray (-1) x)) * k
  · intro x hx
    refine ((B0_deriv hν (ray_re (-1) x).ge (ray_ne (by norm_num) hx)).comp x (ray_deriv (-1) x)).congr_deriv ?_
    have k := key x hx
    push_cast at k ⊢
    simp only [div_eq_mul_inv]
    linear_combination (-(I * L * B0 L u (ray (-1) x)) - star ν * A0 L u ν (ray (-1) x)) * k

/-- **On the other it is the wave for `−L`**, and what fell comes out. -/
theorem on_two' (hν : ν ≠ 0) (hμ : ν * star ν = (L : ℂ) ^ 2 - (u : ℂ) ^ 2) : Two (-L) (star ν) (fun x => B0 L u (ray 1 x)) fun x => A0 L u ν (ray 1 x) := by
  have key : ∀ x : ℝ, 0 < x → ((-(2 * 1) : ℝ) : ℂ) * I * (ray 1 x)⁻¹ = (x : ℂ)⁻¹ := fun x hx => by
    have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
    rw [ray]; push_cast
    have := I_ne_zero
    field_simp
  constructor
  · intro x hx
    refine ((B0_deriv hν (ray_re 1 x).ge (ray_ne (one_pow 2) hx)).comp x (ray_deriv 1 x)).congr_deriv ?_
    have k := key x hx
    push_cast at k ⊢
    simp only [div_eq_mul_inv]
    linear_combination (-(I * L * B0 L u (ray 1 x)) - star ν * A0 L u ν (ray 1 x)) * k
  · intro x hx
    refine ((A0_deriv hν hμ (ray_re 1 x).ge (ray_ne (one_pow 2) hx)).comp x (ray_deriv 1 x)).congr_deriv ?_
    have k := key x hx
    rw [star_star]
    push_cast at k ⊢
    simp only [div_eq_mul_inv]
    linear_combination (I * L * A0 L u ν (ray 1 x) - ν * B0 L u (ray 1 x)) * k

/-- **How large the wave is at the edge**: `e^(σπL)` times a number that is the same on both rays. -/
theorem A0_edge (L u : ℝ) (ν : ℂ) {σ : ℝ} (hσ : σ ^ 2 = 1) : Tendsto (fun x => ‖A0 L u ν (ray σ x)‖ ^ 2) atTop (𝓝 (Real.exp (σ * (Real.pi * L)) * (‖(star ν)⁻¹‖ ^ 2 * ‖Gamma (pa L u)‖ ^ 2))) := by
  obtain ⟨g1, g2, g3⟩ := signs (L := L) (u := u)
  have f0 := J_far g1 g2 hσ
  have f1 := J_far g1 g3 hσ
  have zi : Tendsto (fun x => (ray σ x)⁻¹) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have h3 : Tendsto (fun x : ℝ => 1 / (2 * x)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [norm_inv, ray_norm hσ hx, one_div]
  have lim := (f0.add ((zi.mul f0).const_mul (((u - L : ℝ) : ℂ) * I))).sub ((zi.mul f1).const_mul (pc L u))
  rw [zero_mul, mul_zero, mul_zero, add_zero, sub_zero] at lim
  refine (((lim.norm.pow 2).const_mul (‖(star ν)⁻¹‖ ^ 2)).const_mul (Real.exp (σ * (Real.pi * L)))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h0 := ray_ne hσ hx
  have hz : ray σ x * (ray σ x)⁻¹ = 1 := mul_inv_cancel₀ h0
  have e1 : (ray σ x) ^ (-(((-L : ℝ) : ℂ) * I)) * (ray σ x) ^ (-pc L u) = (ray σ x) ^ (-((u : ℂ) * I)) * ray σ x := by
    calc _ = (ray σ x) ^ (-(((-L : ℝ) : ℂ) * I) + -pc L u) := (cpow_add _ _ h0).symm
      _ = (ray σ x) ^ (-((u : ℂ) * I) + 1) := by congr 1; rw [pc]; push_cast; ring
      _ = _ := by rw [cpow_add _ _ h0, cpow_one]
  have e2 : (ray σ x) ^ (-(((-L : ℝ) : ℂ) * I)) * (ray σ x) ^ (-(pc L u - 1)) = (ray σ x) ^ (-((u : ℂ) * I)) * (ray σ x * ray σ x) := by
    calc _ = (ray σ x) ^ (-(((-L : ℝ) : ℂ) * I) + -(pc L u - 1)) := (cpow_add _ _ h0).symm
      _ = (ray σ x) ^ (-((u : ℂ) * I) + 1 + 1) := by congr 1; rw [pc]; push_cast; ring
      _ = _ := by rw [cpow_add _ _ h0, cpow_add _ _ h0, cpow_one, mul_assoc]
  have p := ray_pow hσ hx (-L)
  rw [show -(σ * (Real.pi * -L)) = σ * (Real.pi * L) by ring] at p
  have e : A0 L u ν (ray σ x) = (star ν)⁻¹ * (cexp (-ray σ x / 2) * ((ray σ x) ^ (-(((-L : ℝ) : ℂ) * I)) * ((ray σ x) ^ (-pc L u) * J (pa L u) (pc L u) (ray σ x) + ((u - L : ℝ) : ℂ) * I * ((ray σ x)⁻¹ * ((ray σ x) ^ (-pc L u) * J (pa L u) (pc L u) (ray σ x))) - pc L u * ((ray σ x)⁻¹ * ((ray σ x) ^ (-(pc L u - 1)) * J (pa L u) (pc L u - 1) (ray σ x)))))) := by
    rw [A0]
    generalize J (pa L u) (pc L u) (ray σ x) = J0
    generalize J (pa L u) (pc L u - 1) (ray σ x) = J1
    generalize (ray σ x) ^ (-((u : ℂ) * I)) = Z1 at *
    generalize (ray σ x) ^ (-(((-L : ℝ) : ℂ) * I)) = Z2 at *
    generalize (ray σ x) ^ (-pc L u) = W0 at *
    generalize (ray σ x) ^ (-(pc L u - 1)) = W1 at *
    generalize cexp (-ray σ x / 2) = E
    generalize (star ν)⁻¹ = n
    generalize (ray σ x)⁻¹ = z at *
    generalize ray σ x = ζ at *
    generalize ((u - L : ℝ) : ℂ) * I = k
    generalize pc L u = C
    linear_combination (n * E) * (-(J0 + k * z * J0) * e1 + C * z * J1 * e2 + (-(k * Z1 * J0) + C * Z1 * ζ * J1) * hz)
  rw [e, norm_mul (star ν)⁻¹, norm_mul (cexp _), norm_mul (ray σ x ^ (-(((-L : ℝ) : ℂ) * I))), exp_ray, one_mul, mul_pow, mul_pow, p]
  ring

/-- And the other part dies there. -/
theorem B0_edge (L u : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) : Tendsto (fun x => B0 L u (ray σ x)) atTop (𝓝 0) := by
  set K := ∫ s in Ioi (0 : ℝ), s ^ ((1 - 0 : ℝ) - 1) * Real.exp (-(1 * s)) with hK
  have lim : Tendsto (fun x : ℝ => Real.exp (Real.pi * |u|) * (Real.exp (Real.pi * |(pc L u).im|) * K) / (2 * x)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop two_pos)
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h0 := ray_ne hσ hx
  have j0 : ‖J (pa L u) (pc L u) (ray σ x)‖ ≤ Real.exp (Real.pi * |(pc L u).im|) * K * ‖ray σ x‖ ^ (-1 : ℝ) := J_le' (pa_re L u) (κ := 1) (τ := 0) (by norm_num) le_rfl (by norm_num) (by rw [pc_re]; norm_num) (ray_re σ x).ge h0
  rw [ray_norm hσ hx, Real.rpow_neg_one] at j0
  have z1 : ‖(ray σ x) ^ (-((u : ℂ) * I))‖ ≤ Real.exp (Real.pi * |u|) := by
    have := pow_le (z := ray σ x) (c := -((u : ℂ) * I)) h0
    rwa [neg_re, neg_im, re_ofReal_mul, im_ofReal_mul, I_re, I_im, mul_zero, neg_zero, Real.rpow_zero, one_mul, mul_one, abs_neg] at this
  rw [B0, norm_mul, exp_ray, one_mul, norm_mul, div_eq_mul_inv, mul_assoc]
  exact mul_le_mul z1 j0 (norm_nonneg _) (Real.exp_pos _).le

/-- What flows at the edge, without the factor of the ray. -/
def G (L u : ℝ) (ν : ℂ) : ℝ := ‖(star ν)⁻¹‖ ^ 2 * ‖Gamma (pa L u)‖ ^ 2

theorem G_pos (L u : ℝ) (hν : ν ≠ 0) : 0 < G L u ν := by
  have := norm_pos_iff.2 (Gamma_ne_zero_of_re_pos (signs (L := L) (u := u)).1)
  have := norm_pos_iff.2 (inv_ne_zero (star_ne_zero.2 hν))
  rw [G]; positivity

/-- **What flows on each ray is known from the edge.** -/
theorem on_kept (hν : ν ≠ 0) (hμ : ν * star ν = (L : ℂ) ^ 2 - (u : ℂ) ^ 2) {σ : ℝ} (hσ : σ ^ 2 = 1) {x : ℝ} (hx : 0 < x) : ‖A0 L u ν (ray σ x)‖ ^ 2 - ‖B0 L u (ray σ x)‖ ^ 2 = Real.exp (σ * (Real.pi * L)) * G L u ν := by
  have h1 := (A0_edge L u ν hσ).sub ((tendsto_zero_iff_norm_tendsto_zero.1 (B0_edge L u hσ)).pow 2)
  rw [zero_pow two_ne_zero, sub_zero] at h1
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1
  filter_upwards [eventually_gt_atTop 0] with y hy
  rcases sign_cases hσ with rfl | rfl
  · have := (on_two' hν hμ).kept hx hy
    linarith
  · exact (on_two hν hμ).kept hx hy

/-! ## 5. The two sizes far out -/

/-- The two sizes, for a wave of which one falls in. -/
def inE (L u : ℝ) : ℝ := (Real.exp (2 * (Real.pi * L)) - Real.exp (-(2 * (Real.pi * u)))) / (Real.exp (2 * (Real.pi * u)) - Real.exp (-(2 * (Real.pi * u))))

def outE (L u : ℝ) : ℝ := (Real.exp (2 * (Real.pi * L)) - Real.exp (2 * (Real.pi * u))) / (Real.exp (2 * (Real.pi * u)) - Real.exp (-(2 * (Real.pi * u))))

theorem gap_pos (hu : 0 < u) : 0 < Real.exp (2 * (Real.pi * u)) - Real.exp (-(2 * (Real.pi * u))) := sub_pos.2 (Real.exp_lt_exp.2 (by have := mul_pos Real.pi_pos hu; linarith))

theorem nu_sq (hν : ‖ν‖ ^ 2 = L ^ 2 - u ^ 2) : ν * star ν = (L : ℂ) ^ 2 - (u : ℂ) ^ 2 := by
  rw [mul_comm, star_self, hν]; push_cast; ring

theorem nu_ne (hu : 0 < u) (huL : u < L) (hν : ‖ν‖ ^ 2 = L ^ 2 - u ^ 2) : ν ≠ 0 := fun h => by
  rw [h, norm_zero] at hν; nlinarith

/-- **The two sizes of the one wave.** -/
theorem one_far (hu : 0 < u) (huL : u < L) (hν : ‖ν‖ ^ 2 = L ^ 2 - u ^ 2) :
    Tendsto (goes L u ν u (fun x => A0 L u ν (ray (-1) x)) fun x => B0 L u (ray (-1) x)) (𝓝[>] 0) (𝓝 (Real.exp (-(Real.pi * L)) * G L u ν * inE L u)) := by
  have hμ := nu_sq hν
  have hn := nu_ne hu huL hν
  have D0 := gap_pos hu
  -- each part on the one ray and on the other
  have conv : ∀ {v x : ℝ}, v ^ 2 = u ^ 2 → 0 < x → ‖I * ((L + v : ℝ) : ℂ) * A0 L u ν (ray 1 x) - ν * B0 L u (ray 1 x)‖ ^ 2 = Real.exp (2 * (Real.pi * v)) * ‖I * ((L + v : ℝ) : ℂ) * A0 L u ν (ray (-1) x) - ν * B0 L u (ray (-1) x)‖ ^ 2 - Real.exp (Real.pi * v) * (‖Q L u ν v (ray (-1) x)‖ ^ 2 - ‖Q L u ν v (ray 1 x)‖ ^ 2) := fun {v x} hv hx => by
    rw [Q, Q, norm_mul, norm_mul, mul_pow, mul_pow, ray_pow (by norm_num) hx, ray_pow (one_pow 2) hx]
    have e1 : Real.exp (Real.pi * v) * Real.exp (-(-1 * (Real.pi * v))) = Real.exp (2 * (Real.pi * v)) := by rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (Real.pi * v) * Real.exp (-(1 * (Real.pi * v))) = 1 := by rw [← Real.exp_add, show Real.pi * v + -(1 * (Real.pi * v)) = 0 by ring, Real.exp_zero]
    linear_combination (‖I * ((L + v : ℝ) : ℂ) * A0 L u ν (ray (-1) x) - ν * B0 L u (ray (-1) x)‖ ^ 2) * e1 - ‖I * ((L + v : ℝ) : ℂ) * A0 L u ν (ray 1 x) - ν * B0 L u (ray 1 x)‖ ^ 2 * e2
  have d1 := Q_arc (L := L) (v := u) rfl hn hμ
  have d2 := Q_arc (L := L) (v := -u) (neg_sq u) hn hμ
  have lim := (((tendsto_const_nhds (x := Real.exp (1 * (Real.pi * L)) * G L u ν - Real.exp (-(2 * (Real.pi * u))) * (Real.exp (-1 * (Real.pi * L)) * G L u ν))).add ((d1.const_mul (Real.exp (Real.pi * u))).div_const (2 * u * (L + u)))).sub ((d2.const_mul (Real.exp (Real.pi * -u))).div_const (2 * u * (L + -u)))).div_const (Real.exp (2 * (Real.pi * u)) - Real.exp (-(2 * (Real.pi * u))))
  rw [mul_zero, mul_zero, zero_div, zero_div, add_zero, sub_zero] at lim
  have e0 : (Real.exp (1 * (Real.pi * L)) * G L u ν - Real.exp (-(2 * (Real.pi * u))) * (Real.exp (-1 * (Real.pi * L)) * G L u ν)) / (Real.exp (2 * (Real.pi * u)) - Real.exp (-(2 * (Real.pi * u)))) = Real.exp (-(Real.pi * L)) * G L u ν * inE L u := by
    have e1 : Real.exp (1 * (Real.pi * L)) = Real.exp (-(Real.pi * L)) * Real.exp (2 * (Real.pi * L)) := by rw [← Real.exp_add]; congr 1; ring
    rw [inE, mul_div_assoc', e1, neg_one_mul]; congr 1; ring
  rw [e0] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : (0 : ℝ) < x := hx
  have f1 := on_kept (L := L) hn hμ (σ := 1) (one_pow 2) hx'
  have f2 := on_kept (L := L) hn hμ (σ := -1) (by norm_num) hx'
  rw [in_out hu huL hν] at f1 f2
  rw [conv rfl hx', conv (neg_sq u) hx', show 2 * (Real.pi * -u) = -(2 * (Real.pi * u)) by ring] at f1
  rw [div_eq_iff D0.ne', goes]
  show _ = ‖I * ((L + u : ℝ) : ℂ) * A0 L u ν (ray (-1) x) - ν * B0 L u (ray (-1) x)‖ ^ 2 / (2 * u * (L + u)) * _
  generalize ‖I * ((L + u : ℝ) : ℂ) * A0 L u ν (ray (-1) x) - ν * B0 L u (ray (-1) x)‖ ^ 2 = a at *
  generalize ‖I * ((L + -u : ℝ) : ℂ) * A0 L u ν (ray (-1) x) - ν * B0 L u (ray (-1) x)‖ ^ 2 = b at *
  rw [sub_div, sub_div, mul_div_assoc, mul_div_assoc (Real.exp (-(2 * (Real.pi * u))))] at f1
  linear_combination (-1) * f1 + Real.exp (-(2 * (Real.pi * u))) * f2

end wave

section far
variable {L u : ℝ} {ν : ℂ} {a b : ℝ → ℂ}

theorem in_less_out (hu : 0 < u) : inE L u - outE L u = 1 := by
  rw [inE, outE, ← sub_div, div_eq_one_iff_eq (gap_pos hu).ne']; ring

/-- **The two sizes far out of every wave that only falls in at the edge.** -/
theorem falls_far (hu : 0 < u) (huL : u < L) (hν : ‖ν‖ ^ 2 = L ^ 2 - u ^ 2) (h : Two L ν a b) (falls : Tendsto b atTop (𝓝 0)) {y : ℝ} (hy : 0 < y) :
    Tendsto (goes L u ν u a b) (𝓝[>] 0) (𝓝 ((‖a y‖ ^ 2 - ‖b y‖ ^ 2) * inE L u)) ∧ Tendsto (goes L u ν (-u) a b) (𝓝[>] 0) (𝓝 ((‖a y‖ ^ 2 - ‖b y‖ ^ 2) * outE L u)) ∧ ((∃ x, 0 < x ∧ (a x ≠ 0 ∨ b x ≠ 0)) → 0 < ‖a y‖ ^ 2 - ‖b y‖ ^ 2) := by
  have hμ := nu_sq hν
  have hn := nu_ne hu huL hν
  have H := on_two (L := L) hn hμ
  have E0 := B0_edge L u (σ := -1) (by norm_num)
  set F := ‖a y‖ ^ 2 - ‖b y‖ ^ 2 with hF
  set F0 := Real.exp (-1 * (Real.pi * L)) * G L u ν with hF0
  have F00 : 0 < F0 := mul_pos (Real.exp_pos _) (G_pos L u hn)
  have fl : ∀ {x : ℝ}, 0 < x → ‖A0 L u ν (ray (-1) x)‖ ^ 2 - ‖B0 L u (ray (-1) x)‖ ^ 2 = F0 := fun hx => on_kept hn hμ (by norm_num) hx
  have nz : ∀ {x : ℝ}, 0 < x → A0 L u ν (ray (-1) x) ≠ 0 := fun {x} hx h0 => by
    have h1 := fl hx
    rw [h0, norm_zero] at h1
    have := sq_nonneg ‖B0 L u (ray (-1) x)‖
    nlinarith
  -- it is a multiple of the one wave
  have bd : ∀ {p q : ℝ → ℂ} {K : ℝ}, Tendsto q atTop (𝓝 0) → (∀ x, 0 < x → ‖p x‖ ^ 2 - ‖q x‖ ^ 2 = K) → ∀ᶠ x in atTop, ‖p x‖ ≤ |K| + 1 := fun {p q K} hq hk => by
    filter_upwards [eventually_gt_atTop 0, (tendsto_zero_iff_norm_tendsto_zero.1 hq).eventually (gt_mem_nhds zero_lt_one)] with x hx h1
    have h2 := hk x hx
    have h3 := le_abs_self K
    have h4 := abs_nonneg K
    have h5 := norm_nonneg (q x)
    by_contra hc
    push Not at hc
    nlinarith
  have zero : ∀ x, 0 < x → a x * B0 L u (ray (-1) x) - b x * A0 L u ν (ray (-1) x) = 0 := by
    have sm : ∀ {p q : ℝ → ℂ} {K : ℝ}, (∀ᶠ x in atTop, ‖p x‖ ≤ K) → Tendsto q atTop (𝓝 0) → Tendsto (fun x => p x * q x) atTop (𝓝 0) := fun {p q K} hp hq => by
      have := (tendsto_zero_iff_norm_tendsto_zero.1 hq).const_mul K
      rw [mul_zero] at this
      refine squeeze_zero_norm' ?_ this
      filter_upwards [hp] with x hx
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    have l1 := (sm (bd falls fun x hx => h.kept hx hy) E0).sub (sm (bd E0 fun x hx => fl hx) falls)
    rw [sub_zero] at l1
    intro x hx
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) l1
    filter_upwards [eventually_gt_atTop 0] with z hz
    rw [h.cross H hx hz]; ring
  have mult : ∀ x, 0 < x → a x = a x / A0 L u ν (ray (-1) x) * A0 L u ν (ray (-1) x) ∧ b x = a x / A0 L u ν (ray (-1) x) * B0 L u (ray (-1) x) := fun x hx => by
    have n0 := nz hx
    refine ⟨(div_mul_cancel₀ _ n0).symm, ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff n0]; linear_combination -zero x hx
  have size : ∀ x, 0 < x → ‖a x / A0 L u ν (ray (-1) x)‖ ^ 2 = F / F0 := fun x hx => by
    obtain ⟨m1, m2⟩ := mult x hx
    have h1 : ‖a x‖ ^ 2 - ‖b x‖ ^ 2 = F := h.kept hx hy
    generalize a x / A0 L u ν (ray (-1) x) = k at *
    rw [m1, m2, norm_mul, norm_mul, mul_pow, mul_pow, ← mul_sub, fl hx] at h1
    rw [eq_div_iff F00.ne', h1]
  have same : ∀ {v x : ℝ}, 0 < x → goes L u ν v a b x = F / F0 * goes L u ν v (fun x => A0 L u ν (ray (-1) x)) (fun x => B0 L u (ray (-1) x)) x := fun {v x} hx => by
    obtain ⟨m1, m2⟩ := mult x hx
    rw [goes, goes, ← size x hx]
    generalize a x / A0 L u ν (ray (-1) x) = k at *
    rw [m1, m2, show I * ((L + v : ℝ) : ℂ) * (k * A0 L u ν (ray (-1) x)) - ν * (k * B0 L u (ray (-1) x)) = k * (I * ((L + v : ℝ) : ℂ) * A0 L u ν (ray (-1) x) - ν * B0 L u (ray (-1) x)) by ring, norm_mul, mul_pow, mul_div_assoc]
  have t1 : Tendsto (goes L u ν u a b) (𝓝[>] 0) (𝓝 (F * inE L u)) := by
    have h1 := (one_far hu huL hν).const_mul (F / F0)
    rw [show Real.exp (-(Real.pi * L)) * G L u ν = F0 by rw [hF0, neg_one_mul], show F / F0 * (F0 * inE L u) = F * inE L u by rw [← mul_assoc, div_mul_cancel₀ _ F00.ne']] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using (same hx).symm
  refine ⟨t1, ?_, fun ⟨x, hx, hne⟩ => ?_⟩
  · have h1 := t1.sub_const F
    rw [show F * inE L u - F = F * outE L u by linear_combination F * in_less_out (L := L) hu] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h2 := two_split (a := a) (b := b) hu huL hν x
    rw [h.kept (hx : 0 < x) hy] at h2
    linarith
  · have h1 := size x hx
    have h2 : a x ≠ 0 := by
      intro h0
      rcases hne with h3 | h3
      · exact h3 h0
      · exact h3 (by rw [(mult x hx).2, h0, zero_div, zero_mul])
    have h3 : 0 < ‖a x / A0 L u ν (ray (-1) x)‖ ^ 2 := pow_pos (norm_pos_iff.2 (div_ne_zero h2 (nz hx))) 2
    rw [h1] at h3
    exact (div_pos_iff_of_pos_right F00).1 h3

/-! ## 6. The number -/

/-- **How many pairs each wave of the electron brings.** -/
def numberE (L u : ℝ) : ℝ := (Real.exp (2 * (Real.pi * u)) - Real.exp (-(2 * (Real.pi * u)))) / (Real.exp (2 * (Real.pi * L)) - Real.exp (-(2 * (Real.pi * u))))

theorem numberE_mem (hu : 0 < u) (huL : u < L) : 0 < numberE L u ∧ numberE L u < 1 := by
  have h1 := gap_pos hu
  have h2 : Real.exp (2 * (Real.pi * u)) < Real.exp (2 * (Real.pi * L)) := Real.exp_lt_exp.2 (by have := mul_lt_mul_of_pos_left huL Real.pi_pos; linarith)
  have h3 : 0 < Real.exp (2 * (Real.pi * L)) - Real.exp (-(2 * (Real.pi * u))) := by linarith
  exact ⟨div_pos h1 h3, (div_lt_one h3).2 (by linarith)⟩

theorem out_number (hu : 0 < u) (huL : u < L) : 0 < inE L u ∧ outE L u = (1 - numberE L u) * inE L u := by
  have h1 := gap_pos hu
  have h2 : Real.exp (2 * (Real.pi * u)) < Real.exp (2 * (Real.pi * L)) := Real.exp_lt_exp.2 (by have := mul_lt_mul_of_pos_left huL Real.pi_pos; linarith)
  have h3 : 0 < Real.exp (2 * (Real.pi * L)) - Real.exp (-(2 * (Real.pi * u))) := by linarith
  refine ⟨div_pos h3 h1, ?_⟩
  rw [outE, inE, numberE]
  generalize Real.exp (2 * (Real.pi * u)) = s at *
  generalize Real.exp (-(2 * (Real.pi * u))) = t at *
  generalize Real.exp (2 * (Real.pi * L)) = r at *
  have := h1.ne'
  have := h3.ne'
  field_simp
  ring

/-- **Less comes back than was sent.** Of every wave that only falls in at the edge, `1 − N` of what was sent comes back. -/
theorem comes_back_less (hu : 0 < u) (huL : u < L) (hν : ‖ν‖ ^ 2 = L ^ 2 - u ^ 2) (h : Two L ν a b) (falls : Tendsto b atTop (𝓝 0)) (some : ∃ x, 0 < x ∧ (a x ≠ 0 ∨ b x ≠ 0)) :
    ∃ sent : ℝ, 0 < sent ∧ Tendsto (goes L u ν u a b) (𝓝[>] 0) (𝓝 sent) ∧ Tendsto (goes L u ν (-u) a b) (𝓝[>] 0) (𝓝 ((1 - numberE L u) * sent)) := by
  obtain ⟨t1, t2, t3⟩ := falls_far hu huL hν h falls one_pos
  obtain ⟨o1, o2⟩ := out_number hu huL
  refine ⟨_, mul_pos (t3 some) o1, t1, ?_⟩
  rw [o2, mul_left_comm] at t2
  exact t2

/-- **There are such waves.** -/
theorem falling_exist (hu : 0 < u) (huL : u < L) (hν : ‖ν‖ ^ 2 = L ^ 2 - u ^ 2) : ∃ a b : ℝ → ℂ, Two L ν a b ∧ Tendsto b atTop (𝓝 0) ∧ ∃ x, 0 < x ∧ (a x ≠ 0 ∨ b x ≠ 0) := by
  have hμ := nu_sq hν
  have hn := nu_ne hu huL hν
  refine ⟨_, _, on_two hn hμ, B0_edge L u (by norm_num), 1, one_pos, Or.inl fun h0 => ?_⟩
  have h1 := on_kept (L := L) hn hμ (σ := -1) (by norm_num) one_pos
  have h2 := mul_pos (Real.exp_pos (-1 * (Real.pi * L))) (G_pos L u hn)
  have h0' : A0 L u ν (ray (-1) 1) = 0 := h0
  rw [h0', norm_zero] at h1
  have := sq_nonneg ‖B0 L u (ray (-1) 1)‖
  nlinarith

/-! ## 7. It is the one law -/

/-- The powers far out, turned the way that leads from `L` to `−L`. -/
def turns (u : ℝ) : Fin 2 → ℂ := ![-((u : ℂ) * I), (u : ℂ) * I]

/-- What flows there. -/
def both : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Half a turn leaves this flow as it is: the powers that flow together add up to nothing. -/
theorem both_carried (u : ℝ) : carried (turns u) both = both := by
  ext i j
  rw [carried, of_apply]
  fin_cases i <;> fin_cases j
  · show cexp (Real.pi * I * (star (-((u : ℂ) * I)) + -((u : ℂ) * I))) * 1 = 1
    rw [star_def, map_neg, map_mul, conj_ofReal, conj_I, show -((u : ℂ) * -I) + -((u : ℂ) * I) = 0 by ring, mul_zero, Complex.exp_zero, mul_one]
  · exact mul_zero _
  · exact mul_zero _
  · show cexp (Real.pi * I * (star ((u : ℂ) * I) + (u : ℂ) * I)) * -1 = -1
    rw [star_def, map_mul, conj_ofReal, conj_I, show (u : ℂ) * -I + (u : ℂ) * I = 0 by ring, mul_zero, Complex.exp_zero, one_mul]

theorem both_flow (u : ℝ) (c : Fin 2 → ℂ) : flow both c c = ((‖c 0‖ ^ 2 - ‖c 1‖ ^ 2 : ℝ) : ℂ) ∧
    flow both c (full (turns u) c) = ((Real.exp (2 * (Real.pi * u)) * ‖c 0‖ ^ 2 - Real.exp (-(2 * (Real.pi * u))) * ‖c 1‖ ^ 2 : ℝ) : ℂ) := by
  have s0 := star_self (c 0)
  have s1 := star_self (c 1)
  have f0 : both 0 0 = 1 ∧ both 0 1 = 0 ∧ both 1 0 = 0 ∧ both 1 1 = -1 := ⟨rfl, rfl, rfl, rfl⟩
  have e0 : cexp (2 * Real.pi * I * turns u 0) = ((Real.exp (2 * (Real.pi * u)) : ℝ) : ℂ) := by
    show cexp (2 * Real.pi * I * -((u : ℂ) * I)) = _
    rw [ofReal_exp]; congr 1; push_cast; linear_combination (-(2 * (Real.pi : ℂ) * u)) * I_sq
  have e1 : cexp (2 * Real.pi * I * turns u 1) = ((Real.exp (-(2 * (Real.pi * u))) : ℝ) : ℂ) := by
    show cexp (2 * Real.pi * I * ((u : ℂ) * I)) = _
    rw [ofReal_exp]; congr 1; push_cast; linear_combination (2 * (Real.pi : ℂ) * u) * I_sq
  constructor
  · rw [flow_two, f0.1, f0.2.1, f0.2.2.1, f0.2.2.2, ofReal_sub, ← s0, ← s1]; ring
  · rw [flow_two, f0.1, f0.2.1, f0.2.2.1, f0.2.2.2, full_apply, full_apply, e0, e1, ofReal_sub, ofReal_mul, ofReal_mul, ← s0, ← s1]; ring

/-- **The one law for the electron at the hole**: a full turn about the far end multiplies the wave by `e^(2πL)`, `l = −L`, for every wave that only falls in at the edge. `c` are its two parts far out. -/
theorem spin_law (hu : 0 < u) (huL : u < L) (hν : ‖ν‖ ^ 2 = L ^ 2 - u ^ 2) (h : Two L ν a b) (falls : Tendsto b atTop (𝓝 0)) {y : ℝ} (hy : 0 < y) :
    ∃ c : Fin 2 → ℂ, Tendsto (goes L u ν u a b) (𝓝[>] 0) (𝓝 (‖c 0‖ ^ 2)) ∧ Tendsto (goes L u ν (-u) a b) (𝓝[>] 0) (𝓝 (‖c 1‖ ^ 2)) ∧
      flow both c c = ((‖a y‖ ^ 2 - ‖b y‖ ^ 2 : ℝ) : ℂ) ∧ flow both c (full (turns u) c) = loss (-L) * flow both c c := by
  obtain ⟨t1, t2, t3⟩ := falls_far hu huL hν h falls hy
  obtain ⟨o1, o2⟩ := out_number hu huL
  have N1 := (numberE_mem hu huL).2
  have o3 : 0 ≤ outE L u := by rw [o2]; exact mul_nonneg (by linarith) o1.le
  set F := ‖a y‖ ^ 2 - ‖b y‖ ^ 2 with hF
  have F0 : 0 ≤ F := by
    by_cases h0 : a y = 0 ∧ b y = 0
    · rw [hF, h0.1, h0.2, norm_zero]; norm_num
    · exact (t3 ⟨y, hy, by rwa [← not_and_or]⟩).le
  have n : ∀ {r : ℝ}, 0 ≤ r → ‖((√r : ℝ) : ℂ)‖ ^ 2 = r := fun {r} hr => by rw [norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr]
  have c0 : ‖(![((√(F * inE L u) : ℝ) : ℂ), ((√(F * outE L u) : ℝ) : ℂ)] : Fin 2 → ℂ) 0‖ ^ 2 = F * inE L u := n (mul_nonneg F0 o1.le)
  have c1 : ‖(![((√(F * inE L u) : ℝ) : ℂ), ((√(F * outE L u) : ℝ) : ℂ)] : Fin 2 → ℂ) 1‖ ^ 2 = F * outE L u := n (mul_nonneg F0 o3)
  refine ⟨![((√(F * inE L u) : ℝ) : ℂ), ((√(F * outE L u) : ℝ) : ℂ)], by rwa [c0], by rwa [c1], ?_⟩
  obtain ⟨f1, f2⟩ := both_flow u ![((√(F * inE L u) : ℝ) : ℂ), ((√(F * outE L u) : ℝ) : ℂ)]
  rw [c0, c1] at f1 f2
  rw [show F * inE L u - F * outE L u = F by linear_combination F * in_less_out (L := L) hu] at f1
  refine ⟨f1, ?_⟩
  rw [f2, f1, ← ofReal_mul]
  congr 1
  have D0 := (gap_pos hu).ne'
  rw [inE, outE, loss, show -(2 * Real.pi * -L) = 2 * (Real.pi * L) by ring]
  generalize Real.exp (2 * (Real.pi * u)) = s at *
  generalize Real.exp (-(2 * (Real.pi * u))) = t at *
  generalize Real.exp (2 * (Real.pi * L)) = r at *
  field_simp
  ring

/-- **The electron's number at a charged hole follows from the one law.** -/
theorem spin_number {Φ : ℝ} (hu : 0 < u) (huL : u < L) (hΦ : 0 < Φ) {c : Fin 2 → ℂ} (kept : flow both c c = (Φ : ℝ)) (law : flow both c (full (turns u) c) = loss (-L) * flow both c c) :
    0 < ‖c 0‖ ^ 2 ∧ ‖c 1‖ ^ 2 = (1 - numberE L u) * ‖c 0‖ ^ 2 := by
  obtain ⟨f1, f2⟩ := both_flow u c
  rw [kept, f2, ← ofReal_mul] at law
  rw [kept] at f1
  have k1 := (ofReal_injective f1).symm
  have k2 := ofReal_injective law
  rw [loss, show -(2 * Real.pi * -L) = 2 * (Real.pi * L) by ring] at k2
  have D0 := gap_pos hu
  have h2 : Real.exp (2 * (Real.pi * u)) < Real.exp (2 * (Real.pi * L)) := Real.exp_lt_exp.2 (by have := mul_lt_mul_of_pos_left huL Real.pi_pos; linarith)
  rw [numberE]
  generalize Real.exp (2 * (Real.pi * u)) = s at *
  generalize Real.exp (-(2 * (Real.pi * u))) = t at *
  generalize Real.exp (2 * (Real.pi * L)) = r at *
  generalize ‖c 0‖ ^ 2 = A at *
  generalize ‖c 1‖ ^ 2 = B at *
  have R0 : 0 < r - t := by linarith
  have a1 : (s - t) * A = (r - t) * Φ := by linear_combination k2 - t * k1
  have b1 : (s - t) * B = (r - s) * Φ := by linear_combination k2 - s * k1
  refine ⟨?_, mul_left_cancel₀ D0.ne' ?_⟩
  · by_contra hc
    have h3 := mul_nonpos_of_nonneg_of_nonpos D0.le (not_lt.1 hc)
    rw [a1] at h3
    have := mul_pos R0 hΦ
    linarith
  · rw [b1, show (s - t) * ((1 - (s - t) / (r - t)) * A) = (1 - (s - t) / (r - t)) * ((s - t) * A) by ring, a1]
    have := R0.ne'
    fsr

end far

end RH.ShrinkingPair.SpinWave

end

#print axioms RH.ShrinkingPair.SpinWave.Two.kept
#print axioms RH.ShrinkingPair.SpinWave.Two.mirror
#print axioms RH.ShrinkingPair.SpinWave.two_split
#print axioms RH.ShrinkingPair.SpinWave.Q_arc
#print axioms RH.ShrinkingPair.SpinWave.on_kept
#print axioms RH.ShrinkingPair.SpinWave.falls_far
#print axioms RH.ShrinkingPair.SpinWave.comes_back_less
#print axioms RH.ShrinkingPair.SpinWave.falling_exist
#print axioms RH.ShrinkingPair.SpinWave.spin_law
#print axioms RH.ShrinkingPair.SpinWave.spin_number
