import Vendor.Whole.Jan01.PairWaves.SpinCarried
import Vendor.Whole.Jan01.PairWaves.SpinAtRest
import Vendor.Whole.Dec31.SpinningTop.HalfPeriod
import Vendor.Whole.Dec31.SpinningTop.Primes
import Vendor.Whole.Dec24.GravityLaw.Root.SkewOde

/-!
# A falling body that spins is Euler's top

Tom, 2027-01-02: "does it tennis racket?" It does.

* `Tumbles`: a body that turns as one piece on its path, with three axes, three moments `m` and the rates `ω` at which it turns about them, by its own clock. `FallingTop m ω`: one whose spin is that of a small body in the field of any others, outside which Einstein's vacuum equations hold.
* **`falling_top`**: then `ω` obeys Euler's equations, the tree's `SpinningTop.Motion`.
* `solves_all`, `turning`: a body can be turned at any given rates for all time. **`top_falls`**: so every motion of Euler's top is that of a falling body, already at rest in flat space. **`falls_iff`**: falling tops and Euler's tops are the same.
* **`falling_racket`**: with three different moments there is a falling body that starts as near as one likes to a steady spin about its middle axis and turns over. **`falling_turns_over`**: every one off the level of that axis turns over again and again. `falling_keeps`: its energy of turning, the size of its spin and its curve are kept along the whole fall.
* **`falling_read`**: for moments that are whole numbers Frobenius's sign is `−1` about the two axes that a falling body keeps and `+1` about the one off which it turns.

**What it teaches.** The racket's flip is not stopped and not driven by gravity: no field of any other bodies enters Euler's equations, however strong and however it changes. So the curve `y² = x(x − A)(x + B)` of the body, and all that Frobenius reads off it, is kept in any fall.

**Put in.** That the body turns as one piece and that its spin along each axis is a moment times a rate: what the body is made of is not seen from outside. That it is small: the tide of the others, which turns a body of some length, is left out with its size.
**Triviality check.** From `spin_carried` and `pair_d` to Euler's equations is one line for each axis. The content is that the spin is carried, which comes from the field equations, and that nothing but Euler's top can come.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Linearised
open scoped Matrix InnerProductSpace

/-! ## 1. A body that turns as one piece -/

/-- The velocity of a path in space and time. -/
def going (γ : ℝ → Coord 4) (T : ℝ) : Coord 4 := fun k => deriv (fun u => γ u k) T

/-- **A body that turns as one piece**, on the path `γ` with the spin `A`, by its own clock. `e` are its three axes, `ω` the rates at which it turns about them, as one who falls with it and does not turn sees it, and `m` its moments about them: the spin along each axis is the moment times the rate. -/
structure Tumbles (G : MetricField 4) (γ A : ℝ → Coord 4) (e : Fin 3 → ℝ → Coord 4) (m : Fin 3 → ℝ) (ω : Fin 3 → ℝ → ℝ) : Prop where
  clock : ∀ T, pair G (γ T) (going γ T) (going γ T) = -1
  smooth : ∀ i T, DifferentiableAt ℝ (e i) T
  axes : ∀ i j T, pair G (γ T) (e i T) (e j T) = if i = j then 1 else 0
  level : ∀ i T, pair G (γ T) (e i T) (going γ T) = 0
  turns : ∀ i T, ∃ c : ℝ, carry G γ (e i) T = ω (i + 2) T • e (i + 1) T - ω (i + 1) T • e (i + 2) T + c • going γ T
  spins : ∀ i T, pair G (γ T) (A T) (e i T) = m i * ω i T

/-- **A falling top**: a small body with a spin in the field of any others, outside which Einstein's vacuum equations hold, and that turns as one piece with the moments `m` at the rates `ω`. -/
def FallingTop (m : Fin 3 → ℝ) (ω : Fin 3 → ℝ → ℝ) : Prop :=
  ∃ (G : MetricField 4) (V : Set (Coord 4)) (γ A : ℝ → Coord 4) (e : Fin 3 → ℝ → Coord 4), Covariance.IsMetricOn G V ∧ IsOpen V ∧ (∀ T, γ T ∈ V) ∧ (∀ T, Spins G γ A T) ∧ Tumbles G γ A e m ω

section law
variable {m : Fin 3 → ℝ} {ω : Fin 3 → ℝ → ℝ}

/-- The spin along an axis of the body changes only because the axis turns. -/
theorem falling_rate (f : FallingTop m ω) (i : Fin 3) (T : ℝ) : HasDerivAt (fun T => m i * ω i T) (ω (i + 2) T * (m (i + 1) * ω (i + 1) T) - ω (i + 1) T * (m (i + 2) * ω (i + 2) T)) T := by
  obtain ⟨G, V, γ, A, e, hG, hV, mem, s, t⟩ := f
  obtain ⟨gd, ad, ⟨c, hc⟩, perp⟩ := spin_carried (s T)
  obtain ⟨c', h'⟩ := t.turns i T
  have d := pair_d hG hV gd ad (t.smooth i T) (mem T)
  rw [show (fun u => pair G (γ u) (A u) (e i u)) = fun T => m i * ω i T from funext fun u => t.spins i u] at d
  refine d.congr_deriv ?_
  have lin : ∀ (X Y Z : Coord 4) (a b : ℝ), pair G (γ T) (A T) (a • X - b • Y + c' • Z) = a * pair G (γ T) (A T) X - b * pair G (γ T) (A T) Y + c' * pair G (γ T) (A T) Z := fun X Y Z a b => by
    simp only [pair, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have p0 : pair G (γ T) (going γ T) (e i T) = 0 := by rw [pair_comm (hG.symm _ (mem T))]; exact t.level i T
  have p1 : pair G (γ T) (A T) (going γ T) = 0 := perp
  have hc' : carry G γ A T = c • going γ T := hc
  rw [hc', h', lin, (pair_smul _ _ _ _).2, p0, p1, t.spins, t.spins]; ring

/-- **A falling top obeys Euler's equations**: the law by which a body turns over comes from Einstein's equations outside it. -/
theorem falling_top (hm : ∀ i, m i ≠ 0) (f : FallingTop m ω) : SpinningTop.Motion (m 0) (m 1) (m 2) (ω 0) (ω 1) (ω 2) := by
  have r : ∀ i T, HasDerivAt (ω i) ((m i)⁻¹ * (ω (i + 2) T * (m (i + 1) * ω (i + 1) T) - ω (i + 1) T * (m (i + 2) * ω (i + 2) T))) T := fun i T => by
    have := (falling_rate f i T).const_mul (m i)⁻¹
    rwa [show (fun T => (m i)⁻¹ * (m i * ω i T)) = ω i from funext fun T => inv_mul_cancel_left₀ (hm i) _] at this
  have h0 := hm 0; have h1 := hm 1; have h2 := hm 2
  refine ⟨fun T => (r 0 T).congr_deriv ?_, fun T => (r 1 T).congr_deriv ?_, fun T => (r 2 T).congr_deriv ?_⟩ <;>
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] <;>
    field_simp <;> ring
end law

/-! ## 2. Every motion of Euler's top is that of a falling body -/

section solve
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **A linear turning goes on for all time** (`exists_solves`, on longer and longer intervals), read by any linear number. -/
theorem solves_all {A : ℝ → H →L[ℂ] H} (hc : Continuous A) (hA : ∀ t x, (⟪x, A t x⟫_ℂ).re = 0) (x : H) :
    ∃ u : ℝ → H, u 0 = x ∧ ∀ (f : H →L[ℂ] ℂ) (t : ℝ), HasDerivAt (fun t => (f (u t)).re) (f (A t (u t))).re t := by
  have zero : ∀ N : ℕ, (0 : ℝ) ∈ Icc (-(N : ℝ)) N := fun N => ⟨by simp, by simp⟩
  choose U U0 Us using fun N : ℕ => Root.exists_solves hc hA (zero N) x
  have agree : ∀ N M : ℕ, N ≤ M → ∀ t ∈ Icc (-(N : ℝ)) N, U N t = U M t := fun N M h t ht => by
    have hNM : (N : ℝ) ≤ M := by exact_mod_cast h
    have sub : Icc (-(N : ℝ)) N ⊆ Icc (-(M : ℝ)) M := Icc_subset_Icc (by linarith) hNM
    have r : Root.Solves A N (U M) := fun s hs => (Us M s (sub hs)).mono sub
    exact (Us N).eq hA r (zero N) (by rw [U0, U0]) ht
  obtain ⟨n, hn⟩ : ∃ n : ℝ → ℕ, n = fun t => ⌈|t|⌉₊ + 1 := ⟨_, rfl⟩
  have inn : ∀ t, |t| < n t := fun t => by rw [hn]; push_cast; linarith [Nat.le_ceil |t|]
  have mem : ∀ (N : ℕ) (t : ℝ), |t| ≤ N → t ∈ Icc (-(N : ℝ)) N := fun N t h => abs_le.1 h
  have same : ∀ (N : ℕ) (t : ℝ), |t| ≤ N → U (n t) t = U N t := fun N t h =>
    (agree _ _ (le_max_left (n t) N) t (mem _ _ (inn t).le)).trans (agree _ _ (le_max_right (n t) N) t (mem _ _ h)).symm
  refine ⟨fun t => U (n t) t, U0 _, fun f t => ?_⟩
  have near : (fun s => U (n s) s) =ᶠ[𝓝 t] U (n t) := by
    filter_upwards [(continuous_abs.continuousAt (x := t)).eventually (gt_mem_nhds (inn t))] with s hs using same (n t) s hs.le
  have d : HasDerivAt (U (n t)) (A t (U (n t) t)) t := (Us (n t) t (mem _ _ (inn t).le)).hasDerivAt (Icc_mem_nhds (abs_lt.1 (inn t)).1 (abs_lt.1 (inn t)).2)
  have g : HasDerivAt (fun s => U (n s) s) (A t (U (n t) t)) t := d.congr_of_eventuallyEq near
  exact (Complex.reCLM.comp (f.restrictScalars ℝ)).hasFDerivAt.comp_hasDerivAt t g
end solve

/-- The turning about the axis `k`, on three complex numbers. -/
def whirlC (k : Fin 3) : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) := LinearMap.toContinuousLinearMap
  { toFun := fun x => WithLp.toLp 2 fun i => (if k = i + 2 then x (i + 1) else 0) - if k = i + 1 then x (i + 2) else 0
    map_add' := fun x y => by ext i; simp only [PiLp.add_apply]; split_ifs <;> ring
    map_smul' := fun c x => by ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }

theorem whirlC_sum (w : Fin 3 → ℝ) (x : EuclideanSpace ℂ (Fin 3)) (i : Fin 3) : (∑ k, (w k : ℂ) • whirlC k) x i = w (i + 2) * x (i + 1) - w (i + 1) * x (i + 2) := by
  have a : ∀ k, (whirlC k x) i = (if k = i + 2 then x (i + 1) else 0) - if k = i + 1 then x (i + 2) else 0 := fun k => rfl
  rw [ContinuousLinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [ContinuousLinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, a, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **The axes of a body that turns at any given rates**, for all time. -/
theorem turning {ω : Fin 3 → ℝ → ℝ} (hω : ∀ k, Continuous (ω k)) : ∃ R : Fin 3 → Fin 3 → ℝ → ℝ, (∀ i c, R i c 0 = if i = c then 1 else 0) ∧ ∀ i c t, HasDerivAt (R i c) (ω (i + 2) t * R (i + 1) c t - ω (i + 1) t * R (i + 2) c t) t := by
  have hc : Continuous fun t => ∑ k, (ω k t : ℂ) • whirlC k := continuous_finset_sum _ fun k _ => (Complex.continuous_ofReal.comp (hω k)).smul continuous_const
  have hA : ∀ (t : ℝ) (x : EuclideanSpace ℂ (Fin 3)), (⟪x, (∑ k, (ω k t : ℂ) • whirlC k) x⟫_ℂ).re = 0 := fun t x => by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, whirlC_sum, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    simp [Complex.add_re, Complex.mul_re, Complex.mul_im]; ring
  choose u u0 ud using fun c : Fin 3 => solves_all hc hA (EuclideanSpace.single c (1 : ℂ))
  refine ⟨fun i c t => (u c t i).re, fun i c => ?_, fun i c t => ?_⟩
  · show (u c 0 i).re = _
    rw [u0, EuclideanSpace.single_apply]; split_ifs <;> simp
  · have d := ud c (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ) t
    refine d.congr_deriv ?_
    show ((∑ k, (ω k t : ℂ) • whirlC k) (u c t) i).re = _
    rw [whirlC_sum]; simp

section flat

/-- The product of two vectors in flat space. -/
theorem pair_flat (p : Coord 4) (a b : ℝ) (y w : Coord 3) : pair (fun _ => eta 4) p (ev a y) (ev b w) = -(a * b) + ∑ c, y c * w c := by
  have e : ∀ (a : ℝ) (y : Coord 3), ev a y 0 = a ∧ ev a y 1 = y 0 ∧ ev a y 2 = y 1 ∧ ev a y 3 = y 2 := fun a y => ⟨ev_zero a y, ev_succ a y 0, ev_succ a y 1, ev_succ a y 2⟩
  obtain ⟨a0, a1, a2, a3⟩ := e a y; obtain ⟨b0, b1, b2, b3⟩ := e b w
  simp [pair, dotProduct, Matrix.mulVec, Fin.sum_univ_four, Fin.sum_univ_three, eta, Matrix.diagonal_apply, a0, a1, a2, a3, b0, b1, b2, b3]; ring

theorem flat_metric : Covariance.IsMetricOn (fun _ : Coord 4 => eta 4) univ := ⟨fun _ _ _ _ => contDiffAt_const, fun _ _ => eta_isSymm, fun _ _ => eta_det_ne⟩

/-- **A body at rest with any spin**, at any time. -/
theorem flat_spins (s : Coord 3) (T : ℝ) : Spins (fun _ => eta 4) (fun u => ev u 0) (fun _ => ev 0 s) T := by
  have J : ∀ p, jacobian (fun q : Coord 4 => q + ev T 0) p = 1 := fun p => by
    ext a i
    show coordPartial i (fun q : Coord 4 => q a + ev T 0 a) p = _
    rw [coordPartial_add (by fun_prop) (differentiableAt_const _), coordPartial_const, add_zero, coordPartial_coord, Matrix.one_apply]; simp only [eq_comm]
  have P : pullback (fun q : Coord 4 => q + ev T 0) (fun _ => eta 4) = fun _ => eta 4 := funext fun p => by rw [pullback, J, Matrix.transpose_one, one_mul, mul_one]
  have w : ∀ x, worldline atRest x = ev x 0 := fun x => rfl
  refine ⟨fun q => q + ev T 0, univ, univ, _, atRest, fun _ => s, fun u => u - T, ⟨isOpen_univ, isOpen_univ, fun _ _ => mem_univ _, fun _ _ => (contDiff_id.add contDiff_const).contDiffAt, fun p _ => by rw [J]; simp⟩, flat_metric, mem_univ _, by rw [P]; exact spin_at_rest 1 s, by fun_prop, sub_self T, .of_forall fun u => ?_, .of_forall fun u => ?_⟩
  · show ev u 0 = worldline atRest (u - T) + ev T 0
    rw [w]; simp only [ev, map_zero, add_zero]; rw [← add_smul, sub_add_cancel]
  · show ev 0 s = jacobian (fun q : Coord 4 => q + ev T 0) _ *ᵥ spin4 atRest (fun _ => s) (u - T)
    rw [J, Matrix.one_mulVec, spin4]; simp [atRest]

/-- **Every motion of Euler's top is that of a falling body**: already in flat space, at rest. -/
theorem top_falls {m : Fin 3 → ℝ} {ω : Fin 3 → ℝ → ℝ} (hm : ∀ i, m i ≠ 0) (h : SpinningTop.Motion (m 0) (m 1) (m 2) (ω 0) (ω 1) (ω 2)) : FallingTop m ω := by
  have h0 := hm 0; have h1 := hm 1; have h2 := hm 2
  have hω : ∀ k, Continuous (ω k) := fun k => by
    fin_cases k
    · exact continuous_iff_continuousAt.2 fun t => (h.first t).continuousAt
    · exact continuous_iff_continuousAt.2 fun t => (h.second t).continuousAt
    · exact continuous_iff_continuousAt.2 fun t => (h.third t).continuousAt
  obtain ⟨R, R0, Rd⟩ := turning hω
  have add3 : (0 : Fin 3) + 1 = 1 ∧ (0 : Fin 3) + 2 = 2 ∧ (1 : Fin 3) + 1 = 2 ∧ (1 : Fin 3) + 2 = 0 ∧ (2 : Fin 3) + 1 = 0 ∧ (2 : Fin 3) + 2 = 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := add3
  have still : ∀ {f : ℝ → ℝ}, (∀ t, HasDerivAt f 0 t) → ∀ t, f t = f 0 := fun hf t => is_const_of_deriv_eq_zero (fun t => (hf t).differentiableAt) (fun t => (hf t).deriv) t 0
  -- the axes stay at right angles
  have cols : ∀ c d t, ∑ i, R i c t * R i d t = if c = d then 1 else 0 := fun c d t => by
    have k := still (f := fun t => ∑ i, R i c t * R i d t) (fun t => by
      refine (HasDerivAt.fun_sum fun i _ => (Rd i c t).fun_mul (Rd i d t)).congr_deriv ?_
      simp only [Fin.sum_univ_three, n1, n2, n3, n4, n5, n6]; ring) t
    refine k.trans ?_
    simp only [R0, Fin.sum_univ_three]; fin_cases c <;> fin_cases d <;> simp
  have rows : ∀ i j t, ∑ c, R i c t * R j c t = if i = j then 1 else 0 := fun i j t => by
    have q : (Matrix.of fun i c => R i c t)ᵀ * (Matrix.of fun i c => R i c t) = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by ext c d; rw [Matrix.mul_apply, Matrix.one_apply]; exact cols c d t
    have q1 : (Matrix.of fun i c => R i c t) * (Matrix.of fun i c => R i c t)ᵀ = (1 : Matrix (Fin 3) (Fin 3) ℝ) := mul_eq_one_comm.1 q
    have q' := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) q1
    simp only [Matrix.mul_apply, Matrix.one_apply] at q'; exact q'
  -- the spin stands
  have sp : ∀ c t, ∑ i, m i * ω i t * R i c t = ∑ i, m i * ω i 0 * R i c 0 := fun c t => still (f := fun t => ∑ i, m i * ω i t * R i c t) (fun t => by
    have w : ∀ i, HasDerivAt (fun t => m i * ω i t) (ω (i + 2) t * (m (i + 1) * ω (i + 1) t) - ω (i + 1) t * (m (i + 2) * ω (i + 2) t)) t := fun i => by
      fin_cases i
      · exact ((h.first t).const_mul (m 0)).congr_deriv (by simp only [Fin.zero_eta, n1, n2]; field_simp)
      · exact ((h.second t).const_mul (m 1)).congr_deriv (by simp only [Fin.mk_one, n3, n4]; field_simp)
      · exact ((h.third t).const_mul (m 2)).congr_deriv (by simp only [Fin.reduceFinMk, n5, n6]; field_simp)
    refine (HasDerivAt.fun_sum fun i _ => (w i).fun_mul (Rd i c t)).congr_deriv ?_
    simp only [Fin.sum_univ_three, n1, n2, n3, n4, n5, n6]; ring) t
  obtain ⟨s, hs⟩ : ∃ s : Coord 3, s = fun c => ∑ i, m i * ω i 0 * R i c 0 := ⟨_, rfl⟩
  have go : ∀ T, going (fun u => ev u 0) T = ev 1 0 := fun T => by
    have l := line_d rest_smooth T
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · rw [ev_zero]; exact l.1
    · rw [ev_succ]; refine (l.2 i).trans ?_; simp [atRest]
  have ed : ∀ i k T, HasDerivAt (fun u => ev 0 (fun c => R i c u) k) (ev 0 (fun c => ω (i + 2) T * R (i + 1) c T - ω (i + 1) T * R (i + 2) c T) k) T := fun i k T => by
    refine Fin.cases ?_ (fun c => ?_) k
    · simp only [ev_zero]; exact hasDerivAt_const _ _
    · simp only [ev_succ]; exact Rd i c T
  refine ⟨fun _ => eta 4, univ, fun u => ev u 0, fun _ => ev 0 s, fun i T => ev 0 fun c => R i c T, flat_metric, isOpen_univ, fun _ => mem_univ _, flat_spins s, ?_⟩
  refine ⟨fun T => ?_, fun i T => differentiableAt_pi.2 fun k => (ed i k T).differentiableAt, fun i j T => ?_, fun i T => ?_, fun i T => ⟨0, ?_⟩, fun i T => ?_⟩
  · rw [go, pair_flat]; simp
  · rw [pair_flat, rows]; simp
  · rw [go, pair_flat]; simp
  · funext k
    simp only [carry, christoffel_const, zero_mul, Finset.sum_const_zero, add_zero, zero_smul, (ed i k T).deriv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine Fin.cases ?_ (fun c => ?_) k
    · simp only [ev_zero]; ring
    · simp only [ev_succ]
  · rw [pair_flat]
    have : ∀ c, s c = ∑ j, m j * ω j T * R j c T := fun c => by rw [hs]; exact (sp c T).symm
    simp only [this, zero_mul, neg_zero, zero_add, Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ j, ∑ c, m j * ω j T * R j c T * R i c T = m j * ω j T * if j = i then 1 else 0 := fun j => by rw [← rows j i T, Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    simp [this]
end flat

/-! ## 3. So it has the tennis racket theorem -/

section racket
variable {m : Fin 3 → ℝ} {ω : Fin 3 → ℝ → ℝ}

/-- **The falling tops are Euler's tops, all of them and no others.** -/
theorem falls_iff (hm : ∀ i, m i ≠ 0) : FallingTop m ω ↔ SpinningTop.Motion (m 0) (m 1) (m 2) (ω 0) (ω 1) (ω 2) := ⟨falling_top hm, top_falls hm⟩

theorem moments (h0 : 0 < m 0) (h1 : m 0 < m 1) (h2 : m 1 < m 2) (i : Fin 3) : m i ≠ 0 := by
  have a := h0.trans h1; have b := a.trans h2
  fin_cases i
  · exact h0.ne'
  · exact a.ne'
  · exact b.ne'

/-- **There is a falling body that turns over**: it starts as near as one likes to a steady spin about its middle axis, and ends as near as one likes to the reversed one. -/
theorem falling_racket (h0 : 0 < m 0) (h1 : m 0 < m 1) (h2 : m 1 < m 2) {w δ : ℝ} (hw : 0 < w) (hδ : 0 < δ) :
    ∃ ω : Fin 3 → ℝ → ℝ, FallingTop m ω ∧ dist (ω 0 0, ω 1 0, ω 2 0) (0, w, 0) < δ ∧ ∃ T > 0, ∀ t ≥ T, dist (ω 0 t, ω 1 t, ω 2 t) (0, -w, 0) < δ := by
  obtain ⟨x, y, z, M, a, b⟩ := SpinningTop.middle_unstable h0 h1 h2 hw hδ
  exact ⟨![x, y, z], top_falls (moments h0 h1 h2) M, a, b⟩

/-- **And every one off the level of its middle axis turns over again and again**: after one time `T` the spin about the middle axis and one of the others are reversed, and after `2T` all is as it was. -/
theorem falling_turns_over (h0 : 0 < m 0) (h1 : m 0 < m 1) (h2 : m 1 < m 2) (f : FallingTop m ω) (hD : SpinningTop.off (m 0) (m 1) (m 2) (ω 0 0) (ω 1 0) (ω 2 0) (m 1) ≠ 0) :
    ∃ T > 0, ∀ t, ω 1 (t + T) = -ω 1 t ∧ ((ω 0 (t + T) = ω 0 t ∧ ω 2 (t + T) = -ω 2 t) ∨ (ω 0 (t + T) = -ω 0 t ∧ ω 2 (t + T) = ω 2 t)) ∧ ∀ i, ω i (t + 2 * T) = ω i t := by
  have M := falling_top (moments h0 h1 h2) f
  have two : ∀ {T : ℝ} {i : Fin 3}, ((∀ t, ω i (t + T) = -ω i t) ∨ ∀ t, ω i (t + T) = ω i t) → ∀ t, ω i (t + 2 * T) = ω i t := fun h t => by
    rcases h with h | h <;> rw [two_mul, ← add_assoc, h, h]
    rw [neg_neg]
  rcases lt_or_gt_of_ne hD with hD | hD
  · obtain ⟨T, hT, k⟩ := (SpinningTop.half_period h0 h1 h2 M).2 hD
    refine ⟨T, hT, fun t => ⟨(k t).2.1, .inr ⟨(k t).1, (k t).2.2⟩, fun i => ?_⟩⟩
    fin_cases i
    · exact two (.inl fun t => (k t).1) t
    · exact two (.inl fun t => (k t).2.1) t
    · exact two (.inr fun t => (k t).2.2) t
  · obtain ⟨T, hT, k⟩ := (SpinningTop.half_period h0 h1 h2 M).1 hD
    refine ⟨T, hT, fun t => ⟨(k t).2.1, .inl ⟨(k t).1, (k t).2.2⟩, fun i => ?_⟩⟩
    fin_cases i
    · exact two (.inr fun t => (k t).1) t
    · exact two (.inl fun t => (k t).2.1) t
    · exact two (.inl fun t => (k t).2.2) t

/-- **Its energy of turning, the size of its spin, and so its curve are kept along the whole fall**, in whatever field. -/
theorem falling_keeps (hm : ∀ i, m i ≠ 0) (f : FallingTop m ω) (s t : ℝ) :
    SpinningTop.en (m 0) (m 1) (m 2) (ω 0 s) (ω 1 s) (ω 2 s) = SpinningTop.en (m 0) (m 1) (m 2) (ω 0 t) (ω 1 t) (ω 2 t) ∧ SpinningTop.mo (m 0) (m 1) (m 2) (ω 0 s) (ω 1 s) (ω 2 s) = SpinningTop.mo (m 0) (m 1) (m 2) (ω 0 t) (ω 1 t) (ω 2 t) ∧
      SpinningTop.legA (m 0) (m 1) (m 2) (ω 0 s) (ω 1 s) (ω 2 s) = SpinningTop.legA (m 0) (m 1) (m 2) (ω 0 t) (ω 1 t) (ω 2 t) ∧ SpinningTop.legB (m 0) (m 1) (m 2) (ω 0 s) (ω 1 s) (ω 2 s) = SpinningTop.legB (m 0) (m 1) (m 2) (ω 0 t) (ω 1 t) (ω 2 t) := by
  have M := falling_top hm f
  exact ⟨M.en_const (hm 0) (hm 1) (hm 2) s t, M.mo_const (hm 0) (hm 1) (hm 2) s t, M.legs_const (hm 0) (hm 1) (hm 2) s t⟩
end racket

/-- **Frobenius reads which axis a falling body keeps.** Let the moments be whole numbers `0 < a < b < c`, and `ℓ ≡ −1 (mod 4 |modulus|)` a prime that does not divide the spin `w`. Frobenius's sign on the curve of the steady spin is `−1` about the first and the last axis, and there every falling body that starts near stays near; it is `+1` about the middle one, and there every falling body that is not
on its level turns over again and again. -/
theorem falling_read {a b c w : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hw : 0 < w) {ℓ : ℕ} [Fact ℓ.Prime] (h : (ℓ : ZMod (4 * (SpinningTop.modulus a b c).natAbs)) = -1) (hl : ¬ (ℓ : ℤ) ∣ w) :
    (SpinningTop.frobSign ℓ a b c w 0 0 = -1 ∧ ∀ ε > 0, ∃ δ > 0, ∀ ω, FallingTop ![(a : ℝ), b, c] ω → dist (ω 0 0, ω 1 0, ω 2 0) ((w : ℝ), (0 : ℝ), (0 : ℝ)) < δ → ∀ t, dist (ω 0 t, ω 1 t, ω 2 t) ((w : ℝ), (0 : ℝ), (0 : ℝ)) < ε) ∧
      (SpinningTop.frobSign ℓ a b c 0 w 0 = 1 ∧ ∀ ω, FallingTop ![(a : ℝ), b, c] ω → SpinningTop.off (a : ℝ) b c (ω 0 0) (ω 1 0) (ω 2 0) b ≠ 0 → ∃ T > 0, ∀ t, ω 1 (t + T) = -ω 1 t) ∧
      (SpinningTop.frobSign ℓ a b c 0 0 w = -1 ∧ ∀ ε > 0, ∃ δ > 0, ∀ ω, FallingTop ![(a : ℝ), b, c] ω → dist (ω 2 0, ω 0 0, ω 1 0) ((w : ℝ), (0 : ℝ), (0 : ℝ)) < δ → ∀ t, dist (ω 2 t, ω 0 t, ω 1 t) ((w : ℝ), (0 : ℝ), (0 : ℝ)) < ε) := by
  obtain ⟨f1, f2, f3⟩ := SpinningTop.frobenius_reads_stability ha hab hbc h hl
  have r0 : (0 : ℝ) < a := by exact_mod_cast ha
  have r1 : (a : ℝ) < b := by exact_mod_cast hab
  have r2 : (b : ℝ) < c := by exact_mod_cast hbc
  have rw0 : (0 : ℝ) < w := by exact_mod_cast hw
  have mm : ∀ i, (![(a : ℝ), b, c] : Fin 3 → ℝ) i ≠ 0 := moments (m := ![(a : ℝ), b, c]) r0 r1 r2
  refine ⟨⟨f1, fun ε hε => ?_⟩, ⟨f2, fun ω f hD => ?_⟩, ⟨f3, fun ε hε => ?_⟩⟩
  · obtain ⟨δ, hδ, k⟩ := (SpinningTop.ends_stable r0 r1 r2 rw0 hε).1
    exact ⟨δ, hδ, fun ω f d => k _ _ _ (falling_top mm f) d⟩
  · obtain ⟨T, hT, k⟩ := falling_turns_over (m := ![(a : ℝ), b, c]) r0 r1 r2 f hD
    exact ⟨T, hT, fun t => (k t).1⟩
  · obtain ⟨δ, hδ, k⟩ := (SpinningTop.ends_stable r0 r1 r2 rw0 hε).2
    exact ⟨δ, hδ, fun ω f d => k _ _ _ (falling_top mm f) d⟩

end RH.PairWaves

end

#print axioms RH.PairWaves.falling_rate
#print axioms RH.PairWaves.falling_top
#print axioms RH.PairWaves.solves_all
#print axioms RH.PairWaves.turning
#print axioms RH.PairWaves.flat_spins
#print axioms RH.PairWaves.top_falls
#print axioms RH.PairWaves.falls_iff
#print axioms RH.PairWaves.falling_racket
#print axioms RH.PairWaves.falling_turns_over
#print axioms RH.PairWaves.falling_keeps
#print axioms RH.PairWaves.falling_read
