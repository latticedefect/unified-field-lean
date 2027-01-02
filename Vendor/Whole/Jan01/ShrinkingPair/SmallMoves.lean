import Vendor.Whole.Jan01.ShrinkingPair.Balanced

/-!
# A small charged body among bodies at rest: its exact path is a shortest line in a space of its own

Tom, 2027-01-01: "Let them move". In the field of `Balanced.lean` a small body with as much charge as mass hangs at rest at every place. Here it is given a push. No force holds it back or draws it in while it stands; what it feels, it feels because it moves.

`V` is the function of the bodies, `1 + Σ m_j/|x − x_j|`; all is by the small body's own clock, and nothing is assumed small but the body.

* **`work_kept`**: the energy of its motion for each unit of mass, `w = ṫ/V² − 1/V`, does not change.
* **`speed_law`**: the square of its momentum `P = V² ẋ` is `w V³ (2 + w V)`: zero without motion.
* **`push_law`**: its momentum changes at the rate `w (3 + 2 w V) ∇V`. **The pull is proportional to the energy of the motion**, and is towards the bodies.
* **`path_is_shortest`**: so its path is a geodesic of the space `V³ (2 + w V) (dx² + dy² + dz²)`, exactly, at every speed. For a slow body that is `V³ dx²` up to a factor.

**What it teaches.** Where pull and push cancel for bodies at rest, what is left is a pull on motion. And it is geometry again: not of space-time but of the places.

**Triviality check.** The equation of a charged body in the field (`ChargedFall`), its energy, and the normalisation of the clock. That slow bodies with `q = m` move on `V³ dx²` is the limit of Ferrell and Eardley's law for a small one (1987); the exact form is Maupertuis's principle.

**Not here.** What the small body does to the others, and the waves it sends. Two bodies of like size: `MergeOrPass.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.SmallMoves

open Filter Topology RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.KerrGeodesic RH.GravityLaw.Linearised RH.ShrinkingPair.Weyl RH.ShrinkingPair.StaticLight RH.ShrinkingPair.Balanced

local notation "pd" => coordPartial

/-! ## 1. Spaces with one length for all directions -/

/-- The metric `Ω (dx² + dy² + dz²)` of space. -/
def conf (Ω : Coord 3 → ℝ) : MetricField 3 := fun q => Matrix.diagonal fun _ => Ω q

section conf
variable {Ω : Coord 3 → ℝ} {y : ℝ → Coord 3} {s : ℝ}

theorem quad_conf (q v : Coord 3) : quad (conf Ω) q v = Ω q * ∑ i, v i ^ 2 := by
  simp only [quad, conf, dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem mom_conf (u : ℝ) (l : Fin 3) : mom (conf Ω) y u l = Ω (y u) * vel y u l := by simp only [mom, conf, Matrix.mulVec_diagonal]

theorem regular_conf {q : Coord 3} (h : DifferentiableAt ℝ Ω q) (h0 : Ω q ≠ 0) : RegularAt (conf Ω) q := by
  refine ⟨fun q => Matrix.isSymm_diagonal _, ?_, fun i j => ?_⟩
  · rw [conf, Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => h0
  · simp only [conf, Matrix.diagonal_apply]
    by_cases hij : i = j
    · simp only [if_pos hij]; exact h
    · simp only [if_neg hij]; exact differentiableAt_const _

/-- The geodesics of such a space, in momenta. -/
theorem geodesic_conf (h : DifferentiableAt ℝ Ω (y s)) (h0 : Ω (y s) ≠ 0) (hy : TwiceDiffAt y s) :
    IsGeodesicAt (conf Ω) y s ↔ ∀ l, HasDerivAt (fun u => Ω (y u) * vel y u l) (1 / 2 * (pd l Ω (y s) * ∑ i, vel y s i ^ 2)) s := by
  rw [isGeodesicAt_iff_momentum (regular_conf h h0) hy]
  refine forall_congr' fun l => ?_
  have e1 : (fun u => mom (conf Ω) y u l) = fun u => Ω (y u) * vel y u l := funext fun u => mom_conf u l
  have e2 : pd l (fun q => quad (conf Ω) q (vel y s)) (y s) = pd l Ω (y s) * ∑ i, vel y s i ^ 2 := by
    simp only [quad_conf]; exact coordPartial_mul_const _ _ _ _
  rw [e1, e2]

end conf

/-! ## 2. The small body -/

/-- The energy of the motion, for each unit of mass. -/
def work (V : Coord 3 → ℝ) (γ : ℝ → Coord 4) (t : ℝ) : ℝ := vel γ t 0 / V (space (γ t)) ^ 2 - (V (space (γ t)))⁻¹

/-- The momentum in space, for each unit of mass. -/
def drive (V : Coord 3 → ℝ) (γ : ℝ → Coord 4) (t : ℝ) (l : Fin 3) : ℝ := V (space (γ t)) ^ 2 * vel γ t l.succ

/-- A small body with as much charge as mass, by its own clock, in the places `W`. -/
structure Small (V : Coord 3 → ℝ) (W : Set (Coord 3)) (γ : ℝ → Coord 4) : Prop where
  inside : ∀ t, space (γ t) ∈ W
  twice : ∀ t, TwiceDiffAt γ t
  law : ChargedFall (rest V) (volt V) 1 γ
  clock : ∀ t, quad (rest V) (γ t) (vel γ t) = -1

section small
variable {V : Coord 3 → ℝ} {W : Set (Coord 3)} {γ : ℝ → Coord 4}

theorem exp_bal {q : Coord 4} (h0 : 0 < V (space q)) : Real.exp (2 * bal V 0 q) = (V (space q) ^ 2)⁻¹ ∧ ∀ l : Fin 3, Real.exp (2 * bal V l.succ q) = V (space q) ^ 2 := by
  have h1 := exp_two (V := V) (p := q) h0
  constructor
  · have : 2 * bal V 0 q = -(2 * static (fun y => Real.log (V y)) q) := by rw [bal_eq]; simp [sig]
    rw [this, Real.exp_neg, h1]
  · intro l
    have : 2 * bal V l.succ q = 2 * static (fun y => Real.log (V y)) q := by rw [bal_eq]; simp [sig]
    rw [this, h1]

theorem sgn_succ (l : Fin 3) : sgn l.succ = 1 := by fin_cases l <;> rfl

theorem quad_rest {q : Coord 4} (v : Coord 4) : quad (rest V) q v = -(v 0 ^ 2 * Real.exp (2 * bal V 0 q)) + ∑ l : Fin 3, v l.succ ^ 2 * Real.exp (2 * bal V l.succ q) := by
  simp only [quad, rest, diagExp, dotProduct, Matrix.mulVec_diagonal]
  rw [Fin.sum_univ_succ]
  congr 1
  · show v 0 * (sgn 0 * Real.exp (2 * bal V 0 q) * v 0) = _
    rw [show sgn 0 = -1 from rfl]; ring
  · exact Finset.sum_congr rfl fun l _ => by rw [sgn_succ]; ring

theorem mom_rest (t : ℝ) (h0 : 0 < V (space (γ t))) : mom (rest V) γ t 0 = -(vel γ t 0 / V (space (γ t)) ^ 2) ∧ ∀ l : Fin 3, mom (rest V) γ t l.succ = drive V γ t l := by
  obtain ⟨e0, e1⟩ := exp_bal (V := V) (q := γ t) h0
  constructor
  · simp only [mom, rest, diagExp, Matrix.mulVec_diagonal, e0]
    rw [show sgn 0 = -1 from rfl]; ring
  · intro l
    simp only [mom, rest, diagExp, Matrix.mulVec_diagonal, e1, sgn_succ, drive, one_mul]

/-- The slope of the metric along space, on a velocity `v`. -/
theorem grad_rest {q : Coord 4} (hV : ContDiffAt ℝ 2 V (space q)) (h0 : 0 < V (space q)) (v : Coord 4) (l : Fin 3) :
    pd l.succ (fun q => quad (rest V) q v) q = 2 * pd l V (space q) * (v 0 ^ 2 / V (space q) ^ 3 + V (space q) * ∑ i : Fin 3, v i.succ ^ 2) := by
  have hd := fun i => ((smooth_bal hV h0 i).differentiableAt (by norm_num)).const_mul 2
  obtain ⟨e0, e1⟩ := exp_bal (V := V) (q := q) h0
  have t0 : pd l.succ (fun q => v 0 ^ 2 * Real.exp (2 * bal V 0 q)) q = -(2 * v 0 ^ 2 * pd l V (space q) / V (space q) ^ 3) := by
    rw [coordPartial_const_mul, coordPartial_exp (hd 0), coordPartial_const_mul, pd_bal, D_succ hV h0, e0, show sig 0 = -1 from rfl]
    have := h0.ne'
    field_simp
  have ti : ∀ i : Fin 3, pd l.succ (fun q => v i.succ ^ 2 * Real.exp (2 * bal V i.succ q)) q = 2 * v i.succ ^ 2 * (V (space q) * pd l V (space q)) := fun i => by
    have si : sig i.succ = 1 := by rw [sig, if_neg (Fin.succ_ne_zero i)]
    rw [coordPartial_const_mul, coordPartial_exp (hd i.succ), coordPartial_const_mul, pd_bal, D_succ hV h0, e1, si]
    have := h0.ne'
    field_simp
  have e : (fun q => quad (rest V) q v) = fun q => -(v 0 ^ 2 * Real.exp (2 * bal V 0 q)) + ∑ i : Fin 3, v i.succ ^ 2 * Real.exp (2 * bal V i.succ q) := funext fun q => quad_rest v
  have d0 : DifferentiableAt ℝ (fun q => v 0 ^ 2 * Real.exp (2 * bal V 0 q)) q := ((hd 0).exp).const_mul _
  have di : ∀ i ∈ (Finset.univ : Finset (Fin 3)), DifferentiableAt ℝ (fun q => v i.succ ^ 2 * Real.exp (2 * bal V i.succ q)) q := fun i _ => ((hd i.succ).exp).const_mul _
  rw [e, coordPartial_add d0.fun_neg (DifferentiableAt.fun_sum di), coordPartial_neg, coordPartial_sum _ di, t0]
  simp only [ti]
  rw [Finset.mul_sum]
  have : ∀ i : Fin 3, 2 * v i.succ ^ 2 * (V (space q) * pd l V (space q)) = 2 * pd l V (space q) * (V (space q) * v i.succ ^ 2) := fun i => by ring
  simp only [this, ← Finset.mul_sum]
  ring

/-- What the field of the charges does to a velocity. -/
theorem slope_sum {q : Coord 4} (hV : ContDiffAt ℝ 2 V (space q)) (h0 : 0 < V (space q)) (v : Coord 4) :
    (∑ a, StaticLight.slope (volt V) q 0 a * v a = ∑ i : Fin 3, pd i V (space q) / V (space q) ^ 2 * v i.succ) ∧ ∀ l : Fin 3, ∑ a, StaticLight.slope (volt V) q l.succ a * v a = -(pd l V (space q) / V (space q) ^ 2 * v 0) := by
  have hn := h0.ne'
  have p : ∀ i : Fin 3, pd i.succ (volt V) q = -(pd i V (space q) / V (space q) ^ 2) := fun i => by rw [pd_volt hV h0, D_succ hV h0]; field_simp
  constructor
  · rw [Fin.sum_univ_succ]
    have s0 : StaticLight.slope (volt V) q 0 0 = 0 := by rw [StaticLight.slope]; exact sub_self _
    rw [s0, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [StaticLight.slope, if_neg (Fin.succ_ne_zero i), if_pos rfl, p]; ring
  · intro l
    rw [Fin.sum_univ_succ]
    have s0 : StaticLight.slope (volt V) q l.succ 0 = -(pd l V (space q) / V (space q) ^ 2) := by rw [StaticLight.slope, if_pos rfl, if_neg (Fin.succ_ne_zero l), sub_zero, p]
    have si : ∀ i : Fin 3, StaticLight.slope (volt V) q l.succ i.succ = 0 := fun i => by rw [StaticLight.slope, if_neg (Fin.succ_ne_zero i), if_neg (Fin.succ_ne_zero l), sub_self]
    simp only [s0, si, zero_mul, Finset.sum_const_zero, add_zero]; ring

variable (hW : IsOpen W) (hV : ∀ y ∈ W, ContDiffAt ℝ 2 V y) (h0 : ∀ y ∈ W, 0 < V y) (h : Small V W γ)

/-- The path in space and its speed. -/
theorem path_deriv (h : Small V W γ) (t : ℝ) (i : Fin 3) : HasDerivAt (fun t => space (γ t) i) (vel γ t i.succ) t := ((h.twice t).1 i.succ).hasDerivAt

include hV h0 h in
theorem V_deriv (t : ℝ) : HasDerivAt (fun t => V (space (γ t))) (∑ i, pd i V (space (γ t)) * vel γ t i.succ) t := by
  have h1 := hasDerivAt_along (γ := fun t => space (γ t)) ((hV _ (h.inside t)).differentiableAt (by norm_num)) fun i => (path_deriv h t i).differentiableAt
  refine h1.congr_deriv (Finset.sum_congr rfl fun i _ => ?_)
  rw [vel, (path_deriv h t i).deriv]

include hW hV h0 h in
/-- **The energy of the motion does not change.** -/
theorem work_deriv (t : ℝ) : HasDerivAt (work V γ) 0 t := by
  have hp := h0 _ (h.inside t)
  have v2 := hV _ (h.inside t)
  have l0 := h.law t 0
  have hs : Static fun q => quad (rest V) q (vel γ t) := fun q s => by simp only [quad_rest, bal, static_static _ q s]
  rw [hs.pd_zero, (slope_sum v2 hp _).1] at l0
  have hi := (V_deriv hV h0 h t).inv hp.ne'
  have e : work V γ = fun u => -mom (rest V) γ u 0 - (V (space (γ u)))⁻¹ := funext fun u => by rw [(mom_rest u (h0 _ (h.inside u))).1, work]; ring
  rw [e]
  refine (l0.neg.sub hi).congr_deriv ?_
  simp only [mul_zero, zero_add, one_mul, Finset.sum_div, ← Finset.sum_neg_distrib]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  have := hp.ne'
  field_simp
  ring

include hW hV h0 h in
theorem work_kept (s t : ℝ) : work V γ s = work V γ t :=
  is_const_of_deriv_eq_zero (fun t => (work_deriv hW hV h0 h t).differentiableAt) (fun t => (work_deriv hW hV h0 h t).deriv) s t

include h0 h in
/-- The rate of the far clock. -/
theorem rate_law (t : ℝ) : vel γ t 0 = V (space (γ t)) * (1 + work V γ t * V (space (γ t))) := by
  have hn := (h0 _ (h.inside t)).ne'
  rw [work]; field_simp; ring

include h0 h in
/-- **The square of the momentum**: none without motion. -/
theorem speed_law (t : ℝ) : ∑ l, drive V γ t l ^ 2 = work V γ t * (V (space (γ t)) ^ 3 * (2 + work V γ t * V (space (γ t)))) := by
  have hp := h0 _ (h.inside t)
  have hn := hp.ne'
  have c := h.clock t
  obtain ⟨e0, e1⟩ := exp_bal (V := V) (q := γ t) hp
  rw [quad_rest, e0] at c
  simp only [e1] at c
  rw [rate_law h0 h t] at c
  have e : ∑ l, drive V γ t l ^ 2 = V (space (γ t)) ^ 2 * ∑ l : Fin 3, vel γ t l.succ ^ 2 * V (space (γ t)) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [drive]; ring
  have c2 : ∑ l : Fin 3, vel γ t l.succ ^ 2 * V (space (γ t)) ^ 2 = (1 + work V γ t * V (space (γ t))) ^ 2 - 1 := by
    have : (V (space (γ t)) * (1 + work V γ t * V (space (γ t)))) ^ 2 * (V (space (γ t)) ^ 2)⁻¹ = (1 + work V γ t * V (space (γ t))) ^ 2 := by field_simp
    rw [this] at c; linarith
  rw [e, c2]; ring

include hV h0 h in
/-- **The pull on the motion**: the momentum changes at the rate `w (3 + 2 w V) ∇V`. -/
theorem push_law (t : ℝ) (l : Fin 3) : HasDerivAt (fun u => drive V γ u l) (work V γ t * (3 + 2 * (work V γ t * V (space (γ t)))) * pd l V (space (γ t))) t := by
  have hp := h0 _ (h.inside t)
  have hn := hp.ne'
  have v2 := hV _ (h.inside t)
  have l1 := h.law t l.succ
  have e : (fun u => mom (rest V) γ u l.succ) = fun u => drive V γ u l := funext fun u => (mom_rest u (h0 _ (h.inside u))).2 l
  rw [e, grad_rest v2 hp, (slope_sum v2 hp _).2] at l1
  refine l1.congr_deriv ?_
  have sp := speed_law h0 h t
  have e2 : ∑ l, drive V γ t l ^ 2 = V (space (γ t)) ^ 4 * ∑ i : Fin 3, vel γ t i.succ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by rw [drive]; ring
  rw [e2] at sp
  have e3 : V (space (γ t)) * ∑ i : Fin 3, vel γ t i.succ ^ 2 = work V γ t * (2 + work V γ t * V (space (γ t))) := by
    have : V (space (γ t)) ^ 3 * (V (space (γ t)) * ∑ i : Fin 3, vel γ t i.succ ^ 2) = V (space (γ t)) ^ 3 * (work V γ t * (2 + work V γ t * V (space (γ t)))) := by linear_combination sp
    exact mul_left_cancel₀ (pow_ne_zero 3 hn) this
  rw [e3, rate_law h0 h t]
  field_simp
  ring

/-- The space in which the path of a body with the energy `w` is a shortest line. -/
def room (V : Coord 3 → ℝ) (w : ℝ) (q : Coord 3) : ℝ := V q ^ 3 * (2 + w * V q)

theorem room_slope {q : Coord 3} (hd : DifferentiableAt ℝ V q) (w : ℝ) (l : Fin 3) : pd l (room V w) q = 2 * V q ^ 2 * (3 + 2 * (w * V q)) * pd l V q := by
  have h1 : DifferentiableAt ℝ (fun q => V q ^ 3) q := hd.pow 3
  have h2 : DifferentiableAt ℝ (fun q => 2 + w * V q) q := (hd.const_mul w).const_add 2
  have e : room V w = fun q => V q ^ 3 * (2 + w * V q) := rfl
  rw [e, coordPartial_mul h1 h2, coordPartial_pow hd, coordPartial_add (differentiableAt_const _) (hd.const_mul w), coordPartial_const, coordPartial_const_mul]
  push_cast; ring

include hW hV h0 h in
/-- **The exact path of the small body is a geodesic of the space `V³ (2 + w V) (dx² + dy² + dz²)`**, `w` the energy of its motion. `g` is the length by which the line is measured out: it runs at the rate `1/(V (2 + w V))` of the body's clock. -/
theorem path_is_shortest {w : ℝ} (hw : ∀ t, work V γ t = w) (w0 : 0 ≤ w) {I : Set ℝ} (hI : IsOpen I) {g : ℝ → ℝ} (hg : ∀ s ∈ I, HasDerivAt g (V (space (γ (g s))) * (2 + w * V (space (γ (g s)))))⁻¹ s) {s : ℝ} (hs : s ∈ I) :
    TwiceDiffAt (fun s => space (γ (g s))) s ∧ IsGeodesicAt (conf (room V w)) (fun s => space (γ (g s))) s ∧ quad (conf (room V w)) (space (γ (g s))) (vel (fun s => space (γ (g s))) s) = w := by
  set y : ℝ → Coord 3 := fun s => space (γ (g s)) with hydef
  have pos : ∀ s, 0 < V (y s) := fun s => h0 _ (h.inside _)
  have rate : ∀ s, 0 < V (y s) * (2 + w * V (y s)) := fun s => mul_pos (pos s) (by have := mul_nonneg w0 (pos s).le; linarith)
  have room0 : ∀ s, room V w (y s) = V (y s) ^ 2 * (V (y s) * (2 + w * V (y s))) := fun s => by rw [room]; ring
  have dy : ∀ s ∈ I, ∀ i, HasDerivAt (fun s => y s i) (drive V γ (g s) i / room V w (y s)) s := fun s hs i => by
    refine ((path_deriv h (g s) i).comp s (hg s hs)).congr_deriv ?_
    have h1 := (pos s).ne'
    have h2 := (rate s).ne'
    rw [room0, drive]
    show vel γ (g s) i.succ * (V (y s) * (2 + w * V (y s)))⁻¹ = V (y s) ^ 2 * vel γ (g s) i.succ / (V (y s) ^ 2 * (V (y s) * (2 + w * V (y s))))
    rw [mul_div_mul_left _ _ (pow_ne_zero 2 h1)]; rfl
  have vy : ∀ s ∈ I, ∀ i, vel y s i = drive V γ (g s) i / room V w (y s) := fun s hs i => (dy s hs i).deriv
  have dP : ∀ i, HasDerivAt (fun s => drive V γ (g s) i) (w * (3 + 2 * (w * V (y s))) * pd i V (y s) * (V (y s) * (2 + w * V (y s)))⁻¹) s := fun i => by
    have h1 := (push_law hV h0 h (g s) i).comp s (hg s hs)
    rw [hw] at h1; exact h1
  have dV : DifferentiableAt ℝ V (y s) := (hV _ (h.inside (g s))).differentiableAt (by norm_num)
  have dR : DifferentiableAt ℝ (room V w) (y s) := (dV.pow 3).mul ((dV.const_mul w).const_add 2)
  have R0 : room V w (y s) ≠ 0 := by rw [room0]; exact mul_ne_zero (pow_ne_zero 2 (pos s).ne') (rate s).ne'
  have dRy : DifferentiableAt ℝ (fun s => room V w (y s)) s := (hasDerivAt_along dR fun i => (dy s hs i).differentiableAt).differentiableAt
  have tw : TwiceDiffAt y s := by
    refine ⟨fun i => (dy s hs i).differentiableAt, fun i => ?_⟩
    have e : (fun u => vel y u i) =ᶠ[𝓝 s] fun u => drive V γ (g u) i / room V w (y u) := by filter_upwards [hI.mem_nhds hs] with u hu using vy u hu i
    exact ((dP i).differentiableAt.fun_div dRy R0).congr_of_eventuallyEq e
  have sq : ∑ i, vel y s i ^ 2 = w / room V w (y s) := by
    have h1 := speed_law h0 h (g s)
    rw [hw] at h1
    have h2 : ∑ i, vel y s i ^ 2 = (∑ i, drive V γ (g s) i ^ 2) / room V w (y s) ^ 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by rw [vy s hs, div_pow]
    rw [h2, h1]
    show w * room V w (y s) / room V w (y s) ^ 2 = _
    field_simp
  refine ⟨tw, (geodesic_conf dR R0 tw).2 fun l => ?_, ?_⟩
  · have e : (fun u => room V w (y u) * vel y u l) =ᶠ[𝓝 s] fun u => drive V γ (g u) l := by
      filter_upwards [hI.mem_nhds hs] with u hu
      have : room V w (y u) ≠ 0 := by rw [room0]; exact mul_ne_zero (pow_ne_zero 2 (pos u).ne') (rate u).ne'
      rw [vy u hu]; field_simp
    refine ((dP l).congr_of_eventuallyEq e).congr_deriv ?_
    rw [sq, room_slope dV, room0]
    have h1 := (pos s).ne'
    have h2 : 2 + w * V (y s) ≠ 0 := by have := mul_nonneg w0 (pos s).le; positivity
    field_simp
  · show quad (conf (room V w)) (y s) (vel y s) = w
    rw [quad_conf, sq]; field_simp

end small

end RH.ShrinkingPair.SmallMoves

end

#print axioms RH.ShrinkingPair.SmallMoves.work_kept
#print axioms RH.ShrinkingPair.SmallMoves.speed_law
#print axioms RH.ShrinkingPair.SmallMoves.push_law
#print axioms RH.ShrinkingPair.SmallMoves.path_is_shortest
