import Vendor.Whole.Jan01.PairWaves.FreeBody
import Vendor.Whole.Jan01.PairWaves.FallsNext
import Vendor.Whole.Jan01.PairWaves.FromEinstein

/-!
# A body with a field of its own moves by the action of two bodies

Tom, 2027-01-02: "Derive it". The whole way, from Einstein's vacuum equations outside a body to the action of two bodies (`FromEinstein.lean`, join 979).

* `lightL`: the action of a light body in the field of slow bodies. **`light_obeys`**, **`two_numbers`**: the law of that action, and that of the two-body action `twoL`, in numbers: a momentum that changes at a given rate.
* `OwnFall G ε X t`: at the time `t` the path `X` is that of a small body with a field of its own (`SmallBody`) in the metric `G`, by the clock of slow bodies. **`falls_acc`**: then its acceleration is that of free fall in `G`. `residual_clock`: a change of the clock adds only what goes along the path.
* `Follows`: metrics that are `slowMetric` up to what the first order beyond Newton does not see. The exact metric of the other body can be such a one; it need not be `slowMetric` itself. **`follows_next`**: free fall in them has Newton's acceleration and `ε² nextAcc`.
* `act_start`: accelerations that obey the action go to Newton's.
* **`own_field_law`**: a body with a field of its own in the field of the other, and a body that obeys the action of two bodies with the numbers `3/2, −7/2, −1/2, 0, 1/2`, at one place with one velocity, have one acceleration up to `o(ε²)`.

**What it teaches.** With `from_einstein` the way from the field equations to the action has no law of motion in it: the field of the other comes from the vacuum equations, its weight from its being a hole, and the motion in that field from the vacuum equations once more.

**Put in.** What `SmallBody` has (`FreeBody.lean`): the body's own field to the first order in its mass, no spin, no shape. That the field of the other is `slowMetric` with its number `massNext`, up to `Follows`.
**What it is not.** A solution of Einstein's equations for the two bodies over a long time. The second correction.
**Triviality check.** Einstein, Infeld and Hoffmann (1938). New in the tree is that the two halves are joined with no dropped term.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Set Filter Topology RH.ShrinkingPair RH.ColeyProblems RH.GravityLaw RH.GravityLaw.Linearised RH.GravityLaw.Calculus
open scoped InnerProductSpace ContDiff

/-! ## 1. The law of motion of a light body, in numbers -/

/-- The action of a light body in the field of slow bodies, per mass: Newton's, and `η` times the limit of `light_action`. -/
def lightL (U ψ : Coord 4 → ℝ) (V : Fin 4 → Coord 4 → ℝ) (η t : ℝ) (x w : E3) : ℝ :=
  dot3 w w / 2 + U (at' t x) + η * (dot3 w w ^ 2 / 8 + 3 / 2 * U (at' t x) * dot3 w w - 4 * (V 1 (at' t x) * w 0 + V 2 (at' t x) * w 1 + V 3 (at' t x) * w 2) - U (at' t x) ^ 2 / 2 + ψ (at' t x))

section light
variable {U ψ : Coord 4 → ℝ} {V : Fin 4 → Coord 4 → ℝ} {ε t : ℝ}

theorem light_push (x w d : E3) : HasDerivAt (fun h : ℝ => lightL U ψ V (ε ^ 2) t x (w + h • d)) (d 0 * actMom U V ε (at' 1 w) (at' t x) 1 + d 1 * actMom U V ε (at' 1 w) (at' t x) 2 + d 2 * actMom U V ε (at' 1 w) (at' t x) 3) 0 := by
  have c : ∀ i, HasDerivAt (fun h : ℝ => w i + h * d i) (d i) 0 := fun i => by simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (d i)).const_add (w i)
  have s := (((c 0).fun_mul (c 0)).fun_add ((c 1).fun_mul (c 1))).fun_add ((c 2).fun_mul (c 2))
  have l := (((c 0).const_mul (V 1 (at' t x))).fun_add ((c 1).const_mul (V 2 (at' t x)))).fun_add ((c 2).const_mul (V 3 (at' t x)))
  have r := ((s.div_const 2).add_const (U (at' t x))).fun_add ((((((s.fun_pow 2).div_const 8).fun_add (s.const_mul (3 / 2 * U (at' t x)))).fun_sub (l.const_mul 4)).sub_const (U (at' t x) ^ 2 / 2)).add_const (ψ (at' t x)) |>.const_mul (ε ^ 2))
  refine (r.congr_deriv ?_)
  simp [actMom, at']; ring

theorem place_d {f : Coord 4 → ℝ} {x : E3} (hf : DifferentiableAt ℝ f (at' t x)) (d : E3) : HasDerivAt (fun h : ℝ => f (at' t (x + h • d))) (d 0 * coordPartial 1 f (at' t x) + d 1 * coordPartial 2 f (at' t x) + d 2 * coordPartial 3 f (at' t x)) 0 := by
  have c : ∀ i, HasDerivAt (fun h : ℝ => x i + h * d i) (d i) 0 := fun i => by simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (d i)).const_add (x i)
  have dd : ∀ k, HasDerivAt (fun h : ℝ => at' t (x + h • d) k) (at' 0 d k) 0 := fun k => by
    fin_cases k
    · exact hasDerivAt_const _ _
    · exact c 0
    · exact c 1
    · exact c 2
  have e : at' t (x + (0 : ℝ) • d) = at' t x := by rw [zero_smul, add_zero]
  have := Covariance.hasDerivAt_along (f := f) (γ := fun h : ℝ => at' t (x + h • d)) (t := 0) (by rw [e]; exact hf) (differentiableAt_pi.2 fun k => (dd k).differentiableAt)
  refine this.congr_deriv ?_
  simp only [fun k => (dd k).deriv, Fin.sum_univ_four, e]; simp [at']

theorem light_slope {x : E3} (hU : DifferentiableAt ℝ U (at' t x)) (hψ : DifferentiableAt ℝ ψ (at' t x)) (hV : ∀ i, DifferentiableAt ℝ (V i) (at' t x)) (w d : E3) :
    HasDerivAt (fun h : ℝ => lightL U ψ V (ε ^ 2) t (x + h • d) w) (d 0 * actSlope U ψ V ε (at' 1 w) (at' t x) 1 + d 1 * actSlope U ψ V ε (at' 1 w) (at' t x) 2 + d 2 * actSlope U ψ V ε (at' 1 w) (at' t x) 3) 0 := by
  have u := place_d hU d; have p := place_d hψ d; have v := fun i => place_d (hV i) d
  have e : at' t (x + (0 : ℝ) • d) = at' t x := by rw [zero_smul, add_zero]
  have l := (((v 1).mul_const (w 0)).fun_add ((v 2).mul_const (w 1))).fun_add ((v 3).mul_const (w 2))
  have r := (u.const_add (dot3 w w / 2)).fun_add ((((((u.const_mul (3 / 2)).mul_const (dot3 w w)).const_add (dot3 w w ^ 2 / 8)).fun_sub (l.const_mul 4)).fun_sub ((u.fun_pow 2).div_const 2)).fun_add p |>.const_mul (ε ^ 2))
  refine r.congr_deriv ?_
  rw [e]; simp [actSlope, at', dot3]; ring

/-- **The law of motion of the action of a light body, in numbers**: the momentum `actMom` changes at the rate `actSlope`. -/
theorem light_obeys {q v : ℝ → E3} {a : E3} (dq : ∀ s, HasDerivAt q (v s) s) (dv : HasDerivAt v a t) (hU : DifferentiableAt ℝ U (at' t (q t))) (hψ : DifferentiableAt ℝ ψ (at' t (q t))) (hV : ∀ i, DifferentiableAt ℝ (V i) (at' t (q t))) :
    Obeys (lightL U ψ V (ε ^ 2)) q v t ↔ ∀ i, i ≠ 0 → actRate U V ε (at' 1 (v t)) (at' 0 a) (at' t (q t)) i = actSlope U ψ V ε (at' 1 (v t)) (at' t (q t)) i := by
  have R := act_rate (U := U) (V := V) (ε := ε) (t := t) (x := fun s => at' s (q s)) (v := fun s => at' 1 (v s)) (a := at' 0 a) (fun s => rfl)
    (fun s i hi => by
      fin_cases i
      · exact absurd rfl hi
      · exact e3_d (dq s) 0
      · exact e3_d (dq s) 1
      · exact e3_d (dq s) 2)
    (fun i => by
      fin_cases i
      · exact hasDerivAt_const _ _
      · exact e3_d dv 0
      · exact e3_d dv 1
      · exact e3_d dv 2) hU hV
  constructor
  · intro H
    have one : ∀ j : Fin 3, actRate U V ε (at' 1 (v t)) (at' 0 a) (at' t (q t)) j.succ = actSlope U ψ V ε (at' 1 (v t)) (at' t (q t)) j.succ := fun j => by
      obtain ⟨P, hP, F, hF, hPF⟩ := H (EuclideanSpace.single j 1)
      have eP : P = fun s => actMom U V ε (at' 1 (v s)) (at' s (q s)) j.succ := funext fun s => ((hP s).unique (light_push _ _ _)).trans (by fin_cases j <;> simp)
      have eF : F = actSlope U ψ V ε (at' 1 (v t)) (at' t (q t)) j.succ := (hF.unique (light_slope hU hψ hV _ _)).trans (by fin_cases j <;> simp)
      rw [eP] at hPF; rw [← eF]; exact (R j.succ).unique hPF
    intro i hi
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
    exact one j
  · intro H w
    refine ⟨_, fun s => light_push _ _ w, _, light_slope hU hψ hV _ w, ?_⟩
    refine ((((R 1).const_mul (w 0)).fun_add ((R 2).const_mul (w 1))).fun_add ((R 3).const_mul (w 2))).congr_deriv ?_
    rw [H 1 (by decide), H 2 (by decide), H 3 (by decide)]

/-- Two actions that are one, but for a factor and what neither the velocity nor the place near by changes, have one law. -/
theorem obeys_of {L L' : ℝ → E3 → E3 → ℝ} {q v : ℝ → E3} {c : ℝ} (h1 : ∀ s, ∃ k, ∀ w, L s (q s) w = c * L' s (q s) w + k) (h2 : ∀ᶠ x in 𝓝 (q t), L t x (v t) = c * L' t x (v t)) (H : Obeys L' q v t) : Obeys L q v t := by
  intro w
  obtain ⟨P, hP, F, hF, hPF⟩ := H w
  refine ⟨fun s => c * P s, fun s => ?_, c * F, ?_, hPF.const_mul c⟩
  · obtain ⟨k, hk⟩ := h1 s
    exact (((hP s).const_mul c).add_const k).congr_of_eventuallyEq (.of_forall fun h => hk _)
  · have t0 : Tendsto (fun h : ℝ => q t + h • w) (𝓝 0) (𝓝 (q t)) := by
      have : Continuous fun h : ℝ => q t + h • w := by fun_prop
      simpa using this.tendsto 0
    exact (hF.const_mul c).congr_of_eventuallyEq (t0.eventually h2)

theorem obeys_congr {L L' : ℝ → E3 → E3 → ℝ} {q v : ℝ → E3} {c : ℝ} (hc : c ≠ 0) (h1 : ∀ s, ∃ k, ∀ w, L s (q s) w = c * L' s (q s) w + k) (h2 : ∀ᶠ x in 𝓝 (q t), L t x (v t) = c * L' t x (v t)) : Obeys L q v t ↔ Obeys L' q v t :=
  ⟨obeys_of (c := c⁻¹) (fun s => by obtain ⟨k, hk⟩ := h1 s; exact ⟨-(c⁻¹ * k), fun w => by rw [hk]; field_simp; ring⟩) (h2.mono fun x hx => by rw [hx]; field_simp), obeys_of h1 h2⟩

end light

/-- **The law of the two-body action, in numbers.** The path `Y` of a body of the mass `m₀` obeys `twoL` with a body of the mass `m₁` on the path `q₁` exactly when its momentum changes at the rate `actSlope` in the field of the other. `μ` is any number of the other that is at the time `t` what the hole fixes. -/
theorem two_numbers {m₀ m₁ ε t : ℝ} {Y Y' q₁ v₁ a₁ : ℝ → E3} {b : E3} {μ : ℝ → ℝ} (hm : m₀ ≠ 0) (s1 : ContDiff ℝ ∞ fun t => (q₁ t : Coord 3)) (hμ : ContDiff ℝ ∞ μ) (d1 : ∀ s, HasDerivAt q₁ (v₁ s) s) (e1 : ∀ s, HasDerivAt v₁ (a₁ s) s)
    (dY : ∀ s, HasDerivAt Y (Y' s) s) (ddY : HasDerivAt Y' b t) (apart : ∀ s, Y s ≠ q₁ s) (now : μ t = m₁ * (3 / 2 * ‖v₁ t‖ ^ 2 - m₀ * ‖Y t - q₁ t‖⁻¹)) :
    Obeys (twoL m₀ m₁ (ε ^ 2) q₁ v₁) Y Y' t ↔ ∀ i, i ≠ 0 → actRate (bodyU m₁ fun t => q₁ t) (bodyV m₁ fun t => q₁ t) ε (at' 1 (Y' t)) (at' 0 b) (at' t (Y t)) i =
      actSlope (bodyU m₁ fun t => q₁ t) (bodyR m₁ μ fun t => q₁ t) (bodyV m₁ fun t => q₁ t) ε (at' 1 (Y' t)) (at' t (Y t)) i := by
  have fn : far2 (fun t => (q₁ t : Coord 3)) (at' t (Y t)) ≠ 0 := by rw [(far_at q₁ t (Y t)).1]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (apart t)))
  have sm := body_smooth (m := m₁) s1 hμ fn
  rw [first_body apart dY d1 e1, ← light_obeys dY ddY (sm.1.differentiableAt (by simp)) (sm.2.1.differentiableAt (by simp)) fun i => (sm.2.2 i).differentiableAt (by simp)]
  have key : ∀ s (x w : E3), x ≠ q₁ s → soloL m₀ m₁ (ε ^ 2) Y q₁ v₁ a₁ s x w = m₀ * lightL (bodyU m₁ fun t => q₁ t) (bodyR m₁ μ fun t => q₁ t) (bodyV m₁ fun t => q₁ t) (ε ^ 2) s x w +
      m₀ * ε ^ 2 * ((m₁ * (3 / 2 * ‖v₁ s‖ ^ 2 - m₀ * ‖Y s - q₁ s‖⁻¹) - μ s) * ‖x - q₁ s‖⁻¹) := fun s x w hx => by
    have n := nextL_field (m₁ := m₁) (μ := μ) s1 d1 e1 hx w
    have u : bodyU m₁ (fun t => (q₁ t : Coord 3)) (at' s x) = m₁ * ‖x - q₁ s‖⁻¹ := by rw [bodyU, (far_at q₁ s x).2]
    rw [lightL, n, u, soloL, (norm_dot w).1]; simp only [nextL]; ring
  refine obeys_congr hm (fun s => ⟨_, fun w => key s (Y s) w (apart s)⟩) ?_
  have o : ∀ᶠ x in 𝓝 (Y t), x ≠ q₁ t := isOpen_ne.mem_nhds (apart t)
  filter_upwards [o] with x hx
  rw [key t x _ hx, now]; ring

/-! ## 2. A body with a field of its own, by the clock of slow bodies -/

/-- **The path `X` is at the time `t` that of a small body with a field of its own in the metric `G` of the others**: in the coordinates `φ` of one who falls freely there it is the path of a `SmallBody`, with a clock `θ` of its own. -/
def OwnFall (G : MetricField 4) (ε : ℝ) (X : ℝ → E3) (t : ℝ) : Prop :=
  ∃ (φ : Coord 4 → Coord 4) (A B : Set (Coord 4)) (h : MetricField 4) (z : ℝ → Coord 3) (m : ℝ) (θ : ℝ → ℝ), Covariance.IsLocalChange φ A B ∧ Covariance.IsMetricOn G B ∧ (0 : Coord 4) ∈ A ∧ SmallBody (pullback φ G) h z m ∧ m ≠ 0 ∧
    ContDiffAt ℝ 2 θ (t / ε) ∧ θ (t / ε) = 0 ∧ slowPath ε (fun s => at' s (X s)) =ᶠ[𝓝 (t / ε)] fun u => φ (worldline z (θ u))

/-- A change of the clock adds to the left side of the geodesic equation only what goes along the path. -/
theorem residual_clock {G : MetricField 4} {γ : ℝ → Coord 4} {θ : ℝ → ℝ} {s : ℝ} (hγ : ContDiffAt ℝ 2 γ (θ s)) (hθ : ContDiffAt ℝ 2 θ s) (k : Fin 4) :
    Covariance.geodesicResidual G (fun u => γ (θ u)) s k = deriv θ s ^ 2 * Covariance.geodesicResidual G γ (θ s) k + deriv (deriv θ) s * deriv (fun u => γ u k) (θ s) ∧ deriv (fun u => γ (θ u) k) s = deriv θ s * deriv (fun u => γ u k) (θ s) := by
  have g1 : ∀ k, ContDiffAt ℝ 2 (fun u => γ u k) (θ s) := fun k => contDiffAt_pi.1 hγ k
  have one : ∀ {f : ℝ → ℝ} {x : ℝ}, ContDiffAt ℝ 2 f x → DifferentiableAt ℝ f x := fun h => h.differentiableAt (by norm_num)
  have two : ∀ {f : ℝ → ℝ} {x : ℝ}, ContDiffAt ℝ 2 f x → DifferentiableAt ℝ (deriv f) x := fun {f x} h => by
    have h1 : ContDiffAt ℝ 1 (fun u => fderiv ℝ f u 1) x := (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    exact h1.differentiableAt (by norm_num)
  have d : ∀ k, ∀ᶠ u in 𝓝 s, deriv (fun u => γ (θ u) k) u = deriv (fun u => γ u k) (θ u) * deriv θ u := fun k => by
    filter_upwards [hθ.eventually (by simp), hθ.continuousAt.eventually ((g1 k).eventually (by simp))] with u a b
    exact ((one b).hasDerivAt.comp u (one a).hasDerivAt).deriv
  have dd : deriv (fun u => deriv (fun w => γ (θ w) k) u) s = deriv (deriv fun u => γ u k) (θ s) * deriv θ s * deriv θ s + deriv (fun u => γ u k) (θ s) * deriv (deriv θ) s := by
    rw [Filter.EventuallyEq.deriv_eq (d k)]
    exact (((two (g1 k)).hasDerivAt.comp s (one hθ).hasDerivAt).mul (two hθ).hasDerivAt).deriv
  refine ⟨?_, by rw [(d k).self_of_nhds]; ring⟩
  simp only [Covariance.geodesicResidual, dd, fun k => (d k).self_of_nhds]
  rw [mul_add, Finset.mul_sum]
  simp only [Finset.mul_sum]
  rw [show ∀ a b c e : ℝ, a * b * b + e * c = b ^ 2 * a + c * e from fun a b c e => by ring, add_right_comm]
  congr 2
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Its acceleration is that of free fall in the metric of the others**, `fallAcc`. -/
theorem falls_acc {G : MetricField 4} {ε t : ℝ} {X X' : ℝ → E3} {a : E3} (hε : ε ≠ 0) (dX : ∀ s, HasDerivAt X (X' s) s) (ddX : HasDerivAt X' a t) (f : OwnFall G ε X t) (i : Fin 3) :
    a i = fallAcc G ε (at' 1 (X' t)) (spotAt (at' t (X t)) ε) i.succ := by
  obtain ⟨φ, A, B, h, z, m, θ, hφ, hG, h0, b, hm, hθ, θ0, e⟩ := f
  have es : ε * (t / ε) = t := by field_simp
  have sp : slowPath ε (fun s => at' s (X s)) (t / ε) = spotAt (at' t (X t)) ε := by
    funext k; simp only [slowPath, spotAt, es]; rfl
  have w0 : worldline z 0 = 0 := by rw [worldline, b.here]; simp [ev]
  have gs : ContDiffAt ℝ 2 (fun u => φ (worldline z u)) (θ (t / ε)) := by
    rw [θ0]; exact ((hφ.smooth _ (by rw [w0]; exact h0)).of_le (by norm_num)).comp 0 ((worldline_smooth b.path).contDiffAt.of_le two_top)
  have geo0 : Covariance.geodesicResidual G (fun u => φ (worldline z u)) (θ (t / ε)) = 0 := by rw [θ0]; exact body_geodesic hφ hG h0 b hm
  have res : ∀ k, Covariance.geodesicResidual G (slowPath ε fun s => at' s (X s)) (t / ε) k = Covariance.geodesicResidual G (fun u => φ (worldline z (θ u))) (t / ε) k := fun k => by
    have ek : ∀ k, (fun v => slowPath ε (fun s => at' s (X s)) v k) =ᶠ[𝓝 (t / ε)] fun u => φ (worldline z (θ u)) k := fun k => e.mono fun u hu => congrFun hu k
    simp only [Covariance.geodesicResidual, fun k => (ek k).deriv_eq, fun k => (ek k).deriv.deriv_eq, e.self_of_nhds]
  have vel : ∀ k, deriv (fun u => slowPath ε (fun s => at' s (X s)) u k) (t / ε) = deriv θ (t / ε) * deriv (fun u => φ (worldline z u) k) (θ (t / ε)) := fun k => by
    rw [← (residual_clock (G := G) gs hθ k).2]; exact Filter.EventuallyEq.deriv_eq (e.mono fun u hu => congrFun hu k)
  have ne : deriv θ (t / ε) ≠ 0 := fun c => by
    have v := vel 0
    rw [c, zero_mul] at v
    have : (fun u => slowPath ε (fun s => at' s (X s)) u 0) = fun u => u := funext fun u => by simp [slowPath]
    rw [this] at v; simp at v
  have dx : ∀ s (k : Fin 4), HasDerivAt (fun s => at' s (X s) k) (at' 1 (X' s) k) s := fun s k => by
    fin_cases k
    · exact hasDerivAt_id' s
    · exact e3_d (dX s) 0
    · exact e3_d (dX s) 1
    · exact e3_d (dX s) 2
  have dv : ∀ k : Fin 4, HasDerivAt (fun s => at' 1 (X' s) k) (at' 0 a k) (ε * (t / ε)) := fun k => by
    rw [es]
    fin_cases k
    · exact hasDerivAt_const _ _
    · exact e3_d ddX 0
    · exact e3_d ddX 1
    · exact e3_d ddX 2
  have r := fall_acc (g := G) (ε := ε) (s := t / ε) (c := deriv (deriv θ) (t / ε) / deriv θ (t / ε)) hε (x := fun s => at' s (X s)) (v := fun s => at' 1 (X' s)) (a := at' 0 a) dx dv
    (fun k => by rw [res, (residual_clock gs hθ k).1, geo0, vel]; simp only [Pi.zero_apply, mul_zero, zero_add]; field_simp) (i := i.succ) (Fin.succ_ne_zero i)
  rw [es, sp] at r
  rw [← r]; fin_cases i <;> rfl

/-! ## 3. Metrics that are `slowMetric` to the first order beyond Newton -/

/-- **The metrics `G` are `slowMetric` up to what the first order beyond Newton does not see**: at the place, each of their symbols, with one `ε` for each direction in space, is that of `slowMetric` up to `o(ε⁴)`. -/
def Follows (G : ℝ → MetricField 4) (U ψ : Coord 4 → ℝ) (V : Fin 4 → Coord 4 → ℝ) (p : Coord 4) : Prop :=
  ∀ i a b, Tendsto (fun ε => (christoffel (G ε) i a b (spotAt p ε) - christoffel (slowMetric U ψ V ε) i a b (spotAt p ε)) * dirS ε 1 a * dirS ε 1 b / ε ^ 4) (𝓝[≠] 0) (𝓝 0)

theorem follows_self (U ψ : Coord 4 → ℝ) (V : Fin 4 → Coord 4 → ℝ) (p : Coord 4) : Follows (slowMetric U ψ V) U ψ V p := fun i a b => by simp

section laws
variable {U ψ : Coord 4 → ℝ} {V : Fin 4 → Coord 4 → ℝ} {p : Coord 4}

/-- **Free fall in them**: Newton's acceleration and `ε²` times `nextAcc`. -/
theorem follows_next {G : ℝ → MetricField 4} (hG : Follows G U ψ V p) (hU : ContDiffAt ℝ 2 U p) (hψ : ContDiffAt ℝ 2 ψ p) (hV : ∀ a, ContDiffAt ℝ 2 (V a) p) (v : Fin 4 → ℝ) {i : Fin 4} (hi : i ≠ 0) :
    Tendsto (fun ε => (fallAcc (G ε) ε v (spotAt p ε) i - coordPartial i U p) / ε ^ 2) (𝓝[≠] 0) (𝓝 (nextAcc U ψ V p v i)) := by
  have ne : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ≠ 0 := self_mem_nhdsWithin
  obtain ⟨T, hT⟩ : ∃ T : Fin 4 → ℝ → ℝ, T = fun k ε => ∑ a, ∑ b, (christoffel (G ε) k a b (spotAt p ε) - christoffel (slowMetric U ψ V ε) k a b (spotAt p ε)) * dirS ε 1 a * dirS ε 1 b / ε ^ 4 * (dirS 1 v a * dirS 1 v b) := ⟨_, rfl⟩
  have T0 : ∀ k, Tendsto (T k) (𝓝[≠] 0) (𝓝 0) := fun k => by
    have := tendsto_finsetSum Finset.univ fun a _ => tendsto_finsetSum Finset.univ fun b _ => (hG k a b).mul_const (dirS 1 v a * dirS 1 v b)
    rw [hT]; simpa using this
  have id0 : Tendsto (fun ε : ℝ => ε * v i) (𝓝[≠] 0) (𝓝 0) := by simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun ε : ℝ => ε) (𝓝[≠] 0) (𝓝 0)).mul_const (v i)
  have main := ((fall_next hU hψ hV v hi).add (T0 i).neg).add ((T0 0).mul id0)
  rw [neg_zero, zero_mul, add_zero, add_zero] at main
  refine main.congr' (ne.mono fun ε hε => ?_)
  have split : ∀ a, dirS ε v a = dirS ε 1 a * dirS 1 v a := fun a => by unfold dirS; split_ifs <;> simp
  have S : ∀ k, ∑ a, ∑ b, christoffel (G ε) k a b (spotAt p ε) * dirS ε v a * dirS ε v b = (∑ a, ∑ b, christoffel (slowMetric U ψ V ε) k a b (spotAt p ε) * dirS ε v a * dirS ε v b) + ε ^ 4 * T k ε := fun k => by
    rw [hT, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [split a, split b]; field_simp; ring
  simp only [fallAcc, S]
  field_simp; ring

/-- Accelerations that obey the law of the action go to Newton's. -/
theorem act_start {v : Fin 4 → ℝ} {a : ℝ → Fin 4 → ℝ} (law : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ i, i ≠ 0 → actRate U V ε v (a ε) p i = actSlope U ψ V ε v p i) {i : Fin 4} (hi : i ≠ 0) : Tendsto (fun ε => a ε i) (𝓝[≠] 0) (𝓝 (coordPartial i U p)) := by
  -- what does not hold the acceleration
  obtain ⟨D, hD⟩ : ∃ D : Fin 4 → ℝ, D = fun i => 3 / 2 * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) * coordPartial i U p - 4 * (v 1 * coordPartial i (V 1) p + v 2 * coordPartial i (V 2) p + v 3 * coordPartial i (V 3) p) - U p * coordPartial i U p + coordPartial i ψ p -
      3 * (along4 v (fun x => coordPartial x U p) * v i) + 4 * along4 v (fun x => coordPartial x (V i) p) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = |D 1| + |D 2| + |D 3| := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = |v 1| + |v 2| + |v 3| := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = W ^ 2 + (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2 + 3 * |U p| := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = |coordPartial 1 U p| + |coordPartial 2 U p| + |coordPartial 3 U p| := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have W0 : 0 ≤ W := by rw [hW]; positivity
  have E0 : 0 ≤ E := by rw [hE]; positivity
  have S0 : 0 ≤ S := by rw [hS]; positivity
  have small : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ^ 2 ≤ 1 ∧ 6 * ε ^ 2 * E ≤ 1 := by
    have c : Continuous fun ε : ℝ => ε ^ 2 := by fun_prop
    have t := (c.tendsto' 0 0 (by simp)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    filter_upwards [t.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (6 * E + 1)))] with ε h
    rw [le_div_iff₀ (by positivity)] at h
    constructor <;> nlinarith [sq_nonneg ε, mul_nonneg (sq_nonneg ε) E0]
  have bound : ∀ᶠ ε : ℝ in 𝓝[≠] 0, |a ε i - coordPartial i U p| ≤ ε ^ 2 * (M + E * (2 * S + 6 * M)) := by
    filter_upwards [law, small] with ε hl hs
    obtain ⟨N, hN⟩ : ∃ N, N = |a ε 1| + |a ε 2| + |a ε 3| := ⟨_, rfl⟩
    have N0 : 0 ≤ N := by rw [hN]; positivity
    have each : ∀ i, i ≠ 0 → |a ε i| ≤ N ∧ |v i| ≤ W ∧ |D i| ≤ M := fun i hi => by
      rw [hN, hW, hM]
      have n := fun (f : Fin 4 → ℝ) k => abs_nonneg (f k)
      fin_cases i
      · exact absurd rfl hi
      all_goals
        refine ⟨?_, ?_, ?_⟩ <;> simp only [Fin.mk_one, Fin.reduceFinMk] <;> linarith [n (a ε) 1, n (a ε) 2, n (a ε) 3, n v 1, n v 2, n v 3, n D 1, n D 2, n D 3]
    have b : ∀ i, i ≠ 0 → |a ε i - coordPartial i U p| ≤ ε ^ 2 * (M + E * N) := fun i hi => by
      have l := hl i hi
      rw [actRate, actSlope] at l
      have e : a ε i - coordPartial i U p = ε ^ 2 * (D i - ((v 1 * a ε 1 + v 2 * a ε 2 + v 3 * a ε 3) * v i + (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2 * a ε i + 3 * U p * a ε i)) := by rw [hD]; linear_combination l
      obtain ⟨e1, e2, e3⟩ := each i hi
      have dot : |v 1 * a ε 1 + v 2 * a ε 2 + v 3 * a ε 3| ≤ W * N := by
        refine (abs_add_three _ _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, hW, hN]
        have n := fun (f : Fin 4 → ℝ) k => abs_nonneg (f k)
        nlinarith [mul_nonneg (n v 1) (n (a ε) 2), mul_nonneg (n v 1) (n (a ε) 3), mul_nonneg (n v 2) (n (a ε) 1), mul_nonneg (n v 2) (n (a ε) 3), mul_nonneg (n v 3) (n (a ε) 1), mul_nonneg (n v 3) (n (a ε) 2)]
      have t1 : |(v 1 * a ε 1 + v 2 * a ε 2 + v 3 * a ε 3) * v i| ≤ W * N * W := by rw [abs_mul]; exact mul_le_mul dot e2 (abs_nonneg _) (by positivity)
      have t2 : |(v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2 * a ε i| ≤ (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2 * N := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2)]; exact mul_le_mul_of_nonneg_left e1 (by positivity)
      have t3 : |3 * U p * a ε i| ≤ 3 * |U p| * N := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; exact mul_le_mul_of_nonneg_left e1 (by positivity)
      rw [e, abs_mul, abs_of_nonneg (sq_nonneg ε)]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (sq_nonneg ε)
      have t := abs_add_three ((v 1 * a ε 1 + v 2 * a ε 2 + v 3 * a ε 3) * v i) ((v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2 * a ε i) (3 * U p * a ε i)
      have eE : E * N = W * N * W + (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2 * N + 3 * |U p| * N := by rw [hE]; ring
      linarith
    have Nle : N ≤ 2 * S + 6 * M := by
      have k : ∀ i, i ≠ 0 → |a ε i| ≤ |coordPartial i U p| + ε ^ 2 * (M + E * N) := fun i hi => by have := b i hi; have t := abs_sub_abs_le_abs_sub (a ε i) (coordPartial i U p); linarith
      have k1 := k 1 (by decide); have k2 := k 2 (by decide); have k3 := k 3 (by decide)
      have x1 : ε ^ 2 * M ≤ M := by nlinarith [hs.1]
      have x2 : 6 * ε ^ 2 * E * N ≤ N := by nlinarith [hs.2]
      have : N ≤ S + 3 * (ε ^ 2 * (M + E * N)) := by rw [hS]; linarith
      nlinarith
    refine (b i hi).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε))
    have := mul_le_mul_of_nonneg_left Nle E0; linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have c : Continuous fun ε : ℝ => ε ^ 2 * (M + E * (2 * S + 6 * M)) := by fun_prop
  have t := (c.tendsto' 0 0 (by simp)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  exact squeeze_zero' (.of_forall fun _ => norm_nonneg _) bound t
end laws

/-! ## 4. Together -/

/-- **A body with a field of its own moves by the action of two bodies.** Let two bodies go on two smooth paths that never meet, and let `G` be metrics that are, where the body `k` is at the time `t`, the field of the other up to what the first order beyond Newton does not see. Of two families of paths through that place with that velocity let
the first be, for each small `ε`, that of a small body with a field of its own in `G ε`: outside it Einstein's vacuum equations hold. Let the second obey the action of two bodies `twoL`, with the numbers that come from Einstein's equations. Then their accelerations are one up to `o(ε²)`. -/
theorem own_field_law {q v a : Fin 2 → ℝ → E3} {m : Fin 2 → ℝ} (h : TwoPaths q v a) {k l : Fin 2} (hkl : l ≠ k) (mk : m k ≠ 0) (t : ℝ) {G : ℝ → MetricField 4}
    (near : Follows G (bodyU (m l) (paths q l)) (bodyR (m l) (massNext m (paths q) l) (paths q l)) (bodyV (m l) (paths q l)) (at' t (q k t)))
    {X X' Y Y' : ℝ → ℝ → E3} {b c : ℝ → E3}
    (dX : ∀ ε s, HasDerivAt (X ε) (X' ε s) s) (ddX : ∀ ε, HasDerivAt (X' ε) (b ε) t) (X0 : ∀ ε, X ε t = q k t) (X1 : ∀ ε, X' ε t = v k t) (fall : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), OwnFall (G ε) ε (X ε) t)
    (dY : ∀ ε s, HasDerivAt (Y ε) (Y' ε s) s) (ddY : ∀ ε, HasDerivAt (Y' ε) (c ε) t) (Y0 : ∀ ε, Y ε t = q k t) (Y1 : ∀ ε, Y' ε t = v k t) (apart : ∀ ε s, Y ε s ≠ q l s)
    (law : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), Obeys (twoL (m k) (m l) (ε ^ 2) (q l) (v l)) (Y ε) (Y' ε) t) (i : Fin 3) :
    Tendsto (fun ε => (b ε i - c ε i) / ε ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  have ne : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ≠ 0 := self_mem_nhdsWithin
  have fn : far2 (paths q l) (at' t (q k t)) ≠ 0 := by
    rw [show far2 (paths q l) (at' t (q k t)) = _ from (far_at (q l) t (q k t)).1]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (h.apart' t hkl.symm)))
  have sm := body_smooth (m := m l) (h.smooth l) (massNext_smooth (m := m) h l) fn
  have i0 : i.succ ≠ 0 := Fin.succ_ne_zero i
  have F := follows_next near (sm.1.of_le two_top) (sm.2.1.of_le two_top) (fun j => (sm.2.2 j).of_le two_top) (at' 1 (v k t)) i0
  have L : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ j, j ≠ 0 → actRate (bodyU (m l) (paths q l)) (bodyV (m l) (paths q l)) ε (at' 1 (v k t)) (at' 0 (c ε)) (at' t (q k t)) j =
      actSlope (bodyU (m l) (paths q l)) (bodyR (m l) (massNext m (paths q) l) (paths q l)) (bodyV (m l) (paths q l)) ε (at' 1 (v k t)) (at' t (q k t)) j := by
    filter_upwards [law] with ε hl
    have r := (two_numbers mk (h.smooth l) (massNext_smooth (m := m) h l) (h.dq l) (h.dv l) (dY ε) (ddY ε) (apart ε) (by rw [massNext_two h l k hkl.symm, Y0, norm_sub_rev])).1 hl
    rw [Y0, Y1] at r; exact r
  have A := act_next (fun j hj => act_start L hj) L i0
  have d := F.sub A
  rw [sub_self] at d
  refine d.congr' ?_
  filter_upwards [ne, fall] with ε hε hf
  have r := falls_acc hε (dX ε) (ddX ε) hf i
  rw [X0, X1] at r
  have e : at' 0 (c ε) i.succ = c ε i := by fin_cases i <;> rfl
  rw [r, e]; ring

end RH.PairWaves

end

#print axioms RH.PairWaves.light_obeys
#print axioms RH.PairWaves.two_numbers
#print axioms RH.PairWaves.falls_acc
#print axioms RH.PairWaves.follows_next
#print axioms RH.PairWaves.act_start
#print axioms RH.PairWaves.own_field_law
