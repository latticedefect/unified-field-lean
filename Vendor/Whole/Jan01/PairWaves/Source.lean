import Vendor.Whole.Dec24.GravityLaw.Linearised.Newton

/-!
# A wave that leaves a source, as a solution of Einstein's equations to first order

The tree had plane gravitational waves (`RH.GravityLaw.Linearised.planeWave_vacuum_iff`) and the static field of a mass (`laplacian_pointMass`), and nothing that runs outwards from a source. Here is one for every shape `Q(t)` of the source.

* **`lorenz_vacuum`**: a field whose trace-reversed part `H` solves the wave equation and `∂^a H_{ab} = 0` solves Einstein's vacuum equations to first order.
* **`outgoing_wave`**: `g(t − R)/R` solves the wave equation away from the centre, for every smooth `g`.
* **`hertz_vacuum`**: from any symmetric `Z_ij` that solves the wave equation, `H_ij = ∂_t² Z_ij`, `H_0i = ∂_t ∂_j Z_ij`, `H_00 = ∂_i ∂_j Z_ij` gives a solution of the vacuum equations.
* **`source_vacuum`**: so `Z_ij = 2 Q_ij(t − R)/R` is one, for every symmetric smooth `Q`.

**Triviality check.** The construction is the textbook one (Hertz's potential). `hertz_vacuum` uses only that derivatives commute.

**Not here, and where it is.** That a given body makes this wave. In this file the factor `2` and the reading of `Q` as `Σ m x_i x_j` are put in; `Quadrupole.lean` derives both from Einstein's equations with the body's stress as the source.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Linearised
open scoped ContDiff

/-! ## 1. Trace reversal -/

/-- The signs of the flat metric. -/
def sg (a : Fin 4) : ℝ := if a = 0 then -1 else 1

/-- The field whose trace-reversed part is `H`. -/
def unbar (H : MetricField 4) : MetricField 4 := fun q => Matrix.of fun a b => H q a b - (if a = b then sg a / 2 else 0) * ∑ c, sg c * H q c c

theorem unbar_isSymm {H : MetricField 4} (hs : ∀ q, (H q).IsSymm) (q : Coord 4) : (unbar H q).IsSymm := by
  ext a b
  simp only [unbar, Matrix.transpose_apply, Matrix.of_apply]
  rw [(hs q).apply a b]
  by_cases h : a = b
  · subst h; rfl
  · rw [if_neg h, if_neg (Ne.symm h)]

section trace
variable {H : MetricField 4} {p : Coord 4}

theorem contDiffAt_trace (hH : ∀ a b, ContDiffAt ℝ 2 (fun q => H q a b) p) : ContDiffAt ℝ 2 (fun q => ∑ c, sg c * H q c c) p :=
  ContDiffAt.sum fun c _ => contDiffAt_const.mul (hH c c)

theorem contDiffAt_unbar (hH : ∀ a b, ContDiffAt ℝ 2 (fun q => H q a b) p) (a b : Fin 4) : ContDiffAt ℝ 2 (fun q => unbar H q a b) p :=
  (hH a b).sub (contDiffAt_const.mul (contDiffAt_trace hH))

/-- Two derivatives of a finite sum with constant weights. -/
theorem two_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) {F : ι → Coord 4 → ℝ} (hF : ∀ i ∈ s, ContDiffAt ℝ 2 (F i) p) (k l : Fin 4) :
    coordPartial k (coordPartial l fun q => ∑ i ∈ s, c i * F i q) p = ∑ i ∈ s, c i * coordPartial k (coordPartial l (F i)) p := by
  have e : coordPartial l (fun q => ∑ i ∈ s, c i * F i q) =ᶠ[𝓝 p] fun q => ∑ i ∈ s, c i * coordPartial l (F i) q := by
    have hd : ∀ᶠ q in 𝓝 p, ∀ i ∈ s, DifferentiableAt ℝ (F i) q := (Filter.eventually_all_finset s).2 fun i hi => eventually_differentiableAt (hF i hi)
    filter_upwards [hd] with q hq
    rw [coordPartial_sum s fun i hi => (hq i hi).const_mul (c i)]
    exact Finset.sum_congr rfl fun i _ => coordPartial_const_mul _ _ _ _
  rw [coordPartial_congr e, coordPartial_sum s fun i hi => (differentiableAt_coordPartial (hF i hi) l).const_mul (c i)]
  exact Finset.sum_congr rfl fun i _ => coordPartial_const_mul _ _ _ _

theorem two_unbar (hH : ∀ a b, ContDiffAt ℝ 2 (fun q => H q a b) p) (k l a b : Fin 4) :
    coordPartial k (coordPartial l fun q => unbar H q a b) p = coordPartial k (coordPartial l fun q => H q a b) p - (if a = b then sg a / 2 else 0) * ∑ c, sg c * coordPartial k (coordPartial l fun q => H q c c) p := by
  have h := two_sum (p := p) Finset.univ (fun i : Option Unit => if i = none then 1 else -(if a = b then sg a / 2 else 0)) (F := fun i => if i = none then fun q => H q a b else fun q => ∑ c, sg c * H q c c)
    (fun i _ => by rcases i with _ | _; exacts [by simpa using hH a b, by simpa using contDiffAt_trace hH]) k l
  simp only [Fintype.sum_option, Finset.univ_unique, Finset.sum_singleton, if_true, one_mul, reduceCtorEq, if_false] at h
  rw [two_sum Finset.univ sg fun c _ => hH c c] at h
  have e : (fun q => unbar H q a b) = fun q => H q a b + -(if a = b then sg a / 2 else 0) * ∑ c, sg c * H q c c := by
    funext q; simp only [unbar, Matrix.of_apply]; ring
  rw [e, h]; ring

/-- **With `∂^a H_{ab} = 0` the first-order Ricci tensor is the wave operator**: `−½` of it, on the field itself. -/
theorem lorenz_ricci (hH : ∀ a b, ContDiffAt ℝ 2 (fun q => H q a b) p) (hg : ∀ k b, ∑ a, sg a * coordPartial k (coordPartial a fun q => H q a b) p = 0) (k j : Fin 4) :
    linRicci (eta 4) (unbar H) k j p = -(1 / 2) * (∑ a, sg a * coordPartial a (coordPartial a fun q => H q k j) p - (if k = j then sg k / 2 else 0) * ∑ c, sg c * ∑ a, sg a * coordPartial a (coordPartial a fun q => H q c c) p) := by
  have hc : ∀ k l a b, coordPartial k (coordPartial l fun q => H q a b) p = coordPartial l (coordPartial k fun q => H q a b) p := fun k l a b => coordPartial_comm (hH a b) k l
  have sq : ∀ a, sg a * sg a = 1 := fun a => by unfold sg; split_ifs <;> norm_num
  set T : Fin 4 → Fin 4 → ℝ := fun k l => ∑ c, sg c * coordPartial k (coordPartial l fun q => H q c c) p with hT
  have Tc : ∀ k l, T k l = T l k := fun k l => Finset.sum_congr rfl fun c _ => by rw [hc]
  have red : linRicci (eta 4) (unbar H) k j p = (1 / 2 : ℝ) * ∑ a, sg a * (coordPartial a (coordPartial k fun q => unbar H q a j) p + coordPartial a (coordPartial j fun q => unbar H q a k) p - coordPartial a (coordPartial a fun q => unbar H q k j) p - coordPartial k (coordPartial j fun q => unbar H q a a) p) := by
    rw [linRicci, eta_inv]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [eta, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    unfold sg; split_ifs <;> rfl
  have g1 : ∀ k j, ∑ a, sg a * coordPartial a (coordPartial k fun q => unbar H q a j) p = -(1 / 2) * T k j := fun k j => by
    simp only [two_unbar hH, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ a, sg a * coordPartial a (coordPartial k fun q => H q a j) p = 0 := by
      rw [← hg k j]; exact Finset.sum_congr rfl fun a _ => by rw [hc]
    have h2 : ∑ a, sg a * ((if a = j then sg a / 2 else 0) * T a k) = 1 / 2 * T k j := by
      simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [Tc j k]; linear_combination T k j / 2 * sq j
    rw [h1, h2]; ring
  have g2 : ∑ a, sg a * coordPartial a (coordPartial a fun q => unbar H q k j) p = ∑ a, sg a * coordPartial a (coordPartial a fun q => H q k j) p - (if k = j then sg k / 2 else 0) * ∑ c, sg c * ∑ a, sg a * coordPartial a (coordPartial a fun q => H q c c) p := by
    simp only [two_unbar hH, mul_sub, Finset.sum_sub_distrib]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
  have g3 : ∑ a, sg a * coordPartial k (coordPartial j fun q => unbar H q a a) p = -T k j := by
    simp only [two_unbar hH, if_true, mul_sub, Finset.sum_sub_distrib]
    have : ∑ a, sg a * (sg a / 2 * T k j) = 2 * T k j := by
      have e : ∀ a, sg a * (sg a / 2 * T k j) = T k j / 2 := fun a => by linear_combination T k j / 2 * sq a
      simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
    show T k j - ∑ a, sg a * (sg a / 2 * T k j) = _
    rw [this]; ring
  rw [red]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [g1, g1, g2, g3, Tc j k]; ring

/-- **The wave equation and `∂^a H_{ab} = 0` give Einstein's vacuum equations to first order.** -/
theorem lorenz_vacuum (hH : ∀ a b, ContDiffAt ℝ 2 (fun q => H q a b) p) (hw : ∀ a b, ∑ c, sg c * coordPartial c (coordPartial c fun q => H q a b) p = 0)
    (hg : ∀ k b, ∑ a, sg a * coordPartial k (coordPartial a fun q => H q a b) p = 0) (k j : Fin 4) : linRicci (eta 4) (unbar H) k j p = 0 := by
  rw [lorenz_ricci hH hg]; simp [hw]

end trace

/-! ## 2. Smooth functions on an open set, and their derivatives -/

/-- Smooth at every point of `U`. -/
def Sm (U : Set (Coord 4)) (f : Coord 4 → ℝ) : Prop := ∀ q ∈ U, ContDiffAt ℝ ∞ f q

section smooth
variable {U : Set (Coord 4)} {f : Coord 4 → ℝ}

theorem Sm.d (hf : Sm U f) (a : Fin 4) : Sm U (coordPartial a f) := fun q hq => contDiffAt_coordPartial (hf q hq) (by simp) a

theorem Sm.two (hf : Sm U f) {q : Coord 4} (hq : q ∈ U) : ContDiffAt ℝ 2 f q := by exact_mod_cast contDiffAt_infty.1 (hf q hq) 2

theorem Sm.comm (hf : Sm U f) (a b : Fin 4) {q : Coord 4} (hq : q ∈ U) : coordPartial a (coordPartial b f) q = coordPartial b (coordPartial a f) q := coordPartial_comm (hf.two hq) a b

theorem d_congr (hU : IsOpen U) {f g : Coord 4 → ℝ} (h : ∀ q ∈ U, f q = g q) (a : Fin 4) : ∀ q ∈ U, coordPartial a f q = coordPartial a g q := fun q hq =>
  coordPartial_congr (Filter.eventually_of_mem (hU.mem_nhds hq) h) a

/-- Two pairs of derivatives pass each other. -/
theorem Sm.pass (hU : IsOpen U) (hf : Sm U f) (a b c d : Fin 4) {q : Coord 4} (hq : q ∈ U) :
    coordPartial a (coordPartial b (coordPartial c (coordPartial d f))) q = coordPartial c (coordPartial d (coordPartial a (coordPartial b f))) q := by
  have s1 : ∀ q ∈ U, coordPartial b (coordPartial c (coordPartial d f)) q = coordPartial c (coordPartial d (coordPartial b f)) q := fun q hq => by
    rw [(hf.d d).comm b c hq]; exact d_congr hU (fun q hq => hf.comm b d hq) c q hq
  rw [d_congr hU s1 a q hq, ((hf.d b).d d).comm a c hq]
  exact d_congr hU (fun q hq => (hf.d b).comm a d hq) c q hq

end smooth

/-! ## 3. Hertz's potential -/

/-- The wave made from the potential `Z`. -/
def hertz (Z : Fin 3 → Fin 3 → Coord 4 → ℝ) : MetricField 4 := fun q => Matrix.of
  (Fin.cons (Fin.cons (∑ i : Fin 3, ∑ j : Fin 3, coordPartial i.succ (coordPartial j.succ (Z i j)) q) fun j => ∑ i : Fin 3, coordPartial 0 (coordPartial i.succ (Z i j)) q)
    fun i => Fin.cons (∑ j : Fin 3, coordPartial 0 (coordPartial j.succ (Z i j)) q) fun j => coordPartial 0 (coordPartial 0 (Z i j)) q)

section hertz
variable {Z : Fin 3 → Fin 3 → Coord 4 → ℝ} {U : Set (Coord 4)}

theorem hertz_00 (q : Coord 4) : hertz Z q 0 0 = ∑ i : Fin 3, ∑ j : Fin 3, coordPartial i.succ (coordPartial j.succ (Z i j)) q := rfl
theorem hertz_0s (q : Coord 4) (j : Fin 3) : hertz Z q 0 j.succ = ∑ i : Fin 3, coordPartial 0 (coordPartial i.succ (Z i j)) q := rfl
theorem hertz_s0 (q : Coord 4) (i : Fin 3) : hertz Z q i.succ 0 = ∑ j : Fin 3, coordPartial 0 (coordPartial j.succ (Z i j)) q := rfl
theorem hertz_ss (q : Coord 4) (i j : Fin 3) : hertz Z q i.succ j.succ = coordPartial 0 (coordPartial 0 (Z i j)) q := rfl

theorem hertz_isSymm (hZ : ∀ i j, Z i j = Z j i) (q : Coord 4) : (hertz Z q).IsSymm := by
  ext a b
  rw [Matrix.transpose_apply]
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · rfl
  · rw [hertz_0s, hertz_s0]; exact Finset.sum_congr rfl fun i _ => by rw [hZ]
  · rw [hertz_0s, hertz_s0]; exact Finset.sum_congr rfl fun i _ => by rw [hZ]
  · rw [hertz_ss, hertz_ss, hZ]

theorem Sm.sum {ι : Type*} {s : Finset ι} {F : ι → Coord 4 → ℝ} (h : ∀ i ∈ s, Sm U (F i)) : Sm U fun q => ∑ i ∈ s, F i q := fun q hq => ContDiffAt.sum fun i hi => h i hi q hq

theorem hertz_sm (hs : ∀ i j, Sm U (Z i j)) (a b : Fin 4) : Sm U fun q => hertz Z q a b := by
  refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
  · show Sm U fun q => ∑ i : Fin 3, ∑ j : Fin 3, coordPartial i.succ (coordPartial j.succ (Z i j)) q
    exact Sm.sum fun i _ => Sm.sum fun j _ => ((hs i j).d _).d _
  · show Sm U fun q => ∑ i : Fin 3, coordPartial 0 (coordPartial i.succ (Z i j)) q
    exact Sm.sum fun i _ => ((hs i j).d _).d _
  · show Sm U fun q => ∑ j : Fin 3, coordPartial 0 (coordPartial j.succ (Z i j)) q
    exact Sm.sum fun j _ => ((hs i j).d _).d _
  · exact ((hs i j).d _).d _

theorem two_sum' {ι : Type*} (s : Finset ι) {F : ι → Coord 4 → ℝ} {p : Coord 4} (hF : ∀ i ∈ s, ContDiffAt ℝ 2 (F i) p) (k l : Fin 4) :
    coordPartial k (coordPartial l fun q => ∑ i ∈ s, F i q) p = ∑ i ∈ s, coordPartial k (coordPartial l (F i)) p := by
  simpa using two_sum s (fun _ => 1) hF k l

/-- **Every potential that solves the wave equation gives a gravitational wave.** -/
theorem hertz_vacuum (hU : IsOpen U) (hs : ∀ i j, Sm U (Z i j)) (hw : ∀ i j, ∀ q ∈ U, ∑ c, sg c * coordPartial c (coordPartial c (Z i j)) q = 0) {p : Coord 4} (hp : p ∈ U) (k j : Fin 4) :
    linRicci (eta 4) (unbar (hertz Z)) k j p = 0 := by
  have w : ∀ i j c d, ∑ m, sg m * coordPartial m (coordPartial m (coordPartial c (coordPartial d (Z i j)))) p = 0 := fun i j c d => by
    simp only [fun m => (hs i j).pass hU m m c d hp]
    rw [← two_sum Finset.univ sg (fun m _ => (((hs i j).d m).d m).two hp) c d]
    have z : ∀ q ∈ U, (fun q : Coord 4 => ∑ m, sg m * coordPartial m (coordPartial m (Z i j)) q) q = (fun _ => (0 : ℝ)) q := fun q hq => hw i j q hq
    rw [d_congr hU (d_congr hU z d) c p hp]
    have : coordPartial d (fun _ : Coord 4 => (0 : ℝ)) = fun _ => 0 := funext fun q => coordPartial_const d 0 q
    rw [this, coordPartial_const]
  have c2 : ∀ i j c d, ContDiffAt ℝ 2 (coordPartial c (coordPartial d (Z i j))) p := fun i j c d => (((hs i j).d d).d c).two hp
  refine lorenz_vacuum (fun a b => (hertz_sm hs a b).two hp) (fun a b => ?_) (fun k b => ?_) k j
  · refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
    · simp only [hertz_00]
      have e : ∀ m, coordPartial m (coordPartial m fun q => ∑ i : Fin 3, ∑ j : Fin 3, coordPartial i.succ (coordPartial j.succ (Z i j)) q) p = ∑ i : Fin 3, ∑ j : Fin 3, coordPartial m (coordPartial m (coordPartial i.succ (coordPartial j.succ (Z i j)))) p := fun m => by
        rw [two_sum' Finset.univ fun i _ => ContDiffAt.sum fun j _ => c2 i j _ _]
        exact Finset.sum_congr rfl fun i _ => two_sum' Finset.univ (fun j _ => c2 i j _ _) m m
      simp only [e, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => w i j _ _
    · simp only [hertz_0s]
      simp only [fun m => two_sum' (p := p) Finset.univ (fun i _ => c2 i j 0 (Fin.succ i)) m m, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun i _ => w i j _ _
    · simp only [hertz_s0]
      simp only [fun m => two_sum' (p := p) Finset.univ (fun j _ => c2 i j 0 (Fin.succ j)) m m, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => w i j _ _
    · simp only [hertz_ss]; exact w i j 0 0
  · rw [Fin.sum_univ_succ]
    have s0 : sg 0 = -1 := by simp [sg]
    have s1 : ∀ i : Fin 3, sg i.succ = 1 := fun i => by simp [sg]
    simp only [s0, s1, one_mul]
    refine Fin.cases ?_ (fun j => ?_) b
    · simp only [hertz_00, hertz_s0]
      have e : coordPartial k (coordPartial 0 fun q => ∑ i : Fin 3, ∑ j : Fin 3, coordPartial i.succ (coordPartial j.succ (Z i j)) q) p = ∑ i : Fin 3, ∑ j : Fin 3, coordPartial k (coordPartial 0 (coordPartial i.succ (coordPartial j.succ (Z i j)))) p := by
        rw [two_sum' Finset.univ fun i _ => ContDiffAt.sum fun j _ => c2 i j _ _]
        exact Finset.sum_congr rfl fun i _ => two_sum' Finset.univ (fun j _ => c2 i j _ _) k 0
      rw [e]
      simp only [fun i : Fin 3 => two_sum' (p := p) Finset.univ (fun j _ => c2 i j 0 (Fin.succ j)) k i.succ]
      rw [neg_one_mul, neg_add_eq_zero]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => d_congr hU (fun q hq => ((hs i j).d _).comm 0 i.succ hq) k p hp
    · simp only [hertz_0s, hertz_ss]
      rw [two_sum' Finset.univ fun i _ => c2 i j _ _, neg_one_mul, neg_add_eq_zero]
      refine Finset.sum_congr rfl fun i _ => d_congr hU (fun q hq => ?_) k p hp
      rw [d_congr hU (fun q hq => (hs i j).comm 0 i.succ hq) 0 q hq]
      exact ((hs i j).d 0).comm 0 i.succ hq

end hertz

/-! ## 4. The wave that runs outwards -/

/-- `g(t − R)/R`. -/
def outgoing (g : ℝ → ℝ) (q : Coord 4) : ℝ := g (q 0 - radius (space q)) / radius (space q)

/-- Everywhere but at the centre. -/
def away : Set (Coord 4) := {q | space q ≠ 0}

theorem isOpen_away : IsOpen away := isOpen_ne.preimage space.continuous

theorem sm_radius : Sm away fun q => radius (space q) := fun q hq => by
  have h : ContDiffAt ℝ ∞ radius (space q) := ContDiffAt.sqrt (by fun_prop) (radius_sq_pos hq).ne'
  exact h.comp q space.contDiff.contDiffAt

theorem sm_outgoing {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : Sm away (outgoing g) := fun q hq =>
  (hg.contDiffAt.comp q ((contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt.sub (sm_radius q hq))).div (sm_radius q hq) (radius_ne hq)

theorem dR_zero {q : Coord 4} (hq : q ∈ away) : coordPartial 0 (fun q => radius (space q)) q = 0 :=
  coordPartial_static_zero (U := radius) ((contDiffAt_radius hq).differentiableAt (by norm_num))

theorem dR_succ {q : Coord 4} (hq : q ∈ away) (i : Fin 3) : coordPartial i.succ (fun q => radius (space q)) q = q i.succ / radius (space q) :=
  (coordPartial_static_succ (U := radius) ((contDiffAt_radius hq).differentiableAt (by norm_num)) i).trans (coordPartial_radius hq i)

section outgoing
variable {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {q : Coord 4} (hq : q ∈ away)
include hg hq

theorem d_phase (a : Fin 4) : coordPartial a (fun q => g (q 0 - radius (space q))) q = deriv g (q 0 - radius (space q)) * ((if a = 0 then 1 else 0) - coordPartial a (fun q => radius (space q)) q) := by
  have hr := (sm_radius q hq).differentiableAt (by simp)
  have h0 : DifferentiableAt ℝ (fun q : Coord 4 => q 0) q := by fun_prop
  rw [coordPartial_real_comp (f := fun q : Coord 4 => q 0 - radius (space q)) (hg.differentiable (by simp) _) (h0.fun_sub hr), coordPartial_sub h0 hr, coordPartial_coord]

theorem d_out_zero : coordPartial 0 (outgoing g) q = outgoing (deriv g) q := by
  have hr := (sm_radius q hq).differentiableAt (by simp)
  have hφ : DifferentiableAt ℝ (fun q : Coord 4 => g (q 0 - radius (space q))) q := (hg.differentiable (by simp) _).comp q ((by fun_prop : DifferentiableAt ℝ (fun q : Coord 4 => q 0) q).fun_sub hr)
  have h0 := radius_ne hq
  show coordPartial 0 (fun q => g (q 0 - radius (space q)) / radius (space q)) q = _
  rw [coordPartial_div hφ hr h0, d_phase hg hq, dR_zero hq, outgoing]
  simp; field_simp

theorem d_out_succ (i : Fin 3) : coordPartial i.succ (outgoing g) q = -(q i.succ * (deriv g (q 0 - radius (space q)) / radius (space q) ^ 2 + g (q 0 - radius (space q)) / radius (space q) ^ 3)) := by
  have hr := (sm_radius q hq).differentiableAt (by simp)
  have hφ : DifferentiableAt ℝ (fun q : Coord 4 => g (q 0 - radius (space q))) q := (hg.differentiable (by simp) _).comp q ((by fun_prop : DifferentiableAt ℝ (fun q : Coord 4 => q 0) q).fun_sub hr)
  have h0 := radius_ne hq
  show coordPartial i.succ (fun q => g (q 0 - radius (space q)) / radius (space q)) q = _
  rw [coordPartial_div hφ hr h0, d_phase hg hq, dR_succ hq, if_neg (Fin.succ_ne_zero i)]
  field_simp
  try ring

end outgoing

/-- **A wave that runs outwards from the centre solves the wave equation**, whatever its shape in time. -/
theorem outgoing_wave {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {q : Coord 4} (hq : q ∈ away) : ∑ c, sg c * coordPartial c (coordPartial c (outgoing g)) q = 0 := by
  have hg' : ContDiff ℝ ∞ (deriv g) := hg.deriv' 
  have hr := (sm_radius q hq).differentiableAt (by simp)
  have h0 := radius_ne hq
  have h1 : DifferentiableAt ℝ (fun q : Coord 4 => q 0) q := by fun_prop
  have hφ : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → DifferentiableAt ℝ (fun q : Coord 4 => f (q 0 - radius (space q))) q := fun hf => (hf.differentiable (by simp) _).comp q (h1.fun_sub hr)
  have t : coordPartial 0 (coordPartial 0 (outgoing g)) q = outgoing (deriv (deriv g)) q := by
    rw [d_congr isOpen_away (fun q hq => d_out_zero hg hq) 0 q hq, d_out_zero hg' hq]
  have s : ∀ i : Fin 3, coordPartial i.succ (coordPartial i.succ (outgoing g)) q =
      -(deriv g (q 0 - radius (space q)) / radius (space q) ^ 2 + g (q 0 - radius (space q)) / radius (space q) ^ 3) + q i.succ ^ 2 * (deriv (deriv g) (q 0 - radius (space q)) / radius (space q) ^ 3 + 3 * deriv g (q 0 - radius (space q)) / radius (space q) ^ 4 + 3 * g (q 0 - radius (space q)) / radius (space q) ^ 5) := fun i => by
    have hx : DifferentiableAt ℝ (fun q : Coord 4 => q i.succ) q := by fun_prop
    have n2 : radius (space q) ^ 2 ≠ 0 := pow_ne_zero 2 h0
    have n3 : radius (space q) ^ 3 ≠ 0 := pow_ne_zero 3 h0
    have a1 : DifferentiableAt ℝ (fun q : Coord 4 => deriv g (q 0 - radius (space q)) / radius (space q) ^ 2) q := by simpa only [div_eq_mul_inv] using (hφ hg').fun_mul ((hr.fun_pow 2).fun_inv n2)
    have a2 : DifferentiableAt ℝ (fun q : Coord 4 => g (q 0 - radius (space q)) / radius (space q) ^ 3) q := by simpa only [div_eq_mul_inv] using (hφ hg).fun_mul ((hr.fun_pow 3).fun_inv n3)
    rw [d_congr isOpen_away (fun q hq => d_out_succ hg hq i) i.succ q hq, coordPartial_neg, coordPartial_mul hx (a1.fun_add a2), coordPartial_add a1 a2, coordPartial_div (hφ hg') (hr.fun_pow 2) n2, coordPartial_div (hφ hg) (hr.fun_pow 3) n3,
      coordPartial_pow hr, coordPartial_pow hr, d_phase hg hq, d_phase hg' hq, dR_succ hq, coordPartial_coord, if_neg (Fin.succ_ne_zero i)]
    simp; field_simp; ring
  have hsq : radius (space q) ^ 2 = q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := Real.sq_sqrt (radius_sq_pos hq).le
  rw [Fin.sum_univ_succ, t]
  simp only [s, sg, if_true, Fin.succ_ne_zero, if_false, one_mul, Fin.sum_univ_three, outgoing]
  rw [show (Fin.succ 0 : Fin 4) = 1 from rfl, show (Fin.succ 1 : Fin 4) = 2 from rfl, show (Fin.succ 2 : Fin 4) = 3 from rfl]
  have e : ∀ A B C R x y z : ℝ, R ≠ 0 → R ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 → -1 * (A / R) + (-(B / R ^ 2 + C / R ^ 3) + x ^ 2 * (A / R ^ 3 + 3 * B / R ^ 4 + 3 * C / R ^ 5) + (-(B / R ^ 2 + C / R ^ 3) + y ^ 2 * (A / R ^ 3 + 3 * B / R ^ 4 + 3 * C / R ^ 5)) + (-(B / R ^ 2 + C / R ^ 3) + z ^ 2 * (A / R ^ 3 + 3 * B / R ^ 4 + 3 * C / R ^ 5))) = 0 := fun A B C R x y z hR h => by
    have : x ^ 2 = R ^ 2 - y ^ 2 - z ^ 2 := by linarith
    rw [this]; field_simp; ring
  exact e _ _ _ _ _ _ _ h0 hsq

/-! ## 5. The wave of a source of any shape -/

/-- The wave of a source with the second moment `Q`, by Einstein's quadrupole formula: `H_ij = 2 Q_ij''(t − R)/R` and what the other equations then ask for. -/
def sourceWave (Q : Fin 3 → Fin 3 → ℝ → ℝ) : MetricField 4 := hertz fun i j => outgoing fun t => 2 * Q i j t

/-- **The wave of a source solves Einstein's vacuum equations to first order**, everywhere but at the source: the derivative in `ε` of the Ricci tensor of `η + ε h` is zero. -/
theorem source_vacuum {Q : Fin 3 → Fin 3 → ℝ → ℝ} (hQ : ∀ i j, ContDiff ℝ ∞ (Q i j)) (hs : ∀ i j, Q i j = Q j i) {p : Coord 4} (hp : space p ≠ 0) (k j : Fin 4) :
    HasDerivAt (fun ε => ricci (perturb (eta 4) (unbar (sourceWave Q)) ε) k j p) 0 0 := by
  have h2 : ∀ i j, ContDiff ℝ ∞ fun t => 2 * Q i j t := fun i j => contDiff_const.mul (hQ i j)
  have sy : ∀ i j : Fin 3, (outgoing fun t => 2 * Q i j t) = outgoing fun t => 2 * Q j i t := fun i j => by rw [hs i j]
  have sm : ∀ i j : Fin 3, Sm away (outgoing fun t => 2 * Q i j t) := fun i j => sm_outgoing (h2 i j)
  have h := hasDerivAt_ricci (p := p) eta_det_ne eta_isSymm (unbar_isSymm (hertz_isSymm sy)) (contDiffAt_unbar fun a b => (hertz_sm sm a b).two hp) k j
  rwa [hertz_vacuum isOpen_away sm (fun i j q hq => outgoing_wave (h2 i j) hq) hp k j] at h

/-- The space part of the wave: twice the second change of the source, late by the distance. -/
theorem sourceWave_space {Q : Fin 3 → Fin 3 → ℝ → ℝ} (hQ : ∀ i j, ContDiff ℝ ∞ (Q i j)) {p : Coord 4} (hp : space p ≠ 0) (i j : Fin 3) :
    sourceWave Q p i.succ j.succ = 2 * deriv (deriv (Q i j)) (p 0 - radius (space p)) / radius (space p) := by
  have h2 : ContDiff ℝ ∞ fun t => 2 * Q i j t := contDiff_const.mul (hQ i j)
  have e : ∀ f : ℝ → ℝ, deriv (fun t => 2 * f t) = fun t => 2 * deriv f t := fun f => funext fun t => deriv_const_mul_field _
  rw [sourceWave, hertz_ss, d_congr isOpen_away (fun q hq => d_out_zero h2 hq) 0 p hp, d_out_zero h2.deriv' hp, outgoing, e, e]

end RH.PairWaves

end

#print axioms RH.PairWaves.lorenz_vacuum
#print axioms RH.PairWaves.hertz_vacuum
#print axioms RH.PairWaves.outgoing_wave
#print axioms RH.PairWaves.source_vacuum
#print axioms RH.PairWaves.sourceWave_space
