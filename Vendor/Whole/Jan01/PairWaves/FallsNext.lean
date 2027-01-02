import Vendor.Whole.Jan01.PairWaves.BeyondNewton
import Vendor.Whole.Dec24.GravityLaw.Covariance.Fields

/-!
# Free fall in the field of slow bodies is the law of the action

Tom, 2027-01-02: "Derive it". The geodesics of `slowMetric` and the action of `light_action`, both to the first order beyond Newton, with one acceleration.

* `fallAcc`: the acceleration of free fall by the clock of slow bodies, from the symbols of the metric. `fall_acc`: a geodesic has it, with any clock of its own.
* **`fall_next`**: in `slowMetric` it is Newton's `∂_i U` and `ε²` times `nextAcc`, which is `(v² − 4U) ∂_iU − (3 ∂_tU + 4 v·∇U) v_i + ∂_iψ + 4 (∂_tV_i + v_j (∂_jV_i − ∂_iV_j))`.
* `actMom`, `actSlope`: the momentum of the action of a light body and its slope in the place. `act_rate`: how the momentum changes along a path. **`act_next`**: accelerations that obey the action have the same `nextAcc`.

**What it teaches.** The last part of `nextAcc` is the force of a magnet, `∂_tV + v × curl V` with a factor of 4: the drag of a mass that moves acts on a mass that moves.

**Triviality check.** The acceleration is in every book on the motion of planets. Here it is the limit of the tree's own `christoffel`, and its agreement with the action is an equality of two limits.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology RH.GravityLaw RH.GravityLaw.Linearised RH.GravityLaw.Calculus
open scoped Matrix

/-! ## 1. The acceleration of free fall -/

/-- The direction of a slow body in space and time: `1` in time, `ε v` in space. -/
def dirS (ε : ℝ) (v : Fin 4 → ℝ) (a : Fin 4) : ℝ := if a = 0 then 1 else ε * v a

/-- **The acceleration, by the clock of slow bodies, of a path that is a geodesic**: what the symbols of the metric say, with what only changes the clock taken off. -/
def fallAcc (g : MetricField 4) (ε : ℝ) (v : Fin 4 → ℝ) (q : Coord 4) (i : Fin 4) : ℝ :=
  (-(∑ a, ∑ b, christoffel g i a b q * dirS ε v a * dirS ε v b) + (∑ a, ∑ b, christoffel g 0 a b q * dirS ε v a * dirS ε v b) * (ε * v i)) / ε ^ 2

/-- The path `x`, by the clock `t = ε x⁰` of slow bodies. -/
def slowPath (ε : ℝ) (x : ℝ → Fin 4 → ℝ) (s : ℝ) : Coord 4 := fun a => if a = 0 then s else x (ε * s) a

/-- **It is that**: where the path is a geodesic, up to its clock, its acceleration is `fallAcc`. -/
theorem fall_acc {g : MetricField 4} {ε s c : ℝ} (hε : ε ≠ 0) {x : ℝ → Fin 4 → ℝ} {v : ℝ → Fin 4 → ℝ} {a : Fin 4 → ℝ} (dx : ∀ t i, HasDerivAt (fun t => x t i) (v t i) t) (dv : ∀ i, HasDerivAt (fun t => v t i) (a i) (ε * s))
    (geo : ∀ k, Covariance.geodesicResidual g (slowPath ε x) s k = c * deriv (fun u => slowPath ε x u k) s) {i : Fin 4} (hi : i ≠ 0) : a i = fallAcc g ε (v (ε * s)) (slowPath ε x s) i := by
  have l : ∀ u : ℝ, HasDerivAt (fun u : ℝ => ε * u) ε u := fun u => by simpa using (hasDerivAt_id u).const_mul ε
  have d : ∀ k u, HasDerivAt (fun u => slowPath ε x u k) (dirS ε (v (ε * u)) k) u := fun k u => by
    by_cases hk : k = 0
    · subst hk; simpa [slowPath, dirS] using hasDerivAt_id' u
    · have := HasDerivAt.comp u (dx (ε * u) k) (l u)
      simp only [slowPath, dirS, if_neg hk]; exact this.congr_deriv (by ring)
  have dd : ∀ k, deriv (fun u => deriv (fun w => slowPath ε x w k) u) s = if k = 0 then 0 else ε ^ 2 * a k := fun k => by
    have e : (fun u => deriv (fun w => slowPath ε x w k) u) = fun u => dirS ε (v (ε * u)) k := funext fun u => (d k u).deriv
    rw [e]
    by_cases hk : k = 0
    · subst hk; simp [dirS]
    · simp only [dirS, if_neg hk]
      exact ((HasDerivAt.comp s (dv k) (l s)).const_mul ε).deriv.trans (by ring)
  have r := fun k => geo k
  simp only [Covariance.geodesicResidual, dd, fun k => (d k s).deriv] at r
  have r0 := r 0; have ri := r i
  rw [if_pos rfl] at r0; rw [if_neg hi] at ri
  have d0 : dirS ε (v (ε * s)) 0 = 1 := by simp [dirS]
  have di : dirS ε (v (ε * s)) i = ε * v (ε * s) i := by simp [dirS, hi]
  rw [d0, mul_one, zero_add] at r0
  rw [di] at ri
  rw [fallAcc, eq_div_iff (pow_ne_zero 2 hε), r0]; linear_combination ri

/-! ## 2. To the first order beyond Newton -/

section next
variable {U ψ : Coord 4 → ℝ} {V : Fin 4 → Coord 4 → ℝ} {p : Coord 4}

/-- The first order beyond Newton's `∂_i U`. -/
def nextAcc (U ψ : Coord 4 → ℝ) (V : Fin 4 → Coord 4 → ℝ) (p : Coord 4) (v : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 - 4 * U p) * coordPartial i U p - (3 * coordPartial 0 U p + 4 * (v 1 * coordPartial 1 U p + v 2 * coordPartial 2 U p + v 3 * coordPartial 3 U p)) * v i + coordPartial i ψ p +
    4 * (coordPartial 0 (V i) p + (v 1 * (coordPartial 1 (V i) p - coordPartial i (V 1) p) + v 2 * (coordPartial 2 (V i) p - coordPartial i (V 2) p) + v 3 * (coordPartial 3 (V i) p - coordPartial i (V 3) p)))

theorem slow_inv (U ψ : Coord 4 → ℝ) (V : Fin 4 → Coord 4 → ℝ) (p : Coord 4) :
    Tendsto (fun ε => (slowMetric U ψ V ε (spotAt p ε))⁻¹) (𝓝[≠] 0) (𝓝 (eta 4)) ∧ ∀ᶠ ε in 𝓝[≠] (0 : ℝ), (slowMetric U ψ V ε (spotAt p ε)).det ≠ 0 := by
  have ne : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ≠ 0 := self_mem_nhdsWithin
  have G : Tendsto (fun ε => slowMetric U ψ V ε (spotAt p ε)) (𝓝[≠] 0) (𝓝 (eta 4)) := by
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    have c : Continuous fun ε : ℝ => eta 4 a b + ε ^ 2 * (partA U a b p + ε * partB V a b p + ε ^ 2 * partC U ψ a b p) := by fun_prop
    have t := c.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := {0}ᶜ))
    refine (t.congr' (ne.mono fun ε hε => ?_)).trans (le_of_eq (by simp))
    simp only [slowMetric, perturb, slowField, clock_spot p hε, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, entry]
  have dt : Tendsto (fun ε => (slowMetric U ψ V ε (spotAt p ε)).det) (𝓝[≠] 0) (𝓝 (eta 4).det) := ((continuous_id.matrix_det).tendsto (eta 4)).comp G
  refine ⟨?_, dt.eventually_ne eta_det_ne⟩
  have := (dt.inv₀ eta_det_ne).smul (((continuous_id.matrix_adjugate).tendsto (eta 4)).comp G)
  have e : (eta 4).det⁻¹ • (eta 4).adjugate = eta 4 := by rw [← Ring.inverse_eq_inv', ← Matrix.inv_def, eta_inv]
  rw [Function.id_def, e] at this
  refine this.congr fun ε => ?_
  rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl

/-- The sum of the changes of the field along the path. -/
def along4 (v : Fin 4 → ℝ) (D : Fin 4 → ℝ) : ℝ := D 0 + (v 1 * D 1 + v 2 * D 2 + v 3 * D 3)

/-- The lowered symbols, twice along the path. -/
def lowS (U ψ : Coord 4 → ℝ) (V : Fin 4 → Coord 4 → ℝ) (ε : ℝ) (v : Fin 4 → ℝ) (p : Coord 4) (l : Fin 4) : ℝ := ∑ a, ∑ b, lowered (slowField U ψ V ε) l a b (spotAt p ε) * dirS ε v a * dirS ε v b

theorem rest_d (hU : ContDiffAt ℝ 2 U p) (hψ : ContDiffAt ℝ 2 ψ p) (x : Fin 4) : coordPartial x (fun q => 2 * ψ q - 2 * U q ^ 2) p = 2 * coordPartial x ψ p - 4 * (U p * coordPartial x U p) := by
  have a := hU.differentiableAt (by norm_num); have b := hψ.differentiableAt (by norm_num)
  have e1 : (fun q => 2 * ψ q - 2 * U q ^ 2) = fun q => 2 * ψ q - 2 * (U q * U q) := funext fun q => by ring
  rw [e1, coordPartial_sub (b.const_mul 2) ((a.fun_mul a).const_mul 2), coordPartial_const_mul, coordPartial_const_mul, Covariance.coordPartial_mul x a a]; ring

/-- The first changes of an entry. -/
def jetA (ε : ℝ) (u c : Fin 4 → ℝ) (w : Fin 4 → Fin 4 → ℝ) (x a b : Fin 4) : ℝ :=
  (if a = b then 2 * u x else 0) + ε * (if a = 0 then (if b = 0 then 0 else -4 * w b x) else if b = 0 then -4 * w a x else 0) + ε ^ 2 * (if a = 0 then (if b = 0 then c x else 0) else 0)

theorem entry_jetA (hU : ContDiffAt ℝ 2 U p) (hψ : ContDiffAt ℝ 2 ψ p) (hV : ∀ a, ContDiffAt ℝ 2 (V a) p) (ε : ℝ) (x a b : Fin 4) : coordPartial x (entry U ψ V ε a b) p =
    jetA ε (fun x => coordPartial x U p) (fun x => coordPartial x (fun q => 2 * ψ q - 2 * U q ^ 2) p) (fun c x => coordPartial x (V c) p) x a b := by
  have z : coordPartial x (fun _ : Coord 4 => (0 : ℝ)) p = 0 := coordPartial_const _ _ _
  have A : partA U a b = if a = b then (fun q => 2 * U q) else fun _ => 0 := by funext q; unfold partA; split_ifs <;> rfl
  have B : partB V a b = if a = 0 then (if b = 0 then (fun _ => 0) else fun q => -4 * V b q) else if b = 0 then fun q => -4 * V a q else fun _ => 0 := by funext q; unfold partB; split_ifs <;> rfl
  have C : partC U ψ a b = if a = 0 then (if b = 0 then (fun q => 2 * ψ q - 2 * U q ^ 2) else fun _ => 0) else fun _ => 0 := by funext q; unfold partC; split_ifs <;> rfl
  rw [entry_d hU hψ hV, jetA, A, B, C]
  split_ifs <;> simp only [coordPartial_const_mul, z]

theorem lowS_eq (hU : ContDiffAt ℝ 2 U p) (hψ : ContDiffAt ℝ 2 ψ p) (hV : ∀ a, ContDiffAt ℝ 2 (V a) p) {ε : ℝ} (hε : ε ≠ 0) (v : Fin 4 → ℝ) :
    (∀ i, i ≠ 0 → lowS U ψ V ε v p i = -2 * coordPartial i U p + ε ^ 2 * (-8 * along4 v (fun x => coordPartial x (V i) p) + 4 * v i * along4 v (fun x => coordPartial x U p) - 2 * coordPartial i ψ p + 4 * (U p * coordPartial i U p) +
        8 * (v 1 * coordPartial i (V 1) p + v 2 * coordPartial i (V 2) p + v 3 * coordPartial i (V 3) p) - 2 * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) * coordPartial i U p)) ∧
      ∃ r : ℝ, lowS U ψ V ε v p 0 = ε * (4 * along4 v (fun x => coordPartial x U p) - 2 * coordPartial 0 U p) + ε ^ 3 * r ∧
        r = 2 * along4 v (fun x => coordPartial x (fun q => 2 * ψ q - 2 * U q ^ 2) p) - 8 * (v 1 * along4 v (fun x => coordPartial x (V 1) p) + v 2 * along4 v (fun x => coordPartial x (V 2) p) + v 3 * along4 v (fun x => coordPartial x (V 3) p)) -
          coordPartial 0 (fun q => 2 * ψ q - 2 * U q ^ 2) p + 8 * (v 1 * coordPartial 0 (V 1) p + v 2 * coordPartial 0 (V 2) p + v 3 * coordPartial 0 (V 3) p) - 2 * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) * coordPartial 0 U p := by
  have c : ∀ x a b, coordPartial x (fun q => slowField U ψ V ε q a b) (spotAt p ε) = wt ε x * jetA ε (fun x => coordPartial x U p) (fun x => coordPartial x (fun q => 2 * ψ q - 2 * U q ^ 2) p) (fun c x => coordPartial x (V c) p) x a b := fun x a b => by
    have := clock_d (F := entry U ψ V ε a b) (ε := ε) (d := 0) (q := spotAt p ε) (by rw [clock_spot p hε]; exact (entry_smooth hU hψ hV ε a b).differentiableAt (by norm_num)) x
    rw [clock_spot p hε, entry_jetA hU hψ hV] at this; exact this
  constructor
  · intro i hi
    have R := rest_d hU hψ i
    simp only [lowS, lowered, c]
    generalize coordPartial i (fun q => 2 * ψ q - 2 * U q ^ 2) p = R' at R
    fin_cases i
    · exact absurd rfl hi
    all_goals
      simp [Fin.sum_univ_four, jetA, wt, dirS, along4] at R ⊢
      linear_combination (-(ε ^ 2)) * rest_d hU hψ _
  · refine ⟨_, ?_, rfl⟩
    simp only [lowS, lowered, c]
    simp [Fin.sum_univ_four, jetA, wt, dirS, along4]; ring

/-- **A body that falls freely in the field of slow bodies has Newton's acceleration and `ε²` times `nextAcc`.** -/
theorem fall_next (hU : ContDiffAt ℝ 2 U p) (hψ : ContDiffAt ℝ 2 ψ p) (hV : ∀ a, ContDiffAt ℝ 2 (V a) p) (v : Fin 4 → ℝ) {i : Fin 4} (hi : i ≠ 0) :
    Tendsto (fun ε => (fallAcc (slowMetric U ψ V ε) ε v (spotAt p ε) i - coordPartial i U p) / ε ^ 2) (𝓝[≠] 0) (𝓝 (nextAcc U ψ V p v i)) := by
  have ne : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ≠ 0 := self_mem_nhdsWithin
  have T : ∀ {f : ℝ → ℝ}, Continuous f → Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := fun hf => hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨I, dn⟩ := slow_inv U ψ V p
  have el : ∀ {F : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {F₀ : Matrix (Fin 4) (Fin 4) ℝ}, Tendsto F (𝓝[≠] 0) (𝓝 F₀) → ∀ a b, Tendsto (fun ε => F ε a b) (𝓝[≠] 0) (𝓝 (F₀ a b)) := fun hF a b => ((continuous_id.matrix_elem a b).tendsto _).comp hF
  -- the symbols along the path
  have S : ∀ ε, ε ≠ 0 → ∀ k, ∑ a, ∑ b, christoffel (slowMetric U ψ V ε) k a b (spotAt p ε) * dirS ε v a * dirS ε v b = ε ^ 2 * (1 / 2 * ∑ l, (slowMetric U ψ V ε (spotAt p ε))⁻¹ k l * lowS U ψ V ε v p l) := fun ε _ k => by
    have e : ∀ a b, christoffel (slowMetric U ψ V ε) k a b (spotAt p ε) = ε ^ 2 * (1 / 2 * ∑ l, (slowMetric U ψ V ε (spotAt p ε))⁻¹ k l * lowered (slowField U ψ V ε) l a b (spotAt p ε)) := fun a b => by
      rw [slowMetric, christoffel_perturb]; rfl
    simp only [e, lowS, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  -- the field at the place, and the inverse once more
  obtain ⟨H, hH⟩ : ∃ H : ℝ → Matrix (Fin 4) (Fin 4) ℝ, H = fun ε => slowField U ψ V ε (spotAt p ε) := ⟨_, rfl⟩
  have HT : Tendsto H (𝓝[≠] 0) (𝓝 (Matrix.of fun a b => partA U a b p)) := by
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    have t := T (f := fun ε => partA U a b p + ε * partB V a b p + ε ^ 2 * partC U ψ a b p) (by fun_prop)
    refine (t.congr' (ne.mono fun ε hε => ?_)).trans (le_of_eq (by simp))
    rw [hH]; show _ = entry U ψ V ε a b (clock ε 0 (spotAt p ε)); rw [clock_spot p hε]; rfl
  have XT : Tendsto (fun ε => eta 4 * H ε * (slowMetric U ψ V ε (spotAt p ε))⁻¹) (𝓝[≠] 0) (𝓝 (Matrix.of fun a b => partA U a b p)) := by
    have e : eta 4 * (Matrix.of fun a b => partA U a b p) * eta 4 = Matrix.of fun a b => partA U a b p := by
      have : (Matrix.of fun a b => partA U a b p) = (2 * U p) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by ext a b; simp [partA, Matrix.one_apply]
      rw [this, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, eta_mul_eta]
    have := ((tendsto_const_nhds (x := eta 4) (f := 𝓝[≠] (0 : ℝ))).mul HT).mul I
    rwa [e] at this
  have step : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ k l, (slowMetric U ψ V ε (spotAt p ε))⁻¹ k l = eta 4 k l - ε ^ 2 * (eta 4 * H ε * (slowMetric U ψ V ε (spotAt p ε))⁻¹) k l := by
    filter_upwards [dn] with ε hd k l
    have := congrFun (congrFun (inv_step (E := eta 4) (h := slowField U ψ V ε) (p := spotAt p ε) (s := ε ^ 2) eta_det_ne hd) k) l
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, eta_inv] at this; rw [hH]; exact this
  -- the lowered symbols have limits
  have LT : ∀ l, Tendsto (fun ε => lowS U ψ V ε v p l) (𝓝[≠] 0) (𝓝 (if l = 0 then 0 else -2 * coordPartial l U p)) := fun l => by
    by_cases hl : l = 0
    · subst hl
      obtain ⟨r, -, hr⟩ := (lowS_eq hU hψ hV one_ne_zero v).2
      have t := T (f := fun ε => ε * (4 * along4 v (fun x => coordPartial x U p) - 2 * coordPartial 0 U p) + ε ^ 3 * r) (by fun_prop)
      refine (t.congr' (ne.mono fun ε hε => ?_)).trans (le_of_eq (by simp))
      obtain ⟨r', h1, h2⟩ := (lowS_eq hU hψ hV hε v).2
      rw [h1, h2, hr]
    · have t := T (f := fun ε => -2 * coordPartial l U p + ε ^ 2 * (-8 * along4 v (fun x => coordPartial x (V l) p) + 4 * v l * along4 v (fun x => coordPartial x U p) - 2 * coordPartial l ψ p + 4 * (U p * coordPartial l U p) +
        8 * (v 1 * coordPartial l (V 1) p + v 2 * coordPartial l (V 2) p + v 3 * coordPartial l (V 3) p) - 2 * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) * coordPartial l U p)) (by fun_prop)
      refine (t.congr' (ne.mono fun ε hε => ((lowS_eq hU hψ hV hε v).1 l hl).symm)).trans (le_of_eq (by simp [hl]))
  obtain ⟨r, -, hr⟩ := (lowS_eq hU hψ hV one_ne_zero v).2
  have q1 : Tendsto (fun ε => ∑ l, (eta 4 * H ε * (slowMetric U ψ V ε (spotAt p ε))⁻¹) i l * lowS U ψ V ε v p l) (𝓝[≠] 0) (𝓝 (∑ l, partA U i l p * if l = 0 then 0 else -2 * coordPartial l U p)) := tendsto_finsetSum _ fun l _ => (el XT i l).mul (LT l)
  have q2 : Tendsto (fun ε => ∑ l, (eta 4 * H ε * (slowMetric U ψ V ε (spotAt p ε))⁻¹) 0 l * lowS U ψ V ε v p l) (𝓝[≠] 0) (𝓝 (∑ l, partA U 0 l p * if l = 0 then 0 else -2 * coordPartial l U p)) := tendsto_finsetSum _ fun l _ => (el XT 0 l).mul (LT l)
  have main := ((tendsto_const_nhds (x := -(1 / 2 : ℝ) * (-8 * along4 v (fun x => coordPartial x (V i) p) + 4 * v i * along4 v (fun x => coordPartial x U p) - 2 * coordPartial i ψ p + 4 * (U p * coordPartial i U p) +
        8 * (v 1 * coordPartial i (V 1) p + v 2 * coordPartial i (V 2) p + v 3 * coordPartial i (V 3) p) - 2 * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) * coordPartial i U p))).add (q1.const_mul (1 / 2 : ℝ))).add
      (((T (f := fun ε => -(4 * along4 v (fun x => coordPartial x U p) - 2 * coordPartial 0 U p) - ε ^ 2 * r) (by fun_prop)).sub ((T continuous_id).mul q2)).const_mul (1 / 2 * v i))
  refine (main.congr' ?_).trans (le_of_eq ?_)
  · filter_upwards [ne, step] with ε hε hs
    obtain ⟨r', h1, h2⟩ := (lowS_eq hU hψ hV hε v).2
    have hi' := (lowS_eq hU hψ hV hε v).1 i hi
    have er : r' = r := by rw [h2, hr]
    rw [er] at h1
    have sum : ∀ k, ∑ l, (slowMetric U ψ V ε (spotAt p ε))⁻¹ k l * lowS U ψ V ε v p l = (if k = 0 then -1 else 1) * lowS U ψ V ε v p k - ε ^ 2 * ∑ l, (eta 4 * H ε * (slowMetric U ψ V ε (spotAt p ε))⁻¹) k l * lowS U ψ V ε v p l := fun k => by
      have e1 : ∑ l, eta 4 k l * lowS U ψ V ε v p l = (if k = 0 then -1 else 1) * lowS U ψ V ε v p k := by simp only [eta, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [← e1, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [hs k l]; ring
    rw [fallAcc, S ε hε, S ε hε, sum, sum, if_neg hi, if_pos rfl, h1, hi']
    simp only [id]
    generalize ∑ l, (eta 4 * H ε * (slowMetric U ψ V ε (spotAt p ε))⁻¹) i l * lowS U ψ V ε v p l = A
    generalize ∑ l, (eta 4 * H ε * (slowMetric U ψ V ε (spotAt p ε))⁻¹) 0 l * lowS U ψ V ε v p l = B
    field_simp; ring
  · congr 1
    have s1 : (∑ l, partA U i l p * if l = 0 then 0 else -2 * coordPartial l U p) = 2 * U p * (-2 * coordPartial i U p) := by
      simp only [partA, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, if_neg hi]
    have s2 : (∑ l, partA U 0 l p * if l = 0 then 0 else -2 * coordPartial l U p) = 0 := by
      simp only [partA, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_zero]
    rw [s1, s2]; simp only [nextAcc, along4, id]; ring
end next

/-! ## 3. The law of the action -/

/-- The momentum of `light_action` in the direction `i`, and its slope in the place: `½v² + U + ε² (⅛v⁴ + (3/2)U v² − 4V·v − ½U² + ψ)`. -/
def actMom (U : Coord 4 → ℝ) (V : Fin 4 → Coord 4 → ℝ) (ε : ℝ) (v : Fin 4 → ℝ) (p : Coord 4) (i : Fin 4) : ℝ := v i + ε ^ 2 * ((v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2 * v i + 3 * U p * v i - 4 * V i p)
def actSlope (U ψ : Coord 4 → ℝ) (V : Fin 4 → Coord 4 → ℝ) (ε : ℝ) (v : Fin 4 → ℝ) (p : Coord 4) (i : Fin 4) : ℝ :=
  coordPartial i U p + ε ^ 2 * (3 / 2 * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) * coordPartial i U p - 4 * (v 1 * coordPartial i (V 1) p + v 2 * coordPartial i (V 2) p + v 3 * coordPartial i (V 3) p) - U p * coordPartial i U p + coordPartial i ψ p)

/-- How the momentum changes along a path with the acceleration `a`. -/
def actRate (U : Coord 4 → ℝ) (V : Fin 4 → Coord 4 → ℝ) (ε : ℝ) (v a : Fin 4 → ℝ) (p : Coord 4) (i : Fin 4) : ℝ :=
  a i + ε ^ 2 * ((v 1 * a 1 + v 2 * a 2 + v 3 * a 3) * v i + (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2 * a i + 3 * (along4 v (fun x => coordPartial x U p) * v i + U p * a i) - 4 * along4 v (fun x => coordPartial x (V i) p))

theorem act_rate {U : Coord 4 → ℝ} {V : Fin 4 → Coord 4 → ℝ} {ε t : ℝ} {x v : ℝ → Fin 4 → ℝ} {a : Fin 4 → ℝ} (x0 : ∀ t, x t 0 = t) (dx : ∀ t i, i ≠ 0 → HasDerivAt (fun t => x t i) (v t i) t) (dv : ∀ i, HasDerivAt (fun t => v t i) (a i) t)
    (hU : DifferentiableAt ℝ U (x t)) (hV : ∀ i, DifferentiableAt ℝ (V i) (x t)) (i : Fin 4) : HasDerivAt (fun t => actMom U V ε (v t) (x t) i) (actRate U V ε (v t) a (x t) i) t := by
  have d0 : HasDerivAt (fun t => x t 0) 1 t := by simpa [x0] using hasDerivAt_id' t
  have dd : ∀ k, HasDerivAt (fun t => x t k) (if k = 0 then 1 else v t k) t := fun k => by
    by_cases h : k = 0
    · subst h; simpa using d0
    · simpa [h] using dx t k h
  have al : ∀ {f : Coord 4 → ℝ}, DifferentiableAt ℝ f (x t) → HasDerivAt (fun t => f (x t)) (along4 (v t) fun k => coordPartial k f (x t)) t := fun {f} hf => by
    have := Covariance.hasDerivAt_along (γ := x) hf (differentiableAt_pi.2 fun k => (dd k).differentiableAt)
    refine this.congr_deriv ?_
    simp only [fun k => (dd k).deriv, Fin.sum_univ_four, along4]; simp; ring
  have s := (((dv 1).fun_pow 2).fun_add ((dv 2).fun_pow 2)).fun_add ((dv 3).fun_pow 2)
  refine ((dv i).fun_add (((((s.div_const 2).fun_mul (dv i)).fun_add (((al hU).const_mul 3).fun_mul (dv i))).fun_sub ((al (hV i)).const_mul 4)).const_mul (ε ^ 2))).congr_deriv ?_
  simp only [actRate]; push_cast; ring

/-- **The two laws are one, to the first order beyond Newton**: accelerations `a_ε` that obey the action have Newton's acceleration and `ε²` times the same `nextAcc`. -/
theorem act_next {U ψ : Coord 4 → ℝ} {V : Fin 4 → Coord 4 → ℝ} {p : Coord 4} {v : Fin 4 → ℝ} {a : ℝ → Fin 4 → ℝ} (ha : ∀ i, i ≠ 0 → Tendsto (fun ε => a ε i) (𝓝[≠] 0) (𝓝 (coordPartial i U p)))
    (law : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ i, i ≠ 0 → actRate U V ε v (a ε) p i = actSlope U ψ V ε v p i) {i : Fin 4} (hi : i ≠ 0) : Tendsto (fun ε => (a ε i - coordPartial i U p) / ε ^ 2) (𝓝[≠] 0) (𝓝 (nextAcc U ψ V p v i)) := by
  have ne : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ≠ 0 := self_mem_nhdsWithin
  have h1 := ha 1 (by decide); have h2 := ha 2 (by decide); have h3 := ha 3 (by decide); have h := ha i hi
  have t := (tendsto_const_nhds (x := 3 / 2 * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) * coordPartial i U p - 4 * (v 1 * coordPartial i (V 1) p + v 2 * coordPartial i (V 2) p + v 3 * coordPartial i (V 3) p) - U p * coordPartial i U p + coordPartial i ψ p)).sub
    ((((((h1.const_mul (v 1)).add (h2.const_mul (v 2))).add (h3.const_mul (v 3))).mul_const (v i)).add (h.const_mul ((v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) / 2))).add
      ((((h.const_mul (U p)).const_add (along4 v (fun x => coordPartial x U p) * v i)).const_mul 3).sub_const (4 * along4 v (fun x => coordPartial x (V i) p))))
  refine (t.congr' ?_).trans (le_of_eq ?_)
  · filter_upwards [ne, law] with ε hε hl
    have l := hl i hi
    rw [actRate, actSlope] at l
    rw [eq_div_iff (pow_ne_zero 2 hε)]; linear_combination -l
  · congr 1; simp only [nextAcc, along4]; ring

end RH.PairWaves

end

#print axioms RH.PairWaves.fall_acc
#print axioms RH.PairWaves.fall_next
#print axioms RH.PairWaves.act_rate
#print axioms RH.PairWaves.act_next
