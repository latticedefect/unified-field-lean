import Vendor.Whole.Jan01.MatterFlow.OneForce

/-!
# The universe at rest: what rings under gravity dies away under the flow

Tom, 2027-01-01: "chase it from one_force_two_laws with matter in it". Without matter the closed universe cannot stand still. With matter it can (Einstein's static universe of 1917), and there the two laws of `OneForce.lean` can be compared: one force, as an acceleration and as a velocity.

* **`rest_is_round`**: where the force with the push is zero on all three sides, the sides are equal. **`static_iff`**: a closed universe with a fluid and `Λ` that does not change solves Einstein's equations exactly when it is round, `κ(ρ + P) = ½ e^{−2a}` and `κρ + Λ = ¾ e^{−2a}`. `rest_needs_matter`: so it has `κ(ρ + P) > 0`.
* **`force_first_order`**: for a fluid with `P = wρ`, a small change `δ` of the sides away from rest changes the force by `−2e^{4a} δᵢ + ¼(3 + w) e^{4a} Σδ`, one table for both laws.
* **`square_of_the_rate`**: so `e^{λt} v` solves gravity's law to first order exactly when `e^{λ²t} v` solves the flow's. **Every rate of the flow is the square of a rate of gravity.**
* **`shape_rings`** and **`shape_fades`**: a change of shape (`Σδ = 0`) goes round and round under gravity, `cos(√2 e^{2a} t)`, and dies away under the flow, `e^{−2e^{4a} t}`. `size_runs`: a change of size runs away under both when `w > −1/3`, with the rates `½√(1 + 3w) e^{2a}` and its square.
* `dust_runs`: for dust the rate of gravity in the universe's own time is `√Λ`, Eddington's instability of 1930. **`radiation_runs`**: for radiation it is `2√(Λ/3)`, and the tree's Friedmann equation gives the same (`friedmann_agrees`). That is the matter of `RH.GaugeUniverse.static_iff`, the universe at rest held up by an `SU(2)` field, whose instability was left open there; here it is, to first order.
* `shape_tone`: in the universe's own time the square of the tone of a change of shape is `4/3` of the scalar curvature of space, whatever the matter.

**What it teaches.** The flow is what is left of gravity when an acceleration is read as a velocity. What makes space round under the flow is what makes it ring under gravity, and the minus sign that is a decay in one is a tone in the other.

**Triviality check.** `square_of_the_rate` holds for any force at any point of rest: it is `x'' = Mx` beside `y' = My`. What is particular is that this universe has a point of rest in both laws, which needs matter, and the table `M`. The static universe and its instability are Einstein's and Eddington's.

**Not here.** That the full motion near the point of rest follows the first order. Waves that change from place to place: only the changes that keep space homogeneous are here. That these are the lowest gravitons of `RH.SphereWaves.graviton_count`, of which there are five for one hand, is not proved: the count there is of the curvature in empty space, and here there is matter. The times are the gauge time `t` of the billiard; in the universe's own time each rate is divided by `e^{3a}`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MatterFlow

open RH.GravityLaw RH.GravityLaw.BianchiNine RH.GravityLaw.Friedmann RH.HalphenFlow
open RH.GravityLaw.DeWittWave (dewitt dewitt_eq)
open Real (exp cos sin)

/-! ## 1. Where both laws stand still -/

/-- **Where the force is the same on all three sides, the sides are equal.** So a point of rest is round. -/
theorem rest_is_round {c : Fin 3 → ℝ} {p : ℝ} (h : ∀ i, wallForce c i + p = 0) : c 0 = c 1 ∧ c 1 = c 2 := by
  refine (anisoRate_le c).2 ?_
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have e0 : wallForce c 0 = -p := by linarith
  have e1 : wallForce c 1 = -p := by linarith
  have e2 : wallForce c 2 = -p := by linarith
  rw [anisoRate, e0, e1, e2]; ring

theorem force_round (a : ℝ) (i : Fin 3) : wallForce (fun _ => a) i = -(1 / 2) * exp (2 * a) ^ 2 := by rw [wallForce, exp_four]; ring

theorem exp_three (a : ℝ) : exp (2 * ∑ _k : Fin 3, a) = exp (2 * a) ^ 3 := by rw [← Real.exp_nat_mul]; congr 1; simp; ring

/-- **Einstein's static universe.** A closed universe that does not change, with a fluid of constant density and pressure, solves Einstein's equations exactly when it is round and the matter and `Λ` have these two values. -/
theorem static_iff (c : Fin 3 → ℝ) (κ Λ ρ P : ℝ) :
    EinsteinEquation (mixmasterMetric fun i _ => c i) Λ κ (fluid (fun i _ => c i) (fun _ => ρ) fun _ => P) (eulerSlab Set.univ) ↔
      ∃ a, (∀ i, c i = a) ∧ κ * (ρ + P) = 1 / 2 * (exp (2 * a))⁻¹ ∧ κ * ρ + Λ = 3 / 4 * (exp (2 * a))⁻¹ := by
  rw [einstein_fluid_iff isOpen_univ fun i => contDiffOn_const]
  have d0 : dewitt (fun _ : Fin 3 => (0 : ℝ)) = 0 := by rw [dewitt_eq]; ring
  simp only [Set.mem_univ, deriv_const', d0, zero_add, forall_const]
  have key : ∀ X : ℝ, X ≠ 0 → (X⁻¹ * X ^ 3 = X ^ 2) := fun X hX => by field_simp
  constructor
  · rintro ⟨h, hi⟩
    obtain ⟨h01, h12⟩ := rest_is_round (c := c) (p := push κ Λ ρ P c) fun i => (hi i).symm
    have hc : c = fun _ => c 0 := funext fun i => by fin_cases i; exacts [rfl, h01.symm, (h01.trans h12).symm]
    have h0 := hi 0
    rw [hc] at h h0
    rw [← sum_force, force_round, force_round, force_round, exp_three] at h
    rw [force_round, push, exp_three] at h0
    have hX := Real.exp_pos (2 * c 0)
    have k := key _ hX.ne'
    refine ⟨c 0, fun i => congrFun hc i, ?_, ?_⟩ <;> refine mul_right_cancel₀ (pow_ne_zero 3 hX.ne') ?_
    · linear_combination h + 2 * h0 - 1 / 2 * k
    · linear_combination h / 2 - 3 / 4 * k
  · rintro ⟨a, hc, h1, h2⟩
    have hc' : c = fun _ => a := funext hc
    have hX := Real.exp_pos (2 * a)
    have k := key _ hX.ne'
    rw [hc']
    refine ⟨?_, fun i => ?_⟩
    · rw [← sum_force, force_round, force_round, force_round, exp_three]
      linear_combination 2 * exp (2 * a) ^ 3 * h2 + 3 / 2 * k
    · rw [force_round, push, exp_three]
      linear_combination -(exp (2 * a) ^ 3) * h2 + exp (2 * a) ^ 3 / 2 * h1 - 1 / 2 * k

/-- **A closed universe cannot stand still without matter**: `κ(ρ + P) > 0`. `Λ` alone does not do it. -/
theorem rest_needs_matter {c : Fin 3 → ℝ} {κ Λ ρ P : ℝ} (h : EinsteinEquation (mixmasterMetric fun i _ => c i) Λ κ (fluid (fun i _ => c i) (fun _ => ρ) fun _ => P) (eulerSlab Set.univ)) : 0 < κ * (ρ + P) := by
  obtain ⟨a, -, h1, -⟩ := (static_iff c κ Λ ρ P).1 h
  rw [h1]; positivity

/-! ## 2. The one table -/

/-- The force of both laws with a fluid `P = wρ`, whose density falls as `e^{−(1+w)Σb}` while the universe grows. -/
def law (κ Λ ρ₀ w : ℝ) (b : Fin 3 → ℝ) (i : Fin 3) : ℝ := wallForce b i + push κ Λ (ρ₀ * exp (-(1 + w) * ∑ k, b k)) (w * (ρ₀ * exp (-(1 + w) * ∑ k, b k))) b

/-- The table of first changes at rest, in units of `e^{4a}`. -/
def table (w : ℝ) (δ : Fin 3 → ℝ) (i : Fin 3) : ℝ := -2 * δ i + (3 + w) / 4 * ∑ k, δ k

/-- **The force near the point of rest, to first order.** -/
theorem force_first_order {κ Λ ρ₀ w a : ℝ} (h1 : κ * ((1 + w) * (ρ₀ * exp (-(1 + w) * (3 * a)))) = 1 / 2 * (exp (2 * a))⁻¹) (h2 : κ * (ρ₀ * exp (-(1 + w) * (3 * a))) + Λ = 3 / 4 * (exp (2 * a))⁻¹) (δ : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun ε => law κ Λ ρ₀ w (fun k => a + ε * δ k) i) (exp (2 * a) ^ 2 * table w δ i) 0 := by
  have hl : ∀ k, HasDerivAt (fun ε : ℝ => a + ε * δ k) (δ k) 0 := fun k => by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (δ k)).const_add a
  have hx : ∀ k, HasDerivAt (fun ε : ℝ => exp (2 * (a + ε * δ k))) (exp (2 * a) * (2 * δ k)) 0 := fun k => by simpa using ((hl k).const_mul 2).exp
  have hS : HasDerivAt (fun ε : ℝ => ∑ k, (a + ε * δ k)) (∑ k, δ k) 0 := HasDerivAt.fun_sum fun k _ => hl k
  have hF : HasDerivAt (fun ε : ℝ => wallForce (fun k => a + ε * δ k) i) (-(2 * exp (2 * a) ^ 2 * δ i)) 0 := by
    have h := ((((hx (i + 1)).fun_sub (hx (i + 2))).fun_pow 2).fun_sub ((hx i).fun_pow 2)).const_mul (1 / 2 : ℝ)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => ?_)).congr_deriv ?_
    · simp only [wallForce, exp_four]
    · simp; ring
  have hE := (hS.const_mul 2).exp
  have hR := (hS.const_mul (-(1 + w))).exp
  have hP := hE.fun_mul ((((hR.const_mul ρ₀).fun_sub ((hR.const_mul ρ₀).const_mul w)).const_mul κ |>.div_const 2).add_const Λ)
  refine (hF.fun_add hP).congr_deriv ?_
  have s0 : ∑ k : Fin 3, (a + 0 * δ k) = 3 * a := by simp
  have e3 : exp (2 * (3 * a)) = exp (2 * a) ^ 3 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hX := Real.exp_ne_zero (2 * a)
  have k : (exp (2 * a))⁻¹ * exp (2 * a) ^ 3 = exp (2 * a) ^ 2 := by field_simp
  rw [s0, e3, table]
  generalize exp (-(1 + w) * (3 * a)) = R at *
  generalize exp (2 * a) = X at *
  generalize ∑ k, δ k = S
  linear_combination (2 * S * X ^ 3) * h2 - (S * X ^ 3 * ((1 - w) / 2 + 1)) * h1 + (S * (3 / 2 - ((1 - w) / 2 + 1) / 2)) * k

/-! ## 3. The two clocks -/

/-- **Every rate of the flow is the square of a rate of gravity.** For any table `M` and any complex `λ`: `e^{λt} v` has the acceleration `M` of itself exactly when `e^{λ²t} v` has the velocity `M` of itself. -/
theorem square_of_the_rate {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (l : ℂ) :
    (∀ (t : ℂ) i, HasDerivAt (fun t => l * Complex.exp (l * t) * v i) ((M.mulVec fun k => Complex.exp (l * t) * v k) i) t) ↔ ∀ (t : ℂ) i, HasDerivAt (fun t => Complex.exp (l ^ 2 * t) * v i) ((M.mulVec fun k => Complex.exp (l ^ 2 * t) * v k) i) t := by
  have de : ∀ m t : ℂ, HasDerivAt (fun t => Complex.exp (m * t)) (Complex.exp (m * t) * m) t := fun m t => by simpa using ((hasDerivAt_id t).const_mul m).cexp
  have out : ∀ (z : ℂ) i, (M.mulVec fun k => z * v k) i = z * M.mulVec v i := fun z i => by simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  have g : (∀ (t : ℂ) i, HasDerivAt (fun t => l * Complex.exp (l * t) * v i) ((M.mulVec fun k => Complex.exp (l * t) * v k) i) t) ↔ ∀ i, l ^ 2 * v i = M.mulVec v i := by
    constructor
    · intro h i
      have h1 := (h 0 i).unique (((de l 0).const_mul l).mul_const (v i))
      rw [out] at h1; simp at h1; rw [h1]; ring
    · intro h t i
      refine (((de l t).const_mul l).mul_const (v i)).congr_deriv ?_
      rw [out, ← h i]; ring
  have f : (∀ (t : ℂ) i, HasDerivAt (fun t => Complex.exp (l ^ 2 * t) * v i) ((M.mulVec fun k => Complex.exp (l ^ 2 * t) * v k) i) t) ↔ ∀ i, l ^ 2 * v i = M.mulVec v i := by
    constructor
    · intro h i
      have h1 := (h 0 i).unique ((de (l ^ 2) 0).mul_const (v i))
      rw [out] at h1; simp at h1; exact h1.symm
    · intro h t i
      refine ((de (l ^ 2) t).mul_const (v i)).congr_deriv ?_
      rw [out, ← h i]; ring
  rw [g, f]

theorem table_shape (w : ℝ) {δ : Fin 3 → ℝ} (h : ∑ k, δ k = 0) (i : Fin 3) : table w δ i = -2 * δ i := by rw [table, h, mul_zero, add_zero]

theorem table_size (w z : ℝ) (i : Fin 3) : table w (fun _ => z) i = (1 + 3 * w) / 4 * z := by simp [table]; ring

/-- **A change of shape rings under gravity**: `cos(√2 e^{2a} t) δ` has the acceleration that the table gives it. -/
theorem shape_rings (w a : ℝ) {δ : Fin 3 → ℝ} (h : ∑ k, δ k = 0) (t : ℝ) (i : Fin 3) :
    deriv (deriv fun t => cos (√2 * exp (2 * a) * t) * δ i) t = exp (2 * a) ^ 2 * table w (fun k => cos (√2 * exp (2 * a) * t) * δ k) i := by
  have hs : ∑ k, cos (√2 * exp (2 * a) * t) * δ k = 0 := by rw [← Finset.mul_sum, h, mul_zero]
  rw [table_shape w hs]
  have hl : ∀ t, HasDerivAt (fun t : ℝ => √2 * exp (2 * a) * t) (√2 * exp (2 * a)) t := fun t => by simpa using (hasDerivAt_id t).const_mul (√2 * exp (2 * a))
  have e : deriv (fun t => cos (√2 * exp (2 * a) * t) * δ i) = fun t => -sin (√2 * exp (2 * a) * t) * (√2 * exp (2 * a)) * δ i := funext fun t => ((hl t).cos.mul_const (δ i)).deriv
  rw [e, (((hl t).sin.fun_neg.mul_const (√2 * exp (2 * a))).mul_const (δ i)).deriv]
  linear_combination (-(cos (√2 * exp (2 * a) * t) * exp (2 * a) ^ 2 * δ i)) * Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

/-- **And it dies away under the flow**, at the square of that rate: `e^{−2e^{4a} t} δ` has the velocity that the same table gives it. -/
theorem shape_fades (w a : ℝ) {δ : Fin 3 → ℝ} (h : ∑ k, δ k = 0) (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun t => exp (-(√2 * exp (2 * a)) ^ 2 * t) * δ i) (exp (2 * a) ^ 2 * table w (fun k => exp (-(√2 * exp (2 * a)) ^ 2 * t) * δ k) i) t := by
  have hs : ∑ k, exp (-(√2 * exp (2 * a)) ^ 2 * t) * δ k = 0 := by rw [← Finset.mul_sum, h, mul_zero]
  rw [table_shape w hs]
  have hl : HasDerivAt (fun t : ℝ => -(√2 * exp (2 * a)) ^ 2 * t) (-(√2 * exp (2 * a)) ^ 2) t := by simpa using (hasDerivAt_id t).const_mul (-(√2 * exp (2 * a)) ^ 2)
  refine (hl.exp.mul_const (δ i)).congr_deriv ?_
  linear_combination (-(exp (-(√2 * exp (2 * a)) ^ 2 * t) * exp (2 * a) ^ 2 * δ i)) * Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

/-- The rate at which the size runs away under gravity. -/
def runRate (w a : ℝ) : ℝ := √(1 + 3 * w) / 2 * exp (2 * a)

theorem runRate_sq {w : ℝ} (hw : -(1 / 3) ≤ w) (a : ℝ) : runRate w a ^ 2 = exp (2 * a) ^ 2 * ((1 + 3 * w) / 4) := by
  rw [runRate, mul_pow, div_pow, Real.sq_sqrt (by linarith)]; ring

/-- **A change of size runs away under both laws** when `w > −1/3`: under gravity at the rate `½√(1 + 3w) e^{2a}`, under the flow at its square. -/
theorem size_runs {w : ℝ} (hw : -(1 / 3) < w) (a t : ℝ) (i : Fin 3) :
    0 < runRate w a ∧ deriv (deriv fun t => exp (runRate w a * t)) t = exp (2 * a) ^ 2 * table w (fun _ => exp (runRate w a * t)) i ∧
      HasDerivAt (fun t => exp (runRate w a ^ 2 * t)) (exp (2 * a) ^ 2 * table w (fun _ => exp (runRate w a ^ 2 * t)) i) t := by
  have hl : ∀ m t : ℝ, HasDerivAt (fun t : ℝ => exp (m * t)) (exp (m * t) * m) t := fun m t => by simpa using ((hasDerivAt_id t).const_mul m).exp
  have hr := runRate_sq hw.le a
  refine ⟨mul_pos (div_pos (Real.sqrt_pos.2 (by linarith)) two_pos) (Real.exp_pos _), ?_, ?_⟩
  · have e : deriv (fun t => exp (runRate w a * t)) = fun t => exp (runRate w a * t) * runRate w a := funext fun t => (hl _ t).deriv
    rw [e, ((hl _ t).mul_const _).deriv, table_size]
    linear_combination exp (runRate w a * t) * hr
  · refine (hl _ t).congr_deriv ?_
    rw [table_size]
    linear_combination exp (runRate w a ^ 2 * t) * hr

/-- **For dust the rate is `√Λ` in the universe's own time** (`e^{3a} dt`): Eddington's instability of Einstein's universe. -/
theorem dust_runs {κ Λ ρ a : ℝ} (h1 : κ * (ρ + 0) = 1 / 2 * (exp (2 * a))⁻¹) (h2 : κ * ρ + Λ = 3 / 4 * (exp (2 * a))⁻¹) : (runRate 0 a / exp (3 * a)) ^ 2 = Λ := by
  have e : exp (3 * a) ^ 2 = exp (2 * a) ^ 3 := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hL : Λ = 1 / 4 * (exp (2 * a))⁻¹ := by linear_combination h2 - h1
  have hX := Real.exp_ne_zero (2 * a)
  rw [div_pow, runRate_sq (by norm_num), e, hL]
  field_simp; ring

/-! ## 4. Radiation, and the tree's other universe at rest -/

/-- **For radiation the rate is `2√(Λ/3)`** in the universe's own time. This is the matter of the universe at rest that an `SU(2)` field holds up (`RH.GaugeUniverse.static_iff`, where the instability was left open). -/
theorem radiation_runs {κ Λ ρ a : ℝ} (h1 : κ * (ρ + ρ / 3) = 1 / 2 * (exp (2 * a))⁻¹) (h2 : κ * ρ + Λ = 3 / 4 * (exp (2 * a))⁻¹) : (runRate (1 / 3) a / exp (3 * a)) ^ 2 = 4 / 3 * Λ := by
  have e : exp (3 * a) ^ 2 = exp (2 * a) ^ 3 := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hL : Λ = 3 / 8 * (exp (2 * a))⁻¹ := by linear_combination h2 - 3 / 4 * h1
  have hX := Real.exp_ne_zero (2 * a)
  rw [div_pow, runRate_sq (by norm_num), e, hL]
  field_simp; ring

/-- The acceleration of the scale factor in the tree's equation for a closed universe with radiation (`RH.GravityLaw.Friedmann.SecondOrder` with `K = 1`). -/
def friedmannForce (Λ c : ℝ) : ℝ := 2 * Λ / 3 * c ^ 3 - c

theorem friedmannForce_iff (Λ : ℝ) (a : ℝ → ℝ) (t : ℝ) : SecondOrder Λ 1 a t ↔ deriv (deriv a) t = friedmannForce Λ (a t) := by
  unfold SecondOrder friedmannForce; constructor <;> intro h <;> linarith

/-- **The tree's Friedmann equation gives the same rate.** Where its force is zero, `c ≠ 0`, the first change of the force is `2`, and that over `c²` (from its time to the universe's own) is `4Λ/3`, as in `radiation_runs`. -/
theorem friedmann_agrees {Λ c : ℝ} (hc : c ≠ 0) (h : friedmannForce Λ c = 0) : HasDerivAt (friedmannForce Λ) 2 c ∧ 2 / c ^ 2 = 4 / 3 * Λ := by
  have h1 : 2 * Λ / 3 * c ^ 2 = 1 := by
    refine mul_right_cancel₀ hc ?_
    unfold friedmannForce at h; linear_combination h
  refine ⟨?_, ?_⟩
  · refine ((((hasDerivAt_id c).fun_pow 3).const_mul (2 * Λ / 3)).fun_sub (hasDerivAt_id c)).congr_deriv ?_
    simp only [id]; push_cast; linear_combination 3 * h1
  · rw [div_eq_iff (pow_ne_zero 2 hc)]; linear_combination -2 * h1

/-- The tone of a change of shape in the universe's own time: its square is `4/3` of the scalar curvature of space, whatever the matter. -/
theorem shape_tone (a : ℝ) : (√2 * exp (2 * a) / exp (3 * a)) ^ 2 = 4 / 3 * scal fun _ => a := by
  have e : exp (3 * a) ^ 2 = exp (2 * a) ^ 3 := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hX := Real.exp_ne_zero (2 * a)
  have h : scal (fun _ => a) = 3 / 2 * (exp (2 * a))⁻¹ := by
    simp only [scal, ricSide, force_round, exp_three]
    rw [Fin.sum_univ_three]; field_simp; ring
  rw [h, div_pow, mul_pow, Real.sq_sqrt (by norm_num), e]
  field_simp; norm_num

end RH.MatterFlow

end

#print axioms RH.MatterFlow.rest_is_round
#print axioms RH.MatterFlow.static_iff
#print axioms RH.MatterFlow.rest_needs_matter
#print axioms RH.MatterFlow.force_first_order
#print axioms RH.MatterFlow.square_of_the_rate
#print axioms RH.MatterFlow.shape_rings
#print axioms RH.MatterFlow.shape_fades
#print axioms RH.MatterFlow.size_runs
#print axioms RH.MatterFlow.dust_runs
#print axioms RH.MatterFlow.radiation_runs
#print axioms RH.MatterFlow.friedmann_agrees
#print axioms RH.MatterFlow.shape_tone
