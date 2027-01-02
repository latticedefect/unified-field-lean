import Vendor.Whole.Jan01.PairWaves.MovedHole
import Vendor.Whole.Jan01.PairWaves.PairLaw

/-!
# The action of two bodies, from Einstein's equations

placeholder
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Set Filter Topology RH.ShrinkingPair RH.ColeyProblems RH.GravityLaw RH.GravityLaw.Linearised RH.GravityLaw.Calculus
open scoped InnerProductSpace ContDiff

/-! ## 1. What the vacuum leaves free, the hole fixes -/

/-- The place `x` at the time `t`. -/
def at' (t : ℝ) (x : Coord 3) : Coord 4 := ![t, x 0, x 1, x 2]

theorem at_cont (t : ℝ) : Continuous (at' t) := continuous_pi fun a => by fin_cases a <;> simp [at'] <;> fun_prop

theorem off_at (z : ℝ → Coord 3) (t : ℝ) (x : Coord 3) (i : Fin 3) : off z i (at' t x) = x i - z t i := by fin_cases i <;> rfl

theorem far2_at (z : ℝ → Coord 3) (t : ℝ) (x : Coord 3) : far2 z (at' t x) = dot3 (x - z t) (x - z t) := by
  simp only [far2, off_at, dot3, Pi.sub_apply]; ring

/-- The velocity of a path. -/
def goV (z : ℝ → Coord 3) (t : ℝ) (i : Fin 3) : ℝ := deriv (fun t => z t i) t
def goA (z : ℝ → Coord 3) (t : ℝ) (i : Fin 3) : ℝ := deriv (deriv fun t => z t i) t

/-- The next term of one body's field, in the velocity and the acceleration. -/
theorem bodyR_at {m : ℝ} {μ : ℝ → ℝ} {z : ℝ → Coord 3} (hz : ContDiff ℝ ∞ z) {t : ℝ} {x : Coord 3} (h : 0 < dot3 (x - z t) (x - z t)) : bodyR m μ z (at' t x) =
    μ t * (√(dot3 (x - z t) (x - z t)))⁻¹ + m / 2 * ((√(dot3 (x - z t) (x - z t)))⁻¹ * dot3 (goV z t) (goV z t) - (√(dot3 (x - z t) (x - z t)))⁻¹ ^ 3 * dot3 (x - z t) (goV z t) ^ 2 - (√(dot3 (x - z t) (x - z t)))⁻¹ * dot3 (x - z t) (goA z t)) := by
  have K : farK z (at' t x) = (√(dot3 (x - z t) (x - z t)))⁻¹ := by rw [farK, far2_at]
  rw [bodyR, dist_tt hz (by rw [far2_at]; exact h.ne'), K]
  simp only [onto, off_at, velC, dot3, goV, goA, Pi.sub_apply]
  show μ t * _ + _ = _
  have e : at' t x 0 = t := rfl
  rw [e]; ring

section mass
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The potential of the other bodies at the place of the body `a`. -/
def others (m : κ → ℝ) (z : κ → ℝ → Coord 3) (a : κ) (t : ℝ) : ℝ := ∑ b ∈ Finset.univ.erase a, m b * farK (z b) (at' t (z a t))

/-- **The number that the vacuum leaves free is fixed by what the body is.** Near the body `a` the next term of the field of the bodies is that of the hole that goes by with the velocity of `a` where the others have their potential (`hole_moved`), and a rest: what the rest is as a mass is `μ_a − m_a (3/2 v_a² − c_a)`. -/
theorem own_mass {m : κ → ℝ} {μ : κ → ℝ → ℝ} {z : κ → ℝ → Coord 3} (hz : ∀ k, ContDiff ℝ ∞ (z k)) (hμ : ∀ k, ContDiff ℝ ∞ (μ k)) (a : κ) {t : ℝ} (apart : ∀ b, b ≠ a → far2 (z b) (at' t (z a t)) ≠ 0) :
    Tendsto (fun y : Coord 3 => √(dot3 y y) * (fieldR m μ z (at' t (z a t + y)) - holeψ (m a) (others m z a t) (goV (z a) t) y)) (𝓝[≠] 0) (𝓝 (μ a t - m a * (3 / 2 * dot3 (goV (z a) t) (goV (z a) t) - others m z a t))) := by
  have rest : ContinuousAt (fun y : Coord 3 => ∑ b ∈ Finset.univ.erase a, bodyR (m b) (μ b) (z b) (at' t (z a t + y))) 0 := by
    refine tendsto_finsetSum _ fun b hb => ?_
    have h := apart b (Finset.ne_of_mem_erase hb)
    have c := (body_smooth (m := m b) (hz b) (hμ b) h).2.1.continuousAt
    have e : at' t (z a t) = at' t (z a t + 0) := by rw [add_zero]
    rw [e] at c
    exact ContinuousAt.comp (f := fun y : Coord 3 => at' t (z a t + y)) c ((at_cont t).continuousAt.comp (by fun_prop))
  have cd : ∀ w : Coord 3, Continuous fun y : Coord 3 => dot3 y w := fun w => by unfold dot3; fun_prop
  have cq : Continuous fun y : Coord 3 => √(dot3 y y) := by unfold dot3; fun_prop
  have t1 : ContinuousAt (fun y : Coord 3 => μ a t - m a * (3 / 2 * dot3 (goV (z a) t) (goV (z a) t) - others m z a t) - m a / 2 * dot3 y (goA (z a) t) + √(dot3 y y) * ∑ b ∈ Finset.univ.erase a, bodyR (m b) (μ b) (z b) (at' t (z a t + y))) 0 :=
    (continuousAt_const.sub (continuousAt_const.mul (cd _).continuousAt)).add (cq.continuousAt.mul rest)
  have l := t1.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine (l.congr' ?_).trans (le_of_eq (by simp [dot3]))
  filter_upwards [self_mem_nhdsWithin] with y hy
  have pos : 0 < dot3 y y := by
    have : y ≠ 0 := hy
    obtain ⟨i, hi⟩ := Function.ne_iff.1 this
    have hi' : 0 < y i * y i := mul_self_pos.2 hi
    unfold dot3
    have := mul_self_nonneg (y 0); have := mul_self_nonneg (y 1); have := mul_self_nonneg (y 2)
    fin_cases i <;> simp at hi' <;> nlinarith
  have s : z a t + y - z a t = y := add_sub_cancel_left _ _
  rw [fieldR, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), bodyR_at (hz a) (by rw [s]; exact pos), s, holeψ]
  have r0 : √(dot3 y y) ≠ 0 := (Real.sqrt_pos.2 pos).ne'
  have c : dot3 (goV (z a) t) y = dot3 y (goV (z a) t) := by unfold dot3; ring
  rw [c]
  generalize ∑ b ∈ Finset.univ.erase a, bodyR (m b) (μ b) (z b) (at' t (z a t + y)) = R
  generalize √(dot3 y y) = r at *
  field_simp; ring

/-- The number that makes the field near the body that of the hole. -/
def massNext (m : κ → ℝ) (z : κ → ℝ → Coord 3) (a : κ) (t : ℝ) : ℝ := m a * (3 / 2 * dot3 (goV (z a) t) (goV (z a) t) - others m z a t)

/-- **It is this one and no other.** -/
theorem mass_fixed {m : κ → ℝ} {μ : κ → ℝ → ℝ} {z : κ → ℝ → Coord 3} (hz : ∀ k, ContDiff ℝ ∞ (z k)) (hμ : ∀ k, ContDiff ℝ ∞ (μ k)) (a : κ) {t : ℝ} (apart : ∀ b, b ≠ a → far2 (z b) (at' t (z a t)) ≠ 0) :
    Tendsto (fun y : Coord 3 => √(dot3 y y) * (fieldR m μ z (at' t (z a t + y)) - holeψ (m a) (others m z a t) (goV (z a) t) y)) (𝓝[≠] 0) (𝓝 0) ↔ μ a t = massNext m z a t := by
  have h := own_mass hz hμ a apart (m := m) (μ := μ)
  constructor
  · intro h0; have := tendsto_nhds_unique h h0; rw [massNext]; linarith
  · intro e; rw [massNext] at e; rwa [e, sub_self] at h
end mass

/-! ## 2. A light body in the field -/

/-- The root to the second order. -/
theorem root_next (a b : ℝ) : Tendsto (fun ε : ℝ => ((1 - √(1 - 2 * ε ^ 2 * a + ε ^ 4 * b)) / ε ^ 2 - a) / ε ^ 2) (𝓝[≠] 0) (𝓝 ((a ^ 2 - b) / 2)) := by
  have cX : ContinuousAt (fun ε : ℝ => 1 - 2 * ε ^ 2 * a + ε ^ 4 * b) 0 := by fun_prop
  have cs := cX.sqrt
  have n : (1 : ℝ) + √(1 - 2 * 0 ^ 2 * a + 0 ^ 4 * b) ≠ 0 := by positivity
  have d : ContinuousAt (fun ε : ℝ => 1 + √(1 - 2 * ε ^ 2 * a + ε ^ 4 * b)) 0 := continuousAt_const.add cs
  have c1 : ContinuousAt (fun ε : ℝ => (a * ((2 * a - ε ^ 2 * b) / (1 + √(1 - 2 * ε ^ 2 * a + ε ^ 4 * b))) - b) / (1 + √(1 - 2 * ε ^ 2 * a + ε ^ 4 * b))) 0 :=
    ((continuousAt_const.mul (ContinuousAt.div (by fun_prop) d n)).sub continuousAt_const).div d n
  have l := c1.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have v : (a * ((2 * a - 0 ^ 2 * b) / (1 + √(1 - 2 * 0 ^ 2 * a + 0 ^ 4 * b))) - b) / (1 + √(1 - 2 * 0 ^ 2 * a + 0 ^ 4 * b)) = (a ^ 2 - b) / 2 := by
    rw [show (1 : ℝ) - 2 * 0 ^ 2 * a + 0 ^ 4 * b = 1 by ring, Real.sqrt_one]; ring
  rw [v] at l
  refine l.congr' ?_
  have e1 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), 0 < 1 - 2 * ε ^ 2 * a + ε ^ 4 * b := nhdsWithin_le_nhds (cX.eventually (lt_mem_nhds (by norm_num)))
  filter_upwards [e1, self_mem_nhdsWithin] with ε h1 h3
  have h3' : ε ≠ 0 := h3
  have q := Real.sq_sqrt h1.le
  have n : 1 + √(1 - 2 * ε ^ 2 * a + ε ^ 4 * b) ≠ 0 := by positivity
  generalize √(1 - 2 * ε ^ 2 * a + ε ^ 4 * b) = w at *
  field_simp
  linear_combination (1 + w + ε ^ 2 * a) * q

/-- **The action of a light body in the field of slow bodies**, per mass, to the first order beyond Newton's `½v² + U`: `⅛v⁴ + (3/2) U v² − 4 V·v − ½U² + ψ`. Here `−quad` is the square of the rate of its own clock. -/
theorem light_action (U ψ : Coord 4 → ℝ) (V : Fin 4 → Coord 4 → ℝ) (p : Coord 4) (v : Coord 3) :
    Tendsto (fun ε => ((1 - √(-quad (slowMetric U ψ V ε) (spotAt p ε) ![1, ε * v 0, ε * v 1, ε * v 2])) / ε ^ 2 - (dot3 v v / 2 + U p)) / ε ^ 2) (𝓝[≠] 0)
      (𝓝 (dot3 v v ^ 2 / 8 + 3 / 2 * U p * dot3 v v - 4 * (V 1 p * v 0 + V 2 p * v 1 + V 3 p * v 2) - U p ^ 2 / 2 + ψ p)) := by
  have r := root_next (dot3 v v / 2 + U p) (2 * U p ^ 2 - 2 * ψ p - 2 * U p * dot3 v v + 8 * (V 1 p * v 0 + V 2 p * v 1 + V 3 p * v 2))
  refine (r.congr' ?_).trans (le_of_eq (by congr 1; ring))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have h : ε ≠ 0 := hε
  have e : -quad (slowMetric U ψ V ε) (spotAt p ε) ![1, ε * v 0, ε * v 1, ε * v 2] = 1 - 2 * ε ^ 2 * (dot3 v v / 2 + U p) + ε ^ 4 * (2 * U p ^ 2 - 2 * ψ p - 2 * U p * dot3 v v + 8 * (V 1 p * v 0 + V 2 p * v 1 + V 3 p * v 2)) := by
    simp only [quad, slowMetric, perturb, slowField, clock_spot p h]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, eta, Matrix.diagonal_apply, entry, partA, partB, partC, dot3]
    ring
  rw [e]

/-! ## 3. The bodies as light bodies, and their action -/

/-- The first correction to the action of a body at `r` from another of the mass `m₁`, with the velocity `v₁`, the acceleration `a₁` and the number `μ₁`, per its own mass: `light_action` in the field of that other. -/
def nextL (m₁ μ₁ : ℝ) (v₁ a₁ r v : E3) : ℝ :=
  (‖v‖ ^ 2) ^ 2 / 8 + 3 / 2 * (m₁ * ‖r‖⁻¹) * ‖v‖ ^ 2 - 4 * (m₁ * ‖r‖⁻¹) * ⟪v₁, v⟫_ℝ - (m₁ * ‖r‖⁻¹) ^ 2 / 2 + (μ₁ * ‖r‖⁻¹ + m₁ / 2 * (‖r‖⁻¹ * ‖v₁‖ ^ 2 - ‖r‖⁻¹ ^ 3 * ⟪r, v₁⟫_ℝ ^ 2 - ‖r‖⁻¹ * ⟪r, a₁⟫_ℝ))

theorem norm_dot (x : E3) : ‖x‖ ^ 2 = dot3 x x ∧ ‖x‖ = √(dot3 x x) := by
  have h : ‖x‖ ^ 2 = dot3 x x := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [dot3, sq]
  exact ⟨h, by rw [← h, Real.sqrt_sq (norm_nonneg _)]⟩

theorem inner_dot (x y : E3) : ⟪x, y⟫_ℝ = dot3 x y := by rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [dot3]; ring

/-- **It is the action of a light body in the field of the other**, the field that solves Einstein's equations. -/
theorem nextL_field {m₁ : ℝ} {μ : ℝ → ℝ} {q v a : ℝ → E3} (hq : ContDiff ℝ ∞ fun t => (q t : Coord 3)) (dq : ∀ t, HasDerivAt q (v t) t) (dv : ∀ t, HasDerivAt v (a t) t) {t : ℝ} {x : E3} (hx : x ≠ q t) (w : E3) :
    dot3 w w ^ 2 / 8 + 3 / 2 * bodyU m₁ (fun t => q t) (at' t x) * dot3 w w - 4 * (bodyV m₁ (fun t => q t) 1 (at' t x) * w 0 + bodyV m₁ (fun t => q t) 2 (at' t x) * w 1 + bodyV m₁ (fun t => q t) 3 (at' t x) * w 2) -
      bodyU m₁ (fun t => q t) (at' t x) ^ 2 / 2 + bodyR m₁ μ (fun t => q t) (at' t x) = nextL m₁ (μ t) (v t) (a t) (x - q t) w := by
  have c : ∀ i, (fun t => q t i) = fun t => q t i := fun i => rfl
  have d1 : ∀ i t, HasDerivAt (fun t => q t i) (v t i) t := fun i t => (hasDerivAt_euclidean.1 (dq t)) i
  have d2 : ∀ i t, HasDerivAt (fun t => v t i) (a t i) t := fun i t => (hasDerivAt_euclidean.1 (dv t)) i
  have V : ∀ i, (deriv fun t => q t i) = fun t => v t i := fun i => funext fun t => (d1 i t).deriv
  have e : dot3 ((x : Coord 3) - (q t : Coord 3)) ((x : Coord 3) - (q t : Coord 3)) = dot3 (x - q t : E3) (x - q t : E3) := rfl
  have pos : 0 < dot3 (x - q t : E3) (x - q t : E3) := by rw [← (norm_dot _).1]; have := sub_ne_zero.2 hx; positivity
  have K : farK (fun t => (q t : Coord 3)) (at' t x) = ‖x - q t‖⁻¹ := by rw [farK, far2_at, (norm_dot _).2]; rfl
  have vv : goV (fun t => (q t : Coord 3)) t = (v t : Coord 3) := funext fun i => (d1 i t).deriv
  have av : goA (fun t => (q t : Coord 3)) t = (a t : Coord 3) := funext fun i => by show deriv (deriv fun t => q t i) t = _; rw [V]; exact (d2 i t).deriv
  rw [bodyR_at hq (by rw [e]; exact pos), vv, av, e, ← (norm_dot _).2]
  have T : at' t (x : Coord 3) 0 = t := rfl
  simp only [bodyU, bodyV, K, velV, T, nextL, (norm_dot _).1, inner_dot, V]
  show _ = _
  have f : ∀ y : Coord 3, dot3 ((x : Coord 3) - (q t : Coord 3)) y = dot3 (x - q t : E3) y := fun y => rfl
  rw [f, f]
  simp [dot3]; ring
/-! ## 4. Two laws of motion that are one -/

/-- **The law of motion of an action** `L(t, x, v)` at the time `t`, along a path `q` with the velocity `v`: in every direction the momentum changes at the rate of the slope in the place (Euler and Lagrange). -/
def Obeys (L : ℝ → E3 → E3 → ℝ) (q v : ℝ → E3) (t : ℝ) : Prop := ∀ w : E3, ∃ P : ℝ → ℝ, (∀ s, HasDerivAt (fun h : ℝ => L s (q s) (v s + h • w)) (P s) 0) ∧ ∃ F, HasDerivAt (fun h : ℝ => L t (q t + h • w) (v t)) F 0 ∧ HasDerivAt P F t

/-- An action that every path obeys changes no law. -/
theorem obeys_add {L D : ℝ → E3 → E3 → ℝ} {q v : ℝ → E3} {t : ℝ} (hD : Obeys D q v t) : Obeys (fun t x v => L t x v + D t x v) q v t ↔ Obeys L q v t := by
  constructor
  · intro h w
    obtain ⟨P, hP, F, hF, hPF⟩ := h w
    obtain ⟨P', hP', F', hF', hPF'⟩ := hD w
    exact ⟨fun s => P s - P' s, fun s => ((hP s).fun_sub (hP' s)).congr_of_eventuallyEq (.of_forall fun h => by simp), F - F', (hF.fun_sub hF').congr_of_eventuallyEq (.of_forall fun h => by simp), hPF.fun_sub hPF'⟩
  · intro h w
    obtain ⟨P, hP, F, hF, hPF⟩ := h w
    obtain ⟨P', hP', F', hF', hPF'⟩ := hD w
    exact ⟨fun s => P s + P' s, fun s => (hP s).fun_add (hP' s), F + F', hF.fun_add hF', hPF.fun_add hPF'⟩

/-- **The action of two bodies to the first order**, as one of the first body: Newton's, and `firstL` with the five numbers `3/2, −7/2, −1/2, 0, 1/2`. -/
def twoL (m₀ m₁ η : ℝ) (q₁ v₁ : ℝ → E3) (t : ℝ) (x v : E3) : ℝ :=
  m₀ * ‖v‖ ^ 2 / 2 + m₁ * ‖v₁ t‖ ^ 2 / 2 + m₀ * m₁ * ‖x - q₁ t‖⁻¹ + η * firstL (3 / 2) (-(7 / 2)) (-(1 / 2)) 0 (1 / 2) m₀ m₁ ‖x - q₁ t‖⁻¹ (‖x - q₁ t‖⁻¹ • (x - q₁ t)) v (v₁ t)

/-- **The action of the first body as a light body in the field of the second**, where the second has the number `m₁ (3/2 v₁² − m₀/r₀₁)` that the hole fixes. -/
def oneL (m₀ m₁ η : ℝ) (q₀ q₁ v₁ a₁ : ℝ → E3) (t : ℝ) (x v : E3) : ℝ :=
  m₀ * (‖v‖ ^ 2 / 2 + m₁ * ‖x - q₁ t‖⁻¹ + η * nextL m₁ (m₁ * (3 / 2 * ‖v₁ t‖ ^ 2 - m₀ * ‖q₀ t - q₁ t‖⁻¹)) (v₁ t) (a₁ t) (x - q₁ t) v)

section motion
variable {m₀ m₁ η t : ℝ} {q₀ q₁ v₀ v₁ a₁ : ℝ → E3}

/-- What the two actions differ by. -/
def gapL (m₀ m₁ η : ℝ) (q₀ q₁ v₁ a₁ : ℝ → E3) (t : ℝ) (x v : E3) : ℝ :=
  m₁ * ‖v₁ t‖ ^ 2 / 2 + η * (m₁ * (‖v₁ t‖ ^ 2) ^ 2 / 8) + η * (m₀ * m₁ / 2) * (‖x - q₁ t‖⁻¹ * ⟪v, v₁ t⟫_ℝ - ‖x - q₁ t‖⁻¹ ^ 3 * ⟪x - q₁ t, v⟫_ℝ * ⟪x - q₁ t, v₁ t⟫_ℝ - ‖x - q₁ t‖⁻¹ * ‖v₁ t‖ ^ 2 + ‖x - q₁ t‖⁻¹ ^ 3 * ⟪x - q₁ t, v₁ t⟫_ℝ ^ 2 + ‖x - q₁ t‖⁻¹ * ⟪x - q₁ t, a₁ t⟫_ℝ) +
    η * (m₀ ^ 2 * m₁) * (‖q₀ t - q₁ t‖⁻¹ * ‖x - q₁ t‖⁻¹ - ‖x - q₁ t‖⁻¹ ^ 2 / 2)

theorem two_one (t : ℝ) (x v : E3) : twoL m₀ m₁ η q₁ v₁ t x v = oneL m₀ m₁ η q₀ q₁ v₁ a₁ t x v + gapL m₀ m₁ η q₀ q₁ v₁ a₁ t x v := by
  simp only [twoL, oneL, gapL, nextL, firstL, inner_smul_left, real_inner_comm v (v₁ t)]
  simp
  generalize ⟪x - q₁ t, v⟫_ℝ = xv
  generalize ⟪x - q₁ t, v₁ t⟫_ℝ = xu
  ring

/-- **Every path obeys the difference.** It is a change along the motion, and a part whose pull is nought where the body is. -/
theorem gap_obeys (apart : ∀ s, q₀ s ≠ q₁ s) (d0 : ∀ s, HasDerivAt q₀ (v₀ s) s) (d1 : ∀ s, HasDerivAt q₁ (v₁ s) s) (e1 : ∀ s, HasDerivAt v₁ (a₁ s) s) : Obeys (gapL m₀ m₁ η q₀ q₁ v₁ a₁) q₀ v₀ t := by
  intro w
  refine ⟨fun s => η * (m₀ * m₁ / 2) * (‖q₀ s - q₁ s‖⁻¹ * ⟪w, v₁ s⟫_ℝ - ‖q₀ s - q₁ s‖⁻¹ ^ 3 * ⟪q₀ s - q₁ s, w⟫_ℝ * ⟪q₀ s - q₁ s, v₁ s⟫_ℝ), fun s => ?_, ?_⟩
  · have a := (line_deriv (v₀ s) w).inner ℝ (hasDerivAt_const (0 : ℝ) (v₁ s))
    have b := in_push (q₀ s - q₁ s) (v₀ s) w
    refine ((((((a.const_mul ‖q₀ s - q₁ s‖⁻¹).fun_sub ((b.const_mul (‖q₀ s - q₁ s‖⁻¹ ^ 3)).mul_const ⟪q₀ s - q₁ s, v₁ s⟫_ℝ)).sub_const (‖q₀ s - q₁ s‖⁻¹ * ‖v₁ s‖ ^ 2)).add_const (‖q₀ s - q₁ s‖⁻¹ ^ 3 * ⟪q₀ s - q₁ s, v₁ s⟫_ℝ ^ 2)).add_const (‖q₀ s - q₁ s‖⁻¹ * ⟪q₀ s - q₁ s, a₁ s⟫_ℝ)).const_mul (η * (m₀ * m₁ / 2))
      |>.const_add (m₁ * ‖v₁ s‖ ^ 2 / 2 + η * (m₁ * (‖v₁ s‖ ^ 2) ^ 2 / 8)) |>.add_const (η * (m₀ ^ 2 * m₁) * (‖q₀ s - q₁ s‖⁻¹ * ‖q₀ s - q₁ s‖⁻¹ - ‖q₀ s - q₁ s‖⁻¹ ^ 2 / 2))).congr_deriv ?_
    simp
  · have ne := sub_ne_zero.2 (apart t)
    -- the slope in the place
    have r : HasDerivAt (fun h : ℝ => q₀ t + h • w - q₁ t) w 0 := (line_deriv (q₀ t) w).sub_const _
    have r0 : q₀ t + (0 : ℝ) • w - q₁ t = q₀ t - q₁ t := by simp
    have k : HasDerivAt (fun h : ℝ => ‖q₀ t + h • w - q₁ t‖⁻¹) (-(‖q₀ t - q₁ t‖⁻¹ ^ 3 * ⟪q₀ t - q₁ t, w⟫_ℝ)) 0 := by
      have := (hasDeriv_inv_norm (w := fun h : ℝ => q₀ t + h • w - q₁ t) r.hasDerivWithinAt (s := univ) (by rw [r0]; exact ne)).hasDerivAt univ_mem
      rwa [r0] at this
    have i : ∀ y : E3, HasDerivAt (fun h : ℝ => ⟪q₀ t + h • w - q₁ t, y⟫_ℝ) ⟪w, y⟫_ℝ 0 := fun y => by simpa using r.inner ℝ (hasDerivAt_const (0 : ℝ) y)
    have iv := i (v₀ t); have iu := i (v₁ t); have ia := i (a₁ t)
    have Fd := ((((((k.mul_const ⟪v₀ t, v₁ t⟫_ℝ).fun_sub (((k.fun_pow 3).fun_mul iv).fun_mul iu)).fun_sub (k.mul_const (‖v₁ t‖ ^ 2))).fun_add ((k.fun_pow 3).fun_mul (iu.fun_pow 2))).fun_add (k.fun_mul ia)).const_mul (η * (m₀ * m₁ / 2))
      |>.const_add (m₁ * ‖v₁ t‖ ^ 2 / 2 + η * (m₁ * (‖v₁ t‖ ^ 2) ^ 2 / 8))).fun_add (((k.const_mul ‖q₀ t - q₁ t‖⁻¹).fun_sub ((k.fun_pow 2).div_const 2)).const_mul (η * (m₀ ^ 2 * m₁)))
    refine ⟨_, Fd, ?_⟩
    -- the change of the momentum
    have y : HasDerivAt (fun s => q₀ s - q₁ s) (v₀ t - v₁ t) t := (d0 t).fun_sub (d1 t)
    have ky := (hasDeriv_inv_norm (w := fun s => q₀ s - q₁ s) y.hasDerivWithinAt (s := univ) ne).hasDerivAt univ_mem
    have jw := (hasDerivAt_const t w).inner ℝ (e1 t)
    have yw := y.inner ℝ (hasDerivAt_const t w)
    have yu := y.inner ℝ (e1 t)
    refine (((ky.fun_mul jw).fun_sub (((ky.fun_pow 3).fun_mul yw).fun_mul yu)).const_mul (η * (m₀ * m₁ / 2))).congr_deriv ?_
    simp only [r0, inner_sub_left, inner_sub_right, inner_zero_left, inner_zero_right, real_inner_self_eq_norm_sq, real_inner_comm w (v₀ t), real_inner_comm w (v₁ t)]
    push_cast
    generalize ‖q₀ t - q₁ t‖⁻¹ = k
    simp only [real_inner_comm (q₀ t) w, real_inner_comm (q₁ t) w, real_inner_comm (q₀ t) (v₀ t), real_inner_comm (q₀ t) (v₁ t), real_inner_comm (q₁ t) (v₀ t), real_inner_comm (q₁ t) (v₁ t)]
    ring

/-- **The first body moves by the action of two bodies exactly when it moves as a light body in the field of the second**, at the first order beyond Newton and on every path of the two. -/
theorem first_body (apart : ∀ s, q₀ s ≠ q₁ s) (d0 : ∀ s, HasDerivAt q₀ (v₀ s) s) (d1 : ∀ s, HasDerivAt q₁ (v₁ s) s) (e1 : ∀ s, HasDerivAt v₁ (a₁ s) s) :
    Obeys (twoL m₀ m₁ η q₁ v₁) q₀ v₀ t ↔ Obeys (oneL m₀ m₁ η q₀ q₁ v₁ a₁) q₀ v₀ t := by
  have e : twoL m₀ m₁ η q₁ v₁ = fun t x v => oneL m₀ m₁ η q₀ q₁ v₁ a₁ t x v + gapL m₀ m₁ η q₀ q₁ v₁ a₁ t x v := by funext t x v; exact two_one t x v
  rw [e]; exact obeys_add (gap_obeys apart d0 d1 e1)

/-- The action of the two knows no first and second body. -/
theorem twoL_swap (q₀ v₀ : ℝ → E3) (t : ℝ) (x v : E3) : twoL m₁ m₀ η q₀ v₀ t x v =
    m₀ * ‖v₀ t‖ ^ 2 / 2 + m₁ * ‖v‖ ^ 2 / 2 + m₀ * m₁ * ‖q₀ t - x‖⁻¹ + η * firstL (3 / 2) (-(7 / 2)) (-(1 / 2)) 0 (1 / 2) m₀ m₁ ‖q₀ t - x‖⁻¹ (‖q₀ t - x‖⁻¹ • (q₀ t - x)) (v₀ t) v := by
  have n : ‖x - q₀ t‖ = ‖q₀ t - x‖ := norm_sub_rev _ _
  have i : ∀ y, ⟪x - q₀ t, y⟫_ℝ = -⟪q₀ t - x, y⟫_ℝ := fun y => by rw [← inner_neg_left, neg_sub]
  simp only [twoL, firstL, n, inner_smul_left, i, real_inner_comm v (v₀ t)]; simp; ring
end motion

end RH.PairWaves

end

#print axioms RH.PairWaves.own_mass
#print axioms RH.PairWaves.mass_fixed
#print axioms RH.PairWaves.light_action
#print axioms RH.PairWaves.nextL_field
#print axioms RH.PairWaves.two_one
#print axioms RH.PairWaves.gap_obeys
#print axioms RH.PairWaves.first_body
#print axioms RH.PairWaves.twoL_swap
