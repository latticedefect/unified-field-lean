import Vendor.Whole.Jan01.PairWaves.MovedHole
import Vendor.Whole.Jan01.PairWaves.PairLaw

/-!
# The action of two bodies, from Einstein's equations

Tom, 2027-01-01: "Derive it". `PairLaw.lean` has the first correction to Newton's action of two bodies from two conditions, on a form that it puts in. Here the form comes out.

* `own_mass`, **`mass_fixed`**: the number `μ` that the vacuum leaves free (`BodyField.lean`) is fixed by what the body is. The field near it is that of a hole that goes by where the other has its potential (`hole_moved`) for `μ = m (3/2 v² − c)` and for no other. `hole_tree`: that hole is the tree's `kerrBL M 0`.
* `root_next`, **`light_action`**: the action of a light body in the field of slow bodies: `⅛v⁴ + (3/2)U v² − 4V·v − ½U² + ψ` beyond `½v² + U`. `nextL_field`, `oneL_field`: the same in the field of the other of the two.
* `Obeys`: the law of motion of an action, in every direction. **`gap_obeys`**: the action of two bodies and that of one as a light body in the field of the other differ by what every path obeys: a change along the motion, and a part whose pull is nought where the body is. **`first_body`**: so they have one law of motion, on every path, with nothing said of how the bodies do move.
* **`from_einstein`**: the three together, for two bodies on any smooth paths that do not meet. The action is `firstL` with `3/2, −7/2, −1/2, 0, 1/2`, the numbers of `forced`.

**What it teaches.** `−4 v₀·v₁` is the drag, and `½` of it is given back by the delay of the field, which also brings `−½ (n·v₀)(n·v₁)`: that is how `−7/2` comes. The term `−½ m₀m₁(m₀ + m₁)/r²` has two halves of two kinds: for each body its own clock's second order, and for the other the weight that it loses in the first one's field.

**Put in.** That each body moves as a light body does in the field of the other, with its own field left out. For matter without pressure the tree has it from Einstein's equation (`MatterFalls/FreeFall.lean`, `grain_geodesic`, join 951); for a body with a field of its own it is proved since, from the vacuum equations outside it (`FreeBody.lean`, `OwnFieldLaw.lean`). That each body is a hole of a fixed mass by its own rulers, with no spin and no shape. The form of the metric in `slowMetric`.
**What it is not.** That the field is the only one: waves from elsewhere can be added. The second correction.
**Triviality check.** The result is that of Lorentz and Droste (1917) and of Einstein, Infeld and Hoffmann (1938), and the way is near to theirs. New here is that each step is a theorem on the tree's `ricci` and `quad`, and that the two laws of motion are one for every path, not only for those that obey Newton.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Set Filter Topology RH.ShrinkingPair RH.ColeyProblems RH.GravityLaw RH.GravityLaw.Linearised RH.GravityLaw.Calculus RH.GravityLaw.Horizon
open scoped InnerProductSpace ContDiff

/-! ## 1. What the vacuum leaves free, the hole fixes -/

/-- **The hole of `MovedHole.lean` is the tree's**, in the round places of `hole_round`. -/
theorem hole_tree {M ρ : ℝ} (hM : 0 < M) (hρ : M / 2 < ρ) (t θ φ a b c : ℝ) :
    quad (kerrBL M 0) ![t, ρ * (1 + M / (2 * ρ)) ^ 2, θ, φ] ![1, (1 - (M / (2 * ρ)) ^ 2) * a, b, c] = -holeN M ρ⁻¹ + holeR M ρ⁻¹ * (a ^ 2 + ρ ^ 2 * (b ^ 2 + Real.sin θ ^ 2 * c ^ 2)) := by
  have e : M * ρ⁻¹ / 2 = M / (2 * ρ) := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  rw [(hole_round hM hρ t θ φ a b c).2, holeN, holeR, e]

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
    have e : dot3 y y = ∑ i, y i * y i := by simp [dot3, Fin.sum_univ_three]
    rw [e]; exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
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

theorem e3_d {f : ℝ → E3} {f' : E3} {t : ℝ} (h : HasDerivAt f f' t) (i : Fin 3) : HasDerivAt (fun t => f t i) (f' i) t :=
  ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt (x := f t)).comp_hasDerivAt t h

/-- **It is the action of a light body in the field of the other**, the field that solves Einstein's equations. -/
theorem nextL_field {m₁ : ℝ} {μ : ℝ → ℝ} {q v a : ℝ → E3} (hq : ContDiff ℝ ∞ fun t => (q t : Coord 3)) (dq : ∀ t, HasDerivAt q (v t) t) (dv : ∀ t, HasDerivAt v (a t) t) {t : ℝ} {x : E3} (hx : x ≠ q t) (w : E3) :
    dot3 w w ^ 2 / 8 + 3 / 2 * bodyU m₁ (fun t => q t) (at' t x) * dot3 w w - 4 * (bodyV m₁ (fun t => q t) 1 (at' t x) * w 0 + bodyV m₁ (fun t => q t) 2 (at' t x) * w 1 + bodyV m₁ (fun t => q t) 3 (at' t x) * w 2) -
      bodyU m₁ (fun t => q t) (at' t x) ^ 2 / 2 + bodyR m₁ μ (fun t => q t) (at' t x) = nextL m₁ (μ t) (v t) (a t) (x - q t) w := by
  have c : ∀ i, (fun t => q t i) = fun t => q t i := fun i => rfl
  have d1 : ∀ i t, HasDerivAt (fun t => q t i) (v t i) t := fun i t => e3_d (dq t) i
  have d2 : ∀ i t, HasDerivAt (fun t => v t i) (a t i) t := fun i t => e3_d (dv t) i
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
def soloL (m₀ m₁ η : ℝ) (q₀ q₁ v₁ a₁ : ℝ → E3) (t : ℝ) (x v : E3) : ℝ :=
  m₀ * (‖v‖ ^ 2 / 2 + m₁ * ‖x - q₁ t‖⁻¹ + η * nextL m₁ (m₁ * (3 / 2 * ‖v₁ t‖ ^ 2 - m₀ * ‖q₀ t - q₁ t‖⁻¹)) (v₁ t) (a₁ t) (x - q₁ t) v)

section motion
variable {m₀ m₁ η t : ℝ} {q₀ q₁ v₀ v₁ a₁ : ℝ → E3}

/-- What the two actions differ by. -/
def gapL (m₀ m₁ η : ℝ) (q₀ q₁ v₁ a₁ : ℝ → E3) (t : ℝ) (x v : E3) : ℝ :=
  m₁ * ‖v₁ t‖ ^ 2 / 2 + η * (m₁ * (‖v₁ t‖ ^ 2) ^ 2 / 8) + η * (m₀ * m₁ / 2) * (‖x - q₁ t‖⁻¹ * ⟪v, v₁ t⟫_ℝ - ‖x - q₁ t‖⁻¹ ^ 3 * ⟪x - q₁ t, v⟫_ℝ * ⟪x - q₁ t, v₁ t⟫_ℝ - ‖x - q₁ t‖⁻¹ * ‖v₁ t‖ ^ 2 + ‖x - q₁ t‖⁻¹ ^ 3 * ⟪x - q₁ t, v₁ t⟫_ℝ ^ 2 + ‖x - q₁ t‖⁻¹ * ⟪x - q₁ t, a₁ t⟫_ℝ) +
    η * (m₀ ^ 2 * m₁) * (‖q₀ t - q₁ t‖⁻¹ * ‖x - q₁ t‖⁻¹ - ‖x - q₁ t‖⁻¹ ^ 2 / 2)

theorem two_one (t : ℝ) (x v : E3) : twoL m₀ m₁ η q₁ v₁ t x v = soloL m₀ m₁ η q₀ q₁ v₁ a₁ t x v + gapL m₀ m₁ η q₀ q₁ v₁ a₁ t x v := by
  simp only [twoL, soloL, gapL, nextL, firstL, inner_smul_left, real_inner_comm v (v₁ t)]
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
    ring

/-- **The first body moves by the action of two bodies exactly when it moves as a light body in the field of the second**, at the first order beyond Newton and on every path of the two. -/
theorem first_body (apart : ∀ s, q₀ s ≠ q₁ s) (d0 : ∀ s, HasDerivAt q₀ (v₀ s) s) (d1 : ∀ s, HasDerivAt q₁ (v₁ s) s) (e1 : ∀ s, HasDerivAt v₁ (a₁ s) s) :
    Obeys (twoL m₀ m₁ η q₁ v₁) q₀ v₀ t ↔ Obeys (soloL m₀ m₁ η q₀ q₁ v₁ a₁) q₀ v₀ t := by
  have e : twoL m₀ m₁ η q₁ v₁ = fun t x v => soloL m₀ m₁ η q₀ q₁ v₁ a₁ t x v + gapL m₀ m₁ η q₀ q₁ v₁ a₁ t x v := by funext t x v; exact two_one t x v
  rw [e]; exact obeys_add (gap_obeys apart d0 d1 e1)

/-- The action of the two knows no first and second body. -/
theorem twoL_swap (q₀ v₀ : ℝ → E3) (t : ℝ) (x v : E3) : twoL m₁ m₀ η q₀ v₀ t x v =
    m₀ * ‖v₀ t‖ ^ 2 / 2 + m₁ * ‖v‖ ^ 2 / 2 + m₀ * m₁ * ‖q₀ t - x‖⁻¹ + η * firstL (3 / 2) (-(7 / 2)) (-(1 / 2)) 0 (1 / 2) m₀ m₁ ‖q₀ t - x‖⁻¹ (‖q₀ t - x‖⁻¹ • (q₀ t - x)) (v₀ t) v := by
  have n : ‖x - q₀ t‖ = ‖q₀ t - x‖ := norm_sub_rev _ _
  have i : ∀ y, ⟪x - q₀ t, y⟫_ℝ = -⟪q₀ t - x, y⟫_ℝ := fun y => by rw [← inner_neg_left, neg_sub]
  simp only [twoL, firstL, n, inner_smul_left, i, real_inner_comm v (v₀ t)]; simp; ring
end motion

/-! ## 5. Together -/

/-- Two bodies on given paths, which never meet. -/
structure TwoPaths (q v a : Fin 2 → ℝ → E3) : Prop where
  smooth : ∀ k, ContDiff ℝ ∞ fun t => (q k t : Coord 3)
  dq : ∀ k t, HasDerivAt (q k) (v k t) t
  dv : ∀ k t, HasDerivAt (v k) (a k t) t
  apart : ∀ t, q 0 t ≠ q 1 t

/-- The paths in coordinates. -/
def paths (q : Fin 2 → ℝ → E3) (k : Fin 2) (t : ℝ) : Coord 3 := q k t

section capstone
variable {q v a : Fin 2 → ℝ → E3} {m : Fin 2 → ℝ}

theorem TwoPaths.apart' (h : TwoPaths q v a) (t : ℝ) {k l : Fin 2} (hkl : l ≠ k) : q l t ≠ q k t := by
  have := h.apart t
  fin_cases k <;> fin_cases l
  · exact absurd rfl hkl
  · exact fun e => this e.symm
  · exact this
  · exact absurd rfl hkl

theorem far_at (z : ℝ → E3) (t : ℝ) (x : E3) : far2 (fun t => (z t : Coord 3)) (at' t x) = ‖x - z t‖ ^ 2 ∧ farK (fun t => (z t : Coord 3)) (at' t x) = ‖x - z t‖⁻¹ := by
  have h : far2 (fun t => (z t : Coord 3)) (at' t x) = ‖x - z t‖ ^ 2 := by rw [far2_at, (norm_dot _).1]; rfl
  exact ⟨h, by rw [farK, h, Real.sqrt_sq (norm_nonneg _)]⟩

/-- The number of each body, in the other's distance. -/
theorem massNext_two (h : TwoPaths q v a) (k l : Fin 2) (hkl : l ≠ k) (t : ℝ) : massNext m (paths q) k t = m k * (3 / 2 * ‖v k t‖ ^ 2 - m l * ‖q k t - q l t‖⁻¹) := by
  have vv : goV (paths q k) t = (v k t : Coord 3) := funext fun i => (e3_d (h.dq k t) i).deriv
  have er : Finset.univ.erase k = {l} := by fin_cases k <;> fin_cases l <;> simp_all <;> decide
  have o : others m (paths q) k t = m l * ‖q k t - q l t‖⁻¹ := by rw [others, er, Finset.sum_singleton]; rw [show farK (paths q l) (at' t (paths q k t)) = _ from (far_at (q l) t (q k t)).2]
  rw [massNext, vv, ← (norm_dot _).1, o]

theorem massNext_smooth (h : TwoPaths q v a) (k : Fin 2) : ContDiff ℝ ∞ (massNext m (paths q) k) := by
  have hq : ∀ k, ContDiff ℝ ∞ (q k) := fun k => contDiff_euclidean.2 fun i => (contDiff_apply ℝ ℝ i).comp (h.smooth k)
  have hv : ∀ k, ContDiff ℝ ∞ (v k) := fun k => by
    have : v k = deriv (q k) := funext fun t => (h.dq k t).deriv.symm
    rw [this]; exact (contDiff_infty_iff_deriv.1 (hq k)).2
  obtain ⟨l, hl⟩ : ∃ l, l ≠ k := ⟨k + 1, by fin_cases k <;> decide⟩
  have e : massNext m (paths q) k = fun t => m k * (3 / 2 * ‖v k t‖ ^ 2 - m l * ‖q k t - q l t‖⁻¹) := funext fun t => massNext_two h k l hl t
  rw [e]
  have n : ContDiff ℝ ∞ fun t => ‖q k t - q l t‖⁻¹ := (((hq k).sub (hq l)).norm ℝ fun t => sub_ne_zero.2 (h.apart' t hl.symm)).inv fun t => norm_ne_zero_iff.2 (sub_ne_zero.2 (h.apart' t hl.symm))
  exact contDiff_const.mul ((contDiff_const.mul ((hv k).norm_sq ℝ)).sub (contDiff_const.mul n))

/-- **The action of two bodies, from Einstein's equations.** Let two bodies go on any two smooth paths that never meet.

1. With the numbers `massNext` their field solves Einstein's vacuum equations one order beyond Newton, everywhere away from them.
2. Near each of them it is the field of a hole of its mass, that goes by with its velocity where the other has its potential; and no other numbers do that.
3. Each of them moves as a light body in the field of the other if and only if it moves by the one action `½m₀v₀² + ½m₁v₁² + m₀m₁/r + η firstL (3/2, −7/2, −1/2, 0, 1/2)`. -/
theorem from_einstein (h : TwoPaths q v a) :
    (∀ p : Coord 4, (∀ k, far2 (paths q k) p ≠ 0) → VacuumNext (slowMetric (fieldU m (paths q)) (fieldR m (massNext m (paths q)) (paths q)) (fieldV m (paths q))) (spotAt p)) ∧
    (∀ k t, ∀ μ : Fin 2 → ℝ → ℝ, (∀ k, ContDiff ℝ ∞ (μ k)) → (Tendsto (fun y : Coord 3 => √(dot3 y y) * (fieldR m μ (paths q) (at' t (paths q k t + y)) - holeψ (m k) (others m (paths q) k t) (goV (paths q k) t) y)) (𝓝[≠] 0) (𝓝 0) ↔ μ k t = massNext m (paths q) k t)) ∧
    ∀ η t, (Obeys (twoL (m 0) (m 1) η (q 1) (v 1)) (q 0) (v 0) t ↔ Obeys (soloL (m 0) (m 1) η (q 0) (q 1) (v 1) (a 1)) (q 0) (v 0) t) ∧
      (Obeys (twoL (m 1) (m 0) η (q 0) (v 0)) (q 1) (v 1) t ↔ Obeys (soloL (m 1) (m 0) η (q 1) (q 0) (v 0) (a 0)) (q 1) (v 1) t) := by
  refine ⟨fun p hp => bodies_vacuum m h.smooth (massNext_smooth h) hp, fun k t μ hμ => mass_fixed h.smooth hμ k fun b hb => ?_, fun η t => ⟨first_body h.apart (h.dq 0) (h.dq 1) (h.dv 1), first_body (fun s e => h.apart s e.symm) (h.dq 1) (h.dq 0) (h.dv 0)⟩⟩
  have : far2 (paths q b) (at' t (paths q k t)) = ‖q k t - q b t‖ ^ 2 := (far_at (q b) t (q k t)).1
  change far2 (paths q b) (at' t (paths q k t)) ≠ 0
  rw [this]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (h.apart' t hb.symm)))

/-- **And the action of a light body in the field of the other is what `soloL` says**: the limit of `light_action` for the field of the second body alone, with its number `massNext`. -/
theorem oneL_field (h : TwoPaths q v a) {k l : Fin 2} (hkl : l ≠ k) (t : ℝ) (w : E3) :
    Tendsto (fun ε => ((1 - √(-quad (slowMetric (bodyU (m l) (paths q l)) (bodyR (m l) (massNext m (paths q) l) (paths q l)) (bodyV (m l) (paths q l)) ε) (spotAt (at' t (q k t)) ε) ![1, ε * w 0, ε * w 1, ε * w 2])) / ε ^ 2 - (‖w‖ ^ 2 / 2 + m l * ‖q k t - q l t‖⁻¹)) / ε ^ 2) (𝓝[≠] 0)
      (𝓝 (nextL (m l) (m l * (3 / 2 * ‖v l t‖ ^ 2 - m k * ‖q k t - q l t‖⁻¹)) (v l t) (a l t) (q k t - q l t) w)) := by
  have r := light_action (bodyU (m l) (paths q l)) (bodyR (m l) (massNext m (paths q) l) (paths q l)) (bodyV (m l) (paths q l)) (at' t (q k t)) w
  have e := nextL_field (m₁ := m l) (μ := massNext m (paths q) l) (h.smooth l) (h.dq l) (h.dv l) (t := t) (x := q k t) (h.apart' t hkl.symm) w
  have u : bodyU (m l) (paths q l) (at' t (q k t)) = m l * ‖q k t - q l t‖⁻¹ := by rw [bodyU]; rw [show farK (paths q l) (at' t (q k t)) = _ from (far_at (q l) t (q k t)).2]
  have mm : massNext m (paths q) l t = m l * (3 / 2 * ‖v l t‖ ^ 2 - m k * ‖q k t - q l t‖⁻¹) := by rw [massNext_two h l k hkl.symm, norm_sub_rev]
  rw [mm] at e
  rw [u, ← (norm_dot w).1] at r
  refine r.trans (le_of_eq ?_)
  rw [← e, ← (norm_dot w).1]
  congr 1
  rw [show bodyU (m l) (fun t => (q l t : Coord 3)) (at' t (q k t)) = _ from u]; rfl
end capstone

end RH.PairWaves

end

#print axioms RH.PairWaves.hole_tree
#print axioms RH.PairWaves.own_mass
#print axioms RH.PairWaves.mass_fixed
#print axioms RH.PairWaves.light_action
#print axioms RH.PairWaves.nextL_field
#print axioms RH.PairWaves.two_one
#print axioms RH.PairWaves.gap_obeys
#print axioms RH.PairWaves.first_body
#print axioms RH.PairWaves.twoL_swap
#print axioms RH.PairWaves.from_einstein
#print axioms RH.PairWaves.oneL_field
