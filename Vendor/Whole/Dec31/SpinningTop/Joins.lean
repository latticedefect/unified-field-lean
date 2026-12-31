import Vendor.Whole.Dec31.SpinningTop.HalfPeriod
import Vendor.Whole.Dec31.SpinningTop.Primes
import Vendor.Whole.Dec24.GravityLaw.BianchiTwo.Bounce
import Vendor.Whole.Dec26.HalfTurns.HalfTurns
import Vendor.Whole.Dec27.HoleDirections.Area
import Vendor.Whole.Dec30.ShannonGravity.FrobeniusAxes

/-!
# The bounce near the bang is a racket's flip, and a Myers–Perry hole has none

Tom, 2026-12-31: "this is deep chase", "myers perry kerr hole".

* **`bounce_is_flip`**: every vacuum Bianchi II universe, the bounce that carries one Kasner epoch of the closed universe into the next (`RH.GravityLaw.BianchiTwo.bounce_law`, `bounce_is_bianchiTwo`), is the flip of a top: for any moments
  `0 < p < q < r` there is a flip `(x, y, z)` of that top, from the spin `−w` to `+w` about its middle axis, such that at every time the velocity of the side that meets the wall is `−κ y` and the square of that side is a multiple of `x`,
  and of `z`. The Kasner epochs are the two steady spins; the wall is the wobble, and its growth rate is twice the velocity of that side. The whole row of bounces is in `Row.lean`.
* **`flip_is_half_turn`**: the half period of the top is one of the tree's half-turns `sheetM`, `dualM` (`RH.HalfTurns.move_sheetM`, `move_dualM`), whose square on a spinor is `−1`; `α ↦ q/α` is `dualM` seen from a boost by `½ log q`
  (`RH.HalfTurns.frob_is_boosted_dual`).
* **`hole_is_round`**: a Myers–Perry hole in `2n + 2` dimensions, any spins: every rotation of every plane is a symmetry (`isKilling_orbit`), and the plane `i` has the moment `μ (r² + aᵢ²)`, the ratio of its angular momentum to its rate.
  **`prime_moments`**: for the hole that Frobenius gives at a prime `p`, these moments are all different.
* **`tilt_eq`**, **`tilt_keeps_size`**: for a free body that is round in each of two planes, with any moments and any rates, Euler's equations linearised at the steady spin move a tilt `B` of one plane into the other by
  `B' = α J B − β B J`, and the size of `B` is constant. No tilt grows.

**What it teaches.** Different moments do not make a racket. The top's three planes of rotation share their directions two by two, and the body is not round about its middle axis; the hole's planes share none, and the hole is round in each. So
the hole of Frobenius, with a different moment to every plane, has no middle axis, in any dimension. The flip needs a body that is not round about its spin.

**Triviality check.** `bounce_is_flip` compares two solutions in closed form, `tanh` and `1/cosh`; not by definition is that they are the same functions, wall and wobble. One bounce is one flip; the closed universe's row of bounces is not the
motion of one top, which repeats (`Row.lean`). `tilt_keeps_size` is that `J` is antisymmetric. That a hole answers a tilt as a free body does is a reading, not a theorem about Einstein's equations; what is proved of the hole itself is `hole_is_round`.
The unstable directions that `RH.HoleDirections.count` finds are of the free energy, at fixed temperature; they are not flips.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

namespace RH.SpinningTop

open Filter Topology Real

/-! ## 1. The bounce is the flip -/

/-- **The bounce of Bianchi II is the flip of a racket**, for a top of any three moments. -/
theorem bounce_is_flip {b : Fin 3 → ℝ → ℝ} (hb : ∀ i, ContDiff ℝ 2 (b i)) (hV : RH.GravityLaw.IsVacuum (RH.GravityLaw.BianchiTwo.gauged b) Set.univ) {p q r : ℝ} (hp : 0 < p) (hpq : p < q) (hqr : q < r) :
    ∃ (w : ℝ) (x y z : ℝ → ℝ), 0 < w ∧ Motion p q r x y z ∧ Tendsto (fun t => (x t, y t, z t)) atBot (𝓝 (0, -w, 0)) ∧ Tendsto (fun t => (x t, y t, z t)) atTop (𝓝 (0, w, 0)) ∧
      ∃ κ₁ κ₂ κ₃ : ℝ, 0 < κ₁ ∧ 0 < κ₂ ∧ 0 < κ₃ ∧ sig p q r w = 2 * (κ₂ * w) ∧ ∀ t, deriv (b 0) t = -κ₂ * y t ∧ exp (2 * b 0 t) = κ₁ * x t ∧ exp (2 * b 0 t) = κ₃ * z t := by
  obtain ⟨k, s, c, v, hk, -, rfl⟩ := RH.GravityLaw.BianchiTwo.exists_taub hb hV
  have h1 := sub_pos.2 hpq
  have h2 := sub_pos.2 hqr
  have hq := hp.trans hpq
  have hr := hq.trans hqr
  set g := √((q - p) * (r - q) / (p * r)) with hg
  have g0 : 0 < g := Real.sqrt_pos.2 (by positivity)
  set w := 2 * k / g with hw
  have w0 : 0 < w := by positivity
  have hsig : sig p q r w = 2 * k := by
    have e : rate q p r w = (2 * k) ^ 2 := by
      have : rate q p r w = (q - p) * (r - q) / (p * r) * w ^ 2 := by unfold rate; ring
      rw [this, ← Real.sq_sqrt (show 0 ≤ (q - p) * (r - q) / (p * r) by positivity), ← hg, ← mul_pow, hw, mul_div_cancel₀ _ g0.ne']
    rw [sig, e, Real.sqrt_sq (by positivity)]
  obtain ⟨hX, hZ, -⟩ := relations hp hpq hqr w0
  have shB : Tendsto (fun t : ℝ => t + -s) atBot atBot := tendsto_atBot_add_const_right _ _ tendsto_id
  have shT : Tendsto (fun t : ℝ => t + -s) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  refine ⟨w, _, _, _, w0, (flip_path hp hpq hqr w0).later (-s), (flip_ends hp hpq hqr w0).1.comp shB, (flip_ends hp hpq hqr w0).2.comp shT,
    2 * k / topX p q r w, k / w, 2 * k / topZ p q r w, by positivity, by positivity, by positivity, by rw [hsig, div_mul_cancel₀ _ w0.ne'], fun t => ?_⟩
  have e0 : RH.GravityLaw.BianchiTwo.taub k s c v 0 = RH.GravityLaw.BianchiTwo.hit k s := rfl
  have e1 : exp (2 * RH.GravityLaw.BianchiTwo.hit k s t) = 2 * k * (1 / cosh (2 * k * (t - s))) := by
    have : 0 < 2 * k / cosh (2 * k * (t - s)) := by have := cosh_pos (2 * k * (t - s)); positivity
    rw [RH.GravityLaw.BianchiTwo.hit, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, exp_log this]; ring
  rw [e0, e1, RH.GravityLaw.BianchiTwo.deriv_hit hk, hsig, ← sub_eq_add_neg]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-! ## 2. The half period is a half-turn of the sky -/

/-- **After its half period the top's spin has made one of the tree's half-turns.** -/
theorem flip_is_half_turn {a b c : ℝ} {x y z : ℝ → ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (h : Motion a b c x y z) (hD : off a b c (x 0) (y 0) (z 0) b ≠ 0) :
    ∃ T > 0, ∃ H ∈ ({RH.HalfTurns.dualM, RH.HalfTurns.sheetM} : Set (Matrix (Fin 2) (Fin 2) ℂ)), H * H = -1 ∧
      ∀ t s, RH.PenroseSky.event s (x (t + T)) (y (t + T)) (z (t + T)) = RH.PenroseSky.move H (RH.PenroseSky.event s (x t) (y t) (z t)) := by
  rcases lt_or_gt_of_ne hD with hD | hD
  · obtain ⟨T, hT, k⟩ := (half_period ha hab hbc h).2 hD
    refine ⟨T, hT, _, Or.inr rfl, RH.HalfTurns.quaternion_relations.2.1, fun t s => ?_⟩
    rw [RH.HalfTurns.move_sheetM, (k t).1, (k t).2.1, (k t).2.2]
  · obtain ⟨T, hT, k⟩ := (half_period ha hab hbc h).1 hD
    refine ⟨T, hT, _, Or.inl rfl, RH.HalfTurns.quaternion_relations.2.2.1, fun t s => ?_⟩
    rw [RH.HalfTurns.move_dualM, (k t).1, (k t).2.1, (k t).2.2]

/-! ## 3. The Myers–Perry hole is round in each of its planes -/

open RH.GravityLaw.MyersPerryVacuum in
/-- **A Myers–Perry hole is round in every plane, whatever its spins**, and the plane `i` has the moment `μ (r² + aᵢ²)`: its angular momentum `μ aᵢ` over its rate. -/
theorem hole_is_round {n : ℕ} (μ : ℝ) (a : Fin n → ℝ) (ch : SphereChart n) {r : ℝ} (hr : 0 < r) :
    (∀ ω : Fin n → ℝ, RH.GravityLaw.IsKilling (mpMetric μ a ch) (fun _ => orbit 0 ω) Set.univ) ∧
      ∀ i, (RH.HoleDirections.hole μ a).2 i = μ * (r ^ 2 + a i ^ 2) * -mpOm a r i := by
  refine ⟨fun ω => isKilling_orbit μ a ch 0 ω, fun i => ?_⟩
  have : r ^ 2 + a i ^ 2 ≠ 0 := by positivity
  show μ * a i = _
  rw [mpOm]; field_simp

/-- **The hole that Frobenius gives at a prime has a different moment to every plane.** -/
theorem prime_moments {p : ℕ} (hp : 1 < p) (c : ℕ) {r : ℝ} (hr : 0 < r) : Function.Injective fun k : Fin c => r ^ 2 + RH.FrobeniusAxes.axisSpin p c r k ^ 2 := by
  intro k l h
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have h1 : RH.FrobeniusAxes.axisSpin p c r k ^ 2 = RH.FrobeniusAxes.axisSpin p c r l ^ 2 := add_left_cancel h
  have h2 := (pow_left_inj₀ (by unfold RH.FrobeniusAxes.axisSpin; positivity) (by unfold RH.FrobeniusAxes.axisSpin; positivity) two_ne_zero).1 h1
  unfold RH.FrobeniusAxes.axisSpin at h2
  rw [div_eq_div_iff (by positivity) (by positivity)] at h2
  have h3 := pow_right_injective₀ hp0 (by exact_mod_cast hp.ne') (mul_left_cancel₀ hr.ne' h2)
  have := k.2
  have := l.2
  exact Fin.ext (by omega)

/-- The quarter turn of a plane. -/
def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

open Matrix in
/-- **Euler's equations of a free body in four directions, near a steady spin in two planes.** The body has the constants `l₁` in the first plane and `l₂` in the second, `L = diag(l₁, l₁, l₂, l₂)`, its angular momentum is `LΩ + ΩL`, and `M' = [M, Ω]`.
At the steady spin with the rates `ω₁, ω₂` the linear part on a tilt `B` of one plane into the other is, in the corner that `B` fills, `(l₁ + l₂)` times `α J B − β B J`, `α = ω₁ (l₁ − l₂)/(l₁ + l₂)`, `β = ω₂ (l₂ − l₁)/(l₁ + l₂)`. -/
theorem tilt_eq {l₁ l₂ : ℝ} (hl : l₁ + l₂ ≠ 0) (ω₁ ω₂ : ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    let L : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks (l₁ • 1) 0 0 (l₂ • 1)
    let Ω := fromBlocks (ω₁ • J) 0 0 (ω₂ • J)
    let D := fromBlocks 0 B (-Bᵀ) 0
    (((L * D + D * L) * Ω - Ω * (L * D + D * L)) + ((L * Ω + Ω * L) * D - D * (L * Ω + Ω * L))).toBlocks₁₂ =
      (l₁ + l₂) • ((ω₁ * (l₁ - l₂) / (l₁ + l₂)) • (J * B) - (ω₂ * (l₂ - l₁) / (l₁ + l₂)) • (B * J)) := by
  intro L Ω D
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [L, Ω, D, J, toBlocks₁₂, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    field_simp
    ring

/-- **No tilt grows.** A tilt that moves by `B' = α J B − β B J` keeps the sum of the squares of its entries, for any `α, β`: any moments and any rates of the two planes. -/
theorem tilt_keeps_size {α β : ℝ} {B : ℝ → Matrix (Fin 2) (Fin 2) ℝ} (h : ∀ t i j, HasDerivAt (fun t => B t i j) ((α • (J * B t) - β • (B t * J)) i j) t) (s t : ℝ) :
    ∑ i, ∑ j, B s i j ^ 2 = ∑ i, ∑ j, B t i j ^ 2 := by
  have d : ∀ t, HasDerivAt (fun t => ∑ i, ∑ j, B t i j ^ 2) 0 t := fun t => by
    refine (HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (h t i j).fun_pow 2).congr_deriv ?_
    simp [Fin.sum_univ_two, J, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    ring
  exact is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) s t

end RH.SpinningTop
