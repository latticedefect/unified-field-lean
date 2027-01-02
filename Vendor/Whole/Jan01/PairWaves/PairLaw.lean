import Vendor.Whole.Jan01.PairWaves.PairFall
import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.Schwarzschild

/-!
# Where the law of two bodies comes from

The first correction to Newton's law for two bodies (Lorentz and Droste 1917; Einstein, Infeld and Hoffmann 1938) has five numbers in it, `3/2, −7/2, −1/2, 0, 1/2`. They need not be put in. Two things fix them: what one light body does round a hole, which the tree has exactly, and that the centre of the energy goes straight.

* `hole_round`: the hole's metric (`kerrBL M 0`) in places that are round, `r = ρ (1 + M/2ρ)²`: the same in every direction. **`hole_first`**: the action of a body round it, to the first order beyond Newton: `⅛ v⁴ + (3/2)(m/ρ) v² − ½ (m/ρ)²`.
* `firstL`: the first correction for two bodies in its general form, with five free numbers. `centre_moves`: along Newton's motion the centre of the energy, each body with its energy of motion and half of what is between the two, has the velocity `centreV`.
* **`forced`**: a light body does what a body round a hole does, and the centre of the energy goes straight, if and only if the five numbers are `3/2, −7/2, −1/2, 0, 1/2`.

**What it teaches.** The term that no single hole can show, `−7/2 v₀·v₁ − ½ (n·v₀)(n·v₁)`, is there so that what is between the two bodies has its share in the centre.

**Put in: the form.** One term `m₀m₁/r` with two velocities in it, the same for both bodies, one term `m₀m₁(m₀ + m₁)/r²`, and nothing else; and the places are those in which the hole is round. That this form is what Einstein's equations give for two bodies is not proved here. Since done: `FromEinstein.lean` (`from_einstein`). The tree has them exactly for two at rest (`ShrinkingPair/TwoHoles`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Set Filter Topology RH.ShrinkingPair RH.ColeyProblems RH.GravityLaw RH.GravityLaw.KerrGeodesic RH.GravityLaw.Horizon
open scoped InnerProductSpace

/-! ## 1. One body round a hole -/

/-- **The hole in round places.** With the distance `ρ`, `r = ρ (1 + M/2ρ)²`, the hole's metric is the same in every direction. -/
theorem hole_round {M ρ : ℝ} (hM : 0 < M) (hρ : M / 2 < ρ) (t θ φ a b c : ℝ) :
    HasDerivAt (fun ρ => ρ * (1 + M / (2 * ρ)) ^ 2) (1 - (M / (2 * ρ)) ^ 2) ρ ∧
      quad (kerrBL M 0) ![t, ρ * (1 + M / (2 * ρ)) ^ 2, θ, φ] ![1, (1 - (M / (2 * ρ)) ^ 2) * a, b, c] =
        -((1 - M / (2 * ρ)) / (1 + M / (2 * ρ))) ^ 2 + (1 + M / (2 * ρ)) ^ 4 * (a ^ 2 + ρ ^ 2 * (b ^ 2 + Real.sin θ ^ 2 * c ^ 2)) := by
  have ρ0 : 0 < ρ := by linarith
  constructor
  · have i : HasDerivAt (fun ρ : ℝ => 1 + M / (2 * ρ)) (-(M / (2 * ρ ^ 2))) ρ := by
      have := (((hasDerivAt_inv ρ0.ne').const_mul (M / 2)).const_add 1)
      refine (this.congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_deriv (by field_simp)
      simp only [mul_inv, div_eq_mul_inv]; ring
    refine ((hasDerivAt_id' ρ).fun_mul (i.fun_pow 2)).congr_deriv ?_
    push_cast; field_simp; ring
  · obtain ⟨u, hu⟩ : ∃ u, u = M / (2 * ρ) := ⟨_, rfl⟩
    have u0 : 0 < u := by rw [hu]; positivity
    have u1 : u < 1 := by rw [hu, div_lt_one (by positivity)]; linarith
    have Mu : M = 2 * ρ * u := by rw [hu]; field_simp
    have h2 : 2 * M < ρ * (1 + u) ^ 2 := by rw [Mu]; nlinarith [mul_pos ρ0 (pow_pos (sub_pos.2 u1) 2)]
    rw [← hu, quad_zero hM (by simpa using h2)]
    have f : 1 - 2 * M / (ρ * (1 + u) ^ 2) = ((1 - u) / (1 + u)) ^ 2 := by rw [Mu]; field_simp; ring
    have g : (1 - u) ≠ 0 := by intro q; linarith
    simp
    rw [f]
    field_simp
    linear_combination 2 * (1 - u) ^ 2 * Mu

/-- The square of the rate of a body's own clock round a hole of the mass `m`, at `k = 1/ρ` with the square `s` of the speed, in units in which light has the speed `1/√η`. -/
def ownTime2 (m η k s : ℝ) : ℝ := ((1 - η * (m * k) / 2) / (1 + η * (m * k) / 2)) ^ 2 - η * (1 + η * (m * k) / 2) ^ 4 * s

/-- What the body's clock loses, over `η`: the action of the body per mass. -/
def holeL (m η k s : ℝ) : ℝ := (1 - √(ownTime2 m η k s)) / η

/-- **The action of a body round a hole, to the first order beyond Newton's `½v² + m/ρ`.** -/
theorem hole_first (m k s : ℝ) : Tendsto (fun η => (holeL m η k s - (s / 2 + m * k)) / η) (𝓝[>] 0) (𝓝 (s ^ 2 / 8 + 3 / 2 * (m * k) * s - (m * k) ^ 2 / 2)) := by
  obtain ⟨g, hg⟩ : ∃ g, g = m * k := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ, b = fun η => g ^ 2 * (2 + η * g / 2) / (1 + η * g / 2) ^ 2 - s * (g / 2) * (4 + 6 * (η * g / 2) + 4 * (η * g / 2) ^ 2 + (η * g / 2) ^ 3) := ⟨_, rfl⟩
  have X : ∀ η, 1 + η * g / 2 ≠ 0 → ownTime2 m η k s = 1 - 2 * η * (s / 2 + g) + η ^ 2 * b η := fun η h => by
    have h' : 2 + η * g ≠ 0 := fun q => h (by linarith)
    rw [ownTime2, ← hg, hb]; field_simp; ring
  have cX : ContinuousAt (fun η => ownTime2 m η k s) 0 := by
    have : ContinuousAt (fun η => (1 - η * (m * k) / 2) / (1 + η * (m * k) / 2)) 0 := ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    unfold ownTime2; exact (this.pow 2).sub (by fun_prop)
  have X0 : ownTime2 m 0 k s = 1 := by simp [ownTime2]
  have cb : ContinuousAt b 0 := by
    rw [hb]
    have : ContinuousAt (fun η => g ^ 2 * (2 + η * g / 2) / (1 + η * g / 2) ^ 2) 0 := ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    exact this.sub (by fun_prop)
  have cs : ContinuousAt (fun η => √(ownTime2 m η k s)) 0 := cX.sqrt
  have c1 : ContinuousAt (fun η => ((s / 2 + g) * ((2 * (s / 2 + g) - η * b η) / (1 + √(ownTime2 m η k s))) - b η) / (1 + √(ownTime2 m η k s))) 0 := by
    have d : ContinuousAt (fun η => 1 + √(ownTime2 m η k s)) 0 := continuousAt_const.add cs
    have n : (1 : ℝ) + √(ownTime2 m 0 k s) ≠ 0 := by positivity
    exact ((continuousAt_const.mul ((continuousAt_const.sub (continuousAt_id.mul cb)).div d n)).sub cb).div d n
  have l := c1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have v : ((s / 2 + g) * ((2 * (s / 2 + g) - 0 * b 0) / (1 + √(ownTime2 m 0 k s))) - b 0) / (1 + √(ownTime2 m 0 k s)) = s ^ 2 / 8 + 3 / 2 * (m * k) * s - (m * k) ^ 2 / 2 := by
    rw [X0, Real.sqrt_one, hb, ← hg]; norm_num; ring
  rw [v] at l
  refine l.congr' ?_
  have e1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < ownTime2 m η k s := nhdsWithin_le_nhds (cX.eventually (lt_mem_nhds (by show 0 < ownTime2 m 0 k s; rw [X0]; exact one_pos)))
  have c2 : ContinuousAt (fun η : ℝ => 1 + η * g / 2) 0 := by fun_prop
  have e2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < 1 + η * g / 2 := nhdsWithin_le_nhds (c2.eventually (lt_mem_nhds (by norm_num)))
  filter_upwards [e1, e2, self_mem_nhdsWithin] with η h1 h2 h3
  have h3' : η ≠ 0 := (show (0 : ℝ) < η from h3).ne'
  have q := Real.sq_sqrt h1.le
  have n : 1 + √(ownTime2 m η k s) ≠ 0 := by positivity
  rw [X η h2.ne'] at q
  rw [holeL, ← hg]
  rw [X η h2.ne'] at n ⊢
  generalize √(1 - 2 * η * (s / 2 + g) + η ^ 2 * b η) = w at *
  generalize b η = β at *
  generalize s / 2 + g = a at *
  field_simp
  linear_combination (1 + w + η * a) * q

/-! ## 2. The law is forced -/

/-- **The first correction to the action of two bodies**, in its most general form: the next term of the motion, one term for what passes between the two with four free numbers for how it knows the velocities, and one of the second order in the masses with a fifth. -/
def firstL (A B C D α m₀ m₁ k : ℝ) (n v₀ v₁ : E3) : ℝ :=
  m₀ * (‖v₀‖ ^ 2) ^ 2 / 8 + m₁ * (‖v₁‖ ^ 2) ^ 2 / 8 + m₀ * m₁ * k * (A * (‖v₀‖ ^ 2 + ‖v₁‖ ^ 2) + B * ⟪v₀, v₁⟫_ℝ + C * (⟪n, v₀⟫_ℝ * ⟪n, v₁⟫_ℝ) + D * (⟪n, v₀⟫_ℝ ^ 2 + ⟪n, v₁⟫_ℝ ^ 2)) - α * m₀ * m₁ * (m₀ + m₁) * k ^ 2

/-- **A light body does what a body round a hole does.** -/
def HoleLimit (A B C D α : ℝ) : Prop := ∀ (m k : ℝ) (n v : E3), 0 < m → 0 < k → ‖n‖ = 1 →
  Tendsto (fun μ => firstL A B C D α μ m k n v 0 / μ) (𝓝[>] 0) (𝓝 ((‖v‖ ^ 2) ^ 2 / 8 + 3 / 2 * (m * k) * ‖v‖ ^ 2 - (m * k) ^ 2 / 2))

/-- The velocity of the centre of the energy, at its first correction, along Newton's motion. -/
def centreV (m₀ m₁ : ℝ) (x v₀ v₁ : E3) : E3 :=
  (m₀ * ‖v₀‖ ^ 2 / 2) • v₀ + (m₁ * ‖v₁‖ ^ 2 / 2) • v₁ - (m₀ * m₁ * ‖x‖⁻¹ / 2) • (v₀ + v₁) - (m₀ * m₁ * ‖x‖⁻¹ ^ 3 * ⟪x, v₀ + v₁⟫_ℝ / 2) • x

/-- **It is that velocity**: each body carries its energy of motion and half of what the two have between them. -/
theorem centre_moves {m₀ m₁ t : ℝ} {q₀ q₁ v₀ v₁ : ℝ → E3} (h : q₀ t ≠ q₁ t) (d0 : HasDerivAt q₀ (v₀ t) t) (d1 : HasDerivAt q₁ (v₁ t) t)
    (e0 : HasDerivAt v₀ (-(m₁ * ‖q₀ t - q₁ t‖⁻¹ ^ 3) • (q₀ t - q₁ t)) t) (e1 : HasDerivAt v₁ ((m₀ * ‖q₀ t - q₁ t‖⁻¹ ^ 3) • (q₀ t - q₁ t)) t) :
    HasDerivAt (fun t => (m₀ * ‖v₀ t‖ ^ 2 / 2 - m₀ * m₁ * ‖q₀ t - q₁ t‖⁻¹ / 2) • q₀ t + (m₁ * ‖v₁ t‖ ^ 2 / 2 - m₀ * m₁ * ‖q₀ t - q₁ t‖⁻¹ / 2) • q₁ t) (centreV m₀ m₁ (q₀ t - q₁ t) (v₀ t) (v₁ t)) t := by
  have k := (hasDeriv_inv_norm (d0.fun_sub d1).hasDerivWithinAt (s := univ) (sub_ne_zero.2 h)).hasDerivAt univ_mem
  have a := (((e0.norm_sq.const_mul m₀).div_const 2).fun_sub ((k.const_mul (m₀ * m₁)).div_const 2)).fun_smul d0
  have b := (((e1.norm_sq.const_mul m₁).div_const 2).fun_sub ((k.const_mul (m₀ * m₁)).div_const 2)).fun_smul d1
  refine (a.fun_add b).congr_deriv ?_
  generalize hx : q₀ t - q₁ t = x
  have e : q₀ t = x + q₁ t := by rw [← hx]; abel
  rw [e, centreV]
  simp only [inner_smul_right, inner_sub_right, inner_add_right, real_inner_comm x]
  generalize ⟪x, v₀ t⟫_ℝ = α
  generalize ⟪x, v₁ t⟫_ℝ = β
  generalize ‖x‖⁻¹ = k
  module

/-- **The centre of the energy goes straight**: its velocity is the whole momentum, over the whole energy. At the first correction: a push of both bodies together changes the action by the velocity of that centre. -/
def Straight (A B C D α : ℝ) : Prop := ∀ (m₀ m₁ : ℝ) (x v₀ v₁ w : E3), 0 < m₀ → 0 < m₁ → x ≠ 0 →
  HasDerivAt (fun s : ℝ => firstL A B C D α m₀ m₁ ‖x‖⁻¹ (‖x‖⁻¹ • x) (v₀ + s • w) (v₁ + s • w)) ⟪centreV m₀ m₁ x v₀ v₁, w⟫_ℝ 0

section push
variable {v w n : E3}

theorem line_deriv (v w : E3) : HasDerivAt (fun s : ℝ => v + s • w) w 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v

theorem sq_push (v w : E3) : HasDerivAt (fun s : ℝ => ‖v + s • w‖ ^ 2) (2 * ⟪v, w⟫_ℝ) 0 := by simpa using (line_deriv v w).norm_sq

theorem in_push (n v w : E3) : HasDerivAt (fun s : ℝ => ⟪n, v + s • w⟫_ℝ) ⟪n, w⟫_ℝ 0 := by simpa using (hasDerivAt_const (0 : ℝ) n).inner ℝ (line_deriv v w)
end push

theorem firstL_push (A B C D α m₀ m₁ k : ℝ) (n v₀ v₁ w : E3) : HasDerivAt (fun s : ℝ => firstL A B C D α m₀ m₁ k n (v₀ + s • w) (v₁ + s • w))
    (m₀ * ‖v₀‖ ^ 2 / 2 * ⟪v₀, w⟫_ℝ + m₁ * ‖v₁‖ ^ 2 / 2 * ⟪v₁, w⟫_ℝ + m₀ * m₁ * k * ((2 * A + B) * (⟪v₀, w⟫_ℝ + ⟪v₁, w⟫_ℝ) + (C + 2 * D) * ((⟪n, v₀⟫_ℝ + ⟪n, v₁⟫_ℝ) * ⟪n, w⟫_ℝ))) 0 := by
  have a := sq_push v₀ w; have b := sq_push v₁ w; have c := in_push n v₀ w; have d := in_push n v₁ w
  have e := (line_deriv v₀ w).inner ℝ (line_deriv v₁ w)
  refine ((((((a.fun_pow 2).const_mul m₀).div_const 8).fun_add (((b.fun_pow 2).const_mul m₁).div_const 8)).fun_add
    (((((a.fun_add b).const_mul A).fun_add (e.const_mul B)).fun_add ((c.fun_mul d).const_mul C)).fun_add (((c.fun_pow 2).fun_add (d.fun_pow 2)).const_mul D) |>.const_mul (m₀ * m₁ * k))).sub_const (α * m₀ * m₁ * (m₀ + m₁) * k ^ 2)).congr_deriv ?_
  simp only [zero_smul, add_zero, real_inner_comm v₁ w]
  push_cast; ring

theorem centreV_push (m₀ m₁ : ℝ) (x v₀ v₁ w : E3) : ⟪centreV m₀ m₁ x v₀ v₁, w⟫_ℝ =
    m₀ * ‖v₀‖ ^ 2 / 2 * ⟪v₀, w⟫_ℝ + m₁ * ‖v₁‖ ^ 2 / 2 * ⟪v₁, w⟫_ℝ - m₀ * m₁ * ‖x‖⁻¹ / 2 * ((⟪v₀, w⟫_ℝ + ⟪v₁, w⟫_ℝ) + (⟪‖x‖⁻¹ • x, v₀⟫_ℝ + ⟪‖x‖⁻¹ • x, v₁⟫_ℝ) * ⟪‖x‖⁻¹ • x, w⟫_ℝ) := by
  simp only [centreV, inner_sub_left, inner_add_left, inner_add_right, inner_smul_left]; simp; ring

/-- **Nothing is left to choose.** A light body round the other moves as round a hole, and the centre of the energy goes straight: these two fix all five numbers, `3/2, −7/2, −1/2, 0, 1/2`. -/
theorem forced (A B C D α : ℝ) : (HoleLimit A B C D α ∧ Straight A B C D α) ↔ A = 3 / 2 ∧ B = -(7 / 2) ∧ C = -(1 / 2) ∧ D = 0 ∧ α = 1 / 2 := by
  -- the limit of the light body
  have lim : ∀ (m k : ℝ) (n v : E3), Tendsto (fun μ => firstL A B C D α μ m k n v 0 / μ) (𝓝[>] 0) (𝓝 ((‖v‖ ^ 2) ^ 2 / 8 + m * k * (A * ‖v‖ ^ 2 + D * ⟪n, v⟫_ℝ ^ 2) - α * m * m * k ^ 2)) := fun m k n v => by
    have c : ContinuousAt (fun μ : ℝ => (‖v‖ ^ 2) ^ 2 / 8 + m * k * (A * ‖v‖ ^ 2 + D * ⟪n, v⟫_ℝ ^ 2) - α * m * (μ + m) * k ^ 2) 0 := by fun_prop
    have l := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [zero_add] at l
    refine l.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with μ hμ
    have : μ ≠ 0 := (show (0 : ℝ) < μ from hμ).ne'
    rw [firstL]; simp; field_simp
  have e0 : ‖(EuclideanSpace.single 0 1 : E3)‖ = 1 := by simp
  have e1 : ‖(EuclideanSpace.single 1 1 : E3)‖ = 1 := by simp
  have e01 : ⟪(EuclideanSpace.single 0 1 : E3), EuclideanSpace.single 1 1⟫_ℝ = 0 := by simp [EuclideanSpace.inner_single_left]
  have e00 : ⟪(EuclideanSpace.single 0 1 : E3), EuclideanSpace.single 0 1⟫_ℝ = 1 := by simp
  have e11 : ⟪(EuclideanSpace.single 1 1 : E3), EuclideanSpace.single 1 1⟫_ℝ = 1 := by simp
  constructor
  · rintro ⟨H, S⟩
    have h := fun v => tendsto_nhds_unique (lim 1 1 (EuclideanSpace.single 0 1) v) (H 1 1 (EuclideanSpace.single 0 1) v one_pos one_pos e0)
    have h0 := h 0
    have h1 := h (EuclideanSpace.single 1 1)
    have h2 := h (EuclideanSpace.single 0 1)
    rw [e1, e01] at h1; rw [e0, e00] at h2; simp at h0
    have α1 : α = 1 / 2 := by linarith
    have A1 : A = 3 / 2 := by rw [α1] at h1; norm_num at h1; linarith
    have D1 : D = 0 := by rw [α1, A1] at h2; norm_num at h2; linarith
    have x0 : (EuclideanSpace.single 0 1 : E3) ≠ 0 := norm_ne_zero_iff.1 (by rw [e0]; exact one_ne_zero)
    have s := fun v w => (firstL_push A B C D α 1 1 ‖(EuclideanSpace.single 0 1 : E3)‖⁻¹ (‖(EuclideanSpace.single 0 1 : E3)‖⁻¹ • EuclideanSpace.single 0 1) v 0 w).unique (S 1 1 (EuclideanSpace.single 0 1) v 0 w one_pos one_pos x0)
    simp only [centreV_push, e0, inv_one, one_smul, inner_zero_left, inner_zero_right] at s
    have s1 := s (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)
    have s2 := s (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
    rw [e11, e01] at s1; rw [e00] at s2
    have B1 : B = -(7 / 2) := by rw [A1] at s1; linarith
    have C1 : C = -(1 / 2) := by rw [A1, B1, D1] at s2; linarith
    exact ⟨A1, B1, C1, D1, α1⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨fun m k n v _ _ _ => ?_, fun m₀ m₁ x v₀ v₁ w _ _ _ => ?_⟩
    · have := lim m k n v
      refine this.trans (le_of_eq ?_); congr 1; ring
    · rw [centreV_push]; exact (firstL_push _ _ _ _ _ m₀ m₁ _ _ v₀ v₁ w).congr_deriv (by ring)

end RH.PairWaves

end

#print axioms RH.PairWaves.hole_round
#print axioms RH.PairWaves.hole_first
#print axioms RH.PairWaves.centre_moves
#print axioms RH.PairWaves.forced
