import Vendor.Whole.Jan01.LightVortex.ReturnTorus
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# A collapse that is locked has a circle or a torus of limits

Tom, 2027-01-01: "are you thinking about how this connects". The join of `Locking.lean` with `ReturnTorus.lean`. `limits_torus` supposes a path that comes home exactly. A flow does not: OpenAI's locking theorem (*Robust blowup V*, Theorem 8.3) gives one that misses by an error that falls exponentially. Here that is enough.

* `Locked θ P C γ Φ`: `Φ (s + P)` is within `C e^{−γs}` of `Φ s` turned by `θ`.
* **`locked_path`**: then there is one path `Ψ` that comes home exactly, and `Φ s` is within `C e^{−γs}/(1 − e^{−γP})` of it: their Proposition 9.3.
* **`locked_limits`**: what is seen of `Φ` on smaller and smaller scales is what is seen of `Ψ`.
* **`locked_torus`**, **`locked_circle`**: so the limits of the flow itself are a torus if the turn does not close and a circle if it does: their Corollary 7.8, for every locked path in a complete space on which the circle acts by isometries.

The chain is then: a dependence that is weak (`small_difference`) makes differences improve at every scale; that makes them fall exponentially (`locks`); a state that is locked returns (`locked_path`); and a return is a torus (`locked_torus`), with one Euler factor (`ball_is_factor`).

**Triviality check.** A Cauchy sequence, uniform on half-lines, and the earlier theorems. The hypothesis is asked for all `s`; a path known only from a time on can be continued backwards by a constant, with a larger `C`.

**Not here.** That a flow is locked: that is their theorem, and it rests on papers I to IV.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Filter Topology Set

variable {F : Type*} [MetricSpace F] [CompleteSpace F] [AddAction Turns F] [ContinuousVAdd Turns F] [IsIsometricVAdd Turns F]

/-- **A path that nearly comes home**, with a miss that falls as `e^{−γs}`. -/
structure Locked (θ : Turns) (P C γ : ℝ) (Φ : ℝ → F) : Prop where
  cont : Continuous Φ
  near : ∀ s, dist (θ +ᵥ Φ s) (Φ (s + P)) ≤ C * Real.exp (-(γ * s))

variable {θ : Turns} {P C γ : ℝ} {Φ : ℝ → F}

/-- **A locked path follows one that comes home exactly.** -/
theorem locked_path (h : Locked θ P C γ Φ) (hP : 0 < P) (hγ : 0 < γ) :
    ∃ Ψ : ℝ → F, Turned θ P Ψ ∧ ∀ s, dist (Φ s) (Ψ s) ≤ C * Real.exp (-(γ * s)) / (1 - Real.exp (-(γ * P))) := by
  have hr : Real.exp (-(γ * P)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  obtain ⟨a, ha⟩ : ∃ a : ℝ → ℕ → F, a = fun (s : ℝ) (n : ℕ) => (-(n • θ)) +ᵥ Φ (s + n * P) := ⟨_, rfl⟩
  have hs : ∀ s n, dist (a s n) (a s (n + 1)) ≤ C * Real.exp (-(γ * s)) * Real.exp (-(γ * P)) ^ n := fun s n => by
    have e1 : a s n = (-((n + 1) • θ)) +ᵥ (θ +ᵥ Φ (s + n * P)) := by
      rw [ha, vadd_vadd]; dsimp only; congr 1; rw [succ_nsmul]; abel
    have e2 : a s (n + 1) = (-((n + 1) • θ)) +ᵥ Φ (s + n * P + P) := by
      rw [ha]; dsimp only; congr 2; push_cast; ring
    rw [e1, e2, (isometry_vadd F (-((n + 1) • θ))).dist_eq]
    refine (h.near _).trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]; congr 2; ring
  have hc : ∀ s, ∃ w, Tendsto (a s) atTop (𝓝 w) := fun s => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hr (hs s))
  choose Ψ hΨ using hc
  have tail : ∀ s n, dist (a s n) (Ψ s) ≤ C * Real.exp (-(γ * s)) * Real.exp (-(γ * P)) ^ n / (1 - Real.exp (-(γ * P))) := fun s n => dist_le_of_le_geometric_of_tendsto _ _ hr (hs s) (hΨ s) n
  have hC : 0 ≤ C := by
    have := dist_nonneg.trans (h.near 0)
    simpa using this
  refine ⟨Ψ, ⟨?_, fun s => ?_⟩, fun s => ?_⟩
  · refine continuous_iff_continuousAt.2 fun s₀ => ?_
    have hu : TendstoUniformlyOn (fun n s => a s n) Ψ atTop (Ioi (s₀ - 1)) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have h0 : Tendsto (fun n : ℕ => C * Real.exp (-(γ * (s₀ - 1))) * Real.exp (-(γ * P)) ^ n / (1 - Real.exp (-(γ * P)))) atTop (𝓝 0) := by
        have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hr).const_mul (C * Real.exp (-(γ * (s₀ - 1))))).div_const (1 - Real.exp (-(γ * P)))
        simpa using this
      filter_upwards [h0.eventually_lt_const hε] with n hn s hs'
      rw [dist_comm]
      refine (tail s n).trans_lt (lt_of_le_of_lt ?_ hn)
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC) (pow_nonneg (Real.exp_pos _).le _)) (by linarith)
      have : s₀ - 1 < s := hs'
      nlinarith
    have hco : ContinuousOn Ψ (Ioi (s₀ - 1)) := hu.continuousOn (Frequently.of_forall fun n => by
      rw [ha]
      exact (continuous_const.vadd (h.cont.comp (continuous_id.add continuous_const))).continuousOn)
    exact hco.continuousAt (Ioi_mem_nhds (by linarith))
  · have h1 := (tendsto_add_atTop_iff_nat 1).2 (hΨ s)
    have h2 := (continuous_const_vadd θ).continuousAt.tendsto.comp h1
    refine tendsto_nhds_unique (hΨ (s + P)) (h2.congr fun n => ?_)
    rw [ha]
    simp only [Function.comp_apply]
    rw [vadd_vadd]
    congr 1
    · rw [succ_nsmul]; abel
    · congr 1; push_cast; ring
  · have := tail s 0
    rw [ha] at this
    simpa using this

omit [CompleteSpace F] [ContinuousVAdd Turns F] [IsIsometricVAdd Turns F] in
/-- **The limits of a locked path are those of the path it follows.** -/
theorem locked_limits {Ψ : ℝ → F} {K : ℝ} (hγ : 0 < γ) (h : ∀ s, dist (Φ s) (Ψ s) ≤ K * Real.exp (-(γ * s))) : Limits Φ = Limits Ψ := by
  have key : ∀ {A B : ℝ → F}, (∀ s, dist (A s) (B s) ≤ K * Real.exp (-(γ * s))) → Limits A ⊆ Limits B := fun {A B} hAB L => by
    rintro ⟨s, hs, hL⟩
    refine ⟨s, hs, tendsto_pi_nhds.2 fun u => ?_⟩
    have h1 := tendsto_pi_nhds.1 hL u
    refine (tendsto_iff_of_dist ?_).1 h1
    have h2 : Tendsto (fun n => K * Real.exp (-(γ * (s n + u)))) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n => γ * (s n + u)) atTop atTop := (tendsto_atTop_add_const_right _ u hs).const_mul_atTop hγ
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h3).const_mul K
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h2
    simp only [pose, zero_vadd]
    exact hAB _
  exact Subset.antisymm (key h) (key fun s => by rw [dist_comm]; exact h s)

/-- **A locked collapse whose turn does not close has a torus of limits.** `Ψ` is the path it follows; it may have `m` equal arms. -/
theorem locked_torus {x : ℝ} {m : ℕ} (hm : 0 < m) (h : Locked (x : Turns) P C γ Φ) (hP : 0 < P) (hγ : 0 < γ) (hx : Irrational (x / (2 * Real.pi)))
    (ha : ∀ Ψ : ℝ → F, Turned (x : Turns) P Ψ → Limits Φ = Limits Ψ → Armed m (x : Turns) P Ψ) : Nonempty (Turns × AddCircle P ≃ₜ Limits Φ) := by
  obtain ⟨Ψ, h1, h2⟩ := locked_path h hP hγ
  have e : Limits Φ = Limits Ψ := locked_limits (K := C / (1 - Real.exp (-(γ * P)))) hγ fun s => (h2 s).trans (le_of_eq (by ring))
  rw [e]
  exact limits_torus_arms hm h1 hP (ha Ψ h1 e) hx

/-- **A locked collapse that returns unturned has a circle of limits**, `P` its least period. -/
theorem locked_circle (h : Locked (0 : Turns) P C γ Φ) (hP : 0 < P) (hγ : 0 < γ)
    (hl : ∀ Ψ : ℝ → F, Turned (0 : Turns) P Ψ → Limits Φ = Limits Ψ → ∀ s s' : ℝ, (∀ u, Ψ (s + u) = Ψ (s' + u)) → ∃ k : ℤ, s = s' + k * P) : Nonempty (AddCircle P ≃ₜ Limits Φ) := by
  obtain ⟨Ψ, h1, h2⟩ := locked_path h hP hγ
  have e : Limits Φ = Limits Ψ := locked_limits (K := C / (1 - Real.exp (-(γ * P)))) hγ fun s => (h2 s).trans (le_of_eq (by ring))
  rw [e]
  exact limits_circle_pure hP h1.cont (fun s => by rw [h1.ret, zero_vadd]) (hl Ψ h1 e)

end RH.LightVortex

end

#print axioms RH.LightVortex.locked_path
#print axioms RH.LightVortex.locked_limits
#print axioms RH.LightVortex.locked_torus
#print axioms RH.LightVortex.locked_circle
