import Vendor.Whole.Dec25.RootIILimit.BilliardForm
import Vendor.Whole.Dec25.RootIILimit.NoUniform
import Vendor.Whole.Dec25.RootIILimit.TimesSmooth

/-!
# The uniform decoupling into independent billiards, for a renormalisation that grows with the number of points

* **`decouple_rate`**: for insertions with `Slope C` uniformly in `n` and `ħ Z ħ n ≥ z > 0`, every state made by insertions, at the time `τ + s`, is within
  `√(C_w R_n) e^{−τ}` of the free evolution during `s` of what it is at the time `τ`, `R_n = (n+1)^{5/2}/(ħ Z ħ n)`, for all `τ, s ≥ 0`. `C_w` does not depend on `n`.
* **`uniformStateDecoupling_of_growth`, `uniformDecoupling_of_growth`**: so if `(n+1)^{5/2} ≤ K ħ Z ħ n` the field `billiards` of `CoreInputs'` holds, with
  `T0(η) = ½ log (C_w K/η² + 1)`.
* `zGrow ħ n = 1 + ħ (n + 1)³`: such a factor, allowed by `Renormalised'` (it tends to `1` as `ħ → 0` at each `n`), not by `Renormalised`. **`exists_uniformDecoupling`**: observables
  that distinguish the points of the table, this factor, the lattice evolutions, and `UniformDecoupling` for every `ħ > 0`, with nothing assumed.
* **`growth_of_wave_uniform`**: what `NoUniform.no_uniform_time` says without its hypothesis that `ħ Z` is bounded: for the products of waves of `WaveExcess` a time of
  decoupling that serves for all numbers of points forces `ħ Z ħ n ≥ c (n + 1)²`. So that theorem and this module do not contradict each other. `no_uniform_time` is about
  the norm of states, the products of Hecke waves, that are not among the states of `UniformDecoupling` (products of insertions on the lowest state), so it refutes neither
  `UniformDecoupling` nor `UniformStateDecoupling` for any `Z`.

**Not trivial, but not the physics either.** The factor makes the coupling of neighbours so small that hardly anything couples. `BilliardSpeed.lean` proves that with such a factor no
limit of the lattices carries a signal, so the clauses `billiards` and `signal` are not both obtained this way.

Used by name: `flow_decouples_form`, `decK_le`, `uniformDecoupling_of_states` (`Decouple.lean`), `decoupling_lower`, `WaveExcess` (`NoUniform.lean`), `act_form`, `flow_form`
(`BilliardForm.lean`), `exists_separating_slope` (`TimesSmooth.lean`), `Renormalised'.exists_flow` (`Statement.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal Real

variable {L : ℝ} (T : WaveSystem ℕ)

section rate

variable {Z : ℝ → ℕ → ℝ} {ħ z : ℝ} (hz : 0 < z) (hL : 0 < L) (hn : ∀ n, z ≤ ħ * Z ħ n) {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
  (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n)) {A : ℝ → ℕ → ℕ → Obs} (hA : ∀ τ v, ∃ C, ∀ n, Slope C (A τ n v))
include hz hL hn hV hA

/-- **The rate of the decoupling, with its dependence on the number of points.** -/
theorem decouple_rate (w : List (Insertion L)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (τ s : ℝ), 0 ≤ τ → 0 ≤ s →
    ‖V n (τ + s) 0 (latState T L (gRen Z ħ) n A (V n) w) - freeFlow T n (freeRate L Z ħ n) s (V n τ 0 (latState T L (gRen Z ħ) n A (V n) w))‖ ^ 2 ≤
      C * (((n : ℝ) + 1) ^ 2 * √((n : ℝ) + 1) / (ħ * Z ħ n)) * Real.exp (-2 * τ) := by
  obtain ⟨C, hC0, hC⟩ := act_form T hz hL (S := univ) (fun n _ => hn n) hV hA w
  have p0 := formK_pos z 0 0
  have hev := T.ev_pos 0
  set E := formK z 0 0 * C with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨(16 * √E + T.ev 0 / π ^ 2) / (2 * L), by positivity, fun n τ s hτ hs => ?_⟩
  have hn0 := hz.trans_le (hn n)
  have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨q, h1, h2⟩ := hC n (mem_univ n)
  have h1 : embN (n + 1) q = latState T L (gRen Z ħ) n A (V n) w := by rw [h1, latState_eq_act]; rfl
  obtain ⟨q', h3, h4⟩ := flow_form T hz hL (hn n) (hV n) 0 τ q
  rw [h1] at h3
  have n1 : ‖embN (n + 1) q'‖ = 1 := by rw [h3, LinearIsometryEquiv.norm_map, norm_latState]
  have h5 : ‖q'‖ ^ 2 ≤ E * ((n : ℝ) + 1) := by
    calc _ ≤ formK z 0 0 * (C * ((n : ℝ) + 1)) := h4.trans (mul_le_mul (formK_le z hτ) h2 (sq_nonneg _) p0.le)
      _ = _ := by rw [hE]; ring
  have h6 := flow_decouples_form T n hn0 hL (hV n) q' τ hs
  have hc : V n (τ + s) τ (V n τ 0 (latState T L (gRen Z ħ) n A (V n) w)) = V n (τ + s) 0 (latState T L (gRen Z ħ) n A (V n) w) :=
    congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S _) ((hV n).comp 0 τ (τ + s))
  rw [h3, hc] at h6
  refine h6.trans (mul_le_mul_of_nonneg_right ((decK_le T n hL hn0 le_rfl 0 n1 h5).trans ?_) (Real.exp_pos _).le)
  have h7 : 1 ≤ √((n : ℝ) + 1) := Real.one_le_sqrt.2 hN
  have h8 : 0 ≤ T.ev 0 / π ^ 2 := by positivity
  rw [Real.sqrt_mul hE0]
  calc _ ≤ ((n : ℝ) + 1) ^ 2 * (16 * (√E * √((n : ℝ) + 1)) + T.ev 0 / π ^ 2 * √((n : ℝ) + 1)) / (2 * L * (ħ * Z ħ n)) := by
        gcongr
        exact le_mul_of_one_le_right h8 h7
    _ = _ := by field_simp

/-- **Uniform decoupling of the states made by insertions**, with the time written out. -/
theorem decouple_time {K : ℝ} (hK : 0 ≤ K) (hG : ∀ n : ℕ, ((n : ℝ) + 1) ^ 2 * √((n : ℝ) + 1) ≤ K * (ħ * Z ħ n)) (w : List (Insertion L)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η → ∀ τ s : ℝ, Real.log (C * K / η ^ 2 + 1) / 2 ≤ τ → 0 ≤ s → ∀ n,
      ‖V n (τ + s) 0 (latState T L (gRen Z ħ) n A (V n) w) - freeFlow T n (freeRate L Z ħ n) s (V n τ 0 (latState T L (gRen Z ħ) n A (V n) w))‖ ≤ η := by
  obtain ⟨C, hC0, hC⟩ := decouple_rate T hz hL hn hV hA w
  refine ⟨C, hC0, fun η hη τ s hτ hs n => ?_⟩
  have hn0 := hz.trans_le (hn n)
  have p1 : 0 ≤ C * K / η ^ 2 := by positivity
  have h1 : 0 ≤ Real.log (C * K / η ^ 2 + 1) := Real.log_nonneg (by linarith)
  refine le_of_sq_le_sq ((hC n τ s (by linarith) hs).trans ?_) hη.le
  have h2 : ((n : ℝ) + 1) ^ 2 * √((n : ℝ) + 1) / (ħ * Z ħ n) ≤ K := (div_le_iff₀ hn0).2 (hG n)
  have h3 : Real.exp (-2 * τ) ≤ (C * K / η ^ 2 + 1)⁻¹ := by
    rw [← Real.exp_log (show 0 < C * K / η ^ 2 + 1 by linarith), ← Real.exp_neg, Real.exp_le_exp]
    linarith
  calc _ ≤ C * K * (C * K / η ^ 2 + 1)⁻¹ := by gcongr
    _ ≤ η ^ 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
        have : η ^ 2 * (C * K / η ^ 2 + 1) = C * K + η ^ 2 := by field_simp
        rw [this]
        linarith [sq_nonneg η]

theorem uniformStateDecoupling_of_growth {K : ℝ} (hK : 0 ≤ K) (hG : ∀ n : ℕ, ((n : ℝ) + 1) ^ 2 * √((n : ℝ) + 1) ≤ K * (ħ * Z ħ n)) :
    UniformStateDecoupling T L (gRen Z ħ) A V (freeRate L Z ħ) := fun w η hη => by
  obtain ⟨C, -, hC⟩ := decouple_time T hz hL hn hV hA hK hG w
  exact ⟨_, fun τ s hτ hs => Eventually.of_forall fun n => hC η hη τ s hτ hs n⟩

/-- **The field `billiards` of `CoreInputs'`**, when `ħ Z ħ n` grows at least like `(n + 1)^{5/2}`. -/
theorem uniformDecoupling_of_growth {K : ℝ} (hK : 0 ≤ K) (hG : ∀ n : ℕ, ((n : ℝ) + 1) ^ 2 * √((n : ℝ) + 1) ≤ K * (ħ * Z ħ n)) :
    UniformDecoupling T L (gRen Z ħ) A V (freeRate L Z ħ) :=
  uniformDecoupling_of_states (laws_of_flow hV) (uniformStateDecoupling_of_growth T hz hL hn hV hA hK hG)

end rate

/-! ## 2. Such a renormalisation is admissible -/

/-- A factor of the coupling that grows with the number of points at every `ħ > 0`, and tends to `1` as `ħ → 0` at every number of points. -/
def zGrow (ħ : ℝ) (n : ℕ) : ℝ := 1 + ħ * ((n : ℝ) + 1) ^ 3

theorem zGrow_renormalised' (f : ℕ → Obs) : Renormalised' zGrow (fun _ _ => f) f where
  Z_pos ħ hħ n := by unfold zGrow; positivity
  Z_classical n := by
    have h : Continuous fun ħ : ℝ => 1 + ħ * ((n : ℝ) + 1) ^ 3 := by fun_prop
    have h1 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [zGrow] using h1
  A_classical := (renormalised_one f).weaken.A_classical

theorem zGrow_growth {ħ : ℝ} (hħ : 0 < ħ) (n : ℕ) : ((n : ℝ) + 1) ^ 2 * √((n : ℝ) + 1) ≤ 1 / ħ ^ 2 * (ħ * zGrow ħ n) := by
  have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : √((n : ℝ) + 1) ≤ (n : ℝ) + 1 := Real.sqrt_le_self_iff.2 (Or.inr hN)
  have e : 1 / ħ ^ 2 * (ħ * zGrow ħ n) = 1 / ħ + ((n : ℝ) + 1) ^ 3 := by unfold zGrow; field_simp
  rw [e]
  have h2 : ((n : ℝ) + 1) ^ 2 * √((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) := by gcongr
  have h3 : 0 < 1 / ħ := by positivity
  nlinarith

/-- **`UniformDecoupling` can be met with an admissible renormalisation**, with nothing assumed. -/
theorem exists_uniformDecoupling (hL : 0 < L) : ∃ (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)), Separating f ∧
    Renormalised' zGrow (fun _ _ => f) f ∧ (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen zGrow ħ) (cCl ħ) n (V ħ n)) ∧
      ∀ ħ, 0 < ħ → UniformDecoupling T L (gRen zGrow ħ) (fun _ _ => f) (V ħ) (freeRate L zGrow ħ) := by
  obtain ⟨f, hf, hs⟩ := exists_separating_slope
  have hR := zGrow_renormalised' f
  obtain ⟨V, hV⟩ := hR.exists_flow T hL
  refine ⟨f, V, hf, hR, hV, fun ħ hħ => ?_⟩
  refine uniformDecoupling_of_growth T (z := ħ) hħ hL (fun n => ?_) (hV ħ hħ) (fun _ v => (hs v).imp fun _ h _ => h) (K := 1 / ħ ^ 2) (by positivity) (zGrow_growth hħ)
  have : 0 ≤ ħ * ((n : ℝ) + 1) ^ 3 := by positivity
  exact le_mul_of_one_le_right hħ.le (by unfold zGrow; linarith)

/-! ## 3. What a uniform time forces on the waves -/

/-- **A time of decoupling that serves for all numbers of points, for the products of waves of `WaveExcess`, forces the coupling factor to grow like the square of the number of
points.** `no_uniform_time` is the case of a bounded factor. -/
theorem growth_of_wave_uniform (hL : 0 < L) {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hn : ∀ n, 0 < ħ * Z ħ n) {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n)) {γ M : ℝ} (hγ : 0 < γ) (hM : 0 < M) {J J₀ : ∀ n, Fin (n + 1) → ℕ} (E : WaveExcess T γ M J J₀) {η : ℝ}
    (hη : 0 < η) (hη' : η ≤ γ / (2 * M)) {T0 : ℝ} (H : ∀ᶠ n in atTop, ∀ s : ℝ, 0 ≤ s →
      ‖V n (T0 + s) T0 (T.waveBasis (n + 1) (J n)) - freeFlow T n (freeRate L Z ħ n) s (T.waveBasis (n + 1) (J n))‖ ≤ η) :
    ∀ᶠ n : ℕ in atTop, γ * Real.exp (-2 * T0) / (8 * L * η) * ((n : ℝ) + 1) ^ 2 ≤ ħ * Z ħ n := by
  filter_upwards [H, E.excess, E.size] with n a b c
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hp := hn n
  have k1 : 2 * (‖coupVec T n (J n)‖ * η) ≤ coupMean T n (J n) - coupMean T n (J₀ n) := by
    refine le_trans ?_ b
    have : ‖coupVec T n (J n)‖ * η ≤ M * ((n : ℝ) + 1) * (γ / (2 * M)) := mul_le_mul c hη' hη.le (by positivity)
    have e : M * ((n : ℝ) + 1) * (γ / (2 * M)) = γ * ((n : ℝ) + 1) / 2 := by field_simp
    linarith
  have k2 := decoupling_lower T n hp hL (hV n) (E.lowest n) k1 a
  have k3 : ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) * (γ * ((n : ℝ) + 1)) / (4 * (ħ * Z ħ n) ^ 2) * Real.exp (-2 * T0) ≤ η := by
    refine le_trans ?_ k2
    unfold freeRate
    gcongr
  have e1 : ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) * (γ * ((n : ℝ) + 1)) / (4 * (ħ * Z ħ n) ^ 2) * Real.exp (-2 * T0) =
      γ * Real.exp (-2 * T0) * ((n : ℝ) + 1) ^ 2 / (8 * L) / (ħ * Z ħ n) := by
    generalize ħ * Z ħ n = x at *
    field_simp
    ring
  rw [e1, div_le_iff₀ hp] at k3
  calc _ = γ * Real.exp (-2 * T0) * ((n : ℝ) + 1) ^ 2 / (8 * L) / η := by field_simp
    _ ≤ _ := by rw [div_le_iff₀ hη]; linarith

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.decouple_rate
#print axioms RH.GravityLaw.RootIILimit.decouple_time
#print axioms RH.GravityLaw.RootIILimit.uniformDecoupling_of_growth
#print axioms RH.GravityLaw.RootIILimit.zGrow_renormalised'
#print axioms RH.GravityLaw.RootIILimit.exists_uniformDecoupling
#print axioms RH.GravityLaw.RootIILimit.growth_of_wave_uniform
