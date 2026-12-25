import Vendor.Whole.Dec25.RootIILimit.CausalClause
import Vendor.Whole.Dec25.RootIILimit.CausalCut

/-!
# A finite speed, uniform in the number of points, for the Gowdy lattices with a cut coupling

`IsGowdyCut L T Z ħ κ n V`: `V` is an evolution of `n + 1` points with the rate, the coupling and the shift of the quantised Gowdy wave map, and the coupling
`∑_j min(d(z_j, z_{j+1}), κ)²` in place of `∑_j d(z_j, z_{j+1})²`.

The rate `ħZ(n+1)/2L` of the Laplacians and the coupling `e^{−2τ}/(ħZ)²` both depend on the number of points or on `ħ`; the strength of one bond is their product
`(n+1) e^{−2τ}/(2LħZ)`, so in steps of the lattice the speed grows as `n + 1`, and along the circle it does not depend on `n`.

* `cut_commutator`: at a finite number of points, the norm of the commutator of two smeared fields at two times.
* **`gowdyCut_cone`**: if `ħ Z ħ n ≥ ζ > 0` for all `n`, the cut lattices have the light cones `cutCone κ ζ τ σ = (3κ²/ζ) |e^{−2τ} − e^{−2σ}|`: a finite speed, uniform in `n`,
  for every reference state of norm at most one, every insertion and every evolution. `cutCone_eq`: it is `(3κ²/ζ)(e^{−τ} + e^{−σ})` times the cone of the Gowdy metric.
* So the bound is **not** the Gowdy cone: early, or for a large cut, it is wider, and it is lost as `κ → ∞`. It is an upper bound: how fast the signals really are is not proved. Late it is narrower: `gowdyCut_late`: if `3κ²(e^{−τ} + e^{−σ}) ≤ qζ` the
  commutators vanish in the limit already beyond `q` times the Gowdy cone; with `q = 1` this is the condition of the clause `causal` for those times.
* `gowdyCut_limit`: the same for every limit field of the cut lattices.
* `latticeCausal_free`: independent billiards satisfy `LatticeCausal`, with nothing assumed; `free_not_signal`: they fail `LatticeSignal`, since there no signal travels at all.

The bound holds for any two-point function bounded by `κ²` in place of `min(d, κ)²`: nothing of the table or of the Hecke waves is in the speed.

What this does not give: `LatticeCausal` for the lattices of the tree, whose coupling is not cut. `CausalClause.latticeCausal_of_cut` says what is missing.

Used by name: `cut_speed_site`, `exists_cutFlow`, `freeFlow_isCutFlow` (`CausalCut.lean`), `ball_far` (`CausalLocal.lean`), `gRen_rate`, `gRen_data`, `gRen_eps`, `latU`, `act`, `Apart`.
New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal

variable {L : ℝ} (T : WaveSystem ℕ)

/-! ## 1. Smeared fields at a finite number of points -/

section finite

variable {n : ℕ}

/-- The part of a smeared field at the point `i`. -/
def siteFn (L : ℝ) (A : ℕ → ℕ → Obs) (n v : ℕ) (h : Test L) (i : Fin (n + 1)) : C(Fin (n + 1) → ℍ, ℝ) where
  toFun z := L / (n + 1) * h.1 (i * (L / (n + 1))) * (A n v).1 (z i)
  continuous_toFun := continuous_const.mul ((A n v).1.continuous.comp (continuous_apply i))

theorem smear_eq_sum (A : ℕ → ℕ → Obs) (v : ℕ) (h : Test L) : smear L A n v h = ∑ i, siteFn L A n v h i := by
  ext z
  rw [ContinuousMap.sum_apply]
  rfl

theorem phaseOp_mul (s t : C(Fin (n + 1) → ℍ, ℝ)) : phaseOp s * phaseOp t = phaseOp (s + t) := ContinuousLinearMap.ext fun F => phaseOp_add s t F

theorem phaseOp_zero' : phaseOp (0 : C(Fin (n + 1) → ℍ, ℝ)) = 1 := ContinuousLinearMap.ext fun F => phaseOp_zero F

theorem norm_phaseOp (s : C(Fin (n + 1) → ℍ, ℝ)) : ‖phaseOp s‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
  rw [one_mul]; exact norm_phaseOp_le s x

/-- The commutator of a phase, moved by a unitary, with an operator of norm at most one is at most the sum over the points. -/
theorem commutator_sum_le {ι : Type*} {P Q B : HN (n + 1) →L[ℂ] HN (n + 1)} (hPQ : P * Q = 1) (hQP : Q * P = 1) (nP : ‖P‖ ≤ 1) (nQ : ‖Q‖ ≤ 1) (f : ι → C(Fin (n + 1) → ℍ, ℝ))
    {c : ℝ} (hc : ∀ i, ‖(P * phaseOp (f i) * Q) * B - B * (P * phaseOp (f i) * Q)‖ ≤ c) (s : Finset ι) :
    ‖(P * phaseOp (∑ i ∈ s, f i) * Q) * B - B * (P * phaseOp (∑ i ∈ s, f i) * Q)‖ ≤ s.card * c := by
  classical
  have nX : ∀ a, ‖P * phaseOp a * Q‖ ≤ 1 := fun a => by
    calc _ ≤ ‖P‖ * ‖phaseOp a‖ * ‖Q‖ := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ 1 * 1 * 1 := by gcongr; exact norm_phaseOp a
      _ = 1 := by norm_num
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, phaseOp_zero', mul_one, hPQ, one_mul, mul_one, sub_self]; simp
  | insert i s hi ih =>
    have e : P * phaseOp (∑ i ∈ insert i s, f i) * Q = (P * phaseOp (f i) * Q) * (P * phaseOp (∑ i ∈ s, f i) * Q) := by
      rw [Finset.sum_insert hi, ← phaseOp_mul]
      calc _ = P * phaseOp (f i) * (Q * P) * phaseOp (∑ i ∈ s, f i) * Q := by rw [hQP]; simp only [mul_assoc, one_mul]
        _ = _ := by simp only [mul_assoc]
    rw [e, Finset.card_insert_of_notMem hi]
    set X := P * phaseOp (f i) * Q
    set Y := P * phaseOp (∑ i ∈ s, f i) * Q
    have e2 : X * Y * B - B * (X * Y) = X * (Y * B - B * Y) + (X * B - B * X) * Y := by noncomm_ring
    rw [e2]
    have h1 : ‖X * (Y * B - B * Y)‖ ≤ 1 * (s.card * c) := (norm_mul_le _ _).trans (mul_le_mul (nX _) ih (norm_nonneg _) zero_le_one)
    have h2 : ‖(X * B - B * X) * Y‖ ≤ c * 1 := (norm_mul_le _ _).trans (mul_le_mul (hc i) (nX _) (norm_nonneg _) ((norm_nonneg _).trans (hc i)))
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    push_cast
    ring

variable {κ : ℝ} {r e e' l Λ : ℝ → ℝ} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}

/-- **The speed bound for two smeared fields**, at a finite number of points: if the supports of `h` and `k` are farther apart than `d`, and `p − 1` spacings are at most `d`, then the commutator of
the fields at the times `τ ≥ σ` has norm at most `(n + 1) · 2 (Λ τ − Λ σ)^p / p!`. -/
theorem cut_commutator (hL : 0 < L) (hr : Continuous r) (hr0 : ∀ t, 0 ≤ r t) (hd : ∀ t, HasDerivAt e (e' t) t) (hc : Continuous e') (h0 : ∀ t, 0 ≤ e t)
    (hl : Continuous l) (hV : IsCutFlow T n (cutOp (n + 1) κ) r e l V) (hΛ : ∀ t, HasDerivAt Λ (4 * κ ^ 2 * (r t * e t)) t)
    (A B : ℕ → ℕ → Obs) (v u : ℕ) {h k : Test L} {d : ℝ} (hA : Apart h k d) {p : ℕ} (hp : ∀ q < p, (q : ℝ) * (L / (n + 1)) ≤ d) {σ τ : ℝ} (hτ : σ ≤ τ) :
    ‖(opV n V σ τ * phaseOp (smear L A n v h) * opV n V τ σ) * phaseOp (smear L B n u k) -
      phaseOp (smear L B n u k) * (opV n V σ τ * phaseOp (smear L A n v h) * opV n V τ σ)‖ ≤ (n + 1) * (2 * ((Λ τ - Λ σ) ^ p / p.factorial)) := by
  have hVV : ∀ s t, opV n V s t * opV n V t s = 1 := fun s t => ContinuousLinearMap.ext fun x => by
    have := congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S x) (hV.comp s t s)
    rw [hV.refl] at this
    exact this
  have nV : ∀ s t, ‖opV n V s t‖ ≤ 1 := fun s t => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact ((V s t).norm_map x).le
  have hq : 0 ≤ 2 * ((Λ τ - Λ σ) ^ p / p.factorial) := by
    have hmono : Λ σ ≤ Λ τ := (monotone_of_deriv_nonneg (fun t => (hΛ t).differentiableAt) fun t => by
      rw [(hΛ t).deriv]; exact mul_nonneg (by positivity) (mul_nonneg (hr0 t) (h0 t))) hτ
    have := sub_nonneg.2 hmono
    positivity
  have key := commutator_sum_le (B := phaseOp (smear L B n u k)) (hVV σ τ) (hVV τ σ) (nV _ _) (nV _ _) (siteFn L A n v h) (c := 2 * ((Λ τ - Λ σ) ^ p / p.factorial))
    (fun i => by
      by_cases hi : h.1 (i * (L / (n + 1))) = 0
      · have : siteFn L A n v h i = 0 := by
          ext z
          show L / (n + 1) * h.1 (i * (L / (n + 1))) * (A n v).1 (z i) = 0
          rw [hi]; ring
        rw [this, phaseOp_zero', mul_one, hVV, one_mul, mul_one, sub_self, norm_zero]
        exact hq
      · refine cut_speed_site T n hr hr0 hd hc h0 hl hV hΛ (i := i) (S' := {x | k.1 (x * (L / (n + 1))) ≠ 0}) (fun x y hxy => ?_) (fun x y hxy => ?_) (fun q hq => ?_) hτ
        · show L / (n + 1) * h.1 (i * (L / (n + 1))) * (A n v).1 (x i) = L / (n + 1) * h.1 (i * (L / (n + 1))) * (A n v).1 (y i)
          rw [hxy i rfl]
        · rw [smear_apply, smear_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : k.1 (j * (L / (n + 1))) = 0
          · rw [hj]; ring
          · rw [hxy j hj]
        · refine Set.disjoint_left.2 fun x hx hx' => ?_
          exact absurd (hA _ _ hi hx') (not_lt.2 ((ball_far hL n hx).trans (hp q hq)))) Finset.univ
  rw [← smear_eq_sum, Finset.card_univ, Fintype.card_fin] at key
  exact_mod_cast key

/-- The commutator of two insertions on a vector. -/
theorem act_commutator (hV1 : ∀ τ, V τ τ = 1) (hV2 : ∀ ρ σ τ, V τ σ * V σ ρ = V τ ρ) (A : ℝ → ℕ → ℕ → Obs) (v u : ℕ) (h k : Test L) (τ σ : ℝ) (y : HN (n + 1)) :
    ‖latU n A V (τ, v, h) (latU n A V (σ, u, k) y) - latU n A V (σ, u, k) (latU n A V (τ, v, h) y)‖ ≤
      ‖(opV n V σ τ * phaseOp (smear L (A τ) n v h) * opV n V τ σ) * phaseOp (smear L (A σ) n u k) -
        phaseOp (smear L (A σ) n u k) * (opV n V σ τ * phaseOp (smear L (A τ) n v h) * opV n V τ σ)‖ * ‖y‖ := by
  have c : ∀ a b c x, V a b (V b c x) = V a c x := fun a b c x => congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S x) (hV2 c b a)
  have o : ∀ a x, V a a x = x := fun a x => by rw [hV1]; rfl
  set X := (opV n V σ τ * phaseOp (smear L (A τ) n v h) * opV n V τ σ) * phaseOp (smear L (A σ) n u k) -
        phaseOp (smear L (A σ) n u k) * (opV n V σ τ * phaseOp (smear L (A τ) n v h) * opV n V τ σ)
  have e : latU n A V (τ, v, h) (latU n A V (σ, u, k) y) - latU n A V (σ, u, k) (latU n A V (τ, v, h) y) = V 0 σ (X (V σ 0 y)) := by
    show V 0 τ (phaseOp (smear L (A τ) n v h) (V τ 0 (V 0 σ (phaseOp (smear L (A σ) n u k) (V σ 0 y))))) -
        V 0 σ (phaseOp (smear L (A σ) n u k) (V σ 0 (V 0 τ (phaseOp (smear L (A τ) n v h) (V τ 0 y))))) =
      V 0 σ (V σ τ (phaseOp (smear L (A τ) n v h) (V τ σ (phaseOp (smear L (A σ) n u k) (V σ 0 y)))) -
        phaseOp (smear L (A σ) n u k) (V σ τ (phaseOp (smear L (A τ) n v h) (V τ σ (V σ 0 y)))))
    rw [map_sub, c, c, c, c]
  rw [e, LinearIsometryEquiv.norm_map, ← (V σ 0).norm_map y]
  exact X.le_opNorm _

end finite

/-! ## 2. The numbers -/

/-- A factorial beats the power as soon as the number of steps is three times the strength. -/
theorem pow_div_factorial_le {y : ℝ} (hy : 0 ≤ y) {p : ℕ} (hp : 3 * y ≤ p) : y ^ p / p.factorial ≤ (Real.exp 1 / 3) ^ p := by
  have h1 : (p : ℝ) ^ p / p.factorial ≤ Real.exp p := Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) p
  calc y ^ p / p.factorial ≤ ((p : ℝ) / 3) ^ p / p.factorial := by gcongr; linarith
    _ = (p : ℝ) ^ p / p.factorial * (1 / 3) ^ p := by rw [div_pow, one_div, inv_pow]; ring
    _ ≤ Real.exp p * (1 / 3) ^ p := by gcongr
    _ = _ := by rw [show Real.exp p = Real.exp 1 ^ p by rw [← Real.exp_nat_mul, mul_one], ← mul_pow]; congr 1; ring

/-- The number of steps that fit in the distance `3D`. -/
def steps (L D : ℝ) (n : ℕ) : ℕ := ⌊3 * D * (n + 1) / L⌋₊ + 1

theorem tendsto_bound (hL : 0 < L) {D : ℝ} (hD : 0 ≤ D) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (2 * ((D * (n + 1) / L) ^ steps L D n / (steps L D n).factorial))) atTop (𝓝 0) := by
  rcases hD.eq_or_lt with h0 | h0
  · subst h0
    refine tendsto_const_nhds.congr fun n => ?_
    rw [zero_mul, zero_div, steps, zero_pow (Nat.succ_ne_zero _)]
    simp
  · have h1 : ∀ n : ℕ, 3 * D * (n + 1) / L ≤ steps L D n := fun n => by
      rw [steps]; push_cast; exact (Nat.lt_floor_add_one _).le
    have h2 : Tendsto (steps L D) atTop atTop := by
      refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono h1 ?_)
      have : (fun n : ℕ => 3 * D * ((n : ℝ) + 1) / L) = fun n : ℕ => 3 * D / L * ((n : ℝ) + 1) := funext fun n => by ring
      rw [this]
      exact (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
    have h3 : Real.exp 1 / 3 < 1 := by have := Real.exp_one_lt_d9; linarith
    have h4 := ((tendsto_self_mul_const_pow_of_lt_one (by positivity : 0 ≤ Real.exp 1 / 3) h3).comp h2).const_mul (2 * L / (3 * D))
    rw [mul_zero] at h4
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) h4
    have h5 := pow_div_factorial_le (y := D * (n + 1) / L) (by positivity) (p := steps L D n) (by have := h1 n; calc _ = 3 * D * (n + 1) / L := by ring
                                                                                                  _ ≤ _ := this)
    have h6 : (n : ℝ) + 1 ≤ steps L D n * L / (3 * D) := by
      rw [le_div_iff₀ (by positivity), ← div_le_iff₀ hL]
      calc _ = 3 * D * (n + 1) / L := by ring
        _ ≤ _ := h1 n
    calc _ ≤ (steps L D n * L / (3 * D)) * (2 * (Real.exp 1 / 3) ^ steps L D n) := by gcongr
      _ = _ := by simp only [Function.comp_apply]; ring

/-! ## 3. The light cones of a family of cut lattices -/

section family

variable {κ : ℝ} {r e e' l Λ : ℕ → ℝ → ℝ} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {A : ℝ → ℕ → ℕ → Obs} {Ω : ∀ n, HN (n + 1)}

/-- **Light cones, uniform in the number of points, for a family of cut lattices** whose bonds have, between the times `σ ≤ τ`, the total strength `Λ τ − Λ σ ≤ D τ σ (n + 1)/L`: the cone is `3 D`. -/
theorem cone_of_strength (hL : 0 < L) (hr : ∀ n, Continuous (r n)) (hr0 : ∀ n t, 0 ≤ r n t) (hd : ∀ n t, HasDerivAt (e n) (e' n t) t) (hc : ∀ n, Continuous (e' n))
    (h0 : ∀ n t, 0 ≤ e n t) (hl : ∀ n, Continuous (l n)) (hV : ∀ n, IsCutFlow T n (cutOp (n + 1) κ) (r n) (e n) (l n) (V n))
    (hΛ : ∀ n t, HasDerivAt (Λ n) (4 * κ ^ 2 * (r n t * e n t)) t) {D : ℝ → ℝ → ℝ} (hD0 : ∀ τ σ, 0 ≤ D τ σ) (hDs : ∀ τ σ, D τ σ = D σ τ)
    (hD : ∀ n τ σ, σ ≤ τ → Λ n τ - Λ n σ ≤ D τ σ * (n + 1) / L) (hΩ : ∀ n, ‖Ω n‖ ≤ 1) : LatticeCausalCone L A V Ω fun τ σ => 3 * D τ σ := by
  have hmono : ∀ n, Monotone (Λ n) := fun n => monotone_of_deriv_nonneg (fun t => (hΛ n t).differentiableAt) fun t => by
    rw [(hΛ n t).deriv]; exact mul_nonneg (by positivity) (mul_nonneg (hr0 n t) (h0 n t))
  -- the bound for the times in one order
  have key : ∀ (v u : ℕ) (h k : Test L) (τ σ : ℝ), σ ≤ τ → Apart h k (3 * D τ σ) → ∀ (n : ℕ) (y : HN (n + 1)),
      ‖latU n A (V n) (τ, v, h) (latU n A (V n) (σ, u, k) y) - latU n A (V n) (σ, u, k) (latU n A (V n) (τ, v, h) y)‖ ≤
        ((n : ℝ) + 1) * (2 * ((D τ σ * (n + 1) / L) ^ steps L (D τ σ) n / (steps L (D τ σ) n).factorial)) * ‖y‖ := fun v u h k τ σ hτ hA n y => by
    refine (act_commutator (hV n).refl (hV n).comp A v u h k τ σ y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    refine (cut_commutator T hL (hr n) (hr0 n) (hd n) (hc n) (h0 n) (hl n) (hV n) (hΛ n) (A τ) (A σ) v u hA (p := steps L (D τ σ) n) (fun q hq => ?_) hτ).trans ?_
    · have h1 : (q : ℝ) ≤ 3 * D τ σ * (n + 1) / L := by
        have h2 : q ≤ ⌊3 * D τ σ * (n + 1) / L⌋₊ := Nat.lt_succ_iff.1 hq
        exact (Nat.le_floor_iff (by have := hD0 τ σ; positivity)).1 h2
      calc (q : ℝ) * (L / (n + 1)) ≤ 3 * D τ σ * (n + 1) / L * (L / (n + 1)) := by gcongr
        _ = _ := by field_simp
    · have h1 := hD n τ σ hτ
      have h2 := sub_nonneg.2 (hmono n hτ)
      gcongr
  have main : ∀ (v u : ℕ) (h k : Test L) (τ σ : ℝ), σ ≤ τ → Apart h k (3 * D τ σ) → ∀ w w' : List (Insertion L),
      Tendsto (fun n => ⟪act n A (V n) (Ω n) w, act n A (V n) (Ω n) ((τ, v, h) :: (σ, u, k) :: w') -
        act n A (V n) (Ω n) ((σ, u, k) :: (τ, v, h) :: w')⟫_ℂ) atTop (𝓝 0) := fun v u h k τ σ hτ hA w w' => by
    refine squeeze_zero_norm (fun n => ?_) (tendsto_bound hL (hD0 τ σ))
    have h1 := key v u h k τ σ hτ hA n (act n A (V n) (Ω n) w')
    have h2 : 0 ≤ ((n : ℝ) + 1) * (2 * ((D τ σ * (n + 1) / L) ^ steps L (D τ σ) n / (steps L (D τ σ) n).factorial)) := by have := hD0 τ σ; positivity
    rw [norm_act] at h1
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_act]
    calc _ ≤ 1 * (((n : ℝ) + 1) * (2 * ((D τ σ * (n + 1) / L) ^ steps L (D τ σ) n / (steps L (D τ σ) n).factorial)) * 1) := by
          refine mul_le_mul (hΩ n) (h1.trans (mul_le_mul_of_nonneg_left (hΩ n) h2)) (norm_nonneg _) zero_le_one
      _ = _ := by ring
  intro v u h k τ σ hA w w'
  rcases le_total σ τ with hτ | hτ
  · exact main v u h k τ σ hτ hA w w'
  · have hA' : Apart k h (3 * D σ τ) := fun x y h1 h2 => by rw [hDs, circDist_comm]; exact hA y x h2 h1
    have h1 := (main u v k h σ τ hτ hA' w w').neg
    rw [neg_zero] at h1
    refine h1.congr fun n => ?_
    rw [← inner_neg_right, neg_sub]

/-- **Independent billiards satisfy `LatticeCausal`**, at any rates and from any reference state, with nothing assumed. No bond joins the points, so all fields with separated supports commute at all times. -/
theorem free_cone (hL : 0 < L) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n) (hΩ : ∀ n, ‖Ω n‖ ≤ 1) :
    LatticeCausalCone L A (fun n τ σ => freeFlow T n (ρ n) (τ - σ)) Ω fun _ _ => 0 := by
  have h := cone_of_strength (A := A) T hL (κ := 0) (r := fun n _ => ρ n) (e := fun _ _ => 0) (e' := fun _ _ => 0) (Λ := fun _ _ => 0) (D := fun _ _ => 0) (Ω := Ω)
    (fun n => continuous_const) (fun n _ => hρ n) (fun _ t => hasDerivAt_const t 0) (fun _ => continuous_const) (fun _ _ => le_rfl) (fun _ => continuous_const)
    (fun n => freeFlow_isCutFlow T n (ρ n) fun _ => 0) (fun n t => (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring)) (fun _ _ => le_rfl) (fun _ _ => rfl) (fun n _ _ _ => by simp) hΩ
  simpa using h

theorem latticeCausal_free (hL : 0 < L) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n) (hΩ : ∀ n, ‖Ω n‖ ≤ 1) :
    LatticeCausal L A (fun n τ σ => freeFlow T n (ρ n) (τ - σ)) Ω :=
  (free_cone T hL ρ hρ hΩ).mono fun _ _ => abs_nonneg _

/-- **They carry no signal**: `LatticeSignal` fails for them. -/
theorem free_not_signal (hL : 0 < L) (ρ : ℕ → ℝ) (hρ : ∀ n, 0 ≤ ρ n) (hΩ : ∀ n, ‖Ω n‖ ≤ 1) :
    ¬ LatticeSignal L A (fun n τ σ => freeFlow T n (ρ n) (τ - σ)) Ω := fun H => by
  obtain ⟨v, u, h, k, τ, σ, hA, w, w', γ, hγ, h1⟩ := H (1 / 2) (by norm_num) (by norm_num)
  have h2 := (free_cone (A := A) T hL ρ hρ hΩ v u h k τ σ (hA.mono (mul_nonneg (by norm_num) (abs_nonneg _))) w w').norm
  rw [norm_zero] at h2
  exact absurd (ge_of_tendsto h2 h1) (not_le.2 hγ)

end family

/-! ## 4. The couplings of the Gowdy metric -/

variable (L) in
/-- **The quantised Gowdy lattice with the coupling cut at the distance `κ`**: the rate, the coupling `e^{−2τ}/(ħZ)²` and the shift are those of the tree's `IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n`. -/
def IsGowdyCut (Z : ℝ → ℕ → ℝ) (ħ κ : ℝ) (n : ℕ) (V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) : Prop :=
  IsCutFlow T n (cutOp (n + 1) κ) (rate L (gRen Z ħ) (cCl ħ) n) (eps (gRen Z ħ) n) (fun τ => lamN T (n + 1) 0 (eps (gRen Z ħ) n τ)) V

section gowdy

variable {Z : ℝ → ℕ → ℝ} {ħ κ ζ : ℝ}

theorem continuous_shift (n : ℕ) (hn : 0 < ħ * Z ħ n) (hL : 0 < L) : Continuous fun τ => lamN T (n + 1) 0 (eps (gRen Z ħ) n τ) :=
  (lamN_continuousOn T (n + 1) 0).comp_continuous (continuous_iff_continuousAt.2 fun τ => ((gRen_data n hn hL).1 τ).continuousAt) fun τ => eps_nonneg _ n τ

/-- They have an evolution. -/
theorem exists_gowdyCut (n : ℕ) (hn : 0 < ħ * Z ħ n) (hL : 0 < L) (κ : ℝ) : ∃ V, IsGowdyCut L T Z ħ κ n V :=
  exists_cutFlow T n κ Finset.univ (gRen_data n hn hL).1 (gRen_data n hn hL).2.1 (fun t => eps_nonneg _ n t) (gRen_data n hn hL).2.2 (continuous_shift T n hn hL)

/-- The cone of the speed bound. -/
def cutCone (κ ζ τ σ : ℝ) : ℝ := 3 * (κ ^ 2 / ζ * |Real.exp (-2 * τ) - Real.exp (-2 * σ)|)

/-- **It is `(3κ²/ζ)(e^{−τ} + e^{−σ})` times the cone of the Gowdy metric.** -/
theorem cutCone_eq (κ ζ τ σ : ℝ) : cutCone κ ζ τ σ = 3 * κ ^ 2 / ζ * (Real.exp (-τ) + Real.exp (-σ)) * GowdyField.cone τ σ := by
  have h : Real.exp (-2 * τ) - Real.exp (-2 * σ) = (Real.exp (-τ) + Real.exp (-σ)) * (Real.exp (-τ) - Real.exp (-σ)) := by
    rw [show -2 * τ = -τ + -τ by ring, show -2 * σ = -σ + -σ by ring, Real.exp_add, Real.exp_add]; ring
  rw [cutCone, h, abs_mul, abs_of_pos (by positivity), GowdyField.cone]
  ring

variable {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {A : ℝ → ℕ → ℕ → Obs} {Ω : ∀ n, HN (n + 1)}

/-- **A finite speed uniform in the number of points for the cut Gowdy lattices.** -/
theorem gowdyCut_cone (hL : 0 < L) (hζ : 0 < ζ) (hZ : ∀ n, ζ ≤ ħ * Z ħ n) (hV : ∀ n, IsGowdyCut L T Z ħ κ n (V n)) (hΩ : ∀ n, ‖Ω n‖ ≤ 1) :
    LatticeCausalCone L A V Ω (cutCone κ ζ) := by
  have hn : ∀ n, 0 < ħ * Z ħ n := fun n => hζ.trans_le (hZ n)
  refine cone_of_strength T hL (κ := κ) (Λ := fun n t => -(κ ^ 2 * ((n : ℝ) + 1) / (L * (ħ * Z ħ n))) * Real.exp (-2 * t))
    (D := fun τ σ => κ ^ 2 / ζ * |Real.exp (-2 * τ) - Real.exp (-2 * σ)|)
    (fun n => (gRen_data n (hn n) hL).2.2) (fun n t => ?_) (fun n => (gRen_data n (hn n) hL).1) (fun n => (gRen_data n (hn n) hL).2.1) (fun n t => eps_nonneg _ n t)
    (fun n => continuous_shift T n (hn n) hL) hV (fun n t => ?_) (fun τ σ => by positivity) (fun τ σ => by rw [abs_sub_comm]) (fun n τ σ h => ?_) hΩ
  · rw [gRen_rate n (hn n) hL]
    have := hn n
    positivity
  · have h1 := (((hasDerivAt_id t).const_mul (-2)).exp).const_mul (-(κ ^ 2 * ((n : ℝ) + 1) / (L * (ħ * Z ħ n))))
    refine h1.congr_deriv ?_
    rw [gRen_rate n (hn n) hL, gRen_eps n (hn n).le]
    have := (hn n).ne'
    generalize ħ * Z ħ n = y at *
    simp only [id]
    field_simp
    ring
  · have h1 : Real.exp (-2 * τ) ≤ Real.exp (-2 * σ) := Real.exp_le_exp.2 (by linarith)
    rw [abs_of_nonpos (sub_nonpos.2 h1)]
    have h2 : κ ^ 2 / (ħ * Z ħ n) ≤ κ ^ 2 / ζ := div_le_div_of_nonneg_left (sq_nonneg κ) hζ (hZ n)
    have h3 := sub_nonneg.2 h1
    have := (hn n).ne'
    calc _ = κ ^ 2 / (ħ * Z ħ n) * (Real.exp (-2 * σ) - Real.exp (-2 * τ)) * (n + 1) / L := by
          generalize ħ * Z ħ n = y at *
          field_simp
          ring
      _ ≤ κ ^ 2 / ζ * (Real.exp (-2 * σ) - Real.exp (-2 * τ)) * (n + 1) / L := by gcongr
      _ = _ := by ring

/-- **At late times the cut lattices are slower than light**: when `3κ²(e^{−τ} + e^{−σ}) ≤ qζ` the matrix elements of the commutators tend to `0` for supports farther apart than `q` times the light
cone of the Gowdy metric. For `q = 1` it is the condition of `LatticeCausal` at the times `τ`, `σ`. -/
theorem gowdyCut_late (hL : 0 < L) (hζ : 0 < ζ) (hZ : ∀ n, ζ ≤ ħ * Z ħ n) (hV : ∀ n, IsGowdyCut L T Z ħ κ n (V n)) (hΩ : ∀ n, ‖Ω n‖ ≤ 1) {q τ σ : ℝ}
    (hq : 3 * κ ^ 2 * (Real.exp (-τ) + Real.exp (-σ)) ≤ q * ζ) (v u : ℕ) (h k : Test L) (hA : Apart h k (q * GowdyField.cone τ σ)) (w w' : List (Insertion L)) :
    Tendsto (fun n => ⟪act n A (V n) (Ω n) w, act n A (V n) (Ω n) ((τ, v, h) :: (σ, u, k) :: w') -
      act n A (V n) (Ω n) ((σ, u, k) :: (τ, v, h) :: w')⟫_ℂ) atTop (𝓝 0) := by
  refine gowdyCut_cone T hL hζ hZ hV hΩ v u h k τ σ (hA.mono ?_) w w'
  rw [cutCone_eq]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [div_mul_eq_mul_div, div_le_iff₀ hζ]
  exact hq

/-- **The same for every limit field of the cut lattices**: a finite speed, and at late times the clause `causal` of the Gowdy metric. -/
theorem gowdyCut_limit (hL : 0 < L) (hζ : 0 < ζ) (hZ : ∀ n, ζ ≤ ħ * Z ħ n) (hV : ∀ n, IsGowdyCut L T Z ħ κ n (V n)) {Q : GowdyField L} {p : ℕ → ℕ}
    (hQ : Q.IsLimit T (gRen Z ħ) A V p) (hp : Tendsto p atTop atTop) (hc : Dense (Submodule.span ℂ (range Q.state) : Set (Q.H 0))) (v u : ℕ) (h k : Test L) (τ σ : ℝ) :
    (Apart h k (cutCone κ ζ τ σ) → Commute (Q.W τ v h) (Q.W σ u k)) ∧
      (3 * κ ^ 2 * (Real.exp (-τ) + Real.exp (-σ)) ≤ ζ → Apart h k (GowdyField.cone τ σ) → Commute (Q.W τ v h) (Q.W σ u k)) := by
  have hΩ : ∀ n, ‖vac0 T (gRen Z ħ) n ()‖ ≤ 1 := fun n => (norm_vac _ _ _).le
  refine ⟨commute_of_latticeCausal hQ hc hp (gowdyCut_cone T hL hζ hZ hV hΩ) v u h k τ σ, fun hq hA => (commute_iff hQ hc v u h k τ σ).2 fun w w' => ?_⟩
  exact (gowdyCut_late T hL hζ hZ hV hΩ (q := 1) (by rwa [one_mul]) v u h k (by rwa [one_mul]) w w').comp hp

end gowdy

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.cut_commutator
#print axioms RH.GravityLaw.RootIILimit.cone_of_strength
#print axioms RH.GravityLaw.RootIILimit.latticeCausal_free
#print axioms RH.GravityLaw.RootIILimit.free_not_signal
#print axioms RH.GravityLaw.RootIILimit.exists_gowdyCut
#print axioms RH.GravityLaw.RootIILimit.gowdyCut_cone
#print axioms RH.GravityLaw.RootIILimit.gowdyCut_late
#print axioms RH.GravityLaw.RootIILimit.gowdyCut_limit
