import Vendor.Whole.Jan02.ColourPoint.Colour
import Vendor.Whole.Jan02.ColourPoint.Light

/-!
# The levels of colour at one point, and how they scale with the coupling

* **`exists_levels`**: at every `g > 0` the states of `SU(2)` at one point have a basis of levels `λ₀ ≤ λ₁ ≤ … → ∞` (`Spectral`, the tree's).
* **`level_pos`**: `λ₀ > 0`.
* `carry`: a map of the test functions that keeps the norm and multiplies the energy by `μ` is a unitary of the states that carries levels to levels, times `μ`.
* **`level_scaling`**: `λ_n(g) = g^(2/3) λ_n(1)`, exactly: stretching the field by `g^(−2/3)` turns one coupling into another.
* **`first_gap`**: there is a next level: some `n` with `λ₀ < λ_n`, and the distance goes as `g^(2/3)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ColourPoint

open MeasureTheory Filter Topology Complex Set RH.GravityLaw.ManyPoints
open scoped InnerProductSpace ContDiff ComplexConjugate

variable {ι κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype κ']

/-! ## 1. Carrying levels -/

section general

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A relation of inner products holds everywhere if it holds on a dense set. -/
theorem inner_dense {α : Type*} {e : α → Q} (hd : DenseRange e) (A : Q →L[ℂ] H) (w : Q) (z : H) (c : ℂ)
    (h : ∀ a, ⟪e a, w⟫_ℂ = c * ⟪A (e a), z⟫_ℂ) (v : Q) : ⟪v, w⟫_ℂ = c * ⟪A v, z⟫_ℂ :=
  hd.induction_on (p := fun v => ⟪v, w⟫_ℂ = c * ⟪A v, z⟫_ℂ) v (isClosed_eq (by fun_prop) (by fun_prop)) h

theorem norm_eig [CompleteSpace Q] [CompleteSpace H] {j : FormEmb Q H} (S : Spectral j (1 : Q →L[ℂ] Q)) (n : ℕ) : ‖S.φ n‖ ^ 2 = 1 + S.lam n := by
  have h1 := S.inner_φ n n
  rw [if_pos rfl, ContinuousLinearMap.one_apply] at h1
  have h3 : (⟪S.φ n, S.φ n⟫_ℂ).re = ‖S.φ n‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [← h3, h1]; simp

end general

section carry

variable {W : Pot ι κ} {W' : Pot ι κ'} (τ : Test ι →ₗ[ℂ] Test ι) {μ : ℝ}

/-- A map of test functions, on the states. -/
def onSt : St ι →L[ℂ] St ι := (toSt ∘ₗ τ).extendOfNorm toSt

/-- A map of test functions, on the states of finite energy. -/
def onDom (W : Pot ι κ) (W' : Pot ι κ') : Dom W →L[ℂ] Dom W' := (ofTest W' ∘ₗ τ).extendOfNorm (ofTest W)

variable (h1 : ∀ f, ‖toSt (τ f)‖ = ‖toSt f‖) (h2 : ∀ f, energy W' (ofTest W' (τ f)) = μ * energy W (ofTest W f))

include h1 in
theorem onSt_toSt (f : Test ι) : onSt τ (toSt f) = toSt (τ f) :=
  LinearMap.extendOfNorm_eq dense_toSt ⟨1, fun f => by rw [one_mul]; exact (h1 f).le⟩ f

include h1 h2 in
theorem onDom_ofTest (hμ : 0 ≤ μ) (f : Test ι) : onDom τ W W' (ofTest W f) = ofTest W' (τ f) := by
  refine LinearMap.extendOfNorm_eq (dense_ofTest W) ⟨1 + μ, fun f => ?_⟩ f
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have a := norm_eq_energy W' (ofTest W' (τ f))
  have b := norm_eq_energy W (ofTest W f)
  have c : ‖(form W').emb (ofTest W' (τ f))‖ = ‖(form W).emb (ofTest W f)‖ := h1 f
  have d := energy_nonneg W (ofTest W f)
  show ‖ofTest W' (τ f)‖ ^ 2 ≤ _
  rw [a, c, h2, mul_pow, b]
  nlinarith [sq_nonneg ‖(form W).emb (ofTest W f)‖, mul_nonneg hμ d, mul_nonneg hμ (sq_nonneg ‖(form W).emb (ofTest W f)‖),
    mul_nonneg (mul_nonneg hμ hμ) (sq_nonneg ‖(form W).emb (ofTest W f)‖), mul_nonneg (mul_nonneg hμ hμ) d]

include h1 in
theorem onSt_norm (x : St ι) : ‖onSt τ x‖ = ‖x‖ := by
  refine (dense_toSt (ι := ι)).induction_on (p := fun x => ‖onSt τ x‖ = ‖x‖) x (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
  rw [onSt_toSt τ h1, h1]

include h1 h2 in
theorem onDom_emb (hμ : 0 ≤ μ) (u : Dom W) : (form W').emb (onDom τ W W' u) = onSt τ ((form W).emb u) := by
  refine (dense_ofTest W).induction_on (p := fun u => (form W').emb (onDom τ W W' u) = onSt τ ((form W).emb u)) u
    (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
  rw [onDom_ofTest τ h1 h2 hμ]
  exact (onSt_toSt τ h1 f).symm

include h1 h2 in
theorem onDom_norm (hμ : 0 ≤ μ) (u : Dom W) : ‖onDom τ W W' u‖ ^ 2 = (1 - μ) * ‖(form W).emb u‖ ^ 2 + μ * ‖u‖ ^ 2 := by
  refine (dense_ofTest W).induction_on (p := fun u => ‖onDom τ W W' u‖ ^ 2 = (1 - μ) * ‖(form W).emb u‖ ^ 2 + μ * ‖u‖ ^ 2) u
    (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
  have c : ‖(form W').emb (ofTest W' (τ f))‖ = ‖(form W).emb (ofTest W f)‖ := h1 f
  rw [onDom_ofTest τ h1 h2 hμ, norm_eq_energy W', norm_eq_energy W (ofTest W f), c, h2]; ring

include h1 h2 in
theorem onDom_inner (hμ : 0 ≤ μ) (u v : Dom W) :
    ⟪onDom τ W W' u, onDom τ W W' v⟫_ℂ = (1 - μ) * ⟪(form W).emb u, (form W).emb v⟫_ℂ + μ * ⟪u, v⟫_ℂ := by
  have h : ∀ w : Dom W, (‖onDom τ W W' w‖ : ℂ) ^ 2 = (1 - μ) * (‖(form W).emb w‖ : ℂ) ^ 2 + μ * (‖w‖ : ℂ) ^ 2 := fun w => by
    exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) (onDom_norm τ h1 h2 hμ w)
  rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (onDom τ W W' u), inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) ((form W).emb u),
    inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) u]
  simp only [← map_smul, ← map_add, ← map_sub, coe_algebraMap, h]
  ring

/-- The unitary of the states. -/
def unit (hs : Function.Surjective τ) : St ι ≃ₗᵢ[ℂ] St ι :=
  LinearIsometryEquiv.ofSurjective ⟨(onSt τ).toLinearMap, onSt_norm τ h1⟩ (by
    have h3 : IsClosed (range (onSt τ)) := (AddMonoidHomClass.isometry_of_norm (onSt τ) (onSt_norm τ h1)).isClosedEmbedding.isClosed_range
    have h4 : DenseRange (onSt τ) := (dense_toSt (ι := ι)).mono (by
      rintro _ ⟨f, rfl⟩
      obtain ⟨g, rfl⟩ := hs f
      exact ⟨toSt g, onSt_toSt τ h1 g⟩)
    have h5 : range (onSt τ) = univ := by rw [← h3.closure_eq]; exact h4.closure_range
    exact range_eq_univ.1 h5)

theorem unit_apply (hs : Function.Surjective τ) (x : St ι) : unit τ h1 hs x = onSt τ x := rfl

/-- **Carrying levels to levels**: a map that keeps the norm and multiplies the energy by `μ > 0` multiplies every level by `μ`. -/
def carry (hs : Function.Surjective τ) (hμ : 0 < μ) (S : Spectral (form W) 1) : Spectral (form W') 1 where
  e := HilbertBasis.ofRepr ((unit τ h1 hs).symm.trans S.e.repr)
  φ n := onDom τ W W' (S.φ n)
  lam n := μ * S.lam n
  emb_φ n := by
    rw [onDom_emb τ h1 h2 hμ.le, S.emb_φ, ← unit_apply τ h1 hs]
    rw [← HilbertBasis.repr_symm_single, ← HilbertBasis.repr_symm_single]; rfl
  eig n v := by
    have hd : DenseRange (onDom τ W W') := (dense_ofTest W').mono (by
      rintro _ ⟨f, rfl⟩
      obtain ⟨g, rfl⟩ := hs f
      exact ⟨ofTest W g, onDom_ofTest τ h1 h2 hμ.le g⟩)
    have e0 : (HilbertBasis.ofRepr ((unit τ h1 hs).symm.trans S.e.repr) : HilbertBasis ℕ ℂ (St ι)) n = unit τ h1 hs (S.e n) := by
      rw [← HilbertBasis.repr_symm_single, ← HilbertBasis.repr_symm_single]; rfl
    rw [e0]
    refine inner_dense hd (form W').emb _ _ _ (fun u => ?_) v
    have h3 := S.eig n u
    rw [ContinuousLinearMap.one_apply] at h3 ⊢
    rw [onDom_inner τ h1 h2 hμ.le, h3, onDom_emb τ h1 h2 hμ.le, ← unit_apply τ h1 hs, LinearIsometryEquiv.inner_map_map, S.emb_φ]
    push_cast; ring
  mono := fun m n h => mul_le_mul_of_nonneg_left (S.mono h) hμ.le
  tend := S.tend.const_mul_atTop hμ

end carry

/-! ## 2. The levels of colour -/

/-- **Colour at one point has discrete levels**, at every coupling. -/
theorem exists_levels {g : ℝ} (hg : 0 < g) : Nonempty (Spectral (form (colour g)) 1) := by
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  haveI : TopologicalSpace.SeparableSpace (St Nine) := inferInstance
  exact exists_spectral infinite_states _ (colour_compact hg) le_rfl

/-- The level `n` at the coupling `g`. -/
def level (g : ℝ) (n : ℕ) : ℝ := if hg : 0 < g then (Classical.choice (exists_levels hg)).lam n else 0

/-- It does not depend on the basis. -/
theorem level_eq {g : ℝ} (hg : 0 < g) (S : Spectral (form (colour g)) 1) (n : ℕ) : S.lam n = level g n := by
  rw [level, dif_pos hg]; exact congrFun (Spectral.unique S _ le_rfl) n

theorem level_mono {g : ℝ} (hg : 0 < g) : Monotone (level g) := by
  obtain ⟨S⟩ := exists_levels hg
  exact fun m n h => by rw [← level_eq hg S, ← level_eq hg S]; exact S.mono h

theorem level_tendsto {g : ℝ} (hg : 0 < g) : Tendsto (level g) atTop atTop := by
  obtain ⟨S⟩ := exists_levels hg
  exact S.tend.congr fun n => level_eq hg S n

theorem energy_eig {W : Pot ι κ} (S : Spectral (form W) 1) (n : ℕ) : energy W (S.φ n) = S.lam n := by
  have h2 := norm_eig S n
  have h3 := norm_eq_energy W (S.φ n)
  rw [S.emb_φ, S.e.orthonormal.1 n] at h3
  linarith

/-- **The vacuum costs energy**, at every coupling. -/
theorem level_pos {g : ℝ} (hg : 0 < g) (n : ℕ) : 0 < level g n := by
  obtain ⟨S⟩ := exists_levels hg
  obtain ⟨c, hc, h⟩ := energy_floor hg
  have h1 := h (S.φ n)
  rw [S.emb_φ, S.e.orthonormal.1 n, energy_eig] at h1
  rw [← level_eq hg S]
  linarith

/-! ## 3. Scaling -/

theorem comm_eq (f : Test Nine) : comm f = ∑ p, ‖toSt (mulP (cr p) (smooth_cr p) f)‖ ^ 2 := by simp only [comm, norm_mulP]

theorem comm_smul (a : ℂ) (f : Test Nine) : comm (a • f) = ‖a‖ ^ 2 * comm f := by
  simp only [comm_eq, map_smul, norm_smul, mul_pow, Finset.mul_sum]

theorem comm_pull (r : ℝ) (hr : r ≠ 0) (f : Test Nine) : r ^ 4 * comm (pull r hr 0 f) = |(r ^ Fintype.card Nine)⁻¹| * comm f := by
  simp only [comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← integral_pull r 0 fun x => cr p x ^ 2 * ‖f.1 x‖ ^ 2, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  show r ^ 4 * (cr p x ^ 2 * ‖f.1 (r • x + 0)‖ ^ 2) = cr p (r • x + 0) ^ 2 * ‖f.1 (r • x + 0)‖ ^ 2
  have e : cr p (r • x + 0) = r ^ 2 * cr p x := by simp only [cr, add_zero, Pi.smul_apply, smul_eq_mul]; ring
  rw [e]; ring

/-- **The levels scale exactly**: `λ_n(g) = g^(2/3) λ_n(1)`. -/
theorem level_scaling {g : ℝ} (hg : 0 < g) (n : ℕ) : level g n = g ^ (2 / 3 : ℝ) * level 1 n := by
  set t : ℝ := g ^ (1 / 3 : ℝ) with ht
  have t0 : 0 < t := Real.rpow_pos_of_pos hg _
  have t3 : g = t ^ 3 := by rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num
  have t2 : g ^ (2 / 3 : ℝ) = t ^ 2 := by rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hg.le]; norm_num
  set r : ℝ := (t ^ 2)⁻¹ with hr
  have r0 : 0 < r := by positivity
  set K : ℝ := |(r ^ Fintype.card Nine)⁻¹| with hK
  have K0 : 0 < K := abs_pos.2 (inv_ne_zero (pow_ne_zero _ r0.ne'))
  set a : ℂ := (((√K)⁻¹ : ℝ) : ℂ) with ha
  have a2 : ‖a‖ ^ 2 * K = 1 := by
    rw [ha, norm_real, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt K0.le, inv_mul_cancel₀ K0.ne']
  have a0 : a ≠ 0 := fun h => by rw [h] at a2; simp at a2
  let τ : Test Nine →ₗ[ℂ] Test Nine := a • pull r r0.ne' 0
  have h1 : ∀ f, ‖toSt (τ f)‖ = ‖toSt f‖ := fun f => by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    show ‖toSt (a • pull r r0.ne' 0 f)‖ ^ 2 = _
    rw [map_smul, norm_smul, mul_pow, norm_pull, ← hK, ← mul_assoc, a2, one_mul]
  have h2 : ∀ f, energy (colour g) (ofTest (colour g) (τ f)) = t ^ 2 * energy (colour 1) (ofTest (colour 1) f) := fun f => by
    show energy (colour g) (ofTest (colour g) (a • pull r r0.ne' 0 f)) = _
    have c1 := comm_pull r r0.ne' f
    rw [← hK] at c1
    have c2 : comm (pull r r0.ne' 0 f) = (r ^ 4)⁻¹ * (K * comm f) := by rw [← c1, inv_mul_cancel_left₀ (pow_pos r0 4).ne']
    rw [colour_energy, colour_energy, grad_smul, comm_smul, grad_pull, ← hK, c2, t3]
    have e1 : g ^ 2 = t ^ 6 := by rw [t3]; ring
    calc (t ^ 3) ^ 2 / 2 * (‖a‖ ^ 2 * (r ^ 2 * (K * grad f))) + 1 / (2 * (t ^ 3) ^ 2) * (‖a‖ ^ 2 * ((r ^ 4)⁻¹ * (K * comm f)))
        = (‖a‖ ^ 2 * K) * ((t ^ 3) ^ 2 / 2 * r ^ 2 * grad f + 1 / (2 * (t ^ 3) ^ 2) * (r ^ 4)⁻¹ * comm f) := by ring
      _ = _ := by rw [a2, hr]; field_simp
  have hs : Function.Surjective τ := fun f => by
    refine ⟨a⁻¹ • pull r⁻¹ (inv_ne_zero r0.ne') 0 f, ?_⟩
    show a • pull r r0.ne' 0 (a⁻¹ • pull r⁻¹ _ 0 f) = f
    rw [map_smul, smul_smul, mul_inv_cancel₀ a0, one_smul]
    refine Subtype.ext (funext fun x => ?_)
    show f.1 (r⁻¹ • (r • x + 0) + 0) = f.1 x
    rw [add_zero, add_zero, smul_smul, inv_mul_cancel₀ r0.ne', one_smul]
  obtain ⟨S⟩ := exists_levels one_pos
  rw [← level_eq hg (carry τ h1 h2 hs (by positivity) S), ← level_eq one_pos S, t2]; rfl

/-- **There is a next level above the lowest**, and its distance is exactly `g^(2/3)` times a number. -/
theorem first_gap : ∃ n : ℕ, ∀ g : ℝ, 0 < g → level g 0 < level g n ∧ (∀ m < n, level g m = level g 0) ∧
    level g n - level g 0 = g ^ (2 / 3 : ℝ) * (level 1 n - level 1 0) := by
  classical
  have h : ∃ n, level 1 0 < level 1 n := ((level_tendsto one_pos).eventually_gt_atTop _).exists
  refine ⟨Nat.find h, fun g hg => ⟨?_, fun m hm => ?_, ?_⟩⟩
  · rw [level_scaling hg, level_scaling hg]
    exact mul_lt_mul_of_pos_left (Nat.find_spec h) (Real.rpow_pos_of_pos hg _)
  · have h1 := not_lt.1 (Nat.find_min h hm)
    rw [level_scaling hg, level_scaling hg 0, le_antisymm h1 (level_mono one_pos (Nat.zero_le m))]
  · rw [level_scaling hg, level_scaling hg 0]; ring

end RH.ColourPoint

end
