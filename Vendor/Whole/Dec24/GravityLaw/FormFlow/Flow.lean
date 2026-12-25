import Vendor.Whole.Dec24.GravityLaw.FormFlow.Basic
import Vendor.Whole.Dec24.GravityLaw.Root.Galerkin
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The unitary evolution from existence and uniqueness in the energy class

`FSys.hasFlow_of`: if solutions in the energy class are unique (`FSys.Unique`) and exist through every vector of the form domain without increase of the
norm (`FSys.Exists`), then the unitary evolution exists (`FSys.HasFlow`, the conclusion of `RH.GravityLaw.Root.Sys.exists_flow`), with no basis of
eigenvectors.

* `Join.sol`: the solution through `q₀` at the time `s`. `Join.sol_unique`: it is the only one, so it is linear in `q₀` (`Join.sol_add`, `Join.sol_smul`) and
  composes in the time (`Join.sol_comp`).
* `Join.norm_sol`: its norm in `H` is constant: it does not increase from `s` to `t`, nor from `t` back to `s`.
* `Join.U`: the evolution on `H`, the extension of `j q₀ ↦ j (sol s q₀ t)` from the dense image of the form domain (Mathlib's `LinearMap.extendOfNorm`).
  `Join.U_self`, `Join.U_comp`, `Join.U_continuous`.
* `Join.weak_emb`, `Join.weak`: its weak equation, for the vectors of the form domain and then for every state. The passage to every state is that of
  `RH.GravityLaw.Root.Sys.weak`.
* `Join.Θ`, `Join.V`: the shift `1 + l(t)` is a number, so it enters as the phase `exp (i (Θ t − Θ s))`, `Θ' = r (1 + l)`. `Join.V_weak`: the weak equation
  with the shift.

What is not here: the two hypotheses. `FSys.Unique` is the statement of `FormFlow/Unique.lean`, `FSys.Exists` that of `FormFlow/Galerkin.lean`.

On the proof path: the join of `FormFlow/Unique.lean` and `FormFlow/Galerkin.lean` to the evolution of a lattice whose form has no basis of eigenvectors.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.FormFlow

open Set Filter RH.GravityLaw.ManyPoints

open scoped Topology InnerProductSpace

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Join

variable {Y : FSys Q H}

/-! ## 1. The solution through a vector of the form domain -/

/-- The solution in the energy class through `q₀` at the time `s`. -/
def sol (hE : Y.Exists) (s : ℝ) (q₀ : Q) : ℝ → Q := (hE s q₀).choose

theorem sol_isSol (hE : Y.Exists) (s : ℝ) (q₀ : Q) : Y.IsSol (sol hE s q₀) := (hE s q₀).choose_spec.1

theorem sol_start (hE : Y.Exists) (s : ℝ) (q₀ : Q) : sol hE s q₀ s = q₀ := (hE s q₀).choose_spec.2.1

theorem norm_sol_le (hE : Y.Exists) (s : ℝ) (q₀ : Q) (t : ℝ) : ‖Y.j.emb (sol hE s q₀ t)‖ ≤ ‖Y.j.emb q₀‖ := (hE s q₀).choose_spec.2.2 t

/-- Two solutions that agree at one time agree at all times. -/
theorem eq_of_eq (hU : Y.Unique) {p q : ℝ → Q} (hp : Y.IsSol p) (hq : Y.IsSol q) {s : ℝ} (h : p s = q s) (t : ℝ) : p t = q t :=
  sub_eq_zero.1 (hU _ (hp.sub hq) s (sub_eq_zero.2 h) t)

section flow

variable (hU : Y.Unique) (hE : Y.Exists)
include hU

/-- A solution is the solution through its value. -/
theorem sol_unique {p : ℝ → Q} (hp : Y.IsSol p) (s t : ℝ) : sol hE s (p s) t = p t :=
  eq_of_eq hU (sol_isSol hE s _) hp (sol_start hE s _) t

theorem sol_add (s : ℝ) (a b : Q) (t : ℝ) : sol hE s (a + b) t = sol hE s a t + sol hE s b t := by
  have h := sol_unique hU hE ((sol_isSol hE s a).add (sol_isSol hE s b)) s t
  simpa only [sol_start] using h

theorem sol_smul (s : ℝ) (c : ℂ) (a : Q) (t : ℝ) : sol hE s (c • a) t = c • sol hE s a t := by
  have h := sol_unique hU hE ((sol_isSol hE s a).smul c) s t
  simpa only [sol_start] using h

theorem sol_comp (t r s : ℝ) (q₀ : Q) : sol hE r (sol hE s q₀ r) t = sol hE s q₀ t :=
  sol_unique hU hE (sol_isSol hE s q₀) r t

/-- **The norm in `H` of a solution is constant.** -/
theorem norm_sol (s : ℝ) (q₀ : Q) (t : ℝ) : ‖Y.j.emb (sol hE s q₀ t)‖ = ‖Y.j.emb q₀‖ := by
  refine le_antisymm (norm_sol_le hE s q₀ t) ?_
  have h := norm_sol_le hE t (sol hE s q₀ t) s
  rwa [sol_comp hU hE, sol_start] at h

/-! ## 2. The evolution on the state space, without the shift -/

omit hU in
/-- Two continuous maps that agree on the image of the form domain agree. -/
theorem ext_emb {f g : H → H} (hf : Continuous f) (hg : Continuous g) (h : ∀ q, f (Y.j.emb q) = g (Y.j.emb q)) (x : H) : f x = g x :=
  congrFun (Y.j.dense.equalizer hf hg (funext h)) x

/-- The map `q₀ ↦ j (sol s q₀ t)`. -/
def solMap (t s : ℝ) : Q →ₗ[ℂ] H where
  toFun q₀ := Y.j.emb (sol hE s q₀ t)
  map_add' a b := by rw [sol_add hU hE, map_add]
  map_smul' c a := by rw [sol_smul hU hE, map_smul, RingHom.id_apply]

/-- Its extension to the state space. -/
def ext (t s : ℝ) : H →L[ℂ] H := (solMap hU hE t s).extendOfNorm Y.j.emb.toLinearMap

theorem ext_emb_apply (t s : ℝ) (q₀ : Q) : ext hU hE t s (Y.j.emb q₀) = Y.j.emb (sol hE s q₀ t) :=
  LinearMap.extendOfNorm_eq (f := solMap hU hE t s) (e := Y.j.emb.toLinearMap) Y.j.dense
    ⟨1, fun q => by rw [one_mul]; exact norm_sol_le hE s q t⟩ q₀

theorem norm_ext (t s : ℝ) (x : H) : ‖ext hU hE t s x‖ = ‖x‖ :=
  congrFun (Y.j.dense.equalizer (ext hU hE t s).continuous.norm continuous_norm
    (funext fun q => by simp only [Function.comp_apply, ext_emb_apply, norm_sol hU hE])) x

theorem ext_self (s : ℝ) (x : H) : ext hU hE s s x = x :=
  ext_emb (Y := Y) (ext hU hE s s).continuous continuous_id (fun q => by rw [ext_emb_apply, sol_start, id]) x

theorem ext_comp (t r s : ℝ) (x : H) : ext hU hE t r (ext hU hE r s x) = ext hU hE t s x :=
  ext_emb (Y := Y) ((ext hU hE t r).continuous.comp (ext hU hE r s).continuous) (ext hU hE t s).continuous
    (fun q => by rw [Function.comp_apply, ext_emb_apply, ext_emb_apply, ext_emb_apply, sol_comp hU hE]) x

/-- **The evolution without the shift**, from the time `s` to the time `t`. -/
def U (t s : ℝ) : H ≃ₗᵢ[ℂ] H where
  toFun := ext hU hE t s
  invFun := ext hU hE s t
  left_inv x := by rw [ext_comp, ext_self]
  right_inv x := by rw [ext_comp, ext_self]
  map_add' := map_add _
  map_smul' := map_smul _
  norm_map' := norm_ext hU hE t s

theorem U_emb (t s : ℝ) (q₀ : Q) : U hU hE t s (Y.j.emb q₀) = Y.j.emb (sol hE s q₀ t) := ext_emb_apply hU hE t s q₀

theorem U_self (s : ℝ) (x : H) : U hU hE s s x = x := ext_self hU hE s x

theorem U_comp (t r s : ℝ) (x : H) : U hU hE t r (U hU hE r s x) = U hU hE t s x := ext_comp hU hE t r s x

/-- **The evolution is strongly continuous.** -/
theorem U_continuous (s : ℝ) (x : H) : Continuous fun t => U hU hE t s x := by
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨_, hz, ⟨q, rfl⟩⟩ := Metric.dense_iff.1 Y.j.dense x δ hδ
  refine ⟨fun t => U hU hE t s (Y.j.emb q), ?_, fun t => hsub ?_⟩
  · simp only [U_emb]
    exact (sol_isSol hE s q).cont
  · rw [dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm, dist_comm]
    exact hz

/-! ## 3. The weak equation, without the shift -/

section weak

variable {φ : Q} {g₀ g₁ : H} (h₀ : ∀ v, ⟪v, φ⟫_ℂ = ⟪Y.j.emb v, g₀⟫_ℂ) (h₁ : ∀ v, ⟪v, Y.B φ⟫_ℂ = ⟪Y.j.emb v, g₁⟫_ℂ)
include h₀ h₁

/-- The weak equation, for a vector of the form domain. -/
theorem weak_emb (s : ℝ) (q : Q) (t₀ : ℝ) : HasDerivAt (fun t => ⟪Y.j.emb φ, U hU hE t s (Y.j.emb q)⟫_ℂ)
    (-Complex.I * (Y.r t₀ : ℂ) * ⟪g₀ + (Y.ε t₀ : ℂ) • g₁, U hU hE t₀ s (Y.j.emb q)⟫_ℂ) t₀ := by
  simp only [U_emb]
  rw [← Y.form_dom h₀ h₁]
  exact (sol_isSol hE s q).weak φ t₀

/-- **The weak equation, for every state.** -/
theorem weak (s : ℝ) (x : H) (t₀ : ℝ) : HasDerivAt (fun t => ⟪Y.j.emb φ, U hU hE t s x⟫_ℂ)
    (-Complex.I * (Y.r t₀ : ℂ) * ⟪g₀ + (Y.ε t₀ : ℂ) • g₁, U hU hE t₀ s x⟫_ℂ) t₀ := by
  obtain ⟨xs, hxs, hlim⟩ := mem_closure_iff_seq_limit.1 (Y.j.dense x)
  choose q hq using hxs
  have cg : Continuous fun t => (Y.r t : ℂ) • (g₀ + (Y.ε t : ℂ) • g₁) :=
    (Complex.continuous_ofReal.comp Y.cr).smul (continuous_const.add ((Complex.continuous_ofReal.comp Y.cε).smul continuous_const))
  obtain ⟨C, hC0, hC⟩ := RH.GravityLaw.Root.exists_bound_Icc cg (|t₀| + 1)
  refine hasDerivAt_of_tendstoUniformlyOn (l := atTop) (s := Ioo (t₀ - 1) (t₀ + 1)) isOpen_Ioo
    (f := fun n t => ⟪Y.j.emb φ, U hU hE t s (Y.j.emb (q n))⟫_ℂ)
    (f' := fun n t => -Complex.I * (Y.r t : ℂ) * ⟪g₀ + (Y.ε t : ℂ) • g₁, U hU hE t s (Y.j.emb (q n))⟫_ℂ)
    (g' := fun t => -Complex.I * (Y.r t : ℂ) * ⟪g₀ + (Y.ε t : ℂ) • g₁, U hU hE t s x⟫_ℂ)
    ?_ (Eventually.of_forall fun n t _ => weak_emb hU hE h₀ h₁ s (q n) t) (fun t _ => ?_) ⟨by linarith, by linarith⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have h1 : Tendsto (fun n => C * ‖x - Y.j.emb (q n)‖) atTop (𝓝 0) := by
      have := (((tendsto_const_nhds (x := x)).sub hlim).norm).const_mul C
      simp only [sub_self, norm_zero, mul_zero] at this
      exact this.congr fun n => by rw [hq]
    filter_upwards [h1.eventually_lt_const hδ] with n hn t ht
    have ht' : t ∈ Icc (-(|t₀| + 1)) (|t₀| + 1) :=
      ⟨by linarith [ht.1, neg_abs_le t₀], by linarith [ht.2, le_abs_self t₀]⟩
    rw [dist_eq_norm, ← mul_sub, ← inner_sub_right, ← map_sub]
    refine lt_of_le_of_lt ?_ hn
    have e : -Complex.I * (Y.r t : ℂ) * ⟪g₀ + (Y.ε t : ℂ) • g₁, U hU hE t s (x - Y.j.emb (q n))⟫_ℂ =
        -Complex.I * ⟪(Y.r t : ℂ) • (g₀ + (Y.ε t : ℂ) • g₁), U hU hE t s (x - Y.j.emb (q n))⟫_ℂ := by
      rw [inner_smul_left, Complex.conj_ofReal]; ring
    rw [e, norm_mul, norm_neg, Complex.norm_I, one_mul]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right (hC t ht') (norm_nonneg _)
  · have h1 : Tendsto (fun n => U hU hE t s (Y.j.emb (q n))) atTop (𝓝 (U hU hE t s x)) :=
      (((U hU hE t s).continuous.tendsto x).comp hlim).congr fun n => by rw [Function.comp_apply, hq]
    exact (tendsto_const_nhds (x := Y.j.emb φ)).inner (𝕜 := ℂ) h1

end weak

end flow

/-! ## 4. The shift -/

/-- The phase of the shift: `Θ' = r (1 + l)`. -/
def Θ (Y : FSys Q H) (t : ℝ) : ℝ := ∫ σ in (0 : ℝ)..t, Y.r σ * (1 + Y.l σ)

theorem hasDerivAt_Θ (t : ℝ) : HasDerivAt (Θ Y) (Y.r t * (1 + Y.l t)) t :=
  ((Y.cr.mul (continuous_const.add Y.cl)).integral_hasStrictDerivAt 0 t).hasDerivAt

/-- The number `exp (i (Θ t − Θ s))`. -/
def phase (Y : FSys Q H) (t s : ℝ) : ℂ := Complex.exp (((Θ Y t - Θ Y s : ℝ) : ℂ) * Complex.I)

theorem norm_phase (t s : ℝ) : ‖phase Y t s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_self (s : ℝ) : phase Y s s = 1 := by simp [phase]

theorem phase_mul (t r s : ℝ) : phase Y t r * phase Y r s = phase Y t s := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem hasDerivAt_phase (s t : ℝ) :
    HasDerivAt (fun t => phase Y t s) (phase Y t s * (((Y.r t * (1 + Y.l t) : ℝ) : ℂ) * Complex.I)) t :=
  ((((hasDerivAt_Θ (Y := Y) t).sub_const (Θ Y s)).ofReal_comp).mul_const Complex.I).cexp

theorem phase_continuous (s : ℝ) : Continuous fun t => phase Y t s :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_phase s t).continuousAt

section shift

variable (hU : Y.Unique) (hE : Y.Exists)

/-- **The evolution** from the time `s` to the time `t`. -/
def V (t s : ℝ) : H ≃ₗᵢ[ℂ] H where
  toFun x := phase Y t s • U hU hE t s x
  invFun x := phase Y s t • U hU hE s t x
  left_inv x := by beta_reduce; rw [map_smul, smul_smul, U_comp, U_self, phase_mul, phase_self, one_smul]
  right_inv x := by beta_reduce; rw [map_smul, smul_smul, U_comp, U_self, phase_mul, phase_self, one_smul]
  map_add' x y := by rw [map_add, smul_add]
  map_smul' c x := by rw [map_smul, smul_comm, RingHom.id_apply]
  norm_map' x := by
    show ‖phase Y t s • U hU hE t s x‖ = ‖x‖
    rw [norm_smul, norm_phase, one_mul, LinearIsometryEquiv.norm_map]

theorem V_apply (t s : ℝ) (x : H) : V hU hE t s x = phase Y t s • U hU hE t s x := rfl

theorem V_self (s : ℝ) (x : H) : V hU hE s s x = x := by rw [V_apply, phase_self, one_smul, U_self]

theorem V_comp (t r s : ℝ) (x : H) : V hU hE t r (V hU hE r s x) = V hU hE t s x := by
  rw [V_apply, V_apply, V_apply, map_smul, smul_smul, U_comp, phase_mul]

theorem V_continuous (s : ℝ) (x : H) : Continuous fun t => V hU hE t s x :=
  (phase_continuous s).smul (U_continuous hU hE s x)

/-- **The weak equation with the shift, for every state.** -/
theorem V_weak {φ : Q} {g₀ g₁ : H} (h₀ : ∀ v, ⟪v, φ⟫_ℂ = ⟪Y.j.emb v, g₀⟫_ℂ) (h₁ : ∀ v, ⟪v, Y.B φ⟫_ℂ = ⟪Y.j.emb v, g₁⟫_ℂ) (s : ℝ) (x : H)
    (t₀ : ℝ) : HasDerivAt (fun t => ⟪Y.j.emb φ, V hU hE t s x⟫_ℂ)
      (-Complex.I * (Y.r t₀ : ℂ) * ⟪Y.gv (Y.j.emb φ) g₀ g₁ t₀, V hU hE t₀ s x⟫_ℂ) t₀ := by
  simp only [V_apply, inner_smul_right]
  refine ((hasDerivAt_phase s t₀).mul (weak hU hE h₀ h₁ s x t₀)).congr_deriv ?_
  rw [FSys.gv, inner_sub_left, inner_smul_left (Y.j.emb φ), Complex.conj_ofReal]
  push_cast
  ring

end shift

end Join

/-- **The unitary evolution exists** when solutions in the energy class are unique and exist through every vector of the form domain. -/
theorem FSys.hasFlow_of (Y : FSys Q H) (hU : Y.Unique) (hE : Y.Exists) : Y.HasFlow :=
  ⟨Join.V hU hE, fun τ => LinearIsometryEquiv.ext fun x => Join.V_self hU hE τ x,
    fun ρ σ τ => LinearIsometryEquiv.ext fun x => Join.V_comp hU hE τ σ ρ x, Join.V_continuous hU hE,
    fun _ _ _ h₀ h₁ σ x τ => Join.V_weak hU hE h₀ h₁ σ x τ⟩

end RH.GravityLaw.FormFlow
