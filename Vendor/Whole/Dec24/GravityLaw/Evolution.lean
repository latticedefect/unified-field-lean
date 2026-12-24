import Vendor.Whole.Dec24.GravityLaw.Evolution.Diagonal
import Vendor.Whole.Dec24.GravityLaw.Evolution.KleinGordon

/-!
# Unitary evolution of the Wheeler–DeWitt solutions in the time `τ = log s`

For a family of waves `ψ_j` of Hartnoll–Yang's table with frequencies `γ_j > 0` and `K` the closed span of the waves in `L²`
of the tile:

* `U τ`: the unitary operators of `K` with `U τ ψ_j = e^{−iγ_j τ} ψ_j`; `U_group`: group law, identity, norm, strong
  continuity; `U_unique`.
* `energy`: the generator, `ψ_j ↦ γ_j ψ_j`, self-adjoint; `energy_energy`: its square is `hypLap − ¼` on finite combinations.
* `schrodinger`, `schrodinger_iff`, `schrodinger_coef`: `i d/dτ (U τ f) = energy (U τ f)`, in norm on the domain of the
  generator and nowhere else, and coefficient by coefficient for every `f`.
* `restore_waveFn`: for a finite combination `f`, `e^{−τ/2} (U τ f)(z)` at `τ = log s` is a solution of the Wheeler–DeWitt
  equation, the combination of the `s^{−s_j} ψ_j` with the coefficients of `f`; `kg_eq_inner`: its Klein–Gordon form is
  `2 ⟨f, energy f⟩`.
* `born_probability`: for `‖f‖ = 1`, `|(U τ f)(z)|² dμ(z)` is a probability measure on the tile at every `τ`.
* `energy_spectrum`: the spectrum of the generator is the closure of the set of the `γ_j` and lies in
  `[√(4π² − ¼), ∞)`.

On the proof path: the time, the inner product, the unitarity and the probability of the quantum theory whose states are the
Wheeler–DeWitt solutions on the table.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Evolution

open Complex Set MeasureTheory RH.BilliardBound

open UpperHalfPlane hiding I

open scoped InnerProductSpace ComplexConjugate ENNReal Topology

open RH.Paths.Scattering (hypLap)

namespace WaveFamily

variable (F : WaveFamily)

/-! ## 1. The evolution operators -/

/-- **The evolution operator** `U(τ)` on the closed span of the waves. -/
def U (τ : ℝ) : F.space ≃ₗᵢ[ℂ] F.space := flow F.basis F.γ τ

/-- `U(τ) ψ_j = e^{−iγ_j τ} ψ_j`. -/
theorem U_wave (τ : ℝ) (j : ℕ) : F.U τ (F.vecK j) = exp (-I * F.γ j * τ) • F.vecK j := by
  rw [vecK_basis, map_smul, U, flow_basis, smul_comm]
  rfl

/-- **`U` is a strongly continuous one-parameter unitary group.** -/
theorem U_group : (∀ σ τ : ℝ, F.U (σ + τ) = F.U σ * F.U τ) ∧ F.U 0 = 1 ∧
    (∀ (τ : ℝ) (f g : F.space), ⟪F.U τ f, F.U τ g⟫_ℂ = ⟪f, g⟫_ℂ) ∧ (∀ (τ : ℝ) (f : F.space), ‖F.U τ f‖ = ‖f‖) ∧
    ∀ f : F.space, Continuous fun τ : ℝ => F.U τ f :=
  ⟨flow_add _ _, flow_zero _ _, fun τ f g => (F.U τ).inner_map_map f g, fun τ f => (F.U τ).norm_map f,
    continuous_flow _ _⟩

/-- A bounded operator of `K` with `ψ_j ↦ e^{−iγ_j τ} ψ_j` for every `j` is `U(τ)`. -/
theorem U_unique (τ : ℝ) (T : F.space →L[ℂ] F.space) (h : ∀ j, T (F.vecK j) = exp (-I * F.γ j * τ) • F.vecK j)
    (f : F.space) : T f = F.U τ f :=
  flow_unique _ _ τ T (fun j => by
    have h1 := h j
    rw [vecK_basis, map_smul, smul_comm] at h1
    exact smul_right_injective _ (F.norm_ne j) h1) f

/-! ## 2. The generator -/

/-- **The generator of the evolution**: `ψ_j ↦ γ_j ψ_j`, on the `f` with `∑ γ_j² |⟨ψ_j, f⟩|²/‖ψ_j‖² < ∞`. -/
def energy : F.space →ₗ.[ℂ] F.space := gen F.basis F.γ

/-- The generator is self-adjoint. -/
theorem energy_isSelfAdjoint : IsSelfAdjoint F.energy := gen_isSelfAdjoint _ _

theorem repr_vecK (i j : ℕ) : F.basis.repr (F.vecK i) j = if j = i then (‖F.vec i‖ : ℂ) else 0 := by
  rw [vecK_basis, repr_smul', repr_basis]
  split_ifs <;> simp

/-- **The Schrödinger equation**: for `f` in the domain of the generator, `U(τ) f` stays in it, and
`d/dτ (U(τ) f) = −i energy (U(τ) f)` in norm. -/
theorem schrodinger {f : F.space} (hf : f ∈ F.energy.domain) (τ : ℝ) :
    ∃ h : F.U τ f ∈ F.energy.domain, HasDerivAt (fun t : ℝ => F.U t f) (-I • F.energy ⟨F.U τ f, h⟩) τ := by
  obtain ⟨h, e⟩ := flow_mem_domain F.basis F.γ hf τ
  refine ⟨h, ?_⟩
  have h1 := hasDerivAt_flow F.basis F.γ ⟨f, hf⟩ τ
  rw [← e] at h1
  exact h1

/-- The evolution of `f` is differentiable at `τ` with derivative `g` exactly when `U(τ) f` is in the domain of the generator
and `i g = energy (U(τ) f)`. -/
theorem schrodinger_iff (f g : F.space) (τ : ℝ) : HasDerivAt (fun t : ℝ => F.U t f) g τ ↔
    ∃ h : F.U τ f ∈ F.energy.domain, I • g = F.energy ⟨F.U τ f, h⟩ :=
  hasDerivAt_flow_iff F.basis F.γ f g τ

/-- **The Schrödinger equation on the expansion**, for every `f` in `K`: `d/dτ ⟨ψ_j, U(τ) f⟩ = −i γ_j ⟨ψ_j, U(τ) f⟩`. -/
theorem schrodinger_coef (f : F.space) (τ : ℝ) (j : ℕ) :
    HasDerivAt (fun t : ℝ => ⟪F.vecK j, F.U t f⟫_ℂ) (-I * (F.γ j * ⟪F.vecK j, F.U τ f⟫_ℂ)) τ := by
  have h := (hasDerivAt_coef F.basis F.γ f τ j).const_mul (‖F.vec j‖ : ℂ)
  have e : ∀ t : ℝ, ⟪F.vecK j, F.U t f⟫_ℂ = (‖F.vec j‖ : ℂ) * F.basis.repr (flow F.basis F.γ t f) j := fun t => by
    rw [HilbertBasis.repr_apply_apply, vecK_basis]
    show ⟪(‖F.vec j‖ : ℂ) • (F.basis j : H), (F.U t f : H)⟫_ℂ = _
    rw [inner_smul_left, conj_ofReal]
    rfl
  simp only [e]
  refine h.congr_deriv ?_
  ring

/-! ## 3. Finite combinations of waves -/

/-- The finite combination `∑ a_j ψ_j` in `K`. -/
def fin (a : ℕ →₀ ℂ) : F.space := Finsupp.linearCombination ℂ F.vecK a

/-- The function `∑ a_j e^{−iγ_j τ} ψ_j(z)`. -/
def waveFn (a : ℕ →₀ ℂ) (τ : ℝ) (z : ℂ) : ℂ := ∑ j ∈ a.support, a j * exp (-I * F.γ j * τ) * F.ψ j z

theorem fin_eq (a : ℕ →₀ ℂ) : F.fin a = ∑ j ∈ a.support, a j • F.vecK j := Finsupp.linearCombination_apply _ _

theorem sum_ae (S : Finset ℕ) (c : ℕ → ℂ) :
    ((∑ j ∈ S, c j • F.vec j : H) : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => ∑ j ∈ S, c j * F.ψ j z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 ((volume : Measure ℍ).restrict tile)] with z hz
    simpa using hz
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (c i • F.vec i) (∑ j ∈ S, c j • F.vec j), Lp.coeFn_smul (c i) (F.vec i), F.vec_ae i, ih]
      with z h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, Finset.sum_insert hi, smul_eq_mul]

theorem coe_sum (S : Finset ℕ) (c : ℕ → ℂ) :
    ((∑ j ∈ S, c j • F.vecK j : F.space) : H) = ∑ j ∈ S, c j • F.vec j := by
  rw [Submodule.coe_sum]
  rfl

/-- `U(τ) (∑ a_j ψ_j)` is the class of `∑ a_j e^{−iγ_j τ} ψ_j`. -/
theorem U_fin_ae (a : ℕ →₀ ℂ) (τ : ℝ) :
    ((F.U τ (F.fin a) : H) : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => F.waveFn a τ z := by
  have e : F.U τ (F.fin a) = ∑ j ∈ a.support, (a j * exp (-I * F.γ j * τ)) • F.vecK j := by
    rw [fin_eq, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, U_wave, smul_smul]
  rw [e, coe_sum]
  exact F.sum_ae _ _

/-- Finite combinations are in the domain of the generator, which multiplies the coefficients by the frequencies. -/
theorem energy_fin (S : Finset ℕ) (c : ℕ → ℂ) : ∃ h : (∑ j ∈ S, c j • F.vecK j) ∈ F.energy.domain,
    F.energy ⟨_, h⟩ = ∑ j ∈ S, ((F.γ j : ℂ) * c j) • F.vecK j := by
  have hr : ∀ (d : ℕ → ℂ) (i : ℕ), F.basis.repr (∑ j ∈ S, d j • F.vecK j) i =
      ∑ j ∈ S, d j * if i = j then (‖F.vec j‖ : ℂ) else 0 := fun d i => by
    have h := map_sum (innerSL ℂ (F.basis i)) (fun j => d j • F.vecK j) S
    simp only [innerSL_apply_apply, ← HilbertBasis.repr_apply_apply] at h
    rw [h]
    exact Finset.sum_congr rfl fun j _ => by rw [repr_smul', repr_vecK]
  refine gen_of_coef F.basis F.γ fun i => ?_
  rw [hr, hr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · rw [h]; ring
  · simp

theorem contDiffOn_sum (S : Finset ℕ) (c : ℕ → ℂ) : ContDiffOn ℝ 2 (fun z => ∑ j ∈ S, c j * F.ψ j z) upper :=
  ContDiffOn.sum fun j _ => contDiffOn_const.mul (by exact_mod_cast (F.wave j).smooth 2)

/-- `(hypLap − ¼) ∑ c_j ψ_j = ∑ γ_j² c_j ψ_j`. -/
theorem hypLap_sum (S : Finset ℕ) (c : ℕ → ℂ) (z : ℍ) :
    hypLap (fun w => ∑ j ∈ S, c j * F.ψ j w) z - 1 / 4 * ∑ j ∈ S, c j * F.ψ j z =
      ∑ j ∈ S, ((F.γ j : ℂ) * ((F.γ j : ℂ) * c j)) * F.ψ j z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have := hypLap_smul 0 (fun _ => 0) (z : ℂ)
    simp only [zero_mul] at this
    simp [this]
  | insert i S hi ih =>
    have h1 := hypLap_add (f := fun w => c i * F.ψ i w) (g := fun w => ∑ j ∈ S, c j * F.ψ j w)
      (contDiffOn_const.mul (by exact_mod_cast (F.wave i).smooth 2)) (F.contDiffOn_sum S c) z.im_pos
    simp only [Finset.sum_insert hi]
    rw [h1, hypLap_smul, F.hypLap_wave, ← ih]
    ring

/-- **The square of the generator is `hypLap − ¼`**: for `f = ∑ a_j ψ_j`, `energy (energy f)` is the class of
`(hypLap − ¼) ∑ a_j ψ_j`. With `energy_nonneg`, the generator is the positive square root. -/
theorem energy_energy (a : ℕ →₀ ℂ) : ∃ (h : F.fin a ∈ F.energy.domain) (h' : F.energy ⟨_, h⟩ ∈ F.energy.domain),
    ((F.energy ⟨_, h'⟩ : H) : ℍ → ℂ) =ᵐ[volume.restrict tile]
      fun z => hypLap (F.waveFn a 0) z - 1 / 4 * F.waveFn a 0 z := by
  obtain ⟨h, e⟩ := F.energy_fin a.support a
  obtain ⟨h2, e2⟩ := F.energy_fin a.support fun j => (F.γ j : ℂ) * a j
  have h0 : F.fin a ∈ F.energy.domain := by rw [fin_eq]; exact h
  have e0 : F.energy ⟨_, h0⟩ = ∑ j ∈ a.support, ((F.γ j : ℂ) * a j) • F.vecK j := by
    rw [← e]; congr 1
  have h1 : F.energy ⟨_, h0⟩ ∈ F.energy.domain := by rw [e0]; exact h2
  have e1 : F.energy ⟨_, h1⟩ = ∑ j ∈ a.support, ((F.γ j : ℂ) * ((F.γ j : ℂ) * a j)) • F.vecK j := by
    rw [← e2]; congr 1; exact Subtype.ext e0
  refine ⟨h0, h1, ?_⟩
  rw [e1, coe_sum]
  have ew : F.waveFn a 0 = fun w => ∑ j ∈ a.support, a j * F.ψ j w := by
    funext w
    simp [waveFn]
  filter_upwards [F.sum_ae a.support fun j => (F.γ j : ℂ) * ((F.γ j : ℂ) * a j)] with z hz
  rw [hz, ew]
  exact (F.hypLap_sum _ _ _).symm

/-- **The generator is bounded below by the gap**: `√(4π² − ¼) ‖f‖² ≤ ⟨f, energy f⟩`, a real number. -/
theorem energy_lower_bound (f : F.energy.domain) :
    √(4 * Real.pi ^ 2 - 1 / 4) * ‖(f : F.space)‖ ^ 2 ≤ (⟪(f : F.space), F.energy f⟫_ℂ).re ∧
      (⟪(f : F.space), F.energy f⟫_ℂ).im = 0 :=
  gen_lower_bound F.basis F.γ F.gap_le f

theorem energy_nonneg (f : F.energy.domain) : 0 ≤ (⟪(f : F.space), F.energy f⟫_ℂ).re :=
  (by have := gap_pos; positivity : 0 ≤ √(4 * Real.pi ^ 2 - 1 / 4) * ‖(f : F.space)‖ ^ 2).trans
    (F.energy_lower_bound f).1

/-- **The spectrum of the generator** is the closure of the set of the frequencies, and lies in `[√(4π² − ¼), ∞)`. -/
theorem energy_spectrum : pmapSpectrum F.energy = closure (range fun j => (F.γ j : ℂ)) ∧
    ∀ z ∈ pmapSpectrum F.energy, z.im = 0 ∧ √(4 * Real.pi ^ 2 - 1 / 4) ≤ z.re :=
  ⟨pmapSpectrum_gen _ _, fun _ hz => pmapSpectrum_gen_subset F.basis F.γ F.gap_le hz⟩

/-! ## 4. The evolution solves the Wheeler–DeWitt equation -/

/-- `e^{−(log s)/2} e^{−iγ_j log s} = s^{−s_j}`. -/
theorem restore_phase (j : ℕ) {s : ℝ} (hs : 0 < s) :
    (Real.exp (-(Real.log s) / 2) : ℂ) * exp (-I * F.γ j * (Real.log s : ℝ)) = (s : ℂ) ^ (-F.expo j) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [cpow_def_of_ne_zero hs', ← ofReal_log hs.le, ofReal_exp, ← Complex.exp_add, expo]
  congr 1
  push_cast
  ring

theorem restore_waveFn_eq (a : ℕ →₀ ℂ) {s : ℝ} (hs : 0 < s) (z : ℂ) :
    restore (F.waveFn a) s z = F.combo (a.embDomain Function.Embedding.inl) s z := by
  rw [F.combo_apply _ subset_rfl, Finsupp.support_embDomain, Finset.sum_map, restore, waveFn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finsupp.embDomain_apply_self]
  show _ = a j * ((s : ℂ) ^ (-F.expo j) * F.ψ j z)
  rw [← F.restore_phase j hs]
  ring

/-- **The evolution of a finite combination solves the Wheeler–DeWitt equation.** For `f = ∑ a_j ψ_j`, `(U(τ) f)(z)` is the
class of the function `waveFn a τ z`, which solves `∂_τ² Φ + (hypLap − ¼) Φ = 0`; and `e^{−(log s)/2} waveFn a (log s) z`
solves `s² ∂_s² Ψ + 2 s ∂_s Ψ + hypLap Ψ = 0`, vanishes on the walls, and is `∑ a_j s^{−s_j} ψ_j(z)`. -/
theorem restore_waveFn (a : ℕ →₀ ℂ) :
    (∀ τ : ℝ, ((F.U τ (F.fin a) : H) : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => F.waveFn a τ z) ∧
    IsReduced (F.waveFn a) ∧ IsWheelerDeWitt (restore (F.waveFn a)) ∧
    ∀ s : ℝ, 0 < s → ∀ z : ℂ, restore (F.waveFn a) s z = ∑ j ∈ a.support, a j * ((s : ℂ) ^ (-F.expo j) * F.ψ j z) := by
  have hc : IsWheelerDeWitt (F.combo (a.embDomain Function.Embedding.inl)) :=
    F.solSpan_le (F.mem_solSpan.2 ⟨_, rfl⟩)
  have hr : IsReduced (F.waveFn a) := by
    have h1 := (isWheelerDeWitt_iff _).1 hc
    have e : reduce (F.combo (a.embDomain Function.Embedding.inl)) = F.waveFn a := by
      conv_rhs => rw [← reduce_restore (F.waveFn a)]
      funext τ z
      rw [reduce, reduce, F.restore_waveFn_eq a (Real.exp_pos τ)]
    rwa [e] at h1
  refine ⟨F.U_fin_ae a, hr, (restore_isWheelerDeWitt_iff _).2 hr, fun s hs z => ?_⟩
  rw [F.restore_waveFn_eq a hs, F.combo_apply _ subset_rfl, Finsupp.support_embDomain, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finsupp.embDomain_apply_self]
  rfl

/-- **The Klein–Gordon form of two evolved states is `2 ⟨f, energy g⟩`**, at every `s > 0`. -/
theorem kg_eq_inner (a b : ℕ →₀ ℂ) {s : ℝ} (hs : 0 < s) : ∃ h : F.fin b ∈ F.energy.domain,
    kg (restore (F.waveFn a)) (restore (F.waveFn b)) s = 2 * ⟪F.fin a, F.energy ⟨_, h⟩⟫_ℂ := by
  classical
  have hk : kg (restore (F.waveFn a)) (restore (F.waveFn b)) s =
      kg (F.combo (a.embDomain Function.Embedding.inl)) (F.combo (b.embDomain Function.Embedding.inl)) s := by
    have hev : ∀ᶠ t in 𝓝 s, 0 < t := lt_mem_nhds hs
    unfold kg
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    have e1 : (fun t : ℝ => restore (F.waveFn b) t z) =ᶠ[𝓝 s]
        fun t : ℝ => F.combo (b.embDomain Function.Embedding.inl) t z := by
      filter_upwards [hev] with t ht using F.restore_waveFn_eq b ht z
    have e2 : (fun t : ℝ => conj (restore (F.waveFn a) t z)) =ᶠ[𝓝 s]
        fun t : ℝ => conj (F.combo (a.embDomain Function.Embedding.inl) t z) := by
      filter_upwards [hev] with t ht
      rw [F.restore_waveFn_eq a ht z]
    simp only [e1.deriv_eq, e2.deriv_eq, F.restore_waveFn_eq a hs, F.restore_waveFn_eq b hs]
  obtain ⟨h, e⟩ := F.energy_fin b.support b
  have h0 : F.fin b ∈ F.energy.domain := by rw [fin_eq]; exact h
  have e0 : F.energy ⟨_, h0⟩ = ∑ j ∈ b.support, ((F.γ j : ℂ) * b j) • F.vecK j := by
    rw [← e]; congr 1
  refine ⟨h0, ?_⟩
  have hS1 : (a.embDomain Function.Embedding.inl).support ⊆ (a.support ∪ b.support).map (Function.Embedding.inl (β := ℕ)) := by
    rw [Finsupp.support_embDomain]
    exact Finset.map_subset_map.2 Finset.subset_union_left
  have hS2 : (b.embDomain Function.Embedding.inl).support ⊆ (a.support ∪ b.support).map (Function.Embedding.inl (β := ℕ)) := by
    rw [Finsupp.support_embDomain]
    exact Finset.map_subset_map.2 Finset.subset_union_right
  rw [hk, F.kg_combo _ _ hS1 hS2 hs, Finset.sum_map, e0, fin_eq]
  have hi : ⟪∑ j ∈ a.support, a j • F.vecK j, ∑ j ∈ b.support, ((F.γ j : ℂ) * b j) • F.vecK j⟫_ℂ =
      ∑ j ∈ a.support ∪ b.support, conj (a j) * ((F.γ j : ℂ) * b j) * (‖F.vec j‖ : ℂ) ^ 2 := by
    rw [Submodule.coe_inner, coe_sum, coe_sum,
      Finset.sum_subset (Finset.subset_union_left (s₂ := b.support)) (fun j _ hj => by
        rw [Finsupp.notMem_support_iff.1 hj, zero_smul]),
      Finset.sum_subset (s₁ := b.support) (Finset.subset_union_right (s₁ := a.support)) (fun j _ hj => by
        rw [Finsupp.notMem_support_iff.1 hj, mul_zero, zero_smul]), sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, ← mul_assoc]
      rfl
    · intro j _ hj
      rw [inner_smul_left, inner_smul_right, F.inner_vec_ne hj.symm, mul_zero, mul_zero]
    · exact fun h => absurd hi h
  rw [hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finsupp.embDomain_apply_self, Finsupp.embDomain_apply_self]
  show ((2 * F.γ j * ‖F.vec j‖ ^ 2 : ℝ) : ℂ) * _ = _
  push_cast
  ring

end WaveFamily

/-! ## 5. Probability -/

/-- **The Born measure** `|f(z)|² dμ(z)` on the tile of an element of `L²`. -/
def born (f : H) : Measure ℍ := (volume.restrict tile).withDensity fun z => ‖f z‖ₑ ^ 2

theorem born_univ (f : H) : born f univ = ‖f‖ₑ ^ 2 := by
  rw [born, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← eLpNorm_sq, Lp.enorm_def]

/-- The Born measure gives no mass to the complement of the tile. -/
theorem born_compl_tile (f : H) : born f tileᶜ = 0 :=
  withDensity_absolutelyContinuous _ _ (by
    rw [Measure.restrict_apply measurableSet_tile.compl, compl_inter_self, measure_empty])

namespace WaveFamily

variable (F : WaveFamily)

/-- **Probability**: for `f` in `K` of norm `1`, `|(U(τ) f)(z)|² dμ(z)` is a probability measure on the tile for every
`τ`. -/
theorem born_probability {f : F.space} (hf : ‖f‖ = 1) (τ : ℝ) : IsProbabilityMeasure (born (F.U τ f : H)) := by
  refine ⟨?_⟩
  have h : ‖(F.U τ f : H)‖ = 1 := ((F.U τ).norm_map f).trans hf
  rw [born_univ, ← ofReal_norm, h]
  simp

/-- States of norm `1` exist: the normalised waves. -/
theorem exists_norm_one : ∃ f : F.space, ‖f‖ = 1 := ⟨F.unitVec 0, F.unitVec_orthonormal.1 0⟩

end WaveFamily

/-! ## 6. The theorem -/

/-- **A quantum evolution of the Wheeler–DeWitt solutions on Hartnoll–Yang's table.** There are odd Hecke waves `ψ_j` of the
table with frequencies `γ_j ≥ √(4π² − ¼)`, pairwise orthogonal on the tile, such that on the closure `K` of their span in `L²`:
the operators `U(τ)`, `U(τ) ψ_j = e^{−iγ_j τ} ψ_j`, are a strongly continuous one-parameter unitary group; its generator is
self-adjoint, with spectrum in `[√(4π² − ¼), ∞)`; a finite combination evolved by `U(log s)` and multiplied by `s^{−½}` solves
the Wheeler–DeWitt equation; the Klein–Gordon form of the solutions does not depend on `s` and is positive on the
`s^{−s_j} ψ_j`; and `|(U(τ) f)(z)|² dμ(z)` is a probability measure for `‖f‖ = 1`. -/
theorem wheelerDeWitt_evolution : ∃ F : WaveFamily,
    (∀ j, √(4 * Real.pi ^ 2 - 1 / 4) ≤ F.γ j) ∧
    (∀ (τ : ℝ) (j : ℕ), F.U τ (F.vecK j) = exp (-I * F.γ j * τ) • F.vecK j) ∧
    (∀ σ τ : ℝ, F.U (σ + τ) = F.U σ * F.U τ) ∧ F.U 0 = 1 ∧ (∀ f : F.space, Continuous fun τ : ℝ => F.U τ f) ∧
    IsSelfAdjoint F.energy ∧
    (∀ f g : F.space, ∀ τ : ℝ, HasDerivAt (fun t : ℝ => F.U t f) g τ ↔
      ∃ h : F.U τ f ∈ F.energy.domain, I • g = F.energy ⟨F.U τ f, h⟩) ∧
    (∀ z ∈ pmapSpectrum F.energy, z.im = 0 ∧ √(4 * Real.pi ^ 2 - 1 / 4) ≤ z.re) ∧
    (∀ a : ℕ →₀ ℂ, (∀ τ : ℝ, ((F.U τ (F.fin a) : H) : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => F.waveFn a τ z) ∧
      IsWheelerDeWitt (restore (F.waveFn a))) ∧
    (∀ Ψ ∈ F.solSpan, ∀ Ξ ∈ F.solSpan, ∀ s t : ℝ, 0 < s → 0 < t → kg Ψ Ξ s = kg Ψ Ξ t) ∧
    (∀ Ψ ∈ F.posSpan, Ψ ≠ 0 → ∀ s : ℝ, 0 < s → (kg Ψ Ψ s).im = 0 ∧ 0 < (kg Ψ Ψ s).re) ∧
    ∀ f : F.space, ‖f‖ = 1 → ∀ τ : ℝ, IsProbabilityMeasure (born (F.U τ f : H)) := by
  obtain ⟨F⟩ := nonempty_waveFamily
  exact ⟨F, F.gap_le, F.U_wave, F.U_group.1, F.U_group.2.1, F.U_group.2.2.2.2, F.energy_isSelfAdjoint, F.schrodinger_iff,
    F.energy_spectrum.2, fun a => ⟨(F.restore_waveFn a).1, (F.restore_waveFn a).2.2.1⟩,
    fun _ h _ h' _ _ hs ht => F.kg_const h h' hs ht, fun _ h h0 _ hs => F.kg_pos h h0 hs,
    fun _ hf τ => F.born_probability hf τ⟩

end RH.GravityLaw.Evolution
