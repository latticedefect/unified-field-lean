import Mathlib

/-!
# The flow fixes the thermal state

Tom, 2026-12-31: "do all of it". The structure is that of Emad Mostaque's CASCADE (`Physics/Thermal/Boundary.lean`, `kms_iff`), for his field of fermions; here it is for any levels.

**In plain words.** Heat and time are one thing: if a system moves with the energies `E i` and is in heat balance with its own motion at the temperature `1/β`, it is in the thermal state `e^{−βE}/Z`, and in no other. There is such a state exactly when `Z = ∑ e^{−βE}` is finite.

* `Clock`: unitary operators that turn the basis vector `e i` at the rate `E i`. `NState`: a state whose weights on the basis add up to `1`.
* `Kms`: the condition of Kubo, Martin and Schwinger: `t ↦ φ(a α_t(b))` continues to a bounded analytic function on the strip `0 < Im z < β`, whose values on the other edge are `φ(α_t(b) a)`.
* `zero_of_edge`: a bounded analytic function on the strip that vanishes on one edge is zero.
* `Kms.balance`: heat balance for each jump between two levels.
* **`Kms.hasSum`**: a state in heat balance is known from its weights on the levels.

The theorem itself is `kms_iff` in `Thermal.lean`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ThermalFlow

open Set Filter Complex

open scoped Topology InnerProductSpace ComplexOrder

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The jump from the level `j` to the level `i`. -/
def jump (e : HilbertBasis ι ℂ H) (i j : ι) : (H →L[ℂ] H) := InnerProductSpace.rankOne ℂ (e i) (e j)

/-- **The clock**: every basis vector turns at the rate of its energy. -/
def Clock (e : HilbertBasis ι ℂ H) (E : ι → ℝ) (U : ℝ → H ≃ₗᵢ[ℂ] H) : Prop := ∀ t i, U t (e i) = exp (I * t * E i) • e i

/-- An observable after the time `t`. -/
def flow (U : ℝ → H ≃ₗᵢ[ℂ] H) (t : ℝ) (b : (H →L[ℂ] H)) : (H →L[ℂ] H) := (U t : H →L[ℂ] H) * b * ((U t).symm : H →L[ℂ] H)

/-- **A state** that lives on the basis: positive, `1` on the identity, and its weights on the levels add up to `1`. -/
structure NState (e : HilbertBasis ι ℂ H) (φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ) : Prop where
  pos : ∀ a : (H →L[ℂ] H), 0 ≤ φ (star a * a)
  one : φ 1 = 1
  normal : HasSum (fun i => φ (jump e i i)) 1

/-- **Heat balance with the flow at the inverse temperature `β`.** -/
def Kms (U : ℝ → H ≃ₗᵢ[ℂ] H) (β : ℝ) (φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ) : Prop := ∀ a b : (H →L[ℂ] H), ∃ F : ℂ → ℂ, ContinuousOn F {z | z.im ∈ Icc 0 β} ∧ DifferentiableOn ℂ F {z | z.im ∈ Ioo 0 β} ∧
  (∃ C, ∀ z : ℂ, z.im ∈ Icc 0 β → ‖F z‖ ≤ C) ∧ ∀ t : ℝ, F t = φ (a * flow U t b) ∧ F (t + β * I) = φ (flow U t b * a)

/-! ## 1. The jumps -/

section jumps
variable (e : HilbertBasis ι ℂ H)

theorem jump_apply (i j : ι) (x : H) : jump e i j x = ⟪e j, x⟫_ℂ • e i := by simp [jump]

theorem inner_e [DecidableEq ι] (i j : ι) : ⟪e i, e j⟫_ℂ = if i = j then 1 else 0 := orthonormal_iff_ite.1 e.orthonormal i j

theorem jump_mul_jump (i j k : ι) : jump e i j * jump e j k = jump e i k := by
  classical
  ext x; simp [jump_apply, e.orthonormal.1]

theorem jump_mul_jump_ne {i j k l : ι} (h : j ≠ k) : jump e i j * jump e k l = 0 := by
  classical
  ext x; simp [jump_apply, inner_e, mul_apply_eq_comp, h]

theorem star_jump (i j : ι) : star (jump e i j) = jump e j i := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
  rw [jump_apply, jump_apply, inner_smul_left, inner_smul_right, inner_conj_symm]; ring

theorem jump_mul_mul (i : ι) (b : (H →L[ℂ] H)) : jump e i i * b * jump e i i = ⟪e i, b (e i)⟫_ℂ • jump e i i := by
  ext x; simp [jump_apply, mul_apply_eq_comp, smul_smul, mul_comm]

end jumps

/-! ## 2. Zero on one edge -/

/-- **A bounded analytic function on a strip that is zero on one edge is zero on the whole strip.** -/
theorem zero_of_edge {β : ℝ} (hβ : 0 < β) {F : ℂ → ℂ} (hc : ContinuousOn F {z | z.im ∈ Icc 0 β}) (hd : DifferentiableOn ℂ F {z | z.im ∈ Ioo 0 β}) {C : ℝ}
    (hC : ∀ z : ℂ, z.im ∈ Icc 0 β → ‖F z‖ ≤ C) (h0 : ∀ t : ℝ, F t = 0) : ∀ z : ℂ, z.im ∈ Icc 0 β → F z = 0 := by
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun w => I * β * w := ⟨_, rfl⟩
  have gi : ∀ w, (g w).im = β * w.re := fun w => by rw [hg]; simp
  have cg : Continuous g := by rw [hg]; fun_prop
  have m1 : ∀ w : ℂ, w.re ∈ Icc (0 : ℝ) 1 → (g w).im ∈ Icc 0 β := fun w hw => by rw [gi]; exact ⟨mul_nonneg hβ.le hw.1, by nlinarith [hw.2]⟩
  have m2 : ∀ w : ℂ, w.re ∈ Ioo (0 : ℝ) 1 → (g w).im ∈ Ioo 0 β := fun w hw => by rw [gi]; exact ⟨mul_pos hβ hw.1, by nlinarith [hw.2]⟩
  have hcl : closure (HadamardThreeLines.verticalStrip 0 1) ⊆ HadamardThreeLines.verticalClosedStrip 0 1 :=
    closure_minimal (fun w hw => Ioo_subset_Icc_self hw) (isClosed_Icc.preimage continuous_re)
  have hdc : DiffContOnCl ℂ (F ∘ g) (HadamardThreeLines.verticalStrip 0 1) :=
    ⟨hd.comp (by rw [hg]; fun_prop) fun w hw => m2 w hw, hc.comp cg.continuousOn fun w hw => m1 w (hcl hw)⟩
  have inner : ∀ w : ℂ, w.re ∈ Ico (0 : ℝ) 1 → F (g w) = 0 := fun w hw => by
    have h := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' (F ∘ g) (z := w) (a := 0) (b := C) (Ico_subset_Icc_self hw) hdc
      ⟨C, by rintro _ ⟨v, hv, rfl⟩; exact hC _ (m1 v hv)⟩ (fun v hv => by
        have hv : v.re = 0 := hv
        have e : g v = ((-(β * v.im) : ℝ) : ℂ) := by rw [hg]; apply Complex.ext <;> simp [hv]
        rw [Function.comp_apply, e, h0, norm_zero]) (fun v hv => by
        have hv : v.re = 1 := hv
        exact hC _ (m1 v ⟨by rw [hv]; norm_num, hv.le⟩))
    rw [Real.zero_rpow (by linarith [hw.2]), zero_mul] at h
    exact norm_le_zero_iff.1 h
  intro z hz
  have gz : g (z / (I * β)) = z := by
    have : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    rw [hg]; field_simp
  rcases hz.2.lt_or_eq with h | h
  · rw [← gz]
    refine inner _ ?_
    have e := gi (z / (I * β))
    rw [gz] at e
    exact ⟨by by_contra hn; nlinarith [hz.1, not_le.1 hn], by by_contra hn; nlinarith [not_lt.1 hn]⟩
  · -- the other edge, by continuity
    have hl : Tendsto (fun s : ℝ => F (z - s * I)) (𝓝[>] 0) (𝓝 (F z)) := by
      have h1 : Tendsto (fun s : ℝ => z - s * I) (𝓝[>] 0) (𝓝[{z | z.im ∈ Icc 0 β}] z) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Continuous fun s : ℝ => z - s * I := by fun_prop
          have := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
          simpa using this
        · filter_upwards [Ioo_mem_nhdsGT hβ] with s hs
          show (z - s * I).im ∈ Icc 0 β
          simp only [sub_im, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_one, mul_zero, add_zero]
          exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
      exact (hc z hz).tendsto.comp h1
    refine tendsto_nhds_unique hl (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hβ] with s hs
    have hs' : (z - s * I).im = β - s := by simp [h]
    have gz' : g ((z - s * I) / (I * β)) = z - s * I := by
      have : (β : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
      rw [hg]; field_simp
    have e := gi ((z - s * I) / (I * β))
    rw [gz', hs'] at e
    rw [← gz', inner _ ⟨by by_contra hn; nlinarith [hs.2, not_le.1 hn], by by_contra hn; nlinarith [hs.1, not_lt.1 hn]⟩]

/-! ## 3. Heat balance fixes the state -/

section unique
variable {e : HilbertBasis ι ℂ H} {E : ι → ℝ} {U : ℝ → H ≃ₗᵢ[ℂ] H} {β : ℝ} {φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ}

theorem Clock.symm_apply (hU : Clock e E U) (t : ℝ) (i : ι) : (U t).symm (e i) = exp (-(I * t * E i)) • e i := by
  rw [LinearIsometryEquiv.symm_apply_eq, map_smul, hU, smul_smul, ← Complex.exp_add]; simp

/-- A jump turns at the difference of the two energies. -/
theorem Clock.flow_jump (hU : Clock e E U) (t : ℝ) (i j : ι) : flow U t (jump e i j) = exp (I * t * (E i - E j)) • jump e i j := by
  ext x
  have h1 : ⟪e j, (U t).symm x⟫_ℂ = exp (-(I * t * E j)) * ⟪e j, x⟫_ℂ := by
    rw [← LinearIsometryEquiv.inner_map_map (U t), LinearIsometryEquiv.apply_symm_apply, hU, inner_smul_left, ← Complex.exp_conj]
    congr 2; simp
  simp only [flow, mul_apply_eq_comp, jump_apply, smul_apply, LinearIsometryEquiv.coe_coe'', LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe, map_smul]
  rw [h1, hU]
  rw [smul_smul, smul_smul, mul_right_comm, ← Complex.exp_add]
  congr 2; ring_nf

/-- **Heat balance for each jump.** -/
theorem Kms.balance (hU : Clock e E U) (hβ : 0 < β) (h : Kms U β φ) (i j : ι) (a : (H →L[ℂ] H)) : φ (jump e i j * a) = exp (-(β * (E i - E j))) * φ (a * jump e i j) := by
  obtain ⟨F, hc, hd, ⟨C, hC⟩, hF⟩ := h a (jump e i j)
  obtain ⟨c, hcd⟩ : ∃ c, c = φ (a * jump e i j) := ⟨_, rfl⟩
  have f0 : ∀ t : ℝ, F t = exp (I * t * (E i - E j)) * c := fun t => by rw [(hF t).1, hU.flow_jump, mul_smul_comm, map_smul, smul_eq_mul, hcd]
  have bd : ∀ z : ℂ, z.im ∈ Icc 0 β → ‖exp (I * z * (E i - E j))‖ ≤ Real.exp (β * |E i - E j|) := fun z hz => by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have e1 : (I * z * ((E i : ℂ) - E j)).re = -(z.im * (E i - E j)) := by simp [mul_re, sub_re, sub_im]
    rw [e1]
    calc -(z.im * (E i - E j)) ≤ |z.im * (E i - E j)| := neg_le_abs _
      _ = z.im * |E i - E j| := by rw [abs_mul, abs_of_nonneg hz.1]
      _ ≤ _ := mul_le_mul_of_nonneg_right hz.2 (abs_nonneg _)
  have key := zero_of_edge hβ (F := fun z => F z - exp (I * z * (E i - E j)) * c) (hc.sub (by fun_prop)) (hd.sub (by fun_prop)) (C := C + Real.exp (β * |E i - E j|) * ‖c‖)
    (fun z hz => (norm_sub_le _ _).trans (add_le_add (hC z hz) (by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (bd z hz) (norm_nonneg _)))) (fun t => by simp [f0]) (β * I) (by simp [hβ.le])
  have h1 := (hF 0).2
  rw [hU.flow_jump, smul_mul_assoc, map_smul] at h1
  simp only [ofReal_zero, mul_zero, zero_mul, zero_add, Complex.exp_zero, one_smul] at h1
  rw [← h1, sub_eq_zero.1 key, ← hcd]
  congr 2
  linear_combination (β * ((E i : ℂ) - E j)) * I_mul_I

theorem NState.cs (hφ : NState e φ) (a b : (H →L[ℂ] H)) : ‖φ (star a * b)‖ ^ 2 ≤ (φ (star a * a)).re * (φ (star b * b)).re := by
  have hp : ∀ a : (H →L[ℂ] H), 0 ≤ (φ (star a * a)).re ∧ (φ (star a * a)).im = 0 := fun a => by
    have := Complex.nonneg_iff.1 (hφ.pos a); exact ⟨this.1, this.2.symm⟩
  have hs : ∀ a b : (H →L[ℂ] H), (starRingEnd ℂ) (φ (star b * a)) = φ (star a * b) := fun a b => by
    have h1 := (hp (a + b)).2
    have h2 := (hp (a + I • b)).2
    have e1 : star (a + b) * (a + b) = star a * a + star b * b + (star a * b + star b * a) := by rw [star_add]; noncomm_ring
    have e2 : star (a + I • b) * (a + I • b) = star a * a + star b * b + (I • (star a * b) - I • (star b * a)) := by
      rw [star_add, star_smul, add_mul, mul_add, mul_add, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.star_def, conj_I, neg_mul, I_mul_I, neg_neg, one_smul, neg_smul]; abel
    rw [e1] at h1
    rw [e2] at h2
    simp only [map_add, map_sub, map_smul, smul_eq_mul, add_im, sub_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, (hp a).2, (hp b).2] at h1 h2
    apply Complex.ext
    · rw [conj_re]; linarith
    · rw [conj_im]; linarith
  let c : PreInnerProductSpace.Core ℂ (H →L[ℂ] H) :=
    { inner := fun a b => φ (star a * b)
      conj_inner_symm := fun a b => hs a b
      re_inner_nonneg := fun a => (hp a).1
      add_left := fun a b d => by show φ _ = φ _ + φ _; rw [star_add, add_mul, map_add]
      smul_left := fun a b r => by show φ _ = _ * φ _; rw [star_smul, smul_mul_assoc, map_smul]; rfl }
  have h := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ (H →L[ℂ] H) _ _ _ c a b
  have h' : ‖φ (star a * b)‖ * ‖φ (star b * a)‖ ≤ (φ (star a * a)).re * (φ (star b * b)).re := h
  rw [← hs a b, norm_conj] at h' ⊢
  rw [sq]; exact h'

/-- The weights of a state in heat balance. -/
theorem Kms.weight (hU : Clock e E U) (hβ : 0 < β) (h : Kms U β φ) (i j : ι) : φ (jump e i i) = exp (-(β * (E i - E j))) * φ (jump e j j) := by
  have := h.balance hU hβ i j (jump e j i)
  rwa [jump_mul_jump, jump_mul_jump] at this

/-- **A state in heat balance is known from its weights.** -/
theorem Kms.hasSum (hU : Clock e E U) (hβ : 0 < β) (hφ : NState e φ) (h : Kms U β φ) (b : (H →L[ℂ] H)) : HasSum (fun i => φ (jump e i i) * ⟪e i, b (e i)⟫_ℂ) (φ b) := by
  classical
  have h1 : ∀ i, φ (jump e i i * b) = φ (jump e i i) * ⟪e i, b (e i)⟫_ℂ := fun i => by
    have h2 := h.balance hU hβ i i (jump e i i * b)
    rw [sub_self, mul_zero, neg_zero, Complex.exp_zero, one_mul, ← mul_assoc, jump_mul_jump, jump_mul_mul, map_smul, smul_eq_mul] at h2
    rw [h2, mul_comm]
  have h3 : ∀ s : Finset ι, star (1 - ∑ i ∈ s, jump e i i) = 1 - ∑ i ∈ s, jump e i i := fun s => by rw [star_sub, star_one, star_sum]; simp only [star_jump]
  have h4 : ∀ s : Finset ι, (∑ i ∈ s, jump e i i) * (∑ i ∈ s, jump e i i) = ∑ i ∈ s, jump e i i := fun s => by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => jump_mul_jump_ne e hj.symm) fun hn => absurd hi hn, jump_mul_jump]
  have h5 : ∀ s : Finset ι, ‖φ b - ∑ i ∈ s, φ (jump e i i) * ⟪e i, b (e i)⟫_ℂ‖ ^ 2 ≤ (1 - ∑ i ∈ s, φ (jump e i i)).re * (φ (star b * b)).re := fun s => by
    have h6 := hφ.cs (1 - ∑ i ∈ s, jump e i i) b
    rw [h3] at h6
    have e1 : (1 - ∑ i ∈ s, jump e i i) * (1 - ∑ i ∈ s, jump e i i) = 1 - ∑ i ∈ s, jump e i i := by
      rw [mul_sub, mul_one, sub_mul, one_mul, h4, sub_self, sub_zero]
    rw [e1, sub_mul, one_mul, Finset.sum_mul, map_sub, map_sub, map_sum, map_sum, hφ.one] at h6
    simpa only [h1] using h6
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  have h7 : Tendsto (fun s : Finset ι => (1 - ∑ i ∈ s, φ (jump e i i)).re * (φ (star b * b)).re) atTop (𝓝 0) := by
    have := ((continuous_re.tendsto _).comp (tendsto_const_nhds.sub hφ.normal : Tendsto (fun s : Finset ι => 1 - ∑ i ∈ s, φ (jump e i i)) atTop (𝓝 (1 - 1)))).mul_const (φ (star b * b)).re
    simpa using this
  have h8 := (Real.continuous_sqrt.tendsto 0).comp h7
  rw [Real.sqrt_zero] at h8
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) h8
  rw [norm_sub_rev]
  exact Real.le_sqrt_of_sq_le (h5 s)

end unique

end RH.ThermalFlow

#print axioms RH.ThermalFlow.zero_of_edge
#print axioms RH.ThermalFlow.Kms.hasSum
