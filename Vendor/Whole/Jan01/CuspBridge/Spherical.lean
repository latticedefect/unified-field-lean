import Vendor.Whole.Jan01.CuspBridge.Gelfand

/-!
# Cusp bridge, part B5: at most one spherical line (the abstract argument)

Tom, 2027-01-01: "do the bridge", "keep going". Plan: `dag/plans/2027-01-01_cusp_bridge_plan.md`, part B5.

For a group `G` with a topology, a subgroup `H` such that every `H`-orbit in `G/H` is finite and the convolution of
bi-`H`-invariant functions is commutative (both hold for `(GL_n(K), GL_n(O))`, `SphericalGL.lean`), and OpenAI's
`σ : HilbRep G`, unitary and irreducible:

* (i) `W = fixedSub H σ`, the `H`-fixed vectors, is closed; `B g := proj_W ∘ σ(g) ∘ incl_W` on `W`.
* (iii) `T f x := ∑ᶠ y ∈ G/H, f(y) σ(y) x`; `T_comp`: `T f (T f' x) = T (conv f f') x` on `W` for `f`, `f'` supported on finitely
  many cosets; `proj_formula`: `B g w = [HgH : H]⁻¹ · T 1_{HgH} w`; `B_comm`: the `B g` commute; `B_adjoint`: `(B g)† = B g⁻¹`.
  No integration is needed: the projection is pinned by inner products with fixed vectors.
* (iv) `B_irreducible`: every closed subspace of `W` stable under all `B g` is `⊥` or `⊤`.
* (d) `scalar_of_commute`: a self-adjoint operator on `W` commuting with every `B g` is a real scalar; the proof is by
  Mathlib's continuous functional calculus: a second point in the spectrum splits off the kernel of `g(T)`, closed, stable,
  nonzero and proper.
* `spherical_line` (main): any two `H`-fixed vectors are proportional, the first nonzero.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.Langlands
open scoped InnerProductSpace ComplexConjugate ComplexStarModule

namespace RH.CuspBridge

namespace Spherical

variable {G : Type} [Group G] [TopologicalSpace G] (H : Subgroup G) (σ : HilbRep G)

/-! ## (i) Fixed vectors -/

/-- The `H`-fixed vectors. -/
def fixedSub : Submodule ℂ σ where
  carrier := {x | ∀ k ∈ H, σ.ρ k x = x}
  add_mem' {x y} hx hy k hk := by rw [map_add, hx k hk, hy k hk]
  zero_mem' k _ := map_zero _
  smul_mem' c x hx k hk := by rw [map_smul, hx k hk]

theorem mem_fixedSub {x : σ} : x ∈ fixedSub H σ ↔ ∀ k ∈ H, σ.ρ k x = x := Iff.rfl

theorem fixedSub_closed : IsClosed (fixedSub H σ : Set σ) := by
  have : (fixedSub H σ : Set σ) = ⋂ k ∈ H, {x | σ.ρ k x = x} := by
    ext x; simp only [Set.mem_iInter, Set.mem_setOf_eq]; exact Iff.rfl
  rw [this]
  exact isClosed_biInter fun k _ => isClosed_eq (σ.ρ k).continuous continuous_id

instance : CompleteSpace (fixedSub H σ) := (fixedSub_closed H σ).completeSpace_coe

theorem rho_mul_apply (g h : G) (x : σ) : σ.ρ (g * h) x = σ.ρ g (σ.ρ h x) := by
  rw [map_mul]; rfl

theorem rho_apply_inv (g : G) (x : σ) : σ.ρ g (σ.ρ g⁻¹ x) = x := by
  rw [← rho_mul_apply, mul_inv_cancel, map_one]; rfl

theorem inner_map (hU : σ.Unitary) (g : G) (x y : σ) : ⟪σ.ρ g x, σ.ρ g y⟫_ℂ = ⟪x, y⟫_ℂ := by
  let L : σ →ₗᵢ[ℂ] σ := { toLinearMap := (σ.ρ g).toLinearMap, norm_map' := hU g }
  exact L.inner_map_map x y

theorem inner_adj (hU : σ.Unitary) (g : G) (x y : σ) : ⟪σ.ρ g x, y⟫_ℂ = ⟪x, σ.ρ g⁻¹ y⟫_ℂ := by
  conv_lhs => rw [← rho_apply_inv σ g y]
  exact inner_map σ hU g x _

theorem out_apply {x : σ} (hx : x ∈ fixedSub H σ) (a : G) :
    σ.ρ (QuotientGroup.mk a : G ⧸ H).out x = σ.ρ a x := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H a
  rw [hk, rho_mul_apply, hx k k.2]

theorem smul_out (a : G) (z : G ⧸ H) : ∃ k ∈ H, (a • z).out = a * z.out * k := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H (a * z.out)
  have e : a • z = (QuotientGroup.mk (a * z.out) : G ⧸ H) := by
    conv_lhs => rw [← QuotientGroup.out_eq' z]
    rfl
  exact ⟨k, k.2, by rw [e, hk]⟩

/-! ## (iii) Hecke operators -/

/-- The Hecke operator of `f`: `T f x = ∑ᶠ y ∈ G/H, f(y) σ(y) x`. -/
def T (f : G → ℂ) (x : σ) : σ := ∑ᶠ y : G ⧸ H, f y.out • σ.ρ y.out x

/-- `f` is supported on finitely many cosets. -/
abbrev FinSupp (f : G → ℂ) : Prop := (Function.support fun y : G ⧸ H => f y.out).Finite

theorem support_smul_sub {α : Type*} (c : α → ℂ) (v : α → σ) :
    Function.support (fun y => c y • v y) ⊆ Function.support c := by
  intro y hy
  rw [Function.mem_support] at hy ⊢
  intro h
  apply hy
  rw [h, zero_smul]

theorem T_eq_sum {f : G → ℂ} (sf : FinSupp H f) (x : σ) :
    T H σ f x = ∑ y ∈ sf.toFinset, f y.out • σ.ρ y.out x :=
  finsum_eq_sum_of_support_subset _ (by rw [Set.Finite.coe_toFinset]; exact support_smul_sub σ _ _)

theorem T_smul {f : G → ℂ} (sf : FinSupp H f) (c : ℂ) (x : σ) : T H σ f (c • x) = c • T H σ f x := by
  rw [T_eq_sum H σ sf, T_eq_sum H σ sf, Finset.smul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, smul_comm]

/-- **`T f ∘ T f' = T (f ⋆ f')` on fixed vectors.** -/
theorem T_comp {f f' : G → ℂ} (hf : ∀ k ∈ H, ∀ y, f (y * k) = f y) (hf' : BiInv H f')
    (sf : FinSupp H f) (sf' : FinSupp H f') {x : σ} (hx : x ∈ fixedSub H σ) :
    T H σ f (T H σ f' x) = T H σ (conv H f f') x := by
  classical
  rw [T_eq_sum H σ sf, T_eq_sum H σ sf']
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
  have hconv : ∀ w : G ⧸ H, conv H f f' w.out =
      ∑ y ∈ sf.toFinset, f y.out * f' (y.out⁻¹ * w.out) := fun w =>
    finsum_eq_sum_of_support_subset _ (by
      rw [Set.Finite.coe_toFinset]
      intro y hy
      rw [Function.mem_support] at hy ⊢
      intro h; apply hy; rw [h, zero_mul])
  unfold T
  simp_rw [hconv, Finset.sum_smul]
  rw [finsum_sum_comm]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [← finsum_comp_equiv (MulAction.toPerm y.out : G ⧸ H ≃ G ⧸ H)]
    have key : ∀ z : G ⧸ H, (f y.out * f' (y.out⁻¹ * ((MulAction.toPerm y.out : G ⧸ H ≃ G ⧸ H) z).out)) •
        σ.ρ ((MulAction.toPerm y.out : G ⧸ H ≃ G ⧸ H) z).out x =
        (f y.out * f' z.out) • σ.ρ y.out (σ.ρ z.out x) := by
      intro z
      obtain ⟨k, hk, e⟩ := smul_out H y.out z
      rw [MulAction.toPerm_apply, e, show y.out⁻¹ * (y.out * z.out * k) = z.out * k by group,
        hf'.2 _ hk, rho_mul_apply, hx k hk, rho_mul_apply]
    simp_rw [key]
    refine (finsum_eq_sum_of_support_subset _ ?_).symm
    rw [Set.Finite.coe_toFinset]
    intro z hz
    rw [Function.mem_support] at hz ⊢
    intro h; apply hz; rw [h, mul_zero, zero_smul]
  · intro y _
    refine ((sf'.image fun z => y.out • z)).subset ?_
    intro w hw
    rw [Function.mem_support] at hw
    refine ⟨y.out⁻¹ • w, ?_, smul_inv_smul y.out w⟩
    rw [Function.mem_support]
    obtain ⟨k, hk, e⟩ := smul_out H y.out⁻¹ w
    rw [e, hf'.2 _ hk]
    intro h; apply hw; rw [h, mul_zero, zero_smul]

/-! ## The double-coset indicator and the projection -/

/-- The double coset `H g H`. -/
def dc (g : G) : Set G := {z | ∃ a ∈ H, ∃ b ∈ H, z = a * g * b}

open Classical in
/-- Its indicator. -/
def ind (g : G) (z : G) : ℂ := if z ∈ dc H g then 1 else 0

theorem ind_biInv (g : G) : BiInv H (ind H g) := by
  classical
  have key : ∀ k ∈ H, ∀ z, (z ∈ dc H g ↔ k * z ∈ dc H g) ∧ (z ∈ dc H g ↔ z * k ∈ dc H g) := by
    intro k hk z
    constructor
    · constructor
      · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨k * a, H.mul_mem hk ha, b, hb, by group⟩
      · rintro ⟨a, ha, b, hb, e⟩
        refine ⟨k⁻¹ * a, H.mul_mem (H.inv_mem hk) ha, b, hb, ?_⟩
        have hz : z = k⁻¹ * (k * z) := by group
        rw [hz, e]; group
    · constructor
      · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b * k, H.mul_mem hb hk, by group⟩
      · rintro ⟨a, ha, b, hb, e⟩
        refine ⟨a, ha, b * k⁻¹, H.mul_mem hb (H.inv_mem hk), ?_⟩
        have hz : z = z * k * k⁻¹ := by group
        rw [hz, e]; group
  refine ⟨fun k hk z => ?_, fun k hk z => ?_⟩
  · simp only [ind, ← (key k hk z).1]
  · simp only [ind, ← (key k hk z).2]

theorem mem_dc_iff (g : G) (y : G ⧸ H) : y.out ∈ dc H g ↔ y ∈ MulAction.orbit H (g : G ⧸ H) := by
  constructor
  · rintro ⟨a, ha, b, hb, e⟩
    refine ⟨⟨a, ha⟩, ?_⟩
    rw [← QuotientGroup.out_eq' y, e]
    show (QuotientGroup.mk (a * g) : G ⧸ H) = QuotientGroup.mk (a * g * b)
    rw [QuotientGroup.eq, show (a * g)⁻¹ * (a * g * b) = b by group]; exact hb
  · rintro ⟨⟨a, ha⟩, rfl⟩
    obtain ⟨k, hk, e⟩ := smul_out H a (g : G ⧸ H)
    obtain ⟨k', hk'⟩ := QuotientGroup.mk_out_eq_mul H g
    refine ⟨a, ha, k' * k, H.mul_mem k'.2 hk, ?_⟩
    show (a • (g : G ⧸ H)).out = _
    rw [e, show ((g : G ⧸ H)).out = g * k' from hk']; group

variable (hfin : ∀ g : G, (MulAction.orbit H (g : G ⧸ H)).Finite)

include hfin in
theorem ind_finSupp (g : G) : FinSupp H (ind H g) := by
  classical
  refine (hfin g).subset fun y hy => ?_
  rw [Function.mem_support] at hy
  rw [← mem_dc_iff]
  by_contra h
  exact hy (by simp [ind, h])

/-- The number of cosets in `HgH`. -/
def N (g : G) : ℕ := (hfin g).toFinset.card

include hfin in
theorem N_pos (g : G) : 0 < N H hfin g :=
  Finset.card_pos.2 ⟨_, (Set.Finite.mem_toFinset _).2 (MulAction.mem_orbit_self (g : G ⧸ H))⟩

include hfin in
theorem T_ind_eq (g : G) (x : σ) :
    T H σ (ind H g) x = ∑ y ∈ (hfin g).toFinset, σ.ρ y.out x := by
  classical
  rw [T_eq_sum H σ (ind_finSupp H hfin g)]
  have hs : (ind_finSupp H hfin g).toFinset = (hfin g).toFinset := by
    ext y
    simp only [Set.Finite.mem_toFinset, Function.mem_support, ind, ← mem_dc_iff]
    split_ifs with h <;> simp [h]
  rw [hs]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Set.Finite.mem_toFinset, ← mem_dc_iff] at hy
  simp [ind, hy]

include hfin in
theorem T_ind_mem (g : G) {x : σ} (hx : x ∈ fixedSub H σ) : T H σ (ind H g) x ∈ fixedSub H σ := by
  intro k hk
  rw [T_ind_eq H σ hfin, map_sum]
  refine Finset.sum_equiv (MulAction.toPerm (⟨k, hk⟩ : H)) (fun y => ?_) (fun y _ => ?_)
  · simp only [Set.Finite.mem_toFinset, MulAction.toPerm_apply]
    constructor
    · rintro ⟨m, rfl⟩; exact ⟨⟨k, hk⟩ * m, mul_smul _ _ _⟩
    · rintro ⟨m, hm⟩
      refine ⟨(⟨k, hk⟩ : H)⁻¹ * m, ?_⟩
      simp only at hm ⊢
      rw [mul_smul, hm, inv_smul_smul]
  · rw [MulAction.toPerm_apply]
    obtain ⟨k', hk', e⟩ := smul_out H k y
    rw [show (⟨k, hk⟩ : H) • y = k • y from rfl, e, rho_mul_apply, hx k' hk', rho_mul_apply]

include hfin in
theorem inner_T_ind (hU : σ.Unitary) (g : G) {x u : σ} (hx : x ∈ fixedSub H σ) (hu : u ∈ fixedSub H σ) :
    ⟪T H σ (ind H g) x, u⟫_ℂ = (N H hfin g : ℂ) * ⟪σ.ρ g x, u⟫_ℂ := by
  rw [T_ind_eq H σ hfin, sum_inner, N, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Set.Finite.mem_toFinset, ← mem_dc_iff] at hy
  obtain ⟨a, ha, b, hb, e⟩ := hy
  rw [e, rho_mul_apply, rho_mul_apply, hx b hb, inner_adj σ hU a, hu _ (H.inv_mem ha)]

/-- The operator `B g = proj_W ∘ σ(g)` on the fixed vectors. -/
def B (g : G) : fixedSub H σ →L[ℂ] fixedSub H σ :=
  (fixedSub H σ).orthogonalProjectionOnto ∘L (σ.ρ g ∘L (fixedSub H σ).subtypeL)

theorem B_coe (g : G) (w : fixedSub H σ) :
    (B H σ g w : σ) = (fixedSub H σ).starProjection (σ.ρ g w) := rfl

include hfin in
/-- **`B g w = [HgH : H]⁻¹ T 1_{HgH} w`.** -/
theorem proj_formula (hU : σ.Unitary) (g : G) (w : fixedSub H σ) :
    (B H σ g w : σ) = ((N H hfin g : ℂ))⁻¹ • T H σ (ind H g) w := by
  rw [B_coe]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ((fixedSub H σ).smul_mem _ (T_ind_mem H σ hfin g w.2)) fun u hu => ?_
  have hN : (N H hfin g : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (N_pos H hfin g).ne'
  rw [inner_sub_left, inner_smul_left, inner_T_ind H σ hfin hU g w.2 hu, map_inv₀, Complex.conj_natCast,
    ← mul_assoc, inv_mul_cancel₀ hN, one_mul, sub_self]

variable (hcomm : ∀ f f' : G → ℂ, BiInv H f → BiInv H f' → conv H f f' = conv H f' f)

include hfin hcomm in
/-- **The operators `B g` commute.** -/
theorem B_comm (hU : σ.Unitary) (g h : G) : B H σ g * B H σ h = B H σ h * B H σ g := by
  ext w
  simp only [ContinuousLinearMap.mul_apply]
  rw [proj_formula H σ hfin hU g, proj_formula H σ hfin hU h, proj_formula H σ hfin hU h,
    proj_formula H σ hfin hU g, T_smul H σ (ind_finSupp H hfin g), T_smul H σ (ind_finSupp H hfin h),
    T_comp H σ (ind_biInv H g).2 (ind_biInv H h) (ind_finSupp H hfin g) (ind_finSupp H hfin h) w.2,
    T_comp H σ (ind_biInv H h).2 (ind_biInv H g) (ind_finSupp H hfin h) (ind_finSupp H hfin g) w.2,
    hcomm _ _ (ind_biInv H g) (ind_biInv H h), smul_smul, smul_smul, mul_comm]

/-- **`(B g)† = B g⁻¹`.** -/
theorem B_adjoint (hU : σ.Unitary) (g : G) : B H σ g⁻¹ = ContinuousLinearMap.adjoint (B H σ g) := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [Submodule.coe_inner, Submodule.coe_inner, B_coe, B_coe, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 y.2, inner_adj σ hU, inv_inv,
    ← Submodule.starProjection_eq_self_iff.2 x.2, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 x.2]

/-! ## (iv) Irreducibility passes to the fixed vectors -/

/-- **A closed subspace of `W` stable under every `B g` is `⊥` or `⊤`.** -/
theorem B_irreducible (hI : σ.Irred) (U : Submodule ℂ (fixedSub H σ)) (hUc : IsClosed (U : Set (fixedSub H σ)))
    (hUs : ∀ g, ∀ u ∈ U, B H σ g u ∈ U) : U = ⊥ ∨ U = ⊤ := by
  by_cases h0 : U = ⊥
  · exact Or.inl h0
  right
  obtain ⟨u₀, hu₀, hne⟩ := (Submodule.ne_bot_iff U).1 h0
  let Y : Set σ := {v | ∃ g, ∃ u ∈ U, v = σ.ρ g (u : σ)}
  let S₀ : Submodule ℂ σ := Submodule.span ℂ Y
  let S : Submodule ℂ σ := S₀.topologicalClosure
  have hS₀ : ∀ h, S₀ ≤ S₀.comap (σ.ρ h : σ →ₗ[ℂ] σ) := by
    intro h
    rw [Submodule.span_le]
    rintro _ ⟨g, u, hu, rfl⟩
    exact Submodule.subset_span ⟨h * g, u, hu, by rw [rho_mul_apply]; rfl⟩
  have hstab : σ.Stable S := by
    intro h x hx
    have hle : S ≤ S.comap (σ.ρ h : σ →ₗ[ℂ] σ) :=
      Submodule.topologicalClosure_minimal _ ((hS₀ h).trans (Submodule.comap_mono S₀.le_topologicalClosure))
        (S₀.isClosed_topologicalClosure.preimage (σ.ρ h).continuous)
    exact hle hx
  rcases hI.2 S S₀.isClosed_topologicalClosure hstab with hbot | htop
  · exfalso
    have : (u₀ : σ) ∈ S := S₀.le_topologicalClosure
      (Submodule.subset_span ⟨1, u₀, hu₀, by rw [map_one]; rfl⟩)
    rw [hbot, Submodule.mem_bot] at this
    exact hne (Subtype.ext this)
  · let Φ := (fixedSub H σ).orthogonalProjectionOnto
    have hΦ : S ≤ U.comap (Φ : σ →ₗ[ℂ] fixedSub H σ) := by
      refine Submodule.topologicalClosure_minimal _ ?_ (hUc.preimage Φ.continuous)
      rw [Submodule.span_le]
      rintro _ ⟨g, u, hu, rfl⟩
      exact hUs g u hu
    rw [eq_top_iff]
    intro w _
    have hw : (w : σ) ∈ S := by rw [htop]; trivial
    have := hΦ hw
    rwa [Submodule.mem_comap, ContinuousLinearMap.coe_coe,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at this

/-! ## (d) Schur -/

noncomputable instance instCStarW : CStarAlgebra (fixedSub H σ →L[ℂ] fixedSub H σ) := inferInstance

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in

/-- **A self-adjoint operator commuting with every `B g` is a real scalar.** -/
theorem scalar_of_commute (hI : σ.Irred) (A : fixedSub H σ →L[ℂ] fixedSub H σ) (hA : IsSelfAdjoint A)
    (hc : ∀ g, Commute A (B H σ g)) : ∃ c : ℝ, A = algebraMap ℝ _ c := by
  by_cases hsub : Subsingleton (fixedSub H σ)
  · exact ⟨0, ContinuousLinearMap.ext fun x => Subsingleton.elim _ _⟩
  rw [not_subsingleton_iff_nontrivial] at hsub
  obtain ⟨c, hc0⟩ := IsSelfAdjoint.spectrum_nonempty (A := fixedSub H σ →L[ℂ] fixedSub H σ) hA
  by_cases hone : ∀ t ∈ spectrum ℝ A, t = c
  · refine ⟨c, ?_⟩
    calc A = cfc (id : ℝ → ℝ) A := (cfc_id ℝ A hA).symm
      _ = cfc (fun _ : ℝ => c) A := cfc_congr fun t ht => hone t ht
      _ = algebraMap ℝ _ c := cfc_const c A hA
  exfalso
  push_neg at hone
  obtain ⟨t, ht, htc⟩ := hone
  let m : ℝ := (t + c) / 2
  let f : ℝ → ℝ := fun x => max (x - m) 0
  let g' : ℝ → ℝ := fun x => max (m - x) 0
  have hfg : ∀ x, g' x * f x = 0 := by
    intro x
    simp only [f, g']
    rcases le_total x m with h | h
    · rw [max_eq_right (by linarith : x - m ≤ 0), mul_zero]
    · rw [max_eq_right (by linarith : m - x ≤ 0), zero_mul]
  have hf : Continuous f := by fun_prop
  have hg : Continuous g' := by fun_prop
  let R := cfc f A
  let S := cfc g' A
  have hSR : S * R = 0 := by
    simp only [S, R]
    rw [← cfc_mul g' f A hg.continuousOn hf.continuousOn]
    rw [show (fun x => g' x * f x) = fun _ => (0 : ℝ) from funext hfg]
    exact cfc_const_zero ℝ A
  -- one of `f`, `g'` is positive at `t`, the other at `c`
  have key : ∀ (φ : ℝ → ℝ) (x : ℝ), Continuous φ → x ∈ spectrum ℝ A → φ x ≠ 0 → cfc φ A ≠ 0 := by
    intro φ x hφ hx hφx h
    have h2 : cfc φ A = cfc (fun _ : ℝ => (0 : ℝ)) A := by rw [h, cfc_const_zero]
    exact hφx (eqOn_of_cfc_eq_cfc h2 hφ.continuousOn continuousOn_const hA hx)
  have hfne : ∀ x, m < x → f x ≠ 0 := fun x hx => by
    simp only [f]; rw [max_eq_left (by linarith)]; linarith
  have hgne : ∀ x, x < m → g' x ≠ 0 := fun x hx => by
    simp only [g']; rw [max_eq_left (by linarith)]; linarith
  have hRS : R ≠ 0 ∧ S ≠ 0 := by
    rcases lt_or_gt_of_ne htc with h | h
    · exact ⟨key f c hf hc0 (hfne c (by simp only [m]; linarith)),
        key g' t hg ht (hgne t (by simp only [m]; linarith))⟩
    · exact ⟨key f t hf ht (hfne t (by simp only [m]; linarith)),
        key g' c hg hc0 (hgne c (by simp only [m]; linarith))⟩
  have hSc : ∀ g, Commute S (B H σ g) := fun g => (hc g).cfc_real g'
  let U : Submodule ℂ (fixedSub H σ) := LinearMap.ker (S : fixedSub H σ →ₗ[ℂ] fixedSub H σ)
  have hUc : IsClosed (U : Set (fixedSub H σ)) := S.isClosed_ker
  have hUs : ∀ g, ∀ u ∈ U, B H σ g u ∈ U := by
    intro g u hu
    rw [LinearMap.mem_ker] at hu ⊢
    have := congrArg (fun X : fixedSub H σ →L[ℂ] fixedSub H σ => X u) (hSc g).eq
    simp only [ContinuousLinearMap.mul_apply] at this
    rw [ContinuousLinearMap.coe_coe, this]
    rw [ContinuousLinearMap.coe_coe] at hu
    rw [hu, map_zero]
  rcases B_irreducible H σ hI U hUc hUs with hbot | htop
  · apply hRS.1
    ext x
    have : R x ∈ U := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ← ContinuousLinearMap.mul_apply, hSR]; rfl
    rw [hbot, Submodule.mem_bot] at this
    rw [this]; rfl
  · apply hRS.2
    ext x
    have : x ∈ U := by rw [htop]; trivial
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at this
    rw [this]; rfl

include hfin hcomm in
/-- **Every `B g` is a scalar.** -/
theorem B_scalar (hU : σ.Unitary) (hI : σ.Irred) (g : G) : ∃ a : ℂ, ∀ w, B H σ g w = a • w := by
  set X := B H σ g
  have hstar : star X = B H σ g⁻¹ := (B_adjoint H σ hU g).symm
  have hcX : ∀ h, Commute X (B H σ h) := fun h => B_comm H σ hfin hcomm hU g h
  have hcX' : ∀ h, Commute (star X) (B H σ h) := fun h => by rw [hstar]; exact B_comm H σ hfin hcomm hU _ h
  have hsm : ∀ (c : ℂ) (Y Z : fixedSub H σ →L[ℂ] fixedSub H σ), Commute Y Z → Commute (c • Y) Z := by
    intro c Y Z hYZ
    unfold Commute SemiconjBy
    refine ContinuousLinearMap.ext fun w => ?_
    change c • Y (Z w) = Z (c • Y w)
    rw [map_smul]
    congr 1
    exact congrArg (fun T : fixedSub H σ →L[ℂ] fixedSub H σ => T w) hYZ.eq
  have hcRe : ∀ h, Commute ((ℜ X : selfAdjoint _) : fixedSub H σ →L[ℂ] fixedSub H σ) (B H σ h) := by
    intro h
    rw [realPart_apply_coe, ← Complex.coe_smul]
    exact hsm _ _ _ ((hcX h).add_left (hcX' h))
  have hcIm : ∀ h, Commute ((ℑ X : selfAdjoint _) : fixedSub H σ →L[ℂ] fixedSub H σ) (B H σ h) := by
    intro h
    rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
    exact hsm _ _ _ (hsm _ _ _ ((hcX h).sub_left (hcX' h)))
  obtain ⟨c₁, h₁⟩ := scalar_of_commute H σ hI ((ℜ X : selfAdjoint _) : fixedSub H σ →L[ℂ] fixedSub H σ) (ℜ X).2 hcRe
  obtain ⟨c₂, h₂⟩ := scalar_of_commute H σ hI ((ℑ X : selfAdjoint _) : fixedSub H σ →L[ℂ] fixedSub H σ) (ℑ X).2 hcIm
  have hX : X = (ℜ X : fixedSub H σ →L[ℂ] fixedSub H σ) + Complex.I • (ℑ X : fixedSub H σ →L[ℂ] fixedSub H σ) :=
    (realPart_add_I_smul_imaginaryPart X).symm
  refine ⟨(c₁ : ℂ) + Complex.I * c₂, fun w => ?_⟩
  rw [hX, h₁, h₂]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, Algebra.algebraMap_eq_smul_one,
    ContinuousLinearMap.one_apply, add_smul, mul_smul, Complex.coe_smul]

include hfin hcomm in
/-- **At most one spherical line.** For `σ` unitary and irreducible, any two `H`-fixed vectors are proportional. -/
theorem spherical_line (hU : σ.Unitary) (hI : σ.Irred) {u w : σ} (hu : ∀ k ∈ H, σ.ρ k u = u)
    (hw : ∀ k ∈ H, σ.ρ k w = w) (hne : u ≠ 0) : ∃ a : ℂ, w = a • u := by
  let uW : fixedSub H σ := ⟨u, hu⟩
  let wW : fixedSub H σ := ⟨w, hw⟩
  let L : Submodule ℂ (fixedSub H σ) := Submodule.span ℂ {uW}
  have hLc : IsClosed (L : Set (fixedSub H σ)) := Submodule.closed_of_finiteDimensional L
  have hLs : ∀ g, ∀ v ∈ L, B H σ g v ∈ L := by
    intro g v hv
    obtain ⟨a, ha⟩ := B_scalar H σ hfin hcomm hU hI g
    rw [ha]; exact L.smul_mem _ hv
  rcases B_irreducible H σ hI L hLc hLs with hbot | htop
  · exfalso
    have : uW ∈ L := Submodule.mem_span_singleton_self uW
    rw [hbot, Submodule.mem_bot] at this
    exact hne (congrArg Subtype.val this)
  · have : wW ∈ L := by rw [htop]; trivial
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨a, (congrArg Subtype.val ha).symm⟩

end Spherical

end RH.CuspBridge

#print axioms RH.CuspBridge.Spherical.T_comp
#print axioms RH.CuspBridge.Spherical.proj_formula
#print axioms RH.CuspBridge.Spherical.B_comm
#print axioms RH.CuspBridge.Spherical.B_adjoint
#print axioms RH.CuspBridge.Spherical.B_irreducible
#print axioms RH.CuspBridge.Spherical.scalar_of_commute
#print axioms RH.CuspBridge.Spherical.spherical_line
