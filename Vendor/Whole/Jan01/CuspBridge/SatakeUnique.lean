import Vendor.Whole.Jan01.CuspBridge.Component

/-!
# Cusp bridge, part B6: one irreducible unitary representation has one Satake parameter at each finite place

Tom, 2027-01-01: "do the bridge", "keep going". Plan: `dag/plans/2027-01-01_cusp_bridge_plan.md`, route B6.

For OpenAI's `Atlas C n` with `Sound`, a unitary, topologically irreducible `π : Global C n` and a finite place `v`
(namespace `RH.CuspBridge.SatakeUnique`):

* `cell_scalar`: on the whole closed subspace `π^{K_v}` of `A.single v (A.K v)`-fixed vectors, every minuscule cell
  operator `T_r = ∑_{W : Satake.Cell n K_v r} π(A.single v W.rep)` acts by one scalar.
* `satakeMatch_unique` (main): `A.SatakeMatch π v a` and `A.SatakeMatch π v b` give `a = b`.

The argument. Write `P` for the projection onto `π^{K_v}` and `B g = P π(A.single v g)` (the local `B` of `Spherical.lean`,
for `locRep`). Every global `g` is `A.single v p · g'` with `g'` commuting with `A.single v (GL_n(K_v))`
(`decomp`); such `g'` preserve `π^{K_v}` and commute with `P` (`proj_comm`). Hence a closed subspace of `π^{K_v}` stable
under every `B p` and every `π(g')` is `⊥` or `⊤`, by the irreducibility of `π` (`fam_irred`). Each `B p` commutes with
this family (Gelfand's commutativity for the `B p`, `Spherical.B_comm`, with `spherical_hecke_comm`), and so does its
adjoint `B p⁻¹` (`Spherical.B_adjoint`); Schur's lemma in its continuous-functional-calculus form
(`scalar_of_commute_fam`, `scalar_of_commute_star`: the proof of `Spherical.scalar_of_commute` for a family of operators)
makes `B p` a scalar on `π^{K_v}`. The cell sum is `[K t_r K : K] · B t_r` on `π^{K_v}` (`openai_cell_sum`,
`Spherical.T_ind_eq`, `Spherical.proj_formula`). A component's spherical vector, pushed into `π` by its embedding, is a
nonzero vector of `π^{K_v}` with cell eigenvalues `√q^{r(n−r)} e_r(a)` (`push_spherical`); so `e_r(a) = e_r(b)` for
`r ≤ n`, and with `card a = card b = n` the monic polynomials `∏ (X + z)` agree, hence so do their roots
(`eq_of_esymm`, as in Alpöge's `eq_of_satEig_eq`).

Reused: `Spherical.B`, `B_comm`, `B_adjoint`, `proj_formula`, `T_ind_eq`, `inner_adj`, `rho_mul_apply` (Spherical.lean);
`spherical_hecke_comm` (Gelfand.lean); `orbit_finite` (SphericalGL.lean); `openai_cell_sum`, `mem_K0_iff` (HeckeCells.lean);
`locRep`, `eq_of_project` (Component.lean). No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open scoped InnerProductSpace ComplexStarModule

namespace RH.CuspBridge

namespace SatakeUnique

open Spherical

/-! ## 1. Schur's lemma for a family of operators -/

section schur

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A family of operators with no closed invariant subspaces but `⊥` and `⊤`. -/
def IrrFam (S : Set (E →L[ℂ] E)) : Prop :=
  ∀ U : Submodule ℂ E, IsClosed (U : Set E) → (∀ T ∈ S, ∀ u ∈ U, T u ∈ U) → U = ⊥ ∨ U = ⊤

noncomputable instance instCStarE : CStarAlgebra (E →L[ℂ] E) := inferInstance

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
/-- **A self-adjoint operator commuting with an irreducible family is a real scalar.** -/
theorem scalar_of_commute_fam {S : Set (E →L[ℂ] E)} (hS : IrrFam S) (X : E →L[ℂ] E) (hX : IsSelfAdjoint X)
    (hc : ∀ T ∈ S, Commute X T) : ∃ c : ℝ, X = algebraMap ℝ _ c := by
  by_cases hsub : Subsingleton E
  · exact ⟨0, ContinuousLinearMap.ext fun x => Subsingleton.elim _ _⟩
  rw [not_subsingleton_iff_nontrivial] at hsub
  obtain ⟨c, hc0⟩ := IsSelfAdjoint.spectrum_nonempty (A := E →L[ℂ] E) hX
  by_cases hone : ∀ t ∈ spectrum ℝ X, t = c
  · refine ⟨c, ?_⟩
    calc X = cfc (id : ℝ → ℝ) X := (cfc_id ℝ X hX).symm
      _ = cfc (fun _ : ℝ => c) X := cfc_congr fun t ht => hone t ht
      _ = algebraMap ℝ _ c := cfc_const c X hX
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
  let R := cfc f X
  let Sg := cfc g' X
  have hSR : Sg * R = 0 := by
    simp only [Sg, R]
    rw [← cfc_mul g' f X hg.continuousOn hf.continuousOn]
    rw [show (fun x => g' x * f x) = fun _ => (0 : ℝ) from funext hfg]
    exact cfc_const_zero ℝ X
  have key : ∀ (φ : ℝ → ℝ) (x : ℝ), Continuous φ → x ∈ spectrum ℝ X → φ x ≠ 0 → cfc φ X ≠ 0 := by
    intro φ x hφ hx hφx h
    have h2 : cfc φ X = cfc (fun _ : ℝ => (0 : ℝ)) X := by rw [h, cfc_const_zero]
    exact hφx (eqOn_of_cfc_eq_cfc h2 hφ.continuousOn continuousOn_const hX hx)
  have hfne : ∀ x, m < x → f x ≠ 0 := fun x hx => by
    simp only [f]; rw [max_eq_left (by linarith)]; linarith
  have hgne : ∀ x, x < m → g' x ≠ 0 := fun x hx => by
    simp only [g']; rw [max_eq_left (by linarith)]; linarith
  have hRS : R ≠ 0 ∧ Sg ≠ 0 := by
    rcases lt_or_gt_of_ne htc with h | h
    · exact ⟨key f c hf hc0 (hfne c (by simp only [m]; linarith)),
        key g' t hg ht (hgne t (by simp only [m]; linarith))⟩
    · exact ⟨key f t hf ht (hfne t (by simp only [m]; linarith)),
        key g' c hg hc0 (hgne c (by simp only [m]; linarith))⟩
  have hSc : ∀ T ∈ S, Commute Sg T := fun T hT => (hc T hT).cfc_real g'
  let U : Submodule ℂ E := LinearMap.ker (Sg : E →ₗ[ℂ] E)
  have hUc : IsClosed (U : Set E) := Sg.isClosed_ker
  have hUs : ∀ T ∈ S, ∀ u ∈ U, T u ∈ U := by
    intro T hT u hu
    rw [LinearMap.mem_ker] at hu ⊢
    have := congrArg (fun Y : E →L[ℂ] E => Y u) (hSc T hT).eq
    simp only [ContinuousLinearMap.mul_apply] at this
    rw [ContinuousLinearMap.coe_coe, this]
    rw [ContinuousLinearMap.coe_coe] at hu
    rw [hu, map_zero]
  rcases hS U hUc hUs with hbot | htop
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

/-- **An operator commuting, with its adjoint, with an irreducible family is a scalar.** -/
theorem scalar_of_commute_star {S : Set (E →L[ℂ] E)} (hS : IrrFam S) (X : E →L[ℂ] E)
    (hcX : ∀ T ∈ S, Commute X T) (hcX' : ∀ T ∈ S, Commute (star X) T) : ∃ a : ℂ, ∀ w, X w = a • w := by
  have hsm : ∀ (c : ℂ) (Y Z : E →L[ℂ] E), Commute Y Z → Commute (c • Y) Z := by
    intro c Y Z hYZ
    unfold Commute SemiconjBy
    refine ContinuousLinearMap.ext fun w => ?_
    change c • Y (Z w) = Z (c • Y w)
    rw [map_smul]
    congr 1
    exact congrArg (fun T : E →L[ℂ] E => T w) hYZ.eq
  have hcRe : ∀ T ∈ S, Commute ((ℜ X : selfAdjoint _) : E →L[ℂ] E) T := by
    intro T hT
    rw [realPart_apply_coe, ← Complex.coe_smul]
    exact hsm _ _ _ ((hcX T hT).add_left (hcX' T hT))
  have hcIm : ∀ T ∈ S, Commute ((ℑ X : selfAdjoint _) : E →L[ℂ] E) T := by
    intro T hT
    rw [imaginaryPart_apply_coe, ← Complex.coe_smul]
    exact hsm _ _ _ (hsm _ _ _ ((hcX T hT).sub_left (hcX' T hT)))
  obtain ⟨c₁, h₁⟩ := scalar_of_commute_fam hS ((ℜ X : selfAdjoint _) : E →L[ℂ] E) (ℜ X).2 hcRe
  obtain ⟨c₂, h₂⟩ := scalar_of_commute_fam hS ((ℑ X : selfAdjoint _) : E →L[ℂ] E) (ℑ X).2 hcIm
  have hX : X = (ℜ X : E →L[ℂ] E) + Complex.I • (ℑ X : E →L[ℂ] E) :=
    (realPart_add_I_smul_imaginaryPart X).symm
  refine ⟨(c₁ : ℂ) + Complex.I * c₂, fun w => ?_⟩
  rw [hX, h₁, h₂]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, Algebra.algebraMap_eq_smul_one,
    ContinuousLinearMap.one_apply, add_smul, mul_smul, Complex.coe_smul]

end schur

/-! ## 2. Multisets with the same elementary symmetric functions -/

/-- **Two multisets of size `n` with the same `e_r`, `r ≤ n`, are equal.** -/
theorem eq_of_esymm {n : ℕ} {a b : Multiset ℂ} (ha : a.card = n) (hb : b.card = n)
    (h : ∀ r ≤ n, a.esymm r = b.esymm r) : a = b := by
  have h2 : (a.map fun r => Polynomial.X + Polynomial.C r).prod =
      (b.map fun r => Polynomial.X + Polynomial.C r).prod := by
    rw [Multiset.prod_X_add_C_eq_sum_esymm, Multiset.prod_X_add_C_eq_sum_esymm, ha, hb]
    exact Finset.sum_congr rfl fun j hj => by rw [h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
  have h3 : ∀ s : Multiset ℂ, (s.map fun r => Polynomial.X + Polynomial.C r).prod.roots = s.map fun z => -z := by
    intro s
    rw [← Polynomial.roots_multiset_prod_X_sub_C (s.map fun z => -z)]
    simp [Multiset.map_map]
  have h4 := congrArg Polynomial.roots h2
  rw [h3, h3] at h4
  exact Multiset.map_injective neg_injective h4

/-! ## 3. The global family on `π^{K_v}` -/

section glob

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ} (A : Atlas C n) (hA : A.Sound)
  (v : FinPlace F) (π : Global C n)

/-- `g` commutes with the image of `A.single v`. -/
def Away (g : MGL n (Adeles C)) : Prop := ∀ k : MGL n (C.K v.toPlace), Commute g (A.single v k)

variable {A v} in
theorem Away.inv {g : MGL n (Adeles C)} (hg : Away A v g) : Away A v g⁻¹ := fun k => (hg k).inv_left

include hA in
/-- **Every global `g` is `A.single v p · g'` with `g'` away from `v`.** -/
theorem decomp (g : MGL n (Adeles C)) :
    ∃ p : MGL n (C.K v.toPlace), ∃ g', Away A v g' ∧ g = A.single v p * g' := by
  set p := Atlas.projectMatrix C v.toPlace g
  refine ⟨p, (A.single v p)⁻¹ * g, fun k => ?_, by group⟩
  refine eq_of_project A hA _ _ fun w => ?_
  simp only [map_mul, map_inv]
  by_cases hw : w = v.toPlace
  · subst hw
    rw [(hA.single _ _).1, (hA.single _ _).1, inv_mul_cancel, one_mul, mul_one]
  · rw [(hA.single _ _).2 w hw, (hA.single _ _).2 w hw, inv_one, one_mul, one_mul, mul_one]

/-- `π` on the carrier of its local representation at `v`. -/
abbrev piv : Global C n where
  V := (locRep A hA v π).V
  ρ := π.ρ
  continuous_ρ := π.continuous_ρ

theorem piv_unitary (hU : π.Unitary) : (piv A hA v π).Unitary := fun g x => hU g x

theorem piv_irred (hI : π.Irred) : (piv A hA v π).Irred := ⟨hI.1, fun S hS hst => hI.2 S hS hst⟩

theorem piv_single (p : MGL n (C.K v.toPlace)) (x : (locRep A hA v π).V) :
    (piv A hA v π).ρ (A.single v p) x = (locRep A hA v π).ρ p x := rfl

/-- The `A.K v`-fixed vectors of `π`, as fixed vectors of the local representation. -/
abbrev Wv : Submodule ℂ (locRep A hA v π).V := fixedSub (A.K v) (locRep A hA v π)

theorem away_mem {g : MGL n (Adeles C)} (hg : Away A v g) {w : (locRep A hA v π).V} (hw : w ∈ Wv A hA v π) :
    (piv A hA v π).ρ g w ∈ Wv A hA v π := by
  intro k hk
  rw [← piv_single, ← rho_mul_apply (piv A hA v π), ← (hg k).eq, rho_mul_apply (piv A hA v π), piv_single]
  exact congrArg ((piv A hA v π).ρ g) (hw k hk)

/-- **`π(g')` commutes with the projection onto `π^{K_v}`**, for `g'` away from `v`. -/
theorem proj_comm (hU : π.Unitary) {g : MGL n (Adeles C)} (hg : Away A v g) (z : (locRep A hA v π).V) :
    (Wv A hA v π).starProjection ((piv A hA v π).ρ g z) =
      (piv A hA v π).ρ g ((Wv A hA v π).starProjection z) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (away_mem A hA v π hg ((Wv A hA v π).starProjection_apply_mem z)) fun w hw => ?_
  rw [← map_sub, inner_adj (piv A hA v π) (piv_unitary A hA v π hU) g]
  exact Submodule.inner_left_of_mem_orthogonal (away_mem A hA v π hg.inv hw)
    ((Wv A hA v π).sub_starProjection_mem_orthogonal z)

/-- `π(g')` on `π^{K_v}`, for `g'` away from `v`. -/
def Om (g : MGL n (Adeles C)) (hg : Away A v g) : Wv A hA v π →L[ℂ] Wv A hA v π :=
  ((piv A hA v π).ρ g ∘L (Wv A hA v π).subtypeL).codRestrict (Wv A hA v π) fun y => away_mem A hA v π hg y.2

theorem Om_coe (g : MGL n (Adeles C)) (hg : Away A v g) (w : Wv A hA v π) :
    ((Om A hA v π g hg w : Wv A hA v π) : (locRep A hA v π).V) = (piv A hA v π).ρ g (w : (locRep A hA v π).V) :=
  rfl

/-- The family on `π^{K_v}`: the local `B p` and the `π(g')` away from `v`. -/
def Fam : Set (Wv A hA v π →L[ℂ] Wv A hA v π) :=
  Set.range (B (A.K v) (locRep A hA v π)) ∪ {T | ∃ g hg, T = Om A hA v π g hg}

/-- **The family is irreducible**, for irreducible `π`. -/
theorem fam_irred (hI : π.Irred) : IrrFam (Fam A hA v π) := by
  have hI' := piv_irred A hA v π hI
  intro U hUc hUs
  by_cases h0 : U = ⊥
  · exact Or.inl h0
  right
  obtain ⟨u₀, hu₀, hne⟩ := (Submodule.ne_bot_iff U).1 h0
  let ℙ := piv A hA v π
  let Y : Set ℙ.V := {z | ∃ g, ∃ u ∈ U, z = ℙ.ρ g ((u : Wv A hA v π) : (locRep A hA v π).V)}
  let S₀ : Submodule ℂ ℙ.V := Submodule.span ℂ Y
  let S : Submodule ℂ ℙ.V := S₀.topologicalClosure
  have hS₀ : ∀ h, S₀ ≤ S₀.comap (ℙ.ρ h : ℙ.V →ₗ[ℂ] ℙ.V) := by
    intro h
    rw [Submodule.span_le]
    rintro _ ⟨g, u, hu, rfl⟩
    exact Submodule.subset_span ⟨h * g, u, hu, by rw [rho_mul_apply ℙ]; rfl⟩
  have hstab : ℙ.Stable S := by
    intro h x hx
    have hle : S ≤ S.comap (ℙ.ρ h : ℙ.V →ₗ[ℂ] ℙ.V) :=
      Submodule.topologicalClosure_minimal _ ((hS₀ h).trans (Submodule.comap_mono S₀.le_topologicalClosure))
        (S₀.isClosed_topologicalClosure.preimage (ℙ.ρ h).continuous)
    exact hle hx
  rcases hI'.2 S S₀.isClosed_topologicalClosure hstab with hbot | htop
  · exfalso
    have : ((u₀ : Wv A hA v π) : (locRep A hA v π).V) ∈ S := S₀.le_topologicalClosure
      (Submodule.subset_span ⟨1, u₀, hu₀, by rw [map_one]; rfl⟩)
    rw [hbot, Submodule.mem_bot] at this
    exact hne (Subtype.ext this)
  · let Φ := (Wv A hA v π).orthogonalProjectionOnto
    have hΦ : S ≤ U.comap (Φ : (locRep A hA v π).V →ₗ[ℂ] Wv A hA v π) := by
      refine Submodule.topologicalClosure_minimal _ ?_ (hUc.preimage Φ.continuous)
      rw [Submodule.span_le]
      rintro _ ⟨g, u, hu, rfl⟩
      obtain ⟨p, g', hg', rfl⟩ := decomp A hA v g
      have hu' : Om A hA v π g' hg' u ∈ U := hUs _ (Or.inr ⟨g', hg', rfl⟩) u hu
      have e : Φ (ℙ.ρ (A.single v p * g') ((u : Wv A hA v π) : (locRep A hA v π).V)) =
          B (A.K v) (locRep A hA v π) p (Om A hA v π g' hg' u) := by
        rw [rho_mul_apply ℙ]; rfl
      show Φ _ ∈ U
      rw [e]
      exact hUs _ (Or.inl ⟨p, rfl⟩) _ hu'
    rw [eq_top_iff]
    intro w _
    have hw : ((w : Wv A hA v π) : (locRep A hA v π).V) ∈ S := by rw [htop]; trivial
    have := hΦ hw
    change Φ (w : (locRep A hA v π).V) ∈ U at this
    rwa [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at this

include hA in
/-- The double-coset finiteness for `A.K v`. -/
theorem hfinv : ∀ g : MGL n (C.K v.toPlace),
    (MulAction.orbit (A.K v) (g : MGL n (C.K v.toPlace) ⧸ A.K v)).Finite :=
  orbit_finite (A.K v) (fun g => hA.integral v g) (hA.compact v)

include hA in
/-- Gelfand's commutativity for `A.K v`. -/
theorem hcommv : ∀ f f' : MGL n (C.K v.toPlace) → ℂ, BiInv (A.K v) f → BiInv (A.K v) f' →
    conv (A.K v) f f' = conv (A.K v) f' f := by
  obtain ⟨ϖ, h0, h1, _, h2⟩ := hA.uniformizer v
  have key : ∀ (K₀ : Subgroup (MGL n (C.K v.toPlace))), (∀ g, g ∈ K₀ ↔ Integral g) →
      ∀ f f' : MGL n (C.K v.toPlace) → ℂ, BiInv K₀ f → BiInv K₀ f' → conv K₀ f f' = conv K₀ f' f := by
    intro K₀ hK
    have hKe : K₀ = K0 (C.K v.toPlace) n := Subgroup.ext fun x => (hK x).trans (mem_K0_iff x).symm
    subst hKe
    exact fun f f' hf hf' => spherical_hecke_comm (Units.mk0 ϖ (norm_pos_iff.1 h0)) ⟨h1, h2⟩ hf hf'
  exact key (A.K v) (fun g => hA.integral v g)

/-- **Each local `B p` commutes with the family.** -/
theorem B_comm_fam (hU : π.Unitary) (p : MGL n (C.K v.toPlace)) :
    ∀ T ∈ Fam A hA v π, Commute (B (A.K v) (locRep A hA v π) p) T := by
  rintro T (⟨h, rfl⟩ | ⟨g, hg, rfl⟩)
  · exact B_comm (A.K v) (locRep A hA v π) (hfinv A hA v) (hcommv A hA v) (locRep_unitary A hA v hU) p h
  · refine ContinuousLinearMap.ext fun w => Subtype.ext ?_
    change (Wv A hA v π).starProjection ((piv A hA v π).ρ (A.single v p)
        ((piv A hA v π).ρ g (w : (locRep A hA v π).V))) =
      (piv A hA v π).ρ g ((Wv A hA v π).starProjection
        ((piv A hA v π).ρ (A.single v p) (w : (locRep A hA v π).V)))
    rw [← proj_comm A hA v π hU hg, ← rho_mul_apply (piv A hA v π), ← rho_mul_apply (piv A hA v π),
      (hg p).eq]

/-- **Each local `B p` is a scalar on `π^{K_v}`.** -/
theorem B_scalar_glob (hU : π.Unitary) (hI : π.Irred) (p : MGL n (C.K v.toPlace)) :
    ∃ c : ℂ, ∀ w, B (A.K v) (locRep A hA v π) p w = c • w := by
  refine scalar_of_commute_star (fam_irred A hA v π hI) _ (B_comm_fam A hA v π hU p) ?_
  have hstar : star (B (A.K v) (locRep A hA v π) p) = B (A.K v) (locRep A hA v π) p⁻¹ :=
    (B_adjoint (A.K v) (locRep A hA v π) (locRep_unitary A hA v hU) p).symm
  rw [hstar]
  exact B_comm_fam A hA v π hU p⁻¹

open RH.GLnGalois.RamanujanSelberg in
/-- **Every cell operator is one scalar on `π^{K_v}`.** -/
theorem cell_scalar (hU : π.Unitary) (hI : π.Irred) {r : ℕ} (hr : r ≤ n) :
    ∃ c : ℂ, ∀ w : Wv A hA v π,
      ∑ W : Satake.Cell n (C.K v.toPlace) r, (locRep A hA v π).ρ W.rep (w : (locRep A hA v π).V) =
        c • (w : (locRep A hA v π).V) := by
  obtain ⟨ϖ0, h0, h1, _, h2⟩ := hA.uniformizer v
  set ϖ : (C.K v.toPlace)ˣ := Units.mk0 ϖ0 (norm_pos_iff.1 h0)
  have hϖ : IsUnif ϖ := ⟨h1, h2⟩
  set t : MGL n (C.K v.toPlace) := blockScalarDiagonal r ϖ
  obtain ⟨β, hβ⟩ := B_scalar_glob A hA v π hU hI t
  have hfin := hfinv A hA v
  refine ⟨(N (A.K v) hfin t : ℂ) * β, fun w => ?_⟩
  have hN : (N (A.K v) hfin t : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (N_pos (A.K v) hfin t).ne'
  have hcell := openai_cell_sum (A.K v) (fun g => hA.integral v g) hr ϖ hϖ (locRep A hA v π)
    (w : (locRep A hA v π).V) w.2
  have hT : ∑ᶠ h ∈ MulAction.orbit (A.K v) (t : MGL n (C.K v.toPlace) ⧸ A.K v),
      (locRep A hA v π).ρ h.out (w : (locRep A hA v π).V) =
        T (A.K v) (locRep A hA v π) (ind (A.K v) t) (w : (locRep A hA v π).V) := by
    rw [T_ind_eq (A.K v) (locRep A hA v π) hfin, finsum_mem_eq_finite_toFinset_sum _ (hfin t)]
  have hpf := proj_formula (A.K v) (locRep A hA v π) hfin (locRep_unitary A hA v hU) t w
  rw [hβ w, Submodule.coe_smul] at hpf
  have hTw : T (A.K v) (locRep A hA v π) (ind (A.K v) t) (w : (locRep A hA v π).V) =
      (N (A.K v) hfin t : ℂ) • (β • (w : (locRep A hA v π).V)) := by
    rw [hpf, smul_smul, mul_inv_cancel₀ hN, one_smul]
  rw [hcell, hT, hTw, smul_smul]

end glob

/-! ## 4. One Satake parameter -/

/-- **A component's spherical vector, pushed into `π`.** -/
theorem push_spherical {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ} (A : Atlas C n)
    (π : Global C n) (v : FinPlace F) {a : Multiset ℂ} (ha : A.SatakeMatch π v a) :
    ∃ x : π, x ≠ 0 ∧ (∀ k ∈ A.K v, π.ρ (A.single v k) x = x) ∧ ∀ r ≤ n,
      ∑ W : Satake.Cell n (C.K v.toPlace) r, π.ρ (A.single v W.rep) x =
        ((Real.sqrt v.q : ℂ) ^ (r * (n - r)) * a.esymm r) • x := by
  obtain ⟨σ, hC, hH⟩ := ha
  obtain ⟨T, hT⟩ := hC.embeds
  obtain ⟨x₀, hx₀, hf⟩ := hH.spherical
  refine ⟨T x₀, fun h => hx₀ ?_, fun k hk => ?_, fun r hr => ?_⟩
  · have := T.norm_map x₀
    rw [h, norm_zero] at this
    exact norm_eq_zero.1 this.symm
  · rw [← hT, hf k hk]
  · simp_rw [← hT]
    rw [← map_sum, hH.eigen r hr x₀ hf, map_smul]

/-- **One Satake parameter.** Two Satake matches of a unitary irreducible `π : Global C n` at a finite place `v`, for an
`Atlas` with `Sound`, have the same parameters. -/
theorem satakeMatch_unique {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ} (A : Atlas C n)
    (hA : A.Sound) (π : Global C n) (hU : π.Unitary) (hI : π.Irred) (v : FinPlace F) {a b : Multiset ℂ}
    (ha : A.SatakeMatch π v a) (hb : A.SatakeMatch π v b) : a = b := by
  have hca : a.card = n := by obtain ⟨_, _, hH⟩ := ha; exact hH.card
  have hcb : b.card = n := by obtain ⟨_, _, hH⟩ := hb; exact hH.card
  obtain ⟨x, hx0, hxf, hxc⟩ := push_spherical A π v ha
  obtain ⟨y, hy0, hyf, hyc⟩ := push_spherical A π v hb
  refine eq_of_esymm hca hcb fun r hr => ?_
  obtain ⟨c, hc⟩ := cell_scalar A hA v π hU hI hr
  have hcx : ∑ W : Satake.Cell n (C.K v.toPlace) r, π.ρ (A.single v W.rep) x = c • x := hc ⟨x, hxf⟩
  have hcy : ∑ W : Satake.Cell n (C.K v.toPlace) r, π.ρ (A.single v W.rep) y = c • y := hc ⟨y, hyf⟩
  have ex := (hxc r hr).symm.trans hcx
  have ey := (hyc r hr).symm.trans hcy
  have e1 := smul_left_injective ℂ hx0 ex
  have e2 := smul_left_injective ℂ hy0 ey
  have hq : (Real.sqrt v.q : ℂ) ^ (r * (n - r)) ≠ 0 := by
    refine pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 ?_))
    have h := NumberField.HeightOneSpectrum.absNorm_ne_zero v
    have h' : Ideal.absNorm v.asIdeal ≠ 0 := by exact_mod_cast h
    show (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ)
    exact_mod_cast Nat.pos_of_ne_zero h'
  exact mul_left_cancel₀ hq (e1.trans e2.symm)

end SatakeUnique

end RH.CuspBridge

#print axioms RH.CuspBridge.SatakeUnique.scalar_of_commute_fam
#print axioms RH.CuspBridge.SatakeUnique.eq_of_esymm
#print axioms RH.CuspBridge.SatakeUnique.fam_irred
#print axioms RH.CuspBridge.SatakeUnique.cell_scalar
#print axioms RH.CuspBridge.SatakeUnique.satakeMatch_unique
