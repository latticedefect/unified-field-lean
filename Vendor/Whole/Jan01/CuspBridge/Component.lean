import Vendor.Whole.Jan01.CuspBridge.SphericalGL

/-!
# Cusp bridge, part B5b: local components and OpenAI's `SatakeMatch`

Tom, 2027-01-01: "do the bridge", "keep going". Plan: `dag/plans/2027-01-01_cusp_bridge_plan.md`, part B5.

* §1 `subRep`: a closed stable subspace of OpenAI's `HilbRep` is a `HilbRep`; unitary if the whole is (`subRep_unitary`).
* §2 (1) `cyclic_irred`: for a unitary `σ`, a subgroup `H` and a nonzero `H`-fixed `u` whose projected translates
  `proj_{V^H} σ(g) u` all lie on the line `ℂu` (a Hecke eigenvector), the closed span of `σ(G)u` is irreducible; its
  `H`-fixed vectors are `ℂu` (`cyclic_fixed`).
* §3 the local action of a global `π` at a finite place: `A.single v` is a continuous homomorphism under `Sound`
  (`single_mul`, `continuous_single`), giving `locRep π A hA v : Local C n v`.
* §4 (2) `satakeMatch_of_eigen`: a nonzero `A.K v`-fixed vector `x` of a unitary `π`, a Hecke eigenvector at `v`, whose cell
  sums are `(√q)^{r(n−r)} e_r(a) x` for every `r ≤ n`, with `a.card = n`, gives `A.SatakeMatch π v a`: the component is the
  closed span of the local translates of `x`, embedded by the inclusion.

**Discharged in `Satake.lean`.** `heig` follows from the cell identities (`heig_of_cells`), and `satakeMatch_of_cells` states
(2) without it. **In this file**, (2) takes as a hypothesis that `x` is an eigenvector of the *whole* spherical Hecke algebra at `v`
(`heig`: every `proj σ(g) x ∈ ℂx`). The cell identities give eigenvalues only for the minuscule operators `T_r`; passing to all
of them is the generation step, proved in `Satake.lean` (`good_diag`, with the dominance of `SatakeMinors.lean`).
No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open scoped InnerProductSpace RestrictedProduct

namespace RH.CuspBridge

open Spherical

/-! ## 1. Subrepresentations -/

section sub

variable {G : Type} [Group G] [TopologicalSpace G] (σ : HilbRep G)

/-- A closed stable subspace of a `HilbRep`, as a `HilbRep`. -/
abbrev subRep (S : Submodule ℂ σ) (hSc : IsClosed (S : Set σ)) (hSs : σ.Stable S) : HilbRep G :=
  { V := S
    complete := hSc.completeSpace_coe
    ρ :=
      { toFun := fun g => (σ.ρ g ∘L S.subtypeL).codRestrict S (fun y => hSs g y.2)
        map_one' := ContinuousLinearMap.ext fun y => Subtype.ext (by
          change σ.ρ 1 (y : σ) = y
          rw [map_one]; rfl)
        map_mul' := fun g h => ContinuousLinearMap.ext fun y => Subtype.ext (by
          change σ.ρ (g * h) (y : σ) = σ.ρ g (σ.ρ h y)
          rw [map_mul]; rfl) }
    continuous_ρ := fun y => (σ.continuous_ρ (y : σ)).subtype_mk _ }

variable {σ}

theorem subRep_apply {S : Submodule ℂ σ} (hSc : IsClosed (S : Set σ)) (hSs : σ.Stable S) (g : G)
    (y : subRep σ S hSc hSs) : (((subRep σ S hSc hSs).ρ g y : S) : σ) = σ.ρ g (y : S) := rfl

theorem subRep_unitary (hU : σ.Unitary) {S : Submodule ℂ σ} (hSc : IsClosed (S : Set σ)) (hSs : σ.Stable S) :
    (subRep σ S hSc hSs).Unitary := fun g y => by
  change ‖(((subRep σ S hSc hSs).ρ g y : S) : σ)‖ = ‖((y : S) : σ)‖
  rw [subRep_apply]; exact hU g _

/-- For a unitary representation, the orthogonal complement of a stable subspace is stable. -/
theorem stable_orthogonal (hU : σ.Unitary) {S : Submodule ℂ σ} (hS : σ.Stable S) : σ.Stable Sᗮ := by
  intro g y hy
  rw [Submodule.mem_orthogonal] at hy ⊢
  intro z hz
  have h1 := Spherical.inner_adj σ hU g⁻¹ z y
  rw [inv_inv] at h1
  rw [← h1]
  exact hy _ (hS g⁻¹ hz)

end sub

/-! ## 2. Spherical cyclic representations are irreducible -/

section cyclic

variable {G : Type} [Group G] [TopologicalSpace G] (σ : HilbRep G) (H : Subgroup G)

/-- The closed span of `σ(G)u`. -/
def cyc (u : σ) : Submodule ℂ σ := (Submodule.span ℂ (Set.range fun g : G => σ.ρ g u)).topologicalClosure

theorem cyc_closed (u : σ) : IsClosed (cyc σ u : Set σ) := Submodule.isClosed_topologicalClosure _

theorem cyc_stable (u : σ) : σ.Stable (cyc σ u) := by
  intro h x hx
  have hS₀ : Submodule.span ℂ (Set.range fun g : G => σ.ρ g u) ≤
      (Submodule.span ℂ (Set.range fun g : G => σ.ρ g u)).comap (σ.ρ h : σ →ₗ[ℂ] σ) := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact Submodule.subset_span ⟨h * g, show σ.ρ (h * g) u = σ.ρ h (σ.ρ g u) from rho_mul_apply σ h g u⟩
  have hle : cyc σ u ≤ (cyc σ u).comap (σ.ρ h : σ →ₗ[ℂ] σ) :=
    Submodule.topologicalClosure_minimal _ (hS₀.trans (Submodule.comap_mono (Submodule.le_topologicalClosure _)))
      ((cyc_closed σ u).preimage (σ.ρ h).continuous)
  exact hle hx

theorem self_mem_cyc (u : σ) : u ∈ cyc σ u :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, show σ.ρ 1 u = u by rw [map_one]; rfl⟩)

/-- The cyclic subrepresentation. -/
abbrev cycRep (u : σ) : HilbRep G := subRep σ (cyc σ u) (cyc_closed σ u) (cyc_stable σ u)

variable {σ H}

/-- **The fixed vectors of a spherical cyclic representation are the line `ℂu`.** -/
theorem cyc_fixed {u : σ} (heig : ∀ g, ∃ a : ℂ, (fixedSub H σ).starProjection (σ.ρ g u) = a • u) {y : σ}
    (hy : y ∈ cyc σ u) (hfix : ∀ k ∈ H, σ.ρ k y = y) : ∃ c : ℂ, y = c • u := by
  let P := (fixedSub H σ).starProjection
  let L : Submodule ℂ σ := Submodule.span ℂ {u}
  have hLc : IsClosed (L : Set σ) := Submodule.closed_of_finiteDimensional L
  have hspan : Submodule.span ℂ (Set.range fun g : G => σ.ρ g u) ≤ L.comap (P : σ →ₗ[ℂ] σ) := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    obtain ⟨a, ha⟩ := heig g
    show P (σ.ρ g u) ∈ L
    rw [ha]; exact L.smul_mem _ (Submodule.mem_span_singleton_self u)
  have hcyc : cyc σ u ≤ L.comap (P : σ →ₗ[ℂ] σ) :=
    Submodule.topologicalClosure_minimal _ hspan (hLc.preimage P.continuous)
  have h1 : P y ∈ L := hcyc hy
  have h2 : P y = y := (Submodule.starProjection_eq_self_iff).2 hfix
  rw [h2] at h1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
  exact ⟨c, hc.symm⟩

variable (σ) in
/-- A closed stable subspace of `cycRep u` containing `u` is everything. -/
theorem cyc_top_of_mem {u : σ} (S : Submodule ℂ (cycRep σ u)) (hSc : IsClosed (S : Set (cycRep σ u)))
    (hSs : (cycRep σ u).Stable S) (hu : (⟨u, self_mem_cyc σ u⟩ : cyc σ u) ∈ S) : S = ⊤ := by
  let S' : Submodule ℂ σ := S.map (cyc σ u).subtype
  have hS'c : IsClosed (S' : Set σ) := by
    have : (S' : Set σ) = Subtype.val '' (S : Set (cyc σ u)) := Submodule.map_coe _ _
    rw [this]
    exact (cyc_closed σ u).isClosedEmbedding_subtypeVal.isClosedMap _ hSc
  have hS's : σ.Stable S' := by
    rintro g _ ⟨z, hz, rfl⟩
    exact ⟨(cycRep σ u).ρ g z, hSs g hz, rfl⟩
  have huS' : u ∈ S' := ⟨_, hu, rfl⟩
  have hspan : Submodule.span ℂ (Set.range fun g : G => σ.ρ g u) ≤ S' := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact hS's g huS'
  have hcyc : cyc σ u ≤ S' := Submodule.topologicalClosure_minimal _ hspan hS'c
  rw [eq_top_iff]
  intro z _
  obtain ⟨z', hz', e⟩ := hcyc z.2
  have : z' = z := Subtype.ext e
  rw [← this]; exact hz'

/-- **(1) A spherical cyclic representation is irreducible.** For a unitary `σ` and a nonzero `H`-fixed `u` with every
`proj_{V^H} σ(g) u` on the line `ℂu`, the closed span of `σ(G)u` is an irreducible unitary representation. -/
theorem cyclic_irred (hU : σ.Unitary) {u : σ} (hu : ∀ k ∈ H, σ.ρ k u = u) (hu0 : u ≠ 0)
    (heig : ∀ g, ∃ a : ℂ, (fixedSub H σ).starProjection (σ.ρ g u) = a • u) : (cycRep σ u).Irred := by
  let u' : cyc σ u := ⟨u, self_mem_cyc σ u⟩
  have hu'0 : u' ≠ 0 := fun h => hu0 (congrArg Subtype.val h)
  have hUc : (cycRep σ u).Unitary := subRep_unitary hU _ _
  refine ⟨nontrivial_of_ne u' 0 hu'0, fun S hSc hSs => ?_⟩
  have : CompleteSpace (cycRep σ u) := (cycRep σ u).complete
  haveI : CompleteSpace S := hSc.completeSpace_coe
  let q := S.starProjection u'
  have hq : q ∈ S := S.starProjection_apply_mem u'
  have hperp : u' - q ∈ Sᗮ := S.sub_starProjection_mem_orthogonal u'
  have hSperp : (cycRep σ u).Stable Sᗮ := stable_orthogonal hUc hSs
  -- `q` is `H`-fixed
  have hqfix : ∀ k ∈ H, σ.ρ k (q : σ) = q := by
    intro k hk
    have hsplit : (cycRep σ u).ρ k u' = (cycRep σ u).ρ k q + (cycRep σ u).ρ k (u' - q) := by
      rw [← map_add, add_sub_cancel]
    have hku : (cycRep σ u).ρ k u' = u' := Subtype.ext (hu k hk)
    have e := Submodule.eq_starProjection_of_mem_orthogonal' (hSs k hq) (hSperp k hperp) hsplit
    rw [hku] at e
    have := congrArg (fun z : cyc σ u => (z : σ)) e
    exact this.symm
  obtain ⟨c, hc⟩ := cyc_fixed heig q.2 hqfix
  have hqc : q = c • u' := Subtype.ext hc
  by_cases hc0 : c = 0
  · left
    have hq0 : q = 0 := by rw [hqc, hc0, zero_smul]
    have hmem : u' ∈ Sᗮ := by simpa [hq0] using hperp
    have htop := cyc_top_of_mem σ Sᗮ (Submodule.isClosed_orthogonal S) hSperp hmem
    exact (Submodule.orthogonal_eq_top_iff S).1 htop
  · right
    apply cyc_top_of_mem σ S hSc hSs
    have : u' = c⁻¹ • q := by rw [hqc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have hmem : u' ∈ S := by rw [this]; exact S.smul_mem _ hq
    exact hmem

end cyclic

/-! ## 3. The local action of a global representation -/

section locsec

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ} (A : Atlas C n) (hA : A.Sound)
  (v : FinPlace F)

include hA in
theorem eq_of_project (X Y : MGL n (Adeles C)) (h : ∀ w, Atlas.projectMatrix C w X = Atlas.projectMatrix C w Y) : X = Y :=
  Matrix.GeneralLinearGroup.ext fun i j => RestrictedProduct.ext _ _ fun w =>
    congrArg (fun m : MGL n (C.K w) => m.val i j) (h w)

include hA in
theorem single_mul (g h : MGL n (C.K v.toPlace)) :
    A.single v (g * h) = A.single v g * A.single v h := by
  refine eq_of_project A hA _ _ fun w => ?_
  rw [map_mul]
  by_cases hw : w = v.toPlace
  · subst hw
    rw [(hA.single _ _).1, (hA.single _ _).1, (hA.single _ _).1]
  · rw [(hA.single _ _).2 w hw, (hA.single _ _).2 w hw, (hA.single _ _).2 w hw, mul_one]

include hA in
theorem single_one : A.single v (1 : MGL n (C.K v.toPlace)) = 1 := by
  refine eq_of_project A hA _ _ fun w => ?_
  rw [map_one]
  by_cases hw : w = v.toPlace
  · subst hw; exact (hA.single _ _).1
  · exact (hA.single _ _).2 w hw

/-- `A.single v` as a homomorphism. -/
def singleHom : MGL n (C.K v.toPlace) →* MGL n (Adeles C) where
  toFun := A.single v
  map_one' := single_one A hA v
  map_mul' := single_mul A hA v

open Classical in
/-- The adèle with `x` at `v` and the `(i, j)` entry of `1` elsewhere. -/
def entryAdele (i j : Fin n) (x : C.K v.toPlace) : Adeles C :=
  RestrictedProduct.inclusion _ _ (Filter.le_principal_iff.2 (Set.finite_singleton v.toPlace).compl_mem_cofinite)
    (⟨Function.update (fun w => (1 : Matrix (Fin n) (Fin n) (C.K w)) i j) v.toPlace x,
      Filter.eventually_principal.2 fun w hw => by
        rw [Function.update_of_ne (by simpa using hw), Matrix.one_apply]
        split_ifs
        · exact one_mem _
        · exact zero_mem _⟩ :
      Πʳ w, [C.K w, (C.ring w : Set (C.K w))]_[Filter.principal ({v.toPlace}ᶜ)])

theorem continuous_entryAdele (i j : Fin n) : Continuous (entryAdele (C := C) (n := n) v i j) := by
  classical
  refine (RestrictedProduct.continuous_inclusion _).comp ?_
  refine RestrictedProduct.continuous_rng_of_principal.2 ?_
  show Continuous fun x => Function.update (fun w => (1 : Matrix (Fin n) (Fin n) (C.K w)) i j) v.toPlace x
  exact continuous_const.update _ continuous_id

include hA in
theorem single_entry (g : MGL n (C.K v.toPlace)) (i j : Fin n) :
    (A.single v g).val i j = entryAdele v i j (g.val i j) := by
  classical
  refine RestrictedProduct.ext _ _ fun w => ?_
  have h1 : (A.single v g).val i j w = (Atlas.projectMatrix C w (A.single v g)).val i j := rfl
  have h2 : (entryAdele v i j (g.val i j)) w =
      Function.update (fun w => (1 : Matrix (Fin n) (Fin n) (C.K w)) i j) v.toPlace (g.val i j) w := rfl
  rw [h1, h2]
  by_cases hw : w = v.toPlace
  · subst hw; rw [(hA.single _ _).1, Function.update_self]
  · rw [(hA.single _ _).2 w hw, Function.update_of_ne hw]; rfl

include hA in
/-- **`A.single v` is continuous.** -/
theorem continuous_single : Continuous (A.single v : MGL n (C.K v.toPlace) → MGL n (Adeles C)) := by
  have hval : Continuous fun g : MGL n (C.K v.toPlace) => (A.single v g).val :=
    continuous_matrix fun i j => by
      simp_rw [single_entry A hA v]
      exact (continuous_entryAdele v i j).comp (Units.continuous_val.matrix_elem i j)
  refine Units.continuous_iff.2 ⟨hval, ?_⟩
  have : (fun g : MGL n (C.K v.toPlace) => ((A.single v g)⁻¹ : MGL n (Adeles C)).val) =
      fun g => (A.single v g⁻¹).val := by
    funext g
    have := map_inv (singleHom A hA v) g
    exact congrArg Units.val this.symm
  rw [this]
  exact hval.comp continuous_inv

/-- The local representation of `π` at `v`: `g ↦ π(A.single v g)`. -/
def locRep (π : Global C n) : Local C n v.toPlace where
  V := π.V
  ρ := π.ρ.comp (singleHom A hA v)
  continuous_ρ x := (π.continuous_ρ x).comp (continuous_single A hA v)

theorem locRep_apply (π : Global C n) (g : MGL n (C.K v.toPlace)) (x : π) :
    (locRep A hA v π).ρ g x = π.ρ (A.single v g) x := rfl

theorem locRep_unitary {π : Global C n} (hU : π.Unitary) : (locRep A hA v π).Unitary :=
  fun g x => hU _ x

end locsec

/-! ## 4. `SatakeMatch` from a spherical eigenvector -/

/-- **(2) A spherical Hecke eigenvector gives `SatakeMatch`.** For `A.Sound`, a unitary global `π`, a finite place `v`, and a
nonzero `x` fixed by `A.single v (A.K v)`, an eigenvector of every projected local translate (`heig`), whose cell sums are
`(√q)^{r(n−r)} e_r(a) x`, with `a.card = n`: `A.SatakeMatch π v a`. The component is the closed span of the local
translates of `x`. -/
theorem satakeMatch_of_eigen {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ} (A : Atlas C n)
    (hA : A.Sound) (π : Global C n) (hU : π.Unitary) (v : FinPlace F) (x : π)
    (hx : ∀ k ∈ A.K v, π.ρ (A.single v k) x = x) (hx0 : x ≠ 0)
    (heig : ∀ g, ∃ c : ℂ, (fixedSub (A.K v) (locRep A hA v π)).starProjection (π.ρ (A.single v g) x) = c • x)
    (a : Multiset ℂ) (hcard : a.card = n)
    (hcell : ∀ r ≤ n, ∑ W : Satake.Cell n (C.K v.toPlace) r, π.ρ (A.single v W.rep) x =
      ((Real.sqrt v.q : ℂ) ^ (r * (n - r)) * a.esymm r) • x) :
    A.SatakeMatch π v a := by
  let τ := locRep A hA v π
  have hτU : τ.Unitary := locRep_unitary A hA v hU
  let σ := cycRep τ x
  have hfix : ∀ y : σ, A.Fixed v σ y → ∃ c : ℂ, y = c • (⟨x, self_mem_cyc τ x⟩ : cyc τ x) := by
    intro y hy
    obtain ⟨c, hc⟩ := cyc_fixed (H := A.K v) heig y.2
      (fun k hk => congrArg (fun z : cyc τ x => (z : τ)) (hy k hk))
    exact ⟨c, Subtype.ext hc⟩
  refine ⟨σ, ⟨subRep_unitary hτU _ _, cyclic_irred hτU hx hx0 heig,
    ⟨(cyc τ x).subtypeₗᵢ, fun g u => rfl⟩⟩, ⟨⟨⟨x, self_mem_cyc τ x⟩, fun h => hx0 (congrArg Subtype.val h),
      fun k hk => Subtype.ext (hx k hk)⟩, hcard, fun r hr y hy => ?_⟩⟩
  obtain ⟨c, rfl⟩ := hfix y hy
  apply Subtype.ext
  rw [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_smul]
  change ∑ W : Satake.Cell n (C.K v.toPlace) r, π.ρ (A.single v W.rep) (c • x) = _ • (c • x)
  simp only [map_smul]
  rw [← Finset.smul_sum, hcell r hr]
  exact smul_comm _ _ _


end RH.CuspBridge

#print axioms RH.CuspBridge.subRep_unitary
#print axioms RH.CuspBridge.cyc_fixed
#print axioms RH.CuspBridge.cyclic_irred
#print axioms RH.CuspBridge.continuous_single
#print axioms RH.CuspBridge.satakeMatch_of_eigen
