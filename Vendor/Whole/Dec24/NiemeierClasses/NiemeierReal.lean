import Vendor.Whole.Dec24.NiemeierClasses.NiemeierAll
import Vendor.Whole.Dec24.NiemeierClasses.RealRoots24
import Vendor.Whole.Dec24.ThetaEveryRank.HarmThetaN
import Vendor.Whole.Dec24.ThetaEveryRank.Rational

/-!
# Niemeier's theorem over `ℝ`

Tom, 2026-12-25 (the Niemeier job, item 4, step 4). Every even unimodular lattice `L` of `ℝ²⁴` (form `½ x · y`,
`RH.ThetaEveryRank.EvenUni`, which is `RH.GlobalShtuka.IsEvenUnimodular` word for word) is the image under a linear isometry
of `ℝ²⁴` of the real points of exactly one of the 24 lattices `classLat i`.

Used by name: `design_roots_ranks` (Venkov's identity for real lattices), `count_finite`, `castR`, `realOf`,
`evenUni_realOf`, `rat_of_dot` (`ThetaEveryRank/`); the real root side (`RealRoots24.lean`), `coxeter_list`, `relab_diagOf`,
`relab_perm`; `niemeier_exists`, `classLat_not_isIsom` over `ℚ`; for `L` without roots the corpus's three theorems as in
`NiemeierLeech.lean`, on `latRR L` (`WittSixteen/RankEight/ThetaN.lean`).

* `exists_real_relab`: with roots, `L` has simple roots with the diagram of a class `i ≠ 23`.
* `exists_rational`: so an isometry carries them to the rational simple roots of `classLat i`, and `L` to `realOf A'`, `A'`
  an even unimodular lattice of `ℚ²⁴` (a vector with rational products against a rational frame is rational).
* `isometricR_leech`: without roots, `L` is isometric to `realOf leechQ`.
* **`niemeierR_exists`**, `isIsom_of_isometricR`, **`niemeierR_existsUnique`**.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NiemeierClasses

open Matrix RH.WittRoots RH.WittRoots.Diagram RH.Rank24Ladder RH.D16Rung RH.PlaneJoins RH.ThetaEveryRank
open RH.PlaneJoins (rL)

/-- `RH.GlobalShtuka.Isometric` at `n = 24`. -/
def IsometricR (L₁ L₂ : AddSubgroup (Fin 24 → ℝ)) : Prop :=
  ∃ g : (Fin 24 → ℝ) ≃ₗ[ℝ] (Fin 24 → ℝ), (∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) ∧
    L₂ = L₁.map (g : (Fin 24 → ℝ) →+ (Fin 24 → ℝ))

theorem IsometricR.trans {L₁ L₂ L₃ : AddSubgroup (Fin 24 → ℝ)} (h : IsometricR L₁ L₂) (h' : IsometricR L₂ L₃) :
    IsometricR L₁ L₃ := by
  obtain ⟨g, hg, rfl⟩ := h
  obtain ⟨g', hg', rfl⟩ := h'
  refine ⟨g.trans g', fun x y => by simp only [LinearEquiv.trans_apply, hg', hg], ?_⟩
  rw [AddSubgroup.map_map]
  rfl

theorem IsometricR.symm {L₁ L₂ : AddSubgroup (Fin 24 → ℝ)} (h : IsometricR L₁ L₂) : IsometricR L₂ L₁ := by
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨g.symm, fun x y => by rw [← hg, g.apply_symm_apply, g.apply_symm_apply], ?_⟩
  ext x
  constructor
  · intro hx; exact ⟨g x, ⟨x, hx, rfl⟩, g.symm_apply_apply x⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    show g.symm (g y) ∈ L₁
    rw [g.symm_apply_apply]; exact hy

theorem dot_injective {f : (Fin 24 → ℝ) →ₗ[ℝ] (Fin 24 → ℝ)} (hf : ∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ y) :
    Function.Injective f := fun x y h => by
  have : (x - y) ⬝ᵥ (x - y) = 0 := by rw [← hf, map_sub, h, sub_self, zero_dotProduct]
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 this)

theorem ratEvenUni_of_good {A : AddSubgroup V24} (hA : GoodLatN A) : RatEvenUni A :=
  ⟨hA.even, fun x => ⟨hA.dual x, fun hx y hy => hA.integral x hx y hy⟩⟩

/-- **A rational isometry is a real isometry of the real points.** -/
theorem isometricR_of_isIsom {A B : AddSubgroup V24} (h : IsIsom A B) : IsometricR (realOf A) (realOf B) := by
  obtain ⟨f, hf, rfl⟩ := h
  set M := LinearMap.toMatrix' f with hM
  have hMx : ∀ x, f x = M *ᵥ x := fun x => (LinearMap.toMatrix'_mulVec f x).symm
  have hMM : Mᵀ * M = 1 := by
    refine Matrix.ext_of_mulVec_single fun j => dotProduct_eq _ _ fun u => ?_
    rw [one_mulVec, dotProduct_comm, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← hMx, ← hMx, hf,
      dotProduct_comm]
  have hRR : (M.map (Rat.castHom ℝ))ᵀ * M.map (Rat.castHom ℝ) = 1 := by
    rw [← Matrix.transpose_map, ← Matrix.map_mul, hMM, Matrix.map_one _ (map_zero _) (map_one _)]
  let F := Matrix.mulVecLin (M.map (Rat.castHom ℝ))
  have hF : ∀ x y, F x ⬝ᵥ F y = x ⬝ᵥ y := fun x y => by
    simp only [F, Matrix.mulVecLin_apply]
    rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, hRR, vecMul_one]
  have hFr : ∀ x, F (castR 24 x) = castR 24 (f x) := fun x => by
    simp only [F, Matrix.mulVecLin_apply]
    rw [hMx]
    funext i
    simp [castR_apply, mulVec, dotProduct]
  let e := LinearEquiv.ofInjectiveEndo F (dot_injective hF)
  have he : ∀ x, e x = F x := fun x => congrFun (LinearEquiv.coe_ofInjectiveEndo F _) x
  refine ⟨e, fun x y => by rw [he, he, hF], ?_⟩
  ext x
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨castR 24 z, ⟨z, hz, rfl⟩, ?_⟩
    show e (castR 24 z) = castR 24 (f z)
    rw [he, hFr]
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨f z, ⟨z, hz, rfl⟩, ?_⟩
    show castR 24 (f z) = e (castR 24 z)
    rw [he, hFr]

/-- **A real isometry of the real points is a rational isometry.** -/
theorem isIsom_of_isometricR {A B : AddSubgroup V24} (hA : GoodLatN A) (h : IsometricR (realOf A) (realOf B)) :
    IsIsom A B := by
  obtain ⟨g, hg, hB⟩ := h
  have hAB : ∀ x ∈ A, ∃ y, castR 24 y = g (castR 24 x) := fun x hx => by
    have : g (castR 24 x) ∈ realOf B := by rw [hB]; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨y, -, hy⟩ := mem_realOf.1 this
    exact ⟨y, hy⟩
  have hsm : ∀ (c : ℚ) (x : V24), castR 24 (c • x) = (c : ℝ) • castR 24 x := fun c x => by
    funext i; simp [castR_apply]
  have hall : ∀ x : V24, ∃ y, castR 24 y = g (castR 24 x) := fun x => by
    have hx : x ∈ Submodule.span ℚ (A : Set V24) := by
      rw [RH.ThetaEveryRank.span_rat_top (ratEvenUni_of_good hA)]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx => exact hAB x hx
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb, map_add, map_add]⟩
    | smul c x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨c • a, by rw [hsm, ha, hsm, map_smul]⟩
  choose f hf using hall
  let F : V24 →ₗ[ℚ] V24 :=
    { toFun := f
      map_add' := fun x y => castR_injective (by rw [hf, map_add, map_add, map_add, hf, hf])
      map_smul' := fun c x => castR_injective (by
        show castR 24 (f (c • x)) = castR 24 (c • f x)
        rw [hf, hsm, map_smul, hsm, hf]) }
  refine ⟨F, fun x y => ?_, ?_⟩
  · have h1 := hg (castR 24 x) (castR 24 y)
    rw [← hf, ← hf, castR_dot, castR_dot] at h1
    exact_mod_cast h1
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : castR 24 (f x) ∈ realOf B := by rw [hf, hB]; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨z, hz, hzx⟩ := mem_realOf.1 this
      rw [castR_injective hzx] at hz
      exact hz
    · intro hy
      have : castR 24 y ∈ realOf B := mem_realOf.2 ⟨y, hy, rfl⟩
      rw [hB] at this
      obtain ⟨_, ⟨x, hx, rfl⟩, hxy⟩ := this
      exact ⟨x, hx, castR_injective ((hf x).trans hxy)⟩

/-! ## With roots -/

variable {L : AddSubgroup (Fin 24 → ℝ)}

theorem rootsR24_eq (L : AddSubgroup (Fin 24 → ℝ)) :
    Real24.rootsR24 L = {x | x ∈ L ∧ x ⬝ᵥ x = 4 * ((1 : ℕ) : ℝ)} := by
  ext x; simp [Real24.rootsR24]

/-- **The simple roots of a real even unimodular lattice have the diagram of a class of the table.** -/
theorem exists_real_relab (hL : EvenUni L) (hN : cnt L 1 ≠ 0) :
    ∃ i : Fin 24, i ≠ 23 ∧ ∃ (S : Real24.SimpleSystem24 L) (e : Fin (rkL (niemeier.get i).comps) ≃ Fin S.n),
      Relab S.D (diagOf (niemeier.get i).comps) e ∧ S.n = 24 := by
  have hfin : (Real24.rootsR24 L).Finite := by rw [rootsR24_eq]; exact count_finite hL 1
  obtain ⟨S⟩ := Real24.simpleRoots24 L (fun x hx => (hL.2 x).2 hx) hfin
  let F : Real24.Frame24 S.n := ⟨S.α, S.D, S.gram, S.indep⟩
  have hR : F.R = Real24.rootsR24 L := by rw [S.roots_eq]; rfl
  have hDfin : S.D.roots.Finite := by
    have h := hfin
    rw [S.roots_eq] at h
    exact h.of_finite_image S.vec_injective.injOn
  have hdes : ∀ x : Fin 24 → ℝ, ∑ᶠ r ∈ Real24.rootsR24 L, (r ⬝ᵥ x) ^ 2 = (cnt L 1 : ℝ) / 6 * (x ⬝ᵥ x) := fun x => by
    have h := design_roots_ranks (Or.inr (Or.inr rfl)) hL x
    refine Eq.trans h ?_
    push_cast; ring
  have hN' : (0 : ℝ) < (cnt L 1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  obtain ⟨cs, hdec, hcv, hrk, -⟩ := Real24.coxeter_of_design F ((cnt L 1 : ℝ) / 6) hDfin
    (fun x _ => by rw [hR]; exact hdes x)
  -- the roots span, so there are 24 simple roots
  have hn : S.n = 24 := by
    refine le_antisymm S.n_le ?_
    by_contra hlt
    push Not at hlt
    have hW : Submodule.span ℝ (Set.range S.α) ≠ ⊤ := fun htop => by
      have h := finrank_span_eq_card S.indep
      rw [htop, finrank_top] at h
      simp at h
      omega
    obtain ⟨φ, hφ1, hφ2⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hW)
    let x : Fin 24 → ℝ := fun j => φ (Pi.single j 1)
    have hφx : ∀ y : Fin 24 → ℝ, φ y = y ⬝ᵥ x := by
      intro y
      conv_lhs => rw [show y = ∑ j, y j • Pi.single j (1 : ℝ) by
        funext k; simp [Finset.sum_apply, Pi.single_apply]]
      simp [map_sum, dotProduct, x, smul_eq_mul]
    have hx0 : ∀ r ∈ Real24.rootsR24 L, r ⬝ᵥ x = 0 := fun r hr => by
      obtain ⟨c, rfl⟩ := S.span r hr
      rw [← hφx]
      exact hφ2 (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    have h := hdes x
    rw [finsum_mem_eq_zero_of_forall_eq_zero fun r hr => by rw [hx0 r hr]; ring] at h
    have hxx : x ⬝ᵥ x = 0 := by
      rcases mul_eq_zero.1 h.symm with h1 | h1
      · linarith
      · exact h1
    apply hφ1
    refine LinearMap.ext fun y => ?_
    rw [hφx, dotProduct_self_eq_zero.1 hxx, dotProduct_zero]
    rfl
  have hcox : ∀ c ∈ cs, c.coxeter = cnt L 1 / 24 := by
    intro c hc
    have h := (hcv c hc).2
    have h' : cnt L 1 = 24 * c.coxeter := by
      have : ((cnt L 1 : ℕ) : ℝ) = ((24 * c.coxeter : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  obtain ⟨i, hi, hperm, -⟩ := coxeter_list cs (fun c hc => (hcv c hc).1) _ hcox (by rw [hrk]; exact hn)
  obtain ⟨e1, h1⟩ := relab_diagOf hdec
  obtain ⟨e2, h2⟩ := relab_perm hperm
  exact ⟨i, hi, S, _, h1.trans h2, hn⟩

theorem evenUni_map (hL : EvenUni L) (g : (Fin 24 → ℝ) ≃ₗ[ℝ] (Fin 24 → ℝ)) (hg : ∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) :
    EvenUni (L.map (g : (Fin 24 → ℝ) →+ (Fin 24 → ℝ))) := by
  refine ⟨?_, fun x => ⟨fun h => ?_, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz⟩ := hL.1 x hx
    exact ⟨z, (hg x x).trans hz⟩
  · refine ⟨g.symm x, (hL.2 _).1 fun y hy => ?_, g.apply_symm_apply x⟩
    obtain ⟨z, hz⟩ := h (g y) ⟨y, hy, rfl⟩
    exact ⟨z, by rw [← hg, g.apply_symm_apply, hz]⟩
  · rintro ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz⟩ := (hL.2 x).2 hx y hy
    exact ⟨z, (hg x y).trans hz⟩

/-- **A real even unimodular lattice with roots is isometric to the real points of a rational one.** -/
theorem exists_rational (hL : EvenUni L) (hN : cnt L 1 ≠ 0) : ∃ A : AddSubgroup V24, GoodLatN A ∧
    IsometricR L (realOf A) := by
  obtain ⟨i, hi, S, e, he, hn⟩ := exists_real_relab hL hN
  have hB := classLat_good i hi
  obtain ⟨S', e', he'⟩ := relab_class hB (classLat_rootClass i hi)
  have hrk : rkL (niemeier.get i).comps = 24 := by
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    rw [this, hn]
  let c : Fin 24 ≃ Fin (rkL (niemeier.get i).comps) := finCongr hrk.symm
  let G : Matrix (Fin 24) (Fin 24) ℝ := Matrix.of fun k l => ((diagOf (niemeier.get i).comps).cartan (c k) (c l) : ℝ)
  let α : Fin 24 → Fin 24 → ℝ := fun k => S.α (e (c k))
  let β' : Fin 24 → V24 := fun k => S'.α (e' (c k))
  let β : Fin 24 → Fin 24 → ℝ := fun k => castR 24 (β' k)
  have hα : ∀ k l, α k ⬝ᵥ α l = 2 * G k l := fun k l => by
    simp only [α, G, Matrix.of_apply]; rw [S.gram, he.cartan]
  have hβ : ∀ k l, β k ⬝ᵥ β l = 2 * G k l := fun k l => by
    simp only [β, β', G, Matrix.of_apply]
    rw [castR_dot, S'.gram, he'.cartan]
    push_cast; ring
  have hαi : LinearIndependent ℝ α := S.indep.comp _ (e.injective.comp c.injective)
  have hP : IsUnit (Matrix.of α) := Matrix.linearIndependent_rows_iff_isUnit.1 hαi
  let N : Matrix (Fin 24) (Fin 24) ℝ := Matrix.of α * (Matrix.of α)ᵀ
  have hNG : N = (2 : ℝ) • G := by
    ext k l
    rw [Matrix.smul_apply, smul_eq_mul, ← hα k l]; exact Matrix.mul_apply
  have hN1 : N * N⁻¹ = 1 := Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).1 (hP.mul ((Matrix.isUnit_transpose _).2 hP)))
  have hGi : G * ((2 : ℝ) • N⁻¹) = 1 := by
    rw [Matrix.mul_smul, ← Matrix.smul_mul, ← hNG, hN1]
  obtain ⟨g, hg, hgα⟩ := RH.WittEight.exists_frame_equivK (K := ℝ) (n := 24) hGi hα hβ
  have hL' := evenUni_map hL g hg
  set L' := L.map (g : (Fin 24 → ℝ) →+ (Fin 24 → ℝ)) with hL'def
  have hβL : ∀ k, β k ∈ L' := fun k => ⟨α k, (S.mem _).1, hgα k⟩
  -- the rational simple roots span
  have hβi : LinearIndependent ℚ β' := S'.indep.comp _ (e'.injective.comp c.injective)
  have htop : Submodule.span ℚ (Set.range β') = ⊤ := hβi.span_eq_top_of_card_eq_finrank' (by simp)
  have hsm : ∀ (q : ℚ) (x : V24), castR 24 (q • x) = (q : ℝ) • castR 24 x := fun q x => by
    funext i; simp [castR_apply]
  have hrat : ∀ y ∈ L', ∃ w, castR 24 w = y := fun y hy => by
    refine RH.ThetaEveryRank.rat_of_dot (ratEvenUni_of_good hB) y fun v hvA => ?_
    have hv : v ∈ Submodule.span ℚ (Set.range β') := by rw [htop]; trivial
    clear hvA
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨k, rfl⟩ := hv
      obtain ⟨z, hz⟩ := (hL'.2 y).2 hy (β k) (hβL k)
      exact ⟨2 * z, by rw [show castR 24 (β' k) = β k from rfl, hz]; push_cast; ring⟩
    | zero => exact ⟨0, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨a, ha⟩ := hu
      obtain ⟨b, hb⟩ := hv
      exact ⟨a + b, by rw [map_add, dotProduct_add, ha, hb]; push_cast; ring⟩
    | smul q v _ hv =>
      obtain ⟨a, ha⟩ := hv
      exact ⟨q * a, by rw [hsm, dotProduct_smul, ha, smul_eq_mul]; push_cast; ring⟩
  let A := L'.comap (castR 24)
  have hAL : realOf A = L' := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hy
      obtain ⟨w, rfl⟩ := hrat y hy
      exact ⟨w, hy, rfl⟩
  refine ⟨A, ⟨fun x hx y hy => ?_, fun x hx => ?_, fun x hx => ?_⟩, g, hg, hAL⟩
  · obtain ⟨z, hz⟩ := (hL'.2 _).2 hx _ hy
    rw [castR_dot] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  · obtain ⟨z, hz⟩ := hL'.1 _ hx
    rw [castR_dot] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  · refine (hL'.2 _).1 fun y hy => ?_
    obtain ⟨w, rfl⟩ := hrat y hy
    obtain ⟨z, hz⟩ := hx w hy
    exact ⟨z, by rw [castR_dot, hz]; push_cast; ring⟩

/-! ## Without roots -/

section Rootless

open SPPort.SpherePacking.Dim24 SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify
open SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify.NiemeierRootless
open RH.WittSixteen.RankN (latRR embRL embRL_apply inner_embRL norm_embRL_sq embRL_injective mem_latRR
  embRL_mem_latRR evenNormSq_latRR discreteTopology_latRR isZLattice_latRR unimodular_latRR)
open scoped RealInnerProductSpace

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-- **A real even unimodular lattice without roots is the Leech lattice.** -/
theorem isometricR_leech (hL : EvenUni L) (h0 : cnt L 1 = 0) : IsometricR L (realOf leechQ) := by
  have := discreteTopology_latRR hL.1
  have := isZLattice_latRR hL.1 hL.2
  have hE : EvenNormSq (latRR L) := evenNormSq_latRR hL.1
  have hU : Unimodular (latRR L) := unimodular_latRR hL.1 hL.2
  have hR : Rootless (latRR L) := by
    intro v hv _ h2
    obtain ⟨x, hx, rfl⟩ := mem_latRR.1 hv
    rw [norm_embRL_sq] at h2
    have h3 : x ∈ {x | x ∈ L ∧ x ⬝ᵥ x = 4 * ((1 : ℕ) : ℝ)} := ⟨hx, by push_cast; linarith⟩
    rw [(Set.ncard_eq_zero (count_finite hL 1)).1 h0] at h3
    exact h3
  have hc : (shell2 (latRR L)).ncard = 196560 := by
    rw [shell2_eq]; exact minShell_ncard_eq_196560_of_even_unimodular_rootless (latRR L) hE hU hR
  have hK : CE.IsKissingConfiguration (shell2 (latRR L)) := by
    refine ⟨?_, fun x hx => hx.2, fun x y hx hy hxy => ?_⟩
    · rw [shell2_eq]; exact (finite_minShell (latRR L)).to_subtype
    · obtain ⟨n, hn⟩ := hE _ ((latRR L).sub_mem hx.1 hy.1)
      have hne : x - y ≠ 0 := sub_ne_zero.2 hxy
      have h2 : ‖x - y‖ ^ 2 ≠ 2 := hR _ ((latRR L).sub_mem hx.1 hy.1) hne
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 hne
      have hn2 : 2 ≤ n := by
        by_contra hlt
        push Not at hlt
        interval_cases n
        · have : ‖x - y‖ ^ 2 = 0 := by rw [hn]; norm_num
          nlinarith [hpos]
        · exact h2 (by rw [hn]; norm_num)
      have h4 : (4 : ℝ) ≤ ‖x - y‖ ^ 2 := by
        rw [hn]; have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        linarith
      nlinarith [norm_nonneg (x - y)]
  obtain ⟨e1, he1⟩ := Uniqueness.BS81.kissing_configuration_unique_24_bs81 _ hK hc
  obtain ⟨e, he⟩ := CE.lattice_isometric_leech_of_contactSet_is_leech (L' := latRR L) (isZLattice_latRR hL.1 hL.2)
    hU ⟨e1, he1⟩
  -- move the isometry so that it fixes `0`
  have hz : e 0 ∈ (LeechLattice : Set ℝ²⁴) := he ▸ ⟨0, (latRR L).zero_mem, rfl⟩
  let e' : ℝ²⁴ ≃ᵢ ℝ²⁴ := e.trans (IsometryEquiv.addRight (-(e 0)))
  have he' : ∀ x, e' x = e x - e 0 := fun x => by simp [e', sub_eq_add_neg]
  have he'0 : e' 0 = 0 := by rw [he', sub_self]
  let E := e'.toRealLinearIsometryEquivOfMapZero he'0
  have hEx : ∀ x, E x = e x - e 0 := he'
  have hEL : ∀ v, v ∈ latRR L ↔ E v ∈ (LeechLattice : Set ℝ²⁴) := fun v => by
    rw [hEx]
    constructor
    · intro hv
      have h1 : e v ∈ (LeechLattice : Set ℝ²⁴) := he ▸ ⟨v, hv, rfl⟩
      exact (LeechLattice).sub_mem h1 hz
    · intro hv
      have h1 : e v ∈ (LeechLattice : Set ℝ²⁴) := by
        have := (LeechLattice).add_mem hv hz
        rwa [sub_add_cancel] at this
      rw [← he] at h1
      obtain ⟨x, hx, hex⟩ := h1
      rwa [← e.injective hex]
  -- in the coordinates of `ℝ²⁴ = Fin 24 → ℝ`
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  have hcast : ∀ q : V24, embRL (castR 24 q) = RH.PlaneJoins.toR24 q := fun q => by
    rw [← emb_eq_toR24]
    ext i
    rfl
  let W : (Fin 24 → ℝ) ≃ₗ[ℝ] ℝ²⁴ := (WithLp.linearEquiv 2 ℝ (Fin 24 → ℝ)).symm
  let g : (Fin 24 → ℝ) ≃ₗ[ℝ] (Fin 24 → ℝ) := (W.trans E.toLinearEquiv).trans W.symm
  have hemb : ∀ x, embRL x = (Real.sqrt 2)⁻¹ • W x := fun x => by ext i; rfl
  have hgE : ∀ x, embRL (g x) = E (embRL x) := fun x => by
    rw [hemb, hemb, map_smul]
    congr 1
  have hgd : ∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y := fun x y => by
    have h1 : ⟪embRL (g x), embRL (g y)⟫ = ⟪embRL x, embRL y⟫ := by
      rw [hgE, hgE, LinearIsometryEquiv.inner_map_map]
    rw [inner_embRL, inner_embRL] at h1
    linarith
  have hmem : ∀ x, x ∈ L ↔ embRL x ∈ latRR L := fun x =>
    ⟨embRL_mem_latRR, fun h => by
      obtain ⟨y, hy, hyx⟩ := mem_latRR.1 h
      rwa [← embRL_injective hyx]⟩
  have hLe : ∀ x, x ∈ realOf leechQ ↔ embRL x ∈ (LeechLattice : Set ℝ²⁴) := fun x => by
    rw [show (embRL x ∈ (LeechLattice : Set ℝ²⁴)) ↔ _ from RH.PlaneJoins.mem_leech_iff (embRL x)]
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, (hcast q).symm⟩
    · rintro ⟨q, hq, h⟩; exact ⟨q, hq, embRL_injective ((hcast q).trans h)⟩
  refine ⟨g, hgd, ?_⟩
  ext y
  rw [hLe]
  constructor
  · intro hy
    refine ⟨g.symm y, ?_, g.apply_symm_apply y⟩
    show g.symm y ∈ L
    rw [hmem, hEL, ← hgE, g.apply_symm_apply]
    exact hy
  · rintro ⟨x, hx, rfl⟩
    show embRL (g x) ∈ _
    rw [hgE, ← hEL, ← hmem]
    exact hx

end Rootless

/-! ## The theorem -/

/-- **Niemeier's theorem over `ℝ`**: every even unimodular lattice of `ℝ²⁴` is isometric to one of the 24. -/
theorem niemeierR_exists (hL : EvenUni L) : ∃ i : Fin 24, IsometricR L (realOf (classLat i)) := by
  by_cases h0 : cnt L 1 = 0
  · exact ⟨23, isometricR_leech hL h0⟩
  · obtain ⟨A, hA, hLA⟩ := exists_rational hL h0
    obtain ⟨i, hi⟩ := niemeier_exists hA
    exact ⟨i, hLA.trans (isometricR_of_isIsom hi)⟩

/-- The real points of the 24 lattices are pairwise non-isometric. -/
theorem realOf_classLat_not_isometric {i j : Fin 24} (hij : i ≠ j) :
    ¬ IsometricR (realOf (classLat i)) (realOf (classLat j)) := by
  intro h
  by_cases hi : i = 23
  · have hj : j ≠ 23 := fun h' => hij (hi.trans h'.symm)
    exact classLat_not_isIsom hij.symm (isIsom_of_isometricR (classLat_good j hj) h.symm)
  · exact classLat_not_isIsom hij (isIsom_of_isometricR (classLat_good i hi) h)

/-- **Niemeier's theorem over `ℝ`: exactly one of the 24.** -/
theorem niemeierR_existsUnique (hL : EvenUni L) : ∃! i : Fin 24, IsometricR L (realOf (classLat i)) := by
  obtain ⟨i, hi⟩ := niemeierR_exists hL
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra hij
  exact realOf_classLat_not_isometric hij (hj.symm.trans hi)

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.isometricR_of_isIsom
#print axioms RH.NiemeierClasses.isIsom_of_isometricR
#print axioms RH.NiemeierClasses.exists_real_relab
#print axioms RH.NiemeierClasses.exists_rational
#print axioms RH.NiemeierClasses.isometricR_leech
#print axioms RH.NiemeierClasses.niemeierR_exists
#print axioms RH.NiemeierClasses.realOf_classLat_not_isometric
#print axioms RH.NiemeierClasses.niemeierR_existsUnique
