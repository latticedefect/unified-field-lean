import Mathlib

/-!
# The faces of a polyhedron are its sets of tight inequalities

Tom, 2026-12-25: "now prove the cosmohedron as a polytope".

A polyhedron cut out by finitely many linear inequalities `b i ≤ ℓ i x` on a hyperplane `e x = c`. Mathlib has exposed faces
(`IsExposed`) and Krein–Milman; it has no faces of polyhedra. Here, with `tight x` the set of inequalities that are equalities at `x`:

* `exists_extend`: if every inequality tight at `x` is tight at `y`, the segment from `y` to `x` goes on a little past `x` inside the
  polyhedron.
* **`exposed_iff`**: the nonempty exposed faces are exactly the sets `{y | tight x ⊆ tight y}`, `x` a point of the polyhedron.
* **`facesIso`**: so a surjection `g` onto a partial order with `g x ≤ g y ↔ tight x ⊆ tight y` gives an order-reversing isomorphism from
  the nonempty exposed faces onto it.
* **`exists_convexHull`**: a compact polyhedron is the convex hull of finitely many points.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PositiveGeometry.Polyhedron

open Filter Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
variable {ι : Type*} [Finite ι]

/-- The points of the hyperplane `e x = c` with `b i ≤ ℓ i x` for every `i`. -/
def poly (ℓ : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (e : E →L[ℝ] ℝ) (c : ℝ) : Set E := {x | e x = c ∧ ∀ i, b i ≤ ℓ i x}

/-- The inequalities that are equalities at `x`. -/
def tight (ℓ : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (x : E) : Set ι := {i | ℓ i x = b i}

variable {ℓ : ι → E →L[ℝ] ℝ} {b : ι → ℝ} {e : E →L[ℝ] ℝ} {c : ℝ}

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [Finite ι] in
theorem convex_poly : Convex ℝ (poly ℓ b e c) := by
  intro x hx y hy s t hs ht hst
  refine ⟨?_, fun i => ?_⟩
  · rw [map_add, map_smul, map_smul, hx.1, hy.1, smul_eq_mul, smul_eq_mul, ← add_mul, hst, one_mul]
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hx.2 i) hs
    have h2 := mul_le_mul_of_nonneg_left (hy.2 i) ht
    have h3 : s * b i + t * b i = b i := by rw [← add_mul, hst, one_mul]
    linarith

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [Finite ι] in
theorem isClosed_poly : IsClosed (poly ℓ b e c) := by
  have : poly ℓ b e c = {x | e x = c} ∩ ⋂ i, {x | b i ≤ ℓ i x} := by ext x; simp [poly]
  rw [this]
  exact (isClosed_eq e.continuous continuous_const).inter
    (isClosed_iInter fun i => isClosed_le continuous_const (ℓ i).continuous)

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
/-- **Going past `x`.** -/
theorem exists_extend {x y : E} (hx : x ∈ poly ℓ b e c) (hy : y ∈ poly ℓ b e c) (h : tight ℓ b x ⊆ tight ℓ b y) :
    ∃ δ : ℝ, 0 < δ ∧ x + δ • (x - y) ∈ poly ℓ b e c := by
  have hev : ∀ i, ∀ᶠ δ : ℝ in 𝓝[>] 0, b i ≤ ℓ i x + δ * (ℓ i x - ℓ i y) := by
    intro i
    by_cases hi : i ∈ tight ℓ b x
    · have h1 : ℓ i x = b i := hi
      have h2 : ℓ i y = b i := h hi
      exact Eventually.of_forall fun δ => by rw [h1, h2]; simp
    · have h1 : b i < ℓ i x := lt_of_le_of_ne (hx.2 i) (Ne.symm hi)
      have hc : Continuous fun δ : ℝ => ℓ i x + δ * (ℓ i x - ℓ i y) := by fun_prop
      have h2 := hc.tendsto 0
      simp only [zero_mul, add_zero] at h2
      exact ((h2.eventually (lt_mem_nhds h1)).mono fun _ h3 => h3.le).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, h1, h2⟩ := ((eventually_all.2 hev).and self_mem_nhdsWithin).exists
  refine ⟨δ, h2, ?_, fun i => ?_⟩
  · rw [map_add, map_smul, map_sub, hx.1, hy.1]
    simp
  · rw [map_add, map_smul, map_sub, smul_eq_mul]
    exact h1 i

/-- The points at which every inequality tight at `x` is tight. -/
def faceAt (ℓ : ι → E →L[ℝ] ℝ) (b : ι → ℝ) (e : E →L[ℝ] ℝ) (c : ℝ) (x : E) : Set E :=
  {y | y ∈ poly ℓ b e c ∧ tight ℓ b x ⊆ tight ℓ b y}

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
theorem faceAt_exposed (x : E) : IsExposed ℝ (poly ℓ b e c) (faceAt ℓ b e c x) := by
  classical
  have := Fintype.ofFinite ι
  intro _
  let T : Finset ι := Finset.univ.filter fun i => i ∈ tight ℓ b x
  have hT : ∀ i, i ∈ T ↔ i ∈ tight ℓ b x := fun i => by simp [T]
  refine ⟨-∑ i ∈ T, ℓ i, ?_⟩
  have hl : ∀ y : E, (-∑ i ∈ T, ℓ i) y = -∑ i ∈ T, ℓ i y := fun y => by simp
  ext y
  constructor
  · rintro ⟨hy, hxy⟩
    refine ⟨hy, fun z hz => ?_⟩
    rw [hl, hl, neg_le_neg_iff]
    refine Finset.sum_le_sum fun i hi => ?_
    have h1 : ℓ i y = b i := hxy ((hT i).1 hi)
    rw [h1]
    exact hz.2 i
  · rintro ⟨hy, hmax⟩
    refine ⟨hy, ?_⟩
    by_cases hne : (faceAt ℓ b e c x).Nonempty
    · obtain ⟨z, hz, hxz⟩ := hne
      have h1 := hmax z hz
      rw [hl, hl, neg_le_neg_iff] at h1
      have h2 : ∑ i ∈ T, (ℓ i y - b i) = 0 := by
        refine le_antisymm ?_ (Finset.sum_nonneg fun i _ => sub_nonneg.2 (hy.2 i))
        rw [Finset.sum_sub_distrib]
        have h3 : ∑ i ∈ T, ℓ i z = ∑ i ∈ T, b i := Finset.sum_congr rfl fun i hi => hxz ((hT i).1 hi)
        linarith
      intro i hi
      have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.2 (hy.2 i)).1 h2 i ((hT i).2 hi)
      exact sub_eq_zero.1 h3
    · rename_i h
      exact absurd h hne

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
/-- **The nonempty exposed faces are the sets of points with prescribed tight inequalities.** -/
theorem exposed_iff (F : Set E) : (IsExposed ℝ (poly ℓ b e c) F ∧ F.Nonempty) ↔
    ∃ x ∈ poly ℓ b e c, F = faceAt ℓ b e c x := by
  classical
  constructor
  · rintro ⟨hF, hne⟩
    obtain ⟨l, hl⟩ := hF hne
    obtain ⟨x, hx, hmin⟩ : ∃ x ∈ F, ∀ y ∈ F, (tight ℓ b x).ncard ≤ (tight ℓ b y).ncard := by
      have hs : ((fun x => (tight ℓ b x).ncard) '' F).Nonempty := hne.image _
      obtain ⟨x, hx, hxe⟩ := Nat.sInf_mem hs
      refine ⟨x, hx, fun y hy => ?_⟩
      simp only at hxe
      rw [hxe]
      exact Nat.sInf_le ⟨y, hy, rfl⟩
    have hxF := hx
    rw [hl] at hx
    refine ⟨x, hx.1, Set.Subset.antisymm (fun y hy => ?_) (fun y hy => ?_)⟩
    · have hyF := hy
      rw [hl] at hy
      refine ⟨hy.1, ?_⟩
      have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ F := by
        rw [hl]
        refine ⟨convex_poly hx.1 hy.1 (by norm_num) (by norm_num) (by norm_num), fun z hz => ?_⟩
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        linarith [hx.2 z hz, hy.2 z hz]
      have hsub : tight ℓ b ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ⊆ tight ℓ b x ∩ tight ℓ b y := by
        intro i hi
        have h1 : ℓ i ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = b i := hi
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h1
        have h2 := hx.1.2 i
        have h3 := hy.1.2 i
        exact ⟨show ℓ i x = b i by linarith, show ℓ i y = b i by linarith⟩
      have h1 := hmin _ hm
      have h2 : tight ℓ b x ∩ tight ℓ b y = tight ℓ b x :=
        Set.eq_of_subset_of_ncard_le Set.inter_subset_left (h1.trans (Set.ncard_le_ncard hsub (Set.toFinite _)))
          (Set.toFinite _)
      exact Set.inter_eq_left.1 h2
    · obtain ⟨hyP, hxy⟩ := hy
      obtain ⟨δ, hδ, hz⟩ := exists_extend hx.1 hyP hxy
      have h1 := hx.2 _ hz
      rw [map_add, map_smul, map_sub, smul_eq_mul] at h1
      have h2 : l x ≤ l y := by
        by_contra h3
        push Not at h3
        have := mul_pos hδ (sub_pos.2 h3)
        linarith
      rw [hl]
      exact ⟨hyP, fun z hz' => (hx.2 z hz').trans h2⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨faceAt_exposed x, x, hx, subset_rfl⟩

/-- The nonempty exposed faces, ordered by inclusion. -/
abbrev Faces (P : Set E) : Type _ := {F : Set E // IsExposed ℝ P F ∧ F.Nonempty}

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
/-- **The face lattice from the tight sets.** `g` sends a point to a partial order, onto, with `g x ≤ g y` exactly when every inequality
tight at `x` is tight at `y`. Then the nonempty exposed faces are that partial order reversed. -/
theorem facesIso {β : Type*} [PartialOrder β] (g : poly ℓ b e c → β) (hs : Function.Surjective g)
    (hg : ∀ x y : poly ℓ b e c, g x ≤ g y ↔ tight ℓ b x ⊆ tight ℓ b y) :
    ∃ Φ : Faces (poly ℓ b e c) ≃o βᵒᵈ, ∀ m : β, ((Φ.symm (OrderDual.toDual m)).1 : Set E) = {y | ∃ h : y ∈ poly ℓ b e c, m ≤ g ⟨y, h⟩} := by
  let face : β → Set E := fun m => {y | ∃ h : y ∈ poly ℓ b e c, m ≤ g ⟨y, h⟩}
  have hface : ∀ x : poly ℓ b e c, face (g x) = faceAt ℓ b e c x := by
    intro x
    ext y
    constructor
    · rintro ⟨h, h1⟩
      exact ⟨h, (hg x ⟨y, h⟩).1 h1⟩
    · rintro ⟨h, h1⟩
      exact ⟨h, (hg x ⟨y, h⟩).2 h1⟩
  have hmem : ∀ m, IsExposed ℝ (poly ℓ b e c) (face m) ∧ (face m).Nonempty := by
    intro m
    obtain ⟨x, rfl⟩ := hs m
    rw [hface]
    exact (exposed_iff _).2 ⟨x, x.2, rfl⟩
  have hle : ∀ m m' : β, face m ⊆ face m' ↔ m' ≤ m := by
    intro m m'
    constructor
    · intro h
      obtain ⟨x, rfl⟩ := hs m
      obtain ⟨_, h1⟩ := h (show (x : E) ∈ face (g x) from ⟨x.2, le_rfl⟩)
      exact h1
    · rintro h y ⟨h1, h2⟩
      exact ⟨h1, h.trans h2⟩
  let Ψ : βᵒᵈ ↪o Faces (poly ℓ b e c) :=
    OrderEmbedding.ofMapLEIff (fun m => ⟨face (OrderDual.ofDual m), hmem _⟩) fun m m' => hle _ _
  have hsurj : Function.Surjective Ψ := by
    rintro ⟨F, hF⟩
    obtain ⟨x, hx, rfl⟩ := (exposed_iff F).1 hF
    exact ⟨OrderDual.toDual (g ⟨x, hx⟩), Subtype.ext (hface ⟨x, hx⟩)⟩
  refine ⟨(RelIso.ofSurjective Ψ hsurj).symm, fun m => ?_⟩
  rfl

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
/-- An extreme point is determined by its tight inequalities. -/
theorem extreme_eq {x y : E} (hx : x ∈ (poly ℓ b e c).extremePoints ℝ) (hy : y ∈ poly ℓ b e c)
    (h : tight ℓ b x ⊆ tight ℓ b y) : y = x := by
  obtain ⟨δ, hδ, hz⟩ := exists_extend hx.1 hy h
  refine hx.2 hy hz ⟨δ / (1 + δ), 1 / (1 + δ), by positivity, by positivity, by field_simp; ring, ?_⟩
  have h1 : (1 : ℝ) + δ ≠ 0 := by positivity
  rw [smul_add, smul_smul, smul_sub]
  have h2 : (1 / (1 + δ) * δ) = δ / (1 + δ) := by ring
  rw [h2]
  have h3 : (δ / (1 + δ)) • y + ((1 / (1 + δ)) • x + ((δ / (1 + δ)) • x - (δ / (1 + δ)) • y))
      = (1 / (1 + δ) + δ / (1 + δ)) • x := by rw [add_smul]; abel
  rw [h3, show (1 / (1 + δ) + δ / (1 + δ) : ℝ) = 1 by field_simp, one_smul]

/-- **A compact polyhedron is the convex hull of finitely many points.** -/
theorem exists_convexHull [T2Space E] [LocallyConvexSpace ℝ E] (hc : IsCompact (poly ℓ b e c)) :
    ∃ s : Finset E, poly ℓ b e c = convexHull ℝ (s : Set E) := by
  have hfin : ((poly ℓ b e c).extremePoints ℝ).Finite :=
    Set.Finite.of_finite_image (Set.toFinite _) (f := tight ℓ b) fun x hx y hy hxy =>
      (extreme_eq hx hy.1 (by rw [hxy])).symm
  refine ⟨hfin.toFinset, ?_⟩
  rw [hfin.coe_toFinset]
  exact (closure_convexHull_extremePoints hc convex_poly).symm.trans (hfin.isClosed_convexHull ℝ).closure_eq

end RH.PositiveGeometry.Polyhedron

#print axioms RH.PositiveGeometry.Polyhedron.exposed_iff
#print axioms RH.PositiveGeometry.Polyhedron.facesIso
#print axioms RH.PositiveGeometry.Polyhedron.exists_convexHull
