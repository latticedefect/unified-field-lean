import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Vendor.Whole.Dec29.PentagonFour.Dissection

/-!
# The pentagon's own symmetries cannot cut it in four

Tom, 2026-12-29: "a regular pentagon can be partitioned into 4 congruent connected polygonal pieces", "rotate or reflection 144
degrees", "its the same turn reflect turn reflect", "prove it in lean and wire it".

**What the tree had**, used here by name: the four-part cut itself (`Pentagon.exists_regularPentagon_four_congruent_dissection`, the
proof of dtq1997, Apache-2.0, in this folder), the pentagon's vertices and their two distances
(`Pentagon.dist_pentagonVertex_succ`, `dist_pentagonVertex_add_two`), and that each vertex is extreme (`pentagonVertex_extreme`).

* **`orbit_count`**: if `n` moved copies of a set meet a free orbit of a finite group in exactly one copy per point, `n` divides the
  order of the group.
* **`region_count`**: a region that contains a neighbourhood of `c` and is cut into `n` closed congruent parts, with disjoint interiors,
  by motions from a finite group that fixes `c`: `n` divides the order of the group. The region need not be symmetric.
* **`card_symmetries_dvd`**: the symmetries of the regular pentagon form a group whose order divides 10.
* **`parts_dvd_ten`**: a cut of the regular pentagon into `n` closed congruent parts by its own symmetries has `n ∣ 10`.
* **`four_needs_another_motion`**: in every cut into four congruent closed parts, some part is moved by a motion that is no symmetry of
  the pentagon.

**What it teaches.** With the centre as pivot, turn and reflect close after ten places, five mirror pairs, and the cut has to match the
pairs in twos. Five is odd. So the 144° turn that cuts the pentagon in four must turn about another point (`Motions.lean`).

**Triviality check.** `orbit_count` is counting cosets of nothing: a bijection `Fin n × T ≃ G`. The work is in finding a free orbit off
the boundaries (Baire, and that a motion fixing an open set is the identity) and in bounding the symmetry group. The remark `4 ∤ 10`
for orbits is in the notes of github.com/cat-state/pent (2026-12-29), found independently here; the statement for closed parts of a region
is proved here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PentagonFour

open Set Pentagon

/-! ### Counting on one free orbit -/

/-- **Copies of a set that meet a free orbit once at every point**: their number divides the order of the group. -/
theorem orbit_count {G X : Type*} [Group G] [MulAction G X] {n : ℕ} (g : Fin n → G) (S : Set X) (x : X)
    (hone : ∀ h : G, ∃! i, h • x ∈ (fun y => g i • y) '' S) : n ∣ Nat.card G := by
  have key : ∀ (h : G) (i : Fin n), h • x ∈ (fun y => g i • y) '' S ↔ ((g i)⁻¹ * h) • x ∈ S := by
    intro h i
    constructor
    · rintro ⟨y, hy, e⟩
      rw [mul_smul, ← e, inv_smul_smul]; exact hy
    · intro hy
      exact ⟨_, hy, by simp only [mul_smul, smul_inv_smul]⟩
  let T : Set G := {h | h • x ∈ S}
  let e : Fin n × T → G := fun p => g p.1 * p.2.1
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨i, t⟩ ⟨j, u⟩ h
      have hi : (e (i, t)) • x ∈ (fun y => g i • y) '' S := (key _ _).2 (by
        change ((g i)⁻¹ * (g i * t.1)) • x ∈ S; rw [inv_mul_cancel_left]; exact t.2)
      have hj : (e (i, t)) • x ∈ (fun y => g j • y) '' S := (key _ _).2 (by
        rw [h]; change ((g j)⁻¹ * (g j * u.1)) • x ∈ S; rw [inv_mul_cancel_left]; exact u.2)
      obtain rfl : i = j := (hone _).unique hi hj
      have : t.1 = u.1 := mul_left_cancel (a := g i) h
      rw [Subtype.ext this]
    · intro h
      obtain ⟨i, hi, -⟩ := hone h
      exact ⟨(i, ⟨(g i)⁻¹ * h, (key h i).1 hi⟩), by simp [e]⟩
  rw [← Nat.card_congr (Equiv.ofBijective e he), Nat.card_prod, Nat.card_fin]
  exact dvd_mul_right _ _

/-! ### A free orbit off the boundaries -/

/-- A motion of the plane that agrees with the identity on an open set is the identity. -/
theorem eq_one_of_fixes_open (f : Plane ≃ᵢ Plane) {U : Set Plane} (hU : IsOpen U) (hne : U.Nonempty) (h : ∀ x ∈ U, f x = x) :
    f = 1 := by
  have e : f.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap = AffineMap.id ℝ Plane := by
    apply AffineMap.ext_on (hU.affineSpan_eq_top hne)
    intro x hx
    simpa using h x hx
  ext1 x
  have := DFunLike.congr_fun e x
  simpa using this

/-- The points a motion other than the identity moves are open and dense. -/
theorem moved_dense (f : Plane ≃ᵢ Plane) (hf : f ≠ 1) : IsOpen {x | f x ≠ x} ∧ Dense {x | f x ≠ x} := by
  have hc : IsClosed {x | f x = x} := isClosed_eq f.continuous continuous_id
  refine ⟨hc.isOpen_compl, ?_⟩
  have : interior {x | f x = x} = ∅ := by
    by_contra h
    exact hf (eq_one_of_fixes_open f (U := interior {y | f y = y}) isOpen_interior (nonempty_iff_ne_empty.2 h) fun x hx =>
      (interior_subset hx : x ∈ {y | f y = y}))
  simpa [compl_setOf] using interior_eq_empty_iff_dense_compl.1 this

/-- **A region cut by a finite group of motions about one of its inner points**: the number of parts divides the order of the group. The
region need not be symmetric. -/
theorem region_count (G : Subgroup (Plane ≃ᵢ Plane)) [Finite G] {c : Plane} (hc : ∀ g ∈ G, g c = c) {P : Set Plane}
    (hP : c ∈ interior P) {n : ℕ} (f : Fin n → G) {S : Set Plane} (hS : IsClosed S)
    (hcov : (⋃ i, (f i : Plane ≃ᵢ Plane) '' S) = P)
    (hdis : Pairwise fun i j => Disjoint (interior ((f i : Plane ≃ᵢ Plane) '' S)) (interior ((f j : Plane ≃ᵢ Plane) '' S))) :
    n ∣ Nat.card G := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hP
  -- the good points: no element of `G` carries them to the boundary of a part
  let B : Fin n → Set Plane := fun i => frontier ((f i : Plane ≃ᵢ Plane) '' S)
  have hcl : ∀ i, IsClosed ((f i : Plane ≃ᵢ Plane) '' S) := fun i => (f i : Plane ≃ᵢ Plane).toHomeomorph.isClosedMap S hS
  have hopen : ∀ p : G × Fin n, IsOpen {x | (p.1 : Plane ≃ᵢ Plane) x ∉ B p.2} := fun p =>
    (isClosed_frontier.preimage (p.1 : Plane ≃ᵢ Plane).continuous).isOpen_compl
  have hdense : ∀ p : G × Fin n, Dense {x | (p.1 : Plane ≃ᵢ Plane) x ∉ B p.2} := fun p => by
    have h0 : Dense (B p.2)ᶜ := interior_eq_empty_iff_dense_compl.1 (interior_frontier (hcl p.2))
    exact h0.preimage (p.1 : Plane ≃ᵢ Plane).toHomeomorph.isOpenMap
  have hD : Dense (⋂ p : G × Fin n, {x | (p.1 : Plane ≃ᵢ Plane) x ∉ B p.2}) := dense_iInter_of_isOpen hopen hdense
  obtain ⟨x, hx, hxr⟩ := hD.inter_open_nonempty (Metric.ball c r) Metric.isOpen_ball ⟨c, Metric.mem_ball_self hr⟩
  have hxgood : ∀ (g : G) (i : Fin n), (g : Plane ≃ᵢ Plane) x ∉ B i := fun g i => mem_iInter.1 hxr (g, i)
  have horb : ∀ g : G, (g : Plane ≃ᵢ Plane) x ∈ P := fun g => by
    apply interior_subset; apply hball
    rw [Metric.mem_ball]
    calc dist ((g : Plane ≃ᵢ Plane) x) c = dist ((g : Plane ≃ᵢ Plane) x) ((g : Plane ≃ᵢ Plane) c) := by rw [hc g g.2]
      _ = dist x c := (g : Plane ≃ᵢ Plane).dist_eq x c
      _ < r := hx
  letI : MulAction G Plane :=
    { smul := fun g y => (g : Plane ≃ᵢ Plane) y
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  refine orbit_count (G := G) f S x fun g => ?_
  change ∃! i, (g : Plane ≃ᵢ Plane) x ∈ (f i : Plane ≃ᵢ Plane) '' S
  have hin : ∀ i, (g : Plane ≃ᵢ Plane) x ∈ (f i : Plane ≃ᵢ Plane) '' S → (g : Plane ≃ᵢ Plane) x ∈ interior ((f i : Plane ≃ᵢ Plane) '' S) :=
    fun i hi => by
      by_contra h
      exact hxgood g i ⟨subset_closure hi, h⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov.symm ▸ horb g : (g : Plane ≃ᵢ Plane) x ∈ ⋃ i, (f i : Plane ≃ᵢ Plane) '' S)
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra hne
  exact (disjoint_left.1 (hdis hne) (hin j hj)) (hin i hi)

/-! ### The symmetries of the pentagon -/

/-- The motions that take the regular pentagon onto itself. -/
def symmetries : Subgroup (Plane ≃ᵢ Plane) where
  carrier := {f | f '' regularPentagon = regularPentagon}
  one_mem' := by simp [IsometryEquiv.coe_one]
  mul_mem' := by
    intro a b ha hb
    change (fun x => a (b x)) '' regularPentagon = _
    rw [← image_image a b, hb, ha]
  inv_mem' := by
    intro a ha
    change (a⁻¹ : Plane ≃ᵢ Plane) '' regularPentagon = regularPentagon
    conv_lhs => rw [← ha]
    rw [image_image]; simp

theorem extreme_vertices : regularPentagon.extremePoints ℝ = range pentagonVertex := by
  apply Subset.antisymm extremePoints_convexHull_subset
  rintro _ ⟨k, rfl⟩
  by_contra h
  -- the hull is the hull of its extreme points, which are other vertices
  have hsub : regularPentagon.extremePoints ℝ ⊆ range pentagonVertex \ {pentagonVertex k} := fun x hx =>
    ⟨extremePoints_convexHull_subset hx, fun e => h (by rw [mem_singleton_iff] at e; exact e ▸ hx)⟩
  have hkm : closure (convexHull ℝ (regularPentagon.extremePoints ℝ)) = regularPentagon :=
    closure_convexHull_extremePoints isCompact_regularPentagon (convex_convexHull ℝ _)
  have hfin : (range pentagonVertex \ {pentagonVertex k}).Finite := (finite_range _).subset diff_subset
  have : pentagonVertex k ∈ convexHull ℝ (range pentagonVertex \ {pentagonVertex k}) := by
    have h1 : closure (convexHull ℝ (regularPentagon.extremePoints ℝ)) ⊆ convexHull ℝ (range pentagonVertex \ {pentagonVertex k}) :=
      closure_minimal (convexHull_mono hsub) (hfin.isCompact_convexHull ℝ).isClosed
    exact h1 (hkm.symm ▸ subset_convexHull ℝ _ (mem_range_self k))
  exact pentagonVertex_extreme k this

theorem symmetry_vertex (f : symmetries) (k : Fin 5) : ∃ j, pentagonVertex j = (f : Plane ≃ᵢ Plane) (pentagonVertex k) := by
  have hk : pentagonVertex k ∈ regularPentagon.extremePoints ℝ := extreme_vertices ▸ mem_range_self k
  rw [mem_extremePoints_iff_left] at hk
  have hf : (f : Plane ≃ᵢ Plane) '' regularPentagon = regularPentagon := f.2
  let A := (f : Plane ≃ᵢ Plane).toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  have hA : ⇑A = (f : Plane ≃ᵢ Plane) := by ext1 x; simp [A]
  have : (f : Plane ≃ᵢ Plane) (pentagonVertex k) ∈ range pentagonVertex := by
    rw [← extreme_vertices, mem_extremePoints_iff_left]
    refine ⟨hf ▸ mem_image_of_mem _ hk.1, ?_⟩
    intro y hy z hz hyz
    obtain ⟨y', hy', rfl⟩ := hf.symm ▸ hy
    obtain ⟨z', hz', rfl⟩ := hf.symm ▸ hz
    have h := image_openSegment ℝ A y' z'
    rw [hA] at h
    rw [← h] at hyz
    obtain ⟨w, hw, e⟩ := hyz
    rw [(f : Plane ≃ᵢ Plane).injective e] at hw
    rw [hk.2 y' hy' z' hz' hw]
  exact this

/-- Where a symmetry sends a vertex. -/
def place (f : symmetries) (k : Fin 5) : Fin 5 := (symmetry_vertex f k).choose

theorem place_spec (f : symmetries) (k : Fin 5) : pentagonVertex (place f k) = (f : Plane ≃ᵢ Plane) (pentagonVertex k) :=
  (symmetry_vertex f k).choose_spec

/-- Symmetries as permutations of the five vertices. -/
def placeHom : symmetries →* Equiv.Perm (Fin 5) :=
  MonoidHom.toHomPerm
    { toFun := fun f => (place f : Function.End (Fin 5))
      map_one' := by
        funext k; apply pentagonVertex_injective; rw [place_spec]; rfl
      map_mul' := by
        intro a b; funext k; apply pentagonVertex_injective
        change pentagonVertex (place (a * b) k) = pentagonVertex (place a (place b k))
        rw [place_spec, place_spec, place_spec]; rfl }

theorem placeHom_apply (f : symmetries) (k : Fin 5) : placeHom f k = place f k := rfl

/-- The side and the diagonal differ. -/
theorem side_ne_diagonal : pentagonSideLength ≠ pentagonDiagonalLength := by
  unfold pentagonSideLength pentagonDiagonalLength
  have hp := Real.pi_pos
  have : Real.sin (Real.pi / 5) < Real.sin (2 * Real.pi / 5) :=
    Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  intro h; linarith

/-- The permutations of five places in a ring that keep neighbours neighbours: ten of them. -/
def ringPerms : Subgroup (Equiv.Perm (Fin 5)) where
  carrier := {σ | ∀ k, σ (k + 1) = σ k + 1 ∨ σ k = σ (k + 1) + 1}
  one_mem' := fun k => Or.inl rfl
  mul_mem' := by
    intro a b ha hb k
    change a (b (k + 1)) = a (b k) + 1 ∨ a (b k) = a (b (k + 1)) + 1
    rcases hb k with h | h
    · rw [h]; exact ha _
    · rw [h]; exact (ha _).symm
  inv_mem' := by
    have : ∀ σ : Equiv.Perm (Fin 5), (∀ k, σ (k + 1) = σ k + 1 ∨ σ k = σ (k + 1) + 1) →
        ∀ k, σ⁻¹ (k + 1) = σ⁻¹ k + 1 ∨ σ⁻¹ k = σ⁻¹ (k + 1) + 1 := by decide +kernel
    exact fun {σ} h => this σ h

instance : DecidablePred (· ∈ ringPerms) := fun σ =>
  inferInstanceAs (Decidable (∀ k, σ (k + 1) = σ k + 1 ∨ σ k = σ (k + 1) + 1))

theorem card_ringPerms : Nat.card ringPerms = 10 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel

theorem placeHom_mem (f : symmetries) : placeHom f ∈ ringPerms := by
  intro k
  rw [placeHom_apply, placeHom_apply]
  have hd : dist (pentagonVertex (place f (k + 1))) (pentagonVertex (place f k)) = pentagonSideLength := by
    rw [place_spec, place_spec, IsometryEquiv.dist_eq, dist_pentagonVertex_succ]
  have hne : place f (k + 1) ≠ place f k := by
    intro h; rw [h, dist_self] at hd; exact pentagonSideLength_pos.ne hd
  generalize place f (k + 1) = a at hd hne ⊢
  generalize place f k = b at hd hne ⊢
  have cases : ∀ a b : Fin 5, a ≠ b → a = b + 1 ∨ b = a + 1 ∨ a = b + 2 ∨ b = a + 2 := by decide
  rcases cases a b hne with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · rw [h, dist_pentagonVertex_add_two] at hd; exact absurd hd.symm side_ne_diagonal
  · rw [h, dist_comm, dist_pentagonVertex_add_two] at hd; exact absurd hd.symm side_ne_diagonal

/-- The five vertices span the plane. -/
theorem vertices_span : affineSpan ℝ (range pentagonVertex) = ⊤ :=
  affineSpan_eq_top_of_nonempty_interior nonempty_interior_regularPentagon

theorem placeHom_injective : Function.Injective placeHom := by
  intro a b h
  apply Subtype.ext
  have e : (a : Plane ≃ᵢ Plane).toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap =
      (b : Plane ≃ᵢ Plane).toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap := by
    apply AffineMap.ext_on vertices_span
    rintro _ ⟨k, rfl⟩
    have := congrArg pentagonVertex (DFunLike.congr_fun h k)
    rw [placeHom_apply, placeHom_apply, place_spec, place_spec] at this
    simpa using this
  ext1 x
  have := DFunLike.congr_fun e x
  simpa using this

/-- **The symmetries of the regular pentagon are at most ten**: their number divides 10. -/
theorem card_symmetries_dvd : Nat.card symmetries ∣ 10 := by
  rw [← card_ringPerms]
  exact Subgroup.card_dvd_of_injective (placeHom.codRestrict ringPerms placeHom_mem) fun a b h =>
    placeHom_injective (congrArg Subtype.val h)

instance : Finite symmetries := Finite.of_injective _ placeHom_injective

/-- The centre: the mean of the vertices. -/
theorem sum_vertices : ∑ k, pentagonVertex k = 0 := by
  have hrot : pentagonRotation (∑ k, pentagonVertex k) = ∑ k, pentagonVertex k := by
    rw [map_sum]
    simp only [pentagonRotation_pentagonVertex]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin 5)) pentagonVertex
  set s := ∑ k, pentagonVertex k with hs
  have h0 := congrArg (fun p : Plane => p 0) hrot
  have h1 := congrArg (fun p : Plane => p 1) hrot
  simp only [pentagonRotation, linearRotate_apply_zero, linearRotate_apply_one] at h0 h1
  have hc : Real.cos (2 * Real.pi / 5) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi / 5)
  set C := Real.cos (2 * Real.pi / 5)
  set D := Real.sin (2 * Real.pi / 5)
  have hpos : 0 < 2 * (1 - C) := by linarith
  have e0 : 2 * (1 - C) * s 0 = 0 := by linear_combination (C - 1) * h0 + D * h1 - s 0 * hcs
  have e1 : 2 * (1 - C) * s 1 = 0 := by linear_combination (C - 1) * h1 - D * h0 - s 1 * hcs
  apply Plane.ext
  · simpa [hpos.ne'] using e0
  · simpa [hpos.ne'] using e1

/-- Every symmetry fixes the centre. -/
theorem symmetry_fixes (f : Plane ≃ᵢ Plane) (hf : f ∈ symmetries) : f 0 = 0 := by
  let F : symmetries := ⟨f, hf⟩
  let A := f.toRealAffineIsometryEquiv
  have hA : ∀ x, A x = f x := fun x => by simp [A]
  have hlin : ∀ x, f x = A.linearIsometryEquiv x + f 0 := fun x => by
    have h := A.map_vadd (0 : Plane) x
    rw [vadd_eq_add, add_zero, vadd_eq_add, hA, hA] at h
    exact h
  have h1 : ∑ k, f (pentagonVertex k) = 0 := by
    rw [← sum_vertices, ← Equiv.sum_comp (placeHom F) pentagonVertex]
    exact Finset.sum_congr rfl fun k _ => by rw [placeHom_apply, place_spec]
  have h2 : ∑ k, f (pentagonVertex k) = (5 : ℝ) • f 0 := by
    simp only [fun k => hlin (pentagonVertex k), Finset.sum_add_distrib, ← map_sum, sum_vertices, map_zero, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
  rw [h1] at h2
  exact (smul_eq_zero.1 h2.symm).resolve_left (by norm_num)

/-- The centre is inside. -/
theorem centre_interior : (0 : Plane) ∈ interior regularPentagon := by
  obtain ⟨y, hy⟩ := nonempty_interior_regularPentagon
  -- turn an inner point round the centre: the mean of its five places is the centre
  have hrot : ∀ x ∈ interior regularPentagon, pentagonRotation x ∈ interior regularPentagon := by
    intro x hx
    have h := pentagonRotation.toHomeomorph.image_interior regularPentagon
    have h' : (pentagonRotation : Plane → Plane) '' interior regularPentagon = interior ((pentagonRotation : Plane → Plane) '' regularPentagon) := h
    rw [image_pentagonRotation_regularPentagon] at h'
    exact h' ▸ mem_image_of_mem _ hx
  have hpow : ∀ n : ℕ, (pentagonRotation : Plane → Plane)^[n] y ∈ interior regularPentagon := by
    intro n
    induction n with
    | zero => exact hy
    | succ n ih => rw [Function.iterate_succ_apply']; exact hrot _ ih
  have hconv : Convex ℝ (interior regularPentagon) := (convex_convexHull ℝ _).interior
  have hmean : ∑ i : Fin 5, (1 / 5 : ℝ) • (pentagonRotation : Plane → Plane)^[(i : ℕ)] y ∈ interior regularPentagon :=
    hconv.sum_mem (fun _ _ => by norm_num) (by simp) fun i _ => hpow i
  have hfive : (pentagonRotation : Plane → Plane)^[5] y = y := by
    have h : ∀ n : ℕ, (pentagonRotation : Plane → Plane)^[n] y = linearRotate (n * (2 * Real.pi / 5)) y := by
      intro n
      induction n with
      | zero => apply Plane.ext <;> simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, pentagonRotation, linearRotate_add]; congr 2; push_cast; ring
    rw [h 5, show ((5 : ℕ) : ℝ) * (2 * Real.pi / 5) = 2 * Real.pi by push_cast; ring]
    apply Plane.ext <;> simp
  have hs : pentagonRotation (∑ i : Fin 5, (1 / 5 : ℝ) • (pentagonRotation : Plane → Plane)^[(i : ℕ)] y) =
      ∑ i : Fin 5, (1 / 5 : ℝ) • (pentagonRotation : Plane → Plane)^[(i : ℕ)] y := by
    rw [map_sum]
    simp only [map_smul, ← Function.iterate_succ_apply', Fin.sum_univ_five]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.succ_eq_add_one, zero_add,
      show ((3 : Fin 5) : ℕ) = 3 from rfl, show ((4 : Fin 5) : ℕ) = 4 from rfl, hfive]
    simp only [Function.iterate_zero, id_eq]
    abel
  set s := ∑ i : Fin 5, (1 / 5 : ℝ) • (pentagonRotation : Plane → Plane)^[(i : ℕ)] y
  have h0 := congrArg (fun p : Plane => p 0) hs
  have h1 := congrArg (fun p : Plane => p 1) hs
  simp only [pentagonRotation, linearRotate_apply_zero, linearRotate_apply_one] at h0 h1
  have hc : Real.cos (2 * Real.pi / 5) < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi / 5)
  set C := Real.cos (2 * Real.pi / 5)
  set D := Real.sin (2 * Real.pi / 5)
  have hpos : 0 < 2 * (1 - C) := by linarith
  have e0 : 2 * (1 - C) * s 0 = 0 := by linear_combination (C - 1) * h0 + D * h1 - s 0 * hcs
  have e1 : 2 * (1 - C) * s 1 = 0 := by linear_combination (C - 1) * h1 - D * h0 - s 1 * hcs
  have : s = 0 := by
    apply Plane.ext
    · simpa [hpos.ne'] using e0
    · simpa [hpos.ne'] using e1
  exact this ▸ hmean

/-- **A cut of the regular pentagon by its own symmetries has 1, 2, 5 or 10 parts.** -/
theorem parts_dvd_ten {n : ℕ} (f : Fin n → Plane ≃ᵢ Plane) (hf : ∀ i, f i ∈ symmetries) {S : Set Plane} (hS : IsClosed S)
    (hcov : (⋃ i, f i '' S) = regularPentagon) (hdis : Pairwise fun i j => Disjoint (interior (f i '' S)) (interior (f j '' S))) :
    n ∣ 10 :=
  (region_count symmetries symmetry_fixes centre_interior (fun i => ⟨f i, hf i⟩) hS hcov hdis).trans card_symmetries_dvd

/-- **Four parts need another motion**: in every cut of the regular pentagon into four congruent closed parts, some part is placed by a
motion that is no symmetry of the pentagon. -/
theorem four_needs_another_motion (f : Fin 4 → Plane ≃ᵢ Plane) {S : Set Plane} (hS : IsClosed S)
    (hcov : (⋃ i, f i '' S) = regularPentagon) (hdis : Pairwise fun i j => Disjoint (interior (f i '' S)) (interior (f j '' S))) :
    ∃ i, f i '' regularPentagon ≠ regularPentagon := by
  by_contra h
  have h' : ∀ i, f i ∈ symmetries := fun i => by
    by_contra hi; exact h ⟨i, hi⟩
  exact absurd (parts_dvd_ten f h' hS hcov hdis) (by norm_num)

end RH.PentagonFour

end
