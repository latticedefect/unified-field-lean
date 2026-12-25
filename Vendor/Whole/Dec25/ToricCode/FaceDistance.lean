import Vendor.Whole.Dec24.CentreFlux.FluxDuality

/-!
# The distance of the 4D lattice code is `L²`

`RH.CubeGlue.faceCode R L` is the code of the words on the faces of the periodic lattice `(ℤ/L)⁴` that obey the rule at every
link; `RH.CubeGlue.cubes R L` is the part of it made of the surfaces of cubes. This file proves that a codeword which is not
made of cubes has at least `L²` nonzero faces, over any commutative ring `R`, and that the planes that wrap round the lattice
have exactly `L²`.

The reason in plain words: such a word carries a nonzero flux through some pair of directions. That flux is the same at every
one of the `L²` places of the two directions, so the word has a nonzero face at each place, and these faces are different.

* `wrapAt q a b`: the total of a word through the faces of the pair `q` at the place `(a, b)`. `RH.CubeGlue.wrap` is the place
  `(0, 0)` (`wrapAt_zero`) and `RH.CentreFlux.seamQ` the place `(-1, 0)` (`seamQ_eq_wrapAt`).
* **`wrapAt_eq_wrap`**: on the code the flux is the same at every place.
* **`sq_le_weight`**, `mem_cubes_of_weight_lt`: the bound. `planeWord_weight`, `planeWord_not_mem_cubes`: it is attained.
* **`faceCode_parameters`**: the length `6L⁴`, the six free classes and the minimum weight `L²`, in one statement.

What it stands on: `RH.CubeGlue.codeword_decomp` (a codeword is cubes plus its six fluxes times the six planes),
`mem_cubes_iff`, `wrap_plane`, `faceCode_eq`, `planes_free`, all in `Vendor/Whole/Dec23/CubeGlue/LatticeCode.lean`. The proof of
`wrapAt_eq_wrap` is that of `RH.CentreFlux.seamQ_eq_wrap`, at every place.

What the tree had, on the dual side and over `ℤ/2` (`.lake/ym_gap/YMGap`, another Lean version, not imported here):
* `YangMills.Z2Torus.piece_card_ge` (`Z2Peierls.lean`): a closed set of faces with odd flux through a coordinate torus has at
  least `n²` faces, by the same counting, from `flux_invariant` (`Z2Torus.lean`). `sq_le_weight` is that bound in the cycle
  form, for a word that is not made of cubes, and over any ring.
* `YangMills.SmallExact.exact_of_wt_lt`: a closed field with fewer nonzero faces than each of three periods is a coboundary.
  On the cubic torus `mem_cubes_of_weight_lt` sharpens its bound `L` to `L²`, in the cycle form and over any ring.
* `YangMills.Z2Torus.cotorus_dot_torus`: the pairing of the six planes with the six fluxes, here `wrapAt_plane`.

Why it is here: this is the distance of the tree's 4D lattice code. `faceCode` is the 4D toric code, with parameters
`[[6L⁴, 6, L²]]` on the cycle side. The lecture "Toric and Surface Codes in Space and Time" (H. Zhou, MIT 6.S980 Lecture 5,
2026-09-24) has the 2D statement, `[[2L², 2, L]]`. Only the cycle side is proved here; the weight of the dual words is not.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open StatementsV3 RH.CubeGlue

variable {R : Type} [CommRing R] {L : ℕ} [NeZero L]

/-! ## The flux at every place -/

/-- The total of a word through the faces of the pair `q` at the place `(a, b)` of the two directions of `q`. -/
def wrapAt (q : Pair) (a b : ZMod L) : (Face L → R) →ₗ[R] R :=
  ∑ x : LatticeSite L, (if x q.1.1 = a ∧ x q.1.2 = b then (1 : R) else 0) • LinearMap.proj (x, q)

theorem wrapAt_apply (q : Pair) (a b : ZMod L) (c : Face L → R) :
    wrapAt q a b c = ∑ x : LatticeSite L, if x q.1.1 = a ∧ x q.1.2 = b then c (x, q) else 0 := by
  simp only [wrapAt, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, ite_mul, one_mul,
    zero_mul]

/-- 't Hooft's flux `wrap` is the flux at the place `(0, 0)`. -/
theorem wrapAt_zero (q : Pair) : wrapAt q 0 0 = (wrap q : (Face L → R) →ₗ[R] R) := rfl

/-- The seam's flux `seamQ` is the flux at the place `(-1, 0)`. -/
theorem seamQ_eq_wrapAt (q : Pair) : (RH.CentreFlux.seamQ q : (Face L → R) →ₗ[R] R) = wrapAt q (-1) 0 := by
  simp only [RH.CentreFlux.seamQ, wrapAt, eq_neg_iff_add_eq_zero]

theorem wrapAt_one (q : Pair) (a b : ZMod L) (y : LatticeSite L) (r : Pair) :
    wrapAt q a b (one (y, r) : Face L → R) = if r = q ∧ y r.1.1 = a ∧ y r.1.2 = b then 1 else 0 := by
  rw [wrapAt_apply, Finset.sum_eq_single y]
  · by_cases h : r = q
    · subst h; simp [one]
    · have : (one (y, r) : Face L → R) (y, q) = 0 := by simp [one, Ne.symm h]
      simp [h, this]
  · intro x _ hx
    have : (one (y, r) : Face L → R) (x, q) = 0 := by simp [one, hx]
    simp [this]
  · simp

/-- A cube carries no flux at any place. -/
theorem wrapAt_cube (q : Pair) (a b : ZMod L) (x : LatticeSite L) {μ ν ρ : Fin 4} (h : μ < ν) (h' : ν < ρ) :
    wrapAt q a b (cubeWord R x h h') = 0 := by
  have h3 := h.trans h'
  simp only [cubeWord, map_add, map_sub, wrapAt_one, shift_of_ne x h3.ne, shift_of_ne x h'.ne, shift_of_ne x h.ne,
    shift_of_ne x h'.ne', shift_of_ne x h.ne', shift_of_ne x h3.ne']
  ring

theorem wrapAt_cubes (q : Pair) (a b : ZMod L) {c : Face L → R} (hc : c ∈ cubes R L) : wrapAt q a b c = 0 := by
  have : cubes R L ≤ LinearMap.ker (wrapAt q a b) :=
    Submodule.span_le.2 (by rintro _ ⟨x, μ, ν, ρ, h, h', rfl⟩; exact wrapAt_cube q a b x h h')
  exact this hc

/-- The site of the plane through `y` in the directions `q` at the place `(a, b)`. -/
def planeSite (q : Pair) (y : LatticeSite L) (a b : ZMod L) : LatticeSite L :=
  Function.update (Function.update y q.1.1 a) q.1.2 b

omit [NeZero L] in
theorem planeSite_fst (q : Pair) (y : LatticeSite L) (a b : ZMod L) : planeSite q y a b q.1.1 = a := by
  rw [planeSite, Function.update_of_ne q.2.ne, Function.update_self]

omit [NeZero L] in
theorem planeSite_snd (q : Pair) (y : LatticeSite L) (a b : ZMod L) : planeSite q y a b q.1.2 = b :=
  Function.update_self _ _ _

omit [NeZero L] in
theorem planeSite_off (q : Pair) (y : LatticeSite L) (a b : ZMod L) (i : Fin 4) (h1 : i ≠ q.1.1) (h2 : i ≠ q.1.2) :
    planeSite q y a b i = y i := by
  rw [planeSite, Function.update_of_ne h2, Function.update_of_ne h1]

omit [NeZero L] in
/-- A site that agrees with `y` off the two directions is on the plane through `y`. -/
theorem eq_planeSite (q : Pair) (y x : LatticeSite L) (h : ∀ i, i ≠ q.1.1 → i ≠ q.1.2 → x i = y i) :
    x = planeSite q y (x q.1.1) (x q.1.2) := by
  funext i
  by_cases h2 : i = q.1.2
  · subst h2; rw [planeSite_snd]
  · by_cases h1 : i = q.1.1
    · subst h1; rw [planeSite_fst]
    · rw [planeSite_off q y _ _ i h1 h2]; exact h i h1 h2

/-- The six planes carry one unit of flux each at every place, through their own pair of directions. -/
theorem wrapAt_plane (q r : Pair) (a b : ZMod L) (y : LatticeSite L) :
    wrapAt q a b (planeWord R r y) = if q = r then 1 else 0 := by
  rw [wrapAt_apply]
  by_cases h : q = r
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single (planeSite q y a b)]
    · rw [if_pos ⟨planeSite_fst q y a b, planeSite_snd q y a b⟩, planeWord, if_pos ⟨rfl, planeSite_off q y a b⟩]
    · intro x _ hx
      by_cases h0 : x q.1.1 = a ∧ x q.1.2 = b
      · rw [if_pos h0, planeWord, if_neg]
        rintro ⟨-, h1⟩
        exact hx (by have := eq_planeSite q y x h1; rwa [h0.1, h0.2] at this)
      · rw [if_neg h0]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [planeWord, h]

/-- **On the code the flux of a pair of directions is the same through every place.** -/
theorem wrapAt_eq_wrap (q : Pair) (a b : ZMod L) {c : Face L → R} (hc : c ∈ faceCode R L) :
    wrapAt q a b c = wrap q c := by
  have h1 := wrapAt_cubes q a b (codeword_decomp hc)
  rw [map_sub, sub_eq_zero, map_sum, Finset.sum_eq_single q] at h1
  · rw [h1, map_smul, wrapAt_plane, if_pos rfl, smul_eq_mul, mul_one]
  · intro r _ hr
    rw [map_smul, wrapAt_plane, if_neg (Ne.symm hr), smul_zero]
  · simp

/-! ## The distance -/

/-- A codeword with flux through `q` has a nonzero face of the pair `q` at every place. -/
theorem exists_face_of_wrap_ne {c : Face L → R} (hc : c ∈ faceCode R L) {q : Pair} (h : wrap q c ≠ 0) (a b : ZMod L) :
    ∃ x : LatticeSite L, x q.1.1 = a ∧ x q.1.2 = b ∧ c (x, q) ≠ 0 := by
  rw [← wrapAt_eq_wrap q a b hc, wrapAt_apply] at h
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases h0 : x q.1.1 = a ∧ x q.1.2 = b
  · exact ⟨x, h0.1, h0.2, by rwa [if_pos h0] at hx⟩
  · exact absurd (if_neg h0) hx

/-- A pair of directions has `L²` places. -/
theorem card_places : Fintype.card (ZMod L × ZMod L) = L ^ 2 := by
  rw [Fintype.card_prod, ZMod.card, sq]

/-- **The distance of the lattice code.** A codeword that is not made of cubes has at least `L²` nonzero faces. -/
theorem sq_le_weight [DecidableEq R] {c : Face L → R} (hc : c ∈ faceCode R L) (h : c ∉ cubes R L) :
    L ^ 2 ≤ (Finset.univ.filter fun p => c p ≠ 0).card := by
  rw [mem_cubes_iff hc] at h
  push Not at h
  obtain ⟨q, hq⟩ := h
  choose φ h1 h2 h3 using exists_face_of_wrap_ne hc hq
  rw [← card_places, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun p : ZMod L × ZMod L => ((φ p.1 p.2, q) : Face L)) (fun p _ => by simp [h3]) ?_
  rintro ⟨a, b⟩ - ⟨a', b'⟩ - he
  have e : φ a b = φ a' b' := congrArg Prod.fst he
  exact Prod.ext (by rw [← h1 a b, e, h1]) (by rw [← h2 a b, e, h2])

/-- A codeword with fewer than `L²` nonzero faces is made of cubes. -/
theorem mem_cubes_of_weight_lt [DecidableEq R] {c : Face L → R} (hc : c ∈ faceCode R L)
    (h : (Finset.univ.filter fun p => c p ≠ 0).card < L ^ 2) : c ∈ cubes R L := by
  by_contra hn
  exact absurd (sq_le_weight hc hn) (not_le.2 h)

/-! ## The planes attain it -/

/-- **A plane that wraps round the lattice is a word of weight `L²`.** -/
theorem planeWord_weight [Nontrivial R] [DecidableEq R] (q : Pair) (y : LatticeSite L) :
    (Finset.univ.filter fun p => planeWord R q y p ≠ 0).card = L ^ 2 := by
  rw [← card_places, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun p _ => ((planeSite q y p.1 p.2, q) : Face L)) ?_ ?_ ?_
  · intro p _
    simpa [planeWord] using planeSite_off q y p.1 p.2
  · rintro ⟨a, b⟩ - ⟨a', b'⟩ - he
    have e : planeSite q y a b = planeSite q y a' b' := congrArg Prod.fst he
    exact Prod.ext (by rw [← planeSite_fst q y a b, e, planeSite_fst]) (by rw [← planeSite_snd q y a b, e, planeSite_snd])
  · rintro ⟨x, r⟩ hp
    have hp' : r = q ∧ ∀ i, i ≠ q.1.1 → i ≠ q.1.2 → x i = y i := by
      by_contra hn
      exact (Finset.mem_filter.1 hp).2 (if_neg hn)
    obtain ⟨rfl, h⟩ := hp'
    exact ⟨(x r.1.1, x r.1.2), Finset.mem_univ _, Prod.ext (eq_planeSite r y x h).symm rfl⟩

/-- A plane that wraps round the lattice is not made of cubes. -/
theorem planeWord_not_mem_cubes [Nontrivial R] (q : Pair) (y : LatticeSite L) : planeWord R q y ∉ cubes R L := fun h => by
  have h1 := wrap_cubes q h
  rw [wrap_plane, if_pos rfl] at h1
  exact one_ne_zero h1

/-! ## The parameters -/

/-- The length of the code: `6L⁴` faces. -/
theorem card_face : Fintype.card (Face L) = 6 * L ^ 4 := by
  have h : Fintype.card (Face L) = Fintype.card (LatticeSite L) * Fintype.card Pair := Fintype.card_prod _ _
  have h' : Fintype.card (LatticeSite L) = L ^ 4 := by
    show Fintype.card (Fin 4 → ZMod L) = L ^ 4
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [h, h', card_pair, mul_comm]

/-- **`[[6L⁴, 6, L²]]` on the cycle side**: the length is `6L⁴`; the code is the cubes and the six planes, which are free modulo
the cubes; a codeword that is not made of cubes has at least `L²` nonzero faces, and one has exactly `L²`. -/
theorem faceCode_parameters [Nontrivial R] [DecidableEq R] :
    Fintype.card (Face L) = 6 * L ^ 4 ∧
    (Fintype.card Pair = 6 ∧
      faceCode R L = cubes R L ⊔ Submodule.span R (Set.range fun q : Pair => planeWord R q (0 : LatticeSite L)) ∧
      ∀ a : Pair → R, ∑ q, a q • planeWord R q (0 : LatticeSite L) ∈ cubes R L → a = 0) ∧
    (∀ c ∈ faceCode R L, c ∉ cubes R L → L ^ 2 ≤ (Finset.univ.filter fun p => c p ≠ 0).card) ∧
    ∃ c ∈ faceCode R L, c ∉ cubes R L ∧ (Finset.univ.filter fun p => c p ≠ 0).card = L ^ 2 :=
  ⟨card_face, ⟨card_pair, faceCode_eq, fun _ => planes_free⟩, fun _ hc h => sq_le_weight hc h,
    planeWord R ⟨(0, 1), by decide⟩ 0, planeWord_mem _ _, planeWord_not_mem_cubes _ _, planeWord_weight _ _⟩

end RH.ToricCode
