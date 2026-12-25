import Vendor.Whole.Dec25.ToricCode.TensorSquare
import Vendor.Whole.Dec25.ToricCode.FaceDistance

/-!
# The six classes of the 4D lattice code are `1 + 4 + 1`, and its distance is `L · L`

`Vendor.Whole.Dec25.ToricCode.TensorSquare` shows that the rule of the 4D lattice code `RH.CubeGlue.faceCode` is the tensor
differential of two copies of the toric code's maps. This file reads the code's six wrapped planes, its fluxes and its
distance through that product.

* `wrapAt_cross`, **`wrap_cross`**: the flux of a product of two words through an edge-times-edge pair of directions is the
  product of their windings, `wrap (mixed μ ν) (cross c c') = wind μ c * wind ν c'`; through the two other pairs it is zero.
* **`planeWord_mixed`**, `planeWord_p01`, `planeWord_p23`: the six wrapped planes of `RH.CubeGlue` are products. The four
  planes of an edge-times-edge pair are the products of two loops of the toric code; the plane of the first lattice is
  the whole first lattice times one site of the second; the plane of the second lattice is one site times the whole second
  lattice. `sum_pair`: a sum over the six pairs is `1 + 4 + 1` terms.
* **`codeword_tensor_decomp`**: `RH.CubeGlue.codeword_decomp` in this form. Every codeword of the 4D code is cubes plus its
  six fluxes times those six products.
* `slice₂ ν b C`: the word on the edges of the first lattice got by summing a word on the faces over the cut of the second
  lattice across `ν` at the place `b`. **`slice₂_mem`**: a slice of a codeword of the 4D code is a codeword of the toric
  code (the rule `rule_second`, and `windAt_bdy₂`: a boundary has no winding). **`wind_slice₂`**: its winding is the 4D
  flux. `slice₂_not_mem_faces`, `le_weight_slice₂`: so a codeword with flux through an edge-times-edge pair has, at each of
  the `L` places `b`, a slice that is a codeword of the toric code and not a boundary of faces, with at least `L` nonzero
  edges by the toric code's distance `le_weight`.
* `cross_loop_weight`: the product of two loops has weight `L · L`, the product of the two weights; with
  `RH.ToricCode.sq_le_weight` (`FaceDistance`) the distance `L²` of the 4D code is the square of the toric code's.
  `card_face_tensor`: the `6L⁴` faces are `L² · L² + 2L² · 2L² + L² · L²`.

Why it is here: it says in what sense the tree's 4D code is the toric code's tensor square: the six classes are
`1·1 + 2·2 + 1·1` (the classes of the 2D lattice in degrees 2, 1, 0 are `1, 2, 1`), the fluxes multiply, and the distance
`L²` is `L · L`. What is proved about the lower bound: `sq_le_weight` is proved in `FaceDistance` from
`RH.CubeGlue.codeword_decomp`; here the slices show where its two factors of `L` come from, the `L` places of the cut and
the toric code's distance at each. The same statements for a slice along the first lattice hold by the symmetry of the
construction and are not written out.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open StatementsV3 RH.CubeGlue

variable {R : Type} [CommRing R] {L : ℕ} [NeZero L]

/-! ## Sums over the 4D lattice, by pairs of sites -/

/-- The sites of the 4D lattice are the pairs of sites of the 2D lattice. -/
def joinEquiv : Site L × Site L ≃ LatticeSite L where
  toFun p := join p.1 p.2
  invFun x := (fst4 x, snd4 x)
  left_inv _ := rfl
  right_inv x := join_fst_snd x

theorem sum_join {M : Type} [AddCommMonoid M] (F : LatticeSite L → M) :
    ∑ x, F x = ∑ u : Site L, ∑ w : Site L, F (join u w) := by
  rw [← joinEquiv.sum_comp, Fintype.sum_prod_type]; rfl

omit [NeZero L] in
theorem join_lift1 (u w : Site L) (μ : Fin 2) : join u w (lift1 μ) = along μ u := by
  fin_cases μ <;> simp [join, lift1]

omit [NeZero L] in
theorem join_lift2 (u w : Site L) (ν : Fin 2) : join u w (lift2 ν) = along ν w := by
  fin_cases ν <;> simp [join, lift2]

/-! ## The flux of a product is the product of the windings -/

theorem wrapAt_cross (c c' : Edge L → R) (μ ν : Fin 2) (a b : ZMod L) :
    wrapAt (mixed μ ν) a b (cross c c') = windAt μ a c * windAt ν b c' := by
  rw [wrapAt_apply, sum_join, windAt_apply, windAt_apply, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
  have k1 : join u w (mixed μ ν).1.1 = along μ u := join_lift1 u w μ
  have k2 : join u w (mixed μ ν).1.2 = along ν w := join_lift2 u w ν
  rw [k1, k2, cross_mixed]
  by_cases hu : along μ u = a <;> by_cases hw : along ν w = b <;> simp [hu, hw]

/-- **The flux of a product of two words is the product of their windings.** -/
theorem wrap_cross (c c' : Edge L → R) (μ ν : Fin 2) :
    wrap (mixed μ ν) (cross c c') = wind μ c * wind ν c' := by
  rw [← wrapAt_zero]; exact wrapAt_cross c c' μ ν 0 0

theorem wrap_cross_p01 (c c' : Edge L → R) : wrap p01 (cross c c') = 0 := by
  rw [wrap_apply]; simp [cross_p01]

theorem wrap_cross_p23 (c c' : Edge L → R) : wrap p23 (cross c c') = 0 := by
  rw [wrap_apply]; simp [cross_p23]

/-! ## The six planes are products -/

theorem eq_mixed_iff (μ ν : Fin 2) (r : Pair) :
    r = mixed μ ν ↔ (r.1.1 < 2 ∧ 2 ≤ r.1.2) ∧ lo r.1.1 = μ ∧ hi r.1.2 = ν := by
  revert μ ν r; decide

omit [NeZero L] in
theorem off_mixed (μ ν : Fin 2) (x : LatticeSite L) :
    (∀ i, i ≠ (mixed μ ν).1.1 → i ≠ (mixed μ ν).1.2 → x i = (0 : LatticeSite L) i)
      ↔ across μ (fst4 x) = 0 ∧ across ν (snd4 x) = 0 := by
  fin_cases μ <;> fin_cases ν <;> simp [Fin.forall_fin_succ, mixed, lift1, lift2, fst4, snd4]

omit [NeZero L] in
theorem off_p01 (x : LatticeSite L) :
    (∀ i, i ≠ p01.1.1 → i ≠ p01.1.2 → x i = (0 : LatticeSite L) i) ↔ snd4 x = 0 := by
  simp [Fin.forall_fin_succ, p01, snd4, Prod.ext_iff]

omit [NeZero L] in
theorem off_p23 (x : LatticeSite L) :
    (∀ i, i ≠ p23.1.1 → i ≠ p23.1.2 → x i = (0 : LatticeSite L) i) ↔ fst4 x = 0 := by
  simp [Fin.forall_fin_succ, p23, fst4, Prod.ext_iff]

omit [NeZero L] in
/-- **A wrapped plane of an edge-times-edge pair of directions is the product of two loops of the toric code.** -/
theorem planeWord_mixed (μ ν : Fin 2) :
    planeWord R (mixed μ ν) (0 : LatticeSite L) = cross (loopWord R μ) (loopWord R ν) := by
  funext ⟨x, r⟩
  have hPQ : (r = mixed μ ν ∧ ∀ i, i ≠ (mixed μ ν).1.1 → i ≠ (mixed μ ν).1.2 → x i = (0 : LatticeSite L) i) ↔
      ((r.1.1 < 2 ∧ 2 ≤ r.1.2) ∧ (lo r.1.1 = μ ∧ across μ (fst4 x) = 0) ∧ (hi r.1.2 = ν ∧ across ν (snd4 x) = 0)) := by
    rw [eq_mixed_iff, off_mixed]; tauto
  simp only [planeWord, cross, loopWord, hPQ]
  split_ifs <;> simp_all

omit [NeZero L] in
/-- The wrapped plane of the first lattice is the whole first lattice times one site of the second. -/
theorem planeWord_p01 :
    planeWord R p01 (0 : LatticeSite L) = crossFP (fun _ => 1) (Pi.single 0 1) := by
  funext ⟨x, r⟩
  simp only [planeWord, crossFP, off_p01, Pi.single_apply, one_mul]
  split_ifs <;> simp_all

omit [NeZero L] in
/-- The wrapped plane of the second lattice is one site of the first lattice times the whole second. -/
theorem planeWord_p23 :
    planeWord R p23 (0 : LatticeSite L) = crossPF (Pi.single 0 1) (fun _ => 1) := by
  funext ⟨x, r⟩
  simp only [planeWord, crossPF, off_p23, Pi.single_apply, mul_one]
  split_ifs <;> simp_all

/-- **`6 = 1 + 4 + 1`**: a sum over the six pairs of directions, by kind. -/
theorem sum_pair {M : Type} [AddCommMonoid M] (F : Pair → M) :
    ∑ q, F q = F p01 + (∑ μ, ∑ ν, F (mixed μ ν)) + F p23 := by
  rw [show (Finset.univ : Finset Pair) = {p01, mixed 0 0, mixed 0 1, mixed 1 0, mixed 1 1, p23} from by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fin.sum_univ_two]; abel

/-- **Every codeword of the 4D lattice code is cubes plus its six fluxes times six products**: the whole first lattice at
one site of the second, the four products of two loops of the toric code, and one site of the first lattice times the
whole second. This is `RH.CubeGlue.codeword_decomp` with its six planes written as products. -/
theorem codeword_tensor_decomp {C : Face L → R} (hC : C ∈ faceCode R L) :
    C - (wrap p01 C • crossFP (fun _ => 1) (Pi.single 0 1)
          + (∑ μ, ∑ ν, wrap (mixed μ ν) C • cross (loopWord R μ) (loopWord R ν))
          + wrap p23 C • crossPF (Pi.single 0 1) (fun _ => 1)) ∈ cubes R L := by
  have h := RH.CubeGlue.codeword_decomp hC
  rw [sum_pair (fun q => wrap q C • planeWord R q (0 : LatticeSite L))] at h
  simpa only [planeWord_p01, planeWord_mixed, planeWord_p23] using h

/-! ## The slices of a codeword are codewords of the toric code -/

/-- The slice of a word on the faces: on an edge of the first lattice, the sum over the cut of the second lattice across
`ν` at the place `b` of the word on the products of that edge with the edges of the cut. -/
def slice₂ (ν : Fin 2) (b : ZMod L) (C : Face L → R) : Edge L → R := fun e =>
  ∑ w : Site L, if along ν w = b then C (join e.1 w, mixed e.2 ν) else 0

/-- **A slice of a codeword of the 4D lattice code is a codeword of the toric code.** -/
theorem slice₂_mem {C : Face L → R} (hC : C ∈ faceCode R L) (ν : Fin 2) (b : ZMod L) :
    slice₂ ν b C ∈ edgeCode R L := by
  show bdy₁ (slice₂ ν b C) = 0
  funext u
  have hsl : slice₂ ν b C
      = ∑ w : Site L, if along ν w = b then (fun e : Edge L => C (join e.1 w, mixed e.2 ν)) else 0 := by
    funext e
    simp only [slice₂, Finset.sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> rfl
  rw [hsl, map_sum, Finset.sum_apply]
  have hw : ∀ w : Site L,
      bdy₁ (if along ν w = b then (fun e : Edge L => C (join e.1 w, mixed e.2 ν)) else 0) u
        = if along ν w = b then bdy₂ (fun w' => C (join u w', p23)) (w, ν) else 0 := fun w => by
    split_ifs with h
    · have hr := rule_second C u w ν
      have h0 : rule (join u w, lift2 ν) C = 0 := by rw [rule_apply]; exact mem_faceCode.1 hC _
      linear_combination hr - h0
    · simp
  simp only [hw]
  rw [← windAt_apply, windAt_bdy₂]; rfl

/-- The total of a slice through a place of the first lattice is the flux of the word through that pair of places. -/
theorem windAt_slice₂ (C : Face L → R) (μ ν : Fin 2) (a b : ZMod L) :
    windAt μ a (slice₂ ν b C) = wrapAt (mixed μ ν) a b C := by
  rw [windAt_apply, wrapAt_apply, sum_join]
  refine Finset.sum_congr rfl fun u _ => ?_
  have k1 : ∀ w : Site L, join u w (mixed μ ν).1.1 = along μ u := fun w => join_lift1 u w μ
  have k2 : ∀ w : Site L, join u w (mixed μ ν).1.2 = along ν w := fun w => join_lift2 u w ν
  simp only [k1, k2, slice₂]
  by_cases hu : along μ u = a
  · simp [hu]
  · simp [hu]

/-- **The winding of a slice of a codeword is the codeword's flux**, at every place of the cut. -/
theorem wind_slice₂ {C : Face L → R} (hC : C ∈ faceCode R L) (μ ν : Fin 2) (b : ZMod L) :
    wind μ (slice₂ ν b C) = wrap (mixed μ ν) C := by
  rw [← wrapAt_eq_wrap (mixed μ ν) 0 b hC, ← windAt_slice₂]; rfl

/-- A codeword with flux through an edge-times-edge pair has, at every place of the cut, a slice that is not a boundary of
faces. -/
theorem slice₂_not_mem_faces {C : Face L → R} (hC : C ∈ faceCode R L) {μ ν : Fin 2} (h : wrap (mixed μ ν) C ≠ 0)
    (b : ZMod L) : slice₂ ν b C ∉ faces R L := fun hf =>
  h (by rw [← wind_slice₂ hC μ ν b]; exact wind_faces hf μ)

/-- So each of its `L` slices has at least `L` nonzero edges: the toric code's distance, once for each place of the cut. -/
theorem le_weight_slice₂ [DecidableEq R] {C : Face L → R} (hC : C ∈ faceCode R L) {μ ν : Fin 2}
    (h : wrap (mixed μ ν) C ≠ 0) (b : ZMod L) :
    L ≤ (Finset.univ.filter fun e => slice₂ ν b C e ≠ 0).card :=
  le_weight (slice₂_mem hC ν b) (slice₂_not_mem_faces hC h b)

/-! ## Length and distance as products -/

/-- **The product of two loops has weight `L · L`**: the product of the weights of the two loops. -/
theorem cross_loop_weight [Nontrivial R] [DecidableEq R] (μ ν : Fin 2) :
    (Finset.univ.filter fun p : Face L => cross (loopWord R μ) (loopWord R ν) p ≠ 0).card
      = (Finset.univ.filter fun e : Edge L => loopWord R μ e ≠ 0).card
        * (Finset.univ.filter fun e : Edge L => loopWord R ν e ≠ 0).card := by
  rw [← planeWord_mixed, planeWord_weight, loopWord_weight, loopWord_weight, sq]

/-- The `6L⁴` faces of the 4D lattice by kind: faces times sites, edges times edges, sites times faces. -/
theorem card_face_tensor :
    Fintype.card (Face L) = Fintype.card (Site L) * Fintype.card (Site L)
      + Fintype.card (Edge L) * Fintype.card (Edge L) + Fintype.card (Site L) * Fintype.card (Site L) := by
  rw [card_face, card_edge, Fintype.card_prod, ZMod.card]; ring

end RH.ToricCode
