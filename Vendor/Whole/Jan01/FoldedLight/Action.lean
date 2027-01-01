import Vendor.Whole.Jan01.FoldedLight.Star

/-!
# Wilson's action in folded light

Links `U μ x`, unitary matrices, with one unit of flux through the plane of `u` and `v`, and `w μ = smear (U μ)` their light on the box three times as wide. `e μ` are any four steps of the lattice.

* **`face_fold`**: the matrix round a face is the fold of the light round the same face, with the product `mst`.
* **`face_point`**, **`face_square`**: Wilson's energy of one face, `1 − ⅓ Re tr`, is a ninth of the sum over the nine places of `1 − Re` of the light round the face; and an eighteenth of the sum of
  `|w_μ ⋆ w_ν(· + μ) − w_ν ⋆ w_μ(· + ν)|²`.
* **`wilson_folded`**: so Wilson's action at `β` on the small box is that of the light at `β/9` on the wide box, with `mst` for the product of numbers. `box_cell`: the box `t × a × l × l` in the box `t × a × 3l × 3l`.
* `wilson_tree`: `wilsonM` is the tree's Wilson action, `StatementsV3.wilsonAction`, where both are defined (a box `L⁴`, no flux).

Only that the links are unitary is used. That their determinant is one is a further condition on the light, not written here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.FoldedLight

open Finset Matrix RH.CrystalStep RH.WallFlux RH.HeckeGauge
open scoped ComplexConjugate

variable {A : Type*} [AddCommGroup A] (u v : A) (e : Fin 4 → A)

/-- The matrix round the face `μ, ν` at `x`. -/
def faceM (U : Fin 4 → A → M3) (μ ν : Fin 4) (x : A) : M3 := U μ x * U ν (x + e μ) * (U μ (x + e ν))ᴴ * (U ν x)ᴴ

/-- Half way round the face, by `μ` first. -/
def half (w : Fin 4 → A → ℂ) (μ ν : Fin 4) : A → ℂ := mst u v (w μ) fun x => w ν (x + e μ)

/-- The light round the face `μ, ν`, with the product of the gluons. -/
def faceL (w : Fin 4 → A → ℂ) (μ ν : Fin 4) : A → ℂ := mst u v (half u v e w μ ν) (mst u v (fun x => conj (w μ (x + e ν))) fun x => conj (w ν x))

variable {u v e}

theorem half_light {w : Fin 4 → A → ℂ} (hw : ∀ μ, IsLight u v (w μ)) (μ ν : Fin 4) : IsLight u v (half u v e w μ ν) := mst_light (hw μ) (step_light (hw ν) _)

theorem half_fold {w : Fin 4 → A → ℂ} (hw : ∀ μ, IsLight u v (w μ)) (μ ν : Fin 4) (x : A) :
    lay u v (half u v e w μ ν) x = lay u v (w μ) x * lay u v (w ν) (x + e μ) := by
  unfold half; rw [← lay_mul (hw μ) (step_light (hw ν) _), lay_step]

/-- **The matrix round a face is the fold of the light round it.** -/
theorem face_fold {w : Fin 4 → A → ℂ} (hw : ∀ μ, IsLight u v (w μ)) (μ ν : Fin 4) (x : A) : faceM e (fun μ => lay u v (w μ)) μ ν x = lay u v (faceL u v e w μ ν) x := by
  have h1 := conj_light (step_light (hw μ) (e ν))
  have h2 := conj_light (hw ν)
  unfold faceL faceM
  rw [← lay_mul (half_light hw μ ν) (mst_light h1 h2), ← lay_mul h1 h2, half_fold hw, lay_conj, lay_conj (w ν), lay_step]
  simp only [Matrix.mul_assoc]

/-- **Wilson's energy of a face is a ninth of the light's over the nine places.** -/
theorem face_point {w : Fin 4 → A → ℂ} (hw : ∀ μ, IsLight u v (w μ)) (μ ν : Fin 4) (x : A) :
    1 - 1 / 3 * (Matrix.trace (faceM e (fun μ => lay u v (w μ)) μ ν x)).re = 1 / 9 * ∑ y, (1 - (faceL u v e w μ ν (x + tr u v y)).re) := by
  rw [face_fold hw, lay_trace, sum_sub_distrib, sum_const, card_univ, card_F9, ← Complex.re_sum]
  have h : ((1 / 3 : ℂ) * ∑ y, faceL u v e w μ ν (x + tr u v y)).re = 1 / 3 * (∑ y, faceL u v e w μ ν (x + tr u v y)).re := by
    rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  rw [h]; norm_num; ring

/-- The distance of two unitary matrices. -/
theorem unit_dist {V W : M3} (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) : (Matrix.trace ((V - W)ᴴ * (V - W))).re = 6 - 2 * (Matrix.trace (V * Wᴴ)).re := by
  have h1 : (V - W)ᴴ * (V - W) = Vᴴ * V + Wᴴ * W - Wᴴ * V - (Wᴴ * V)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel
  rw [h1, hV, hW, trace_sub, trace_sub, trace_add, trace_one, trace_conjTranspose, Matrix.trace_mul_comm V]
  simp only [Complex.sub_re, Complex.add_re, Fintype.card_fin, Complex.star_def, Complex.conj_re]
  norm_num; ring

theorem unit_mul {V W : M3} (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) : (V * W)ᴴ * (V * W) = 1 := by
  rw [conjTranspose_mul]
  calc Wᴴ * Vᴴ * (V * W) = Wᴴ * (Vᴴ * V) * W := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hV, Matrix.mul_one, hW]

/-- **Wilson's energy of a face as a square**: the two ways half round it, compared at the nine places. -/
theorem face_square {w : Fin 4 → A → ℂ} (hw : ∀ μ, IsLight u v (w μ)) (hU : ∀ μ x, (lay u v (w μ) x)ᴴ * lay u v (w μ) x = 1) (μ ν : Fin 4) (x : A) :
    1 - 1 / 3 * (Matrix.trace (faceM e (fun μ => lay u v (w μ)) μ ν x)).re = 1 / 18 * ∑ y, Complex.normSq (half u v e w μ ν (x + tr u v y) - half u v e w ν μ (x + tr u v y)) := by
  have hl : IsLight u v fun x => half u v e w μ ν x - half u v e w ν μ x :=
    ⟨fun x => congrArg₂ (· - ·) ((half_light hw μ ν).1 x) ((half_light hw ν μ).1 x), fun x => congrArg₂ (· - ·) ((half_light hw μ ν).2 x) ((half_light hw ν μ).2 x)⟩
  have h1 := lay_size hl x
  rw [lay_sub, half_fold hw, half_fold hw] at h1
  have h2 := congrArg Complex.re h1
  rw [unit_dist (unit_mul (hU μ x) (hU ν _)) (unit_mul (hU ν x) (hU μ _))] at h2
  have h3 : ∀ z : ℂ, conj z * z = (Complex.normSq z : ℂ) := fun z => by rw [mul_comm, Complex.mul_conj]
  simp only [h3] at h2
  rw [← Complex.ofReal_sum, show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul, Complex.ofReal_re] at h2
  have h4 : faceM e (fun μ => lay u v (w μ)) μ ν x = lay u v (w μ) x * lay u v (w ν) (x + e μ) * (lay u v (w ν) x * lay u v (w μ) (x + e ν))ᴴ := by
    unfold faceM; rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [h4]; linarith

/-! ## The whole box -/

variable (u v)

/-- A small box: with its nine copies it covers the wide box, once. -/
def IsCell (s : Finset A) : Prop := Function.Bijective fun p : s × F9 => (p.1 : A) + tr u v p.2

variable {u v}

theorem cell_sum [Fintype A] {s : Finset A} (h : IsCell u v s) (g : A → ℝ) : ∑ x ∈ s, ∑ y, g (x + tr u v y) = ∑ x, g x := by
  rw [← sum_coe_sort s fun x => ∑ y, g (x + tr u v y), ← Fintype.sum_prod_type' fun (x : s) y => g ((x : A) + tr u v y)]
  exact Function.Bijective.sum_comp h g

/-- The six faces. -/
def faces : Finset (Fin 4 × Fin 4) := univ.filter fun p => p.1 < p.2

variable (e)

/-- Wilson's action of matrices on a box. -/
def wilsonM (β : ℝ) (s : Finset A) (U : Fin 4 → A → M3) : ℝ := β * ∑ x ∈ s, ∑ p ∈ faces, (1 - 1 / 3 * (Matrix.trace (faceM e U p.1 p.2 x)).re)

variable (u v)

/-- Wilson's action of light on the wide box, with the product of the gluons. -/
def wilsonL [Fintype A] (β : ℝ) (w : Fin 4 → A → ℂ) : ℝ := β * ∑ x, ∑ p ∈ faces, (1 - (faceL u v e w p.1 p.2 x).re)

variable {u v e}

theorem wilson_light [Fintype A] {s : Finset A} (hs : IsCell u v s) (β : ℝ) {w : Fin 4 → A → ℂ} (hw : ∀ μ, IsLight u v (w μ)) :
    wilsonM e β s (fun μ => lay u v (w μ)) = wilsonL u v e (β / 9) w := by
  unfold wilsonM wilsonL
  rw [← cell_sum hs, mul_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [face_point hw]
  rw [← mul_sum]; ring

/-- **Wilson's action of `SU(3)` with flux is the action of light on the box three times as wide, at `β/9`, with the product of the gluons**; and it is the sum of the squares
`|w_μ ⋆ w_ν(· + μ) − w_ν ⋆ w_μ(· + ν)|²` at `β/18`. -/
theorem wilson_folded [Fintype A] {s : Finset A} (hs : IsCell u v s) (β : ℝ) {U : Fin 4 → A → M3} (hg : ∀ μ, IsGlue u v (U μ)) (hU : ∀ μ x, (U μ x)ᴴ * U μ x = 1) :
    wilsonM e β s U = wilsonL u v e (β / 9) (fun μ => smear (U μ)) ∧
      wilsonM e β s U = β / 18 * ∑ x, ∑ p ∈ faces, Complex.normSq (half u v e (fun μ => smear (U μ)) p.1 p.2 x - half u v e (fun μ => smear (U μ)) p.2 p.1 x) := by
  have hw : ∀ μ, IsLight u v (smear (U μ)) := fun μ => smear_light (hg μ)
  have h1 : U = fun μ => lay u v (smear (U μ)) := funext fun μ => (lay_smear (hg μ)).symm
  have hU' : ∀ μ x, (lay u v (smear (U μ)) x)ᴴ * lay u v (smear (U μ)) x = 1 := fun μ x => by rw [lay_smear (hg μ)]; exact hU μ x
  constructor
  · conv_lhs => rw [h1]
    exact wilson_light hs β hw
  · conv_lhs => rw [h1]
    unfold wilsonM
    rw [← cell_sum hs, mul_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    simp only [fun μ ν x => face_square (e := e) hw hU' μ ν x]
    rw [← mul_sum]; ring

/-- **It is the tree's Wilson action**: for `SU(3)` links on the box `L⁴` with its own steps, `wilsonM` is `StatementsV3.wilsonAction`. -/
theorem wilson_tree (L : ℕ) [NeZero L] (β : ℝ) (U : StatementsV3.LatticeConfig 3 L) :
    wilsonM (fun μ => Pi.single μ 1) β univ (fun μ (x : StatementsV3.LatticeSite L) => ((U x μ : StatementsV3.SUN 3) : M3)) = StatementsV3.wilsonAction 3 L β U := by
  unfold wilsonM StatementsV3.wilsonAction StatementsV3.localWilsonDensity
  congr 1
  refine sum_congr rfl fun x _ => ?_
  unfold faces
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun μ _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun ν _ => ?_
  split_ifs
  · have h : ((StatementsV3.plaquetteHolonomy U x μ ν : StatementsV3.SUN 3) : M3) = faceM (fun μ => Pi.single μ 1) (fun μ (x : StatementsV3.LatticeSite L) => ((U x μ : StatementsV3.SUN 3) : M3)) μ ν x := rfl
    rw [h]; push_cast; ring
  · rfl

/-! ## The box `t × a × l × l` -/

/-- The wide box. -/
abbrev Wide (t a l : ℕ) := ZMod t × ZMod a × ZMod (3 * l) × ZMod (3 * l)

/-- The walls of the small box in it. -/
def boxU (t a l : ℕ) : Wide t a l := (0, 0, (l : ZMod (3 * l)), 0)
def boxV (t a l : ℕ) : Wide t a l := (0, 0, 0, (l : ZMod (3 * l)))

/-- The small box in the wide one. -/
def small (t a l : ℕ) [NeZero t] [NeZero a] [NeZero l] : Finset (Wide t a l) := univ.filter fun x => x.2.2.1.val < l ∧ x.2.2.2.val < l

/-- On the wide box every field is light. -/
theorem box_light (t a l : ℕ) (f : Wide t a l → ℂ) : IsLight (boxU t a l) (boxV t a l) f := by
  have h : (3 : ℕ) • (l : ZMod (3 * l)) = 0 := by rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_self]
  constructor <;> intro x <;> congr 1 <;> simp only [boxU, boxV, Prod.smul_mk, h, smul_zero] <;> exact add_zero x

theorem side_split (l : ℕ) [NeZero l] : Function.Bijective fun p : {x : ZMod (3 * l) // x.val < l} × ZMod 3 => (p.1 : ZMod (3 * l)) + p.2.val • (l : ZMod (3 * l)) := by
  have hl : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
  have hv : ∀ p : {x : ZMod (3 * l) // x.val < l} × ZMod 3, ((p.1 : ZMod (3 * l)) + p.2.val • (l : ZMod (3 * l))).val = (p.1 : ZMod (3 * l)).val + p.2.val * l := fun p => by
    have h1 : (p.1 : ZMod (3 * l)) + p.2.val • (l : ZMod (3 * l)) = (((p.1 : ZMod (3 * l)).val + p.2.val * l : ℕ) : ZMod (3 * l)) := by
      push_cast; rw [ZMod.natCast_zmod_val, nsmul_eq_mul]
    have h2 : p.2.val < 3 := ZMod.val_lt _
    have h3 := p.1.2
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt]
    have : p.2.val * l ≤ 2 * l := Nat.mul_le_mul_right _ (by omega)
    omega
  constructor
  · intro p q h
    have h1 := congrArg ZMod.val h
    simp only [hv] at h1
    have hp := p.1.2
    have hq := q.1.2
    have h2 : (p.1 : ZMod (3 * l)).val = (q.1 : ZMod (3 * l)).val := by
      have := congrArg (· % l) h1
      simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq] using this
    have h3 : p.2.val = q.2.val := by
      rw [h2] at h1; exact Nat.eq_of_mul_eq_mul_right hl (Nat.add_left_cancel h1)
    exact Prod.ext (Subtype.ext (ZMod.val_injective _ h2)) (ZMod.val_injective _ h3)
  · intro x
    have hx : x.val < 3 * l := ZMod.val_lt x
    have h1 : x.val % l < l := Nat.mod_lt _ hl
    have h2 : x.val / l < 3 := (Nat.div_lt_iff_lt_mul hl).2 hx
    have h3 : ((x.val % l : ℕ) : ZMod (3 * l)).val = x.val % l := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have h4 : ((x.val / l : ℕ) : ZMod 3).val = x.val / l := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt h2]
    refine ⟨(⟨((x.val % l : ℕ) : ZMod (3 * l)), by rw [h3]; exact h1⟩, ((x.val / l : ℕ) : ZMod 3)), ZMod.val_injective _ ?_⟩
    rw [hv]
    show ((x.val % l : ℕ) : ZMod (3 * l)).val + ((x.val / l : ℕ) : ZMod 3).val * l = x.val
    rw [h3, h4]; exact Nat.mod_add_div' _ _

theorem box_tr (t a l : ℕ) (y : F9) : tr (boxU t a l) (boxV t a l) y = (0, 0, y.re.val • (l : ZMod (3 * l)), y.im.val • (l : ZMod (3 * l))) := by
  unfold tr boxU boxV
  simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, zero_add]

/-- **The box `t × a × l × l` with its nine copies covers the box `t × a × 3l × 3l`, once.** -/
theorem box_cell (t a l : ℕ) [NeZero t] [NeZero a] [NeZero l] : IsCell (boxU t a l) (boxV t a l) (small t a l) := by
  obtain ⟨hi, hs⟩ := side_split l
  constructor
  · rintro ⟨⟨⟨x0, x1, x2, x3⟩, hx⟩, y⟩ ⟨⟨⟨z0, z1, z2, z3⟩, hz⟩, y'⟩ h
    have hx' := (mem_filter.1 hx).2
    have hz' := (mem_filter.1 hz).2
    simp only [box_tr, Prod.mk_add_mk, add_zero, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    have k2 := @hi (⟨x2, hx'.1⟩, y.re) (⟨z2, hz'.1⟩, y'.re) h2
    have k3 := @hi (⟨x3, hx'.2⟩, y.im) (⟨z3, hz'.2⟩, y'.im) h3
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at k2 k3
    refine Prod.ext (Subtype.ext ?_) (QuadraticAlgebra.ext k2.2 k3.2)
    show (x0, x1, x2, x3) = (z0, z1, z2, z3)
    rw [h0, h1, k2.1, k3.1]
  · rintro ⟨x0, x1, x2, x3⟩
    obtain ⟨⟨⟨a2, h2⟩, b2⟩, e2⟩ := hs x2
    obtain ⟨⟨⟨a3, h3⟩, b3⟩, e3⟩ := hs x3
    refine ⟨(⟨(x0, x1, a2, a3), mem_filter.2 ⟨mem_univ _, h2, h3⟩⟩, ⟨b2, b3⟩), ?_⟩
    simp only [box_tr, Prod.mk_add_mk, add_zero]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext e2 e3))

end RH.FoldedLight
