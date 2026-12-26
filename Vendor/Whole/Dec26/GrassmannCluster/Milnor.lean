import Vendor.Whole.Dec26.GrassmannCluster.SurfaceMap
import Certificates.Cert_icosianE8

/-!
# The ladder is a ladder of singularities: `Gr(3, b + 4)` and `z² + x³ + y^(b+1)`

Tom 2026-12-26: "Prove and wire it", "Lean theorem for every b, plus the joins to the Poincaré note and icosians".

The surface singularity `z² + x³ + y^(b+1) = 0` has Milnor number `1 · 2 · b = 2b`, and by Sebastiani and Thom its Seifert
form is the Kronecker product of the Seifert forms of `x³` (`A₂`) and `y^(b+1)` (`A_b`), each `1` on the diagonal and `−1`
just above it in a distinguished basis; its Milnor lattice is `V + Vᵀ` (sign flipped: here each vanishing cycle has square
`2`). That formula is Sebastiani–Thom's theorem and is not proved here, since Mathlib has no Milnor fibres: `milnorBP`
*is* the formula, and everything below is about it.

* **`milnor_ladder`**: for every `b`, `milnorBP 2 b` with the cycle `(i, j)` signed by `(−1)^(i+j)` is, entry by entry, the
  all-plus form of the `Gr(3, b + 4)` seed, the `2 × b` grid (`allPlus (grid 2 b)`), numbered by `finProdFinEquiv`.
  **`milnor_iso_ladder`** is the same as an integral congruence. So every theorem of `Ladder.lean` and `LadderLattice.lean`
  is a theorem about the singularities `x³ + y^(b+1)`:
* **`milnor_base`**: `x³ + y², x³ + y³, x³ + y⁴, x³ + y⁵` give `A₂, D₄, E₆, E₈` (the quotients `ℂ²/G` by the binary cyclic,
  dihedral, tetrahedral and icosahedral groups), `x³ + y⁶` the simple elliptic `E₈ ⊕ 0²` (`Ẽ₈`, two null directions) and
  `x³ + y⁷` Arnold's exceptional `E₁₂`, `E₈ ⊕ U ⊕ U`.
* **`milnor_step`**: `y^(b+1) → y^(b+7)` adds `E₈ ⊕ U ⊕ U` orthogonally, for every `b`; **`milnor_frame`**: the rungs
  `x³ + y^(6χ−1)` are `E₈ ⊕ (E₈ ⊕ U ⊕ U)^(χ−1)`. (Classical, not here: by Gompf's nucleus decomposition the elliptic
  surface `E(χ)` is a nucleus glued to the Milnor fibre of `Σ(2, 3, 6χ − 1)`, so these rungs are pieces of the surfaces,
  the geometry `SurfaceMap.lean` lists as missing for `χ ≥ 2`.)
* **`milnor_det`**: the determinant is `1, 3, 4, 3, 1, 0` by `b mod 6`. (Classical, not here: it is the order of `H₁` of the
  link, the Brieskorn manifold `Σ(2, 3, b + 1)`, `0` where `H₁` is infinite; `1` exactly where the link is a homology
  sphere, `b + 1` prime to 6.)

The joins.
* **`milnor_E8`**, **`milnor_icosian`**: the Milnor lattice of `x² + y³ + z⁵` is `E₈`, and it is the lattice of the 120 unit
  icosians with the golden-twisted norm (`RH.Cert.IcosianE8.G`, `icosian_isometric_E8`), by an integral congruence. The
  Poincaré note (`intake/raw/plans_2026-12-12/poincare_em/NOTES.md`, p. 5) had `Q_f ≅ −E₈` as classical and the record's
  `E₈` "the root lattice, not this Milnor fibre": it is this Milnor fibre's lattice, and the `Gr(3, 8)` seed's.
* **`klein_relation`**: Klein's invariants of the binary icosahedral group on `ℂ²`, `f` (degree 12), `H` (20), `T` (30),
  satisfy `T² + H³ = 1728 f⁵`: up to scaling `y`, the equation `z² + x³ + y⁵ = 0`, so `ℂ²/I*` is the `E₈` singularity
  whose link is the Poincaré sphere `S³/I*`. The degrees are the note's Molien series `(1 + q³⁰)/((1 − q¹²)(1 − q²⁰))`
  (p. 6). That `f, H, T` are invariant under `I*` and generate the invariants is Klein's theorem, not proved here;
  **`klein_order_five`** is the invariance under the order-5 element `(x, y) ↦ (ζ³x, ζ²y)`.

Standard axioms.
-/

set_option autoImplicit false

namespace RH.GrassmannCluster

open Matrix

/-! ## Integral congruence is symmetric -/

theorem IsoZ.symm {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℤ}
    {B : Matrix κ κ ℤ} (h : IsoZ A B) : IsoZ B A := by
  obtain ⟨e, P, Q, hPQ, hB⟩ := h
  have hQP : Q * P = 1 := mul_eq_one_comm.mp hPQ
  refine ⟨e.symm, Q.submatrix e e, P.submatrix e e, ?_, ?_⟩
  · rw [Matrix.submatrix_mul_equiv, hQP, Matrix.submatrix_one_equiv]
  · rw [← hB, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_submatrix]
    have : (Qᵀ * (Pᵀ * A * P) * Q) = A := by
      calc Qᵀ * (Pᵀ * A * P) * Q = (P * Q)ᵀ * A * (P * Q) := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = A := by rw [hPQ, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    rw [this]
    simp

/-! ## The Milnor lattice of `z² + x^(m+1) + y^(n+1)`, by Sebastiani–Thom -/

/-- The Seifert form of `x^(n+1)` (the singularity `A_n`) in a distinguished basis: `1` on the diagonal, `−1` just above. -/
def seifertA (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun r s => if (r : ℕ) = s then 1 else if (s : ℕ) = r + 1 then -1 else 0

/-- Sebastiani–Thom: the Seifert form of `z² + x^(m+1) + y^(n+1)` is the Kronecker product (the factor of `z²` is `1`). -/
def seifertBP (m n : ℕ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℤ :=
  Matrix.kroneckerMap (· * ·) (seifertA m) (seifertA n)

/-- The Milnor lattice of `z² + x^(m+1) + y^(n+1)`, `V + Vᵀ` (sign flipped: each vanishing cycle has square `2` here). -/
def milnorBP (m n : ℕ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℤ := seifertBP m n + (seifertBP m n)ᵀ

/-- The sign `(−1)^(i + j)` of the cycle `(i, j)`. -/
def milnorSign (m n : ℕ) : Matrix (Fin m × Fin n) (Fin m × Fin n) ℤ :=
  Matrix.diagonal fun x => if ((x.1 : ℕ) + x.2) % 2 = 0 then 1 else -1

theorem milnorSign_sq (m n : ℕ) : milnorSign m n * milnorSign m n = 1 := by
  rw [milnorSign, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext x
  split_ifs <;> norm_num

theorem milnorSign_transpose (m n : ℕ) : (milnorSign m n)ᵀ = milnorSign m n := Matrix.diagonal_transpose _

/-- The grid's arrows in the coordinates `(i, j)`, `u = j + b·i`. -/
theorem arrow_pair (b i i' j j' : ℕ) (hj : j < b) (hj' : j' < b) :
    arrow b (j + b * i) (j' + b * i') =
      if (i' = i + 1 ∧ j' = j) ∨ (i' = i ∧ j' = j + 1) ∨ (i = i' + 1 ∧ j = j' + 1) then 1 else 0 := by
  have hb : 0 < b := by omega
  simp only [arrow, Nat.add_mul_div_left _ _ hb, Nat.add_mul_mod_self_left, Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hj',
    Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj', zero_add]

set_option maxHeartbeats 1000000 in
/-- **The Grassmannian ladder is the singularity ladder.** For every `b`, the Milnor lattice of `z² + x³ + y^(b+1)`, with
the cycle `(i, j)` signed by `(−1)^(i+j)`, is the all-plus form of the `Gr(3, b + 4)` seed, the `2 × b` grid. -/
theorem milnor_ladder (b : ℕ) :
    milnorSign 2 b * milnorBP 2 b * milnorSign 2 b =
      (allPlus (grid 2 b)).submatrix finProdFinEquiv finProdFinEquiv := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  have hj := j.isLt
  have hj' := j'.isLt
  simp only [milnorSign, Matrix.mul_diagonal, Matrix.diagonal_mul, milnorBP, seifertBP, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.kroneckerMap_apply, seifertA, Matrix.of_apply, Matrix.submatrix_apply, allPlus,
    grid, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, finProdFinEquiv_apply_val, arrow_pair b _ _ _ _ hj hj', arrow_pair b _ _ _ _ hj' hj]
  fin_cases i <;> fin_cases i' <;>
    simp only [Fin.ext_iff, true_and, false_and, false_or, or_false, Nat.reduceAdd, zero_add, one_ne_zero, zero_ne_one]
  all_goals split_ifs
  all_goals (try simp only [sub_zero, zero_sub, sub_self, abs_neg, abs_one, abs_zero, mul_one, mul_neg, neg_neg, mul_zero,
      add_zero, zero_add, neg_mul, one_mul, neg_zero, false_and, false_or, or_false, not_false_eq_true] at *)
  all_goals omega

/-- The same, as an integral congruence: the sign change is unimodular and the renumbering a bijection. -/
theorem milnor_iso_ladder (b : ℕ) : IsoZ (milnorBP 2 b) (allPlus (grid 2 b)) := by
  refine ⟨finProdFinEquiv.symm, milnorSign 2 b, milnorSign 2 b, milnorSign_sq 2 b, ?_⟩
  rw [milnorSign_transpose, milnor_ladder, Matrix.submatrix_submatrix]
  simp

/-! ## The ladder's theorems, read on the singularities -/

/-- One period: `x³ + y², …, x³ + y⁷` give `A₂, D₄, E₆, E₈`, the simple elliptic `E₈ ⊕ 0²` and `E₁₂`'s `E₈ ⊕ U ⊕ U`. -/
theorem milnor_base :
    IsoZ (milnorBP 2 1) A2c ∧ IsoZ (milnorBP 2 2) (CartanMatrix.D 4) ∧ IsoZ (milnorBP 2 3) CartanMatrix.E₆ ∧
      IsoZ (milnorBP 2 4) CartanMatrix.E₈ ∧ IsoZ (milnorBP 2 5) T10 ∧ IsoZ (milnorBP 2 6) W12 :=
  ⟨(milnor_iso_ladder 1).trans ladder_base.1, (milnor_iso_ladder 2).trans ladder_base.2.1,
    (milnor_iso_ladder 3).trans ladder_base.2.2.1, (milnor_iso_ladder 4).trans ladder_base.2.2.2.1,
    (milnor_iso_ladder 5).trans ladder_base.2.2.2.2.1, (milnor_iso_ladder 6).trans ladder_base.2.2.2.2.2⟩

/-- **`y^(b+1) → y^(b+7)` adds `E₈ ⊕ U ⊕ U`**, orthogonally, for every `b`. -/
theorem milnor_step (b : ℕ) : IsoZ (milnorBP 2 (b + 6)) (fromBlocks (milnorBP 2 b) 0 0 W12) :=
  (milnor_iso_ladder (b + 6)).trans <| (ladder_step b).trans (IsoZ.blocks (milnor_iso_ladder b).symm (IsoZ.refl W12))

/-- The rungs `x³ + y^(6χ − 1)`: the next one is the last plus `E₈ ⊕ U ⊕ U` (with `milnor_E8`, `E₈^χ ⊕ U^(2χ−2)`). -/
theorem milnor_frame (k : ℕ) : IsoZ (milnorBP 2 (4 + 6 * k + 6)) (fromBlocks (milnorBP 2 (4 + 6 * k)) 0 0 W12) :=
  milnor_step (4 + 6 * k)

theorem milnorSign_det (m n : ℕ) : (milnorSign m n).det * (milnorSign m n).det = 1 := by
  rw [← Matrix.det_mul, milnorSign_sq, Matrix.det_one]

/-- **The determinant is `1, 3, 4, 3, 1, 0` by `b mod 6`**, for every `b ≥ 1` (classically `|H₁(Σ(2, 3, b + 1))|`). -/
theorem milnor_det (b : ℕ) (hb : 1 ≤ b) : (milnorBP 2 b).det = ladderTable (b % 6) := by
  have h := congrArg Matrix.det (milnor_ladder b)
  rw [Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_mul, ladder_det_mod6 b hb] at h
  rw [← h]
  have hs := milnorSign_det 2 b
  linear_combination (-(milnorBP 2 b).det) * hs

/-! ## The joins: `E₈`, the icosians, Klein -/

/-- **The Milnor lattice of `x² + y³ + z⁵` is `E₈`**, and it is the `Gr(3, 8)` seed's (`frame_base`). -/
theorem milnor_E8 : IsoZ (milnorBP 2 4) CartanMatrix.E₈ := milnor_base.2.2.2.1

/-- The certificate's `E₈` is Mathlib's. -/
theorem cert_E8_eq : RH.Cert.IcosianE8.E8 = CartanMatrix.E₈ := by decide

/-- The icosian lattice (the ℤ-span of the 120 unit icosians, golden-twisted norm) is `E₈` over `ℤ`. -/
theorem icosian_iso_E8 : IsoZ RH.Cert.IcosianE8.G CartanMatrix.E₈ :=
  ⟨Equiv.refl _, RH.Cert.IcosianE8.U, RH.Cert.IcosianE8.V, RH.Cert.IcosianE8.U_mul_V, by
    rw [Equiv.coe_refl, Matrix.submatrix_id_id, RH.Cert.IcosianE8.icosian_isometric_E8, cert_E8_eq]⟩

/-- **The Milnor lattice of the `E₈` singularity is the icosian lattice**, by an integral congruence: the singularity
`ℂ²/I*` and the 120 unit icosians `I*` give the same lattice, and the `Gr(3, 8)` seed gives it too. -/
theorem milnor_icosian : IsoZ (milnorBP 2 4) RH.Cert.IcosianE8.G ∧ IsoZ (allPlus (grid 2 4)) RH.Cert.IcosianE8.G :=
  ⟨milnor_E8.trans icosian_iso_E8.symm, frame_base.trans icosian_iso_E8.symm⟩

/-- **The link is a homology sphere**: the `E₈` singularity's Milnor lattice is unimodular (Poincaré's sphere, `H₁ = 0`). -/
theorem milnor_E8_det : (milnorBP 2 4).det = 1 := by
  rw [milnor_det 4 (by norm_num)]
  decide

section Klein

variable {R : Type*} [CommRing R]

/-- Klein's invariant of degree 12 of the binary icosahedral group: the twelve vertices of the icosahedron. -/
def kleinF (x y : R) : R := x * y * (x ^ 10 + 11 * x ^ 5 * y ^ 5 - y ^ 10)

/-- Klein's invariant of degree 20, the Hessian of `f` up to a constant: the twenty faces. -/
def kleinH (x y : R) : R := -(x ^ 20 + y ^ 20) + 228 * (x ^ 15 * y ^ 5 - x ^ 5 * y ^ 15) - 494 * x ^ 10 * y ^ 10

/-- Klein's invariant of degree 30, the Jacobian of `f` and `H` up to a constant: the thirty edges. -/
def kleinT (x y : R) : R :=
  x ^ 30 + y ^ 30 + 522 * (x ^ 25 * y ^ 5 - x ^ 5 * y ^ 25) - 10005 * (x ^ 20 * y ^ 10 + x ^ 10 * y ^ 20)

/-- **Klein's relation**: `T² + H³ = 1728 f⁵`, the equation of the `E₈` singularity `z² + x³ + y⁵ = 0` up to scaling. -/
theorem klein_relation (x y : R) : kleinT x y ^ 2 + kleinH x y ^ 3 = 1728 * kleinF x y ^ 5 := by
  unfold kleinT kleinH kleinF
  ring

/-- The three invariants are fixed by the order-5 element `(x, y) ↦ (ζ³x, ζ²y)` of the binary icosahedral group. -/
theorem klein_order_five (ζ : R) (hζ : ζ ^ 5 = 1) (x y : R) :
    kleinF (ζ ^ 3 * x) (ζ ^ 2 * y) = kleinF x y ∧ kleinH (ζ ^ 3 * x) (ζ ^ 2 * y) = kleinH x y ∧
      kleinT (ζ ^ 3 * x) (ζ ^ 2 * y) = kleinT x y := by
  have p : ∀ k : ℕ, ζ ^ (5 * k) = 1 := fun k => by rw [pow_mul, hζ, one_pow]
  unfold kleinF kleinH kleinT
  refine ⟨?_, ?_, ?_⟩
  · have e1 : ζ ^ 35 = 1 := by simpa using p 7
    have e2 : ζ ^ 30 = 1 := by simpa using p 6
    have e3 : ζ ^ 25 = 1 := by simpa using p 5
    linear_combination (x ^ 11 * y) * e1 + (11 * x ^ 6 * y ^ 6) * e2 - (x * y ^ 11) * e3
  · have e1 : ζ ^ 60 = 1 := by simpa using p 12
    have e2 : ζ ^ 40 = 1 := by simpa using p 8
    have e3 : ζ ^ 55 = 1 := by simpa using p 11
    have e4 : ζ ^ 45 = 1 := by simpa using p 9
    have e5 : ζ ^ 50 = 1 := by simpa using p 10
    linear_combination (-x ^ 20) * e1 + (-y ^ 20) * e2 + (228 * x ^ 15 * y ^ 5) * e3 - (228 * x ^ 5 * y ^ 15) * e4 -
      (494 * x ^ 10 * y ^ 10) * e5
  · have e1 : ζ ^ 90 = 1 := by simpa using p 18
    have e2 : ζ ^ 60 = 1 := by simpa using p 12
    have e3 : ζ ^ 85 = 1 := by simpa using p 17
    have e4 : ζ ^ 65 = 1 := by simpa using p 13
    have e5 : ζ ^ 80 = 1 := by simpa using p 16
    have e6 : ζ ^ 70 = 1 := by simpa using p 14
    linear_combination x ^ 30 * e1 + y ^ 30 * e2 + (522 * x ^ 25 * y ^ 5) * e3 - (522 * x ^ 5 * y ^ 25) * e4 -
      (10005 * x ^ 20 * y ^ 10) * e5 - (10005 * x ^ 10 * y ^ 20) * e6

end Klein

end RH.GrassmannCluster
