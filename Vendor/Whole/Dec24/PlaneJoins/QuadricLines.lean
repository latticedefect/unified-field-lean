import Mathlib
import Vendor.Whole.Dec13.ShtukaRungs.ShtukaFamily

/-!
# The lines on a quadric of rank `2m` over a finite field

Tom, 2026-12-24: "yeah I wouldn't just focus on 167 and brandt".

The tree counts the isotropic vectors of the hyperbolic form `u · v` on `F^{m+1} × F^{m+1}` over every finite field
(`RH.ShtukaFamily.isotropic_count`, `card_isotropic`, `photonCount_isotropic`), and shows by hand, lattice by lattice,
that `L/pL` is that form (sums of `4m` squares: `RH.RungCount.card_sumSqN_eq_hyp`; `RH.D16Rung.card_sumSq16_eq_hyp`).
This file proves it for every quadratic form at once.

* **The count** (`photonCount_mul`, `hyp_isotropic_card`): `(p − 1) · photonCount (2m) p = (p^m − 1)(p^{m−1} + 1)`, and
  the hyperbolic form of rank `2m` over a field with `q` elements has `(q^m − 1)(q^{m−1} + 1)` nonzero isotropic vectors.
* **A half-rank totally singular subspace makes a form hyperbolic, in every characteristic** (`qf_add`, `lagEquiv`,
  `qf_lagEquiv`, `card_qf_zero_of_lagrangian`, `lagrangian_count`, `lagrangian_photonCount`): for `q(x) = x · U x` on
  `F^{2m}` whose polar `U + Uᵀ` pairs a totally singular `E ≅ F^m` perfectly with some `F^m`, the map
  `(u, v) ↦ Eᵀu + (F₀ − Eᵀ F₀ᵀUF₀) v` is a bijection `F^m × F^m → F^{2m}` carrying `u · v` to `q`. Over `𝔽_p`, every
  prime `p`, `2` included: `(p − 1) · photonCount (2m) p` nonzero zeros of `q`.
* **Every nondegenerate quadric of even rank in odd characteristic** (`binCount`, `jacobsthal`, `diagCount_mul`,
  `quadric_count`): for a symmetric invertible `G` over a finite field with `q` elements, `ringChar ≠ 2`,
  `q · #{x : x · Gx = c} = q^{2m} + ν(c) q^m χ((−1)^m det G)`, with `ν(0) = q − 1`, `ν(c) = −1` otherwise and `χ` the
  quadratic character: an orthogonal basis (Mathlib's `exists_orthogonal_basis`), then the binary counts
  `#{a y² + b z² = d} = q + χ(−ab) ν(d)` (a Jacobsthal sum), two coordinates at a time.
* **Split and non-split** (`split_count`, `nonsplit_count`, `split_photonCount`): when `(−1)^m det G` is a square the
  nonzero zeros number `(q^m − 1)(q^{m−1} + 1)` (over `𝔽_p`, `(p − 1) · photonCount (2m) p`); when not,
  `(q^m + 1)(q^{m−1} − 1)`. `det_one_split`: `det G = 1` and `m` even (so rank `≡ 0 mod 4`) is split at every odd prime.

Why it is here: `photonCount n p` is the row sum of every genus table of the tree. It is the number of isotropic lines of
`L/pL` for every even unimodular `L` of rank `n ≡ 0 mod 4` at every odd prime, and at every prime, `2` included, whenever
`L/pL` has a half-rank totally singular subspace; `NeighbourLines.lean` reads it on the lattices.
-/

set_option autoImplicit false

namespace RH.PlaneJoins

open Finset Matrix RH.ShtukaFamily

/-! ## 1. The count -/

/-- **`(p − 1) · photonCount (2(k + 1)) p = (p^{k+1} − 1)(p^k + 1)`.** -/
theorem photonCount_mul (p k : ℕ) :
    ((p : ℤ) - 1) * (photonCount (2 * (k + 1)) p : ℤ) = ((p : ℤ) ^ (k + 1) - 1) * ((p : ℤ) ^ k + 1) := by
  have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have h2 : 2 * (k + 1) / 2 - 1 = k := by omega
  simp only [photonCount, h1, h2]
  push_cast
  rw [mul_add, mul_comm _ (∑ j ∈ range (2 * k + 1), _), geom_sum_mul]
  ring

/-- **The hyperbolic form of rank `2(k + 1)` over a field with `q` elements has `(q^{k+1} − 1)(q^k + 1)` nonzero
isotropic vectors.** -/
theorem hyp_isotropic_card (F : Type) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) :
    ((((univ : Finset ((Fin (k + 1) → F) × (Fin (k + 1) → F))).filter fun v => v.1 ⬝ᵥ v.2 = 0).card : ℕ) : ℤ) - 1 =
      ((Fintype.card F : ℤ) ^ (k + 1) - 1) * ((Fintype.card F : ℤ) ^ k + 1) := by
  rw [card_isotropic, isotropic_count, mul_add, mul_comm _ (∑ j ∈ range (2 * k + 1), _), geom_sum_mul]
  ring

/-! ## 2. A half-rank totally singular subspace makes the form hyperbolic, in every characteristic -/

section Lagrangian

variable {F : Type} [Field F] {n m : ℕ}

/-- The quadratic form `q(x) = x · U x`. Its polar form is `x · (U + Uᵀ) y`. -/
def qf (U : Matrix (Fin n) (Fin n) F) (x : Fin n → F) : F := x ⬝ᵥ (U *ᵥ x)

theorem dot_transpose (U : Matrix (Fin n) (Fin n) F) (x y : Fin n → F) : y ⬝ᵥ (U *ᵥ x) = x ⬝ᵥ (Uᵀ *ᵥ y) := by
  rw [dotProduct_mulVec, dotProduct_comm, mulVec_transpose]

/-- **The polar identity**: `q(x + y) = q(x) + q(y) + x · (U + Uᵀ) y`. -/
theorem qf_add (U : Matrix (Fin n) (Fin n) F) (x y : Fin n → F) :
    qf U (x + y) = qf U x + qf U y + x ⬝ᵥ ((U + Uᵀ) *ᵥ y) := by
  simp only [qf, mulVec_add, add_dotProduct, dotProduct_add, add_mulVec]
  rw [dot_transpose U x y]
  ring

theorem qf_neg (U : Matrix (Fin n) (Fin n) F) (x : Fin n → F) : qf U (-x) = qf U x := by
  simp [qf, mulVec_neg]

theorem qf_zero (U : Matrix (Fin n) (Fin n) F) : qf U 0 = 0 := by simp [qf]

/-- The polar form of `q` is symmetric. -/
theorem polar_symm (U : Matrix (Fin n) (Fin n) F) (x y : Fin n → F) :
    x ⬝ᵥ ((U + Uᵀ) *ᵥ y) = y ⬝ᵥ ((U + Uᵀ) *ᵥ x) := by
  rw [dot_transpose (U + Uᵀ) y x, transpose_add, transpose_transpose, add_comm Uᵀ U]

theorem eq_zero_of_dot {v : Fin m → F} (h : ∀ a : Fin m → F, a ⬝ᵥ v = 0) : v = 0 := by
  funext i
  have := h (Pi.single i 1)
  rwa [single_dotProduct, one_mul] at this

variable (U : Matrix (Fin n) (Fin n) F) (E : Matrix (Fin m) (Fin n) F) (F₀ : Matrix (Fin n) (Fin m) F)

/-- `A = F₀ᵀ U F₀`, the correction that makes the second half totally singular. -/
def lagA : Matrix (Fin m) (Fin m) F := F₀ᵀ * U * F₀

/-- **The map** `(u, v) ↦ Eᵀ u + (F₀ − Eᵀ A) v`. -/
def lagMap (uv : (Fin m → F) × (Fin m → F)) : Fin n → F :=
  Eᵀ *ᵥ uv.1 + (F₀ *ᵥ uv.2 - Eᵀ *ᵥ (lagA U F₀ *ᵥ uv.2))

variable {U E F₀}

section Hyp

variable (hE : ∀ a, qf U (Eᵀ *ᵥ a) = 0) (hEF : E * (U + Uᵀ) * F₀ = 1)
include hE

theorem lag_EGE (a b : Fin m → F) : (Eᵀ *ᵥ a) ⬝ᵥ ((U + Uᵀ) *ᵥ (Eᵀ *ᵥ b)) = 0 := by
  have h := qf_add U (Eᵀ *ᵥ a) (Eᵀ *ᵥ b)
  rw [← mulVec_add, hE, hE, hE] at h
  linear_combination -h

omit hE in
include hEF in
theorem lag_EGF (a v : Fin m → F) : (Eᵀ *ᵥ a) ⬝ᵥ ((U + Uᵀ) *ᵥ (F₀ *ᵥ v)) = a ⬝ᵥ v := by
  rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hEF, one_mulVec]

omit hE in
theorem qf_F₀ (v : Fin m → F) : qf U (F₀ *ᵥ v) = v ⬝ᵥ (lagA U F₀ *ᵥ v) := by
  rw [qf, lagA, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec v F₀ᵀ, vecMul_transpose]

include hEF in
/-- The second half is totally singular. -/
theorem qf_second (v : Fin m → F) : qf U (F₀ *ᵥ v - Eᵀ *ᵥ (lagA U F₀ *ᵥ v)) = 0 := by
  rw [sub_eq_add_neg, qf_add, qf_neg, hE, qf_F₀, mulVec_neg, dotProduct_neg,
    polar_symm U (F₀ *ᵥ v), lag_EGF hEF]
  rw [dotProduct_comm]
  ring

include hEF in
/-- **`q(lagMap (u, v)) = u · v`.** -/
theorem qf_lagMap (uv : (Fin m → F) × (Fin m → F)) : qf U (lagMap U E F₀ uv) = uv.1 ⬝ᵥ uv.2 := by
  rw [lagMap, qf_add, hE, qf_second hE hEF, sub_eq_add_neg, mulVec_add, dotProduct_add,
    mulVec_neg, dotProduct_neg, lag_EGF hEF, lag_EGE hE]
  ring

include hEF in
theorem lagMap_injective : Function.Injective (lagMap U E F₀) := by
  intro uv uv' h
  -- pairing with `Eᵀ a` reads the second coordinate
  have h2 : ∀ (w : (Fin m → F) × (Fin m → F)) (a : Fin m → F),
      (Eᵀ *ᵥ a) ⬝ᵥ ((U + Uᵀ) *ᵥ lagMap U E F₀ w) = a ⬝ᵥ w.2 := by
    intro w a
    rw [lagMap, mulVec_add, dotProduct_add, lag_EGE hE, mulVec_sub, dotProduct_sub, lag_EGF hEF,
      lag_EGE hE]
    ring
  have hv : uv.2 = uv'.2 := by
    have : uv.2 - uv'.2 = 0 := eq_zero_of_dot fun a => by
      rw [dotProduct_sub, ← h2, ← h2, h, sub_self]
    exact sub_eq_zero.1 this
  -- then `Eᵀ u = Eᵀ u'`, and pairing `F₀ b` with it reads the first coordinate
  have hEu : Eᵀ *ᵥ uv.1 = Eᵀ *ᵥ uv'.1 := by
    have h' := h
    simp only [lagMap, hv] at h'
    exact add_right_cancel h'
  have hu : uv.1 - uv'.1 = 0 := eq_zero_of_dot fun b => by
    have h1 : ∀ u : Fin m → F, (F₀ *ᵥ b) ⬝ᵥ ((U + Uᵀ) *ᵥ (Eᵀ *ᵥ u)) = b ⬝ᵥ u := by
      intro u
      rw [polar_symm, lag_EGF hEF, dotProduct_comm]
    rw [dotProduct_sub, ← h1, ← h1, hEu, sub_self]
  exact Prod.ext (sub_eq_zero.1 hu) hv

variable [Fintype F] [DecidableEq F]
include hEF

theorem lagMap_bijective (hn : n = m + m) : Function.Bijective (lagMap U E F₀) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨lagMap_injective hE hEF, ?_⟩
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hn, pow_add]

/-- **A half-rank totally singular subspace makes `q` hyperbolic**: the bijection `F^m × F^m ≃ F^n`. -/
noncomputable def lagEquiv (hn : n = m + m) : (Fin m → F) × (Fin m → F) ≃ (Fin n → F) :=
  Equiv.ofBijective _ (lagMap_bijective hE hEF hn)

theorem qf_lagEquiv (hn : n = m + m) (uv : (Fin m → F) × (Fin m → F)) :
    qf U (lagEquiv hE hEF hn uv) = uv.1 ⬝ᵥ uv.2 :=
  qf_lagMap hE hEF uv

/-- The zeros of `q` are the zeros of the hyperbolic form. -/
theorem card_qf_zero_of_lagrangian (hn : n = m + m) :
    ((univ : Finset (Fin n → F)).filter fun x => qf U x = 0).card =
      ((univ : Finset ((Fin m → F) × (Fin m → F))).filter fun v => v.1 ⬝ᵥ v.2 = 0).card := by
  refine (Finset.card_equiv (lagEquiv hE hEF hn) fun uv => ?_).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [qf_lagEquiv]

end Hyp

variable [Fintype F] [DecidableEq F]

/-- **Kneser's count for every quadratic form with a half-rank totally singular subspace, every finite field, every
characteristic**: `(q^{k+1} − 1)(q^k + 1)` nonzero zeros on `F^{2(k+1)}`. -/
theorem lagrangian_count {k : ℕ} {U : Matrix (Fin n) (Fin n) F} {E : Matrix (Fin (k + 1)) (Fin n) F}
    {F₀ : Matrix (Fin n) (Fin (k + 1)) F} (hE : ∀ a, qf U (Eᵀ *ᵥ a) = 0) (hEF : E * (U + Uᵀ) * F₀ = 1)
    (hn : n = (k + 1) + (k + 1)) :
    ((((univ : Finset (Fin n → F)).filter fun x => qf U x = 0).card : ℕ) : ℤ) - 1 =
      ((Fintype.card F : ℤ) ^ (k + 1) - 1) * ((Fintype.card F : ℤ) ^ k + 1) := by
  rw [card_qf_zero_of_lagrangian hE hEF hn, hyp_isotropic_card]

/-- The same with a right inverse of `E` and an invertible polar form. -/
theorem lagrangian_count' {k : ℕ} {U : Matrix (Fin n) (Fin n) F} {E : Matrix (Fin (k + 1)) (Fin n) F}
    {X : Matrix (Fin n) (Fin (k + 1)) F} (hE : ∀ a, qf U (Eᵀ *ᵥ a) = 0) (hX : E * X = 1)
    (hdet : IsUnit (U + Uᵀ).det) (hn : n = (k + 1) + (k + 1)) :
    ((((univ : Finset (Fin n → F)).filter fun x => qf U x = 0).card : ℕ) : ℤ) - 1 =
      ((Fintype.card F : ℤ) ^ (k + 1) - 1) * ((Fintype.card F : ℤ) ^ k + 1) := by
  refine lagrangian_count (F₀ := (U + Uᵀ)⁻¹ * X) hE ?_ hn
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U + Uᵀ), Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, hX]

/-- **Over `𝔽_p`, every prime `p`, `2` included**: `(p − 1) · photonCount (2(k + 1)) p` nonzero zeros, so
`photonCount (2(k + 1)) p` isotropic lines. -/
theorem lagrangian_photonCount (p : ℕ) [Fact p.Prime] {k : ℕ} {U : Matrix (Fin n) (Fin n) (ZMod p)}
    {E : Matrix (Fin (k + 1)) (Fin n) (ZMod p)} {F₀ : Matrix (Fin n) (Fin (k + 1)) (ZMod p)}
    (hE : ∀ a, qf U (Eᵀ *ᵥ a) = 0) (hEF : E * (U + Uᵀ) * F₀ = 1) (hn : n = (k + 1) + (k + 1)) :
    ((((univ : Finset (Fin n → ZMod p)).filter fun x => qf U x = 0).card : ℕ) : ℤ) - 1 =
      ((p : ℤ) - 1) * (photonCount (2 * (k + 1)) p : ℤ) := by
  rw [lagrangian_count hE hEF hn, ZMod.card, photonCount_mul]

end Lagrangian

/-! ## 3. Every nondegenerate quadric of even rank in odd characteristic -/

section OddChar

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- `ν(0) = q − 1`, `ν(c) = −1` for `c ≠ 0`. -/
def nuQ (c : F) : ℤ := if c = 0 then (Fintype.card F : ℤ) - 1 else -1

theorem nuQ_eq (c : F) : nuQ c = (Fintype.card F : ℤ) * (if c = 0 then 1 else 0) - 1 := by
  unfold nuQ
  split_ifs <;> ring

variable (hF : ringChar F ≠ 2)
include hF

/-- `#{y : a y² = c} = 1 + χ(a c)`. -/
theorem card_sq_eq {a : F} (ha : a ≠ 0) (c : F) :
    (∑ y : F, if a * y ^ 2 = c then (1 : ℤ) else 0) = 1 + quadraticChar F (a * c) := by
  have key : ∀ y : F, a * y ^ 2 = c ↔ y ^ 2 = a * c * (a⁻¹) ^ 2 := by
    intro y
    constructor
    · intro h
      rw [← h]
      field_simp
    · intro h
      rw [h]
      field_simp
  simp_rw [key]
  rw [Finset.sum_boole]
  have h := quadraticChar_card_sqrts hF (a * c * (a⁻¹) ^ 2)
  rw [Set.toFinset_ofPred] at h
  rw [h, map_mul, quadraticChar_sq_one' (inv_ne_zero ha), mul_one, add_comm]

/-- `Σ_s χ(u s + t) = 0` for `u ≠ 0`. -/
theorem sum_char_affine {u : F} (hu : u ≠ 0) (t : F) : ∑ s : F, quadraticChar F (u * s + t) = 0 := by
  have hb : Function.Bijective fun s : F => u * s + t :=
    Finite.injective_iff_bijective.1 fun s s' h => mul_left_cancel₀ hu (add_right_cancel h)
  rw [Fintype.sum_bijective _ hb (fun s => quadraticChar F (u * s + t)) (quadraticChar F) fun _ => rfl]
  exact quadraticChar_sum_zero hF

/-- **The Jacobsthal sum**: `Σ_s χ(s (d − s)) = χ(−1) ν(d)`. -/
theorem jacobsthal (d : F) : ∑ s : F, quadraticChar F (s * (d - s)) = quadraticChar F (-1) * nuQ d := by
  by_cases hd : d = 0
  · subst hd
    have h : ∀ s : F, quadraticChar F (s * (0 - s)) =
        quadraticChar F (-1) - (if s = 0 then quadraticChar F (-1) else 0) := by
      intro s
      by_cases hs : s = 0
      · simp [hs]
      · rw [if_neg hs, sub_zero, show s * (0 - s) = -1 * s ^ 2 by ring, map_mul, quadraticChar_sq_one' hs,
          mul_one]
    rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _), Finset.card_univ, nuQ, if_pos rfl, nsmul_eq_mul]
    ring
  · have h : ∀ s : F, quadraticChar F (s * (d - s)) = if s = 0 then 0 else quadraticChar F (d * s⁻¹ - 1) := by
      intro s
      by_cases hs : s = 0
      · simp [hs]
      · rw [if_neg hs, show s * (d - s) = s ^ 2 * (d * s⁻¹ - 1) by field_simp, map_mul,
          quadraticChar_sq_one' hs, one_mul]
    have hb : Function.Bijective fun s : F => d * s⁻¹ :=
      Finite.injective_iff_bijective.1 fun s s' h => inv_injective (mul_left_cancel₀ hd h)
    have h2 : ∀ t : F, (if t = 0 then 0 else quadraticChar F (t - 1)) =
        quadraticChar F (1 * t + -1) - (if t = 0 then quadraticChar F (-1) else 0) := by
      intro t
      by_cases ht : t = 0
      · simp [ht]
      · rw [if_neg ht, if_neg ht, sub_zero, one_mul, sub_eq_add_neg]
    rw [Finset.sum_congr rfl fun s _ => h s,
      Fintype.sum_bijective _ hb (fun s => if s = 0 then 0 else quadraticChar F (d * s⁻¹ - 1))
        (fun t => if t = 0 then 0 else quadraticChar F (t - 1)) fun s => by
          simp only [mul_eq_zero, hd, inv_eq_zero, false_or],
      Finset.sum_congr rfl fun t _ => h2 t, Finset.sum_sub_distrib, sum_char_affine hF one_ne_zero,
      Finset.sum_ite_eq', if_pos (Finset.mem_univ _), nuQ, if_neg hd]
    ring

/-- `Σ_y g(a y²) = Σ_s (1 + χ(a s)) g(s)`. -/
theorem sum_sq_comp {a : F} (ha : a ≠ 0) (g : F → ℤ) :
    ∑ y : F, g (a * y ^ 2) = ∑ s : F, (1 + quadraticChar F (a * s)) * g s := by
  have h1 : ∀ y : F, g (a * y ^ 2) = ∑ s : F, if a * y ^ 2 = s then g s else 0 := by
    intro y
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_congr rfl fun y _ => (boole_mul (a * y ^ 2 = s) (g s)).symm, ← Finset.sum_mul, card_sq_eq hF ha]

/-- **The binary count**: `#{(y, z) : a y² + b z² = d} = q + χ(−ab) ν(d)`. -/
theorem binCount {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (d : F) :
    (∑ y : F, ∑ z : F, if a * y ^ 2 + b * z ^ 2 = d then (1 : ℤ) else 0) =
      (Fintype.card F : ℤ) + quadraticChar F (-(a * b)) * nuQ d := by
  have h1 : ∀ y : F, (∑ z : F, if a * y ^ 2 + b * z ^ 2 = d then (1 : ℤ) else 0) =
      1 + quadraticChar F (b * (d - a * y ^ 2)) := by
    intro y
    rw [← card_sq_eq hF hb]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : a * y ^ 2 + b * z ^ 2 = d
    · rw [if_pos h, if_pos (by rw [← h]; ring)]
    · rw [if_neg h, if_neg fun h' => h (by rw [h']; ring)]
  rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, sum_sq_comp hF ha (fun s => quadraticChar F (b * (d - s)))]
  have h2 : ∀ s : F, (1 + quadraticChar F (a * s)) * quadraticChar F (b * (d - s)) =
      quadraticChar F (-b * s + b * d) + quadraticChar F (a * b) * quadraticChar F (s * (d - s)) := by
    intro s
    rw [add_mul, one_mul, ← map_mul, ← map_mul]
    congr 1 <;> congr 1 <;> ring
  rw [Finset.sum_congr rfl fun s _ => h2 s, Finset.sum_add_distrib, sum_char_affine hF (neg_ne_zero.2 hb),
    ← Finset.mul_sum, jacobsthal hF, show -(a * b) = -1 * (a * b) by ring, map_mul (quadraticChar F) (-1) (a * b)]
  ring

omit hF in
/-- Sums over `F^{n+2}` split off two coordinates. -/
theorem sum_fun_two {n : ℕ} (f : (Fin (n + 2) → F) → ℤ) :
    ∑ y, f y = ∑ a : F, ∑ b : F, ∑ y' : Fin n → F, f (Fin.cons a (Fin.cons b y')) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1 + 1) => F).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => F).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The number of `y` with `Σ wᵢ yᵢ² = c`. -/
def diagCount {n : ℕ} (w : Fin n → F) (c : F) : ℤ := ∑ y : Fin n → F, if ∑ i, w i * y i ^ 2 = c then 1 else 0

/-- **The diagonal count in even rank**: `q · #{Σ wᵢ yᵢ² = c} = q^{2k} + ν(c) q^k χ((−1)^k Π wᵢ)`. -/
theorem diagCount_mul (k : ℕ) {n : ℕ} (hn : n = 2 * k) (w : Fin n → F) (hw : ∀ i, w i ≠ 0) (c : F) :
    (Fintype.card F : ℤ) * diagCount w c =
      (Fintype.card F : ℤ) ^ (2 * k) + nuQ c * (Fintype.card F : ℤ) ^ k *
        quadraticChar F ((-1) ^ k * ∏ i, w i) := by
  induction k generalizing n with
  | zero =>
    subst hn
    simp only [diagCount, Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty, pow_zero, mul_one,
      map_one, Fintype.sum_unique]
    unfold nuQ
    by_cases hc : c = 0
    · simp [hc]
    · simp [hc, Ne.symm hc]
  | succ k ih =>
    obtain rfl : n = 2 * k + 2 := by omega
    set q : ℤ := (Fintype.card F : ℤ)
    set w' : Fin (2 * k) → F := fun i => w i.succ.succ
    have hw' : ∀ i, w' i ≠ 0 := fun i => hw _
    have hsum : ∀ (a b : F) (y' : Fin (2 * k) → F),
        ∑ i, w i * (Fin.cons a (Fin.cons b y') : Fin (2 * k + 2) → F) i ^ 2 =
          w 0 * a ^ 2 + w (Fin.succ 0) * b ^ 2 + ∑ i, w' i * y' i ^ 2 := by
      intro a b y'
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, w']
      ring
    have hstep : diagCount w c = ∑ y' : Fin (2 * k) → F, (q + quadraticChar F (-(w 0 * w (Fin.succ 0))) *
        nuQ (c - ∑ i, w' i * y' i ^ 2)) := by
      rw [diagCount, sum_fun_two]
      simp_rw [hsum]
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [← binCount hF (hw 0) (hw _) (c - ∑ i, w' i * y' i ^ 2)]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases h : w 0 * a ^ 2 + w (Fin.succ 0) * b ^ 2 + ∑ i, w' i * y' i ^ 2 = c
      · rw [if_pos h, if_pos (by rw [← h]; ring)]
      · rw [if_neg h, if_neg fun h' => h (by rw [h']; ring)]
    have hnu : ∑ y' : Fin (2 * k) → F, nuQ (c - ∑ i, w' i * y' i ^ 2) = q * diagCount w' c - q ^ (2 * k) := by
      have hc : ∀ y' : Fin (2 * k) → F, (if c - ∑ i, w' i * y' i ^ 2 = 0 then (1 : ℤ) else 0) =
          if ∑ i, w' i * y' i ^ 2 = c then 1 else 0 := by
        intro y'
        by_cases h : ∑ i, w' i * y' i ^ 2 = c
        · rw [if_pos h, if_pos (sub_eq_zero.2 h.symm)]
        · rw [if_neg h, if_neg fun h' => h (sub_eq_zero.1 h').symm]
      simp_rw [nuQ_eq]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_congr rfl fun y' _ => hc y', Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, diagCount]
      push_cast
      ring
    have ih' := ih (n := 2 * k) rfl w' hw'
    have hprod : quadraticChar F ((-1) ^ (k + 1) * ∏ i, w i) =
        quadraticChar F (-(w 0 * w (Fin.succ 0))) * quadraticChar F ((-1) ^ k * ∏ i, w' i) := by
      rw [← map_mul, Fin.prod_univ_succ, Fin.prod_univ_succ]
      congr 1
      simp only [w']
      ring
    rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      ← Finset.mul_sum, hnu, hprod, nsmul_eq_mul]
    push_cast
    linear_combination (q * quadraticChar F (-(w 0 * w (Fin.succ 0)))) * ih'

/-- **Every nondegenerate quadric of even rank in odd characteristic**: for `G` symmetric and invertible,
`q · #{x : x · Gx = c} = q^{2k} + ν(c) q^k χ((−1)^k det G)`. -/
theorem quadric_count (k : ℕ) {n : ℕ} (hn : n = 2 * k) (G : Matrix (Fin n) (Fin n) F) (hG : Gᵀ = G)
    (hdet : G.det ≠ 0) (c : F) :
    (Fintype.card F : ℤ) * (∑ x : Fin n → F, if x ⬝ᵥ (G *ᵥ x) = c then (1 : ℤ) else 0) =
      (Fintype.card F : ℤ) ^ (2 * k) + nuQ c * (Fintype.card F : ℤ) ^ k *
        quadraticChar F ((-1) ^ k * G.det) := by
  letI : Invertible (2 : F) := invertibleOfNonzero (Ring.two_ne_zero hF)
  set B := Matrix.toBilin' G with hBdef
  have hBapp : ∀ x y, B x y = x ⬝ᵥ (G *ᵥ y) := Matrix.toBilin'_apply' G
  have hB : LinearMap.IsSymm B :=
    LinearMap.BilinForm.isSymm_iff.1 ⟨fun x y => by rw [hBapp, hBapp, dot_transpose G x y, hG]⟩
  obtain ⟨v0, hv0⟩ := LinearMap.BilinForm.exists_orthogonal_basis hB
  set v := v0.reindex (finCongr (Module.finrank_fin_fun F)) with hvdef
  have hv : ∀ i j, i ≠ j → B (v i) (v j) = 0 := by
    intro i j hij
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
    exact hv0 fun h => hij ((finCongr _).symm.injective h)
  set w : Fin n → F := fun i => B (v i) (v i) with hwdef
  have hdiag : LinearMap.BilinForm.toMatrix v B = Matrix.diagonal w := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    by_cases h : i = j
    · subst h
      simp [w]
    · rw [Matrix.diagonal_apply_ne _ h, hv i j h]
  have hchange := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix (Pi.basisFun F (Fin n)) v B
  rw [LinearMap.BilinForm.toMatrix_basisFun, hBdef, LinearMap.BilinForm.toMatrix'_toBilin', ← hBdef, hdiag] at hchange
  set P := (Pi.basisFun F (Fin n)).toMatrix v
  have hPdet : P.det ≠ 0 := by
    have h1 := Module.Basis.toMatrix_mul_toMatrix_flip (Pi.basisFun F (Fin n)) v
    intro h0
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h2
    exact zero_ne_one h2
  have hdetw : ∏ i, w i = P.det ^ 2 * G.det := by
    have h1 := congrArg Matrix.det hchange
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at h1
    rw [← h1]
    ring
  have hw : ∀ i, w i ≠ 0 := by
    have h1 : ∏ i, w i ≠ 0 := by
      rw [hdetw]
      exact mul_ne_zero (pow_ne_zero _ hPdet) hdet
    exact fun i => Finset.prod_ne_zero_iff.1 h1 i (Finset.mem_univ _)
  have hchi : quadraticChar F ((-1) ^ k * ∏ i, w i) = quadraticChar F ((-1) ^ k * G.det) := by
    rw [hdetw, show (-1) ^ k * (P.det ^ 2 * G.det) = P.det ^ 2 * ((-1) ^ k * G.det) by ring, map_mul,
      quadraticChar_sq_one' hPdet, one_mul]
  have hval : ∀ y : Fin n → F, v.equivFun.symm y ⬝ᵥ (G *ᵥ v.equivFun.symm y) = ∑ i, w i * y i ^ 2 := by
    intro y
    rw [← hBapp, ← LinearMap.BilinForm.dotProduct_toMatrix_mulVec, hdiag]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcount : (∑ x : Fin n → F, if x ⬝ᵥ (G *ᵥ x) = c then (1 : ℤ) else 0) = diagCount w c := by
    rw [← Fintype.sum_equiv v.equivFun.symm.toEquiv (fun y => if ∑ i, w i * y i ^ 2 = c then (1 : ℤ) else 0)
      (fun x => if x ⬝ᵥ (G *ᵥ x) = c then (1 : ℤ) else 0) fun y => by
        rw [show v.equivFun.symm.toEquiv y = v.equivFun.symm y from rfl, hval]]
    rfl
  rw [hcount, diagCount_mul hF k hn w hw c, hchi]

/-- **Split quadrics**: when `(−1)^{k+1} det G` is a square, `(q^{k+1} − 1)(q^k + 1)` nonzero zeros. -/
theorem split_count (k : ℕ) {n : ℕ} (hn : n = 2 * (k + 1)) (G : Matrix (Fin n) (Fin n) F) (hG : Gᵀ = G)
    (hdet : G.det ≠ 0) (hsq : quadraticChar F ((-1) ^ (k + 1) * G.det) = 1) :
    ((((univ : Finset (Fin n → F)).filter fun x => x ⬝ᵥ (G *ᵥ x) = 0).card : ℕ) : ℤ) - 1 =
      ((Fintype.card F : ℤ) ^ (k + 1) - 1) * ((Fintype.card F : ℤ) ^ k + 1) := by
  have h := quadric_count hF (k + 1) hn G hG hdet 0
  rw [Finset.sum_boole, hsq, nuQ, if_pos rfl] at h
  have hq : (Fintype.card F : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine mul_left_cancel₀ hq ?_
  linear_combination h

/-- **Non-split quadrics**: when `(−1)^{k+1} det G` is not a square, `(q^{k+1} + 1)(q^k − 1)` nonzero zeros. -/
theorem nonsplit_count (k : ℕ) {n : ℕ} (hn : n = 2 * (k + 1)) (G : Matrix (Fin n) (Fin n) F) (hG : Gᵀ = G)
    (hdet : G.det ≠ 0) (hsq : quadraticChar F ((-1) ^ (k + 1) * G.det) = -1) :
    ((((univ : Finset (Fin n → F)).filter fun x => x ⬝ᵥ (G *ᵥ x) = 0).card : ℕ) : ℤ) - 1 =
      ((Fintype.card F : ℤ) ^ (k + 1) + 1) * ((Fintype.card F : ℤ) ^ k - 1) := by
  have h := quadric_count hF (k + 1) hn G hG hdet 0
  rw [Finset.sum_boole, hsq, nuQ, if_pos rfl] at h
  have hq : (Fintype.card F : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine mul_left_cancel₀ hq ?_
  linear_combination h

omit hF [Fintype F] [DecidableEq F] in
/-- `x · (U + Uᵀ) x = 2 q(x)`. -/
theorem polar_self {n : ℕ} (U : Matrix (Fin n) (Fin n) F) (x : Fin n → F) : x ⬝ᵥ ((U + Uᵀ) *ᵥ x) = 2 * qf U x := by
  rw [add_mulVec, dotProduct_add, ← dot_transpose U x x, qf]
  ring

/-- **`det (U + Uᵀ) = 1` in rank `2(k + 1)` with `k + 1` even, so rank `≡ 0 mod 4`: split.** The zeros of
`q(x) = x · U x` number `(q^{k+1} − 1)(q^k + 1) + 1`. -/
theorem det_one_split (k : ℕ) (hk : Even (k + 1)) {n : ℕ} (hn : n = 2 * (k + 1)) (U : Matrix (Fin n) (Fin n) F)
    (hdet : (U + Uᵀ).det = 1) :
    ((((univ : Finset (Fin n → F)).filter fun x => qf U x = 0).card : ℕ) : ℤ) - 1 =
      ((Fintype.card F : ℤ) ^ (k + 1) - 1) * ((Fintype.card F : ℤ) ^ k + 1) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hset : ((univ : Finset (Fin n → F)).filter fun x => qf U x = 0) =
      (univ : Finset (Fin n → F)).filter fun x => x ⬝ᵥ ((U + Uᵀ) *ᵥ x) = 0 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [polar_self, mul_eq_zero, or_iff_right h2]
  rw [hset]
  have hd : (U + Uᵀ).det ≠ 0 := by rw [hdet]; exact one_ne_zero
  refine split_count hF k hn (U + Uᵀ) (by rw [transpose_add, transpose_transpose, add_comm]) hd ?_
  rw [hdet, mul_one, hk.neg_one_pow, map_one]

end OddChar

/-- **Over `𝔽_p`, `p` odd: every `q(x) = x · U x` with `det (U + Uᵀ) = 1` in rank `4j` has `(p − 1) · photonCount (4j) p`
nonzero zeros**: `photonCount (4j) p` isotropic lines. -/
theorem split_photonCount (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) (hk : Even (k + 1)) {n : ℕ}
    (hn : n = 2 * (k + 1)) (U : Matrix (Fin n) (Fin n) (ZMod p)) (hdet : (U + Uᵀ).det = 1) :
    ((((univ : Finset (Fin n → ZMod p)).filter fun x => qf U x = 0).card : ℕ) : ℤ) - 1 =
      ((p : ℤ) - 1) * (photonCount (2 * (k + 1)) p : ℤ) := by
  rw [det_one_split (by rw [ZMod.ringChar_zmod_n]; exact hp2) k hk hn U hdet, ZMod.card, photonCount_mul]

end RH.PlaneJoins

#print axioms RH.PlaneJoins.photonCount_mul
#print axioms RH.PlaneJoins.hyp_isotropic_card
#print axioms RH.PlaneJoins.qf_add
#print axioms RH.PlaneJoins.qf_lagMap
#print axioms RH.PlaneJoins.lagMap_injective
#print axioms RH.PlaneJoins.lagMap_bijective
#print axioms RH.PlaneJoins.lagEquiv
#print axioms RH.PlaneJoins.qf_lagEquiv
#print axioms RH.PlaneJoins.card_qf_zero_of_lagrangian
#print axioms RH.PlaneJoins.lagrangian_count
#print axioms RH.PlaneJoins.lagrangian_count'
#print axioms RH.PlaneJoins.lagrangian_photonCount
#print axioms RH.PlaneJoins.card_sq_eq
#print axioms RH.PlaneJoins.sum_char_affine
#print axioms RH.PlaneJoins.jacobsthal
#print axioms RH.PlaneJoins.sum_sq_comp
#print axioms RH.PlaneJoins.binCount
#print axioms RH.PlaneJoins.sum_fun_two
#print axioms RH.PlaneJoins.diagCount_mul
#print axioms RH.PlaneJoins.quadric_count
#print axioms RH.PlaneJoins.split_count
#print axioms RH.PlaneJoins.nonsplit_count
#print axioms RH.PlaneJoins.polar_self
#print axioms RH.PlaneJoins.det_one_split
#print axioms RH.PlaneJoins.split_photonCount
