import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.PlaneForms
import Vendor.Whole.Nov17.YmGapNewer.LadderGap
import Vendor.Whole.Nov17.YmGapNewer.TraceConcentration
import Vendor.Nov03.TriangleFamily
import Vendor.Nov02.TriangleGroups
import Vendor.Nov01.Octavians
import Vendor.Nov01.E8Arithmetic

/-!
# The `(2, 3, 7)` triangle star is `E8 ⊕ U`: the walls, the Hodge model and the neighbour step on one star

Tom, 2026-12-24: "yea you have a list deploy an agent for each to serach everything in the tree"

Found: `YangMills.TriangleLattice.e10_hodge` (`.lake/ym_gap/YMGap/TriangleLattice.lean`, and the same file under
`intake/raw/ym_gap_wick_2026-12-14/YMGap/`), the form of the `(2, 3, 7)` star is minus `latB`. No module of `Vendor`,
`Theorems`, `Definitions` or `Ports` had it under this or another name. Part I is ym_gap's Lean, copied in its own
namespaces: `TriangleLattice` (the star of every triangle `(p, q, r)`, its weight at the centre, `e8_star`, `e10_hodge`),
the finite-spectrum part of `HodgeIndex`, and the part of `TriangleHodge` that is not about gauge families (`starBilN n`
for every `n`, `starN_hodgeHyp`, `starN_neg_iff`, `hasIndex_iff_starIsometry`). If those modules are brought in elsewhere,
Part I is to be replaced by the imports. Part II is the joins.

* `starG`, `e10Form_gram`, `starG_unimodular`, `starG_substars`, `starMapQ`, **`starQB_starMapQ`**, **`map_starMapQ`**:
  `e10Form` is the form of an integral unimodular matrix, with the build's `E₈` and affine `E₈` as sub-stars; `toStar`, with the sign of `b` flipped, is an isomorphism of `ℚ⁸ ⊕ U` with `ℚ¹⁰` that
  carries `formU cartanQ` to it, as bilinear forms, and `ℤ⁸ ⊕ U` onto `ℤ¹⁰`.
* **`star_walls`**, **`star_latB`**, `e10Form_walls`, `e10Form_formU`, `starBilin_formU`, `starBilN_seven`: so the star form is
  the pairing of the M-theory walls (`pair_wallMap`), is minus `latB`, and is both bilinear forms of `TriangleHodge`.
* **`overext_gram`** (any `V`, any `B`, any `θ` of norm 2), `starVertex_ext`, `starWall`, **`starWall_gram`**,
  **`map_starToWall`**: the star is the diagram of `E8` with `e − θ` and `−(e + f)` added, `θ` the highest root; its ten
  vertices are ten walls with that Gram matrix, and they span the lattice of walls.
* `e10Form_nbrIso`, **`starStep_isometry`**, **`kneser_star`**, `kneser_walls_star`, **`e8_star_step`**: every Kneser step of this
  `E8` keeps the star form and carries its neighbour plus the plane onto the lattice of the star; at every prime `p` for
  `RH.AbsoluteShtuka.e8Kneser`; on the walls it is the step of `kneser_walls`.
* **`star7_hodge_any`**, **`walls_hodge`**, `ample_wall`, `star_flat_no_negative`, **`gap_of_star7`**: every class of negative
  square of the star is an ample class, so the walls have a Hodge index; the ample class of the Hodge model is the wall
  vector `δ − dual`; an isometry of a finite transfer form into minus the star gives its gap.
* **`starForm_groupArea`** (every `(p, q, r)`), `excess_groupArea`, `klein_star`: the weight at the centre is minus the area
  `RH.TriangleFamily.groupArea p q r` over `2π`; Klein's 168 from it, with `|PSL(2, 7)|` and the automorphisms of the Fano
  plane.
* `coxStar_isometry`, **`coxStar_charpoly`**, `coxStar_eigenvalue`, `coxStar_infinite_order`, **`coxStar_walls`**: the product
  of the reflections in the ten simple walls is the Coxeter element of the star; its characteristic polynomial is
  Lehmer's, it has a real eigenvalue between `1.17` and `1.18`, and it has infinite order.

Why it is here: the triangle ladder of the Yang–Mills side, the Hodge model of the elliptic-curve side, the walls of the
M-theory billiard and the plane of the neighbour step are one lattice, and the hyperbolic triangle is its diagram.

Not here: `code_klein` with ym_gap's own count (`E8Names.codeLabellings`, which no built library has); the doors of
`TriangleHodge` on gauge families (`SliceIsometry`, `FamilyStarIsometry`, `jointExistenceWithGap_of_starIsometry`), which are
about OpenAI's families and not about this lattice; that `1.17628…` is the smallest Salem number.
-/

set_option autoImplicit false

open Finset Matrix

noncomputable section

/-! # Part I. The declarations of ym_gap -/

-- COPIED from .lake/ym_gap/YMGap/TriangleLattice.lean (whole file; `RH.Plans.E8Hodge` is `RH.E8Hodge` here; `code_klein` is `RH.PlaneJoins.klein_star` below).
namespace YangMills.TriangleLattice

/-- The form of a path `z 0, …, z (m − 1)` whose vertex `m − 1` is joined to `z m`. -/
def pathForm (m : ℕ) (z : ℕ → ℝ) : ℝ := ∑ i ∈ range m, (2 * z i ^ 2 - 2 * z i * z (i + 1))

/-- The squares of the elimination along a path. -/
def pathSquares (m : ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range m, ((k + 2 : ℝ) / (k + 1)) * (z k - ((k + 1 : ℝ) / (k + 2)) * z (k + 1)) ^ 2

/-- **Elimination along a path**, from its free end. -/
theorem pathForm_eq (m : ℕ) (z : ℕ → ℝ) :
    pathForm m z = pathSquares m z - ((m : ℝ) / (m + 1)) * z m ^ 2 := by
  induction m with
  | zero => simp [pathForm, pathSquares]
  | succ m ih =>
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have e1 : pathForm (m + 1) z = pathForm m z + (2 * z m ^ 2 - 2 * z m * z (m + 1)) := by
      simp only [pathForm, sum_range_succ]
    have e2 : pathSquares (m + 1) z = pathSquares m z +
        ((m + 2 : ℝ) / (m + 1)) * (z m - ((m + 1 : ℝ) / (m + 2)) * z (m + 1)) ^ 2 := by
      simp [pathSquares, sum_range_succ]
    rw [e1, e2, ih]
    push_cast
    field_simp
    ring

theorem pathSquares_nonneg (m : ℕ) (z : ℕ → ℝ) : 0 ≤ pathSquares m z :=
  sum_nonneg fun k _ => by positivity

/-- An arm of `m` vertices ending at the centre `c`. -/
def arm (m : ℕ) (z : ℕ → ℝ) (c : ℝ) : ℕ → ℝ := fun i => if i < m then z i else c

theorem arm_end (m : ℕ) (z : ℕ → ℝ) (c : ℝ) : arm m z c m = c := by simp [arm]

/-- The form of the star `T_{p,q,r}`: the centre `c` and three arms of `p − 1`, `q − 1`, `r − 1` vertices, each read
from its free end (`2c²` and the three path forms). -/
def starForm (p q r : ℕ) (a b d : ℕ → ℝ) (c : ℝ) : ℝ :=
  2 * c ^ 2 + pathForm (p - 1) (arm (p - 1) a c) + pathForm (q - 1) (arm (q - 1) b c) +
    pathForm (r - 1) (arm (r - 1) d c)

/-- The squares of the elimination along the three arms. -/
def starSquares (p q r : ℕ) (a b d : ℕ → ℝ) (c : ℝ) : ℝ :=
  pathSquares (p - 1) (arm (p - 1) a c) + pathSquares (q - 1) (arm (q - 1) b c) +
    pathSquares (r - 1) (arm (r - 1) d c)

/-- **The star of a triangle**: its form is the squares plus `(1/p + 1/q + 1/r − 1) c²`, the angle excess of the
triangle `(π/p, π/q, π/r)` over `π`. -/
theorem starForm_eq {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (a b d : ℕ → ℝ) (c : ℝ) :
    starForm p q r a b d c = starSquares p q r a b d c + (1 / p + 1 / q + 1 / r - 1) * c ^ 2 := by
  rw [starForm, starSquares, pathForm_eq, pathForm_eq, pathForm_eq, arm_end, arm_end, arm_end]
  have ep : ((p - 1 : ℕ) : ℝ) = p - 1 := by rw [Nat.cast_sub hp]; simp
  have eq' : ((q - 1 : ℕ) : ℝ) = q - 1 := by rw [Nat.cast_sub hq]; simp
  have er : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub hr]; simp
  rw [ep, eq', er]
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have kp : ((p : ℝ) - 1) / ((p : ℝ) - 1 + 1) = 1 - 1 / p := by rw [sub_add_cancel]; field_simp
  have kq : ((q : ℝ) - 1) / ((q : ℝ) - 1 + 1) = 1 - 1 / q := by rw [sub_add_cancel]; field_simp
  have kr : ((r : ℝ) - 1) / ((r : ℝ) - 1 + 1) = 1 - 1 / r := by rw [sub_add_cancel]; field_simp
  rw [kp, kq, kr]
  ring

/-- **The weight on the centre of `T_{2,3,n}` is the excess of the `(2, 3, n)` triangle** over `π`
(`LadderGap.excess`). -/
theorem star_23n {n : ℕ} (hn : 0 < n) (a b d : ℕ → ℝ) (c : ℝ) :
    starForm 2 3 n a b d c = starSquares 2 3 n a b d c + LadderGap.excess n / Real.pi * c ^ 2 := by
  rw [starForm_eq (by norm_num) (by norm_num) hn, LadderGap.excess]
  congr 1
  field_simp
  push_cast
  ring

/-- The marks: the arm of `m` vertices with `z k = (k + 1)/(m + 1) · c`. -/
noncomputable def marks (m : ℕ) (c : ℝ) : ℕ → ℝ := fun k => ((k + 1 : ℝ) / (m + 1)) * c

/-- On the marks the squares of a path vanish. -/
theorem pathSquares_marks (m : ℕ) (c : ℝ) : pathSquares m (arm m (marks m c) c) = 0 := by
  apply sum_eq_zero
  intro k hk
  rw [mem_range] at hk
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  by_cases hk1 : k + 1 < m
  · simp only [arm, if_pos hk, if_pos hk1, marks]
    push_cast
    field_simp
    ring
  · have hkm : k + 1 = m := by omega
    simp only [arm, if_pos hk, if_neg hk1, marks]
    subst hkm
    push_cast
    field_simp
    ring

/-- On the marks the squares of the star vanish. -/
theorem starSquares_marks (p q r : ℕ) (c : ℝ) :
    starSquares p q r (marks (p - 1) c) (marks (q - 1) c) (marks (r - 1) c) c = 0 := by
  simp [starSquares, pathSquares_marks]

/-- **On the marks the form is the excess.** -/
theorem star_23n_marks {n : ℕ} (hn : 0 < n) (c : ℝ) :
    starForm 2 3 n (marks 1 c) (marks 2 c) (marks (n - 1) c) c = LadderGap.excess n / Real.pi * c ^ 2 := by
  rw [star_23n hn]
  have := starSquares_marks 2 3 n c
  simp only [show (2 : ℕ) - 1 = 1 from rfl, show (3 : ℕ) - 1 = 2 from rfl] at this
  rw [this, zero_add]

/-- **`E₈` is the star of `(2, 3, 5)`**: Mathlib's Cartan form, with the centre at node 3 and the arms `1`; `0, 2`;
`7, 6, 5, 4`. -/
theorem e8_star (x : Fin 8 → ℝ) :
    x ⬝ᵥ (RH.E8Hodge.C8 *ᵥ x) =
      starForm 2 3 5 (fun _ => x 1) (fun i => if i = 0 then x 0 else x 2)
        (fun i => if i = 0 then x 7 else if i = 1 then x 6 else if i = 2 then x 5 else x 4) (x 3) := by
  rw [RH.E8Hodge.e8_form_expand]
  simp [starForm, pathForm, arm, sum_range_succ]
  ring

/-- With the centre at zero, a path whose squares vanish is zero. -/
theorem path_zero {m : ℕ} {z : ℕ → ℝ} (h : pathSquares m z = 0) (hm : z m = 0) : ∀ i ≤ m, z i = 0 := by
  have hsq := (sum_eq_zero_iff_of_nonneg (fun k _ => by positivity)).1 h
  have step : ∀ k < m, z k = ((k + 1 : ℝ) / (k + 2)) * z (k + 1) := by
    intro k hk
    have h0 := hsq k (mem_range.2 hk)
    have hpos : ((k + 2 : ℝ) / (k + 1)) ≠ 0 := by positivity
    have h1 := pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h0).resolve_left hpos)
    linarith
  have key : ∀ j i, i + j = m → z i = 0 := by
    intro j
    induction j with
    | zero => intro i hi; rw [show i = m by omega]; exact hm
    | succ j ih => intro i hi; rw [step i (by omega), ih (i + 1) (by omega), mul_zero]
  intro i hi
  exact key (m - i) i (by omega)

theorem arm_lt {m : ℕ} {z : ℕ → ℝ} {c : ℝ} {i : ℕ} (hi : i < m) : arm m z c i = z i := by simp [arm, hi]

/-- **Sphere side (`n < 6`): the form of `T_{2,3,n}` is positive definite.** -/
theorem star_posDef {n : ℕ} (hn : 0 < n) (h6 : n < 6) (a b d : ℕ → ℝ) (c : ℝ) :
    0 ≤ starForm 2 3 n a b d c ∧
      (starForm 2 3 n a b d c = 0 → c = 0 ∧ a 0 = 0 ∧ b 0 = 0 ∧ b 1 = 0 ∧ ∀ i < n - 1, d i = 0) := by
  have he := (LadderGap.excess_pos_iff hn).2 h6
  have hc : 0 < LadderGap.excess n / Real.pi := div_pos he Real.pi_pos
  have hA := pathSquares_nonneg (2 - 1) (arm (2 - 1) a c)
  have hB := pathSquares_nonneg (3 - 1) (arm (3 - 1) b c)
  have hD := pathSquares_nonneg (n - 1) (arm (n - 1) d c)
  rw [star_23n hn, starSquares]
  refine ⟨by positivity, fun h0 => ?_⟩
  have hc0 : c = 0 := by
    have : LadderGap.excess n / Real.pi * c ^ 2 = 0 := by nlinarith [sq_nonneg c]
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left hc.ne')
  subst hc0
  have eA : pathSquares (2 - 1) (arm (2 - 1) a 0) = 0 := by nlinarith [sq_nonneg (0 : ℝ)]
  have eB : pathSquares (3 - 1) (arm (3 - 1) b 0) = 0 := by nlinarith [sq_nonneg (0 : ℝ)]
  have eD : pathSquares (n - 1) (arm (n - 1) d 0) = 0 := by nlinarith [sq_nonneg (0 : ℝ)]
  have zA := path_zero eA (arm_end _ _ _)
  have zB := path_zero eB (arm_end _ _ _)
  have zD := path_zero eD (arm_end _ _ _)
  refine ⟨rfl, ?_, ?_, ?_, fun i hi => ?_⟩
  · have := zA 0 (by norm_num); rwa [arm_lt (by norm_num)] at this
  · have := zB 0 (by norm_num); rwa [arm_lt (by norm_num)] at this
  · have := zB 1 (by norm_num); rwa [arm_lt (by norm_num)] at this
  · have := zD i hi.le; rwa [arm_lt hi] at this

/-- **Flat (`n = 6`): affine `E₈`.** The marks `3; 2, 4; 1, 2, 3, 4, 5; 6` are a null vector. -/
theorem star_affine_null : starForm 2 3 6 (marks 1 6) (marks 2 6) (marks 5 6) 6 = 0 := by
  rw [star_23n_marks (by norm_num), (LadderGap.excess_eq_zero_iff (by norm_num)).2 rfl]
  simp

/-- **Hyperbolic side (`n > 6`): exactly one negative direction.** The marks with `c = 1` have negative square, and
the form is positive definite on the hyperplane `c = 0`: the signature is `(n + 2, 1)`. -/
theorem star_lorentzian {n : ℕ} (hn : 6 < n) :
    starForm 2 3 n (marks 1 1) (marks 2 1) (marks (n - 1) 1) 1 < 0 ∧
      ∀ a b d : ℕ → ℝ, 0 ≤ starForm 2 3 n a b d 0 ∧
        (starForm 2 3 n a b d 0 = 0 → a 0 = 0 ∧ b 0 = 0 ∧ b 1 = 0 ∧ ∀ i < n - 1, d i = 0) := by
  have hn0 : 0 < n := by omega
  refine ⟨?_, fun a b d => ?_⟩
  · rw [star_23n_marks hn0, one_pow, mul_one]
    exact div_neg_of_neg_of_pos ((LadderGap.excess_neg_iff hn0).2 hn) Real.pi_pos
  · have hA := pathSquares_nonneg (2 - 1) (arm (2 - 1) a 0)
    have hB := pathSquares_nonneg (3 - 1) (arm (3 - 1) b 0)
    have hD := pathSquares_nonneg (n - 1) (arm (n - 1) d 0)
    rw [star_23n hn0, starSquares]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    refine ⟨by positivity, fun h0 => ?_⟩
    have eA : pathSquares (2 - 1) (arm (2 - 1) a 0) = 0 := by linarith
    have eB : pathSquares (3 - 1) (arm (3 - 1) b 0) = 0 := by linarith
    have eD : pathSquares (n - 1) (arm (n - 1) d 0) = 0 := by linarith
    have zA := path_zero eA (arm_end _ _ _)
    have zB := path_zero eB (arm_end _ _ _)
    have zD := path_zero eD (arm_end _ _ _)
    refine ⟨?_, ?_, ?_, fun i hi => ?_⟩
    · have := zA 0 (by norm_num); rwa [arm_lt (by norm_num)] at this
    · have := zB 0 (by norm_num); rwa [arm_lt (by norm_num)] at this
    · have := zB 1 (by norm_num); rwa [arm_lt (by norm_num)] at this
    · have := zD i hi.le; rwa [arm_lt hi] at this

/-- **The triangle makes the dimension**: the star of `(2, 3, n)` has `n + 3` vertices. -/
theorem star_dimension {n : ℕ} (hn : 0 < n) : (2 - 1) + (3 - 1) + (n - 1) + 1 = n + 3 := by omega

/-! ## The `(2, 3, 7)` rung is the Hodge model

Tom, 2026-11-18: "Yes, join it". -/

section Hodge

open RH.WeilCS (HodgeHyp)
open RH.E8Hodge

/-- The form of the star of `(2, 3, 7)` on ten coordinates: `v 0` the arm of one vertex; `v 1, v 2` the arm of two,
free end first; `v 3, …, v 8` the arm of six, free end first; `v 9` the centre. -/
def e10Form (v : Fin 10 → ℝ) : ℝ :=
  starForm 2 3 7 (fun _ => v 0) (fun i => if i = 0 then v 1 else v 2)
    (fun i => if i = 0 then v 3 else if i = 1 then v 4 else if i = 2 then v 5 else if i = 3 then v 6
      else if i = 4 then v 7 else v 8) (v 9)

/-- **The change of variables from rh-lean's Hodge model `U ⊕ E₈` to the star of `(2, 3, 7)`**: the `E₈` coordinates
on the `(2, 3, 5)` sub-star (as in `e8_star`), and `u₀ δ + u₁ (α + δ)` on `U`, with `δ = (3; 2, 4; 0, 1, 2, 3, 4, 5; 6)`
the marks of the flat `(2, 3, 6)` sub-star (`star_affine_null`) and `α` the free end of the arm of six. Integer
coefficients, over any commutative ring. -/
def toStar {R : Type*} [CommRing R] (u : Idx → R) : Fin 10 → R :=
  ![u (Sum.inr 1) + 3 * (u (Sum.inl 0) + u (Sum.inl 1)), u (Sum.inr 0) + 2 * (u (Sum.inl 0) + u (Sum.inl 1)),
    u (Sum.inr 2) + 4 * (u (Sum.inl 0) + u (Sum.inl 1)), u (Sum.inl 1), u (Sum.inl 0) + u (Sum.inl 1),
    u (Sum.inr 7) + 2 * (u (Sum.inl 0) + u (Sum.inl 1)), u (Sum.inr 6) + 3 * (u (Sum.inl 0) + u (Sum.inl 1)),
    u (Sum.inr 5) + 4 * (u (Sum.inl 0) + u (Sum.inl 1)), u (Sum.inr 4) + 5 * (u (Sum.inl 0) + u (Sum.inl 1)),
    u (Sum.inr 3) + 6 * (u (Sum.inl 0) + u (Sum.inl 1))]

/-- Its inverse, also with integer coefficients. -/
def fromStar {R : Type*} [CommRing R] (v : Fin 10 → R) : Idx → R :=
  Sum.elim ![v 4 - v 3, v 3]
    ![v 1 - 2 * v 4, v 0 - 3 * v 4, v 2 - 4 * v 4, v 9 - 6 * v 4, v 8 - 5 * v 4, v 7 - 4 * v 4, v 6 - 3 * v 4,
      v 5 - 2 * v 4]

/-- **The change of variables is invertible over every ring, `ℤ` included**: -/
theorem toStar_fromStar {R : Type*} [CommRing R] (v : Fin 10 → R) : toStar (fromStar v) = v := by
  funext i
  fin_cases i <;> simp [toStar, fromStar] <;> ring

theorem fromStar_toStar {R : Type*} [CommRing R] (u : Idx → R) : fromStar (toStar u) = u := by
  funext i
  rcases i with i | j
  · fin_cases i <;> simp [toStar, fromStar]
  · fin_cases j <;> simp [toStar, fromStar]

/-- It sends integer vectors to integer vectors, and so does its inverse: an isomorphism of lattices `ℤ¹⁰ ≅ ℤ¹⁰`. -/
theorem toStar_cast (u : Idx → ℤ) : toStar (fun i => (u i : ℝ)) = fun j => ((toStar u j : ℤ) : ℝ) := by
  funext j
  fin_cases j <;> simp [toStar]

theorem fromStar_cast (v : Fin 10 → ℤ) : fromStar (fun i => (v i : ℝ)) = fun j => ((fromStar v j : ℤ) : ℝ) := by
  funext j
  rcases j with i | j
  · fin_cases i <;> simp [fromStar]
  · fin_cases j <;> simp [fromStar]

/-- **The star of `(2, 3, 7)` is rh-lean's Hodge model, up to sign**: its form at `toStar u` is `−B(u, u)`, with
`B = U ⊕ E₈(−1)` the Néron–Severi form of `E8Hodge` (signature `(1, 9)`). So `E₁₀ = T_{2,3,7} ≅ U ⊕ E₈`. -/
theorem e10_hodge (u : Idx → ℝ) : e10Form (toStar u) = -latB u u := by
  rw [latB_self, e8_form_expand]
  simp [e10Form, starForm, pathForm, arm, sum_range_succ, toStar]
  ring

/-- The ample-type class `H = e + f` of the model is `2δ + α` on the star. -/
theorem toStar_ample : toStar Hcls = ![6, 4, 8, 1, 2, 4, 6, 8, 10, 12] := by
  funext i
  fin_cases i <;> simp [toStar, Hcls] <;> norm_num

/-- **The ample class is a vector of square `−2` of the star**: the model's `B(H, H) = 2` (`latB_H_H`), the one
negative direction of `star_lorentzian` at `n = 7`. -/
theorem e10_ample : e10Form (toStar Hcls) = -2 := by
  rw [e10_hodge, latB_H_H]

/-- On the `E₈` summand the star's form is the `E₈` Cartan form: Shioda's sections of height two are the roots of the
`(2, 3, 5)` sub-star (`E8Hodge.e8_height_two_card`, `E8Paths.rows_shioda_height`). -/
theorem e10_shioda (w : Fin 8 → ℝ) : e10Form (toStar (ι8 w)) = w ⬝ᵥ (C8 *ᵥ w) := by
  rw [e10_hodge, latB_ι8, neg_neg]

end Hodge

end YangMills.TriangleLattice

-- COPIED from .lake/ym_gap/YMGap/TimeDefectRoute.lean (`mu`, `mu_top` only).
namespace YangMills.TimeDefectRoute

open YangMills.TraceConcentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The normalised eigenvalue `μ_i = λ_i / λ_top`. -/
noncomputable def mu (S : Spectrum ι) (i : ι) : ℝ := S.lam i / S.lam S.top

omit [DecidableEq ι] in
lemma mu_top (S : Spectrum ι) : mu S S.top = 1 := div_self S.top_pos.ne'

end YangMills.TimeDefectRoute

-- COPIED from .lake/ym_gap/YMGap/HodgeIndex.lean (the form of a finite spectrum, `shiftForm` to `hasIndex_iff_gap`).
namespace YangMills.HodgeIndex

open YangMills.TraceConcentration YangMills.TimeDefectRoute

section spectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The form of `T − κ`** in the eigenbasis of a spectrum, normalised by the top eigenvalue. -/
def shiftForm (S : Spectrum ι) (κ : ℝ) (u v : ι → ℝ) : ℝ := ∑ i, (mu S i - κ) * (u i * v i)

/-- **The top state**, the class against which the index is taken. -/
def vac (S : Spectrum ι) : ι → ℝ := fun i => if i = S.top then 1 else 0

omit [DecidableEq ι] in
lemma mu_le_one (S : Spectrum ι) (i : ι) : mu S i ≤ 1 := (div_le_one S.top_pos).mpr (S.le_top i)

lemma shiftForm_vac (S : Spectrum ι) (κ : ℝ) (v : ι → ℝ) :
    shiftForm S κ (vac S) v = (1 - κ) * v S.top := by
  unfold shiftForm vac
  rw [Finset.sum_eq_single S.top]
  · simp [mu_top]
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma shiftForm_vac_vac (S : Spectrum ι) (κ : ℝ) : shiftForm S κ (vac S) (vac S) = 1 - κ := by
  rw [shiftForm_vac]
  simp [vac]

/-- The form split into the top state and the rest. -/
lemma shiftForm_split (S : Spectrum ι) (κ : ℝ) (u v : ι → ℝ) :
    shiftForm S κ u v = (1 - κ) * (u S.top * v S.top)
      - ∑ i ∈ Finset.univ.erase S.top, (κ - mu S i) * (u i * v i) := by
  unfold shiftForm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ S.top), mu_top]
  have e : ∑ i ∈ Finset.univ.erase S.top, (mu S i - κ) * (u i * v i)
      = -∑ i ∈ Finset.univ.erase S.top, (κ - mu S i) * (u i * v i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  ring

/-- Under the gap the form is nonpositive on the vectors with no component on the top state. -/
lemma shiftForm_nonpos (S : Spectrum ι) {κ : ℝ} (hgap : ∀ i, i ≠ S.top → mu S i ≤ κ) {v : ι → ℝ}
    (hv : v S.top = 0) : shiftForm S κ v v ≤ 0 := by
  have hN : 0 ≤ ∑ i ∈ Finset.univ.erase S.top, (κ - mu S i) * (v i * v i) :=
    Finset.sum_nonneg fun i hi =>
      mul_nonneg (sub_nonneg.mpr (hgap i (Finset.ne_of_mem_erase hi))) (mul_self_nonneg _)
  rw [shiftForm_split, hv, mul_zero, mul_zero, zero_sub]
  exact neg_nonpos.mpr hN

/-- **The Hodge index of the transfer form at `κ`**: `B(v, v) B(H, H) ≤ B(H, v)²` for every `v`, `H` the top
state. -/
def HasIndex (S : Spectrum ι) (κ : ℝ) : Prop :=
  ∀ v : ι → ℝ, shiftForm S κ v v * shiftForm S κ (vac S) (vac S) ≤ shiftForm S κ (vac S) v ^ 2

/-- **The Hodge index of the transfer form is the gap of the spectrum.** For `κ < 1`: the index inequality against
the top state holds for every vector exactly when every other eigenvalue is at most `κ` times the top one. -/
theorem hasIndex_iff_gap (S : Spectrum ι) {κ : ℝ} (hκ : κ < 1) :
    HasIndex S κ ↔ ∀ i, i ≠ S.top → mu S i ≤ κ := by
  have hp : 0 < 1 - κ := by linarith
  constructor
  · intro h i hi
    have h1 : shiftForm S κ (fun j => if j = i then (1 : ℝ) else 0) (fun j => if j = i then (1 : ℝ) else 0)
        = mu S i - κ := by
      unfold shiftForm
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hv := h (fun j => if j = i then (1 : ℝ) else 0)
    have hvt : vac S S.top = 1 := if_pos rfl
    simp only [shiftForm_vac, h1, if_neg (Ne.symm hi), hvt, mul_one] at hv
    have h3 : (mu S i - κ) * (1 - κ) ≤ 0 := by
      have h4 : ((1 - κ) * (0 : ℝ)) ^ 2 = 0 := by ring
      linarith
    by_contra hc
    have hc' : 0 < mu S i - κ := by linarith [not_le.mp hc]
    linarith [mul_pos hc' hp]
  · intro hgap v
    have hN : 0 ≤ ∑ i ∈ Finset.univ.erase S.top, (κ - mu S i) * (v i * v i) :=
      Finset.sum_nonneg fun i hi =>
        mul_nonneg (sub_nonneg.mpr (hgap i (Finset.ne_of_mem_erase hi))) (mul_self_nonneg _)
    rw [shiftForm_vac_vac, shiftForm_vac, shiftForm_split]
    nlinarith [mul_nonneg hN hp.le]

end spectrum

end YangMills.HodgeIndex

-- COPIED from .lake/ym_gap/YMGap/TriangleHodge.lean (the three parts in the namespace `YangMills.TriangleHodge`; the parts on gauge families are not copied).
namespace YangMills.TriangleHodge

open YangMills.TraceConcentration YangMills.TimeDefectRoute YangMills.HodgeIndex
open RH.WeilCS (HodgeHyp)
open RH.E8Hodge

section spectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The transfer form `B(u, v) = Σ (μᵢ − κ) uᵢ vᵢ` as a bilinear form. -/
def shiftBilin (S : Spectrum ι) (κ : ℝ) : LinearMap.BilinForm ℝ (ι → ℝ) :=
  Matrix.toBilin' (Matrix.diagonal fun i => mu S i - κ)

theorem shiftBilin_apply (S : Spectrum ι) (κ : ℝ) (u v : ι → ℝ) :
    shiftBilin S κ u v = shiftForm S κ u v := by
  rw [shiftBilin, Matrix.toBilin'_apply']
  simp only [dotProduct, shiftForm, Matrix.mulVec_diagonal]
  exact sum_congr rfl fun i _ => by ring

theorem shiftForm_symm (S : Spectrum ι) (κ : ℝ) (u v : ι → ℝ) : shiftForm S κ u v = shiftForm S κ v u := by
  simp only [shiftForm]
  exact sum_congr rfl fun i _ => by ring

/-- **The Hodge index of the transfer form is rh-lean's Hodge hypothesis**, with the top state as the class: no
vector orthogonal to the top state has positive square. The transfer form's index and the lattice's are one
predicate, the top state (the photon) in the place of the ample class. -/
theorem hasIndex_iff_hodgeHyp (S : Spectrum ι) {κ : ℝ} (hκ : κ < 1) :
    HasIndex S κ ↔ HodgeHyp (shiftBilin S κ) (vac S) := by
  have hH : shiftForm S κ (vac S) (vac S) = 1 - κ := shiftForm_vac_vac S κ
  have hpos : 0 < 1 - κ := by linarith
  constructor
  · intro h D hD
    rw [shiftBilin_apply] at hD ⊢
    have h1 := h D
    rw [hH, shiftForm_symm S κ (vac S) D, hD] at h1
    by_contra hc
    nlinarith
  · intro h v
    have hsym : ∀ x y, shiftBilin S κ x y = shiftBilin S κ y x := fun x y => by
      rw [shiftBilin_apply, shiftBilin_apply, shiftForm_symm]
    have hHp : 0 < shiftBilin S κ (vac S) (vac S) := by rw [shiftBilin_apply, hH]; exact hpos
    have h1 := hodge_inequality hsym hHp h v
    rw [shiftBilin_apply, shiftBilin_apply, shiftBilin_apply] at h1
    rw [shiftForm_symm S κ (vac S) v]
    exact h1

/-- **An isometry into a Hodge lattice with the photon on the ample class gives the index**: a linear map of the
transfer form into a form with the Hodge hypothesis, preserving the form and sending the top state to the class, gives
the Hodge index of the transfer form, hence its gap (`HodgeIndex.hasIndex_iff_gap`). -/
theorem hasIndex_of_isometry (S : Spectrum ι) {κ : ℝ} (hκ : κ < 1) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (H : V) (hB : HodgeHyp B H) (f : (ι → ℝ) →ₗ[ℝ] V)
    (hf : ∀ u v, B (f u) (f v) = shiftForm S κ u v) (hH : f (vac S) = H) : HasIndex S κ := by
  rw [hasIndex_iff_hodgeHyp S hκ]
  intro D hD
  rw [shiftBilin_apply, ← hf, hH] at hD
  rw [shiftBilin_apply, ← hf]
  exact hB (f D) hD

/-- **Over `ℝ` the isometry is the index, not more**: the index gives one (the transfer form into itself). -/
theorem hasIndex_iff_isometry (S : Spectrum ι) {κ : ℝ} (hκ : κ < 1) :
    HasIndex S κ ↔ ∃ (B : LinearMap.BilinForm ℝ (ι → ℝ)) (H : ι → ℝ) (f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)),
      HodgeHyp B H ∧ (∀ u v, B (f u) (f v) = shiftForm S κ u v) ∧ f (vac S) = H := by
  constructor
  · intro h
    exact ⟨shiftBilin S κ, vac S, LinearMap.id, (hasIndex_iff_hodgeHyp S hκ).1 h,
      fun u v => shiftBilin_apply S κ u v, rfl⟩
  · rintro ⟨B, H, f, hB, hf, hH⟩
    exact hasIndex_of_isometry S hκ B H hB f hf hH

end spectrum

/-- `TriangleLattice.fromStar` as a linear map over `ℝ`. -/
def fromStarL : (Fin 10 → ℝ) →ₗ[ℝ] (Idx → ℝ) where
  toFun := TriangleLattice.fromStar
  map_add' v w := by
    funext i
    rcases i with i | j
    · fin_cases i <;> simp [TriangleLattice.fromStar] <;> ring
    · fin_cases j <;> simp [TriangleLattice.fromStar] <;> ring
  map_smul' c v := by
    funext i
    rcases i with i | j
    · fin_cases i <;> simp [TriangleLattice.fromStar] <;> ring
    · fin_cases j <;> simp [TriangleLattice.fromStar] <;> ring

/-- The form of the star of `(2, 3, 7)` as a bilinear form, carried from the Hodge model:
`−B(fromStar v, fromStar w)`. -/
def starBilin : LinearMap.BilinForm ℝ (Fin 10 → ℝ) := -(latB.compl₁₂ fromStarL fromStarL)

theorem starBilin_apply (v w : Fin 10 → ℝ) :
    starBilin v w = -latB (TriangleLattice.fromStar v) (TriangleLattice.fromStar w) := rfl

/-- On the diagonal it is the star's form `TriangleLattice.e10Form`. -/
theorem starBilin_self (v : Fin 10 → ℝ) : starBilin v v = TriangleLattice.e10Form v := by
  have h := TriangleLattice.e10_hodge (TriangleLattice.fromStar v)
  rw [TriangleLattice.toStar_fromStar] at h
  rw [starBilin_apply, h]

/-- **The `(2, 3, 7)` star has the Hodge index with the model's ample class**: minus its form (signature `(1, 9)`)
has no vector of positive square orthogonal to `toStar H` (`E8Hodge.lattice_hodgeHyp`, carried by `e10_hodge`). -/
theorem star7_hodgeHyp : HodgeHyp (-starBilin) (TriangleLattice.toStar Hcls) := by
  intro D hD
  have hD' : latB (TriangleLattice.fromStar D) Hcls = 0 := by
    have := hD
    simp only [LinearMap.neg_apply, starBilin_apply, neg_neg, TriangleLattice.fromStar_toStar] at this
    exact this
  have h := lattice_hodgeHyp_vendored (TriangleLattice.fromStar D) hD'
  simp only [LinearMap.neg_apply, starBilin_apply, neg_neg]
  exact h

/-- An isometry of the transfer form into minus the `(2, 3, 7)` star, the top state on the ample class, gives the
index. -/
theorem hasIndex_of_star7 {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Spectrum ι) {κ : ℝ} (hκ : κ < 1)
    (f : (ι → ℝ) →ₗ[ℝ] (Fin 10 → ℝ)) (hf : ∀ u v, -starBilin (f u) (f v) = shiftForm S κ u v)
    (hH : f (vac S) = TriangleLattice.toStar Hcls) : HasIndex S κ :=
  hasIndex_of_isometry S hκ (-starBilin) _ star7_hodgeHyp f (fun u v => by rw [LinearMap.neg_apply]; exact hf u v) hH

end YangMills.TriangleHodge

namespace YangMills.TriangleHodge

/-! ## The stars of `(2, 3, n)` for every `n`

Tom, 2026-11-18: "Yes, all n". -/

open YangMills.TraceConcentration YangMills.TimeDefectRoute YangMills.HodgeIndex
open RH.WeilCS (HodgeHyp)
open RH.E8Hodge YangMills.TriangleLattice

/-- A point of a star: the three arms (each read from its free end) and the centre. -/
abbrev Arms := (ℕ → ℝ) × (ℕ → ℝ) × (ℕ → ℝ) × ℝ

/-- The bilinear form of a path joined at its end to `z m`. -/
def pathBil (m : ℕ) (z w : ℕ → ℝ) : ℝ := ∑ i ∈ range m, (2 * z i * w i - z i * w (i + 1) - w i * z (i + 1))

/-- On the diagonal it is the path's form. -/
theorem pathBil_self (m : ℕ) (z : ℕ → ℝ) : pathBil m z z = pathForm m z := by
  simp only [pathBil, pathForm]
  exact sum_congr rfl fun i _ => by ring

theorem pathBil_symm (m : ℕ) (z w : ℕ → ℝ) : pathBil m z w = pathBil m w z := by
  simp only [pathBil]
  exact sum_congr rfl fun i _ => by ring

theorem pathBil_add_left (m : ℕ) (z z' w : ℕ → ℝ) : pathBil m (z + z') w = pathBil m z w + pathBil m z' w := by
  simp only [pathBil, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem pathBil_smul_left (m : ℕ) (t : ℝ) (z w : ℕ → ℝ) : pathBil m (t • z) w = t * pathBil m z w := by
  simp only [pathBil, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem arm_add (m : ℕ) (z z' : ℕ → ℝ) (c c' : ℝ) : arm m (z + z') (c + c') = arm m z c + arm m z' c' := by
  funext i
  simp only [arm, Pi.add_apply]
  split_ifs <;> rfl

theorem arm_smul (m : ℕ) (t : ℝ) (z : ℕ → ℝ) (c : ℝ) : arm m (t • z) (t * c) = t • arm m z c := by
  funext i
  simp only [arm, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> rfl

/-- The bilinear form of the star of `(2, 3, n)` on `Arms`: `2 c c'` and the three path forms, each arm ending at the
centre. -/
def starFun (n : ℕ) (x y : Arms) : ℝ :=
  2 * x.2.2.2 * y.2.2.2 + pathBil (2 - 1) (arm (2 - 1) x.1 x.2.2.2) (arm (2 - 1) y.1 y.2.2.2) +
    pathBil (3 - 1) (arm (3 - 1) x.2.1 x.2.2.2) (arm (3 - 1) y.2.1 y.2.2.2) +
    pathBil (n - 1) (arm (n - 1) x.2.2.1 x.2.2.2) (arm (n - 1) y.2.2.1 y.2.2.2)

theorem starFun_symm (n : ℕ) (x y : Arms) : starFun n x y = starFun n y x := by
  simp only [starFun, pathBil_symm (2 - 1) (arm _ x.1 _), pathBil_symm (3 - 1) (arm _ x.2.1 _),
    pathBil_symm (n - 1) (arm _ x.2.2.1 _)]
  ring

theorem starFun_add_left (n : ℕ) (x x' y : Arms) : starFun n (x + x') y = starFun n x y + starFun n x' y := by
  simp only [starFun, Prod.fst_add, Prod.snd_add, arm_add, pathBil_add_left]
  ring

theorem starFun_smul_left (n : ℕ) (t : ℝ) (x y : Arms) : starFun n (t • x) y = t * starFun n x y := by
  simp only [starFun, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, arm_smul, pathBil_smul_left]
  ring

theorem starFun_add_right (n : ℕ) (x y y' : Arms) : starFun n x (y + y') = starFun n x y + starFun n x y' := by
  rw [starFun_symm, starFun_add_left, starFun_symm n y, starFun_symm n y']

theorem starFun_smul_right (n : ℕ) (t : ℝ) (x y : Arms) : starFun n x (t • y) = t * starFun n x y := by
  rw [starFun_symm, starFun_smul_left, starFun_symm n y]

/-- **The bilinear form of the star of `(2, 3, n)`, for every `n`.** -/
def starBilN (n : ℕ) : LinearMap.BilinForm ℝ Arms :=
  LinearMap.mk₂ ℝ (starFun n) (starFun_add_left n) (fun t x y => by rw [starFun_smul_left, smul_eq_mul])
    (starFun_add_right n) (fun t x y => by rw [starFun_smul_right, smul_eq_mul])

theorem starBilN_apply (n : ℕ) (x y : Arms) : starBilN n x y = starFun n x y := rfl

/-- On the diagonal it is the star's form `TriangleLattice.starForm`. -/
theorem starBilN_self (n : ℕ) (x : Arms) : starBilN n x x = starForm 2 3 n x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  rw [starBilN_apply, starFun, starForm, pathBil_self, pathBil_self, pathBil_self]
  ring

theorem starBilN_symm (n : ℕ) (x y : Arms) : starBilN n x y = starBilN n y x := starFun_symm n x y

/-- With the centre at zero the star's form is the squares: nonnegative, for every `n`. -/
theorem starBilN_nonneg_of_centre {n : ℕ} (hn : 0 < n) (x : Arms) (hx : x.2.2.2 = 0) : 0 ≤ starBilN n x x := by
  rw [starBilN_self, star_23n hn, hx]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, starSquares]
  have := pathSquares_nonneg (2 - 1) (arm (2 - 1) x.1 0)
  have := pathSquares_nonneg (3 - 1) (arm (3 - 1) x.2.1 0)
  have := pathSquares_nonneg (n - 1) (arm (n - 1) x.2.2.1 0)
  positivity

/-- **One negative direction gives the Hodge hypothesis.** A symmetric form nonnegative on the kernel of a linear
functional `γ`, and negative on `H`: minus it has the Hodge hypothesis with `H`. -/
theorem hodgeHyp_of_oneNeg {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)
    (hsym : ∀ x y, B x y = B y x) (γ : V →ₗ[ℝ] ℝ) (hker : ∀ P, γ P = 0 → 0 ≤ B P P) (H : V) (hH : B H H < 0) :
    HodgeHyp (-B) H := by
  have hγH : γ H ≠ 0 := fun h0 => absurd (hker H h0) (not_le.mpr hH)
  intro D hD
  simp only [LinearMap.neg_apply, neg_eq_zero] at hD
  simp only [LinearMap.neg_apply, neg_nonpos]
  set t := γ D / γ H with ht
  set P := D - t • H with hP
  have hγP : γ P = 0 := by
    rw [hP, map_sub, map_smul, smul_eq_mul, ht, div_mul_cancel₀ _ hγH, sub_self]
  have hPP := hker P hγP
  have hPH : B P H = -(t * B H H) := by
    rw [hP, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hD]
    ring
  have hDdec : D = P + t • H := by rw [hP]; abel
  have expand : B D D = B P P + 2 * t * B P H + t ^ 2 * B H H := by
    rw [hDdec]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hsym H P]
    ring
  rw [expand, hPH]
  nlinarith [sq_nonneg t]

/-- The centre of a point of a star, as a linear functional. -/
def centreL : Arms →ₗ[ℝ] ℝ where
  toFun x := x.2.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Every class of negative square of a hyperbolic star is an ample class**: for `n > 6`, minus the star's form has
the Hodge hypothesis with any `H` of negative square. -/
theorem starN_hodgeHyp {n : ℕ} (hn : 6 < n) (H : Arms) (hH : starBilN n H H < 0) : HodgeHyp (-starBilN n) H :=
  hodgeHyp_of_oneNeg (starBilN n) (starBilN_symm n) centreL
    (fun P hP => starBilN_nonneg_of_centre (by omega) P hP) H hH

/-- The marks with centre `1`. -/
def marksN (n : ℕ) : Arms := (marks 1 1, marks 2 1, marks (n - 1) 1, 1)

theorem starBilN_marks {n : ℕ} (hn : 0 < n) : starBilN n (marksN n) (marksN n) = LadderGap.excess n / Real.pi := by
  rw [starBilN_self]
  have h := star_23n_marks hn 1
  rw [one_pow, mul_one] at h
  exact h

/-- **A star has a class of negative square exactly when its triangle is hyperbolic.** -/
theorem starN_neg_iff {n : ℕ} (hn : 0 < n) : (∃ H : Arms, starBilN n H H < 0) ↔ 6 < n := by
  constructor
  · rintro ⟨H, hH⟩
    by_contra h6
    have he : 0 ≤ LadderGap.excess n := by
      rcases Nat.lt_or_ge n 6 with h | h
      · exact ((LadderGap.excess_pos_iff hn).2 h).le
      · exact ((LadderGap.excess_eq_zero_iff hn).2 (by omega)).ge
    have hc : 0 ≤ LadderGap.excess n / Real.pi := div_nonneg he Real.pi_pos.le
    rw [starBilN_self, star_23n hn, starSquares] at hH
    have := pathSquares_nonneg (2 - 1) (arm (2 - 1) H.1 H.2.2.2)
    have := pathSquares_nonneg (3 - 1) (arm (3 - 1) H.2.1 H.2.2.2)
    have := pathSquares_nonneg (n - 1) (arm (n - 1) H.2.2.1 H.2.2.2)
    nlinarith [sq_nonneg H.2.2.2, mul_nonneg hc (sq_nonneg H.2.2.2)]
  · intro h
    refine ⟨marksN n, ?_⟩
    rw [starBilN_marks hn]
    exact div_neg_of_neg_of_pos ((LadderGap.excess_neg_iff hn).2 h) Real.pi_pos

/-- **The transfer form maps into a hyperbolic star with the photon on a class of negative square: the index.** -/
theorem hasIndex_of_starN {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Spectrum ι) {κ : ℝ} (hκ : κ < 1)
    {n : ℕ} (hn : 6 < n) (f : (ι → ℝ) →ₗ[ℝ] Arms) (H : Arms) (hH : starBilN n H H < 0)
    (hf : ∀ u v, -starBilN n (f u) (f v) = shiftForm S κ u v) (hv : f (vac S) = H) : HasIndex S κ :=
  hasIndex_of_isometry S hκ (-starBilN n) H (starN_hodgeHyp hn H hH) f
    (fun u v => by rw [LinearMap.neg_apply]; exact hf u v) hv

end YangMills.TriangleHodge

namespace YangMills.TriangleHodge

/-! ## The converse: the index gives an isometry into a large star

Tom, 2026-11-18: "Yes, prove it". -/

open YangMills.TraceConcentration YangMills.TimeDefectRoute YangMills.HodgeIndex
open RH.WeilCS (HodgeHyp)
open RH.E8Hodge YangMills.TriangleLattice

/-- The unit vector at the vertex `v` of the long arm (counted from its free end). -/
def eArm (v : ℕ) : Arms := (0, 0, fun k => if k = v then 1 else 0, 0)

theorem pathBil_zero_right (m : ℕ) (z : ℕ → ℝ) : pathBil m z 0 = 0 := by simp [pathBil]

theorem arm_zero (m : ℕ) : arm m (0 : ℕ → ℝ) 0 = 0 := by
  funext i
  simp [arm]

theorem arm_single {m v : ℕ} (hv : v < m) :
    arm m (fun k => if k = v then (1 : ℝ) else 0) 0 = fun k => if k = v then 1 else 0 := by
  funext i
  simp only [arm]
  split_ifs with h1 h2 <;> first | rfl | omega

theorem sum_single_left (M v : ℕ) (hv : v < M) (g : ℕ → ℝ) :
    ∑ i ∈ range M, (if i = v then (1 : ℝ) else 0) * g i = g v := by
  simp [ite_mul, Finset.sum_ite_eq', mem_range, hv]

theorem sum_single_succ (M v : ℕ) (hv : v < M) (g : ℕ → ℝ) :
    ∑ i ∈ range M, g i * (if i + 1 = v then (1 : ℝ) else 0) = if v = 0 then 0 else g (v - 1) := by
  rcases v with _ | w
  · simp
  · have hw : w < M := by omega
    simp [mul_ite, Finset.sum_ite_eq', mem_range, hw]

/-- The arm vertices pair as the Cartan matrix of a path. -/
theorem starBilN_eArm {m v w : ℕ} (hv : v < m - 1) (hw : w < m - 1) :
    starBilN m (eArm v) (eArm w) =
      2 * (if v = w then 1 else 0) - (if v + 1 = w then 1 else 0) - (if w + 1 = v then 1 else 0) := by
  rw [starBilN_apply, starFun]
  simp only [eArm, arm_zero, pathBil_zero_right, arm_single hv, arm_single hw, mul_zero, zero_add, add_zero]
  simp only [pathBil, Finset.sum_sub_distrib]
  have e1 : ∑ i ∈ range (m - 1), 2 * (if i = v then (1 : ℝ) else 0) * (if i = w then 1 else 0) =
      2 * (if v = w then 1 else 0) := by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [sum_single_left _ _ hv]
  have e2 : ∑ i ∈ range (m - 1), (if i = v then (1 : ℝ) else 0) * (if i + 1 = w then 1 else 0) =
      if v + 1 = w then 1 else 0 := by
    rw [sum_single_left _ _ hv]
  have e3 : ∑ i ∈ range (m - 1), (if i = w then (1 : ℝ) else 0) * (if i + 1 = v then 1 else 0) =
      if w + 1 = v then 1 else 0 := by
    rw [sum_single_left _ _ hw]
  rw [e1, e2, e3]

/-- The marks of the long arm with centre `1`: `(i + 1)/m` at the vertex `i`, the centre included. -/
theorem armMarks_val {m : ℕ} (hm : 0 < m) {i : ℕ} (hi : i ≤ m - 1) :
    arm (m - 1) (marks (m - 1) 1) 1 i = (i + 1 : ℝ) / m := by
  have hc : ((m - 1 : ℕ) : ℝ) + 1 = m := by rw [Nat.cast_sub hm]; simp
  have hm' : (m : ℝ) ≠ 0 := by positivity
  simp only [arm, marks]
  split_ifs with h
  · rw [hc, mul_one]
  · have : i = m - 1 := by omega
    subst this
    rw [Nat.cast_sub hm]
    field_simp
    ring

/-- **The marks are harmonic along the long arm**: they pair to zero with every vertex of it. -/
theorem starBilN_marks_eArm {m v : ℕ} (hm : 0 < m) (hv : v < m - 1) : starBilN m (marksN m) (eArm v) = 0 := by
  rw [starBilN_apply, starFun]
  simp only [eArm, marksN, arm_zero, pathBil_zero_right, arm_single hv, mul_zero, zero_add, add_zero]
  simp only [pathBil, Finset.sum_sub_distrib]
  have e1 : ∑ i ∈ range (m - 1), 2 * arm (m - 1) (marks (m - 1) 1) 1 i * (if i = v then (1 : ℝ) else 0) =
      2 * arm (m - 1) (marks (m - 1) 1) 1 v := by
    have := sum_single_left (m - 1) v hv (fun i => 2 * arm (m - 1) (marks (m - 1) 1) 1 i)
    rw [← this]
    exact sum_congr rfl fun i _ => by ring
  have e2 := sum_single_succ (m - 1) v hv (fun i => arm (m - 1) (marks (m - 1) 1) 1 i)
  have e3 : ∑ i ∈ range (m - 1), (if i = v then (1 : ℝ) else 0) * arm (m - 1) (marks (m - 1) 1) 1 (i + 1) =
      arm (m - 1) (marks (m - 1) 1) 1 (v + 1) := sum_single_left (m - 1) v hv _
  rw [e1, e2, e3, armMarks_val hm (by omega : v ≤ m - 1), armMarks_val hm (by omega : v + 1 ≤ m - 1)]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  split_ifs with h0
  · subst h0; field_simp; ring
  · rw [armMarks_val hm (by omega : v - 1 ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ v)]
    field_simp
    push_cast
    ring

section converse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mu_top (S : Spectrum ι) : mu S S.top = 1 := div_self S.top_pos.ne'

/-- **The converse: the index gives an isometry into a large star.** The top state goes to a multiple of the marks, the
other states to multiples of the vertices `0, 2, 4, …` of the long arm of the star of `(2, 3, 2N + 7)`, `N` the number of
states: the marks pair to zero with the arm, the even vertices with each other. -/
theorem starIsometry_of_hasIndex (S : Spectrum ι) {κ : ℝ} (hκ : κ < 1) (h : HasIndex S κ) :
    ∃ (m : ℕ) (H : Arms) (f : (ι → ℝ) →ₗ[ℝ] Arms), 6 < m ∧ starBilN m H H < 0 ∧
      (∀ u v, -starBilN m (f u) (f v) = shiftForm S κ u v) ∧ f (vac S) = H := by
  have hgap := (hasIndex_iff_gap S hκ).1 h
  let e := Fintype.equivFin ι
  let m := 2 * Fintype.card ι + 7
  have hm6 : 6 < m := by omega
  have hm0 : 0 < m := by omega
  let vI : ι → ℕ := fun i => 2 * (e i).val
  have hvI : ∀ i, vI i < m - 1 := fun i => by
    have := (e i).isLt
    simp only [vI, m]
    omega
  have hinj : ∀ i j, vI i = vI j → i = j := fun i j hij =>
    e.injective (Fin.ext (by simp only [vI] at hij; omega))
  have hadj : ∀ i j, vI i + 1 ≠ vI j := fun i j hij => by simp only [vI] at hij; omega
  have hexneg : LadderGap.excess m / Real.pi < 0 :=
    div_neg_of_neg_of_pos ((LadderGap.excess_neg_iff hm0).2 hm6) Real.pi_pos
  let t := Real.sqrt ((1 - κ) / (-(LadderGap.excess m / Real.pi)))
  have ht2 : t * t = (1 - κ) / (-(LadderGap.excess m / Real.pi)) :=
    Real.mul_self_sqrt (div_nonneg (by linarith) (by linarith))
  let s : ι → ℝ := fun i => Real.sqrt ((κ - mu S i) / 2)
  have hs2 : ∀ i, i ≠ S.top → s i * s i = (κ - mu S i) / 2 := fun i hi =>
    Real.mul_self_sqrt (div_nonneg (by linarith [hgap i hi]) (by norm_num))
  have hex0 : LadderGap.excess m / Real.pi ≠ 0 := hexneg.ne
  have htop : t * (t * (LadderGap.excess m / Real.pi)) = κ - 1 := by
    rw [← mul_assoc, ht2, div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.mpr hex0)]
    ring
  let w : ι → Arms := fun i => if i = S.top then t • marksN m else s i • eArm (vI i)
  have hw : ∀ i j, starBilN m (w i) (w j) = if i = j then κ - mu S i else 0 := by
    intro i j
    by_cases hi : i = S.top <;> by_cases hj : j = S.top
    · subst hi
      subst hj
      simp only [w, if_true, map_smul, LinearMap.smul_apply, smul_eq_mul, starBilN_marks hm0, mu_top]
      exact htop
    · subst hi
      have hne : (S.top = j) = False := by simp [Ne.symm hj]
      simp only [w, if_true, if_neg hj, map_smul, LinearMap.smul_apply, smul_eq_mul,
        starBilN_marks_eArm hm0 (hvI j), mul_zero, hne, if_false]
    · subst hj
      have hne : (i = S.top) = False := by simp [hi]
      simp only [w, if_neg hi, if_true, map_smul, LinearMap.smul_apply, smul_eq_mul, hne, if_false]
      rw [starBilN_symm, starBilN_marks_eArm hm0 (hvI i), mul_zero, mul_zero]
    · simp only [w, if_neg hi, if_neg hj, map_smul, LinearMap.smul_apply, smul_eq_mul,
        starBilN_eArm (hvI i) (hvI j), if_neg (hadj i j), if_neg (hadj j i)]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, ← mul_assoc, hs2 i hi]
        ring
      · rw [if_neg (fun h => hij (hinj i j h)), if_neg hij]
        ring
  let f : (ι → ℝ) →ₗ[ℝ] Arms :=
    { toFun := fun u => ∑ i, u i • w i
      map_add' := fun u u' => by simp only [Pi.add_apply, add_smul, sum_add_distrib]
      map_smul' := fun c u => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  refine ⟨m, t • marksN m, f, hm6, ?_, ?_, ?_⟩
  · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, starBilN_marks hm0]
    rw [htop]
    linarith
  · intro u v
    show -starBilN m (∑ i, u i • w i) (∑ j, v j • w j) = shiftForm S κ u v
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hw, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [shiftForm, ← Finset.sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  · show ∑ i, vac S i • w i = t • marksN m
    simp only [vac, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, w]

/-- **The star door is the index**: an isometry into a hyperbolic star, the top state on a class of negative square,
exists exactly when the transfer form has its Hodge index. -/
theorem hasIndex_iff_starIsometry (S : Spectrum ι) {κ : ℝ} (hκ : κ < 1) :
    HasIndex S κ ↔ ∃ (m : ℕ) (H : Arms) (f : (ι → ℝ) →ₗ[ℝ] Arms), 6 < m ∧ starBilN m H H < 0 ∧
      (∀ u v, -starBilN m (f u) (f v) = shiftForm S κ u v) ∧ f (vac S) = H :=
  ⟨starIsometry_of_hasIndex S hκ, fun ⟨_, H, f, hm, hH, hf, hv⟩ => hasIndex_of_starN S hκ hm f H hH hf hv⟩

end converse

end YangMills.TriangleHodge

/-! # Part II. The joins -/

namespace RH.PlaneJoins

section StarJoins

open Matrix RH.D16Rung RH.E8Hodge RH.AbsoluteShtuka
open RH.WeilCS (HodgeHyp)
open YangMills.TriangleLattice YangMills.TriangleHodge

/-! ## 1. The star, its integral Gram matrix, and `ℤ⁸ ⊕ U` -/

/-- The Gram matrix of the `(2, 3, 7)` star, in the order of `e10Form`: `0` the arm of one vertex; `1 – 2` the arm of
two; `3 – 4 – 5 – 6 – 7 – 8` the arm of six; `9` the centre. -/
def starG : Matrix (Fin 10) (Fin 10) ℤ :=
  !![2, 0, 0, 0, 0, 0, 0, 0, 0, -1; 0, 2, -1, 0, 0, 0, 0, 0, 0, 0; 0, -1, 2, 0, 0, 0, 0, 0, 0, -1;
    0, 0, 0, 2, -1, 0, 0, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0, 0, 0;
    0, 0, 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, 0, 0, -1, 2, -1, 0; 0, 0, 0, 0, 0, 0, 0, -1, 2, -1;
    -1, 0, -1, 0, 0, 0, 0, 0, -1, 2]

theorem starG_transpose : starGᵀ = starG := by decide +kernel

theorem starG_symm (i j : Fin 10) : starG i j = starG j i := congrFun (congrFun starG_transpose j) i

/-- The inverse of the Gram matrix. -/
def starGInv : Matrix (Fin 10) (Fin 10) ℤ :=
  !![-10, -7, -14, -3, -6, -9, -12, -15, -18, -21; -7, -4, -9, -2, -4, -6, -8, -10, -12, -14;
    -14, -9, -18, -4, -8, -12, -16, -20, -24, -28; -3, -2, -4, 0, -1, -2, -3, -4, -5, -6;
    -6, -4, -8, -1, -2, -4, -6, -8, -10, -12; -9, -6, -12, -2, -4, -6, -9, -12, -15, -18;
    -12, -8, -16, -3, -6, -9, -12, -16, -20, -24; -15, -10, -20, -4, -8, -12, -16, -20, -25, -30;
    -18, -12, -24, -5, -10, -15, -20, -25, -30, -36; -21, -14, -28, -6, -12, -18, -24, -30, -36, -42]

/-- **The lattice of the star is unimodular**: the Gram matrix is invertible over `ℤ`. -/
theorem starG_unimodular : starG * starGInv = 1 ∧ starGInv * starG = 1 := by decide +kernel

/-- **The sub-stars are the build's `E₈` and affine `E₈`**: without the vertices `3, 4` the Gram matrix is the record's
`cartanE8`; without `3` it is `RH.Connect.E8Arithmetic.e8Aff`, whose marks `e8Marks` are its null vector
(`star_affine_null`). -/
theorem starG_substars :
    starG.submatrix ![1, 0, 2, 9, 8, 7, 6, 5] ![1, 0, 2, 9, 8, 7, 6, 5] = RH.Connect.Octavians.cartanE8 ∧
      starG.submatrix ![9, 0, 2, 1, 8, 7, 6, 5, 4] ![9, 0, 2, 1, 8, 7, 6, 5, 4] = RH.Connect.E8Arithmetic.e8Aff ∧
      RH.Connect.E8Arithmetic.e8Aff *ᵥ RH.Connect.E8Arithmetic.e8Marks = 0 := by decide +kernel

/-- The star's bilinear form over `ℚ`. -/
def starQB (v w : Fin 10 → ℚ) : ℚ := v ⬝ᵥ (starG.map (Int.cast : ℤ → ℚ) *ᵥ w)

/-- `e10Form` is the form of that matrix. -/
theorem e10Form_gram (v : Fin 10 → ℝ) : e10Form v = v ⬝ᵥ (starG.map (Int.cast : ℤ → ℝ) *ᵥ v) := by
  simp [e10Form, starForm, pathForm, arm, Finset.sum_range_succ, dotProduct, mulVec, Fin.sum_univ_succ, starG]
  ring

/-- `toStar` on `ℚ⁸ ⊕ U`, with the sign of `b` flipped as in `toIdx`; an isomorphism of `ℚ¹⁰`. -/
def starMapQ : ((Fin 8 → ℚ) × ℚ × ℚ) ≃ₗ[ℚ] (Fin 10 → ℚ) where
  toFun X := toStar (Sum.elim ![X.2.1, -X.2.2] X.1)
  invFun v := (fun i => fromStar v (Sum.inr i), fromStar v (Sum.inl 0), -fromStar v (Sum.inl 1))
  map_add' X Y := by
    funext i
    fin_cases i <;> simp [toStar] <;> ring
  map_smul' r X := by
    funext i
    fin_cases i <;> simp [toStar] <;> ring
  left_inv X := by
    simp only [fromStar_toStar]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp
  right_inv v := by
    have h : (Sum.elim ![fromStar v (Sum.inl 0), - -fromStar v (Sum.inl 1)] fun i => fromStar v (Sum.inr i) : Idx → ℚ) =
        fromStar v := by
      funext i
      rcases i with i | i
      · fin_cases i <;> simp
      · rfl
    exact (congrArg toStar h).trans (toStar_fromStar v)

theorem starMapQ_apply (X : (Fin 8 → ℚ) × ℚ × ℚ) : starMapQ X = toStar (Sum.elim ![X.2.1, -X.2.2] X.1) := rfl

/-- Over `ℝ` it is `toStar` after `toIdx`. -/
theorem toStar_toIdx (X : (Fin 8 → ℚ) × ℚ × ℚ) : toStar (toIdx X) = fun i => ((starMapQ X i : ℚ) : ℝ) := by
  funext i
  fin_cases i <;> simp [starMapQ_apply, toStar, toIdx]

/-- **The star's bilinear form is `formU cartanQ` on `ℚ⁸ ⊕ U`.** -/
theorem starQB_starMapQ (X Y : (Fin 8 → ℚ) × ℚ × ℚ) : starQB (starMapQ X) (starMapQ Y) = formU cartanQ X Y := by
  obtain ⟨x, a, b⟩ := X
  obtain ⟨y, a', b'⟩ := Y
  rw [starQB, starMapQ_apply, starMapQ_apply, formU, cartanQ_apply]
  simp [toStar, dotProduct, mulVec, Fin.sum_univ_succ, starG, cartanM, RH.Connect.Octavians.cartanE8]
  ring

/-- **The star form is the pairing of the M-theory walls**, as bilinear forms. -/
theorem star_walls (X Y : (Fin 8 → ℚ) × ℚ × ℚ) :
    starQB (starMapQ X) (starMapQ Y) = RH.WallLattice.pair (wallMap X) (wallMap Y) := by
  rw [starQB_starMapQ, pair_wallMap]

/-- **The star form is minus `latB`**, as bilinear forms (`e10_hodge` is the diagonal). -/
theorem star_latB (X Y : (Fin 8 → ℚ) × ℚ × ℚ) :
    ((starQB (starMapQ X) (starMapQ Y) : ℚ) : ℝ) = -latB (toIdx X) (toIdx Y) := by
  rw [starQB_starMapQ, latB_toIdx, neg_neg]

/-- `e10Form` itself, on `toStar`: the wall's norm. -/
theorem e10Form_walls (X : (Fin 8 → ℚ) × ℚ × ℚ) :
    e10Form (toStar (toIdx X)) = ((RH.WallLattice.pair (wallMap X) (wallMap X) : ℚ) : ℝ) := by
  rw [e10_hodge, wall_latB]

/-- And `formU cartanQ`. -/
theorem e10Form_formU (X : (Fin 8 → ℚ) × ℚ × ℚ) :
    e10Form (toStar (toIdx X)) = ((formU cartanQ X X : ℚ) : ℝ) := by
  rw [e10Form_walls, pair_wallMap]

/-- The bilinear form `starBilin` of `TriangleHodge` is the same form. -/
theorem starBilin_formU (X Y : (Fin 8 → ℚ) × ℚ × ℚ) :
    starBilin (toStar (toIdx X)) (toStar (toIdx Y)) = ((formU cartanQ X Y : ℚ) : ℝ) := by
  rw [starBilin_apply, fromStar_toStar, fromStar_toStar, latB_toIdx, neg_neg]

/-- Ten coordinates as a point of `Arms`, in the order of `e10Form`. -/
def starArms (v : Fin 10 → ℝ) : Arms :=
  (fun _ => v 0, fun i => if i = 0 then v 1 else v 2,
    fun i => if i = 0 then v 3 else if i = 1 then v 4 else if i = 2 then v 5 else if i = 3 then v 6
      else if i = 4 then v 7 else v 8, v 9)

/-- **The member `n = 7` of the family `starBilN` is `starBilin`**: the two bilinear forms of `TriangleHodge` agree. -/
theorem starBilN_seven (v w : Fin 10 → ℝ) : starBilN 7 (starArms v) (starArms w) = starBilin v w := by
  rw [starBilin_apply, latB_apply, starBilN_apply]
  simp [starFun, starArms, pathBil, arm, Finset.sum_range_succ, fromStar, dotProduct, mulVec, Fin.sum_univ_succ, C8,
    CartanMatrix.E₈]
  ring

/-- The integral points of the star. -/
def starLat : AddSubgroup (Fin 10 → ℚ) := (RH.D16Rung.toQ 10).range

theorem starMapQ_int (c : Fin 8 → ℤ) (a b : ℤ) :
    starMapQ (RH.D16Rung.toQ 8 c, (a : ℚ), (b : ℚ)) = RH.D16Rung.toQ 10 (toStar (Sum.elim ![a, -b] c)) := by
  funext i
  fin_cases i <;> simp [starMapQ_apply, toStar, toQ_apply]

/-- **`ℤ⁸ ⊕ U` goes onto the lattice of the star.** -/
theorem map_starMapQ : (plusU intLat).map starMapQ.toLinearMap.toAddMonoidHom = starLat := by
  apply le_antisymm
  · rintro _ ⟨X, hX, rfl⟩
    obtain ⟨x, a', b'⟩ := X
    obtain ⟨⟨c, hc⟩, ⟨a, ha⟩, ⟨b, hb⟩⟩ := mem_plusU.1 hX
    dsimp only at hc ha hb
    subst hc ha hb
    exact ⟨_, (starMapQ_int c a b).symm⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨(RH.D16Rung.toQ 8 fun i => fromStar v (Sum.inr i), ((fromStar v (Sum.inl 0) : ℤ) : ℚ),
      ((-fromStar v (Sum.inl 1) : ℤ) : ℚ)), mem_plusU.2 ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩, ?_⟩
    refine (starMapQ_int _ _ _).trans (congrArg _ ?_)
    have h : (Sum.elim ![fromStar v (Sum.inl 0), - -fromStar v (Sum.inl 1)] fun i => fromStar v (Sum.inr i) : Idx → ℤ) =
        fromStar v := by
      funext i
      rcases i with i | i
      · fin_cases i <;> simp
      · rfl
    rw [h, toStar_fromStar]

/-! ## 2. The ten vertices as walls -/

/-- **Over-extension, for any form and any `θ` of norm 2**: `e − θ` and `−(e + f)` have norm 2 and pair to `−1`; the
first pairs with `x` of `V` to `−B(θ, x)`, the second to `0`. So two vertices are added to the diagram of `V`, in a
line. -/
theorem overext_gram {V : Type*} [AddCommGroup V] [Module ℚ V] (B : LinearMap.BilinForm ℚ V) {θ : V}
    (hθ : B θ θ = 2) :
    formU B (-θ, 1, 0) (-θ, 1, 0) = 2 ∧ formU B (0, -1, -1) (0, -1, -1) = 2 ∧
      formU B (-θ, 1, 0) (0, -1, -1) = -1 ∧ (∀ x, formU B (-θ, 1, 0) (x, 0, 0) = -B θ x) ∧
      ∀ x, formU B (0, -1, -1) (x, 0, 0) = 0 := by
  refine ⟨?_, ?_, ?_, fun x => ?_, fun x => ?_⟩ <;> simp [formU, hθ] <;> norm_num

/-- The highest root of `E₈` in the simple roots: the marks of the flat `(2, 3, 6)` sub-star (`star_affine_null`). -/
def highRoot : Fin 8 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2]

/-- The vertices of the star in `ℚ⁸ ⊕ U`. -/
def starVertex (i : Fin 10) : (Fin 8 → ℚ) × ℚ × ℚ := starMapQ.symm (Pi.single i 1)

/-- **The two new vertices are the over-extension of the highest root**: vertex `4` is `e − θ`, vertex `3` is
`−(e + f)`. -/
theorem starVertex_ext :
    starVertex 4 = (-RH.D16Rung.toQ 8 highRoot, 1, 0) ∧ starVertex 3 = (0, -1, -1) := by
  constructor <;> rw [starVertex, LinearEquiv.symm_apply_eq] <;> funext i <;> fin_cases i <;>
    simp [starMapQ_apply, toStar, highRoot, toQ_apply]

/-- The ten simple walls of the star. -/
def starWall (i : Fin 10) : Fin 10 → ℚ := wallMap (starVertex i)

/-- **The simple walls have the `(2, 3, 7)` star as their Gram matrix.** -/
theorem starWall_gram (i j : Fin 10) : RH.WallLattice.pair (starWall i) (starWall j) = starG i j := by
  rw [starWall, starWall, ← star_walls, starVertex, starVertex, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, starQB, Matrix.mulVec_single_one, single_one_dotProduct]
  rfl

/-- The star's coordinates to walls. -/
def starToWall : (Fin 10 → ℚ) →ₗ[ℚ] (Fin 10 → ℚ) := wallMap ∘ₗ starMapQ.symm.toLinearMap

theorem starToWall_starMapQ (X : (Fin 8 → ℚ) × ℚ × ℚ) : starToWall (starMapQ X) = wallMap X := by
  simp [starToWall]

theorem starToWall_single (i : Fin 10) : starToWall (Pi.single i 1) = starWall i := rfl

/-- It keeps the form. -/
theorem pair_starToWall (v w : Fin 10 → ℚ) : RH.WallLattice.pair (starToWall v) (starToWall w) = starQB v w := by
  obtain ⟨X, rfl⟩ := starMapQ.surjective v
  obtain ⟨Y, rfl⟩ := starMapQ.surjective w
  rw [starToWall_starMapQ, starToWall_starMapQ, star_walls]

/-- **The lattice of the `(2, 3, 7)` star is the lattice of M-theory walls**: the ten simple walls span it. -/
theorem map_starToWall : starLat.map starToWall.toAddMonoidHom = wallLat := by
  rw [← map_starMapQ, AddSubgroup.map_map, ← map_wallMap]
  congr 1
  ext X : 1
  exact starToWall_starMapQ X

/-! ## 3. Kneser steps keep the star -/

/-- **Every Kneser step of this `E₈` keeps `e10Form`** (`latB_nbrIso`). -/
theorem e10Form_nbrIso (K : KneserData cartanQ) (X : (Fin 8 → ℚ) × ℚ × ℚ) :
    e10Form (toStar (toIdx (nbrIso cartanQ K.p K.v K.y X))) = e10Form (toStar (toIdx X)) := by
  rw [e10_hodge, e10_hodge, latB_nbrIso]

/-- The step in the star's coordinates. -/
def starStep (K : KneserData cartanQ) : (Fin 10 → ℚ) →ₗ[ℚ] (Fin 10 → ℚ) :=
  starMapQ.toLinearMap ∘ₗ nbrIso cartanQ K.p K.v K.y ∘ₗ starMapQ.symm.toLinearMap

theorem starStep_starMapQ (K : KneserData cartanQ) (X : (Fin 8 → ℚ) × ℚ × ℚ) :
    starStep K (starMapQ X) = starMapQ (nbrIso cartanQ K.p K.v K.y X) := by
  simp [starStep]

/-- **The step is an isometry of the star's bilinear form.** -/
theorem starStep_isometry (K : KneserData cartanQ) (v w : Fin 10 → ℚ) :
    starQB (starStep K v) (starStep K w) = starQB v w := by
  obtain ⟨X, rfl⟩ := starMapQ.surjective v
  obtain ⟨Y, rfl⟩ := starMapQ.surjective w
  rw [starStep_starMapQ, starStep_starMapQ, starQB_starMapQ, starQB_starMapQ, (kneser_plane K).2.2.1]

/-- **Every Kneser step carries its neighbour plus the plane onto the lattice of the star.** -/
theorem kneser_star (K : KneserData cartanQ) (hL : K.L = intLat) :
    (plusU K.L').map (starStep K ∘ₗ starMapQ.toLinearMap).toAddMonoidHom = starLat := by
  have h := (kneser_plane K).1
  rw [hL] at h
  rw [← map_starMapQ, ← h, AddSubgroup.map_map]
  congr 1
  ext X : 1
  exact starStep_starMapQ K X

/-- The step of `kneser_walls` is the step of the star, read on the walls. -/
theorem kneser_walls_star (K : KneserData cartanQ) (X : (Fin 8 → ℚ) × ℚ × ℚ) :
    starToWall (starStep K (starMapQ X)) = wallMap (nbrIso cartanQ K.p K.v K.y X) := by
  rw [starStep_starMapQ, starToWall_starMapQ]

/-- **At every prime `p`**: the neighbour of `E8` of `RH.AbsoluteShtuka.e8Kneser`, in Cartan coordinates and with the
plane added, is carried onto the lattice of the `(2, 3, 7)` star. -/
theorem e8_star_step (p : ℕ) (hp : p.Prime) :
    (plusU ((e8Kneser p hp).L'.map (cartanCoords : (Fin 8 → ℚ) →+ (Fin 8 → ℚ)))).map
      (starStep (e8KneserC p hp) ∘ₗ starMapQ.toLinearMap).toAddMonoidHom = starLat := by
  have h := kneser_star (e8KneserC p hp) (e8KneserC_L p hp)
  rwa [e8KneserC_L'] at h

/-! ## 4. The Hodge index on the walls, and the transfer form -/

/-- **Every class of negative square of the `(2, 3, 7)` star is an ample class** (`star_lorentzian`,
`hodgeHyp_of_oneNeg`); `star7_hodgeHyp` is the class `toStar Hcls`. -/
theorem star7_hodge_any (H : Fin 10 → ℝ) (hH : starBilin H H < 0) : HodgeHyp (-starBilin) H := by
  refine hodgeHyp_of_oneNeg starBilin (fun x y => ?_) (LinearMap.proj 9) (fun P hP => ?_) H hH
  · rw [starBilin_apply, starBilin_apply, latB_symm]
  · have h9 : P 9 = 0 := hP
    rw [starBilin_self, e10Form, h9]
    exact ((star_lorentzian (n := 7) (by norm_num)).2 _ _ _).1

/-- **The Hodge index of the M-theory walls**: a wall vector orthogonal to one of negative norm has norm `≥ 0`. -/
theorem walls_hodge {H D : (Fin 8 → ℚ) × ℚ × ℚ} (hH : RH.WallLattice.pair (wallMap H) (wallMap H) < 0)
    (hD : RH.WallLattice.pair (wallMap D) (wallMap H) = 0) : 0 ≤ RH.WallLattice.pair (wallMap D) (wallMap D) := by
  rw [pair_wallMap] at hH hD ⊢
  have h := star7_hodge_any (toStar (toIdx H)) (by rw [starBilin_formU]; exact_mod_cast hH) (toStar (toIdx D))
    (by rw [LinearMap.neg_apply, LinearMap.neg_apply, starBilin_formU, hD]; simp)
  rw [LinearMap.neg_apply, LinearMap.neg_apply, starBilin_formU, neg_nonpos] at h
  exact_mod_cast h

/-- **The ample class is a wall vector**: `H = e + f` of the Hodge model is `δ − dual`, of norm `−2`. -/
theorem ample_wall : toIdx (0, 1, -1) = Hcls ∧ wallMap (0, 1, -1) = dQ - uQ ∧
    RH.WallLattice.pair (dQ - uQ) (dQ - uQ) = -2 := by
  have h : wallMap (0, 1, -1) = dQ - uQ := by
    rw [wallMap_apply]
    simp [sub_eq_add_neg]
  refine ⟨?_, h, ?_⟩
  · funext i
    rcases i with i | i
    · fin_cases i <;> simp [toIdx, Hcls]
    · simp [toIdx, Hcls]
  · rw [← h, pair_wallMap]
    simp [formU]
    norm_num

/-- **A spherical or flat triangle has no class of negative square** (`FoldBlock.no_negative_of_flat` of ym_gap). -/
theorem star_flat_no_negative {m : ℕ} (hm : 0 < m) (h6 : m ≤ 6) : ¬∃ H : Arms, starBilN m H H < 0 :=
  fun h => absurd ((starN_neg_iff hm).1 h) (not_lt.2 h6)

open YangMills.TraceConcentration YangMills.TimeDefectRoute YangMills.HodgeIndex in
/-- **An isometry of a transfer form into minus the `(2, 3, 7)` star gives the gap.** The hypothesis of `hasIndex_of_star7`
that the top state goes to the ample class is not needed: its image has square `−(1 − κ) < 0`. -/
theorem gap_of_star7 {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Spectrum ι) {κ : ℝ} (hκ : κ < 1)
    (f : (ι → ℝ) →ₗ[ℝ] (Fin 10 → ℝ)) (hf : ∀ u v, -starBilin (f u) (f v) = shiftForm S κ u v) :
    ∀ i, i ≠ S.top → mu S i ≤ κ := by
  refine (hasIndex_iff_gap S hκ).1 (hasIndex_of_isometry S hκ (-starBilin) (f (vac S)) (star7_hodge_any _ ?_) f
    (fun u v => by rw [LinearMap.neg_apply]; exact hf u v) rfl)
  have h := hf (vac S) (vac S)
  rw [shiftForm_vac_vac] at h
  linarith

/-! ## 5. The weight at the centre is the area of the triangle group -/

/-- **For every triangle `(p, q, r)`** the weight left on the centre of the star is minus the area of the orbifold
`(p, q, r)` (`RH.TriangleFamily.groupArea`) over `2π`. -/
theorem starForm_groupArea {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (a b d : ℕ → ℝ) (c : ℝ) :
    starForm p q r a b d c =
      starSquares p q r a b d c - RH.TriangleFamily.groupArea p q r / (2 * Real.pi) * c ^ 2 := by
  rw [starForm_eq hp hq hr, RH.TriangleFamily.groupArea, RH.TriangleFamily.invOrd_coe_vendored,
    RH.TriangleFamily.invOrd_coe_vendored, RH.TriangleFamily.invOrd_coe_vendored]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- `LadderGap.excess` is minus half of the orbifold's area. -/
theorem excess_groupArea (n : ℕ) : LadderGap.excess n = -(RH.TriangleFamily.groupArea 2 3 n / 2) := by
  rw [LadderGap.excess, RH.TriangleFamily.groupArea, RH.TriangleFamily.invOrd_ofNat_vendored 2,
    RH.TriangleFamily.invOrd_ofNat_vendored 3, RH.TriangleFamily.invOrd_coe_vendored]
  push_cast
  ring

/-- **Klein's 168 on the star.** `YangMills.TriangleLattice.code_klein` with the two counts of 168 that are in the
build in place of `E8Names.codeLabellings`: the order of `PSL(2, 7)` and the number of automorphisms of the Fano plane are
both `2(g − 1)` over minus the weight of the `(2, 3, 7)` star, at genus `g = 3`. -/
theorem klein_star :
    (Nat.card (RH.RHCurves.PSL2 7) : ℝ) = 2 * (3 - 1) / (-(LadderGap.excess 7 / Real.pi)) ∧
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin 7) => ∀ l ∈ RH.Connect.Octavians.lineSets,
        l.map σ.toEmbedding ∈ RH.Connect.Octavians.lineSets)).card : ℝ) =
          2 * (3 - 1) / (-(LadderGap.excess 7 / Real.pi)) := by
  have h : (168 : ℝ) = 2 * (3 - 1) / (-(LadderGap.excess 7 / Real.pi)) := by
    rw [LadderGap.excess]
    have := Real.pi_ne_zero
    field_simp
    norm_num
  rw [RH.RHCurves.card_PSL2_7_vendored, RH.Connect.Octavians.fano_aut_card_vendored]
  exact ⟨by exact_mod_cast h, by exact_mod_cast h⟩

/-! ## 6. The Coxeter element of the star: Lehmer's polynomial on the walls -/

open Polynomial in
/-- Lehmer's polynomial. -/
def lehmerPoly : ℤ[X] := X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1

/-- The reflection in the vertex `i` of the star, on coordinates: `v ↦ v − (G v)ᵢ eᵢ`. -/
def starRefl (i : Fin 10) : Matrix (Fin 10) (Fin 10) ℤ := 1 - Matrix.of fun a b => if a = i then starG i b else 0

/-- The Coxeter element: the product of the ten reflections. -/
def coxStar : Matrix (Fin 10) (Fin 10) ℤ := ((List.finRange 10).map starRefl).prod

/-- The Coxeter element keeps the star's form. -/
theorem coxStar_isometry : coxStarᵀ * starG * coxStar = starG := by decide +kernel

theorem coxStar_lehmer : coxStar ^ 10 + coxStar ^ 9 - coxStar ^ 7 - coxStar ^ 6 - coxStar ^ 5 - coxStar ^ 4 -
    coxStar ^ 3 + coxStar + 1 = 0 := by decide +kernel

/-- The vectors `Cᵏ e₀`, `k < 10`, as columns, and the inverse matrix: `e₀` is cyclic over `ℤ`. -/
def krylov : Matrix (Fin 10) (Fin 10) ℤ := Matrix.of fun a k => (coxStar ^ (k : ℕ)) a 0
def krylovInv : Matrix (Fin 10) (Fin 10) ℤ :=
  !![1, 0, 0, 1, 0, -1, 1, 0, -1, 0; 0, 0, 0, 1, 1, -1, 0, 1, -1, 0; 0, 0, 0, -1, 1, 1, -1, 0, 1, -1;
    0, 1, 0, -1, -1, 2, 0, -1, 1, -1; 0, 0, 1, 0, -1, 0, 1, 0, 0, -1; 0, 0, 0, 0, 0, 0, -1, 1, 1, -1;
    0, 1, 0, -1, 0, 1, -1, -1, 2, -1; 0, 0, 1, 0, -1, 1, 0, -1, 0, 0; 0, -1, 0, 1, 0, -1, 1, 0, -1, 1;
    0, 0, -1, 0, 1, -1, 0, 1, -1, 1]

theorem krylovInv_mul : krylovInv * krylov = 1 := by decide +kernel

open Polynomial in
theorem lehmerPoly_monic : lehmerPoly.Monic ∧ lehmerPoly.natDegree = 10 := by
  have h : lehmerPoly.natDegree = 10 := by unfold lehmerPoly; compute_degree!
  refine ⟨?_, h⟩
  rw [Monic, leadingCoeff, h]
  simp [lehmerPoly, coeff_X, coeff_one]

open Polynomial in
/-- **The characteristic polynomial of the Coxeter element of the `(2, 3, 7)` star is Lehmer's polynomial** (the
computation of the notebook `04_coxeter_fold_e8_h4_e10.sage`, in Lean). -/
theorem coxStar_charpoly : coxStar.charpoly = lehmerPoly := by
  obtain ⟨hm, hd⟩ := lehmerPoly_monic
  have hc : coxStar.charpoly.natDegree = 10 := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hcm := Matrix.charpoly_monic coxStar
  set D := coxStar.charpoly - lehmerPoly with hD
  have hdeg : D.degree < 10 := by
    have := degree_sub_lt_left (p := coxStar.charpoly) (q := lehmerPoly)
      (by rw [degree_eq_natDegree hcm.ne_zero, degree_eq_natDegree hm.ne_zero, hc, hd]) hcm.ne_zero
      (by rw [hcm.leadingCoeff, hm.leadingCoeff])
    rwa [degree_eq_natDegree hcm.ne_zero, hc] at this
  have h0 : aeval coxStar D = 0 := by
    rw [hD, map_sub, Matrix.aeval_self_charpoly, zero_sub, neg_eq_zero]
    simpa [lehmerPoly] using coxStar_lehmer
  have hsum : aeval coxStar D = ∑ i ∈ Finset.range 10, D.coeff i • coxStar ^ i := by
    by_cases hz : D = 0
    · simp [hz]
    · exact aeval_eq_sum_range' ((natDegree_lt_iff_degree_lt hz).2 hdeg) coxStar
  have hk : krylov *ᵥ (fun k : Fin 10 => D.coeff k) = 0 := by
    funext a
    have h := congrFun (congrFun (hsum.symm.trans h0) a) 0
    rw [Finset.sum_range (fun i => D.coeff i • coxStar ^ i), Matrix.sum_apply] at h
    rw [Pi.zero_apply, ← show (0 : Matrix (Fin 10) (Fin 10) ℤ) a 0 = 0 from rfl, ← h]
    simp only [Matrix.mulVec, dotProduct, krylov, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hz : (fun k : Fin 10 => D.coeff k) = 0 := by
    have h := congrArg (krylovInv *ᵥ ·) hk
    simpa [Matrix.mulVec_mulVec, krylovInv_mul] using h
  have : D = 0 := by
    ext k
    by_cases h : k < 10
    · exact congrFun hz ⟨k, h⟩
    · exact coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg (by exact_mod_cast not_lt.1 h))
  exact sub_eq_zero.1 this

open Polynomial in
/-- **It has a real eigenvalue between `1.17` and `1.18`** (Lehmer's number is `1.17628…`). -/
theorem coxStar_eigenvalue : ∃ t ∈ Set.Ioo (1.17 : ℝ) 1.18, (coxStar.charpoly.map (Int.castRingHom ℝ)).IsRoot t := by
  have hcont : ContinuousOn (fun t : ℝ => t ^ 10 + t ^ 9 - t ^ 7 - t ^ 6 - t ^ 5 - t ^ 4 - t ^ 3 + t + 1)
      (Set.Icc 1.17 1.18) := by fun_prop
  obtain ⟨t, ht, h0⟩ := intermediate_value_Ioo (by norm_num) hcont
    (show (0 : ℝ) ∈ Set.Ioo _ _ from ⟨by norm_num, by norm_num⟩)
  refine ⟨t, ht, ?_⟩
  rw [coxStar_charpoly, IsRoot.def]
  simpa [lehmerPoly] using h0

/-- **The Coxeter element of the hyperbolic star has infinite order.** (That of the `(2, 3, 5)` star has order 30:
`RH.Connect.E8Arithmetic.coxE8_orderOf_vendored`.) -/
theorem coxStar_infinite_order (n : ℕ) (hn : n ≠ 0) : coxStar ^ n ≠ 1 := by
  intro h1
  obtain ⟨t, ht, hroot⟩ := coxStar_eigenvalue
  set M : Matrix (Fin 10) (Fin 10) ℝ := (Int.castRingHom ℝ).mapMatrix coxStar with hM
  have hdet : (Matrix.scalar (Fin 10) t - M).det = 0 := by
    rw [← Matrix.eval_charpoly, hM, RingHom.mapMatrix_apply, Matrix.charpoly_map]
    exact hroot
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hMv : M *ᵥ v = t • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv0
    rw [← hv0]
    funext i
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
  have hpow : ∀ k : ℕ, M ^ k *ᵥ v = t ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hMv, smul_smul, pow_succ]
  have hn1 : M ^ n = 1 := by rw [hM, ← map_pow, h1, map_one]
  have h2 := hpow n
  rw [hn1, Matrix.one_mulVec] at h2
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have h3 := congrFun h2 i
  rw [Pi.smul_apply, smul_eq_mul] at h3
  have h4 : (1 : ℝ) < t ^ n := one_lt_pow₀ (by have := ht.1; norm_num at this; linarith) hn
  have h5 : t ^ n = 1 := mul_right_cancel₀ hi (by rw [← h3, one_mul])
  linarith

/-- One reflection of the star is the reflection of the walls in its simple wall. -/
theorem starRefl_walls (i : Fin 10) (v : Fin 10 → ℚ) :
    starToWall ((starRefl i).map (Int.cast : ℤ → ℚ) *ᵥ v) = reflW (starWall i) (starToWall v) := by
  have h : (starRefl i).map (Int.cast : ℤ → ℚ) *ᵥ v = v - starQB v (Pi.single i 1) • Pi.single i 1 := by
    have hs : starQB v (Pi.single i 1) = ∑ b, (starG i b : ℚ) * v b := by
      rw [starQB, Matrix.mulVec_single_one]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [Matrix.col_apply, starG_symm b i, mul_comm]
    funext a
    rw [hs]
    simp only [Matrix.mulVec, dotProduct, starRefl, Matrix.map_apply, Matrix.sub_apply, Matrix.of_apply, Int.cast_sub,
      sub_mul, Finset.sum_sub_distrib, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    · simp [Matrix.one_apply]
    · by_cases ha : a = i <;> simp [ha]
  rw [h, map_sub, map_smul, starToWall_single, reflW, ← starToWall_single, pair_starToWall]

/-- **The product of the reflections in the ten simple walls is the Coxeter element of the star**, so its characteristic
polynomial is Lehmer's (`coxStar_charpoly`). -/
theorem coxStar_walls (v : Fin 10 → ℚ) :
    starToWall (coxStar.map (Int.cast : ℤ → ℚ) *ᵥ v) =
      (List.finRange 10).foldr (fun i w => reflW (starWall i) w) (starToWall v) := by
  have key : ∀ l : List (Fin 10), starToWall (((l.map starRefl).prod).map (Int.cast : ℤ → ℚ) *ᵥ v) =
      l.foldr (fun i w => reflW (starWall i) w) (starToWall v) := by
    intro l
    induction l with
    | nil =>
      have h1 : (1 : Matrix (Fin 10) (Fin 10) ℤ).map (Int.cast : ℤ → ℚ) = 1 :=
        Matrix.map_one _ Int.cast_zero Int.cast_one
      simp [h1]
    | cons i l ih =>
      have hmul : (starRefl i * (l.map starRefl).prod).map (Int.cast : ℤ → ℚ) =
          (starRefl i).map (Int.cast : ℤ → ℚ) * ((l.map starRefl).prod).map (Int.cast : ℤ → ℚ) :=
        Matrix.map_mul (f := Int.castRingHom ℚ)
      rw [List.map_cons, List.prod_cons, hmul, ← Matrix.mulVec_mulVec, starRefl_walls, ih, List.foldr_cons]
  exact key _

/-! ## 7. Eight, nine and ten walls: the record's `coxE8`, a shear of the plane, and Lehmer

The eight walls of `E₈` in the star turn with order 30: on their coordinates the product of their reflections is the
record's `coxE8`, whose characteristic polynomial is the 30th cyclotomic polynomial. With the ninth wall (`e − θ`) thirty
turns are a shear of the plane, `shearE cartanQ` along a vector of norm 30: the first map of a Kneser step, and the map of
`balance_shear` on the M-theory walls. With the tenth wall the element is conjugate to `coxStar`: Lehmer's polynomial. -/

/-- The vertices of the `E₈` sub-star, in the order of `cartanE8` (`starG_substars`). -/
def e8Verts : List (Fin 10) := [1, 0, 2, 9, 8, 7, 6, 5]

/-- The product of the reflections in the eight walls of `E₈`. -/
def coxSub : Matrix (Fin 10) (Fin 10) ℤ := (e8Verts.map starRefl).prod

/-- **On the sub-star it is the record's Coxeter element `coxE8`** (`coxE8_charpoly_vendored`: the 30th cyclotomic
polynomial; `e8Exponents_eq_units_vendored`: the exponents `1, 7, 11, 13, 17, 19, 23, 29`). -/
theorem coxSub_coxE8 :
    coxSub.submatrix ![1, 0, 2, 9, 8, 7, 6, 5] ![1, 0, 2, 9, 8, 7, 6, 5] = RH.Connect.E8Arithmetic.coxE8 := by
  decide +kernel

theorem coxSub_pow_thirty : coxSub ^ 30 = 1 := by decide +kernel

/-- **Eight walls: order exactly 30**, on all ten coordinates of the star. -/
theorem coxSub_orderOf : orderOf coxSub = 30 := by
  refine orderOf_eq_of_pow_and_pow_div_prime (by norm_num) coxSub_pow_thirty ?_
  intro p hp hdvd
  have h30 : (30 : ℕ) = 2 * 3 * 5 := by norm_num
  have : p = 2 ∨ p = 3 ∨ p = 5 := by
    have hp' : p ∣ 2 * 3 * 5 := h30 ▸ hdvd
    rcases (Nat.Prime.dvd_mul hp).1 hp' with h | h
    · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
      · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h
      · right; left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h
    · right; right; exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h
  rcases this with rfl | rfl | rfl
  · show coxSub ^ 15 ≠ 1; decide +kernel
  · show coxSub ^ 10 ≠ 1; decide +kernel
  · show coxSub ^ 6 ≠ 1; decide +kernel

/-- The product of the reflections in the nine walls of the flat sub-star: those of `E₈`, then the vertex `4`, which is
`e − θ` (`starVertex_ext`). -/
def coxAff : Matrix (Fin 10) (Fin 10) ℤ := coxSub * starRefl 4

/-- Thirty turns of the nine walls, as a matrix. -/
def turn30 : Matrix (Fin 10) (Fin 10) ℤ :=
  !![10, 6, 6, 54, -3, -3, -3, -3, -3, -3; 6, 5, 4, 37, -2, -2, -2, -2, -2, -2; 12, 8, 9, 72, -4, -4, -4, -4, -4, -4;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0; 3, 2, 2, 15, 0, -1, -1, -1, -1, -1; 6, 4, 4, 31, -2, -1, -2, -2, -2, -2;
    9, 6, 6, 48, -3, -3, -2, -3, -3, -3; 12, 8, 8, 66, -4, -4, -4, -3, -4, -4; 15, 10, 10, 85, -5, -5, -5, -5, -4, -5;
    18, 12, 12, 105, -6, -6, -6, -6, -6, -5]

theorem coxAff_pow_thirty : coxAff ^ 30 = turn30 := by decide +kernel

/-- The vector of the shear, in the simple roots of `cartanE8`. -/
def turnVec : Fin 8 → ℤ := ![-7, -9, -12, -15, -10, -6, -3, -1]

/-- The Cartan form of `E₈` is symmetric. -/
theorem cartanQ_comm (x y : Fin 8 → ℚ) : cartanQ x y = cartanQ y x := by
  rw [cartanQ_apply, cartanQ_apply]
  simp [dotProduct, mulVec, Fin.sum_univ_succ, cartanM, RH.Connect.Octavians.cartanE8]
  ring

/-- **Its norm is the Coxeter number 30.** -/
theorem turnVec_norm : cartanQ (RH.D16Rung.toQ 8 turnVec) (RH.D16Rung.toQ 8 turnVec) = 30 := by
  rw [cartanQ_apply]
  simp [dotProduct, mulVec, Fin.sum_univ_succ, cartanM, RH.Connect.Octavians.cartanE8, turnVec, toQ_apply]
  norm_num

/-- The pairing with the vector of the shear. -/
theorem cartanQ_turnVec (x : Fin 8 → ℚ) :
    cartanQ x (RH.D16Rung.toQ 8 turnVec) = -(2 * x 0 + 3 * x 1 + 2 * x 2 - x 3 - x 4 - x 5 - x 6 - x 7) := by
  rw [cartanQ_apply]
  simp [dotProduct, mulVec, Fin.sum_univ_succ, cartanM, RH.Connect.Octavians.cartanE8, turnVec, toQ_apply]
  ring

set_option maxHeartbeats 1600000 in
/-- **Thirty turns of the nine walls are a shear of the plane**: in the coordinates `ℚ⁸ ⊕ U` of the star,
`(coxAff)³⁰` is `shearE cartanQ` along `turnVec`. -/
theorem turn30_shear (X : (Fin 8 → ℚ) × ℚ × ℚ) :
    turn30.map (Int.cast : ℤ → ℚ) *ᵥ starMapQ X = starMapQ (shearE cartanQ (RH.D16Rung.toQ 8 turnVec) X) := by
  obtain ⟨x, a, b⟩ := X
  rw [shearE_apply, cartanQ_turnVec, turnVec_norm, starMapQ_apply, starMapQ_apply]
  funext i
  fin_cases i <;>
    simp [turn30, toStar, dotProduct, mulVec, Fin.sum_univ_succ, turnVec, toQ_apply] <;> ring

/-- **Shears along `e` add**, for a symmetric form. -/
theorem shearE_add {V : Type*} [AddCommGroup V] [Module ℚ V] (B : LinearMap.BilinForm ℚ V)
    (hB : ∀ x y, B x y = B y x) (w w' : V) (X : V × ℚ × ℚ) :
    shearE B w (shearE B w' X) = shearE B (w + w') X := by
  obtain ⟨x, a, b⟩ := X
  simp only [shearE_apply]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show x + b • w' + b • w = x + b • (w + w')
    module
  · show a - B x w' - b * (B w' w' / 2) - B (x + b • w') w - b * (B w w / 2) =
      a - B x (w + w') - b * (B (w + w') (w + w') / 2)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [hB w' w]
    ring

theorem shearE_zero {V : Type*} [AddCommGroup V] [Module ℚ V] (B : LinearMap.BilinForm ℚ V) (X : V × ℚ × ℚ) :
    shearE B 0 X = X := by
  obtain ⟨x, a, b⟩ := X
  simp [shearE_apply]

/-- **`30 n` turns of the nine walls are the shear along `n` times the vector.** -/
theorem coxAff_turns (n : ℕ) (X : (Fin 8 → ℚ) × ℚ × ℚ) :
    (coxAff ^ (30 * n)).map (Int.cast : ℤ → ℚ) *ᵥ starMapQ X =
      starMapQ (shearE cartanQ ((n : ℚ) • RH.D16Rung.toQ 8 turnVec) X) := by
  induction n generalizing X with
  | zero =>
    have h1 : (1 : Matrix (Fin 10) (Fin 10) ℤ).map (Int.cast : ℤ → ℚ) = 1 :=
      Matrix.map_one _ Int.cast_zero Int.cast_one
    simp [h1, shearE_zero]
  | succ n ih =>
    have hmul : (coxAff ^ 30 * coxAff ^ (30 * n)).map (Int.cast : ℤ → ℚ) =
        (coxAff ^ 30).map (Int.cast : ℤ → ℚ) * (coxAff ^ (30 * n)).map (Int.cast : ℤ → ℚ) :=
      Matrix.map_mul (f := Int.castRingHom ℚ)
    rw [show 30 * (n + 1) = 30 + 30 * n by ring, pow_add, hmul, ← Matrix.mulVec_mulVec, ih, coxAff_pow_thirty,
      turn30_shear, shearE_add cartanQ cartanQ_comm]
    have hw : RH.D16Rung.toQ 8 turnVec + (n : ℚ) • RH.D16Rung.toQ 8 turnVec =
        ((n + 1 : ℕ) : ℚ) • RH.D16Rung.toQ 8 turnVec := by
      push_cast
      module
    rw [hw]

/-- **Nine walls: infinite order.** No power of the element is the identity, because the shears do not come back. -/
theorem coxAff_infinite_order (n : ℕ) (hn : n ≠ 0) : coxAff ^ n ≠ 1 := by
  intro h1
  have h30 : coxAff ^ (30 * n) = 1 := by rw [mul_comm, pow_mul, h1, one_pow]
  have h := coxAff_turns n (0, 0, 1)
  have hone : (1 : Matrix (Fin 10) (Fin 10) ℤ).map (Int.cast : ℤ → ℚ) = 1 :=
    Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [h30, hone, Matrix.one_mulVec] at h
  have h2 := starMapQ.injective h
  rw [shearE_apply] at h2
  have h3 := congrFun (congrArg Prod.fst h2) 7
  simp [turnVec, toQ_apply] at h3
  exact hn h3

/-- The star's Coxeter element with the walls of `E₈` first: the nine walls, then the vertex `3`. -/
def coxStar' : Matrix (Fin 10) (Fin 10) ℤ := coxAff * starRefl 3

/-- A product of reflections that carries `coxStar` to `coxStar'`, and its inverse. -/
def coxConj : Matrix (Fin 10) (Fin 10) ℤ :=
  (([3, 4, 5, 6, 7, 8, 3, 4, 5, 6, 7, 3, 4, 5, 6, 3, 4, 5, 3, 4, 3] : List (Fin 10)).map starRefl).prod
def coxConjInv : Matrix (Fin 10) (Fin 10) ℤ :=
  (([3, 4, 3, 5, 4, 3, 6, 5, 4, 3, 7, 6, 5, 4, 3, 8, 7, 6, 5, 4, 3] : List (Fin 10)).map starRefl).prod

/-- **The two Coxeter elements of the star are conjugate over `ℤ`**, by a product of wall reflections. -/
theorem coxStar_conj :
    coxConj * coxConjInv = 1 ∧ coxConjInv * coxConj = 1 ∧ coxConj * coxStar * coxConjInv = coxStar' := by
  decide +kernel

/-- **Ten walls, the walls of `E₈` first: Lehmer's polynomial.** -/
theorem coxStar'_charpoly : coxStar'.charpoly = lehmerPoly := by
  obtain ⟨-, h2, h3⟩ := coxStar_conj
  rw [← h3, mul_assoc, Matrix.charpoly_mul_comm, mul_assoc, h2, mul_one, coxStar_charpoly]

/-- **Eight, nine and ten walls.** The eight walls of `E₈` turn with order 30 and are the record's `coxE8` on their own
coordinates; with the ninth wall no power is the identity and thirty turns are the shear of the plane along a vector of
norm 30; with the tenth wall the element is `coxStar` up to conjugation, with Lehmer's polynomial and no power the
identity. -/
theorem walls_eight_nine_ten :
    (orderOf coxSub = 30 ∧
      coxSub.submatrix ![1, 0, 2, 9, 8, 7, 6, 5] ![1, 0, 2, 9, 8, 7, 6, 5] = RH.Connect.E8Arithmetic.coxE8) ∧
    ((∀ n : ℕ, n ≠ 0 → coxAff ^ n ≠ 1) ∧
      (∀ X, (coxAff ^ 30).map (Int.cast : ℤ → ℚ) *ᵥ starMapQ X =
        starMapQ (shearE cartanQ (RH.D16Rung.toQ 8 turnVec) X)) ∧
      cartanQ (RH.D16Rung.toQ 8 turnVec) (RH.D16Rung.toQ 8 turnVec) = 30) ∧
    (coxStar'.charpoly = lehmerPoly ∧ ∀ n : ℕ, n ≠ 0 → coxStar ^ n ≠ 1) :=
  ⟨⟨coxSub_orderOf, coxSub_coxE8⟩,
    ⟨coxAff_infinite_order, fun X => by rw [coxAff_pow_thirty, turn30_shear], turnVec_norm⟩,
    ⟨coxStar'_charpoly, coxStar_infinite_order⟩⟩

end StarJoins

end RH.PlaneJoins

end

#print axioms YangMills.TriangleLattice.starForm_eq
#print axioms YangMills.TriangleLattice.star_23n
#print axioms YangMills.TriangleLattice.star_posDef
#print axioms YangMills.TriangleLattice.star_affine_null
#print axioms YangMills.TriangleLattice.star_lorentzian
#print axioms YangMills.TriangleLattice.e8_star
#print axioms YangMills.TriangleLattice.e10_hodge
#print axioms YangMills.TriangleLattice.e10_ample
#print axioms YangMills.TriangleLattice.e10_shioda
#print axioms YangMills.TriangleHodge.star7_hodgeHyp
#print axioms YangMills.TriangleHodge.hasIndex_of_star7
#print axioms YangMills.TriangleHodge.starN_hodgeHyp
#print axioms YangMills.TriangleHodge.starN_neg_iff
#print axioms YangMills.TriangleHodge.hasIndex_of_starN
#print axioms YangMills.TriangleHodge.hasIndex_iff_starIsometry
#print axioms RH.PlaneJoins.starG_symm
#print axioms RH.PlaneJoins.starG_unimodular
#print axioms RH.PlaneJoins.starG_substars
#print axioms RH.PlaneJoins.e10Form_gram
#print axioms RH.PlaneJoins.starMapQ_apply
#print axioms RH.PlaneJoins.toStar_toIdx
#print axioms RH.PlaneJoins.starQB_starMapQ
#print axioms RH.PlaneJoins.star_walls
#print axioms RH.PlaneJoins.star_latB
#print axioms RH.PlaneJoins.e10Form_walls
#print axioms RH.PlaneJoins.e10Form_formU
#print axioms RH.PlaneJoins.starBilin_formU
#print axioms RH.PlaneJoins.starBilN_seven
#print axioms RH.PlaneJoins.starMapQ_int
#print axioms RH.PlaneJoins.map_starMapQ
#print axioms RH.PlaneJoins.overext_gram
#print axioms RH.PlaneJoins.starVertex_ext
#print axioms RH.PlaneJoins.starWall_gram
#print axioms RH.PlaneJoins.starToWall_starMapQ
#print axioms RH.PlaneJoins.starToWall_single
#print axioms RH.PlaneJoins.pair_starToWall
#print axioms RH.PlaneJoins.map_starToWall
#print axioms RH.PlaneJoins.e10Form_nbrIso
#print axioms RH.PlaneJoins.starStep_starMapQ
#print axioms RH.PlaneJoins.starStep_isometry
#print axioms RH.PlaneJoins.kneser_star
#print axioms RH.PlaneJoins.kneser_walls_star
#print axioms RH.PlaneJoins.e8_star_step
#print axioms RH.PlaneJoins.star7_hodge_any
#print axioms RH.PlaneJoins.walls_hodge
#print axioms RH.PlaneJoins.ample_wall
#print axioms RH.PlaneJoins.star_flat_no_negative
#print axioms RH.PlaneJoins.gap_of_star7
#print axioms RH.PlaneJoins.starForm_groupArea
#print axioms RH.PlaneJoins.excess_groupArea
#print axioms RH.PlaneJoins.klein_star
#print axioms RH.PlaneJoins.coxStar_isometry
#print axioms RH.PlaneJoins.coxStar_lehmer
#print axioms RH.PlaneJoins.krylovInv_mul
#print axioms RH.PlaneJoins.lehmerPoly_monic
#print axioms RH.PlaneJoins.coxStar_charpoly
#print axioms RH.PlaneJoins.coxStar_eigenvalue
#print axioms RH.PlaneJoins.coxStar_infinite_order
#print axioms RH.PlaneJoins.starRefl_walls
#print axioms RH.PlaneJoins.coxStar_walls
#print axioms RH.PlaneJoins.coxSub_coxE8
#print axioms RH.PlaneJoins.coxSub_orderOf
#print axioms RH.PlaneJoins.coxAff_pow_thirty
#print axioms RH.PlaneJoins.turnVec_norm
#print axioms RH.PlaneJoins.cartanQ_turnVec
#print axioms RH.PlaneJoins.turn30_shear
#print axioms RH.PlaneJoins.shearE_add
#print axioms RH.PlaneJoins.coxAff_turns
#print axioms RH.PlaneJoins.coxAff_infinite_order
#print axioms RH.PlaneJoins.coxStar_conj
#print axioms RH.PlaneJoins.coxStar'_charpoly
#print axioms RH.PlaneJoins.walls_eight_nine_ten
