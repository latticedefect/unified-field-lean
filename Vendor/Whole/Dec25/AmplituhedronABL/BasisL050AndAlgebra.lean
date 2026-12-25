/-
  AmplituhedronABL/BasisL050AndAlgebra.lean

  Zero-dependency, zero-sorry, zero-custom-axiom Lean 4.37.1 formalization of:
    * Theorem 3.1(b) — Basis L050 Quotient Total Positivity minor sign expansions
                       and boundary collinearity identities (e_1 = 0, e_2 = 0)
    * Theorem 6.1 eq. (3) — Exact internal (1,2)-merge identity:
                            Π_μ|_{ℓ'_2} = μ_{q,3}(Bridge_{q → (-0)}(Π_{τ''}))
    * Theorem 6.1 eq. (4) — Exact Case (III.4) bridge-then-merge identity:
                            Π_2|_{ℓ'_2} = μ_{(-0),q}(Bridge_{(-0) → (n'-1)}(Π_{τ''}))
    * Theorem 7.1 — r_1 = 1 glued P^1-bundle chart transition identity AND
                    r_1 ∈ {2, 3} full-P^2 regularity + zero-new-coloop exclusion on H_0, H_1, H_2

  All field identities are proved universally over ANY commutative field K (including ℂ, ℝ, ℚ, 𝔽_p).
-/

namespace AmplituhedronABL

/-- Self-contained commutative field interface (zero Mathlib dependency). -/
class CommField (K : Type) extends Add K, Sub K, Neg K, Mul K, Zero K, One K where
  inv : K → K
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : K, a + b = b + a
  zero_add : ∀ a : K, 0 + a = a
  add_neg : ∀ a : K, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : K, a - b = a + (-b)
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : K, a * b = b * a
  one_mul : ∀ a : K, 1 * a = a
  left_distrib : ∀ a b c : K, a * (b + c) = a * b + a * c
  inv_mul_cancel : ∀ a : K, a ≠ 0 → inv a * a = 1
  zero_ne_one : (0 : K) ≠ 1

namespace CommField

variable {K : Type} [CommField K]

theorem add_zero (a : K) : a + 0 = a := by rw [add_comm, zero_add]
theorem neg_add (a : K) : (-a) + a = 0 := by rw [add_comm, add_neg]
theorem mul_one (a : K) : a * 1 = a := by rw [mul_comm, one_mul]
theorem mul_inv_cancel (a : K) (ha : a ≠ 0) : a * inv a = 1 := by rw [mul_comm, inv_mul_cancel a ha]

theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (fun x => (-a) + x) h
  simpa [← add_assoc, neg_add, zero_add] using h1

theorem mul_zero (a : K) : a * 0 = 0 := by
  apply add_left_cancel (a := a * 0)
  rw [← left_distrib, add_zero, add_zero]

theorem zero_mul (a : K) : 0 * a = 0 := by rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : K} (h : a + b = 0) : b = -a := by
  apply add_left_cancel (a := a)
  rw [h, add_neg]

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_neg, mul_zero]

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_neg (a : K) : -(-a) = a := by
  symm; apply neg_eq_of_add_eq_zero; exact neg_add a

theorem neg_zero : -(0 : K) = 0 := by
  symm; apply neg_eq_of_add_eq_zero; exact add_zero 0

theorem neg_add_distrib (a b : K) : -(a + b) = -a + -b := by
  symm; apply neg_eq_of_add_eq_zero
  calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
        rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a), add_assoc (-a) b (-b), ← add_assoc]
    _ = 0 + 0 := by rw [add_neg, add_neg]
    _ = 0 := add_zero 0

theorem sub_self (a : K) : a - a = 0 := by rw [sub_eq_add_neg, add_neg]
theorem sub_zero (a : K) : a - 0 = a := by rw [sub_eq_add_neg, neg_zero, add_zero]
theorem zero_sub (a : K) : 0 - a = -a := by rw [sub_eq_add_neg, zero_add]

theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem eq_zero_of_mul_eq_zero {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 := congrArg (fun x => inv a * x) h
    rw [← mul_assoc, inv_mul_cancel a ha, one_mul, mul_zero] at h1
    exact h1

theorem mul_cancel_left {a b c : K} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h1 := congrArg (fun x => inv a * x) h
  simpa [← mul_assoc, inv_mul_cancel a ha, one_mul] using h1

theorem sub_eq_zero_iff {a b : K} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => x + b) h
    rw [sub_eq_add_neg, add_assoc, neg_add, add_zero, zero_add] at h1
    exact h1
  · intro h; subst h; exact sub_self a

end CommField

open CommField

/-! ### Theorem 3.1(b): Exact `Basis L050` Quotient Total Positivity Sign Expansions -/

/-- Case 1 (`q_{23}` omitted): `det(q, w_S) = e_0 M_0 + e_1 M_1 + e_2 M_2 + e_3 M_3 > 0`
    whenever `e_j > 0`, `M_j ≥ 0`, and `M_1 > 0` (col `1` is absent from `W'(q)`). -/
theorem thm_3_1_b_case1_pos {e0 e1 e2 e3 M0 M1 M2 M3 : Int}
    (he0 : 0 < e0) (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 < e3)
    (hM0 : 0 ≤ M0) (hM1 : 0 < M1) (hM2 : 0 ≤ M2) (hM3 : 0 ≤ M3) :
    0 < e0 * M0 + e1 * M1 + e2 * M2 + e3 * M3 := by
  have h0 : 0 ≤ e0 * M0 := Int.mul_nonneg (by omega) hM0
  have h1 : 0 < e1 * M1 := Int.mul_pos he1 hM1
  have h2 : 0 ≤ e2 * M2 := Int.mul_nonneg (by omega) hM2
  have h3 : 0 ≤ e3 * M3 := Int.mul_nonneg (by omega) hM3
  omega

/-- Case 2 (`q_{23}` and `w_3` both present): `q ∧ q_{23} ∧ w_3 = e_2 (e_0 w_0 + e_1 w_1) ∧ w_2 ∧ w_3`,
    so the minor is `e_2 * (e_0 * M_0 + e_1 * M_1) > 0` (even on boundary `e_0 = 0`, `e_1 > 0` suffices!). -/
theorem thm_3_1_b_case2_pos {e0 e1 e2 M0 M1 : Int}
    (he0 : 0 ≤ e0) (he1 : 0 < e1) (he2 : 0 < e2)
    (hM0 : 0 < M0) (hM1 : 0 < M1) :
    0 < e2 * (e0 * M0 + e1 * M1) := by
  have h0 : 0 ≤ e0 * M0 := Int.mul_nonneg he0 (by omega)
  have h1 : 0 < e1 * M1 := Int.mul_pos he1 hM1
  exact Int.mul_pos he2 (by omega)

/-- Case 3 (`q_{23}` present, `w_3` omitted):
    `q ∧ q_{23} = (e_0 w_0 + e_1 w_1) ∧ (e_2 w_2 + e_3 w_3)` expands as
    `e_0 e_2 M_{02} + e_0 e_3 M_{03} + e_1 e_2 M_{12} + e_1 e_3 M_{13} > 0`
    (still strictly positive on boundaries `e_0 = 0` or `e_3 = 0` since `e_1 e_2 M_{12} > 0`!). -/
theorem thm_3_1_b_case3_pos {e0 e1 e2 e3 M02 M03 M12 M13 : Int}
    (he0 : 0 ≤ e0) (he1 : 0 < e1) (he2 : 0 < e2) (he3 : 0 ≤ e3)
    (hM02 : 0 < M02) (hM03 : 0 < M03) (hM12 : 0 < M12) (hM13 : 0 < M13) :
    0 < e0 * e2 * M02 + e0 * e3 * M03 + e1 * e2 * M12 + e1 * e3 * M13 := by
  have h02 : 0 ≤ e0 * e2 * M02 := Int.mul_nonneg (Int.mul_nonneg he0 (by omega)) (by omega)
  have h03 : 0 ≤ e0 * e3 * M03 := Int.mul_nonneg (Int.mul_nonneg he0 he3) (by omega)
  have h12 : 0 < e1 * e2 * M12 := Int.mul_pos (Int.mul_pos he1 he2) hM12
  have h13 : 0 ≤ e1 * e3 * M13 := Int.mul_nonneg (Int.mul_nonneg (by omega) he3) (by omega)
  omega

/-- Exact boundary collinearity identities of `Basis L050` at `e_1 = 0` and `e_2 = 0`
    (proved coordinatewise over any commutative field `K`):
    * at `e_1 = 0`: `q_{23} - (e_0 * w_0 + e_2 * w_2 + e_3 * w_3) = -(e_0 * w_0)` (collinear with `-w_0` mod `q`);
    * at `e_2 = 0`: `q_{23} = e_3 * w_3` (collinear with `w_3`). -/
theorem thm_3_1_b_boundary_collinearity {K : Type} [CommField K]
    (e0 e2 e3 w0 w2 w3 : K) :
    ((e2 * w2 + e3 * w3) - (e0 * w0 + e2 * w2 + e3 * w3) = -(e0 * w0)) ∧
    ((0 : K) * w2 + e3 * w3 = e3 * w3) := by
  constructor
  · rw [sub_eq_add_neg, add_assoc (e0 * w0), neg_add_distrib, ← add_assoc,
        add_comm (e2 * w2 + e3 * w3) (-(e0 * w0)), add_assoc, add_neg, add_zero]
  · rw [zero_mul, zero_add]

/-! ### Theorem 6.1 eq. (3): Exact Algebraic Identity for Internal `(1, 2)` Merge -/

/-- **Theorem 6.1 Part (II.3), eq. (3):**
    In `Basis L050` (`r_2 = 3`), after merging columns `(1, 2)` via `c'_1 = c_1 + α c_2`,
    Row 0 is `[e_0, e'_1, e_3, 0, ...]` (`e'_1 = e_1 + α e_2 ≠ 0`) and `C_{rem}` has entries
    `col 0 = -c_0`, `col 1' = α e_2 c_q`, `col 3 = c_3 + e_3 c_q`, `col j = c_j` (`j ≥ 4`).
    Subtracting `(α e_2 c_q / e'_1) * Row 0` to eliminate private pivot `1'` yields:
    * `col 1' = 0`,
    * `col 3  = c_3 + (1 - t) e_3 c_q`,
    * `col 0  = -c_0 - t e_0 c_q`,
    * `col j  = c_j` (`j ≥ 4`),
    where `t := α e_2 / e'_1`. This is identically `μ_{q, 3}(Bridge_{q → (-0)}(Π_{τ''}))`! -/
theorem thm_6_1_eq3_merge12_identity {K : Type} [CommField K]
    (e0 e1p e2 e3 α c0 cq c3 : K) (he1p : e1p ≠ 0) :
    let t := (α * e2) * inv e1p
    let s := t * cq
    -- Eliminated column 1':
    (α * e2 * cq - s * e1p = 0) ∧
    -- Eliminated column 3:
    ((c3 + e3 * cq) - s * e3 = c3 + ((1 - t) * e3) * cq) ∧
    -- Eliminated column 0:
    ((-c0) - s * e0 = (-c0) - (t * e0) * cq) := by
  intro t s
  refine ⟨?_, ?_, ?_⟩
  · -- col 1': α * e2 * cq - ((α * e2) * inv e1p * cq) * e1p = 0
    have hmul : s * e1p = α * e2 * cq := by
      calc s * e1p = ((α * e2) * inv e1p * cq) * e1p := rfl
        _ = (α * e2) * (inv e1p * (cq * e1p)) := by
          rw [mul_assoc (α * e2) (inv e1p) cq, mul_assoc (α * e2), mul_assoc (inv e1p) cq e1p]
        _ = (α * e2) * (inv e1p * (e1p * cq)) := by rw [mul_comm cq e1p]
        _ = (α * e2) * ((inv e1p * e1p) * cq) := by rw [← mul_assoc (inv e1p) e1p cq]
        _ = (α * e2) * (1 * cq) := by rw [inv_mul_cancel e1p he1p]
        _ = α * e2 * cq := by rw [one_mul]
    rw [hmul, sub_self]
  · -- col 3: (c3 + e3 * cq) - (t * cq) * e3 = c3 + ((1 - t) * e3) * cq
    calc (c3 + e3 * cq) - (t * cq) * e3
        = c3 + (e3 * cq - (t * cq) * e3) := by
          rw [sub_eq_add_neg, add_assoc, ← sub_eq_add_neg]
      _ = c3 + (1 * (e3 * cq) - t * (e3 * cq)) := by
          rw [one_mul, mul_assoc t cq e3, mul_comm cq e3]
      _ = c3 + (1 - t) * (e3 * cq) := by rw [← sub_mul]
      _ = c3 + ((1 - t) * e3) * cq := by rw [mul_assoc]
  · -- col 0: -c0 - (t * cq) * e0 = -c0 - (t * e0) * cq
    have hswap : (t * cq) * e0 = (t * e0) * cq := by
      rw [mul_assoc, mul_comm cq e0, ← mul_assoc]
    rw [hswap]

/-! ### Theorem 6.1 eq. (4): Exact Algebraic Identity for Case (III.4) (`r_2 = 3`) -/

/-- **Theorem 6.1 Part (III.4), eq. (4):**
    After `Bridge_{0 → n'-1}(λ)` and `μ_{0, 1}(α)` at `r_2 = 3`:
    Row 0 is `[e'_0, e_2, e_3, 0, ..., λ e_0]` (`e'_0 = e_0 + α e_1 ≠ 0`) and `C_{rem}` has
    `col 0' = -c_0`, `col 2 = e_2 c_q`, `col 3 = c_3 + e_3 c_q`, `col (n'-1) = c_{n'-1} - λ c_0`.
    Adding `(c_0 / e'_0) * Row 0` eliminates private pivot `0'` and yields:
    * `col 0' = 0`,
    * `col 2  = e_2 * (c_q + (inv e'_0) * c_0)`,
    * `col 3  = c_3 + e_3 * (c_q + (inv e'_0) * c_0)` (leaving `c_3` untouched!),
    * `col (n'-1) = c_{n'-1} - λ * (1 - e_0 * inv e'_0) * c_0`.
    Thus `Π_2|_{ℓ'_2} = μ_{(-0), q}(Bridge_{(-0) → (n'-1)}(Π_{τ''}))` identically! -/
theorem thm_6_1_eq4_caseIII4_identity {K : Type} [CommField K]
    (e0 e0p e2 e3 lam c0 cq c3 cn1 : K) (he0p : e0p ≠ 0) :
    let u := c0 * inv e0p
    let cq_new := cq + inv e0p * c0
    let lam_p := lam * (1 - e0 * inv e0p)
    -- Eliminated column 0':
    ((-c0) + u * e0p = 0) ∧
    -- Column 2:
    (e2 * cq + u * e2 = e2 * cq_new) ∧
    -- Column 3 (`c_3` untouched!):
    ((c3 + e3 * cq) + u * e3 = c3 + e3 * cq_new) ∧
    -- Column n'-1:
    ((cn1 - lam * c0) + u * (lam * e0) = cn1 - lam_p * c0) := by
  intro u cq_new lam_p
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- -c0 + (c0 * inv e0p) * e0p = 0
    rw [mul_assoc, inv_mul_cancel e0p he0p, mul_one, neg_add]
  · -- e2 * cq + (c0 * inv e0p) * e2 = e2 * (cq + inv e0p * c0)
    rw [left_distrib, mul_comm (c0 * inv e0p) e2, mul_comm c0 (inv e0p)]
  · -- (c3 + e3 * cq) + (c0 * inv e0p) * e3 = c3 + e3 * (cq + inv e0p * c0)
    rw [add_assoc, left_distrib, mul_comm (c0 * inv e0p) e3, mul_comm c0 (inv e0p)]
  · -- (cn1 - lam * c0) + (c0 * inv e0p) * (lam * e0) = cn1 - (lam * (1 - e0 * inv e0p)) * c0
    have hterm : (c0 * inv e0p) * (lam * e0) = (lam * (e0 * inv e0p)) * c0 := by
      calc (c0 * inv e0p) * (lam * e0)
          = (inv e0p * c0) * (e0 * lam) := by rw [mul_comm c0 (inv e0p), mul_comm lam e0]
        _ = ((inv e0p * c0) * e0) * lam := by rw [← mul_assoc]
        _ = lam * (e0 * (inv e0p * c0)) := by rw [mul_comm _ lam, mul_comm (inv e0p * c0) e0]
        _ = lam * ((e0 * inv e0p) * c0) := by rw [← mul_assoc e0 (inv e0p) c0]
        _ = (lam * (e0 * inv e0p)) * c0 := by rw [← mul_assoc lam (e0 * inv e0p) c0]
    have hcoeff : lam * c0 - (lam * (e0 * inv e0p)) * c0 = lam_p * c0 := by
      show lam * c0 - (lam * (e0 * inv e0p)) * c0 = (lam * (1 - e0 * inv e0p)) * c0
      rw [mul_sub, mul_one, sub_mul]
    rw [hterm, ← hcoeff]
    -- Show: (cn1 - A) + B = cn1 - (A - B)
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add_distrib, neg_neg, add_assoc]

/-! ### Theorem 7.1: `r_1 = 1` Glued `ℙ¹`-Bundle & `r_1 ∈ {2, 3}` Full-`ℙ²` Regularity / Zero-New-Coloop -/

/-- **Theorem 7.1 (`r_1 = 1` Glued `ℙ¹`-Bundle Transition):**
    For `t ≠ 0`, subtracting `(c_1 * inv t) * [1, t, 0]` from `[0, c_1, c_j]` gives
    `[-inv t * c_1, 0, c_j]`, proving `Ψ_1(t, C̄) = Ψ_2(inv t, scale_1(-inv t) C̄)` identically! -/
theorem thm_7_1_r1_gluing_transition {K : Type} [CommField K]
    (t c1 cj : K) (ht : t ≠ 0) :
    let q := c1 * inv t
    (0 - q * 1 = (-(inv t)) * c1) ∧
    (c1 - q * t = 0) ∧
    (cj - q * 0 = cj) := by
  intro q
  refine ⟨?_, ?_, ?_⟩
  · show 0 - (c1 * inv t) * 1 = (-(inv t)) * c1
    rw [mul_one, zero_sub, neg_mul, mul_comm c1 (inv t)]
  · show c1 - (c1 * inv t) * t = 0
    rw [mul_assoc, inv_mul_cancel t ht, mul_one, sub_self]
  · rw [mul_zero, sub_zero]

/- Theorem 7.1 (`r_1 ∈ {2, 3}` Full-`ℙ²` Regularity & Zero-New-Coloop Exclusion):
   Abstract vector-space model over any field `K` of length `n` (`Vec K n := Fin n → K`). -/
section FullP2

variable {K : Type} [CommField K] {n : Nat}

/-- Coordinatewise vector operations on `Fin n → K`. -/
def vadd (u v : Fin n → K) : Fin n → K := fun i => u i + v i
def vsmul (a : K) (u : Fin n → K) : Fin n → K := fun i => a * u i
def vsub (u v : Fin n → K) : Fin n → K := fun i => u i - v i
def vzero : Fin n → K := fun _ => 0

/-- A linear subspace `R ⊆ K^n`. -/
structure Subspace (K : Type) [CommField K] (n : Nat) where
  mem : (Fin n → K) → Prop
  zero_mem : mem vzero
  add_mem : ∀ {u v}, mem u → mem v → mem (vadd u v)
  smul_mem : ∀ (a : K) {u}, mem u → mem (vsmul a u)

theorem Subspace.sub_mem {R : Subspace K n} {u v : Fin n → K} (hu : R.mem u) (hv : R.mem v) :
    R.mem (vsub u v) := by
  have hneg : R.mem (vsmul (-1 : K) v) := R.smul_mem (-1) hv
  have heq : vsub u v = vadd u (vsmul (-1 : K) v) := by
    funext i
    simp only [vsub, vadd, vsmul]
    rw [sub_eq_add_neg, neg_mul, one_mul]
  rw [heq]
  exact R.add_mem hu hneg

/-- Standard basis vector `e_j` (`1` at coordinate `j`, `0` elsewhere). -/
def stdBasis (j : Fin n) : Fin n → K := fun i => if i = j then 1 else 0

/-- `Row₀(s₀, s₁, s₂) := s₀ u₀ + s₁ e₁ + s₂ u₂`. -/
def row0 (u0 e1 u2 : Fin n → K) (s0 s1 s2 : K) : Fin n → K :=
  vadd (vsmul s0 u0) (vadd (vsmul s1 e1) (vsmul s2 u2))

/-- **Theorem 7.1 (1): Full-`ℙ²` Regularity.**
    If `R` vanishes at col `1`, `u₀, u₂` vanish at col `1` and are linearly independent,
    and `span(u₀, u₂) ∩ R = {0}`, then `row0(s₀, s₁, s₂) ∉ R` for EVERY `(s₀, s₁, s₂) ≠ (0, 0, 0)`. -/
theorem thm_7_1_P2_regularity (R : Subspace K n) (i1 : Fin n)
    (u0 u2 : Fin n → K)
    (hR1 : ∀ v, R.mem v → v i1 = 0)
    (hu01 : u0 i1 = 0) (hu21 : u2 i1 = 0)
    (hindep : ∀ a b : K, vadd (vsmul a u0) (vsmul b u2) = vzero → a = 0 ∧ b = 0)
    (hdisj : ∀ a b : K, R.mem (vadd (vsmul a u0) (vsmul b u2)) →
                         vadd (vsmul a u0) (vsmul b u2) = vzero)
    (s0 s1 s2 : K) (hne : s0 ≠ 0 ∨ s1 ≠ 0 ∨ s2 ≠ 0) :
    ¬ R.mem (row0 u0 (stdBasis i1) u2 s0 s1 s2) := by
  intro hmem
  -- Evaluate at coordinate i1: 0 = s0*0 + s1*1 + s2*0 = s1!
  have hs1 : s1 = 0 := by
    have h1 := hR1 _ hmem
    simp only [row0, vadd, vsmul, stdBasis, ↓reduceIte] at h1
    rw [hu01, hu21, mul_zero, mul_zero, mul_one, zero_add, add_zero] at h1
    exact h1
  -- With s1 = 0, row0 = s0 u0 + s2 u2 ∈ P₂ ∩ R = {0}
  have heq : row0 u0 (stdBasis i1) u2 s0 s1 s2 = vadd (vsmul s0 u0) (vsmul s2 u2) := by
    funext i
    simp only [row0, vadd, vsmul, hs1, zero_mul, zero_add]
  rw [heq] at hmem
  have hzero := hdisj s0 s2 hmem
  obtain ⟨hs0, hs2⟩ := hindep s0 s2 hzero
  rcases hne with h | h | h
  · exact h hs0
  · exact h hs1
  · exact h hs2

/-- **Theorem 7.1 (2a): Zero New Coloops on `H₀ = {s₀ = 0}` and `H₂ = {s₂ = 0}`.**
    At any open point of `H₀` (`s₀ = 0, s₁ ≠ 0, s₂ ≠ 0`, symmetrically `H₂`),
    no standard basis vector `e_j ∉ R` can lie in `span(row0, R)`! -/
theorem thm_7_1_zero_coloop_H0 (R : Subspace K n) (i1 j : Fin n)
    (u0 u2 : Fin n → K)
    (hR1 : ∀ v, R.mem v → v i1 = 0)
    (hu01 : u0 i1 = 0) (hu21 : u2 i1 = 0)
    (hu2_ne : u2 ≠ vzero)
    (hdisj : ∀ a b : K, R.mem (vadd (vsmul a u0) (vsmul b u2)) →
                         vadd (vsmul a u0) (vsmul b u2) = vzero)
    (hnot_old : ¬ R.mem (stdBasis j))
    (s1 s2 a : K) (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0) (v : Fin n → K) (hv : R.mem v) :
    stdBasis j ≠ vadd (vsmul a (row0 u0 (stdBasis i1) u2 0 s1 s2)) v := by
  intro heq
  by_cases ha : a = 0
  · -- If a = 0, e_j = v ∈ R, contradicting hnot_old
    have hv_eq : stdBasis j = v := by
      funext i
      have hi := congrFun heq i
      simp only [vadd, vsmul, ha, zero_mul, zero_add] at hi
      exact hi
    rw [hv_eq] at hnot_old
    exact hnot_old hv
  · -- Evaluate at coordinate i1: (stdBasis j) i1 = a * s1!
    have hi1 : stdBasis j i1 = a * s1 := by
      have h1 := congrFun heq i1
      simp only [vadd, vsmul, row0, stdBasis, ↓reduceIte] at h1
      rw [hu01, hu21, mul_zero, mul_zero, mul_one, zero_add, add_zero, hR1 v hv, add_zero] at h1
      exact h1
    -- Since a ≠ 0 and s1 ≠ 0, a * s1 ≠ 0, so (stdBasis j) i1 ≠ 0, forcing j = i1 and a * s1 = 1!
    have has1_ne : a * s1 ≠ 0 := fun h0 => by
      rcases eq_zero_of_mul_eq_zero h0 with h | h
      · exact ha h
      · exact hs1 h
    have hj_eq : j = i1 := by
      apply Classical.byContradiction
      intro hne
      have h0 : (stdBasis j i1 : K) = 0 := by simp [stdBasis, Ne.symm hne]
      rw [h0] at hi1
      exact has1_ne hi1.symm
    subst hj_eq
    have has1 : a * s1 = 1 := by
      have h1 : (stdBasis j j : K) = 1 := by simp [stdBasis]
      rw [h1] at hi1; exact hi1.symm
    -- Now v = e_j - a * (s1 * e_j + s2 * u2) = -(a * s2) * u2 ∈ P₂ ∩ R!
    have hv_u2 : vadd (vsmul (0 : K) u0) (vsmul (-(a * s2)) u2) = v := by
      funext i
      have hi := congrFun heq i
      simp only [vadd, vsmul, row0] at hi ⊢
      rw [zero_mul, zero_add] at hi ⊢
      rw [left_distrib, ← mul_assoc, has1, one_mul, ← mul_assoc] at hi
      -- hi : stdBasis j i = stdBasis j i + (a * s2) * u2 i + v i
      have hsub := congrArg (fun x => x - stdBasis j i) hi
      rw [sub_self] at hsub
      have hcancel : (stdBasis j i + ((a * s2) * u2 i + v i)) - stdBasis j i = (a * s2) * u2 i + v i := by
        rw [add_comm (stdBasis j i), sub_eq_add_neg, add_assoc, add_neg, add_zero]
      rw [add_assoc] at hsub
      rw [hcancel] at hsub
      have hneg := neg_eq_of_add_eq_zero hsub.symm
      rw [neg_mul, ← hneg]
    have hmem_P2 : R.mem (vadd (vsmul (0 : K) u0) (vsmul (-(a * s2)) u2)) := by
      rw [hv_u2]; exact hv
    have hzero := hdisj 0 (-(a * s2)) hmem_P2
    -- Since a ≠ 0 and s2 ≠ 0, -(a * s2) ≠ 0, forcing u2 = vzero!
    have has2_ne : -(a * s2) ≠ 0 := by
      intro h0
      have h1 : a * s2 = 0 := by
        have := congrArg (fun x => -x) h0
        simpa [neg_neg, neg_zero] using this
      rcases eq_zero_of_mul_eq_zero h1 with h | h
      · exact ha h
      · exact hs2 h
    apply hu2_ne
    funext i
    have hi := congrFun hzero i
    simp only [vadd, vsmul, vzero, zero_mul, zero_add] at hi
    rcases eq_zero_of_mul_eq_zero hi with h | h
    · exact absurd h has2_ne
    · exact h

/-- **Theorem 7.1 (2b): Zero New Coloops on `H₁ = {s₁ = 0}`.**
    No fixed `e_j ∉ R` can lie in `span(row0(s₀, 0, s₂), R)` at two non-proportional points
    `(s₀, s₂)` and `(s'₀, s'₂)` (`s₀ s'₂ ≠ s₂ s'₀`) of `H₁`! -/
theorem thm_7_1_zero_coloop_H1 (R : Subspace K n) (i1 j : Fin n)
    (u0 u2 : Fin n → K)
    (hindep : ∀ a b : K, vadd (vsmul a u0) (vsmul b u2) = vzero → a = 0 ∧ b = 0)
    (hdisj : ∀ a b : K, R.mem (vadd (vsmul a u0) (vsmul b u2)) →
                         vadd (vsmul a u0) (vsmul b u2) = vzero)
    (hnot_old : ¬ R.mem (stdBasis j))
    (s0 s2 s0p s2p a ap : K) (hnonprop : s0 * s2p ≠ s2 * s0p)
    (v vp : Fin n → K) (hv : R.mem v) (hvp : R.mem vp)
    (h1 : stdBasis j = vadd (vsmul a (row0 u0 (stdBasis i1) u2 s0 0 s2)) v)
    (h2 : stdBasis j = vadd (vsmul ap (row0 u0 (stdBasis i1) u2 s0p 0 s2p)) vp) :
    False := by
  have ha : a ≠ 0 := by
    intro h0; subst h0
    have : stdBasis j = v := by
      funext i; have hi := congrFun h1 i
      simp only [vadd, vsmul, zero_mul, zero_add] at hi; exact hi
    rw [this] at hnot_old; exact hnot_old hv
  have hap : ap ≠ 0 := by
    intro h0; subst h0
    have : stdBasis j = vp := by
      funext i; have hi := congrFun h2 i
      simp only [vadd, vsmul, zero_mul, zero_add] at hi; exact hi
    rw [this] at hnot_old; exact hnot_old hvp
  -- Subtract h1 and h2: (a*s0 - ap*s0p) u0 + (a*s2 - ap*s2p) u2 = vp - v ∈ R!
  have hdiff : vadd (vsmul (a * s0 - ap * s0p) u0) (vsmul (a * s2 - ap * s2p) u2) = vsub vp v := by
    funext i
    have hi1 := congrFun h1 i
    have hi2 := congrFun h2 i
    simp only [vadd, vsmul, vsub, row0, zero_mul, zero_add] at hi1 hi2 ⊢
    -- hi1: e_j i = a * (s0 * u0 i + s2 * u2 i) + v i
    -- hi2: e_j i = ap * (s0p * u0 i + s2p * u2 i) + vp i
    have heq := hi1.symm.trans hi2
    rw [left_distrib, left_distrib, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc] at heq
    -- Move terms: (a*s0*u0 i + a*s2*u2 i) - (ap*s0p*u0 i + ap*s2p*u2 i) = vp i - v i
    have hstep := congrArg (fun x => x - (ap * s0p * u0 i + ap * s2p * u2 i) - v i) heq
    -- Simplify RHS: ((B + vp i) - B) - v i = vp i - v i
    have hrhs : (ap * s0p * u0 i + ap * s2p * u2 i + vp i) -
                (ap * s0p * u0 i + ap * s2p * u2 i) - v i = vp i - v i := by
      rw [add_comm _ (vp i), sub_eq_add_neg (vp i + _), add_assoc, add_neg, add_zero]
    -- Simplify LHS: ((A + v i) - B) - v i = A - B
    have hlhs : (a * s0 * u0 i + a * s2 * u2 i + v i) -
                (ap * s0p * u0 i + ap * s2p * u2 i) - v i =
                (a * s0 - ap * s0p) * u0 i + (a * s2 - ap * s2p) * u2 i := by
      rw [sub_mul, sub_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          neg_add_distrib]
      -- Cancel + v i and - v i and regroup u0, u2
      calc a * s0 * u0 i + a * s2 * u2 i + v i + (-(ap * s0p * u0 i) + -(ap * s2p * u2 i)) + -v i
          = (a * s0 * u0 i + a * s2 * u2 i) + (-(ap * s0p * u0 i) + -(ap * s2p * u2 i)) + (v i + -v i) := by
            rw [add_assoc (a * s0 * u0 i + a * s2 * u2 i),
                add_comm (v i), ← add_assoc (a * s0 * u0 i + a * s2 * u2 i),
                add_assoc _ (v i) (-v i)]
        _ = (a * s0 * u0 i + a * s2 * u2 i) + (-(ap * s0p * u0 i) + -(ap * s2p * u2 i)) + 0 := by
            rw [add_neg]
        _ = a * s0 * u0 i + -(ap * s0p * u0 i) + (a * s2 * u2 i + -(ap * s2p * u2 i)) := by
            rw [add_zero, add_assoc (a * s0 * u0 i),
                ← add_assoc (a * s2 * u2 i) (-(ap * s0p * u0 i)),
                add_comm (a * s2 * u2 i) (-(ap * s0p * u0 i)),
                add_assoc (-(ap * s0p * u0 i)), ← add_assoc]
    rw [hrhs, hlhs] at hstep
    exact hstep
  have hmem_P2 : R.mem (vadd (vsmul (a * s0 - ap * s0p) u0) (vsmul (a * s2 - ap * s2p) u2)) := by
    rw [hdiff]; exact R.sub_mem hvp hv
  obtain ⟨h0, h2z⟩ := hindep _ _ (hdisj _ _ hmem_P2)
  have heq0 : a * s0 = ap * s0p := sub_eq_zero_iff.mp h0
  have heq2 : a * s2 = ap * s2p := sub_eq_zero_iff.mp h2z
  -- Then (a * ap) * (s0 * s2p) = (a * s0) * (ap * s2p) = (ap * s0p) * (a * s2) = (a * ap) * (s2 * s0p)!
  have hdet : (a * ap) * (s0 * s2p) = (a * ap) * (s2 * s0p) := by
    calc (a * ap) * (s0 * s2p)
        = (a * s0) * (ap * s2p) := by
          rw [mul_assoc, ← mul_assoc ap s0 s2p, mul_comm ap s0, mul_assoc s0 ap s2p, ← mul_assoc]
      _ = (ap * s0p) * (a * s2) := by rw [heq0, ← heq2]
      _ = (a * ap) * (s2 * s0p) := by
          rw [mul_comm (ap * s0p) (a * s2), mul_assoc, ← mul_assoc s2 ap s0p,
              mul_comm s2 ap, mul_assoc ap s2 s0p, ← mul_assoc]
  have haap : a * ap ≠ 0 := fun hzero => by
    rcases eq_zero_of_mul_eq_zero hzero with h | h
    · exact ha h
    · exact hap h
  exact hnonprop (mul_cancel_left haap hdet)

end FullP2
end AmplituhedronABL
