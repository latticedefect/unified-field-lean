import Vendor.Whole.Dec31.FamilyCoupling.OneCoupling

/-!
# What `E₈`'s own coupling gives for the masses: one family without mass, two of equal mass

Give the field of the third factor a value `v_c` in each family. The coupling is then a mass matrix `M_ab = ∑_c v_c T(x_a, y_b, z_c)` between the families `a` and `b`, where `x_a` is the member of the family `a` with the charges of `x` (`copy`: the
roots of the family `SU(3)` carry the first family to the other two).

* `signs_product`: the six signs of `E₈` on the pairs of families multiply to `−1`. This is what makes `M` antisymmetric up to signs of the fields.
* **`masses`**: for every coupling that `SU(3) × E₆` keeps and all `v`: `det M = 0`; the sum of the squared masses is `2 |s|² |v|²`; and `(M Mᴴ)² = |s|² |v|² M Mᴴ`. So the squared masses are `0, m², m²` with `m² = |s|² |v|²` (`squared_mass`).

**What it teaches.** The families of `E₈` are the three directions of an `SU(3)`, and three vectors of an `SU(3)` have one invariant, the volume `ε_abc`. So a Higgs value `v` picks one direction, the family along it has no mass, and the two across it have the
same. The measured masses are not of this form: what gives them breaks the family `SU(3)`, and is not in this bracket; see `Broken.lean`.

**What is not here.** That nature's matter is this 27; more than one Higgs value with different charges at once, whose matrices add; loops; the other coupling, of the families with the gauge field.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FamilyCoupling

open Finset Matrix RH.GluedGenus RH.ThesisCh8

/-- What carries the first family to the family `a`. -/
def sh : Fin 3 → V8 := ![0, ![-2, 2, 0, 0, 0, 0, 0, 0], ![-2, 0, 2, 0, 0, 0, 0, 0]]

theorem sh_gauge {a : Fin 3} (h : a ≠ 0) : Gauge (sh a) := by
  fin_cases a
  · exact absurd rfl h
  · exact gauge_a2 (root_of (by decide) (by decide) (by decide)) (by decide)
  · exact gauge_a2 (root_of (by decide) (by decide) (by decide)) (by decide)

theorem lat_sh (a : Fin 3) : Lat (sh a) := by
  fin_cases a
  · exact ⟨by decide, by rw [Fin.sum_univ_eight]; decide⟩
  · exact ⟨by decide, by rw [Fin.sum_univ_eight]; decide⟩
  · exact ⟨by decide, by rw [Fin.sum_univ_eight]; decide⟩

/-- The member of the family `a` with the charges of `x`. -/
theorem copy {x : V8} (hx : Matter x) (h : fam 0 x) (a : Fin 3) : Matter (x + sh a) := by
  by_cases e : a = 0
  · subst e; rwa [show x + sh 0 = x from add_zero x]
  · refine step (sh_gauge e) hx ?_
    obtain ⟨h1, h2⟩ := h
    fin_cases a
    · exact absurd rfl e
    · rw [ip_expand]; simp [sh]; omega
    · rw [ip_expand]; simp [sh]; omega

/-- The mass matrix between the families, for the Higgs values `v`. -/
def massMatrix (T : V8 → V8 → V8 → ℂ) (x y z : V8) (v : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun a b => ∑ c, v c * T (x + sh a) (y + sh b) (z + sh c)

/-- **The six signs multiply to `−1`.** -/
theorem signs_product {x y : V8} (hx : Lat x) (hy : Lat y) :
    sgn (x + sh 0) (y + sh 1) * sgn (x + sh 1) (y + sh 2) * sgn (x + sh 2) (y + sh 0) * (sgn (x + sh 0) (y + sh 2) * sgn (x + sh 2) (y + sh 1) * sgn (x + sh 1) (y + sh 0)) = -1 := by
  have z : ∀ w : V8, w + sh 0 = w := fun w => add_zero w
  have m : sgn (sh 1) (sh 2) * sgn (sh 2) (sh 1) = -1 := by
    rw [sgn_swap (lat_sh 1) (lat_sh 2), show ip (sh 1) (sh 2) = 4 by decide]; norm_num
  have l1 := lat_sh 1; have l2 := lat_sh 2
  simp only [z, sgn_add_left hx l1 (lat_add hy l2), sgn_add_left hx l2 (lat_add hy l1), sgn_add_left hx l1 hy, sgn_add_left hx l2 hy, sgn_add_right hx hy l1, sgn_add_right hx hy l2, sgn_add_right l1 hy l2, sgn_add_right l2 hy l1]
  have a := sgn_sq x y; have b := sgn_sq x (sh 1); have c := sgn_sq x (sh 2); have d := sgn_sq (sh 1) y; have e := sgn_sq (sh 2) y
  calc _ = (sgn x y * sgn x y) * (sgn x y * sgn x y) * (sgn x y * sgn x y) * (sgn x (sh 1) * sgn x (sh 1)) * (sgn x (sh 2) * sgn x (sh 2)) * (sgn (sh 1) y * sgn (sh 1) y) * (sgn (sh 2) y * sgn (sh 2) y) *
        (sgn (sh 1) (sh 2) * sgn (sh 2) (sh 1)) := by ring
    _ = -1 := by rw [a, b, c, d, e, m]; norm_num

theorem sgn_cases (x y : V8) : sgn x y = 1 ∨ sgn x y = -1 := by
  have h := sgn_sq x y
  have : (sgn x y - 1) * (sgn x y + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

/-- The squared mass matrix: `S |v|²` less the projection on the Higgs direction, with the signs `t` of the fields. -/
def dyad (S t₁ t₂ t₃ : ℂ) (v w : Fin 3 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![S * (v 1 * w 1 + v 2 * w 2), S * (t₁ * (v 1 * w 0)), S * (t₂ * (v 2 * w 0)); S * (t₁ * (v 0 * w 1)), S * (v 0 * w 0 + v 2 * w 2), S * (t₃ * (v 2 * w 1));
    S * (t₂ * (v 0 * w 2)), S * (t₃ * (v 1 * w 2)), S * (v 0 * w 0 + v 1 * w 1)]

theorem dyad_sq (S : ℂ) {t₁ t₂ t₃ : ℂ} (h₁ : t₁ * t₁ = 1) (h₂ : t₂ * t₂ = 1) (h₃ : t₃ * t₃ = 1) (p : t₁ * t₂ * t₃ = -1) (v w : Fin 3 → ℂ) :
    dyad S t₁ t₂ t₃ v w * dyad S t₁ t₂ t₃ v w = (S * ∑ c, v c * w c) • dyad S t₁ t₂ t₃ v w := by
  have k₁ : t₂ * t₃ + t₁ = 0 := by linear_combination t₁ * p - t₂ * t₃ * h₁
  have k₂ : t₁ * t₃ + t₂ = 0 := by linear_combination t₂ * p - t₁ * t₃ * h₂
  have k₃ : t₁ * t₂ + t₃ = 0 := by linear_combination t₃ * p - t₁ * t₂ * h₃
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [dyad, mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three, of_apply, cons_val', cons_val_zero, cons_val_one, Matrix.cons_val, cons_val_fin_one, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination S ^ 2 * (v 1 * w 1 * (v 0 * w 0) * h₁ + v 2 * w 2 * (v 0 * w 0) * h₂)
  · linear_combination S ^ 2 * (v 2 * w 2 * (v 1 * w 0)) * k₁
  · linear_combination S ^ 2 * (v 1 * w 1 * (v 2 * w 0)) * k₂
  · linear_combination S ^ 2 * (v 2 * w 2 * (v 0 * w 1)) * k₁
  · linear_combination S ^ 2 * (v 0 * w 0 * (v 1 * w 1) * h₁ + v 2 * w 2 * (v 1 * w 1) * h₃)
  · linear_combination S ^ 2 * (v 0 * w 0 * (v 2 * w 1)) * k₃
  · linear_combination S ^ 2 * (v 1 * w 1 * (v 0 * w 2)) * k₂
  · linear_combination S ^ 2 * (v 0 * w 0 * (v 1 * w 2)) * k₃
  · linear_combination S ^ 2 * (v 0 * w 0 * (v 2 * w 2) * h₂ + v 1 * w 1 * (v 2 * w 2) * h₃)

/-- A 3 × 3 matrix with nothing on the diagonal, whose entries are `±` the third of three numbers with the signs multiplying to `−1`. -/
theorem volume_matrix {s : ℂ} {v : Fin 3 → ℂ} {e : Fin 6 → ℂ} (he : ∀ i, e i = 1 ∨ e i = -1) (p : e 0 * e 1 * e 2 * (e 3 * e 4 * e 5) = -1) :
    let M : Matrix (Fin 3) (Fin 3) ℂ := !![0, s * (e 0 * v 2), s * (e 3 * v 1); s * (e 5 * v 2), 0, s * (e 1 * v 0); s * (e 2 * v 1), s * (e 4 * v 0), 0]
    let m : ℂ := s * star s * ∑ c, v c * star (v c)
    M.det = 0 ∧ (M * Mᴴ).trace = 2 * m ∧ M * Mᴴ * (M * Mᴴ) = m • (M * Mᴴ) := by
  intro M m
  have q : ∀ i, e i * e i = 1 := fun i => by rcases he i with h | h <;> rw [h] <;> norm_num
  have r : ∀ i, star (e i) = e i := fun i => by rcases he i with h | h <;> rw [h] <;> simp
  refine ⟨?_, ?_, ?_⟩
  · have : e 0 * e 1 * e 2 + e 3 * e 4 * e 5 = 0 := by
      have k : (e 0 * e 1 * e 2) * (e 0 * e 1 * e 2) = 1 := by
        calc _ = (e 0 * e 0) * (e 1 * e 1) * (e 2 * e 2) := by ring
          _ = 1 := by rw [q, q, q]; norm_num
      linear_combination (e 0 * e 1 * e 2) * p - (e 3 * e 4 * e 5) * k
    simp only [M, det_fin_three, of_apply, cons_val', cons_val_zero, cons_val_one, Matrix.cons_val, cons_val_fin_one]
    linear_combination s ^ 3 * v 0 * v 1 * v 2 * this
  · simp only [M, m, trace_fin_three, mul_apply, conjTranspose_apply, Fin.sum_univ_three, of_apply, cons_val', cons_val_zero, cons_val_one, Matrix.cons_val, cons_val_fin_one, star_mul', r, star_zero]
    have q0 := q 0; have q1 := q 1; have q2 := q 2; have q3 := q 3; have q4 := q 4; have q5 := q 5
    linear_combination s * star s * (v 2 * star (v 2) * (q0 + q5) + v 1 * star (v 1) * (q3 + q2) + v 0 * star (v 0) * (q1 + q4))
  · have t1 : e 3 * e 1 * (e 3 * e 1) = 1 := by linear_combination e 1 * e 1 * q 3 + q 1
    have t2 : e 0 * e 4 * (e 0 * e 4) = 1 := by linear_combination e 4 * e 4 * q 0 + q 4
    have t3 : e 5 * e 2 * (e 5 * e 2) = 1 := by linear_combination e 2 * e 2 * q 5 + q 2
    have hP : M * Mᴴ = dyad (s * star s) (e 3 * e 1) (e 0 * e 4) (e 5 * e 2) v fun i => star (v i) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [M, dyad, mul_apply, conjTranspose_apply, Fin.sum_univ_three, of_apply, cons_val', cons_val_zero, cons_val_one, Matrix.cons_val, cons_val_fin_one, star_mul', r, star_zero, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · linear_combination s * star s * (v 2 * star (v 2) * q 0 + v 1 * star (v 1) * q 3)
      · ring
      · ring
      · ring
      · linear_combination s * star s * (v 2 * star (v 2) * q 5 + v 0 * star (v 0) * q 1)
      · ring
      · ring
      · ring
      · linear_combination s * star s * (v 1 * star (v 1) * q 2 + v 0 * star (v 0) * q 4)
    rw [hP]
    exact dyad_sq _ t1 t2 t3 (by linear_combination p) v _

/-- The mass matrix, entry by entry: `±s` times the third Higgs value, with `E₈`'s signs. -/
theorem massMatrix_eq {T : V8 → V8 → V8 → ℂ} {s : ℂ} (hT : ∀ x y z, Matter x → Matter y → Matter z → T x y z = s * coupling x y z) {x y z : V8} (hx : Matter x) (hy : Matter y) (hz : Matter z) (fx : fam 0 x) (fy : fam 0 y) (fz : fam 0 z)
    (hs : x + y + z + sh 1 + sh 2 = 0) (v : Fin 3 → ℂ) :
    massMatrix T x y z v = !![0, s * (sgn (x + sh 0) (y + sh 1) * v 2), s * (sgn (x + sh 0) (y + sh 2) * v 1); s * (sgn (x + sh 1) (y + sh 0) * v 2), 0, s * (sgn (x + sh 1) (y + sh 2) * v 0);
      s * (sgn (x + sh 2) (y + sh 0) * v 1), s * (sgn (x + sh 2) (y + sh 1) * v 0), 0] := by
  have dis : ∀ a b c : Fin 3, sh a + sh b + sh c = sh 1 + sh 2 ↔ a ≠ b ∧ b ≠ c ∧ a ≠ c := by decide
  have cs : ∀ a b c, coupling (x + sh a) (y + sh b) (z + sh c) = if a ≠ b ∧ b ≠ c ∧ a ≠ c then sgn (x + sh a) (y + sh b) else 0 := fun a b c => by
    have k : x + sh a + (y + sh b) + (z + sh c) = 0 ↔ a ≠ b ∧ b ≠ c ∧ a ≠ c := by
      rw [← dis, ← hs]
      constructor
      · intro h
        have : x + y + z + (sh a + sh b + sh c) = x + y + z + (sh 1 + sh 2) := by
          calc _ = x + sh a + (y + sh b) + (z + sh c) := by abel
            _ = _ := by rw [h]; abel
        exact add_left_cancel this
      · intro h
        calc _ = x + y + z + (sh a + sh b + sh c) := by abel
          _ = _ := by rw [h]; abel
    unfold coupling
    by_cases h : a ≠ b ∧ b ≠ c ∧ a ≠ c
    · rw [if_pos h, if_pos (k.2 h)]
    · rw [if_neg h, if_neg fun q => h (k.1 q)]
  ext a b
  simp only [massMatrix, of_apply, hT _ _ _ (copy hx fx _) (copy hy fy _) (copy hz fz _), cs, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> simp <;> ring

/-- **`E₈`'s own coupling gives the squared masses `0, m², m²`.** For three members `x, y, z` of the first family whose copies in three different families couple, every coupling that `SU(3) × E₆` keeps, with its one number `s`, and all Higgs values `v`. -/
theorem masses {T : V8 → V8 → V8 → ℂ} {s : ℂ} (hT : ∀ x y z, Matter x → Matter y → Matter z → T x y z = s * coupling x y z) {x y z : V8} (hx : Matter x) (hy : Matter y) (hz : Matter z) (fx : fam 0 x) (fy : fam 0 y) (fz : fam 0 z)
    (hs : x + y + z + sh 1 + sh 2 = 0) (v : Fin 3 → ℂ) :
    let M := massMatrix T x y z v
    let m : ℂ := s * star s * ∑ c, v c * star (v c)
    M.det = 0 ∧ (M * Mᴴ).trace = 2 * m ∧ M * Mᴴ * (M * Mᴴ) = m • (M * Mᴴ) := by
  have key := volume_matrix (s := s) (v := v) (e := ![sgn (x + sh 0) (y + sh 1), sgn (x + sh 1) (y + sh 2), sgn (x + sh 2) (y + sh 0), sgn (x + sh 0) (y + sh 2), sgn (x + sh 2) (y + sh 1), sgn (x + sh 1) (y + sh 0)])
    (fun i => by fin_cases i <;> exact sgn_cases _ _) (signs_product hx.lat hy.lat)
  have e := massMatrix_eq hT hx hy hz fx fy fz hs v
  intro M m
  simp only [M, e]
  exact key

/-- So a squared mass is `0` or `m²`. -/
theorem squared_mass {P : Matrix (Fin 3) (Fin 3) ℂ} {m μ : ℂ} (h : P * P = m • P) {u : Fin 3 → ℂ} (hu : u ≠ 0) (k : P *ᵥ u = μ • u) : μ = 0 ∨ μ = m := by
  have a : (P * P) *ᵥ u = (μ * μ) • u := by rw [← mulVec_mulVec, k, mulVec_smul, k, smul_smul]
  rw [h, smul_mulVec, k, smul_smul] at a
  have b : (m * μ - μ * μ) • u = 0 := by rw [sub_smul, a, sub_self]
  have c := (smul_eq_zero.1 b).resolve_right hu
  rcases mul_eq_zero.1 (show μ * (m - μ) = 0 by linear_combination c) with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.1 h).symm

/-- There are such three: the Higgs doublets and the singlet of the tree's `gen10` and `singlet_root`. -/
theorem masses_met : ∃ x y z : V8, (Matter x ∧ fam 0 x) ∧ (Matter y ∧ fam 0 y) ∧ (Matter z ∧ fam 0 z) ∧ x + y + z + sh 1 + sh 2 = 0 := by
  have r : ∀ w : V8, w ∈ e8RootsDbl → fam 0 w → Matter w ∧ fam 0 w := fun w h f => ⟨⟨h, 0, f⟩, f⟩
  exact ⟨![2, 0, 0, 2, 0, 0, 0, 0], ![2, 0, 0, -2, 0, 0, 0, 0], ![0, -2, -2, 0, 0, 0, 0, 0], r _ (root_of (by decide) (by decide) (by decide)) ⟨by decide, by decide⟩, r _ (root_of (by decide) (by decide) (by decide)) ⟨by decide, by decide⟩,
    r _ (root_of (by decide) (by decide) (by decide)) ⟨by decide, by decide⟩, by decide⟩

end RH.FamilyCoupling
