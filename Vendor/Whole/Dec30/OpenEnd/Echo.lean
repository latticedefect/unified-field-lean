import Mathlib

/-!
# A wave sent into a network through one open end comes back multiplied by `−D(z⁻¹)/D(z)`

Tom, 2026-12-30: "get it into lean and see how it connects", after "the scattering and the feynman" and "the qunatum mechanics
the harnomics and the wilons vaccum coorrections".

A finite network: cells `n` and a matrix `H` of hops between them, any complex matrix. One cell `c` is joined to an end, a
half-line of sites `1, 2, 3, …` with the hop `t` between neighbours and the hop `κ` from `c` to the first site. At the energy
`E = t (z + z⁻¹)` a wave on the end is `a z⁻ᵏ + b zᵏ`: `a` comes in and `b` goes out (for `|z| = 1` both travel; for `|z| < 1`
the second dies away). The network's wave `ψ` meets the end at `c`, where the end's wave is `a + b` (`Wave`).

* `lead_wave`: `a z⁻ᵏ + b zᵏ` solves the end's own equation `E ψₖ₊₁ = t (ψₖ + ψₖ₊₂)` at every site.
* `det_open`: `det (M − s P_c) = det M − s · adj(M)_{cc}`. Opening one cell changes the determinant by one cofactor, linearly.
* **`echo`**: for every solution, `b · D(z) = −a · D(z⁻¹)`, with `D(w) = det (E − H − κ w P_c)`. Nothing is asked of `H`.
* `echo_exists`, `echo_eq`: when `D(z) ≠ 0` there is a solution for every incoming `a`, and the echo `S = b/a` is
  `−D(z⁻¹)/D(z)`: it is the network's own answer at that energy.
* `bound_zero`: a solution with nothing coming in (`a = 0`, `b ≠ 0`) needs `D(z) = 0`. Bound states (`|z| < 1`) and resonances
  (`|z| > 1`) are the zeros of `D`.
* `echo_mirror`: `S(z) · S(z⁻¹) = 1`. With `z = q^{1/2 − s}` this is `s ↔ 1 − s`.
* **`echo_unit`**: if `H`, `κ` and `E` are real, the echo has size one on `|z| = 1`: everything that goes in comes back out.
  There `D(z⁻¹) = conj D(z)`, so `S = −conj D / D`. `energy_real`: `E = t (z + z⁻¹)` is real there when `t` is.
* `photon_bound`, `photon_zero`: if every row of `B` sums to `q + 1` and one loop at `c` is opened into the end (`H = B − P_c`,
  `κ = t`, `t² = q`), the constant wave, carried on by `t⁻ᵏ` along the end, solves the network at `E = q + 1` with nothing coming
  in. The vacuum stays bound, and `D(t⁻¹) = 0`.
* `dark_mode`, `dark_zero`: an eigenvector of `B` that vanishes at `c` solves the opened network with nothing on the end, at
  every `z`. It never sees the opening, and `D` vanishes at its energy for every `w`.
* **`ihara_form`**: in the variable `u = z/t`, `q = t²`: `uⁿ D(z) = det((1 + qu²) − uB + (u − qu²) P_c)`.
  **`open_closed`**: that is the closed network's determinant `N(u) = det((1 + qu²) − uB)` plus `(u − qu²)` times its cofactor at
  the opened cell.
* `closed_mirror`: `(qu²)ⁿ N(1/(qu)) = N(u)`. Closed, the network has the functional equation exactly, and the same ratio that
  gives the echo is `−1`: a closed network reflects everything. **`echo_ihara`**: open, the echo is
  `S = −(qu²)ⁿ D_op(1/(qu))/D_op(u)`, the amount by which the opened determinant misses that functional equation.

**What it teaches.** The echo is not a new object. It is the determinant that the sum over closed rounds already gives
(`RH.OpenEnd.det_one_sub_transfer` and the cycle expansion, `Rounds.lean`), read at the two mirror points `z` and `z⁻¹`. A closed
network sends back everything and its determinant has the functional equation; cutting one end lets the wave out, and what
comes back is the ratio of the determinant at the two mirror points. Probability is kept (`echo_unit`) for any real network,
symmetric or not.

**Triviality check.** `echo` is Cramer's rule plus the linearity of a determinant in one row; `det_open` is that linearity;
`echo_unit` is `det (conj A) = conj (det A)`. These are standard facts about scattering off a finite graph with one lead (for
quantum graphs, Kottos and Smilansky; for one lead, the Fisher–Lee and Mahaux–Weidenmüller formulas). What is ours is the reading:
`D` in the variable `u` is the closed network's Ihara–Bass determinant with one cofactor added, so the echo is fixed by the
closed rounds. The 167 network and the ray of `𝔽_q[t]` are in `At167.lean` and `Ray.lean`.

What is not here: an end with more than one channel, several ends, and anything about where the zeros of `D` lie.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenEnd

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The opening at the cell `c`: one `1` on the diagonal, at `c`. -/
def P (c : n) : Matrix n n ℂ := diagonal (Pi.single c 1)

/-- The open matrix at the energy `E`, with the end's wave `w` at `c`: `E − H − κ w P_c`. -/
def A (H : Matrix n n ℂ) (c : n) (κ E w : ℂ) : Matrix n n ℂ := E • (1 : Matrix n n ℂ) - H - (κ * w) • P c

/-- The network's determinant: `D(w) = det (E − H − κ w P_c)`. -/
def D (H : Matrix n n ℂ) (c : n) (κ E w : ℂ) : ℂ := (A H c κ E w).det

/-- **The wave of the open network.** At every cell `E ψ i = (H ψ) i`, and at `c` also the hop `κ` to the first site of the end,
where the wave is `a z⁻¹ + b z`. At `c` itself the end's wave is `a + b`. -/
def Wave (H : Matrix n n ℂ) (c : n) (κ E z a b : ℂ) (ψ : n → ℂ) : Prop :=
  ψ c = a + b ∧ ∀ i, E * ψ i = (H *ᵥ ψ) i + if i = c then κ * (a * z⁻¹ + b * z) else 0

/-! ## The end -/

/-- **The wave on the end**: `ψₖ = a z⁻ᵏ + b zᵏ` solves `E ψₖ₊₁ = t (ψₖ + ψₖ₊₂)` at `E = t (z + z⁻¹)`. -/
theorem lead_wave {t z a b : ℂ} (hz : z ≠ 0) (k : ℕ) :
    t * (z + z⁻¹) * (a * z⁻¹ ^ (k + 1) + b * z ^ (k + 1)) =
      t * ((a * z⁻¹ ^ k + b * z ^ k) + (a * z⁻¹ ^ (k + 2) + b * z ^ (k + 2))) := by
  have hw : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  linear_combination t * (a * z⁻¹ ^ k + b * z ^ k) * hw

/-! ## Opening a cell -/

theorem P_mulVec (c : n) (v : n → ℂ) : P c *ᵥ v = v c • Pi.single c 1 := by
  ext i
  rw [P, mulVec_diagonal]
  by_cases h : i = c
  · subst h; simp
  · simp [Pi.single_apply, h]

/-- The open matrix is the matrix with its row `c` changed. -/
theorem sub_P_eq_updateRow (M : Matrix n n ℂ) (c : n) (s : ℂ) :
    M - s • P c = updateRow M c (M c - s • Pi.single c 1) := by
  ext i j
  by_cases h : i = c
  · subst h
    rw [updateRow_self]
    by_cases hj : j = i
    · subst hj; simp [P]
    · simp [P, diagonal_apply, Pi.single_apply, hj, Ne.symm hj]
  · rw [updateRow_ne h]
    simp [P, diagonal_apply, Pi.single_apply, h]

/-- Changing row `c` erases the opening. -/
theorem updateRow_sub_P (M : Matrix n n ℂ) (c : n) (s : ℂ) (v : n → ℂ) :
    updateRow (M - s • P c) c v = updateRow M c v := by
  ext i j
  by_cases h : i = c
  · subst h; simp
  · simp [updateRow_ne h, P, diagonal_apply, Pi.single_apply, h]

/-- **Opening a cell changes the determinant by one cofactor**: `det (M − s P_c) = det M − s · adj(M)_{cc}`. -/
theorem det_open (M : Matrix n n ℂ) (c : n) (s : ℂ) : (M - s • P c).det = M.det - s * adjugate M c c := by
  rw [sub_P_eq_updateRow, sub_eq_add_neg, det_updateRow_add, updateRow_eq_self, ← neg_smul, det_updateRow_smul,
    adjugate_apply]
  ring

/-- The open matrix acting on a wave. -/
theorem A_mulVec_apply (H : Matrix n n ℂ) (c : n) (κ E w : ℂ) (ψ : n → ℂ) (i : n) :
    (A H c κ E w *ᵥ ψ) i = E * ψ i - (H *ᵥ ψ) i - if i = c then κ * w * ψ c else 0 := by
  rw [A, sub_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, P_mulVec]
  by_cases h : i = c
  · subst h; simp
  · simp [h, Pi.single_apply]

theorem D_eq (H : Matrix n n ℂ) (c : n) (κ E w : ℂ) :
    D H c κ E w = (E • (1 : Matrix n n ℂ) - H).det - κ * w * adjugate (E • (1 : Matrix n n ℂ) - H) c c := by
  rw [D, A, det_open]

/-- The cofactor at `c` does not see the opening. -/
theorem adjugate_A (H : Matrix n n ℂ) (c : n) (κ E w : ℂ) :
    adjugate (A H c κ E w) c c = adjugate (E • (1 : Matrix n n ℂ) - H) c c := by
  rw [adjugate_apply, adjugate_apply, A, updateRow_sub_P]

/-! ## The echo -/

theorem A_mulVec {H : Matrix n n ℂ} {c : n} {κ E z a b : ℂ} {ψ : n → ℂ} (h : Wave H c κ E z a b ψ) :
    A H c κ E z *ᵥ ψ = (κ * a * (z⁻¹ - z)) • Pi.single c 1 := by
  obtain ⟨hc, hw⟩ := h
  ext i
  rw [A_mulVec_apply]
  have e := hw i
  by_cases hi : i = c
  · subst hi
    rw [if_pos rfl] at e ⊢
    rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, hc]
    rw [hc] at e
    linear_combination e
  · rw [if_neg hi] at e ⊢
    rw [Pi.smul_apply, Pi.single_eq_of_ne hi, smul_eq_mul]
    linear_combination e

/-- **The echo.** For every wave of the open network, `b · D(z) = −a · D(z⁻¹)`. -/
theorem echo {H : Matrix n n ℂ} {c : n} {κ E z a b : ℂ} {ψ : n → ℂ} (h : Wave H c κ E z a b ψ) :
    b * D H c κ E z = -(a * D H c κ E z⁻¹) := by
  have key : (A H c κ E z).det • ψ = adjugate (A H c κ E z) *ᵥ (A H c κ E z *ᵥ ψ) := by
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have hc := congrFun key c
  have hs : (adjugate (A H c κ E z) *ᵥ Pi.single c 1) c = adjugate (A H c κ E z) c c := by
    rw [mulVec_single_one]; rfl
  rw [A_mulVec h, mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hs, adjugate_A, h.1] at hc
  have h1 : (A H c κ E z).det = D H c κ E z := rfl
  rw [h1, D_eq] at hc
  rw [D_eq, D_eq]
  linear_combination hc

/-- **The echo exists**: when `D(z) ≠ 0`, every incoming `a` has a wave of the open network. -/
theorem echo_exists {H : Matrix n n ℂ} {c : n} {κ E z : ℂ} (hD : D H c κ E z ≠ 0) (a : ℂ) :
    ∃ (b : ℂ) (ψ : n → ℂ), Wave H c κ E z a b ψ := by
  set M := A H c κ E z with hM
  set ψ : n → ℂ := (M.det)⁻¹ • (adjugate M *ᵥ ((κ * a * (z⁻¹ - z)) • Pi.single c 1)) with hψ
  have hMψ : M *ᵥ ψ = (κ * a * (z⁻¹ - z)) • Pi.single c 1 := by
    have hd : M.det ≠ 0 := hD
    rw [hψ, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul, inv_mul_cancel₀ hd, one_smul]
  refine ⟨ψ c - a, ψ, by ring, fun i => ?_⟩
  have e := congrFun hMψ i
  rw [hM, A_mulVec_apply] at e
  by_cases hi : i = c
  · subst hi
    rw [if_pos rfl] at e ⊢
    rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul] at e
    linear_combination e
  · rw [if_neg hi] at e ⊢
    rw [Pi.smul_apply, Pi.single_eq_of_ne hi, smul_eq_mul] at e
    linear_combination e

/-- **The echo is the network's own answer**: with one unit coming in, what goes out is `−D(z⁻¹)/D(z)`. -/
theorem echo_eq {H : Matrix n n ℂ} {c : n} {κ E z S : ℂ} {ψ : n → ℂ} (hD : D H c κ E z ≠ 0)
    (h : Wave H c κ E z 1 S ψ) : S = -D H c κ E z⁻¹ / D H c κ E z := by
  have e := echo h
  rw [eq_div_iff hD]
  linear_combination e

/-- **Bound states and resonances are zeros of `D`**: a wave with nothing coming in and something going out needs `D(z) = 0`. -/
theorem bound_zero {H : Matrix n n ℂ} {c : n} {κ E z b : ℂ} {ψ : n → ℂ} (hb : b ≠ 0) (h : Wave H c κ E z 0 b ψ) :
    D H c κ E z = 0 := by
  have e := echo h
  rw [zero_mul, neg_zero] at e
  exact (mul_eq_zero.1 e).resolve_left hb

/-- **The echo's functional equation**: `S(z) · S(z⁻¹) = 1` at the same energy. -/
theorem echo_mirror {H : Matrix n n ℂ} {c : n} {κ E z S S' : ℂ} {ψ ψ' : n → ℂ} (hD : D H c κ E z ≠ 0)
    (hD' : D H c κ E z⁻¹ ≠ 0) (h : Wave H c κ E z 1 S ψ) (h' : Wave H c κ E z⁻¹ 1 S' ψ') : S * S' = 1 := by
  have e := echo h
  have e' := echo h'
  rw [inv_inv] at e'
  have : (S * S' - 1) * (D H c κ E z * D H c κ E z⁻¹) = 0 := by linear_combination S' * D H c κ E z⁻¹ * e - D H c κ E z⁻¹ * e'
  have := (mul_eq_zero.1 this).resolve_right (mul_ne_zero hD hD')
  linear_combination this

/-! ## Probability is kept -/

theorem inv_eq_conj {z : ℂ} (hz : ‖z‖ = 1) : z⁻¹ = (starRingEnd ℂ) z := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]
  simp

/-- **The energy is real on the circle**: `E = t (z + z⁻¹)` with `t` real and `|z| = 1`. -/
theorem energy_real {t z : ℂ} (ht : (starRingEnd ℂ) t = t) (hz : ‖z‖ = 1) :
    (starRingEnd ℂ) (t * (z + z⁻¹)) = t * (z + z⁻¹) := by
  rw [inv_eq_conj hz, map_mul, map_add, ht, Complex.conj_conj]
  ring

/-- For a real network, `D(conj w) = conj D(w)`. -/
theorem D_conj {H : Matrix n n ℂ} {c : n} {κ E : ℂ} (hH : ∀ i j, (starRingEnd ℂ) (H i j) = H i j)
    (hκ : (starRingEnd ℂ) κ = κ) (hE : (starRingEnd ℂ) E = E) (w : ℂ) :
    D H c κ E ((starRingEnd ℂ) w) = (starRingEnd ℂ) (D H c κ E w) := by
  rw [D, D, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, map_apply, A, Matrix.sub_apply, Matrix.smul_apply, one_apply, P, diagonal_apply, smul_eq_mul,
    map_sub, map_mul, hH, hκ, hE]
  split_ifs <;> simp [Pi.single_apply] <;> split_ifs <;> simp

/-- **Everything that goes in comes back out**: for a real network, on `|z| = 1` the echo has size one. -/
theorem echo_unit {H : Matrix n n ℂ} {c : n} {κ E z S : ℂ} {ψ : n → ℂ} (hH : ∀ i j, (starRingEnd ℂ) (H i j) = H i j)
    (hκ : (starRingEnd ℂ) κ = κ) (hE : (starRingEnd ℂ) E = E) (hz : ‖z‖ = 1) (hD : D H c κ E z ≠ 0)
    (h : Wave H c κ E z 1 S ψ) : ‖S‖ = 1 := by
  have e := echo h
  rw [one_mul, inv_eq_conj hz, D_conj hH hκ hE] at e
  have hn := congrArg norm e
  rw [norm_mul, norm_neg, Complex.norm_conj] at hn
  have hp : 0 < ‖D H c κ E z‖ := norm_pos_iff.2 hD
  nlinarith [hn]

/-! ## The vacuum stays bound; a mode that vanishes at the opening never leaks -/

/-- **The vacuum stays bound.** If every row of `B` sums to `q + 1` and one loop at `c` is opened into the end, the constant
wave solves the open network at `E = q + 1`, `z = t⁻¹`, with nothing coming in (on the end it is `t⁻ᵏ`), and `E = t (z + z⁻¹)`. -/
theorem photon_bound (B : Matrix n n ℂ) (c : n) {q t : ℂ} (ht : t ^ 2 = q) (ht0 : t ≠ 0)
    (hrow : ∀ i, ∑ j, B i j = q + 1) :
    Wave (B - P c) c t (q + 1) t⁻¹ 0 1 (fun _ => 1) ∧ q + 1 = t * (t⁻¹ + t⁻¹⁻¹) := by
  refine ⟨⟨by ring, fun i => ?_⟩, ?_⟩
  · rw [sub_mulVec, P_mulVec]
    have hr : (B *ᵥ fun _ => (1 : ℂ)) i = q + 1 := by rw [mulVec, dotProduct]; simpa using hrow i
    simp only [Pi.sub_apply, hr, Pi.smul_apply, smul_eq_mul, one_mul, zero_mul, zero_add, mul_one]
    by_cases hi : i = c
    · subst hi; rw [if_pos rfl, Pi.single_eq_same]; field_simp; ring
    · simp [hi, Pi.single_apply]
  · rw [inv_inv]; field_simp; linear_combination -ht

/-- **The opened determinant vanishes at the vacuum**: `D(t⁻¹) = 0` at `E = q + 1`. -/
theorem photon_zero (B : Matrix n n ℂ) (c : n) {q t : ℂ} (ht : t ^ 2 = q) (ht0 : t ≠ 0)
    (hrow : ∀ i, ∑ j, B i j = q + 1) : D (B - P c) c t (q + 1) t⁻¹ = 0 :=
  bound_zero one_ne_zero (photon_bound B c ht ht0 hrow).1

/-- **A dark mode**: an eigenvector of `B` that vanishes at the opened cell solves the open network with nothing on the end. -/
theorem dark_mode (B : Matrix n n ℂ) (c : n) (κ z lam : ℂ) (v : n → ℂ) (hv : B *ᵥ v = lam • v) (hc : v c = 0) :
    Wave (B - P c) c κ lam z 0 0 v := by
  refine ⟨by rw [hc]; ring, fun i => ?_⟩
  rw [sub_mulVec, P_mulVec, hc, zero_smul, sub_zero, hv]
  simp

/-- **The opened determinant vanishes at a dark energy, for every `w`.** -/
theorem dark_zero (B : Matrix n n ℂ) (c : n) (κ w lam : ℂ) (v : n → ℂ) (hv : B *ᵥ v = lam • v) (hc : v c = 0)
    (hv0 : v ≠ 0) : D (B - P c) c κ lam w = 0 := by
  have hA : A (B - P c) c κ lam w *ᵥ v = 0 := by
    ext i
    rw [A_mulVec_apply, sub_mulVec, P_mulVec, hc, zero_smul, sub_zero, hv]
    simp
  exact Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv0, hA⟩

/-! ## The closed rounds' determinant -/

/-- **The echo's determinant in the variable `u = z/t`, `q = t²`**: `uⁿ D(tu) = det((1 + qu²) − uB + (u − qu²) P_c)`. -/
theorem ihara_form (B : Matrix n n ℂ) (c : n) {t u : ℂ} (ht : t ≠ 0) (hu : u ≠ 0) :
    u ^ Fintype.card n * D (B - P c) c t (t * (t * u + (t * u)⁻¹)) (t * u) =
      ((1 + t ^ 2 * u ^ 2) • (1 : Matrix n n ℂ) - u • B + (u - t ^ 2 * u ^ 2) • P c).det := by
  rw [D, ← det_smul]
  congr 1
  have hE : u * (t * (t * u + (t * u)⁻¹)) = 1 + t ^ 2 * u ^ 2 := by field_simp; ring
  rw [A, smul_sub, smul_sub, smul_sub, smul_smul, smul_smul, hE]
  module

/-- **Open = closed plus one cofactor**: `det(N + (u − qu²) P_c) = det N + (u − qu²) adj(N)_{cc}`, `N = (1 + qu²) − uB`. -/
theorem open_closed (B : Matrix n n ℂ) (c : n) (q u : ℂ) :
    ((1 + q * u ^ 2) • (1 : Matrix n n ℂ) - u • B + (u - q * u ^ 2) • P c).det =
      ((1 + q * u ^ 2) • (1 : Matrix n n ℂ) - u • B).det +
        (u - q * u ^ 2) * adjugate ((1 + q * u ^ 2) • (1 : Matrix n n ℂ) - u • B) c c := by
  have h := det_open ((1 + q * u ^ 2) • (1 : Matrix n n ℂ) - u • B) c (-(u - q * u ^ 2))
  rw [neg_smul, sub_neg_eq_add] at h
  rw [h]
  ring

/-- **A closed network reflects everything**: `(qu²)ⁿ N(1/(qu)) = N(u)`. -/
theorem closed_mirror (B : Matrix n n ℂ) {q u : ℂ} (hq : q ≠ 0) (hu : u ≠ 0) :
    (q * u ^ 2) ^ Fintype.card n * ((1 + q * (1 / (q * u)) ^ 2) • (1 : Matrix n n ℂ) - (1 / (q * u)) • B).det =
      ((1 + q * u ^ 2) • (1 : Matrix n n ℂ) - u • B).det := by
  have e : (1 + q * (1 / (q * u)) ^ 2) • (1 : Matrix n n ℂ) - (1 / (q * u)) • B =
      (q * u ^ 2)⁻¹ • ((1 + q * u ^ 2) • (1 : Matrix n n ℂ) - u • B) := by
    rw [smul_sub, smul_smul, smul_smul]
    have h1 : (q * u ^ 2)⁻¹ * (1 + q * u ^ 2) = 1 + q * (1 / (q * u)) ^ 2 := by field_simp; ring
    have h2 : (q * u ^ 2)⁻¹ * u = 1 / (q * u) := by field_simp
    rw [h1, h2]
  rw [e, det_smul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (mul_ne_zero hq (pow_ne_zero 2 hu)), one_pow, one_mul]

/-- The opened determinant in the variable `u`. -/
def Dop (B : Matrix n n ℂ) (c : n) (q u : ℂ) : ℂ :=
  ((1 + q * u ^ 2) • (1 : Matrix n n ℂ) - u • B + (u - q * u ^ 2) • P c).det

/-- **The echo misses the functional equation by exactly itself**: on the opened network, at `z = tu`,
`S · D_op(u) = −(qu²)ⁿ D_op(1/(qu))`. For the closed determinant the same ratio is `−1` (`closed_mirror`). -/
theorem echo_ihara (B : Matrix n n ℂ) (c : n) {t u S : ℂ} {ψ : n → ℂ} (ht : t ≠ 0) (hu : u ≠ 0)
    (h : Wave (B - P c) c t (t * (t * u + (t * u)⁻¹)) (t * u) 1 S ψ) :
    S * Dop B c (t ^ 2) u = -((t ^ 2 * u ^ 2) ^ Fintype.card n * Dop B c (t ^ 2) (1 / (t ^ 2 * u))) := by
  have e := echo h
  have hu' : 1 / (t ^ 2 * u) ≠ 0 := by simp [ht, hu]
  have h1 := ihara_form B c ht hu
  have hz : (t * u)⁻¹ = t * (1 / (t ^ 2 * u)) := by field_simp
  have hE : t * (t * u + (t * u)⁻¹) = t * (t * (1 / (t ^ 2 * u)) + (t * (1 / (t ^ 2 * u)))⁻¹) := by
    rw [← hz, inv_inv]; ring
  have h2 := ihara_form B c ht hu'
  rw [← hE, ← hz] at h2
  unfold Dop
  rw [← h1, ← h2]
  have hp : (t ^ 2 * u ^ 2) ^ Fintype.card n * (1 / (t ^ 2 * u)) ^ Fintype.card n = u ^ Fintype.card n := by
    rw [← mul_pow]; congr 1; field_simp
  linear_combination u ^ Fintype.card n * e + D (B - P c) c t (t * (t * u + (t * u)⁻¹)) (t * u)⁻¹ * hp

end RH.OpenEnd
