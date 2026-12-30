import Vendor.Whole.Dec30.WaveSystem.TrackJ2.Spectrum
import Vendor.Whole.Dec30.OpenEnd.Echo

/-!
# Wave system, Track J2, module 5: a network opened into Serre's ray, as a Lax–Phillips system

## Hits used

* `OpenEnd/Echo.lean`: **`RH.OpenEnd.Dop`** (`D_op(u) = det((1 + qu²) − uB + (u − qu²)P_c)`), **`RH.OpenEnd.P`**,
  **`RH.OpenEnd.Wave`**, **`RH.OpenEnd.echo_ihara`** (`S · D_op(u) = −(qu²)ⁿ D_op(1/(qu))` for every wave of the opened network
  at `z = tu`), `RH.OpenEnd.ihara_form` (module 6).
* Module 4: **`modelSpectrum_neg`**, `model`, `rootMultiplicity_neg_eq`.
* Mathlib: `Matrix.det_apply`, `RingHom.map_det`, `natDegree_prod_le`, `natDegree_sum_le_of_forall_le`, `natDegree_linear_le`,
  `natDegree_quadratic_le`, `natDegree_comp_le`, `reflect`, `eval₂_reflect_mul_pow`, `coeff_reflect`, `rootMultiplicity_pos`.

## The echo as a rational function

For a network `B` (any `n × n` complex matrix) opened at the cell `c` into the ray with the matched hop `κ = t` (`q = t²`):
* `DopMat`, **`DopPoly`**, **`eval_DopPoly`**: `D_op` is a polynomial in `u`.
* **`natDegree_DopPoly_le`**: its degree is at most `2n − 1`, not `2n`: the column of the opened cell is linear in `u`
  (`1 + (1 − B_cc)u` on the diagonal), because the matched junction cancels the `qu²` there.
* `Pz B c t = D_op(z/t)` (the echo's denominator in `z`), `Ps = z^{2n} Pz(1/z)` (its reflection, `reflect (2n)`), `eval_Ps`.
* **`echo_model`**: every wave of the opened network has `S · Pz(z) = −Ps(z)`: **the echo is `S = −Ps/Pz`**
  (`RH.OpenEnd.echo_ihara` rewritten in `z`).

## The system

**`netModel B c t = model (−Ps) Pz`**: the Lax–Phillips system on the ray's profiles whose scattering is the network's echo.
* **`netSpectrum`**: `λ` is an eigenvalue of `Z` ⟺ `|λ| < 1` and the echo has a zero at `λ̄` (`ord_{λ̄} Pz < ord_{λ̄} Ps`). No
  hypothesis on the network.
* **`netModel_isEigenZ_zero`**, `netModel_K_ne_bot`: `λ = 0` is always an eigenvalue, because `deg Pz ≤ 2n − 1 < 2n` makes `Ps`
  vanish at `0` while `Pz(0) = D_op(0) = 1`: the matched junction sends one resonance to infinity, and `K ≠ 0` for every network.
* **`resonance_of_isEigenZ`**: a nonzero eigenvalue `λ` gives the root `u = 1/(t λ̄)` of `D_op`, outside the Ramanujan circle:
  `|u| > 1/|t|`. **`isEigenZ_of_resonance`**: conversely a root `u` of `D_op` with `|u| > 1/|t|` gives the eigenvalue
  `λ = conj(1/(tu))`, unless its mirror point `1/(qu)` is a root too (a bound state there).

What is not here: the 167 network (modules 6–7).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackJ2

open Polynomial Matrix
open scoped InnerProductSpace ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix of the opened determinant over `ℂ[X]`. -/
def DopMat (B : Matrix n n ℂ) (c : n) (q : ℂ) : Matrix n n ℂ[X] := Matrix.of fun i j =>
  if i = j then (if i = c then C (1 - B i i) * X + C 1 else C q * X ^ 2 + C (-B i i) * X + C 1)
  else C (-B i j) * X + C 0

/-- The opened determinant as a polynomial in `u`. -/
def DopPoly (B : Matrix n n ℂ) (c : n) (q : ℂ) : ℂ[X] := (DopMat B c q).det

omit [Fintype n] in
theorem DopMat_map (B : Matrix n n ℂ) (c : n) (q u : ℂ) :
    (DopMat B c q).map (eval u) = (1 + q * u ^ 2) • (1 : Matrix n n ℂ) - u • B + (u - q * u ^ 2) • RH.OpenEnd.P c := by
  ext i j
  simp only [DopMat, Matrix.map_apply, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, RH.OpenEnd.P, Matrix.diagonal_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    by_cases hic : i = c
    · subst hic
      simp
      ring
    · simp [hic]
      ring
  · simp [hij]
    ring

/-- **`D_op` is a polynomial**: `eval u (DopPoly B c q) = D_op(u)`. -/
theorem eval_DopPoly (B : Matrix n n ℂ) (c : n) (q u : ℂ) : eval u (DopPoly B c q) = RH.OpenEnd.Dop B c q u := by
  rw [DopPoly, RH.OpenEnd.Dop, ← DopMat_map, ← coe_evalRingHom, RingHom.map_det]
  rfl

omit [Fintype n] in
theorem natDegree_DopMat_le (B : Matrix n n ℂ) (c : n) (q : ℂ) (i j : n) : ((DopMat B c q) i j).natDegree ≤ 2 := by
  simp only [DopMat, Matrix.of_apply]
  split_ifs
  · exact natDegree_linear_le.trans (by norm_num)
  · exact natDegree_quadratic_le
  · exact natDegree_linear_le.trans (by norm_num)

omit [Fintype n] in
/-- The opened cell's column is linear in `u`. -/
theorem natDegree_DopMat_col_le (B : Matrix n n ℂ) (c : n) (q : ℂ) (i : n) : ((DopMat B c q) i c).natDegree ≤ 1 := by
  simp only [DopMat, Matrix.of_apply]
  split_ifs <;> exact natDegree_linear_le

/-- **The opened determinant has degree at most `2n − 1`.** -/
theorem natDegree_DopPoly_le (B : Matrix n n ℂ) (c : n) (q : ℂ) :
    (DopPoly B c q).natDegree ≤ 2 * Fintype.card n - 1 := by
  have hsum : ∀ σ : Equiv.Perm n, ∑ i, ((DopMat B c q) (σ i) i).natDegree + 1 ≤ 2 * Fintype.card n := by
    intro σ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
    have h1 := natDegree_DopMat_col_le B c q (σ c)
    have h2 : ∑ i ∈ Finset.univ.erase c, ((DopMat B c q) (σ i) i).natDegree ≤ ∑ _i ∈ Finset.univ.erase c, 2 :=
      Finset.sum_le_sum fun i _ => natDegree_DopMat_le B c q _ _
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, smul_eq_mul] at h2
    have hc : 0 < Fintype.card n := Fintype.card_pos_iff.2 ⟨c⟩
    omega
  rw [DopPoly, Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  have := hsum σ
  omega

/-! ## In the variable `z = tu` -/

/-- The echo's denominator in `z`: `Pz(z) = D_op(z/t)`. -/
def Pz (B : Matrix n n ℂ) (c : n) (t : ℂ) : ℂ[X] := (DopPoly B c (t ^ 2)).comp (C t⁻¹ * X)

/-- Its reflection `Ps(z) = z^{2n} Pz(1/z)`. -/
def Ps (B : Matrix n n ℂ) (c : n) (t : ℂ) : ℂ[X] := reflect (2 * Fintype.card n) (Pz B c t)

variable (B : Matrix n n ℂ) (c : n) (t : ℂ)

theorem eval_Pz (z : ℂ) : eval z (Pz B c t) = RH.OpenEnd.Dop B c (t ^ 2) (t⁻¹ * z) := by
  rw [Pz, eval_comp, eval_mul, eval_C, eval_X, eval_DopPoly]

theorem natDegree_Pz_le : (Pz B c t).natDegree ≤ 2 * Fintype.card n - 1 := by
  refine natDegree_comp_le.trans ?_
  have h1 : (C t⁻¹ * X : ℂ[X]).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
  calc (DopPoly B c (t ^ 2)).natDegree * (C t⁻¹ * X : ℂ[X]).natDegree
      ≤ (2 * Fintype.card n - 1) * 1 := Nat.mul_le_mul (natDegree_DopPoly_le B c _) h1
    _ = 2 * Fintype.card n - 1 := mul_one _

theorem eval_Pz_zero : eval 0 (Pz B c t) = 1 := by
  rw [eval_Pz, mul_zero]
  simp [RH.OpenEnd.Dop]

theorem Pz_ne_zero : Pz B c t ≠ 0 := fun h => by
  have := eval_Pz_zero B c t
  rw [h, eval_zero] at this
  exact zero_ne_one this

theorem Ps_ne_zero : Ps B c t ≠ 0 := by
  rw [Ps, Ne, reflect_eq_zero_iff]
  exact Pz_ne_zero B c t

theorem eval_Ps {w : ℂ} (hw : w ≠ 0) : eval w (Ps B c t) = w ^ (2 * Fintype.card n) * eval w⁻¹ (Pz B c t) := by
  have : Invertible w⁻¹ := invertibleOfNonzero (inv_ne_zero hw)
  have h := eval₂_reflect_mul_pow (RingHom.id ℂ) w⁻¹ (2 * Fintype.card n) (Pz B c t)
    ((natDegree_Pz_le B c t).trans (Nat.sub_le _ _))
  rw [invOf_eq_inv, inv_inv] at h
  change eval w (Ps B c t) * w⁻¹ ^ (2 * Fintype.card n) = eval w⁻¹ (Pz B c t) at h
  rw [← h, mul_comm, mul_assoc, ← mul_pow, inv_mul_cancel₀ hw, one_pow, mul_one]

/-- `Ps(0) = 0`: the reflection of a polynomial of degree below `2n` vanishes at the origin. -/
theorem eval_Ps_zero : eval 0 (Ps B c t) = 0 := by
  rw [← coeff_zero_eq_eval_zero, Ps, coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero]
  refine coeff_eq_zero_of_natDegree_lt ((natDegree_Pz_le B c t).trans_lt ?_)
  have hc : 0 < Fintype.card n := Fintype.card_pos_iff.2 ⟨c⟩
  omega

/-- **The echo is `S = −Ps/Pz`**: every wave of the opened network at `z` has `S · Pz(z) = −Ps(z)`. -/
theorem echo_model {t z S : ℂ} {ψ : n → ℂ} (ht : t ≠ 0) (hz : z ≠ 0)
    (h : RH.OpenEnd.Wave (B - RH.OpenEnd.P c) c t (t * (z + z⁻¹)) z 1 S ψ) :
    S * eval z (Pz B c t) = eval z (-Ps B c t) := by
  have hu : t⁻¹ * z ≠ 0 := mul_ne_zero (inv_ne_zero ht) hz
  have htu : t * (t⁻¹ * z) = z := by field_simp
  have h' : RH.OpenEnd.Wave (B - RH.OpenEnd.P c) c t (t * (t * (t⁻¹ * z) + (t * (t⁻¹ * z))⁻¹)) (t * (t⁻¹ * z)) 1 S ψ := by
    rw [htu]; exact h
  have e := RH.OpenEnd.echo_ihara B c ht hu h'
  have e1 : (t ^ 2 * (t⁻¹ * z) ^ 2) ^ Fintype.card n = z ^ (2 * Fintype.card n) := by
    rw [pow_mul]; congr 1; field_simp
  have e2 : 1 / (t ^ 2 * (t⁻¹ * z)) = t⁻¹ * z⁻¹ := by field_simp
  rw [e1, e2] at e
  rw [eval_Pz, eval_neg, eval_Ps B c t hz, eval_Pz]
  exact e

/-! ## The system of the opened network -/

/-- **The Lax–Phillips system of a network opened into Serre's ray**: scattering by its echo `−Ps/Pz`. -/
def netModel : LaxPhillipsZ RH.GravityLaw.ManyPoints.Mom := model (-Ps B c t) (Pz B c t)

/-- **The eigenvalues are the zeros of the echo in the disc**, for every network. -/
theorem netSpectrum (lam : ℂ) : (netModel B c t).IsEigenZ lam ↔
    ‖lam‖ < 1 ∧ rootMultiplicity (conj lam) (Pz B c t) < rootMultiplicity (conj lam) (Ps B c t) :=
  modelSpectrum_neg (Ps_ne_zero B c t) (Pz_ne_zero B c t) lam

/-- **`λ = 0` is an eigenvalue of every opened network**: the matched junction puts one resonance at infinity. -/
theorem netModel_isEigenZ_zero : (netModel B c t).IsEigenZ 0 := by
  rw [netSpectrum, map_zero]
  refine ⟨by simp, ?_⟩
  rw [rootMultiplicity_eq_zero (by rw [IsRoot, eval_Pz_zero]; exact one_ne_zero)]
  exact (rootMultiplicity_pos (Ps_ne_zero B c t)).2 (eval_Ps_zero B c t)

theorem netModel_K_ne_bot : (netModel B c t).K ≠ ⊥ := by
  obtain ⟨x, hx, hx0, -⟩ := netModel_isEigenZ_zero B c t
  intro h
  rw [h, Submodule.mem_bot] at hx
  exact hx0 hx

/-- **A nonzero eigenvalue is a resonance**: `u = 1/(t λ̄)` is a root of `D_op`, outside the circle `|u| = 1/|t|`. -/
theorem resonance_of_isEigenZ (ht : t ≠ 0) {lam : ℂ} (h : (netModel B c t).IsEigenZ lam) (h0 : lam ≠ 0) :
    RH.OpenEnd.Dop B c (t ^ 2) (t⁻¹ * (conj lam)⁻¹) = 0 ∧ 1 / ‖t‖ < ‖t⁻¹ * (conj lam)⁻¹‖ := by
  rw [netSpectrum] at h
  obtain ⟨hn, hlt⟩ := h
  have hw : conj lam ≠ 0 := by rwa [Ne, map_eq_zero]
  have hroot := (rootMultiplicity_pos (Ps_ne_zero B c t)).1 (lt_of_le_of_lt (Nat.zero_le _) hlt)
  rw [IsRoot, eval_Ps B c t hw, mul_eq_zero] at hroot
  refine ⟨?_, ?_⟩
  · rcases hroot with h1 | h1
    · have hc : 0 < Fintype.card n := Fintype.card_pos_iff.2 ⟨c⟩
      exact absurd ((pow_eq_zero_iff (by omega)).1 h1) hw
    · rwa [eval_Pz] at h1
  · have hl : 0 < ‖lam‖ := norm_pos_iff.2 h0
    have htn : 0 < ‖t‖ := norm_pos_iff.2 ht
    rw [norm_mul, norm_inv, norm_inv, Complex.norm_conj, one_div]
    exact (lt_mul_iff_one_lt_right (inv_pos.2 htn)).2 (one_lt_inv_iff₀.2 ⟨hl, hn⟩)

/-- **A resonance is an eigenvalue**: a root `u` of `D_op` with `|u| > 1/|t|`, whose mirror point `1/(qu)` is not a root, gives
the eigenvalue `λ = conj(1/(tu))`. -/
theorem isEigenZ_of_resonance (ht : t ≠ 0) {u : ℂ} (hu : RH.OpenEnd.Dop B c (t ^ 2) u = 0) (hout : 1 / ‖t‖ < ‖u‖)
    (hmirror : RH.OpenEnd.Dop B c (t ^ 2) (1 / (t ^ 2 * u)) ≠ 0) : (netModel B c t).IsEigenZ (conj (1 / (t * u))) := by
  have htn : 0 < ‖t‖ := norm_pos_iff.2 ht
  have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hout; exact absurd hout (not_lt.2 (by positivity))
  have hw : (1 / (t * u)) ≠ 0 := one_div_ne_zero (mul_ne_zero ht hu0)
  rw [netSpectrum, Complex.conj_conj]
  refine ⟨?_, ?_⟩
  · rw [Complex.norm_conj, norm_div, norm_one, norm_mul]
    rw [div_lt_iff₀ htn] at hout
    rw [div_lt_one (by positivity)]
    linarith
  · have hB : ¬ IsRoot (Pz B c t) (1 / (t * u)) := by
      rw [IsRoot, eval_Pz]
      convert hmirror using 2
      field_simp
    have hA : IsRoot (Ps B c t) (1 / (t * u)) := by
      rw [IsRoot, eval_Ps B c t hw, eval_Pz]
      have e : t⁻¹ * (1 / (t * u))⁻¹ = u := by field_simp
      rw [e, hu, mul_zero]
    rw [rootMultiplicity_eq_zero hB]
    exact (rootMultiplicity_pos (Ps_ne_zero B c t)).2 hA

end RH.WaveSystem.TrackJ2
