import Vendor.Whole.Jan01.LightVortex.FourSpace
import Vendor.Whole.Dec29.LehmerMahler.Salem

/-!
# Four dimensions as a shadow: the step of `E₈ ⊕ U` on a leaf of four dimensions is a return, and one ray of light in the leaf fills all ten

Tom, 2027-01-01: "and the shsoa nad projection can you fucking serach and read"; 2026-12-27: "4d is the projection into time". The lattice `E₈ ⊕ U` has ten dimensions and one time. Its Coxeter step `coxStar` has Lehmer's polynomial (`RH.PlaneJoins.coxStar_charpoly`), and that polynomial has one scale, Lehmer's number `λ`, and four turns (`RH.LehmerMahler.lehmer_factor`).
Boyle and Mygdalas (arXiv:2601.07769, §IV.D.2 and §V.A.1) take the plane of the scale and the plane of one turn together: a leaf of four dimensions, `3 + 1`, wound in the torus of ten.

* **`lehmer_degree`**: no polynomial over `ℚ` of degree below ten vanishes at a root of Lehmer's, except zero. Proved from the quintic of `μ + 1/μ` (irreducible, by its residue at `2`) and the sign of `A² + yAB + B²` for `|y| < 2`.
* **`leaf`**: for each of the four turns `y = 2 cos x` there is a linear map `E` from the events `(t, x, y, z)` into the ten dimensions with
  1. the form of `E₈ ⊕ U` on the leaf is minus the interval of the event: the leaf is four-dimensional space-time, with its metric;
  2. the step of `E₈ ⊕ U` on the leaf is the Lorentz map `boost (log λ + i x)`: a scale and a turn, **a return**, the same kind of motion as that of a prime (`curve_moves`);
  3. the leaf meets the lattice at zero only: it never closes;
  4. no whole-number combination of the ten coordinates vanishes on the ray of light `E (1, 0, 0, 1)`.
* **`ray_fills`**: so one ray of light in the four dimensions comes near every point of the torus of ten, at late times. And its ten rates are those of a horizon of a vacuum hole (`ray_hole`).
* **`leaf_torus`**: the turn of the leaf never closes, so its return is a torus, as at an ordinary prime.
* **`leaf_dimension`**: a leaf with the scale and `m ≥ 1` of the turns has `2 + 2m` dimensions, and gravity allows `m = 1` only. This is why four.
* **`colours_close`**: the other projection of the tree, the average over triality (`RH.ColourTime.avg_eq`), lands on four directions that are roots: that one closes. So the two candidates for "the projection into time" are different in kind: the average is a crystal, the leaf is not.

**What it teaches.** An observer in the leaf sees flat space-time of four dimensions without end. The ten are there, as the places of the phases, and one ray of light visits them all. A prime has the same motion, with `log p` for `log λ` and `2θ_p` for `x`.

**Triviality check.** The splitting is Boyle and Mygdalas's; the numbers are Lehmer's. The work is the degree, the sign of the form on each plane and that one null vector already has ten independent coordinates, which their text says of the whole leaf without proof.

**Not here.** That our space-time is this leaf is their proposal and Tom's, and it is not derived. Which of the four turns. A relation between `λ` and any prime.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Filter Topology Set Polynomial Matrix RH.PenroseSky RH.PlaneJoins RH.LehmerMahler
open scoped ComplexConjugate

/-! ## 1. Lehmer's numbers have degree ten -/

/-- The quintic of `μ + 1/μ`. -/
def quint (R : Type*) [CommRing R] : R[X] := X ^ 5 + X ^ 4 - 5 * X ^ 3 - 5 * X ^ 2 + 4 * X + 3

theorem quint_monic (R : Type*) [CommRing R] [Nontrivial R] : (quint R).Monic := by unfold quint; monicity!

theorem quint_deg (R : Type*) [CommRing R] [Nontrivial R] : (quint R).natDegree = 5 := by unfold quint; compute_degree!

theorem quint_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : (quint R).map f = quint S := by simp [quint]

theorem quint_two : quint (ZMod 2) = X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    rw [← map_ofNat C 2, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, C_0]
  unfold quint
  linear_combination (-3 * X ^ 3 - 3 * X ^ 2 + 2 * X + 1) * h2

theorem quint_irreducible : Irreducible (quint ℚ) := by
  have h2 : Irreducible (quint (ZMod 2)) := by
    have hne : quint (ZMod 2) ≠ 1 := fun h => by have := quint_deg (ZMod 2); rw [h, natDegree_one] at this; omega
    rw [(quint_monic _).irreducible_iff_lt_natDegree_lt hne]
    intro q hq hd hdv
    rw [quint_deg, Finset.mem_Ioc] at hd
    have noroot : ∀ a : ZMod 2, (quint (ZMod 2)).eval a ≠ 0 := by
      intro a
      rw [quint_two]
      simp only [eval_add, eval_pow, eval_X, eval_one]
      revert a; decide
    have noroot' : ∀ a : ZMod 2, q.eval a ≠ 0 := fun a h => by
      obtain ⟨r, hr⟩ := hdv
      exact noroot a (by rw [hr, eval_mul, h, zero_mul])
    have hq' : q = X ^ 2 + X + 1 := by
      have e := q.as_sum_range_C_mul_X_pow
      have h12 : q.natDegree = 1 ∨ q.natDegree = 2 := by omega
      rcases h12 with h | h
      · rw [h] at e
        have hl : q.coeff 1 = 1 := h ▸ hq.coeff_natDegree
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, hl] at e
        exfalso
        refine noroot' (q.coeff 0) ?_
        rw [e]
        simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_zero, coeff_add, coeff_C_mul, coeff_X_pow, coeff_zero]
        generalize q.coeff 0 = a
        revert a; decide
      · rw [h] at e
        have hl : q.coeff 2 = 1 := by have := hq.coeff_natDegree; simpa only [h] using this
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, hl] at e
        have h0 := noroot' 0
        have h1 := noroot' 1
        rw [e] at h0 h1
        simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_zero] at h0 h1
        have k : ∀ a b : ZMod 2, 0 + a * 0 ^ 0 + b * 0 ^ 1 + 1 * 0 ^ 2 ≠ 0 → 0 + a * 1 ^ 0 + b * 1 ^ 1 + 1 * 1 ^ 2 ≠ 0 → a = 1 ∧ b = 1 := by decide
        obtain ⟨k0, k1⟩ := k _ _ h0 h1
        rw [e, k0, k1]; simp; ring
    have hX : q ∣ X := by
      have h3 : q ∣ quint (ZMod 2) - q * (X ^ 3 + 1) := dvd_sub hdv (dvd_mul_right _ _)
      have h4 : quint (ZMod 2) - q * (X ^ 3 + 1) = -X := by rw [quint_two, hq']; ring
      rw [h4] at h3
      exact (dvd_neg).1 h3
    have h5 := natDegree_le_of_dvd hX X_ne_zero
    rw [natDegree_X] at h5
    have h6 : q.natDegree = 2 := by rw [hq']; compute_degree!
    omega
  have hz : Irreducible (quint ℤ) := Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ (quint_monic ℤ) (by rw [quint_map]; exact h2)
  have h := (quint_monic ℤ).irreducible_iff_irreducible_map_fraction_map (K := ℚ) |>.1 hz
  rwa [quint_map] at h

theorem aeval_quint (a : ℝ) : aeval a (quint ℚ) = T a := by
  simp only [quint, T, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]

/-- What vanishes at one root of the quintic vanishes at every root. -/
theorem quint_transfer {a b : ℝ} (ha : T a = 0) (hb : T b = 0) {g : ℚ[X]} (h : aeval a g = 0) : aeval b g = 0 := by
  have hm := minpoly.eq_of_irreducible_of_monic quint_irreducible (x := a) (by rw [aeval_quint, ha]) (quint_monic ℚ)
  obtain ⟨r, hr⟩ := minpoly.dvd ℚ a h
  rw [hr, ← hm, map_mul, aeval_quint, hb, zero_mul]

/-- A polynomial in `μ` is `A(μ + 1/μ) + B(μ + 1/μ) μ`. -/
theorem halves (g : ℚ[X]) : ∃ A B : ℚ[X], ∀ μ : ℂ, μ ≠ 0 → aeval μ g = aeval (μ + μ⁻¹) A + aeval (μ + μ⁻¹) B * μ := by
  have hpow : ∀ n : ℕ, ∃ A B : ℚ[X], ∀ μ : ℂ, μ ≠ 0 → μ ^ n = aeval (μ + μ⁻¹) A + aeval (μ + μ⁻¹) B * μ := fun n => by
    induction n with
    | zero => exact ⟨1, 0, fun μ _ => by simp⟩
    | succ n ih =>
      obtain ⟨A, B, h⟩ := ih
      refine ⟨-B, A + X * B, fun μ hμ => ?_⟩
      rw [pow_succ, h μ hμ]
      simp only [map_neg, map_add, map_mul, aeval_X]
      field_simp
      ring
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A, B, h⟩ := hp
    obtain ⟨A', B', h'⟩ := hq
    exact ⟨A + A', B + B', fun μ hμ => by rw [map_add, h μ hμ, h' μ hμ, map_add, map_add]; ring⟩
  | monomial n a =>
    obtain ⟨A, B, h⟩ := hpow n
    exact ⟨C a * A, C a * B, fun μ hμ => by rw [aeval_monomial, h μ hμ, map_mul, map_mul, aeval_C]; ring⟩

/-- A root of Lehmer's polynomial, by the root `a` of the quintic that it has: `μ + 1/μ = a`. -/
def Over (μ : ℂ) (a : ℝ) : Prop := μ ≠ 0 ∧ μ + μ⁻¹ = a

theorem real_part (a : ℝ) (g : ℚ[X]) : aeval (a : ℂ) g = ((aeval a g : ℝ) : ℂ) := by
  have := aeval_algebraMap_apply ℂ a g
  simpa using this

/-- **What vanishes at one root of Lehmer's polynomial vanishes at all of them.** -/
theorem one_root_all {μ ν : ℂ} {a b : ℝ} (hμ : Over μ a) (hν : Over ν b) (ha : T a = 0) (hb : T b = 0) {g : ℚ[X]} (h : aeval μ g = 0) : aeval ν g = 0 := by
  obtain ⟨A, B, hAB⟩ := halves g
  have h1 := hAB μ hμ.1
  rw [h, hμ.2, real_part, real_part] at h1
  -- the norm of the pair vanishes at `a`, so at `y₁`, where it is a positive form
  have hq : μ ^ 2 - a * μ + 1 = 0 := by rw [← hμ.2]; have := hμ.1; field_simp; ring
  have hP : aeval a (A ^ 2 + X * A * B + B ^ 2) = 0 := by
    have h2 : (((aeval a A) ^ 2 + a * aeval a A * aeval a B + (aeval a B) ^ 2 : ℝ) : ℂ) = 0 := by
      push_cast
      have h3 : ((aeval a A : ℝ) : ℂ) = -((aeval a B : ℝ) : ℂ) * μ := by linear_combination -h1
      rw [h3]
      linear_combination ((aeval a B : ℝ) : ℂ) ^ 2 * hq
    simpa using (show (aeval a A) ^ 2 + a * aeval a A * aeval a B + (aeval a B) ^ 2 = 0 by exact_mod_cast h2)
  have h4 := quint_transfer ha y1_spec.2 hP
  simp only [map_add, map_mul, map_pow, aeval_X] at h4
  have hy := y1_sq
  obtain ⟨u, hu⟩ : ∃ u, u = aeval y1 A := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = aeval y1 B := ⟨_, rfl⟩
  rw [← hu, ← hv] at h4
  have hv0 : v = 0 := by
    have h5 : (2 * u + y1 * v) ^ 2 + (4 - y1 ^ 2) * v ^ 2 = 0 := by linear_combination 4 * h4
    have h6 : (4 - y1 ^ 2) * v ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg (2 * u + y1 * v)]) (mul_nonneg (by linarith) (sq_nonneg v))
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h6).resolve_left (by linarith))
  have hu0 : u = 0 := by rw [hv0] at h4; simpa using h4
  rw [hAB ν hν.1, hν.2, real_part, real_part, quint_transfer y1_spec.2 hb (hu.symm.trans hu0), quint_transfer y1_spec.2 hb (hv.symm.trans hv0)]
  simp

/-- The five roots of the quintic. -/
def ys : Fin 5 → ℝ := ![y0, y1, y2, y3, y4]

theorem ys_root (i : Fin 5) : T (ys i) = 0 := by
  fin_cases i
  exacts [y0_spec.2, y1_spec.2, y2_spec.2, y3_spec.2, y4_spec.2]

theorem ys_inj : Function.Injective ys := by
  have a0 := y0_spec.1; have a1 := y1_spec.1; have a2 := y2_spec.1; have a3 := y3_spec.1; have a4 := y4_spec.1
  simp only [mem_Ioo] at a0 a1 a2 a3 a4
  have h : StrictAnti ys := by
    refine Fin.strictAnti_iff_succ_lt.2 fun i => ?_
    fin_cases i <;> simp [ys] <;> linarith
  exact h.injective

theorem ys_sq (i : Fin 5) : ys i ^ 2 ≠ 4 := by
  have h0 := y0_gt_two
  fin_cases i
  · show y0 ^ 2 ≠ 4; nlinarith
  exacts [y1_sq.ne, y2_sq.ne, y3_sq.ne, y4_sq.ne]

theorem over_exists (a : ℝ) : ∃ μ, Over μ a := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((a : ℂ) ^ 2 - 4) (n := 2) (by norm_num)
  have h : ((a + s) / 2) * ((a - s) / 2) = (1 : ℂ) := by linear_combination -hs / 4
  have h0 : ((a : ℂ) + s) / 2 ≠ 0 := left_ne_zero_of_mul (by rw [h]; exact one_ne_zero)
  refine ⟨(a + s) / 2, h0, ?_⟩
  rw [inv_eq_of_mul_eq_one_right h]; ring

/-- **The degree is ten**: no rational polynomial of degree below ten, but zero, vanishes at a root of Lehmer's polynomial. -/
theorem lehmer_degree {μ : ℂ} {a : ℝ} (hμ : Over μ a) (ha : T a = 0) {g : ℚ[X]} (hd : g.natDegree < 10) (h : aeval μ g = 0) : g = 0 := by
  choose r hr using fun i : Fin 5 => over_exists (ys i)
  have hinv : ∀ i, Over (r i)⁻¹ (ys i) := fun i => ⟨inv_ne_zero (hr i).1, by rw [inv_inv, add_comm]; exact (hr i).2⟩
  let f : Fin 5 × Bool → ℂ := fun z => if z.2 then r z.1 else (r z.1)⁻¹
  have hf : ∀ z, Over (f z) (ys z.1) := by
    rintro ⟨i, _ | _⟩
    exacts [hinv i, hr i]
  have finj : Function.Injective f := by
    rintro ⟨i, b⟩ ⟨j, c⟩ hij
    have h1 := (hf (i, b)).2
    rw [hij, (hf (j, c)).2] at h1
    obtain rfl : j = i := ys_inj (by exact_mod_cast h1)
    have hne : r j ≠ (r j)⁻¹ := fun e => by
      have h2 := (hr j).2
      have h3 : r j * r j = 1 := by nth_rewrite 2 [e]; exact mul_inv_cancel₀ (hr j).1
      rw [← e] at h2
      refine ys_sq j ?_
      have h4 : ((ys j : ℝ) : ℂ) ^ 2 = 4 := by rw [← h2]; linear_combination 4 * h3
      exact_mod_cast h4
    rcases b with _ | _ <;> rcases c with _ | _
    · rfl
    · exact absurd hij.symm hne
    · exact absurd hij hne
    · rfl
  have h0 : g.map (algebraMap ℚ ℂ) = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ finj (fun z => ?_) ?_
    · rw [eval_map_algebraMap]; exact one_root_all hμ (hf z) ha (ys_root _) h
    · rw [natDegree_map]; simpa using hd
  exact (Polynomial.map_eq_zero _).1 h0

/-! ## 2. The step and the form, over any field -/

section Field

variable (K : Type*) [Field K]

/-- The step of `E₈ ⊕ U`. -/
def stepM : Matrix (Fin 10) (Fin 10) K := coxStar.map (Int.cast : ℤ → K)

/-- Its form. -/
def formG : Matrix (Fin 10) (Fin 10) K := starG.map (Int.cast : ℤ → K)

variable {K}

/-- The pairing of `E₈ ⊕ U`. -/
def pr (v w : Fin 10 → K) : K := v ⬝ᵥ (formG K *ᵥ w)

theorem map_int_mul (A B : Matrix (Fin 10) (Fin 10) ℤ) : (A * B).map (Int.cast : ℤ → K) = A.map (Int.cast : ℤ → K) * B.map (Int.cast : ℤ → K) := by
  ext i j; simp [Matrix.mul_apply]

theorem pr_step (v w : Fin 10 → K) : pr (stepM K *ᵥ v) (stepM K *ᵥ w) = pr v w := by
  have h : (stepM K)ᵀ * formG K * stepM K = formG K := by
    have := congrArg (fun A : Matrix (Fin 10) (Fin 10) ℤ => A.map (Int.cast : ℤ → K)) coxStar_isometry
    simpa [map_int_mul, stepM, formG, Matrix.transpose_map] using this
  rw [pr, pr, ← vecMul_transpose (stepM K) v, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h]

theorem pr_add_left (u v w : Fin 10 → K) : pr (u + v) w = pr u w + pr v w := add_dotProduct _ _ _
theorem pr_smul_left (c : K) (v w : Fin 10 → K) : pr (c • v) w = c * pr v w := smul_dotProduct _ _ _
theorem pr_symm (v w : Fin 10 → K) : pr v w = pr w v := by
  have h : (formG K)ᵀ = formG K := by rw [formG, ← Matrix.transpose_map, starG_transpose]
  rw [pr, pr, dotProduct_mulVec, ← mulVec_transpose, h, dotProduct_comm]
theorem pr_add_right (u v w : Fin 10 → K) : pr u (v + w) = pr u v + pr u w := by rw [pr_symm, pr_add_left, pr_symm v, pr_symm w]
theorem pr_smul_right (c : K) (v w : Fin 10 → K) : pr v (c • w) = c * pr v w := by rw [pr_symm, pr_smul_left, pr_symm w]

/-- Two eigenvectors pair to zero unless their numbers are inverse. -/
theorem pr_eigen {v w : Fin 10 → K} {μ ν : K} (hv : stepM K *ᵥ v = μ • v) (hw : stepM K *ᵥ w = ν • w) (h : μ * ν ≠ 1) : pr v w = 0 := by
  have h1 := pr_step v w
  rw [hv, hw, pr_smul_left, pr_smul_right] at h1
  have h2 : (μ * ν - 1) * pr v w = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 h)

/-- At each root of Lehmer's polynomial there is an eigenvector. -/
theorem eigen_exists {μ : K} (h : μ ^ 10 + μ ^ 9 - μ ^ 7 - μ ^ 6 - μ ^ 5 - μ ^ 4 - μ ^ 3 + μ + 1 = 0) : ∃ v : Fin 10 → K, v ≠ 0 ∧ stepM K *ᵥ v = μ • v := by
  have hdet : (Matrix.scalar (Fin 10) μ - stepM K).det = 0 := by
    rw [← Matrix.eval_charpoly]
    have e : stepM K = (Int.castRingHom K).mapMatrix coxStar := rfl
    rw [e, RingHom.mapMatrix_apply, Matrix.charpoly_map, coxStar_charpoly]
    simpa [lehmerPoly] using h
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at hv0
  rw [← hv0]
  funext i
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

end Field

/-! ## 3. One eigenvector has ten independent coordinates -/

theorem over_lehmer {μ : ℂ} {a : ℝ} (hμ : Over μ a) (ha : T a = 0) : μ ^ 10 + μ ^ 9 - μ ^ 7 - μ ^ 6 - μ ^ 5 - μ ^ 4 - μ ^ 3 + μ + 1 = 0 := by
  rw [← eval_Lc, eval_lehmer hμ.1, hμ.2, eval_TP_real, ha]; simp

theorem over_inv {μ : ℂ} {a : ℝ} (hμ : Over μ a) : Over μ⁻¹ a := ⟨inv_ne_zero hμ.1, by rw [inv_inv, add_comm]; exact hμ.2⟩

/-- **No whole-number combination of the ten coordinates of an eigenvector of the step vanishes.** -/
theorem eigen_free {μ : ℂ} {a : ℝ} (hμ : Over μ a) (ha : T a = 0) {v : Fin 10 → ℂ} (hv : v ≠ 0) (he : stepM ℂ *ᵥ v = μ • v) (k : Fin 10 → ℤ) (hk : ∑ i, (k i : ℂ) * v i = 0) : k = 0 := by
  -- the covector of `v`, on the cyclic basis
  have hG : ∀ w : Fin 10 → ℂ, pr v (stepM ℂ *ᵥ w) = μ⁻¹ * pr v w := fun w => by
    have h1 := pr_step v w
    rw [he, pr_smul_left] at h1
    rw [← h1, inv_mul_cancel_left₀ hμ.1]
  have hpow : ∀ (n : ℕ) (w : Fin 10 → ℂ), pr v (stepM ℂ ^ n *ᵥ w) = μ⁻¹ ^ n * pr v w := fun n => by
    induction n with
    | zero => intro w; simp
    | succ n ih => intro w; rw [pow_succ, ← mulVec_mulVec, ih, hG]; ring
  have hcast : ∀ A B : Matrix (Fin 10) (Fin 10) ℤ, A * B = 1 → A.map (Int.cast : ℤ → ℂ) * B.map (Int.cast : ℤ → ℂ) = 1 := fun A B h => by rw [← map_int_mul, h]; ext i j; simp [Matrix.one_apply]
  have hKK : krylov * krylovInv = 1 := mul_eq_one_comm.1 krylovInv_mul
  let c : Fin 10 → ℤ := krylovInv *ᵥ (starGInv *ᵥ k)
  have hkc : k = starG *ᵥ (krylov *ᵥ c) := by
    simp only [c, mulVec_mulVec]
    rw [← Matrix.mul_assoc krylov, hKK, Matrix.one_mul, starG_unimodular.1, one_mulVec]
  have hkC : (fun i => (k i : ℂ)) = formG ℂ *ᵥ (krylov.map (Int.cast : ℤ → ℂ) *ᵥ fun i => (c i : ℂ)) := by
    funext i
    rw [mulVec_mulVec, formG, ← map_int_mul]
    have h1 := congrFun hkc i
    rw [mulVec_mulVec] at h1
    rw [h1]
    simp [mulVec, dotProduct]
  have hcol : krylov.map (Int.cast : ℤ → ℂ) *ᵥ (fun i => (c i : ℂ)) = ∑ j : Fin 10, (c j : ℂ) • (stepM ℂ ^ (j : ℕ) *ᵥ Pi.single 0 1) := by
    funext i
    rw [Finset.sum_apply]
    simp only [mulVec, dotProduct, Matrix.map_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : stepM ℂ ^ (j : ℕ) = (coxStar ^ (j : ℕ)).map (Int.cast : ℤ → ℂ) := by
      have := map_pow ((Int.castRingHom ℂ).mapMatrix (m := Fin 10)) coxStar (j : ℕ)
      simpa [stepM] using this.symm
    rw [Pi.smul_apply, e, smul_eq_mul]
    simp [krylov, mul_comm]
  have hsum : ∀ (d : Fin 10 → ℂ) (V : Fin 10 → Fin 10 → ℂ), pr v (∑ j, d j • V j) = ∑ j, d j * pr v (V j) := fun d V => by
    simp only [pr, mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hzero : (∑ j : Fin 10, (c j : ℂ) * μ⁻¹ ^ (j : ℕ)) * pr v (Pi.single 0 1) = 0 := by
    have h1 : ∑ i, (k i : ℂ) * v i = v ⬝ᵥ fun i => (k i : ℂ) := by rw [dotProduct]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1, hkC, hcol] at hk
    have h2 := (hsum (fun j => (c j : ℂ)) fun j => stepM ℂ ^ (j : ℕ) *ᵥ Pi.single 0 1).symm.trans hk
    simp only [hpow] at h2
    rw [← h2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hne : pr v (Pi.single 0 1) ≠ 0 := fun h0 => by
    -- then `v` pairs to zero with everything
    have hall : ∀ w : Fin 10 → ℂ, pr v w = 0 := fun w => by
      have e : w = ∑ j : Fin 10, (krylovInv.map (Int.cast : ℤ → ℂ) *ᵥ w) j • (stepM ℂ ^ (j : ℕ) *ᵥ Pi.single 0 1) := by
        conv_lhs => rw [← one_mulVec w, ← hcast _ _ hKK, ← mulVec_mulVec]
        generalize krylovInv.map (Int.cast : ℤ → ℂ) *ᵥ w = d
        funext i
        rw [Finset.sum_apply]
        simp only [mulVec, dotProduct, Matrix.map_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        have e : stepM ℂ ^ (j : ℕ) = (coxStar ^ (j : ℕ)).map (Int.cast : ℤ → ℂ) := by
          have := map_pow ((Int.castRingHom ℂ).mapMatrix (m := Fin 10)) coxStar (j : ℕ)
          simpa [stepM] using this.symm
        rw [Pi.smul_apply, e, smul_eq_mul]
        simp [krylov, mul_comm]
      rw [e, hsum]
      exact Finset.sum_eq_zero fun j _ => by rw [hpow, h0, mul_zero, mul_zero]
    refine hv (funext fun i => ?_)
    have h1 := hall (starGInv.map (Int.cast : ℤ → ℂ) *ᵥ Pi.single i 1)
    rw [pr, mulVec_mulVec, formG, hcast _ _ starG_unimodular.1, one_mulVec] at h1
    simpa using h1
  have hg := (mul_eq_zero.1 hzero).resolve_right hne
  let g : ℚ[X] := ∑ j : Fin 10, C (c j : ℚ) * X ^ (j : ℕ)
  have hg0 : g = 0 := by
    refine lehmer_degree (over_inv hμ) ha ?_ ?_
    · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := 9) _ _ fun j _ => ?_) (by norm_num)
      exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · rw [← hg]; simp [g]
  have hc : c = 0 := funext fun j => by
    have h1 := congrArg (fun q : ℚ[X] => q.coeff j) hg0
    simp only [g, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at h1
    rw [Finset.sum_eq_single j] at h1
    · simpa using h1
    · intro i _ hij; rw [if_neg (fun e => hij (Fin.ext e.symm)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hkc, hc, mulVec_zero, mulVec_zero]

/-! ## 4. The leaf -/

/-- On the vectors with no part at the centre of the star the form is a sum of squares. -/
theorem pr_flat {w : Fin 10 → ℝ} (h : w 9 = 0) : pr w w = 2 * w 0 ^ 2 + (w 1 ^ 2 + (w 1 - w 2) ^ 2 + w 2 ^ 2) + (w 3 ^ 2 + (w 3 - w 4) ^ 2 + (w 4 - w 5) ^ 2 + (w 5 - w 6) ^ 2 + (w 6 - w 7) ^ 2 + (w 7 - w 8) ^ 2 + w 8 ^ 2) := by
  simp [pr, formG, starG, dotProduct, mulVec, Fin.sum_univ_succ]
  simp only [h]
  ring

theorem flat_nonneg {w : Fin 10 → ℝ} (h : w 9 = 0) : 0 ≤ pr w w := by rw [pr_flat h]; positivity

theorem flat_zero {w : Fin 10 → ℝ} (h : w 9 = 0) (h0 : pr w w = 0) : w = 0 := by
  rw [pr_flat h] at h0
  have s := fun x : ℝ => sq_nonneg x
  have z : ∀ x : ℝ, x ^ 2 ≤ 0 → x = 0 := fun x hx => pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hx (s x))
  have h_0 : w 0 = 0 := z _ (by nlinarith [s (w 0), s (w 1), s (w 1 - w 2), s (w 2), s (w 3), s (w 3 - w 4), s (w 4 - w 5), s (w 5 - w 6), s (w 6 - w 7), s (w 7 - w 8), s (w 8)])
  have h_1 : w 1 = 0 := z _ (by nlinarith [s (w 0), s (w 1), s (w 1 - w 2), s (w 2), s (w 3), s (w 3 - w 4), s (w 4 - w 5), s (w 5 - w 6), s (w 6 - w 7), s (w 7 - w 8), s (w 8)])
  have h_2 : w 2 = 0 := z _ (by nlinarith [s (w 0), s (w 1), s (w 1 - w 2), s (w 2), s (w 3), s (w 3 - w 4), s (w 4 - w 5), s (w 5 - w 6), s (w 6 - w 7), s (w 7 - w 8), s (w 8)])
  have h_3 : w 3 = 0 := z _ (by nlinarith [s (w 0), s (w 1), s (w 1 - w 2), s (w 2), s (w 3), s (w 3 - w 4), s (w 4 - w 5), s (w 5 - w 6), s (w 6 - w 7), s (w 7 - w 8), s (w 8)])
  have h_4 : w 3 - w 4 = 0 := z _ (by nlinarith [s (w 0), s (w 1), s (w 1 - w 2), s (w 2), s (w 3), s (w 3 - w 4), s (w 4 - w 5), s (w 5 - w 6), s (w 6 - w 7), s (w 7 - w 8), s (w 8)])
  have h_5 : w 4 - w 5 = 0 := z _ (by nlinarith [s (w 0), s (w 1), s (w 1 - w 2), s (w 2), s (w 3), s (w 3 - w 4), s (w 4 - w 5), s (w 5 - w 6), s (w 6 - w 7), s (w 7 - w 8), s (w 8)])
  have h_6 : w 5 - w 6 = 0 := z _ (by nlinarith [s (w 0), s (w 1), s (w 1 - w 2), s (w 2), s (w 3), s (w 3 - w 4), s (w 4 - w 5), s (w 5 - w 6), s (w 6 - w 7), s (w 7 - w 8), s (w 8)])
  have h_7 : w 6 - w 7 = 0 := z _ (by nlinarith [s (w 0), s (w 1), s (w 1 - w 2), s (w 2), s (w 3), s (w 3 - w 4), s (w 4 - w 5), s (w 5 - w 6), s (w 6 - w 7), s (w 7 - w 8), s (w 8)])
  have h_8 : w 8 = 0 := z _ (by nlinarith [s (w 0), s (w 1), s (w 1 - w 2), s (w 2), s (w 3), s (w 3 - w 4), s (w 4 - w 5), s (w 5 - w 6), s (w 6 - w 7), s (w 7 - w 8), s (w 8)])
  funext i
  fin_cases i
  · exact h_0
  · exact h_1
  · exact h_2
  · exact h_3
  · show w 4 = 0; linarith
  · show w 5 = 0; linarith
  · show w 6 = 0; linarith
  · show w 7 = 0; linarith
  · exact h_8
  · exact h

/-- A real vector among the complex ones. -/
def up (v : Fin 10 → ℝ) : Fin 10 → ℂ := fun i => (v i : ℂ)

theorem up_step (v : Fin 10 → ℝ) : stepM ℂ *ᵥ up v = up (stepM ℝ *ᵥ v) := by
  funext i; simp [up, stepM, mulVec, dotProduct]

theorem up_pr (v w : Fin 10 → ℝ) : pr (up v) (up w) = ((pr v w : ℝ) : ℂ) := by
  simp [up, pr, formG, mulVec, dotProduct]

theorem up_zero {v : Fin 10 → ℝ} (h : up v = 0) : v = 0 := funext fun i => by simpa [up] using congrFun h i

/-- **A real eigenvector of the step has rates with no relation.** -/
theorem real_free {μ a : ℝ} (hμ : Over (μ : ℂ) a) (ha : T a = 0) {v : Fin 10 → ℝ} (hv : v ≠ 0) (he : stepM ℝ *ᵥ v = μ • v) : Free v := fun k hk =>
  eigen_free hμ ha (v := up v) (fun h => hv (up_zero h)) (by rw [up_step, he]; funext i; simp [up]) k (by
    have := congrArg (fun r : ℝ => (r : ℂ)) hk
    simpa [up] using this)

theorem lam_pos : 0 < lehmerNumber := one_pos.trans one_lt_lehmerNumber

theorem over_lam : Over (lehmerNumber : ℂ) y0 := by
  refine ⟨by exact_mod_cast lam_pos.ne', ?_⟩
  have h : lehmerNumber + lehmerNumber⁻¹ = y0 := by
    rw [lehmerNumber, big_inv y0_gt_two, big]; ring
  exact_mod_cast h

theorem over_turn {x y : ℝ} (h : 2 * Real.cos x = y) : Over (Complex.exp (x * Complex.I)) y := by
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  rw [← Complex.exp_neg, ← h]
  push_cast
  rw [Complex.cos]; ring_nf

/-- The Lorentz map with the scale `η` and the turn `x`, on `(t, x, y, z)`. -/
def lor (η x : ℝ) (X : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![Real.cosh η * X 0 + Real.sinh η * X 3, Real.cos x * X 1 - Real.sin x * X 2, Real.sin x * X 1 + Real.cos x * X 2, Real.sinh η * X 0 + Real.cosh η * X 3]

/-- It is the motion `boost (η + ix)` of the events: the return of scale `η` and turn `x`. -/
theorem lor_is_boost (η x : ℝ) (X : Fin 4 → ℝ) : move (boost (η + Complex.I * x)) (event (X 0) (X 1) (X 2) (X 3)) = event (lor η x X 0) (lor η x X 1) (lor η x X 2) (lor η x X 3) := boost_event _ _ _ _ _ _

/-- Four vectors wind the events into ten dimensions: two along light, two across. -/
def wind (u w p q : Fin 10 → ℝ) (X : Fin 4 → ℝ) : Fin 10 → ℝ := (X 0 + X 3) • u + (X 0 - X 3) • w + X 1 • p + X 2 • q

set_option maxHeartbeats 1600000 in
/-- **The leaf.** For each of the four turns `y = 2 cos x` of Lehmer's polynomial, space-time of four dimensions lies in the ten of `E₈ ⊕ U`: with its own metric, moved by the step as by the Lorentz map of scale `log λ` and turn `x`, meeting the lattice at zero only, and with a ray of light whose ten rates have no relation. -/
theorem leaf {y : ℝ} (hT : T y = 0) (hy : y ^ 2 < 4) : ∃ (x : ℝ) (u w p q : Fin 10 → ℝ), 2 * Real.cos x = y ∧
    (∀ X, pr (wind u w p q X) (wind u w p q X) = -(X 0 ^ 2 - X 1 ^ 2 - X 2 ^ 2 - X 3 ^ 2)) ∧
    (∀ X, stepM ℝ *ᵥ wind u w p q X = wind u w p q (lor (Real.log lehmerNumber) x X)) ∧
    (∀ (X : Fin 4 → ℝ) (n : Fin 10 → ℤ), (wind u w p q X = fun i => (n i : ℝ)) → X = 0) ∧ Free (wind u w p q ![1, 0, 0, 1]) := by
  have l1 := one_lt_lehmerNumber
  have l0 := lam_pos
  have li : (lehmerNumber)⁻¹ < 1 := inv_lt_one_of_one_lt₀ l1
  obtain ⟨L, hL⟩ : ∃ L, L = lehmerNumber := ⟨_, rfl⟩
  have hoL : Over (L : ℂ) y0 := by rw [hL]; exact over_lam
  have hoL' : Over ((L⁻¹ : ℝ) : ℂ) y0 := by rw [Complex.ofReal_inv]; exact over_inv hoL
  rw [← hL] at l1 l0 li ⊢
  have rt : ∀ {m : ℝ}, Over (m : ℂ) y0 → m ^ 10 + m ^ 9 - m ^ 7 - m ^ 6 - m ^ 5 - m ^ 4 - m ^ 3 + m + 1 = 0 := fun h => by exact_mod_cast over_lehmer h y0_spec.2
  obtain ⟨x, hx⟩ : ∃ x, 2 * Real.cos x = y := by
    have h2 := abs_lt_of_sq_lt_sq (show y ^ 2 < 2 ^ 2 by norm_num; exact hy) two_pos.le
    have h3 := abs_lt.1 h2
    exact ⟨Real.arccos (y / 2), by rw [Real.cos_arccos (by linarith) (by linarith)]; ring⟩
  have hoN := over_turn hx
  obtain ⟨N, hN⟩ : ∃ N, N = Complex.exp (x * Complex.I) := ⟨_, rfl⟩
  have nN : ‖N‖ = 1 := by rw [hN]; exact Complex.norm_exp_ofReal_mul_I x
  rw [← hN] at hoN
  obtain ⟨u, hu, eu⟩ := eigen_exists (K := ℝ) (rt hoL)
  obtain ⟨w, hw, ew⟩ := eigen_exists (K := ℝ) (rt hoL')
  obtain ⟨ζ, hζ, eζ⟩ := eigen_exists (K := ℂ) (over_lehmer hoN hT)
  have fu : Free u := real_free hoL y0_spec.2 hu eu
  have u9 : u 9 ≠ 0 := fun h => by
    have := fu (Pi.single 9 1) (by simp [Pi.single_apply, h])
    simpa using congrFun this 9
  -- the two rays of light
  have uu : pr u u = 0 := pr_eigen eu eu (by nlinarith)
  have ww : pr w w = 0 := pr_eigen ew ew (by have : 0 < L⁻¹ := by positivity
                                             nlinarith)
  have uw : pr u w ≠ 0 := fun h0 => by
    have h1 : w - (w 9 / u 9) • u = 0 := by
      refine flat_zero (by simp [u9]) ?_
      rw [sub_eq_add_neg, ← neg_smul, pr_add_left, pr_add_right, pr_add_right]
      simp only [pr_smul_left, pr_smul_right, uu, ww, h0, pr_symm w u]; ring
    have h2 : w = (w 9 / u 9) • u := sub_eq_zero.1 h1
    have h3 := ew
    rw [h2, mulVec_smul, eu, smul_smul, smul_smul] at h3
    have h4 := congrFun h3 9
    simp only [Pi.smul_apply, smul_eq_mul] at h4
    have h5 : w 9 / u 9 * (L - L⁻¹) = 0 := by
      have : (w 9 / u 9 * (L - L⁻¹)) * u 9 = 0 := by linear_combination h4
      exact (mul_eq_zero.1 this).resolve_right u9
    have h6 : w 9 / u 9 = 0 := (mul_eq_zero.1 h5).resolve_right (by linarith)
    rw [h6, zero_smul] at h2
    exact hw h2
  -- the two directions across
  obtain ⟨p, hp⟩ : ∃ p : Fin 10 → ℝ, ∀ i, p i = (ζ i).re := ⟨_, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin 10 → ℝ, ∀ i, q i = -(ζ i).im := ⟨_, fun _ => rfl⟩
  have hz : ζ = up p + (-Complex.I) • up q := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, up, hp, hq, smul_eq_mul]
    push_cast
    rw [show -Complex.I * -((ζ i).im : ℂ) = (ζ i).im * Complex.I by ring]; exact (Complex.re_add_im _).symm
  have hNN : N = Real.cos x + Real.sin x * Complex.I := by rw [hN, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have epq : stepM ℝ *ᵥ p = Real.cos x • p + Real.sin x • q ∧ stepM ℝ *ᵥ q = Real.cos x • q - Real.sin x • p := by
    have h1 := eζ
    rw [hz, mulVec_add, mulVec_smul, up_step, up_step, hNN] at h1
    constructor <;> funext i
    · have h2 := congrArg Complex.re (congrFun h1 i)
      simp [up] at h2 ⊢
      rw [Complex.cos_ofReal_re, Complex.sin_ofReal_re] at h2
      linarith
    · have h2 := congrArg Complex.im (congrFun h1 i)
      simp [up] at h2 ⊢
      rw [Complex.cos_ofReal_re, Complex.sin_ofReal_re] at h2
      linarith
  have cross : ∀ {m : ℝ} {v : Fin 10 → ℝ}, 0 < m → m ≠ 1 → stepM ℝ *ᵥ v = m • v → pr v p = 0 ∧ pr v q = 0 := fun {m v} hm hm1 hv => by
    have h1 : pr (up v) ζ = 0 := pr_eigen (μ := (m : ℂ)) (by rw [up_step, hv]; funext i; simp [up]) eζ (fun h => by
      have h2 := congrArg norm h
      rw [norm_mul, nN, mul_one, Complex.norm_real, Real.norm_of_nonneg hm.le, norm_one] at h2
      exact hm1 h2)
    rw [hz, pr_add_right, pr_smul_right, up_pr, up_pr] at h1
    constructor
    · simpa using congrArg Complex.re h1
    · simpa using congrArg Complex.im h1
  obtain ⟨up', uq⟩ := cross l0 l1.ne' eu
  obtain ⟨wp, wq⟩ := cross (inv_pos.2 l0) li.ne ew
  have hzz : pr ζ ζ = 0 := pr_eigen eζ eζ (fun h => by
    have h1 := hoN.2
    rw [inv_eq_of_mul_eq_one_right h] at h1
    have h2 : ((y : ℝ) : ℂ) ^ 2 = 4 := by rw [← h1]; linear_combination 4 * h
    have h3 : y ^ 2 = 4 := by exact_mod_cast h2
    linarith)
  have pp : pr p p = pr q q ∧ pr p q = 0 := by
    rw [hz, pr_add_left, pr_add_right, pr_add_right, pr_smul_left, pr_smul_left, pr_smul_right, pr_smul_right, up_pr, up_pr, up_pr, up_pr, pr_symm q p] at hzz
    have h1 := congrArg Complex.re hzz
    have h2 := congrArg Complex.im hzz
    simp at h1 h2
    exact ⟨by linarith, by linarith⟩
  have flat : ∀ v : Fin 10 → ℝ, pr u v = 0 → 0 ≤ pr v v ∧ (pr v v = 0 → v = (v 9 / u 9) • u) := fun v h => by
    have h9 : (v - (v 9 / u 9) • u) 9 = 0 := by simp [u9]
    have e : pr (v - (v 9 / u 9) • u) (v - (v 9 / u 9) • u) = pr v v := by
      rw [sub_eq_add_neg, ← neg_smul, pr_add_left, pr_add_right, pr_add_right]
      simp only [pr_smul_left, pr_smul_right, uu, h, pr_symm v u]; ring
    exact ⟨by rw [← e]; exact flat_nonneg h9, fun h0 => sub_eq_zero.1 (flat_zero h9 (by rw [e, h0]))⟩
  have ppos : 0 < pr p p := by
    refine lt_of_le_of_ne (flat p up').1 fun h0 => hζ ?_
    have h1 := (flat p up').2 h0.symm
    have h2 := (flat q uq).2 (by rw [← pp.1]; exact h0.symm)
    obtain ⟨c, hc⟩ : ∃ c : ℂ, ζ = c • up u := by
      refine ⟨((p 9 / u 9 : ℝ) : ℂ) + (-Complex.I) * ((q 9 / u 9 : ℝ) : ℂ), ?_⟩
      rw [hz, add_smul, mul_smul]
      conv_lhs => rw [h1, h2]
      funext i; simp [up]
    have h3 := eζ
    rw [hc, mulVec_smul, up_step, eu, smul_smul] at h3
    have h4 := congrFun h3 9
    simp only [Pi.smul_apply, smul_eq_mul, up] at h4
    have h5 : c * ((L : ℂ) - N) * (u 9 : ℂ) = 0 := by push_cast at h4; linear_combination h4
    have h6 : (L : ℂ) - N ≠ 0 := fun h => by
      have h7 := congrArg norm (sub_eq_zero.1 h)
      rw [nN, Complex.norm_real, Real.norm_of_nonneg l0.le] at h7
      exact l1.ne' h7
    have h8 : c = 0 := (mul_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right (by exact_mod_cast u9))).resolve_right h6
    rw [hc, h8, zero_smul]
  -- the scales
  obtain ⟨r, hr⟩ : ∃ r, r = (√(pr p p))⁻¹ := ⟨_, rfl⟩
  have r2 : r ^ 2 * pr p p = 1 := by rw [hr, inv_pow, Real.sq_sqrt ppos.le, inv_mul_cancel₀ ppos.ne']
  obtain ⟨m, hm⟩ : ∃ m, m = -(2 * pr u w)⁻¹ := ⟨_, rfl⟩
  have m2 : m * pr u w = -1 / 2 := by rw [hm]; field_simp
  have m0 : m ≠ 0 := by rw [hm]; exact neg_ne_zero.2 (inv_ne_zero (mul_ne_zero two_ne_zero uw))
  have form : ∀ X, pr (wind (m • u) w (r • p) (r • q) X) (wind (m • u) w (r • p) (r • q) X) = -(X 0 ^ 2 - X 1 ^ 2 - X 2 ^ 2 - X 3 ^ 2) := fun X => by
    simp only [wind, pr_add_left, pr_add_right, pr_smul_left, pr_smul_right, uu, ww, up', uq, wp, wq, pr_symm w u, pr_symm p u, pr_symm q u, pr_symm p w, pr_symm q w, pr_symm q p, pp.2, ← pp.1]
    linear_combination 2 * (X 0 + X 3) * (X 0 - X 3) * m2 + (X 1 ^ 2 + X 2 ^ 2) * r2
  have inj : ∀ X, wind (m • u) w (r • p) (r • q) X = 0 → X = 0 := fun X h => by
    have a1 : pr (wind (m • u) w (r • p) (r • q) X) w = 0 := by rw [h]; simp [pr]
    have a2 : pr (wind (m • u) w (r • p) (r • q) X) u = 0 := by rw [h]; simp [pr]
    have a3 := form X
    rw [h] at a3
    simp only [wind, pr_add_left, pr_smul_left, uu, ww, pr_symm p w, pr_symm q w, pr_symm p u, pr_symm q u, pr_symm w u, up', uq, wp, wq] at a1 a2
    have b1 : X 0 + X 3 = 0 := by linear_combination -2 * a1 + 2 * (X 0 + X 3) * m2
    have b2 : X 0 - X 3 = 0 := (mul_eq_zero.1 (show (X 0 - X 3) * pr u w = 0 by linear_combination a2)).resolve_right uw
    have b3 : X 1 ^ 2 + X 2 ^ 2 = 0 := by
      have : pr (0 : Fin 10 → ℝ) 0 = 0 := by simp [pr]
      rw [this] at a3
      have b0 : X 0 = 0 := by linarith
      have b4 : X 3 = 0 := by linarith
      rw [b0, b4] at a3; linarith
    funext i
    fin_cases i
    · show X 0 = 0; linarith
    · show X 1 = 0; exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (X 1), sq_nonneg (X 2)])
    · show X 2 = 0; exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (X 1), sq_nonneg (X 2)])
    · show X 3 = 0; linarith
  refine ⟨x, m • u, w, r • p, r • q, hx, form, fun X => ?_, fun X n hn => inj X ?_, ?_⟩
  · -- the step
    have ch := Real.cosh_add_sinh (Real.log L)
    have cs := Real.cosh_sub_sinh (Real.log L)
    rw [Real.exp_log l0] at ch
    rw [Real.exp_neg, Real.exp_log l0] at cs
    simp only [wind, mulVec_add, mulVec_smul, eu, ew, epq.1, epq.2, lor]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (-(X 0 + X 3) * (m * u i)) * ch - (X 0 - X 3) * w i * cs
  · -- the leaf and the lattice: pair with the plane of another turn
    obtain ⟨y', hT', hy', hne⟩ : ∃ y', T y' = 0 ∧ y' ^ 2 < 4 ∧ y' ≠ y := by
      by_cases h : y = y1
      · refine ⟨y2, y2_spec.2, y2_sq, fun h2 => ?_⟩
        have := ys_inj (a₁ := 1) (a₂ := 2) (by show y1 = y2; rw [h2, h])
        exact absurd this (by decide)
      · exact ⟨y1, y1_spec.2, y1_sq, fun h2 => h h2.symm⟩
    obtain ⟨ν, hν⟩ := over_exists y'
    have nν : ‖ν‖ = 1 := quad_in_root y' hy' (by rw [eval_Q, ← hν.2]; have := hν.1; field_simp; ring)
    obtain ⟨ξ, hξ, eξ⟩ := eigen_exists (K := ℂ) (over_lehmer hν hT')
    have k1 : ∀ {m : ℝ} {v : Fin 10 → ℝ}, 0 < m → m ≠ 1 → stepM ℝ *ᵥ v = m • v → pr (up v) ξ = 0 := fun {m v} hm hm1 hv =>
      pr_eigen (μ := (m : ℂ)) (by rw [up_step, hv]; funext i; simp [up]) eξ (fun h => by
        have h2 := congrArg norm h
        rw [norm_mul, nν, mul_one, Complex.norm_real, Real.norm_of_nonneg hm.le, norm_one] at h2
        exact hm1 h2)
    have k2 : pr ζ ξ = 0 := pr_eigen eζ eξ (fun h => hne (by
      have h1 := hν.2
      rw [show ν = N⁻¹ from (inv_eq_of_mul_eq_one_right h).symm, inv_inv, add_comm, hoN.2] at h1
      exact_mod_cast h1.symm))
    -- the conjugate of `ζ`
    have k3 : pr (up p + Complex.I • up q) ξ = 0 := by
      refine pr_eigen (μ := N⁻¹) ?_ eξ (fun h => hne (by
        have h1 := hν.2
        rw [show ν = N by have := eq_inv_of_mul_eq_one_right h; rwa [inv_inv] at this, hoN.2] at h1
        exact_mod_cast h1.symm))
      have h1 : N⁻¹ = Real.cos x - Real.sin x * Complex.I := by
        rw [hN, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]; ring
      rw [mulVec_add, mulVec_smul, up_step, up_step, epq.1, epq.2, h1]
      funext i
      simp only [up, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      push_cast
      linear_combination (Complex.sin x * (q i : ℂ)) * Complex.I_sq
    rw [hz, pr_add_left, pr_smul_left] at k2
    rw [pr_add_left, pr_smul_left] at k3
    have kp : pr (up p) ξ = 0 := by linear_combination (k2 + k3) / 2
    have kq : pr (up q) ξ = 0 := by
      have : Complex.I * pr (up q) ξ = 0 := by linear_combination (k3 - k2) / 2
      exact (mul_eq_zero.1 this).resolve_left Complex.I_ne_zero
    have k0 : pr (up (wind (m • u) w (r • p) (r • q) X)) ξ = 0 := by
      have e : up (wind (m • u) w (r • p) (r • q) X) = (((X 0 + X 3) * m : ℝ) : ℂ) • up u + ((X 0 - X 3 : ℝ) : ℂ) • up w + ((X 1 * r : ℝ) : ℂ) • up p + ((X 2 * r : ℝ) : ℂ) • up q := by
        funext i; simp [up, wind]; ring
      rw [e, pr_add_left, pr_add_left, pr_add_left, pr_smul_left, pr_smul_left, pr_smul_left, pr_smul_left, k1 l0 l1.ne' eu, k1 (inv_pos.2 l0) li.ne ew, kp, kq]; ring
    rw [hn, pr_symm] at k0
    have k4 : starG *ᵥ n = 0 := by
      refine eigen_free hν hT' hξ eξ _ ?_
      rw [← k0, pr, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm]; congr 1
      simp [mulVec, dotProduct, up, formG]
    have k5 : n = 0 := by
      have := congrArg (starGInv *ᵥ ·) k4
      simpa [mulVec_mulVec, starG_unimodular.2] using this
    rw [hn, k5]; funext i; simp
  · have e : wind (m • u) w (r • p) (r • q) ![1, 0, 0, 1] = fun i => (2 * m) * u i := by
      funext i; simp [wind]; ring
    rw [e]
    exact fu.scale (mul_ne_zero two_ne_zero m0)

/-! ## 5. What an observer in the leaf has -/

/-- **One ray of light in four dimensions comes near every point of the torus of ten**, at late times. -/
theorem ray_fills {y : ℝ} (hT : T y = 0) (hy : y ^ 2 < 4) : ∃ (x : ℝ) (u w p q : Fin 10 → ℝ), 2 * Real.cos x = y ∧ (∀ X, pr (wind u w p q X) (wind u w p q X) = -(X 0 ^ 2 - X 1 ^ 2 - X 2 ^ 2 - X 3 ^ 2)) ∧
    ∀ z : UnitAddTorus (Fin 10), ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ Tendsto (fun n => fun i => ((wind u w p q ![s n, 0, 0, s n] i : ℝ) : UnitAddCircle)) atTop (𝓝 z) := by
  obtain ⟨x, u, w, p, q, hx, hf, -, -, h⟩ := leaf hT hy
  refine ⟨x, u, w, p, q, hx, hf, fun z => ?_⟩
  obtain ⟨s, hs, hl⟩ := late_sequence h z
  refine ⟨s, hs, hl.congr fun n => funext fun i => ?_⟩
  simp only [line]
  congr 1
  simp [wind]; ring

open RH.GravityLaw RH.GravityLaw.MyersPerryVacuum RH.HoleQuasicrystal in
/-- **The ray is the horizon of a vacuum hole**: an exact solution of Einstein's vacuum equations whose ten rates are those of the ray, and whose horizon fills the torus. -/
theorem ray_hole {y : ℝ} (hT : T y = 0) (hy : y ^ 2 < 4) : ∃ (x : ℝ) (u w p q : Fin 10 → ℝ) (μ κ : ℝ) (a : Fin 10 → ℝ), 2 * Real.cos x = y ∧ 0 < μ ∧ 0 < κ ∧ (∀ c, IsVacuum (mpMetric μ a c) (mpDomain μ a c)) ∧ horizonFn μ a 1 = 0 ∧
    (∀ r, 1 < r → 0 < horizonFn μ a r) ∧ (mpOm a 1 = fun i => κ * wind u w p q ![1, 0, 0, 1] i) ∧ ∀ v, ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ Tendsto (fun k => spiral (mpOm a 1) (s k)) atTop (𝓝 v) := by
  obtain ⟨x, u, w, p, q, hx, -, -, -, h⟩ := leaf hT hy
  obtain ⟨μ, κ, a, hμ, hκ, h1, h2, h3⟩ := every_spiral_occurs (by norm_num : 0 < 10) (wind u w p q ![1, 0, 0, 1])
  exact ⟨x, u, w, p, q, μ, κ, a, hx, hμ, hκ, fun c => mpMetric_isVacuum μ a c, h1, h2, h3, spiral_fills (by rw [h3]; exact h.scale hκ.ne')⟩

/-- **The turn of the leaf never closes, and its return is a torus.** -/
theorem leaf_torus {x y : ℝ} (hx : 2 * Real.cos x = y) (hT : T y = 0) : Irrational (x / (2 * Real.pi)) ∧ Nonempty (Turns × AddCircle (Real.log lehmerNumber) ≃ₜ Limits (turning x (Real.log lehmerNumber))) := by
  have hi : Irrational (x / (2 * Real.pi)) := by
    by_contra hn
    obtain ⟨r, hr⟩ := exists_rat_of_not_irrational hn
    have hpi := Real.pi_ne_zero
    have h1 : Complex.exp (x * Complex.I) ^ r.den = 1 := by
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      refine ⟨r.num, ?_⟩
      have h2 : x = r * (2 * Real.pi) := by rw [← hr]; field_simp
      have h3 : (r.den : ℝ) * (r : ℝ) = r.num := by exact_mod_cast Rat.den_mul_eq_num r
      have h4 : (r.den : ℝ) * x = r.num * (2 * Real.pi) := by rw [h2, ← h3]; ring
      have h5 : (r.den : ℂ) * (x : ℂ) = r.num * (2 * Real.pi) := by exact_mod_cast h4
      linear_combination Complex.I * h5
    have h2 := one_root_all (over_turn hx) over_lam hT y0_spec.2 (g := X ^ r.den - 1) (by simp [h1])
    have h3 : (lehmerNumber : ℂ) ^ r.den = 1 := by simpa [sub_eq_zero] using h2
    have h4 : lehmerNumber ^ r.den = 1 := by exact_mod_cast h3
    exact (one_lt_pow₀ one_lt_lehmerNumber r.den_ne_zero).ne' h4
  exact ⟨hi, torus_occurs (Real.log_pos one_lt_lehmerNumber) hi⟩

/-- **Why four.** A leaf with the plane of the scale and `m ≥ 1` planes of turns has `2 + 2m` dimensions; empty space carries waves there and gravity has one empty space exactly for one turn. -/
theorem leaf_dimension {m : ℕ} (hm : 1 ≤ m) {ε : Fin (2 + 2 * m) → ℝ} (hε : ∀ a, ε a * ε a = 1) : RH.EightReflection.OneGravity ε ↔ m = 1 := by
  rw [RH.EightReflection.oneGravity_iff (by omega) hε]; omega

open RH.ColourTime RH.LisiTriality in
/-- **The average over triality is a projection that closes**: it keeps the roots `time ±`, and the whole-number combination `colour 0 − colour 1` vanishes on all of its image. -/
theorem colours_close : (∀ σ, avg (timeQ σ) = timeQ σ ∧ time σ ≠ 0) ∧ ∃ k : Fin 8 → ℤ, k ≠ 0 ∧ ∀ v : Fin 8 → ℚ, dotQ (fun i => (k i : ℚ)) (avg v) = 0 := by
  refine ⟨fun σ => ⟨avg_time σ, by fin_cases σ <;> decide⟩, RH.GrassmannCluster.bas1 1 - RH.GrassmannCluster.bas1 2, by decide, fun v => ?_⟩
  simp [dotQ, avg, triQ, Fin.sum_univ_eight, RH.GrassmannCluster.bas1]
  ring

end RH.LightVortex

end

#print axioms RH.LightVortex.quint_irreducible
#print axioms RH.LightVortex.one_root_all
#print axioms RH.LightVortex.lehmer_degree
#print axioms RH.LightVortex.eigen_free
#print axioms RH.LightVortex.lor_is_boost
#print axioms RH.LightVortex.leaf
#print axioms RH.LightVortex.ray_fills
#print axioms RH.LightVortex.ray_hole
#print axioms RH.LightVortex.leaf_torus
#print axioms RH.LightVortex.leaf_dimension
#print axioms RH.LightVortex.colours_close
