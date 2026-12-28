import Vendor.Whole.Dec27.HoleDirections.Count

/-!
# Equal spins and turned planes: the unstable directions are the size and the `n² - 1` of `SU(n)`

Tom, 2026-12-27: "Prove the count. All of it in Lean for even D, on horizonFn and kap; the flow link stays cited".

`Count.lean` keeps the planes of rotation fixed and changes the `n` spins. The planes may turn too. In the `n` complex coordinates of the planes the spins are a Hermitian matrix `J`, with the spins as its eigenvalues; with all spins equal it is a multiple of `1`, and the hole has the symmetry `U(n)`. A Hermitian matrix has `n²` directions, `1` along the spins together and `n² - 1` with trace zero.

* `horizonH`: the horizon function with a matrix of spins, `det (r² + A²) - μ r`. **`horizonH_diag`**: it is the tree's `horizonFn` of the eigenvalues. `areaH`, `potH`: the area and the free energy made of it, `areaOf` and `pot` of the eigenvalues (`areaH_diag`, `potH_diag`).
* `bendH`, **`bendH_second`**: the second derivative of the free energy at equal spins in the direction of any change of the mass and any Hermitian matrix, by the closed form of `Count.lean`.
* **`apartH_value`**: on matrices of trace zero it is `(r² - b²)/(μ (r² + b²)²) tr X²`. `turned_same`: a turn by `U(n)` does not change it: they are one representation, the adjoint of `SU(n)`. `finrank_apartH`: it has dimension `n² - 1`.
* **`countH_slow`**, **`countH_fast`**: the number of unstable directions is `1` for `b² ≤ r²` and `n²` for `b² > r²`. **`eight_opens`**: in eight dimensions, three planes, eight of them open at `b² = r²`, the `8` of `SU(3)`.

**Triviality check.** A Hermitian direction at a multiple of `1` is a change of eigenvalues, so all values come from `Count.lean`; new is the count of the space.

**What is not here.** Changes of the rotation that are not Hermitian in these complex coordinates are not counted. That the `8` is the gluons' representation is a statement on symmetry only.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HoleDirections

open RH.GravityLaw.MyersPerryVacuum (horizonFn mpOm)
open RH.HoleComplexTime (kap)
open Matrix Finset

variable {n : ℕ} {μ b r : ℝ}

/-! ### A matrix of spins -/

/-- `Z` has the real eigenvalues `z`. -/
def HasEig (Z : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℝ) : Prop := ∃ U : Matrix (Fin n) (Fin n) ℂ, U * Uᴴ = 1 ∧ Z = U * diagonal (fun i => (z i : ℂ)) * Uᴴ

namespace HasEig

variable {Z : Matrix (Fin n) (Fin n) ℂ} {z : Fin n → ℝ}

/-- A multiple of `1` and a factor act on the eigenvalues. -/
theorem shift (h : HasEig Z z) (c t : ℝ) : HasEig ((c : ℂ) • 1 + (t : ℂ) • Z) fun i => c + t * z i := by
  obtain ⟨U, hU, rfl⟩ := h
  refine ⟨U, hU, ?_⟩
  have e : diagonal (fun i => ((c + t * z i : ℝ) : ℂ)) = (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + (t : ℂ) • diagonal fun i => (z i : ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [e, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU, Matrix.mul_smul, Matrix.smul_mul]

theorem trace (h : HasEig Z z) : (Z.trace).re = ∑ i, z i := by
  obtain ⟨U, hU, rfl⟩ := h
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.1 hU, Matrix.one_mul, trace_diagonal]
  simp

theorem sq (h : HasEig Z z) : HasEig (Z * Z) fun i => z i ^ 2 := by
  obtain ⟨U, hU, rfl⟩ := h
  refine ⟨U, hU, ?_⟩
  have hU' := mul_eq_one_comm.1 hU
  calc U * diagonal (fun i => (z i : ℂ)) * Uᴴ * (U * diagonal (fun i => (z i : ℂ)) * Uᴴ) = U * (diagonal (fun i => (z i : ℂ)) * (Uᴴ * U) * diagonal fun i => (z i : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hU', Matrix.mul_one, diagonal_mul_diagonal]
      congr 3; funext i; push_cast; ring

theorem det (h : HasEig Z z) : (Z.det).re = ∏ i, z i := by
  obtain ⟨U, hU, rfl⟩ := h
  rw [det_mul, det_mul, mul_right_comm, ← det_mul, hU, det_one, one_mul, det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]

end HasEig

/-- Every Hermitian matrix has real eigenvalues. -/
theorem exists_eig {Z : Matrix (Fin n) (Fin n) ℂ} (h : Z.IsHermitian) : ∃ z, HasEig Z z := by
  refine ⟨h.eigenvalues, h.eigenvectorUnitary, ?_, ?_⟩
  · rw [← star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _
  · have h1 := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h1
    rw [← star_eq_conjTranspose]; exact h1

/-- **The horizon function with a matrix of spins**: `det (r² + A²) - μ r`. -/
def horizonH (μ : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) (r : ℝ) : ℝ := (((r ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + A * A).det.re - μ * r

/-- **It is the tree's horizon function of the eigenvalues.** -/
theorem horizonH_diag {A : Matrix (Fin n) (Fin n) ℂ} {a : Fin n → ℝ} (h : HasEig A a) (μ r : ℝ) : horizonH μ A r = horizonFn μ a r := by
  have h1 := (h.sq.shift (r ^ 2) 1).det
  simp only [Complex.ofReal_one, one_smul, one_mul] at h1
  rw [horizonH, h1, horizonFn]

/-- The area of the outer horizon with the mass parameter `M` and the matrix `J` of angular momenta. -/
def areaH (M : ℝ) (J : Matrix (Fin n) (Fin n) ℂ) : ℝ := M * sSup {r | 0 < r ∧ horizonH M (((M⁻¹ : ℝ) : ℂ) • J) r = 0}

theorem areaH_diag {J : Matrix (Fin n) (Fin n) ℂ} {j : Fin n → ℝ} (h : HasEig J j) (M : ℝ) : areaH M J = areaOf (M, j) := by
  have h1 := h.shift 0 M⁻¹
  simp only [Complex.ofReal_zero, zero_smul, zero_add] at h1
  have e : (fun i => M⁻¹ * j i) = fun i => j i / M := by funext i; rw [div_eq_inv_mul]
  rw [e] at h1
  unfold areaH areaOf outerR
  simp only [horizonH_diag h1]

/-- The free energy with the rates `ω` in every plane. -/
def potH (κ ω M : ℝ) (J : Matrix (Fin n) (Fin n) ℂ) : ℝ := n * M - κ * areaH M J - ω * J.trace.re

theorem potH_diag {J : Matrix (Fin n) (Fin n) ℂ} {j : Fin n → ℝ} (h : HasEig J j) (κ ω M : ℝ) : potH κ ω M J = pot κ (fun _ => ω) (M, j) := by
  unfold potH pot
  rw [areaH_diag h, h.trace, mul_sum]

/-! ### The second derivative -/

/-- The Hermitian matrices, `n²` real dimensions. -/
abbrev Herm (n : ℕ) : Type := selfAdjoint (Matrix (Fin n) (Fin n) ℂ)

/-- A Hermitian matrix as a matrix. -/
def hval : Herm n →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun X := X.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : Module.Finite ℝ (Herm n) := Module.Finite.of_injective (hval (n := n)) Subtype.val_injective

theorem herm_eig (X : Herm n) : ∃ x, HasEig (X : Matrix (Fin n) (Fin n) ℂ) x := exists_eig X.2

/-- The trace. -/
def htr : Herm n →ₗ[ℝ] ℝ where
  toFun X := (X : Matrix (Fin n) (Fin n) ℂ).trace.re
  map_add' X Y := by simp [trace_add]
  map_smul' c X := by simp [trace_smul]

/-- `tr X²`. -/
def hsq : QuadraticForm ℝ (Herm n) :=
  LinearMap.BilinMap.toQuadraticMap (LinearMap.mk₂ ℝ (fun X Y : Herm n => ((X : Matrix (Fin n) (Fin n) ℂ) * (Y : Matrix (Fin n) (Fin n) ℂ)).trace.re)
    (fun X Y Z => by simp [Matrix.add_mul, trace_add]) (fun c X Y => by simp [trace_smul]) (fun X Y Z => by simp [Matrix.mul_add, trace_add]) (fun c X Y => by simp [trace_smul]))

theorem hsq_apply (X : Herm n) : hsq X = ((X : Matrix (Fin n) (Fin n) ℂ) * (X : Matrix (Fin n) (Fin n) ℂ)).trace.re := rfl

/-- The first derivative of the area. -/
def slopeH (b r κ : ℝ) : ℝ × Herm n →ₗ[ℝ] ℝ := (n / κ) • LinearMap.fst ℝ ℝ (Herm n) - (b / (r ^ 2 + b ^ 2) / κ) • htr.comp (LinearMap.snd ℝ ℝ (Herm n))

/-- **The second derivative of the free energy at equal spins**, in all directions of the mass and of the matrix of angular momenta. -/
def bendH (n : ℕ) (μ b r : ℝ) : QuadraticForm ℝ (ℝ × Herm n) :=
  let κ := kap μ (fun _ : Fin n => b) r
  (1 / μ) • ((n : ℝ) • QuadraticMap.linMulLin (LinearMap.fst ℝ ℝ (Herm n)) (LinearMap.fst ℝ ℝ (Herm n)) +
    (n * ((b ^ 2 - r ^ 2) / (r ^ 2 + b ^ 2) ^ 2) + 1 / (2 * r ^ 2)) • QuadraticMap.linMulLin (slopeH b r κ) (slopeH b r κ) +
    (-(4 * r * b) / (r ^ 2 + b ^ 2) ^ 2) • QuadraticMap.linMulLin (slopeH b r κ) (htr.comp (LinearMap.snd ℝ ℝ (Herm n))) +
    ((r ^ 2 - b ^ 2) / (r ^ 2 + b ^ 2) ^ 2) • (hsq (n := n)).comp (LinearMap.snd ℝ ℝ (Herm n)))

/-- It depends on the matrix through its eigenvalues only, by the form of `Count.lean`. -/
theorem bendH_eq (hr : 0 < r) (hh : horizonFn μ (fun _ : Fin n => b) r = 0) (hκ : 0 < kap μ (fun _ : Fin n => b) r) (m : ℝ) {X : Herm n} {x : Fin n → ℝ} (hx : HasEig (X : Matrix (Fin n) (Fin n) ℂ) x) :
    bendH n μ b r (m, X) = bend μ (fun _ : Fin n => b) r (m, x) := by
  have h1 : htr X = ∑ i, x i := hx.trace
  have h2 : hsq X = ∑ i, x i ^ 2 := hx.sq.trace
  rw [bend_form hr hh hκ]
  set κ := kap μ (fun _ : Fin n => b) r
  have hD : r ^ 2 + b ^ 2 ≠ 0 := by positivity
  have hs : slopeH b r κ (m, X) = slope r (fun _ : Fin n => b) κ m x := by
    show n / κ * m - b / (r ^ 2 + b ^ 2) / κ * htr X = _
    rw [h1, slope, ← mul_sum]; ring
  show 1 / μ * (n * (m * m) + (n * ((b ^ 2 - r ^ 2) / (r ^ 2 + b ^ 2) ^ 2) + 1 / (2 * r ^ 2)) * (slopeH b r κ (m, X) * slopeH b r κ (m, X)) +
    -(4 * r * b) / (r ^ 2 + b ^ 2) ^ 2 * (slopeH b r κ (m, X) * htr X) + (r ^ 2 - b ^ 2) / (r ^ 2 + b ^ 2) ^ 2 * hsq X) = _
  rw [hs, h1, h2]
  unfold form
  set y := slope r (fun _ : Fin n => b) κ m x
  congr 1
  have t : ∀ i, ((y ^ 2 + x i ^ 2) / (r ^ 2 + b ^ 2) - 2 * (r * y + b * x i) ^ 2 / (r ^ 2 + b ^ 2) ^ 2) =
      (b ^ 2 - r ^ 2) / (r ^ 2 + b ^ 2) ^ 2 * y ^ 2 + -(4 * r * b * y) / (r ^ 2 + b ^ 2) ^ 2 * x i + (r ^ 2 - b ^ 2) / (r ^ 2 + b ^ 2) ^ 2 * x i ^ 2 := fun i => by field_simp; ring
  simp only [t]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **It is the second derivative of the free energy** along the line from the hole with equal spins `b` in the direction of any `m` and any Hermitian `X`. -/
theorem bendH_second (hr : 0 < r) (hh : horizonFn μ (fun _ : Fin n => b) r = 0) (hκ : 0 < kap μ (fun _ : Fin n => b) r) (m : ℝ) (X : Herm n) :
    deriv (deriv fun t : ℝ => potH (kap μ (fun _ : Fin n => b) r) (b / (r ^ 2 + b ^ 2)) (μ + t * m) (((μ * b : ℝ) : ℂ) • 1 + (t : ℂ) • (X : Matrix (Fin n) (Fin n) ℂ))) 0 = bendH n μ b r (m, X) := by
  obtain ⟨x, hx⟩ := herm_eig X
  rw [bendH_eq hr hh hκ m hx, bend, ← hess_line (pot_two hr hh hκ _ _)]
  have eΩ : (fun i => -mpOm (fun _ : Fin n => b) r i) = fun _ => b / (r ^ 2 + b ^ 2) := by funext i; rw [mpOm]; ring
  rw [eΩ]
  congr 2
  funext t
  rw [potH_diag (hx.shift (μ * b) t)]
  rfl

/-! ### The count with turned planes -/

/-- The matrices of trace zero: equal spins pulled apart in all planes, turned planes included. -/
def apartH (n : ℕ) : Submodule ℝ (Herm n) := LinearMap.ker htr

/-- **On matrices of trace zero** the value is `(r² - b²)/(μ (r² + b²)²) tr X²`. -/
theorem apartH_value (hr : 0 < r) (hh : horizonFn μ (fun _ : Fin n => b) r = 0) (hκ : 0 < kap μ (fun _ : Fin n => b) r) {X : Herm n} (hX : X ∈ apartH n) :
    bendH n μ b r (0, X) = (r ^ 2 - b ^ 2) / (μ * (r ^ 2 + b ^ 2) ^ 2) * hsq X := by
  obtain ⟨x, hx⟩ := herm_eig X
  have h1 : ∑ i, x i = 0 := by rw [← hx.trace]; exact hX
  have h2 : hsq X = ∑ i, x i ^ 2 := hx.sq.trace
  rw [bendH_eq hr hh hκ 0 hx, apart_value hr hh hκ (fun _ _ => rfl) h1, h2]

/-- `tr X² > 0` for `X ≠ 0`. -/
theorem hsq_pos {X : Herm n} (h : X ≠ 0) : 0 < hsq X := by
  obtain ⟨x, hx⟩ := herm_eig X
  have h2 : hsq X = ∑ i, x i ^ 2 := hx.sq.trace
  rw [h2]
  refine sum_sq_pos fun h0 => h ?_
  obtain ⟨U, -, hU⟩ := hx
  refine Subtype.ext ?_
  rw [hU, h0]; simp

/-- A Hermitian matrix turned by a unitary one. -/
def turnBy (g : unitary (Matrix (Fin n) (Fin n) ℂ)) (X : Herm n) : Herm n := ⟨g * X * star (g : Matrix (Fin n) (Fin n) ℂ), X.2.conjugate _⟩

/-- **A turn by `U(n)` changes nothing**: the matrices of trace zero are one representation, the adjoint of `SU(n)`. -/
theorem turned_same (hr : 0 < r) (hh : horizonFn μ (fun _ : Fin n => b) r = 0) (hκ : 0 < kap μ (fun _ : Fin n => b) r) (g : unitary (Matrix (Fin n) (Fin n) ℂ)) (m : ℝ) (X : Herm n) :
    bendH n μ b r (m, turnBy g X) = bendH n μ b r (m, X) ∧ (X ∈ apartH n → turnBy g X ∈ apartH n) := by
  obtain ⟨x, hx⟩ := herm_eig X
  have hg : HasEig (turnBy g X : Matrix (Fin n) (Fin n) ℂ) x := by
    obtain ⟨U, hU, hX⟩ := hx
    refine ⟨g * U, ?_, ?_⟩
    · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU, Matrix.one_mul, ← star_eq_conjTranspose]; exact Unitary.coe_mul_star_self g
    · show (g : Matrix (Fin n) (Fin n) ℂ) * X * star (g : Matrix (Fin n) (Fin n) ℂ) = _
      rw [hX, conjTranspose_mul, star_eq_conjTranspose]; simp only [Matrix.mul_assoc]
  refine ⟨by rw [bendH_eq hr hh hκ m hg, bendH_eq hr hh hκ m hx], fun h => ?_⟩
  show (turnBy g X : Matrix (Fin n) (Fin n) ℂ).trace.re = 0
  rw [hg.trace, ← hx.trace]; exact h

/-- The Hermitian matrices have `n²` real dimensions. -/
theorem finrank_herm (n : ℕ) : Module.finrank ℝ (Herm n) = n ^ 2 := by
  let A := Matrix (Fin n) (Fin n) ℂ
  have h1 := (StarModule.decomposeProdAdjoint ℝ A).finrank_eq
  have : Module.Finite ℝ (skewAdjoint A) := Module.Finite.of_injective ({ toFun := Subtype.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } : skewAdjoint A →ₗ[ℝ] A) Subtype.val_injective
  have : Module.Finite ℝ (selfAdjoint A) := inferInstanceAs (Module.Finite ℝ (Herm n))
  have h2 : Function.Bijective (skewAdjoint.negISMul : skewAdjoint A →ₗ[ℝ] selfAdjoint A) := by
    constructor
    · intro x y hxy
      refine Subtype.ext ?_
      rw [← skewAdjoint.I_smul_neg_I x, ← skewAdjoint.I_smul_neg_I y, hxy]
    · intro x
      refine ⟨⟨Complex.I • (x : A), ?_⟩, ?_⟩
      · rw [skewAdjoint.mem_iff, star_smul, x.2.star_eq]; simp
      · refine Subtype.ext ?_
        show -Complex.I • (Complex.I • (x : A)) = x
        rw [smul_smul]; simp
  have h3 := (LinearEquiv.ofBijective _ h2).finrank_eq
  rw [Module.finrank_prod, h3, Module.finrank_matrix, Fintype.card_fin, Complex.finrank_real_complex] at h1
  show Module.finrank ℝ (selfAdjoint A) = _
  nlinarith

theorem htr_one : htr (1 : Herm n) = n := by
  show (1 : Matrix (Fin n) (Fin n) ℂ).trace.re = n
  simp

/-- **There are `n² - 1` of trace zero.** -/
theorem finrank_apartH (hn : 0 < n) : Module.finrank ℝ (apartH n) + 1 = n ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : LinearMap.range (htr (n := n)) = ⊤ := LinearMap.range_eq_top.2 fun t => ⟨(t / n) • 1, by rw [map_smul, htr_one, smul_eq_mul]; field_simp⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker (htr (n := n))
  rw [hs, finrank_top, Module.finrank_self, finrank_herm] at h1
  rw [apartH]; omega

/-- **The number of unstable directions at equal spins, turned planes included.** -/
def unstableH (n : ℕ) (μ b r : ℝ) : ℕ := sigNeg (bendH n μ b r)

theorem countH_split (hn : 0 < n) (hr : 0 < r) (hh : horizonFn μ (fun _ : Fin n => b) r = 0) (hκ : 0 < kap μ (fun _ : Fin n => b) r) :
    unstableH n μ b r = 1 + sigNeg ((bendH n μ b r).comp (LinearMap.inr ℝ ℝ (Herm n))) := by
  -- the size, as a matrix
  let V : ℝ × Herm n := (2 * n - 1, (2 * n * b) • 1)
  have key : ∀ (l : ℝ) (X : Herm n) (x : Fin n → ℝ), HasEig (X : Matrix (Fin n) (Fin n) ℂ) x → bendH n μ b r (l • V + (0, X)) = bend μ (fun _ : Fin n => b) r (l • sizeDir (fun _ : Fin n => b) + (0, x)) := fun l X x hx => by
    have h1 : HasEig (((l • V + (0, X)).2 : Herm n) : Matrix (Fin n) (Fin n) ℂ) fun i => l * (2 * n * b) + x i := by
      have h2 := hx.shift (l * (2 * n * b)) 1
      simp only [one_mul, Complex.ofReal_one, one_smul] at h2
      have e : (((l • V + (0, X)).2 : Herm n) : Matrix (Fin n) (Fin n) ℂ) = ((l * (2 * n * b) : ℝ) : ℂ) • 1 + (X : Matrix (Fin n) (Fin n) ℂ) := by
        show l • ((2 * n * b) • (1 : Matrix (Fin n) (Fin n) ℂ)) + (X : Matrix (Fin n) (Fin n) ℂ) = _
        rw [smul_smul]
        congr 1
      rw [e]; exact h2
    exact bendH_eq hr hh hκ _ h1
  have h0 : HasEig ((0 : Herm n) : Matrix (Fin n) (Fin n) ℂ) (0 : Fin n → ℝ) := ⟨1, by simp, by simp⟩
  have hV : bendH n μ b r V = bend μ (fun _ : Fin n => b) r (sizeDir fun _ : Fin n => b) := by
    have h1 := key 1 0 0 h0
    rw [one_smul, one_smul] at h1
    have e1 : V + ((0 : ℝ), (0 : Herm n)) = V := add_zero V
    have e2 : sizeDir (fun _ : Fin n => b) + ((0 : ℝ), (0 : Fin n → ℝ)) = sizeDir fun _ : Fin n => b := add_zero _
    rwa [e1, e2] at h1
  obtain ⟨s1, s2⟩ := size_direction hn hr hh hκ
  refine sigNeg_split _ V (two_n hn).ne' (by rw [hV]; exact s2) fun l X => ?_
  obtain ⟨x, hx⟩ := herm_eig X
  rw [key l X x hx, hV, s1, bend_split hr hh hκ, bendH_eq hr hh hκ 0 hx]

/-- **Up to `b² = r²` the size is the only unstable direction**, turned planes included. -/
theorem countH_slow (hn : 0 < n) (hr : 0 < r) (hh : horizonFn μ (fun _ : Fin n => b) r = 0) (hκ : 0 < kap μ (fun _ : Fin n => b) r) (hb : b ^ 2 ≤ r ^ 2) : unstableH n μ b r = 1 := by
  have h1 := count_slow hn hr hh hκ hb
  rw [count_split hn hr hh hκ] at h1
  rw [countH_split hn hr hh hκ, sigNeg_zero _ fun X => ?_]
  obtain ⟨x, hx⟩ := herm_eig X
  show 0 ≤ bendH n μ b r (0, X)
  rw [bendH_eq hr hh hκ 0 hx]
  by_contra hno
  have hx0 : x ≠ 0 := fun h => hno (by rw [h]; exact (QuadraticMap.map_zero _).ge)
  have h2 := le_sigNeg ((bend μ (fun _ : Fin n => b) r).comp (LinearMap.inr ℝ ℝ (Fin n → ℝ))) (Submodule.span ℝ {x}) fun y hy hy0 => by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have ht : t ≠ 0 := fun h => hy0 (by rw [h, zero_smul])
    rw [QuadraticMap.map_smul]
    exact mul_neg_of_pos_of_neg (mul_self_pos.2 ht) (not_le.1 hno)
  rw [finrank_span_singleton hx0] at h2
  omega

/-- **Past `b² = r²` there are `n²`**: the size and the `n² - 1` of trace zero. -/
theorem countH_fast (hn : 0 < n) (hr : 0 < r) (hh : horizonFn μ (fun _ : Fin n => b) r = 0) (hκ : 0 < kap μ (fun _ : Fin n => b) r) (hb : r ^ 2 < b ^ 2) : unstableH n μ b r = n ^ 2 := by
  have hμ := mu_pos hr hh
  have h1 := finrank_apartH hn
  rw [countH_split hn hr hh hκ]
  have hlow := le_sigNeg ((bendH n μ b r).comp (LinearMap.inr ℝ ℝ (Herm n))) (apartH n) fun X hX h0 => by
    show bendH n μ b r (0, X) < 0
    rw [apartH_value hr hh hκ hX]
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by linarith) (by positivity)) (hsq_pos h0)
  have hne : (1 : Herm n) ≠ 0 := fun h => by
    have h2 := htr_one (n := n)
    rw [h, map_zero] at h2
    exact hn.ne (by exact_mod_cast h2)
  have hup := sigNeg_le ((bendH n μ b r).comp (LinearMap.inr ℝ ℝ (Herm n))) (Submodule.span ℝ {1}) fun X hX => by
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hX
    show 0 ≤ bendH n μ b r (0, t • (1 : Herm n))
    have hx : HasEig ((t • (1 : Herm n) : Herm n) : Matrix (Fin n) (Fin n) ℂ) fun _ : Fin n => t := by
      refine ⟨1, by simp, ?_⟩
      show t • (1 : Matrix (Fin n) (Fin n) ℂ) = _
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [bendH_eq hr hh hκ 0 hx]
    by_cases ht : t = 0
    · rw [ht]; exact (QuadraticMap.map_zero (bend μ (fun _ : Fin n => b) r)).ge
    · exact (together_stable hn hr hh hκ ht).le
  rw [finrank_span_singleton hne, finrank_herm] at hup
  omega

/-- **Eight dimensions, three planes, the symmetry `U(3)`**: one unstable direction up to `b² = r²`, nine beyond. The eight that open are the Hermitian matrices of trace zero, the `8` of `SU(3)`. -/
theorem eight_opens (hr : 0 < r) (hh : horizonFn μ (fun _ : Fin 3 => b) r = 0) (hκ : 0 < kap μ (fun _ : Fin 3 => b) r) :
    (b ^ 2 ≤ r ^ 2 → unstableH 3 μ b r = 1) ∧ (r ^ 2 < b ^ 2 → unstableH 3 μ b r = 9) ∧ Module.finrank ℝ (apartH 3) = 8 := by
  refine ⟨countH_slow (by norm_num) hr hh hκ, fun h => by rw [countH_fast (by norm_num) hr hh hκ h]; norm_num, ?_⟩
  have := finrank_apartH (n := 3) (by norm_num)
  omega

end RH.HoleDirections

end
