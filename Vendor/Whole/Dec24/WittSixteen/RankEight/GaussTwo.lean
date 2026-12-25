import Mathlib
import Vendor.Whole.Dec24.WittSixteen.RankEight.GramTheta

/-!
# The Gauss sum of `L/2L` and the zeros of `q` mod 2

Tom, 2026-12-25. For `E : RH.PlaneJoins.EvenGram n`, `det G = 1`, `G` positive definite, and `q(x) = xᵀ U x`
(`G = U + Uᵀ`):

* **`gauss_two`**: `Σ_{c ∈ 𝔽₂ⁿ} (−1)^{q(c)} = 2^{n/2}`. Poisson summation (the corpus' `poissonSummation_lattice`) for the
  lattice `L = B ℤⁿ` (`GramTheta.lean`) shifted by `B c/2`, with the Gaussian `e^{−2π‖x‖²}` (`thetaKernel` at `2i`), gives
  `Σ_b e^{−π‖B(c + 2b)‖²/2} = 2^{−n/2} Σ_b e^{−π‖Bb‖²/2} (−1)^{cᵀGb}` (`poisson_shift`). Weighting by `(−1)^{q(c)}` and
  summing over `c ∈ {0,1}ⁿ`, the left side is `Θ((1 + i)/2)` (the classes `c + 2ℤⁿ` fill `ℤⁿ`, `regroup`) and the right side
  is `2^{−n/2} G Θ((1 + i)/2)` (`(−1)^{q(c) + cᵀGb} = (−1)^{q(c + b) − q(b)}`, `char_shift`). And
  `Θ((1 + i)/2) = Θ(−1/(i − 1)) = ((i − 1)/i)^{n/2} Θ(i) ≠ 0` (`theta_half_ne_zero`).
* **`card_qf_zero_two`**: so the number of zeros of `q` on `𝔽₂ⁿ` is `2^{n−1} + 2^{n/2−1}`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WittSixteen.RankN

open SPPort.SpherePacking.RankN SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify
open RH.PlaneJoins Matrix Finset
open scoped RealInnerProductSpace FourierTransform SchwartzMap

variable {n : ℕ}

/-! ## 0. The Fourier transform of the Gaussian kernel, every rank -/

theorem fourier_kernel {τ : ℂ} (hτ : 0 < τ.im) (ξ : EuclideanSpace ℝ (Fin n)) :
    𝓕 (thetaKernel (-1 / τ) (neg_one_div_im_pos hτ)) ξ =
      (τ / Complex.I) ^ ((n : ℂ) / 2) * Complex.exp ((Real.pi : ℂ) * Complex.I * τ * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
  have hτ₁ : 0 < (-1 / τ).im := neg_one_div_im_pos (τ := τ) hτ
  let f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := thetaKernel (-1 / τ) hτ₁
  show 𝓕 (fun x : EuclideanSpace ℝ (Fin n) => f x) ξ = _
  let τ₁ : ℂ := -1 / τ
  let b : ℂ := (Real.pi : ℂ) * (-Complex.I * τ₁)
  have hτ0 : τ ≠ 0 := by
    intro hτ0
    have hτ' := hτ
    simp [hτ0] at hτ'
  have hb' : b = (Real.pi : ℂ) * (Complex.I / τ) := by
    simp [b, τ₁, div_eq_mul_inv, mul_left_comm, mul_comm]
  have hb : 0 < b.re := by
    have : b.re = Real.pi * τ₁.im := by
      simp [b, τ₁, mul_left_comm, mul_comm]
    nlinarith [this, Real.pi_pos, hτ₁]
  have hgauss :
      𝓕 (fun x : EuclideanSpace ℝ (Fin n) => Complex.exp (-b * ‖x‖ ^ 2)) ξ =
        (Real.pi / b) ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) / 2 : ℂ) *
          Complex.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / b) := by
    simpa using (fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin n)) hb ξ)
  have hf :
      (fun x : EuclideanSpace ℝ (Fin n) => f x) = fun x : EuclideanSpace ℝ (Fin n) => Complex.exp (-b * ‖x‖ ^ 2) := by
    funext x
    simp [f, thetaKernel_apply, τ₁, b, mul_assoc, mul_left_comm, mul_comm]
  have hπb : (Real.pi : ℂ) / b = τ / Complex.I := by
    calc
      (Real.pi : ℂ) / b
          = (Real.pi : ℂ) / ((Real.pi : ℂ) * (Complex.I / τ)) := by simp [hb']
      _ = 1 / (Complex.I / τ) := by
            field_simp [Real.pi_ne_zero]
      _ = τ / Complex.I := by
            field_simp [hτ0, Complex.I_ne_zero]
  have hexp :
      (-((Real.pi : ℂ) ^ 2) / b) = (Real.pi : ℂ) * Complex.I * τ := by
    calc
      -((Real.pi : ℂ) ^ 2) / b
          = -((Real.pi : ℂ) ^ 2) / ((Real.pi : ℂ) * (Complex.I / τ)) := by simp [hb']
      _ = -((Real.pi : ℂ)) / (Complex.I / τ) := by
            field_simp [Real.pi_ne_zero]
      _ = (Real.pi : ℂ) * Complex.I * τ := by
            field_simp [hτ0, Complex.I_ne_zero]
            ring_nf
            simp [Complex.I_sq]
  calc
    (𝓕 (fun x : EuclideanSpace ℝ (Fin n) => f x) ξ)
        = (Real.pi / b) ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℂ) / 2) *
            Complex.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / b) := by
              simpa [hf] using hgauss
    _ = (Real.pi / b) ^ ((n : ℂ) / 2) *
            Complex.exp (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / b) := by
              rw [finrank_euclideanSpace_fin]
    _ = ((τ / Complex.I) ^ ((n : ℂ) / 2)) *
          Complex.exp ((Real.pi : ℂ) * Complex.I * τ * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) := by
          rw [hπb]
          have harg :
              (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / b) =
                (Real.pi : ℂ) * Complex.I * τ * ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
            set X : ℂ := ((‖ξ‖ ^ 2 : ℝ) : ℂ)
            calc
              (-Real.pi ^ 2 * ‖ξ‖ ^ 2 / b) = (-((Real.pi : ℂ) ^ 2) / b) * X := by
                simp [X, div_eq_mul_inv, mul_assoc, mul_comm]
              _ = ((Real.pi : ℂ) * Complex.I * τ) * X := by
                simpa [mul_assoc] using congrArg (fun z : ℂ => z * X) hexp
              _ = (Real.pi : ℂ) * Complex.I * τ * ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
                simp [X, mul_assoc]
          rw [harg]


/-! ## 1. The character `(−1)^{q(a)}` -/

section Char

variable (E : EvenGram n)

/-- `χ(a) = e^{πi q(a)} = (−1)^{q(a)}`. -/
def chi (a : Fin n → ℤ) : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.I * (qz E.U a : ℂ))

theorem exp_pi_I_int (k : ℤ) : Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ)) = (-1) ^ k.natAbs := by
  rcases Int.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · have : Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ)) = Complex.exp ((j : ℂ) * (2 * Real.pi * Complex.I)) := by
      rw [hj]; push_cast; ring_nf
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have : Even k.natAbs := by rw [Int.natAbs_even]; exact ⟨j, hj⟩
    rw [this.neg_one_pow]
  · have : Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ)) =
        Complex.exp ((j : ℂ) * (2 * Real.pi * Complex.I)) * Complex.exp (Real.pi * Complex.I) := by
      rw [← Complex.exp_add, hj]; push_cast; ring_nf
    rw [this, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]
    have : Odd k.natAbs := by rw [Int.natAbs_odd]; exact ⟨j, hj⟩
    rw [this.neg_one_pow]
    ring

theorem exp_two_pi_I_int (k : ℤ) : Complex.exp ((Real.pi : ℂ) * Complex.I * ((2 * k : ℤ) : ℂ)) = 1 := by
  have : (Real.pi : ℂ) * Complex.I * ((2 * k : ℤ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem norm_chi (a : Fin n → ℤ) : ‖chi E a‖ = 1 := by
  rw [chi, exp_pi_I_int, norm_pow, norm_neg, norm_one, one_pow]

/-- `q(a + b) = q(a) + q(b) + aᵀ G b`. -/
theorem qz_add_G (a b : Fin n → ℤ) : qz E.U (a + b) = qz E.U a + qz E.U b + a ⬝ᵥ (E.G *ᵥ b) := by
  rw [qz_add, E.U_add]

theorem chi_add (a b : Fin n → ℤ) :
    chi E (a + b) = chi E a * chi E b * Complex.exp ((Real.pi : ℂ) * Complex.I * ((a ⬝ᵥ (E.G *ᵥ b) : ℤ) : ℂ)) := by
  simp only [chi, ← Complex.exp_add, qz_add_G]
  push_cast
  ring_nf

/-- `χ(a + 2b) = χ(a)`. -/
theorem chi_add_two (a b : Fin n → ℤ) : chi E (a + (2 : ℤ) • b) = chi E a := by
  rw [chi_add, chi, chi, qz_smul, mul_assoc, ← Complex.exp_add]
  have h : (Real.pi : ℂ) * Complex.I * (((2 : ℤ) ^ 2 * qz E.U b : ℤ) : ℂ) +
      (Real.pi : ℂ) * Complex.I * ((a ⬝ᵥ (E.G *ᵥ (2 : ℤ) • b) : ℤ) : ℂ) =
      (Real.pi : ℂ) * Complex.I * ((2 * (2 * qz E.U b + a ⬝ᵥ (E.G *ᵥ b)) : ℤ) : ℂ) := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    push_cast; ring
  rw [h, exp_two_pi_I_int, mul_one]

theorem chi_sq (a : Fin n → ℤ) : chi E a * chi E a = 1 := by
  rw [chi, ← Complex.exp_add]
  have : (Real.pi : ℂ) * Complex.I * (qz E.U a : ℂ) + (Real.pi : ℂ) * Complex.I * (qz E.U a : ℂ) =
      (Real.pi : ℂ) * Complex.I * ((2 * qz E.U a : ℤ) : ℂ) := by push_cast; ring
  rw [this, exp_two_pi_I_int]

end Char

/-! ## 2. Representatives of `ℤⁿ / 2ℤⁿ` -/

/-- `c ↦ (c.val)`, the representative in `{0, 1}ⁿ`. -/
def liftZ2 (c : Fin n → ZMod 2) : Fin n → ℤ := fun i => ((c i).val : ℤ)

theorem liftZ2_red (a : Fin n → ℤ) (i : Fin n) : liftZ2 (fun j => (a j : ZMod 2)) i = a i % 2 := by
  simp only [liftZ2, ZMod.val_intCast]
  norm_cast

/-- `ℤⁿ ≃ 𝔽₂ⁿ × ℤⁿ`, `a = lift(ā) + 2b`. -/
def splitEquiv : (Fin n → ZMod 2) × (Fin n → ℤ) ≃ (Fin n → ℤ) where
  toFun p := liftZ2 p.1 + (2 : ℤ) • p.2
  invFun a := (fun i => (a i : ZMod 2), fun i => a i / 2)
  left_inv p := by
    obtain ⟨c, b⟩ := p
    have hc : ∀ i, ((c i).val : ℤ) < 2 := fun i => by have := ZMod.val_lt (c i); omega
    have hc0 : ∀ i, (0 : ℤ) ≤ ((c i).val : ℤ) := fun i => by positivity
    ext i
    · simp only [liftZ2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero, ZMod.natCast_zmod_val]
    · simp only [liftZ2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := hc i
      have := hc0 i
      omega
  right_inv a := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, liftZ2_red]
    omega

theorem splitEquiv_apply (c : Fin n → ZMod 2) (b : Fin n → ℤ) :
    splitEquiv (c, b) = liftZ2 c + (2 : ℤ) • b := rfl

/-- `q mod 2` read on the representative. -/
theorem chi_lift (E : EvenGram n) (c : Fin n → ZMod 2) :
    chi E (liftZ2 c) = if qf (E.U.map (Int.cast : ℤ → ZMod 2)) c = 0 then 1 else -1 := by
  have hred : RH.D16Rung.redModP n 2 (liftZ2 c) = c := by
    funext i
    simp [RH.D16Rung.redModP_apply, liftZ2]
  have h := qf_red 2 E.U (liftZ2 c)
  rw [hred] at h
  rw [chi, exp_pi_I_int, h]
  rcases Int.even_or_odd (qz E.U (liftZ2 c)) with he | ho
  · rw [he.natAbs.neg_one_pow, if_pos]
    rw [(ZMod.intCast_eq_zero_iff_even).2 he]
  · rw [ho.natAbs.neg_one_pow, if_neg]
    rw [(ZMod.intCast_eq_one_iff_odd).2 ho]
    decide

/-! ## 3. Poisson summation at a half-lattice shift -/

section Gauss

variable (E : EvenGram n) (hdet : E.G.det = 1) (B : Matrix (Fin n) (Fin n) ℝ)
  (hBG : Bᵀ * B = E.G.map (Int.cast : ℤ → ℝ))

/-- The Gaussian `e^{−π ‖B a‖²/2}`, as the theta term of `B ℤⁿ` at `i/2`. -/
def Fg (a : Fin n → ℤ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * ((‖phiHom B a‖ ^ 2 : ℝ) : ℂ) * (Complex.I / 2))

theorem half_im_pos : 0 < (Complex.I / 2).im := by simp

include hBG hdet in
theorem summable_Fg : Summable (Fg B) := by
  haveI := discreteTopology_latG E B hBG
  haveI := isZLattice_latG E B hBG hdet
  have hB := det_B_ne_zero E B hBG hdet
  have h := summable_thetaTerm (L := latG B) (τ := Complex.I / 2) half_im_pos
  have h2 := (Equiv.summable_iff (latEquiv B hB)).2 h
  refine h2.congr fun a => ?_
  rfl

include hBG hdet in
theorem summable_mul_Fg (g : (Fin n → ℤ) → ℂ) (hg : ∀ a, ‖g a‖ ≤ 1) : Summable fun a => g a * Fg B a := by
  refine Summable.of_norm_bounded (summable_Fg E hdet B hBG).norm fun a => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hg a)

theorem exp_pi_I_mul_I (x : ℝ) :
    Complex.exp ((Real.pi : ℂ) * Complex.I * (2 * Complex.I) * (x : ℂ)) =
      Complex.exp ((Real.pi : ℂ) * Complex.I * ((x / 4 * 4 : ℝ) : ℂ) * (Complex.I / 2) * 4) := by
  congr 1
  push_cast
  ring

include hBG hdet in
/-- **Poisson summation at the shift `B c/2`**: `Σ_b F(c + 2b) = 2^{−n/2} Σ_b F(b) e^{πi cᵀGb}`. -/
theorem poisson_shift (c : Fin n → ℤ) :
    (∑' b : Fin n → ℤ, Fg B (c + (2 : ℤ) • b)) =
      (1 / 2 : ℂ) ^ ((n : ℂ) / 2) *
        ∑' b : Fin n → ℤ, Fg B b * Complex.exp ((Real.pi : ℂ) * Complex.I * ((c ⬝ᵥ (E.G *ᵥ b) : ℤ) : ℂ)) := by
  haveI := discreteTopology_latG E B hBG
  haveI := isZLattice_latG E B hBG hdet
  have hB := det_B_ne_zero E B hBG hdet
  have hs : 0 < (Complex.I / 2).im := half_im_pos
  set K := thetaKernel (-1 / (Complex.I / 2)) (neg_one_div_im_pos hs)
  set v : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • phiHom B c with hvdef
  have hps := SPPort.SchwartzMap.poissonSummation_lattice (d := n) (L := latG B) (f := K) (v := v)
  have hcov : ZLattice.covolume (latG B) = 1 := unimodular_latG E B hBG hdet
  have hdual : SPPort.SchwartzMap.dualLattice (d := n) (latG B) = latG B := dualLattice_latG E B hBG hdet
  rw [hcov, hdual, Complex.ofReal_one, div_one, one_mul] at hps
  rw [← (latEquiv B hB).tsum_eq, ← (latEquiv B hB).tsum_eq] at hps
  have hi2 : -1 / (Complex.I / 2) = 2 * Complex.I := by
    field_simp
    rw [Complex.I_sq]
  have hL : ∀ b : Fin n → ℤ, K (v + ((latEquiv B hB b : latG B) : EuclideanSpace ℝ (Fin n))) = Fg B (c + (2 : ℤ) • b) := by
    intro b
    have hvb : v + phiHom B b = (1 / 2 : ℝ) • phiHom B (c + (2 : ℤ) • b) := by
      rw [hvdef, map_add, map_zsmul, smul_add]
      congr 1
      rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul]
      norm_num
    rw [latEquiv_apply, hvb, thetaKernel_apply, hi2, Fg]
    congr 1
    rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    push_cast
    ring_nf
  rw [tsum_congr hL] at hps
  rw [hps, ← tsum_mul_left]
  refine tsum_congr fun b => ?_
  have hF := fourier_kernel (n := n) hs (phiHom B b)
  have hsI : Complex.I / 2 / Complex.I = 1 / 2 := by field_simp
  have hin : ⟪v, phiHom B b⟫ = (1 / 2 : ℝ) * ((c ⬝ᵥ (E.G *ᵥ b) : ℤ) : ℝ) := by
    rw [hvdef, inner_smul_left, inner_phi B E.G hBG]
    simp
  rw [latEquiv_apply]
  change 𝓕 K (phiHom B b) * _ = _
  rw [hF, hsI]
  rw [show (⟪WithLp.ofLp v, WithLp.ofLp (phiHom B b)⟫_[ℝ] : ℝ) = ⟪v, phiHom B b⟫ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by simp, hin]
  rw [Fg, mul_assoc]
  congr 2
  · congr 1; ring
  · congr 1; push_cast; ring

/-! ## 4. Weighting by `(−1)^{q(c)}` and summing over `c` -/

/-- `Θ((1 + i)/2) = Σ_a (−1)^{q(a)} e^{−π ‖Ba‖²/2}`. -/
def thetaHalf : ℂ := ∑' a : Fin n → ℤ, chi E a * Fg B a

/-- The Gauss sum `Σ_{c ∈ 𝔽₂ⁿ} (−1)^{q(c)}`. -/
def gaussSum2 : ℂ := ∑ c : Fin n → ZMod 2, chi E (liftZ2 c)

theorem chi_class (a : Fin n → ℤ) : chi E a = chi E (liftZ2 (fun i => (a i : ZMod 2))) := by
  have h := splitEquiv.right_inv a
  have h' : a = liftZ2 (fun i => (a i : ZMod 2)) + (2 : ℤ) • (fun i => a i / 2) := h.symm
  conv_lhs => rw [h']
  exact chi_add_two E _ _

theorem chi_mul_psi (c b : Fin n → ℤ) :
    chi E c * Complex.exp ((Real.pi : ℂ) * Complex.I * ((c ⬝ᵥ (E.G *ᵥ b) : ℤ) : ℂ)) = chi E (c + b) * chi E b := by
  rw [chi_add]
  have := chi_sq E b
  linear_combination (chi E c * Complex.exp ((Real.pi : ℂ) * Complex.I * ((c ⬝ᵥ (E.G *ᵥ b) : ℤ) : ℂ))) * this.symm

/-- **`Σ_c (−1)^{q(c) + cᵀGb} = (−1)^{q(b)} G`.** -/
theorem char_shift (b : Fin n → ℤ) :
    (∑ c : Fin n → ZMod 2, chi E (liftZ2 c) * Complex.exp ((Real.pi : ℂ) * Complex.I *
      ((liftZ2 c ⬝ᵥ (E.G *ᵥ b) : ℤ) : ℂ))) = chi E b * gaussSum2 E := by
  simp only [chi_mul_psi]
  rw [← Finset.sum_mul, mul_comm]
  congr 1
  unfold gaussSum2
  have hred : ∀ c : Fin n → ZMod 2, chi E (liftZ2 c + b) = chi E (liftZ2 (c + fun i => (b i : ZMod 2))) := by
    intro c
    rw [chi_class E (liftZ2 c + b)]
    congr 2
    funext i
    simp [liftZ2]
  simp only [hred]
  exact Fintype.sum_equiv (Equiv.addRight fun i => (b i : ZMod 2)) _ _ (fun _ => rfl)

include hBG hdet in
/-- **`Θ((1 + i)/2) = 2^{−n/2} G Θ((1 + i)/2)`.** -/
theorem theta_half_eq : thetaHalf E B = (1 / 2 : ℂ) ^ ((n : ℂ) / 2) * gaussSum2 E * thetaHalf E B := by
  have hchi : ∀ a, ‖chi E a‖ ≤ 1 := fun a => (norm_chi E a).le
  have hsum := summable_mul_Fg E hdet B hBG (chi E) hchi
  -- regroup by classes mod 2
  have h1 : thetaHalf E B = ∑ c : Fin n → ZMod 2, chi E (liftZ2 c) * ∑' b : Fin n → ℤ, Fg B (liftZ2 c + (2 : ℤ) • b) := by
    unfold thetaHalf
    rw [← splitEquiv.tsum_eq]
    have hs2 : Summable fun p : (Fin n → ZMod 2) × (Fin n → ℤ) => chi E (splitEquiv p) * Fg B (splitEquiv p) :=
      (Equiv.summable_iff splitEquiv).2 hsum
    rw [hs2.tsum_prod, tsum_fintype]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← tsum_mul_left]
    refine tsum_congr fun b => ?_
    rw [splitEquiv_apply, chi_add_two]
  -- Poisson in each class
  have h2 : thetaHalf E B = (1 / 2 : ℂ) ^ ((n : ℂ) / 2) * ∑' b : Fin n → ℤ, Fg B b *
      ∑ c : Fin n → ZMod 2, chi E (liftZ2 c) * Complex.exp ((Real.pi : ℂ) * Complex.I *
        ((liftZ2 c ⬝ᵥ (E.G *ᵥ b) : ℤ) : ℂ)) := by
    rw [h1]
    simp only [poisson_shift E hdet B hBG]
    have hsc : ∀ c : Fin n → ZMod 2, Summable fun b : Fin n → ℤ => chi E (liftZ2 c) * (Fg B b *
        Complex.exp ((Real.pi : ℂ) * Complex.I * ((liftZ2 c ⬝ᵥ (E.G *ᵥ b) : ℤ) : ℂ))) := by
      intro c
      refine Summable.mul_left _ ?_
      have := summable_mul_Fg E hdet B hBG (fun b => Complex.exp ((Real.pi : ℂ) * Complex.I *
        ((liftZ2 c ⬝ᵥ (E.G *ᵥ b) : ℤ) : ℂ))) (fun b => by rw [exp_pi_I_int, norm_pow, norm_neg, norm_one, one_pow])
      refine this.congr fun b => ?_
      ring
    have : ∀ c : Fin n → ZMod 2, chi E (liftZ2 c) * ((1 / 2 : ℂ) ^ ((n : ℂ) / 2) * ∑' b : Fin n → ℤ, Fg B b *
        Complex.exp ((Real.pi : ℂ) * Complex.I * ((liftZ2 c ⬝ᵥ (E.G *ᵥ b) : ℤ) : ℂ))) =
        (1 / 2 : ℂ) ^ ((n : ℂ) / 2) * ∑' b : Fin n → ℤ, chi E (liftZ2 c) * (Fg B b *
          Complex.exp ((Real.pi : ℂ) * Complex.I * ((liftZ2 c ⬝ᵥ (E.G *ᵥ b) : ℤ) : ℂ))) := by
      intro c
      rw [tsum_mul_left]
      ring
    simp only [this]
    rw [← Finset.mul_sum, ← (Summable.tsum_finsetSum (fun c _ => hsc c))]
    congr 1
    refine tsum_congr fun b => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  conv_lhs => rw [h2]
  simp only [char_shift]
  have : ∀ b : Fin n → ℤ, Fg B b * (chi E b * gaussSum2 E) = gaussSum2 E * (chi E b * Fg B b) := fun b => by ring
  simp only [this]
  rw [tsum_mul_left]
  unfold thetaHalf
  ring

include hBG hdet in
/-- `thetaHalf` is the theta series of `B ℤⁿ` at `(1 + i)/2`. -/
theorem thetaHalf_eq_theta :
    thetaHalf E B = @thetaSeries n (latG B) ((1 + Complex.I) / 2) := by
  have hB := det_B_ne_zero E B hBG hdet
  unfold thetaHalf thetaSeries
  rw [← (latEquiv B hB).tsum_eq]
  refine tsum_congr fun a => ?_
  rw [thetaTerm, latEquiv_apply, chi, Fg, ← Complex.exp_add, norm_phi_sq B E.G hBG, ← two_qz]
  congr 1
  push_cast
  ring

include hBG hdet in
/-- **`Θ((1 + i)/2) ≠ 0`**: `(1 + i)/2 = −1/(i − 1)`, so it is `((i − 1)/i)^{n/2} Θ(i)`. -/
theorem theta_half_ne_zero : thetaHalf E B ≠ 0 := by
  haveI := discreteTopology_latG E B hBG
  haveI := isZLattice_latG E B hBG hdet
  rw [thetaHalf_eq_theta E hdet B hBG]
  have hw : 0 < (Complex.I - 1).im := by simp
  have hz : (1 + Complex.I) / 2 = -1 / (Complex.I - 1) := by
    have h : Complex.I - 1 ≠ 0 := by
      intro h0
      have := congrArg Complex.im h0
      simp at this
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have hE := evenNormSq_latG E B hBG
  have hU := unimodular_latG E B hBG hdet
  rw [hz, theta_S (latG B) hE hU hw]
  have hT : thetaSeries (latG B) (Complex.I - 1) = thetaSeries (latG B) Complex.I := by
    have := theta_T (latG B) hE (Complex.I - 1)
    rw [sub_add_cancel] at this
    exact this.symm
  rw [hT]
  refine mul_ne_zero ?_ (theta_I_ne_zero (latG B))
  have hne : (Complex.I - 1) / Complex.I ≠ 0 := by
    refine div_ne_zero ?_ Complex.I_ne_zero
    intro h0
    have := congrArg Complex.im h0
    simp at this
  rw [Complex.cpow_def_of_ne_zero hne]
  exact Complex.exp_ne_zero _

include hBG hdet in
/-- **The Gauss sum of `L/2L`**: `2^{−n/2} G = 1`. -/
theorem gauss_two_cpow : (1 / 2 : ℂ) ^ ((n : ℂ) / 2) * gaussSum2 E = 1 := by
  have h := theta_half_eq E hdet B hBG
  have hne := theta_half_ne_zero E hdet B hBG
  have := mul_right_cancel₀ hne (h.symm.trans (one_mul _).symm)
  exact this

end Gauss

/-! ## 5. The zeros of `q` mod 2 -/

/-- **`Σ_{c ∈ 𝔽₂^{2m}} (−1)^{q(c)} = 2^m`** for a positive definite even Gram matrix of determinant 1. -/
theorem gauss_two (E : EvenGram n) (hdet : E.G.det = 1) (hpos : (E.G.map (Int.cast : ℤ → ℝ)).PosDef) (m : ℕ)
    (hn : n = 2 * m) : gaussSum2 E = 2 ^ m := by
  obtain ⟨B, hBG⟩ := gram_factor _ hpos
  have h := gauss_two_cpow E hdet B hBG
  have hm : (n : ℂ) / 2 = ((m : ℕ) : ℂ) := by rw [hn]; push_cast; ring
  rw [hm, Complex.cpow_natCast, div_pow, one_pow] at h
  have h2 : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp at h
  exact h

/-- **The number of zeros of `q` on `𝔽₂^{2(k+1)}`**, as the neighbour count wants it:
`#{q = 0} − 1 = (2^{k+1} − 1)(2^k + 1)`. -/
theorem card_qf_zero_two (E : EvenGram n) (hdet : E.G.det = 1) (hpos : (E.G.map (Int.cast : ℤ → ℝ)).PosDef) (k : ℕ)
    (hn : n = 2 * (k + 1)) :
    ((((univ : Finset (Fin n → ZMod 2)).filter fun x => qf (E.U.map (Int.cast : ℤ → ZMod 2)) x = 0).card : ℕ) :
        ℤ) - 1 = ((2 : ℤ) ^ (k + 1) - 1) * ((2 : ℤ) ^ k + 1) := by
  have hg := gauss_two E hdet hpos (k + 1) hn
  unfold gaussSum2 at hg
  simp only [chi_lift] at hg
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const] at hg
  set Z := ((univ : Finset (Fin n → ZMod 2)).filter fun x => qf (E.U.map (Int.cast : ℤ → ZMod 2)) x = 0).card
  set Zc := ((univ : Finset (Fin n → ZMod 2)).filter fun x => ¬ qf (E.U.map (Int.cast : ℤ → ZMod 2)) x = 0).card
  have hsplit : Z + Zc = 2 ^ n := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n → ZMod 2)))
      (p := fun x => qf (E.U.map (Int.cast : ℤ → ZMod 2)) x = 0)
    rw [Finset.card_univ] at this
    simpa using this
  simp only [nsmul_eq_mul, mul_one, mul_neg] at hg
  have h1c : (((Z : ℤ) - (Zc : ℤ) : ℤ) : ℂ) = ((2 ^ (k + 1) : ℤ) : ℂ) := by
    push_cast
    linear_combination hg
  have h1 : (Z : ℤ) - (Zc : ℤ) = 2 * 2 ^ k := by
    have := (Int.cast_inj (α := ℂ)).1 h1c
    rw [this]
    ring
  have h2 : (Z : ℤ) + (Zc : ℤ) = 4 * (2 ^ k) ^ 2 := by
    have : ((Z + Zc : ℕ) : ℤ) = ((2 ^ n : ℕ) : ℤ) := by rw [hsplit]
    push_cast at this
    rw [this, hn]
    ring
  have h3 : (Z : ℤ) = 2 * (2 ^ k) ^ 2 + 2 ^ k := by linarith
  rw [h3]
  ring

end RH.WittSixteen.RankN

#print axioms RH.WittSixteen.RankN.fourier_kernel
#print axioms RH.WittSixteen.RankN.exp_pi_I_int
#print axioms RH.WittSixteen.RankN.chi_add
#print axioms RH.WittSixteen.RankN.chi_add_two
#print axioms RH.WittSixteen.RankN.chi_lift
#print axioms RH.WittSixteen.RankN.splitEquiv
#print axioms RH.WittSixteen.RankN.summable_Fg
#print axioms RH.WittSixteen.RankN.poisson_shift
#print axioms RH.WittSixteen.RankN.chi_class
#print axioms RH.WittSixteen.RankN.char_shift
#print axioms RH.WittSixteen.RankN.theta_half_eq
#print axioms RH.WittSixteen.RankN.thetaHalf_eq_theta
#print axioms RH.WittSixteen.RankN.theta_half_ne_zero
#print axioms RH.WittSixteen.RankN.gauss_two_cpow
#print axioms RH.WittSixteen.RankN.gauss_two
#print axioms RH.WittSixteen.RankN.card_qf_zero_two
