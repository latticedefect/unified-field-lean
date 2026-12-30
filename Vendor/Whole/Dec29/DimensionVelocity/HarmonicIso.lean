import Vendor.Whole.Dec29.DimensionVelocity.HarmonicTheta16

/-!
# The harmonic theta series of `E8` along every isotropic direction, and a direction that sees `Δ E₆`

`RH.E8Harmonic` (Dec18, `E8HarmonicTheta.lean`) proves the `S` law of the Jacobi form of `E8` for every `z ∈ ℂ⁸`
(`jacobiE8_S`: `J(−1/τ, z/τ) = τ⁴ e^{πi Σ zᵢ²/τ} J(τ, z)`) and its lattice sum for every `z` (`hasSum_e8TermZ`), but
builds the harmonic series only along `u = (1, i, 0, …, 0)`. Here the same construction is made along every isotropic
`u ∈ ℂ⁸` (`Σ uᵢ² = 0`), where `e^{πi Σ (wuᵢ)²/τ} = 1` (`dirV_isotropic`):

* `harmSumV u k τ = ∑_{x ∈ E8} (x·u)ᵏ e^{πiτ|x|²/4}` (doubled coordinates) converges absolutely on `ℍ`; the bound is
  `‖x·u‖ ≤ Σᵢ ‖uᵢ‖ |xᵢ|` (`norm_dotV_le`) against the Gaussian over all eight coordinates
  (`summable_lattice_boundV`, a product of eight one-dimensional Jacobi bounds by `hasSum_prod_pi`).
* `J(τ, wu) = ∑ₖ (πi)ᵏ/k! harmSumV u k τ wᵏ` (`hasSum_jacobiE8_isoV`), hence `harmSumV u k (−1/τ) = τ^{k+4} harmSumV u k τ`
  (`harmSumV_S`) and `harmSumV u k (τ + 1) = harmSumV u k τ` (`harmSumV_add_one`).
* `thetaV u hu k : ModularForm 𝒮ℒ (k + 4)`, `Θ_{u,k} = ∑_{v ∈ E8} (v·u)ᵏ q^{|v|²/2}`, with coefficients `harmCoeffV u k n`
  (`thetaV_coeff`), and `∑_{S_n} (y·u)ᵏ = 2ᵏ harmCoeffV u k n` on every shell (`shell_harmV`).
* The level-one dimensions then fix every series up to its `q¹` coefficient, for every isotropic `u`:
  degree 4 is `0` (`harmCoeffV_four`), degree 8 is `c τ(n)`, degree 12 is `c a(n)` (`Δ E₄`), degree 14 is `c b(n)`
  (`Δ E₆`), degree 16 is `c c(n)` (`Δ E₈`), with `c = harmCoeffV u k 1` the root sum over `2ᵏ`.
* `u14 = (1, 1, 1, 1, 1, i, 2i, 0)` is isotropic (`u14_isotropic`: `5 − 1 − 4 = 0`) and sees degree 14: over the 240 roots
  `∑ (x·u14)¹⁴ = −147603456000` (`sum_roots_iso14`, kernel computation in `ℤ[i]`), so
  `∑_{S_n} (y·u14)¹⁴ = −147603456000 b(n)` (`shell_harm_iso14`), where `(1, i, 0, …)` gives `0` (`shell_harm_fourteen`).
  In degree 8 the same direction gives `∑ (x·u14)⁸ = 1873920` and `∑_{S_n} (y·u14)⁸ = 1873920 τ(n)` (`shell_harm_iso8`).
-/

set_option autoImplicit false

namespace RH.DimensionVelocity.HarmTheta

open Complex ModularForm RH.E8Harmonic
open scoped Real MatrixGroups

/-! ## The direction `u` -/

/-- `x·u = Σ xᵢ uᵢ`. -/
noncomputable def dotV (u : Fin 8 → ℂ) (x : Fin 8 → ℤ) : ℂ := ∑ i, (x i : ℂ) * u i

/-- The bound `Σ ‖uᵢ‖ |xᵢ|` for `‖x·u‖`. -/
noncomputable def bndV (u : Fin 8 → ℂ) (x : Fin 8 → ℤ) : ℝ := ∑ i, ‖u i‖ * |(x i : ℝ)|

theorem bndV_nonneg (u : Fin 8 → ℂ) (x : Fin 8 → ℤ) : 0 ≤ bndV u x :=
  Finset.sum_nonneg fun i _ ↦ by positivity

theorem sum_mul_dirV (u : Fin 8 → ℂ) (x : Fin 8 → ℤ) (w : ℂ) : ∑ i, (x i : ℂ) * (w * u i) = w * dotV u x := by
  rw [dotV, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem dirV_isotropic {u : Fin 8 → ℂ} (hu : ∑ i, u i ^ 2 = 0) (w : ℂ) : ∑ i, (w * u i) ^ 2 = 0 := by
  simp only [mul_pow, ← Finset.mul_sum, hu, mul_zero]

theorem norm_dotV_le (u : Fin 8 → ℂ) (x : Fin 8 → ℤ) : ‖dotV u x‖ ≤ bndV u x := by
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [norm_mul, Complex.norm_intCast, mul_comm]

open RH.Thesis.PackingE8 in
/-- The summand `(x·u)ᵏ e^{πiτ|x|²/4}` on `E8` (doubled coordinates). -/
noncomputable def harmTermV (u : Fin 8 → ℂ) (k : ℕ) (τ : ℂ) (x : Fin 8 → ℤ) : ℂ :=
  if InE8 x then dotV u x ^ k * cexp (π * I * τ * ((∑ i, x i ^ 2 : ℤ) : ℂ) / 4) else 0

/-- `∑_{x ∈ E8} (x·u)ᵏ e^{πiτ|x|²/4}`: the theta series of `E8` with the weight `(x·u)ᵏ`. -/
noncomputable def harmSumV (u : Fin 8 → ℂ) (k : ℕ) (τ : ℂ) : ℂ := ∑' x, harmTermV u k τ x

/-! ## Convergence -/

/-- The bound `e^{−πt|x|²/4 + Σ aᵢ|xᵢ|}` is summable over `ℤ⁸`, for every weight vector `a`. -/
theorem summable_lattice_boundV {t : ℝ} (ht : 0 < t) (a : Fin 8 → ℝ) :
    Summable fun x : Fin 8 → ℤ ↦
      Real.exp (-π * t * ((∑ i, x i ^ 2 : ℤ) : ℝ) / 4 + ∑ i, a i * |(x i : ℝ)|) := by
  let b : Fin 8 → ℤ → ℂ := fun i m ↦ (Real.exp (-π * (t / 4) * m ^ 2 + a i * |(m : ℝ)|) : ℂ)
  have hb : ∀ i, Summable fun m ↦ ‖b i m‖ := fun i ↦ by
    refine (summable_gauss_exp_abs (by positivity : 0 < t / 4) (a i)).congr fun m ↦ ?_
    simp only [b, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ((hasSum_prod_pi b hb).1).congr fun x ↦ ?_
  simp only [b, ← Complex.ofReal_prod, Complex.norm_real]
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ ↦ (Real.exp_pos _).le), ← Real.exp_sum]
  congr 1
  simp only [Fin.sum_univ_eight]
  push_cast
  ring

theorem norm_harmTermV_le (u : Fin 8 → ℂ) (k : ℕ) (τ : ℂ) (x : Fin 8 → ℤ) :
    ‖harmTermV u k τ x‖ ≤ ‖dotV u x‖ ^ k * Real.exp (-π * τ.im * ((∑ i, x i ^ 2 : ℤ) : ℝ) / 4) := by
  unfold harmTermV
  split_ifs
  · have hre : (π * I * τ * ((∑ i, x i ^ 2 : ℤ) : ℂ) / 4).re = -π * τ.im * ((∑ i, x i ^ 2 : ℤ) : ℝ) / 4 := by
      rw [show (π : ℂ) * I * τ * ((∑ i, x i ^ 2 : ℤ) : ℂ) / 4 =
          ((π * ((∑ i, x i ^ 2 : ℤ) : ℝ) / 4 : ℝ) : ℂ) * (I * τ) by push_cast; ring,
        Complex.re_ofReal_mul, Complex.I_mul_re]
      ring
    rw [norm_mul, norm_pow, Complex.norm_exp, hre]
  · rw [norm_zero]; positivity

theorem pow_le_factorial_mul_exp_bndV (u : Fin 8 → ℂ) (k : ℕ) (x : Fin 8 → ℤ) :
    ‖dotV u x‖ ^ k ≤ k.factorial * Real.exp (bndV u x) := by
  have := Real.pow_div_factorial_le_exp (‖dotV u x‖) (norm_nonneg _) k
  rw [div_le_iff₀ (by positivity)] at this
  calc ‖dotV u x‖ ^ k ≤ Real.exp ‖dotV u x‖ * k.factorial := this
    _ ≤ Real.exp (bndV u x) * k.factorial := by gcongr; exact norm_dotV_le u x
    _ = _ := mul_comm _ _

theorem summable_harm_boundV (u : Fin 8 → ℂ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable fun x : Fin 8 → ℤ ↦ ‖dotV u x‖ ^ k * Real.exp (-π * t * ((∑ i, x i ^ 2 : ℤ) : ℝ) / 4) := by
  refine Summable.of_nonneg_of_le (fun x ↦ by positivity) (fun x ↦ ?_)
    ((summable_lattice_boundV ht (fun i ↦ ‖u i‖)).mul_left (k.factorial : ℝ))
  calc ‖dotV u x‖ ^ k * Real.exp (-π * t * ((∑ i, x i ^ 2 : ℤ) : ℝ) / 4)
      ≤ (k.factorial * Real.exp (bndV u x)) * Real.exp (-π * t * ((∑ i, x i ^ 2 : ℤ) : ℝ) / 4) := by
        gcongr; exact pow_le_factorial_mul_exp_bndV u k x
    _ = k.factorial * Real.exp (-π * t * ((∑ i, x i ^ 2 : ℤ) : ℝ) / 4 + ∑ i, ‖u i‖ * |(x i : ℝ)|) := by
      rw [Real.exp_add, bndV]; ring

/-- The weighted lattice sum converges absolutely on `ℍ`. -/
theorem summable_harmTermV (u : Fin 8 → ℂ) (k : ℕ) {τ : ℂ} (hτ : 0 < τ.im) : Summable (harmTermV u k τ) :=
  Summable.of_norm_bounded (summable_harm_boundV u k hτ) (norm_harmTermV_le u k τ)

/-! ## The Jacobi form along `u` as a power series, and the transformation laws -/

/-- The double series `harmTermV u k τ x · (πiw)ᵏ/k!` over `E8 × ℕ`. -/
noncomputable def isoGV (u : Fin 8 → ℂ) (τ w : ℂ) (p : (Fin 8 → ℤ) × ℕ) : ℂ :=
  harmTermV u p.2 τ p.1 * ((π * I * w) ^ p.2 / p.2.factorial)

/-- **`J(τ, wu) = ∑ₖ (πi)ᵏ/k! · harmSumV u k τ · wᵏ`** for every `u ∈ ℂ⁸`. -/
theorem hasSum_jacobiE8_isoV (u : Fin 8 → ℂ) {τ : ℂ} (hτ : 0 < τ.im) (w : ℂ) :
    HasSum (fun k : ℕ ↦ (π * I) ^ k / k.factorial * harmSumV u k τ * w ^ k)
      (jacobiE8 τ fun i ↦ w * u i) := by
  let B : (Fin 8 → ℤ) × ℕ → ℝ := fun p ↦ Real.exp (-π * τ.im * ((∑ i, p.1 i ^ 2 : ℤ) : ℝ) / 4) *
      ((π * ‖w‖ * bndV u p.1) ^ p.2 / p.2.factorial)
  have hB : Summable B := by
    refine (summable_prod_of_nonneg (fun p ↦ ?_)).mpr ⟨fun x ↦ ?_, ?_⟩
    · have := bndV_nonneg u p.1
      positivity
    · simp only [B]; exact (Real.summable_pow_div_factorial _).mul_left _
    · refine (summable_lattice_boundV hτ (fun i ↦ π * ‖w‖ * ‖u i‖)).congr fun x ↦ ?_
      have hs : ∑ i, π * ‖w‖ * ‖u i‖ * |(x i : ℝ)| = π * ‖w‖ * bndV u x := by
        rw [bndV, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have := ((NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (π * ‖w‖ * bndV u x)).mul_left
        (Real.exp (-π * τ.im * ((∑ i, x i ^ 2 : ℤ) : ℝ) / 4))).tsum_eq
      rw [hs, this, ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
  have hpiw : ‖(π : ℂ) * I * w‖ = π * ‖w‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hGB : ∀ p, ‖isoGV u τ w p‖ ≤ B p := fun p ↦ by
    have h2 : ‖dotV u p.1‖ * (π * ‖w‖) ≤ π * ‖w‖ * bndV u p.1 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (norm_dotV_le _ _) (by positivity)
    calc ‖isoGV u τ w p‖ = ‖harmTermV u p.2 τ p.1‖ * ((π * ‖w‖) ^ p.2 / p.2.factorial) := by
          simp only [isoGV, norm_mul, norm_div, norm_pow, hpiw, Complex.norm_natCast]
      _ ≤ (‖dotV u p.1‖ ^ p.2 * Real.exp (-π * τ.im * ((∑ i, p.1 i ^ 2 : ℤ) : ℝ) / 4)) *
          ((π * ‖w‖) ^ p.2 / p.2.factorial) := by gcongr; exact norm_harmTermV_le _ _ _ _
      _ = Real.exp (-π * τ.im * ((∑ i, p.1 i ^ 2 : ℤ) : ℝ) / 4) *
          ((‖dotV u p.1‖ * (π * ‖w‖)) ^ p.2 / p.2.factorial) := by rw [mul_pow]; ring
      _ ≤ B p := by simp only [B]; gcongr
  have hG : Summable (isoGV u τ w) := Summable.of_norm_bounded hB hGB
  have hfx : ∀ x, HasSum (fun k ↦ isoGV u τ w (x, k)) (e8TermZ τ (fun i ↦ w * u i) x) := by
    intro x
    simp only [isoGV, harmTermV, e8TermZ, sum_mul_dirV]
    split_ifs
    · have he := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (π * I * (w * dotV u x))
      rw [← Complex.exp_eq_exp_ℂ] at he
      rw [Complex.exp_add]
      refine (he.mul_left (cexp (π * I * τ * ((∑ i, x i ^ 2 : ℤ) : ℂ) / 4))).congr_fun fun k ↦ ?_
      rw [mul_pow, mul_pow, mul_pow]
      ring
    · simp
  have hfk : ∀ k, HasSum (fun x ↦ isoGV u τ w (x, k)) ((π * I) ^ k / k.factorial * harmSumV u k τ * w ^ k) := by
    intro k
    have h0 := (summable_harmTermV u k hτ).hasSum.mul_right ((π * I * w) ^ k / k.factorial)
    have h : HasSum (fun x ↦ isoGV u τ w (x, k)) (harmSumV u k τ * ((π * I * w) ^ k / k.factorial)) :=
      h0.congr_fun fun x ↦ rfl
    rwa [show harmSumV u k τ * ((π * I * w) ^ k / k.factorial) =
      (π * I) ^ k / k.factorial * harmSumV u k τ * w ^ k by rw [mul_pow]; ring] at h
  have h1 : HasSum (fun x ↦ e8TermZ τ (fun i ↦ w * u i) x) (∑' p, isoGV u τ w p) :=
    hG.hasSum.prod_fiberwise hfx
  have hval : ∑' p, isoGV u τ w p = jacobiE8 τ (fun i ↦ w * u i) := h1.unique (hasSum_e8TermZ _ hτ)
  have hswap : HasSum (isoGV u τ w ∘ (Equiv.prodComm ℕ (Fin 8 → ℤ))) (∑' p, isoGV u τ w p) :=
    ((Equiv.prodComm ℕ (Fin 8 → ℤ)).hasSum_iff).mpr hG.hasSum
  rw [← hval]
  exact hswap.prod_fiberwise fun k ↦ (hfk k).congr_fun fun x ↦ rfl

/-- **The `S` law along an isotropic `u`**: `harmSumV u k (−1/τ) = τ^{k+4} harmSumV u k τ`, from `jacobiE8_S`, where
`e^{πi Σ (wuᵢ)²/τ} = 1`. -/
theorem harmSumV_S {u : Fin 8 → ℂ} (hu : ∑ i, u i ^ 2 = 0) (k : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    harmSumV u k (-1 / τ) = τ ^ (k + 4) * harmSumV u k τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have key : ∀ w : ℂ, HasSum (fun k ↦ ((π * I) ^ k / k.factorial * harmSumV u k (-1 / τ) * τ⁻¹ ^ k) * w ^ k)
      (τ ^ 4 * jacobiE8 τ fun i ↦ w * u i) := by
    intro w
    have h := hasSum_jacobiE8_isoV u (im_neg_inv_pos hτ) (w / τ)
    have hS := jacobiE8_S (fun i ↦ w * u i) hτ0
    rw [dirV_isotropic hu, mul_zero, zero_div, Complex.exp_zero, mul_one] at hS
    have hf : (fun i ↦ w / τ * u i) = (fun i ↦ w * u i / τ) := by funext i; ring
    rw [hf, hS] at h
    refine h.congr_fun fun k ↦ ?_
    rw [div_pow, inv_pow]
    ring
  have key2 : ∀ w : ℂ, HasSum (fun k ↦ (τ ^ 4 * ((π * I) ^ k / k.factorial * harmSumV u k τ)) * w ^ k)
      (τ ^ 4 * jacobiE8 τ fun i ↦ w * u i) := fun w ↦ by
    refine ((hasSum_jacobiE8_isoV u hτ w).mul_left (τ ^ 4)).congr_fun fun k ↦ ?_
    ring
  have hc := coeff_eq_of_hasSum key key2 k
  have hA : (π * I) ^ k / (k.factorial : ℂ) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) I_ne_zero))
      (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  set A := (π * I) ^ k / (k.factorial : ℂ)
  set H' := harmSumV u k (-1 / τ)
  have hτk : τ⁻¹ ^ k * τ ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hτ0, one_pow]
  calc H' = (A * H' * τ⁻¹ ^ k) * τ ^ k / A := by
        rw [show A * H' * τ⁻¹ ^ k * τ ^ k / A = H' * (τ⁻¹ ^ k * τ ^ k) * (A / A) by ring, hτk, div_self hA,
          mul_one, mul_one]
    _ = (τ ^ 4 * (A * harmSumV u k τ)) * τ ^ k / A := by rw [hc]
    _ = τ ^ (k + 4) * harmSumV u k τ := by
        rw [show τ ^ 4 * (A * harmSumV u k τ) * τ ^ k / A = τ ^ (k + 4) * harmSumV u k τ * (A / A) by ring,
          div_self hA, mul_one]

/-- **The `T` law**: `harmSumV u k (τ + 1) = harmSumV u k τ`, `E8` being even. -/
theorem harmSumV_add_one (u : Fin 8 → ℂ) (k : ℕ) (τ : ℂ) : harmSumV u k (τ + 1) = harmSumV u k τ := by
  unfold harmSumV
  congr 1
  funext x
  unfold harmTermV
  split_ifs with hx
  · obtain ⟨m, hm⟩ := RH.E8Modular.eight_dvd_of_inE8 hx
    congr 1
    rw [hm]
    push_cast
    rw [show (π : ℂ) * I * (τ + 1) * (8 * (m : ℂ)) / 4 = π * I * τ * (8 * m) / 4 + (m : ℂ) * (2 * π * I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rfl

/-- `harmSumV u k` is holomorphic on the upper half plane. -/
theorem differentiableOn_harmSumV (u : Fin 8 → ℂ) (k : ℕ) :
    DifferentiableOn ℂ (harmSumV u k) {τ : ℂ | 0 < τ.im} := by
  intro τ hτ
  have hτ' : 0 < τ.im := hτ
  have hε : 0 < τ.im / 2 := by linarith
  have hU : IsOpen {w : ℂ | τ.im / 2 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have h := Complex.differentiableOn_tsum_of_summable_norm (summable_harm_boundV u k hε)
    (F := fun x w ↦ harmTermV u k w x) (U := {w : ℂ | τ.im / 2 < w.im})
    (fun x ↦ by
      unfold harmTermV
      split_ifs
      · fun_prop
      · exact differentiableOn_const 0) hU
    (fun x w hw ↦ by
      have hQ : (0 : ℝ) ≤ ((∑ i, x i ^ 2 : ℤ) : ℝ) := by
        exact_mod_cast Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
      have hw' : τ.im / 2 < w.im := hw
      refine (norm_harmTermV_le u k w x).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
      nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hQ) (sub_nonneg.mpr hw'.le)])
  exact (h.differentiableAt (hU.mem_nhds (by show τ.im / 2 < τ.im; linarith))).differentiableWithinAt

/-! ## The modular form `Θ_{u,k}` -/

/-- `Θ_{u,k}(τ) = ∑_{v ∈ E8} (v·u)ᵏ e^{πiτ|v|²}` (`v = x/2`). -/
noncomputable def thetaVfun (u : Fin 8 → ℂ) (k : ℕ) (τ : ℂ) : ℂ := harmSumV u k τ / 2 ^ k

theorem thetaVfun_S {u : Fin 8 → ℂ} (hu : ∑ i, u i ^ 2 = 0) (k : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    thetaVfun u k (-1 / τ) = τ ^ (k + 4) * thetaVfun u k τ := by
  rw [thetaVfun, thetaVfun, harmSumV_S hu k hτ]; ring

theorem thetaVfun_add_one (u : Fin 8 → ℂ) (k : ℕ) (τ : ℂ) : thetaVfun u k (τ + 1) = thetaVfun u k τ := by
  rw [thetaVfun, thetaVfun, harmSumV_add_one]

/-- `Θ_{u,k}` on the upper half plane. -/
noncomputable def thetaVH (u : Fin 8 → ℂ) (k : ℕ) (τ : UpperHalfPlane) : ℂ := thetaVfun u k τ

theorem thetaVH_slash_T (u : Fin 8 → ℂ) (k : ℕ) : thetaVH u k ∣[((k : ℤ) + 4)] ModularGroup.T = thetaVH u k := by
  funext τ
  rw [slash_action_eq'_iff, thetaVH, thetaVH, UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
  have h10 : ((ModularGroup.T 1 0 : ℤ) : ℂ) = 0 := by simp [ModularGroup.T]
  have h11 : ((ModularGroup.T 1 1 : ℤ) : ℂ) = 1 := by simp [ModularGroup.T]
  rw [h10, h11]
  push_cast
  rw [add_comm, thetaVfun_add_one]
  simp

theorem thetaVH_slash_S {u : Fin 8 → ℂ} (hu : ∑ i, u i ^ 2 = 0) (k : ℕ) :
    thetaVH u k ∣[((k : ℤ) + 4)] ModularGroup.S = thetaVH u k := by
  funext τ
  rw [slash_action_eq'_iff, thetaVH, thetaVH, UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk]
  have h10 : ((ModularGroup.S 1 0 : ℤ) : ℂ) = 1 := by simp [ModularGroup.S]
  have h11 : ((ModularGroup.S 1 1 : ℤ) : ℂ) = 0 := by simp [ModularGroup.S]
  rw [h10, h11, show (-(τ : ℂ))⁻¹ = -1 / τ by rw [inv_neg, neg_div, one_div], thetaVfun_S hu k τ.im_pos]
  have hw : ((k : ℤ) + 4) = ((k + 4 : ℕ) : ℤ) := by push_cast; ring
  rw [hw, zpow_natCast]
  simp

theorem thetaVH_slash {u : Fin 8 → ℂ} (hu : ∑ i, u i ^ 2 = 0) (k : ℕ) (γ : SL(2, ℤ)) :
    thetaVH u k ∣[((k : ℤ) + 4)] γ = thetaVH u k :=
  SlashInvariantForm.slash_action_generators_SL2Z (thetaVH_slash_S hu k) (thetaVH_slash_T u k) γ

open RH.Thesis.PackingE8 in
/-- The `q`-coefficients of `Θ_{u,k}`: `∑_{v ∈ E8, |v|² = 2n} (v·u)ᵏ`. -/
noncomputable def harmCoeffV (u : Fin 8 → ℂ) (k n : ℕ) : ℂ :=
  ∑' x : {x : Fin 8 → ℤ | InE8 x ∧ ∑ i, x i ^ 2 = 8 * n}, (dotV u x / 2) ^ k

open RH.Thesis.PackingE8 in
/-- **The `q`-expansion of `Θ_{u,k}`**: `Θ_{u,k}(τ) = ∑ₙ harmCoeffV u k n · qⁿ`. -/
theorem hasSum_thetaV_qExpansion (u : Fin 8 → ℂ) (k : ℕ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ ↦ harmCoeffV u k n • Function.Periodic.qParam 1 τ ^ n) (thetaVfun u k τ) := by
  let N : (Fin 8 → ℤ) → ℕ := fun x ↦ ((∑ i, x i ^ 2) / 8).toNat
  have h := ((summable_harmTermV u k hτ).hasSum.div_const (2 ^ k)).tsum_fiberwise N
  refine h.congr_fun fun n ↦ ?_
  set A : Set (Fin 8 → ℤ) := {x | InE8 x ∧ ∑ i, x i ^ 2 = 8 * n} with hAdef
  have hind : (N ⁻¹' {n}).indicator (fun x ↦ harmTermV u k τ x / 2 ^ k) =
      A.indicator (fun x ↦ (dotV u x / 2) ^ k * Function.Periodic.qParam 1 τ ^ n) := by
    funext x
    by_cases hx : InE8 x
    · obtain ⟨m, hm⟩ := RH.E8Modular.eight_dvd_of_inE8 hx
      have hNx : N x = m.toNat := by simp [N, hm]
      have hmem : x ∈ A ↔ x ∈ N ⁻¹' {n} := by
        simp only [hAdef, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, hNx, hm, hx, true_and]
        have hk0 : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
        omega
      by_cases hA : x ∈ A
      · rw [Set.indicator_of_mem (hmem.mp hA), Set.indicator_of_mem hA, harmTermV, if_pos hx, hA.2,
          Function.Periodic.qParam, ← Complex.exp_nat_mul, div_pow]
        push_cast
        rw [show (π : ℂ) * I * τ * (8 * (n : ℂ)) / 4 = (n : ℂ) * (2 * π * I * τ / 1) by ring]
        ring
      · rw [Set.indicator_of_notMem (fun h ↦ hA (hmem.mpr h)), Set.indicator_of_notMem hA]
    · have hA : x ∉ A := fun h ↦ hx h.1
      rw [Set.indicator_of_notMem hA]
      by_cases hN : x ∈ N ⁻¹' {n}
      · rw [Set.indicator_of_mem hN, harmTermV, if_neg hx, zero_div]
      · rw [Set.indicator_of_notMem hN]
  rw [tsum_subtype (N ⁻¹' {n}) (fun x ↦ harmTermV u k τ x / 2 ^ k), hind,
    ← tsum_subtype A (fun x ↦ (dotV u x / 2) ^ k * Function.Periodic.qParam 1 τ ^ n), tsum_mul_right, smul_eq_mul,
    harmCoeffV]

/-- **`Θ_{u,k}` is a modular form of weight `k + 4` for `SL₂(ℤ)`**, for every isotropic `u` and every `k`. -/
noncomputable def thetaV (u : Fin 8 → ℂ) (hu : ∑ i, u i ^ 2 = 0) (k : ℕ) : ModularForm 𝒮ℒ ((k : ℤ) + 4) where
  toFun := thetaVH u k
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact thetaVH_slash hu k A
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine DifferentiableOn.congr (f := thetaVfun u k)
      (fun z hz ↦ ((differentiableOn_harmSumV u k z hz).div_const (2 ^ k))) fun z hz ↦ ?_
    simp [thetaVH, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [thetaVH_slash hu k γ]
    exact UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion one_pos
      fun τ ↦ hasSum_thetaV_qExpansion u k τ.im_pos

theorem thetaV_coeff (u : Fin 8 → ℂ) (hu : ∑ i, u i ^ 2 = 0) (k n : ℕ) :
    PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 ⇑(thetaV u hu k)) = harmCoeffV u k n :=
  (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL (f := thetaV u hu k)
    (fun τ ↦ hasSum_thetaV_qExpansion u k τ.im_pos) n).symm

/-- `Θ_{u,k}` has constant term `0` for `k ≥ 1`. -/
theorem harmCoeffV_zero (u : Fin 8 → ℂ) {k : ℕ} (hk : 1 ≤ k) : harmCoeffV u k 0 = 0 := by
  unfold harmCoeffV
  refine (tsum_congr fun x ↦ ?_).trans tsum_zero
  obtain ⟨-, h⟩ := x.2
  have h' : ∑ i, (x : Fin 8 → ℤ) i ^ 2 = 0 := by simpa using h
  have hx : ∀ i, (x : Fin 8 → ℤ) i = 0 := fun i ↦ by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ((x : Fin 8 → ℤ) j))).mp h' i
      (Finset.mem_univ i)
    simpa using this
  have hd : dotV u (x : Fin 8 → ℤ) = 0 := by simp [dotV, hx]
  rw [hd, zero_div, zero_pow (by omega)]

/-- **`∑_{S_n} (y·u)ᵏ = 2ᵏ harmCoeffV u k n`** on every shell, in every degree, for every `u`. -/
theorem shell_harmV (u : Fin 8 → ℂ) (k n : ℕ) :
    ∑ x ∈ RH.E8Anisotropy.e8ShellDbl n, dotV u x ^ k = 2 ^ k * harmCoeffV u k n := by
  rw [harmCoeffV, set_eq_shell,
    Finset.tsum_subtype' (RH.E8Anisotropy.e8ShellDbl n) (fun x ↦ (dotV u x / 2) ^ k)]
  simp only [div_pow, ← Finset.sum_div]
  field_simp

/-! ## Every isotropic direction, degrees 4, 8, 12, 14, 16 -/

/-- Degree 4: `Θ_{u,4}` is a cusp form of weight 8 < 12, so `0`. -/
theorem thetaV_four_eq_zero {u : Fin 8 → ℂ} (hu : ∑ i, u i ^ 2 = 0) : thetaV u hu 4 = 0 := by
  have h0 : PowerSeries.coeff 0 (UpperHalfPlane.qExpansion 1 ⇑(thetaV u hu 4)) = 0 := by
    rw [thetaV_coeff, harmCoeffV_zero u (by norm_num)]
  have hr : Module.rank ℂ (CuspForm 𝒮ℒ (((4 : ℕ) : ℤ) + 4)) = 0 :=
    CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num)
  have hc : ModularForm.toCuspForm (thetaV u hu 4) h0 = 0 := rank_zero_iff_forall_zero.mp hr _
  ext τ
  have := congrArg (fun f : CuspForm 𝒮ℒ (((4 : ℕ) : ℤ) + 4) ↦ f τ) hc
  simpa using this

theorem harmCoeffV_four {u : Fin 8 → ℂ} (hu : ∑ i, u i ^ 2 = 0) (n : ℕ) : harmCoeffV u 4 n = 0 := by
  rw [← thetaV_coeff u hu, thetaV_four_eq_zero hu]
  simp [UpperHalfPlane.qExpansion_zero]

/-- **`∑_{S_n} (y·u)⁴ = 0`** on every shell, for every isotropic `u`. -/
theorem shell_harmV_four {u : Fin 8 → ℂ} (hu : ∑ i, u i ^ 2 = 0) (n : ℕ) :
    ∑ x ∈ RH.E8Anisotropy.e8ShellDbl n, dotV u x ^ 4 = 0 := by
  rw [shell_harmV, harmCoeffV_four hu, mul_zero]

/-- Degree 8: `Θ_{u,8} ∈ S₁₂ = ℂ Δ`. -/
theorem exists_qExpansion_thetaV_eight {u : Fin 8 → ℂ} (hu : ∑ i, u i ^ 2 = 0) :
    ∃ c : ℂ, UpperHalfPlane.qExpansion 1 ⇑(thetaV u hu 8) =
      c • UpperHalfPlane.qExpansion 1 ModularForm.discriminant := by
  have h0 : PowerSeries.coeff 0 (UpperHalfPlane.qExpansion 1 ⇑(thetaV u hu 8)) = 0 := by
    rw [thetaV_coeff, harmCoeffV_zero u (by norm_num)]
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve
    (CuspForm.mcast (by norm_num) (ModularForm.toCuspForm (thetaV u hu 8) h0))
  have hfun : (⇑(thetaV u hu 8) : UpperHalfPlane → ℂ) = c • ⇑CuspForm.discriminant := by
    have := congrArg (fun f : CuspForm 𝒮ℒ 12 ↦ (f : UpperHalfPlane → ℂ)) hc
    exact this.symm
  refine ⟨c, ?_⟩
  rw [hfun, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c CuspForm.discriminant,
    CuspForm.coe_discriminant]

/-- **`harmCoeffV u 8 n = harmCoeffV u 8 1 · τ(n)`** for every isotropic `u`. -/
theorem harmCoeffV_eight {u : Fin 8 → ℂ} (hu : ∑ i, u i ^ 2 = 0) (n : ℕ) :
    harmCoeffV u 8 n = harmCoeffV u 8 1 * RH.HeckeTau.tau n := by
  obtain ⟨c, hc⟩ := exists_qExpansion_thetaV_eight hu
  have hcoef : ∀ m, harmCoeffV u 8 m = c * RH.HeckeTau.tau m := fun m ↦ by
    rw [← thetaV_coeff u hu, hc, map_smul, smul_eq_mul]
    rfl
  rw [hcoef n, hcoef 1, heckeTau_one, mul_one]

/-- Degree 12: `Θ_{u,12} ∈ S₁₆`, `Δ` times a multiple of `E₄`. -/
theorem exists_qExpansion_thetaV_twelve {u : Fin 8 → ℂ} (hu : ∑ i, u i ^ 2 = 0) :
    ∃ c : ℂ, UpperHalfPlane.qExpansion 1 ⇑(thetaV u hu 12) = c • UpperHalfPlane.qExpansion 1 ⇑deltaE4 := by
  have h0 : PowerSeries.coeff 0 (UpperHalfPlane.qExpansion 1 ⇑(thetaV u hu 12)) = 0 := by
    rw [thetaV_coeff, harmCoeffV_zero u (by norm_num)]
  have hq := ModularForm.qExpansion_eq_qExpansion_discriminant_mul (thetaV u hu 12) h0
  set g := CuspForm.discriminantEquiv (ModularForm.toCuspForm (thetaV u hu 12) h0) with hg
  set g4 : ModularForm 𝒮ℒ 4 := ModularForm.mcast (by norm_num) g with hg4
  have hrank : Module.finrank ℂ (ModularForm 𝒮ℒ 4) = 1 :=
    Module.rank_eq_one_iff_finrank_eq_one.mp ModularForm.levelOne_weight_four_rank_one
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ E4_ne_zero).mp hrank g4
  have hfun : (⇑g : UpperHalfPlane → ℂ) = c • ⇑ModularForm.E₄ := by
    have : (⇑g4 : UpperHalfPlane → ℂ) = ⇑g := rfl
    rw [← this, ← hc]
    rfl
  refine ⟨c, ?_⟩
  rw [hq, hfun, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, qExpansion_deltaE4, mul_smul_comm]

/-- **`harmCoeffV u 12 n = harmCoeffV u 12 1 · a(n)`**, `a` the coefficients of `Δ E₄`, for every isotropic `u`. -/
theorem harmCoeffV_twelve {u : Fin 8 → ℂ} (hu : ∑ i, u i ^ 2 = 0) (n : ℕ) :
    harmCoeffV u 12 n = harmCoeffV u 12 1 * aDE n := by
  obtain ⟨c, hc⟩ := exists_qExpansion_thetaV_twelve hu
  have hcoef : ∀ m, harmCoeffV u 12 m = c * aDE m := fun m ↦ by
    rw [← thetaV_coeff u hu, hc, map_smul, smul_eq_mul, aDE]
  rw [hcoef n, hcoef 1, aDE_one, mul_one]

/-- Degree 14: `Θ_{u,14} ∈ S₁₈`, `Δ` times a multiple of `E₆`. -/
theorem exists_qExpansion_thetaV_fourteen {u : Fin 8 → ℂ} (hu : ∑ i, u i ^ 2 = 0) :
    ∃ c : ℂ, UpperHalfPlane.qExpansion 1 ⇑(thetaV u hu 14) = c • UpperHalfPlane.qExpansion 1 ⇑deltaE6 := by
  have h0 : PowerSeries.coeff 0 (UpperHalfPlane.qExpansion 1 ⇑(thetaV u hu 14)) = 0 := by
    rw [thetaV_coeff, harmCoeffV_zero u (by norm_num)]
  have hq := ModularForm.qExpansion_eq_qExpansion_discriminant_mul (thetaV u hu 14) h0
  set g := CuspForm.discriminantEquiv (ModularForm.toCuspForm (thetaV u hu 14) h0) with hg
  set g6 : ModularForm 𝒮ℒ 6 := ModularForm.mcast (by norm_num) g with hg6
  have hrank : Module.finrank ℂ (ModularForm 𝒮ℒ 6) = 1 :=
    Module.rank_eq_one_iff_finrank_eq_one.mp ModularForm.levelOne_weight_six_rank_one
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ E6_ne_zero).mp hrank g6
  have hfun : (⇑g : UpperHalfPlane → ℂ) = c • ⇑ModularForm.E₆ := by
    have : (⇑g6 : UpperHalfPlane → ℂ) = ⇑g := rfl
    rw [← this, ← hc]
    rfl
  refine ⟨c, ?_⟩
  rw [hq, hfun, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, qExpansion_deltaE6, mul_smul_comm]

/-- **`harmCoeffV u 14 n = harmCoeffV u 14 1 · b(n)`**, `b` the coefficients of `Δ E₆`, for every isotropic `u`. -/
theorem harmCoeffV_fourteen {u : Fin 8 → ℂ} (hu : ∑ i, u i ^ 2 = 0) (n : ℕ) :
    harmCoeffV u 14 n = harmCoeffV u 14 1 * bDE n := by
  obtain ⟨c, hc⟩ := exists_qExpansion_thetaV_fourteen hu
  have hcoef : ∀ m, harmCoeffV u 14 m = c * bDE m := fun m ↦ by
    rw [← thetaV_coeff u hu, hc, map_smul, smul_eq_mul, bDE]
  rw [hcoef n, hcoef 1, bDE_one, mul_one]

/-- Degree 16: `Θ_{u,16} ∈ S₂₀`, `Δ` times a multiple of `E₈`. -/
theorem exists_qExpansion_thetaV_sixteen {u : Fin 8 → ℂ} (hu : ∑ i, u i ^ 2 = 0) :
    ∃ c : ℂ, UpperHalfPlane.qExpansion 1 ⇑(thetaV u hu 16) = c • UpperHalfPlane.qExpansion 1 ⇑deltaE8 := by
  have h0 : PowerSeries.coeff 0 (UpperHalfPlane.qExpansion 1 ⇑(thetaV u hu 16)) = 0 := by
    rw [thetaV_coeff, harmCoeffV_zero u (by norm_num)]
  have hq := ModularForm.qExpansion_eq_qExpansion_discriminant_mul (thetaV u hu 16) h0
  set g := CuspForm.discriminantEquiv (ModularForm.toCuspForm (thetaV u hu 16) h0) with hg
  set g8 : ModularForm 𝒮ℒ 8 := ModularForm.mcast (by norm_num) g with hg8
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ E8_ne_zero).mp RH.Doubling.finrank_weight_eight g8
  have hfun : (⇑g : UpperHalfPlane → ℂ) = c • ⇑RH.Doubling.E8 := by
    have : (⇑g8 : UpperHalfPlane → ℂ) = ⇑g := rfl
    rw [← this, ← hc]
    rfl
  refine ⟨c, ?_⟩
  rw [hq, hfun, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, qExpansion_deltaE8, mul_smul_comm]

/-- **`harmCoeffV u 16 n = harmCoeffV u 16 1 · c(n)`**, `c` the coefficients of `Δ E₈`, for every isotropic `u`. -/
theorem harmCoeffV_sixteen {u : Fin 8 → ℂ} (hu : ∑ i, u i ^ 2 = 0) (n : ℕ) :
    harmCoeffV u 16 n = harmCoeffV u 16 1 * cDE n := by
  obtain ⟨c, hc⟩ := exists_qExpansion_thetaV_sixteen hu
  have hcoef : ∀ m, harmCoeffV u 16 m = c * cDE m := fun m ↦ by
    rw [← thetaV_coeff u hu, hc, map_smul, smul_eq_mul, cDE]
  rw [hcoef n, hcoef 1, cDE_one, mul_one]

/-! ## The direction `u14 = (1, 1, 1, 1, 1, i, 2i, 0)` -/

/-- `u14 = (1, 1, 1, 1, 1, i, 2i, 0)`, support 7. -/
noncomputable def u14 : Fin 8 → ℂ := ![1, 1, 1, 1, 1, I, 2 * I, 0]

/-- `Σ u14ᵢ² = 5 − 1 − 4 = 0`. -/
theorem u14_isotropic : ∑ i, u14 i ^ 2 = 0 := by
  simp [Fin.sum_univ_eight, u14, mul_pow]
  norm_num

theorem dotV_u14 (x : Fin 8 → ℤ) :
    dotV u14 x = GaussianInt.toComplex ⟨x 0 + x 1 + x 2 + x 3 + x 4, x 5 + 2 * x 6⟩ := by
  simp [dotV, Fin.sum_univ_eight, u14, GaussianInt.toComplex_def]
  ring

open RH.Thesis.PackingE8 in
/-- `∑_{roots} (x·u14)¹⁴ = −147603456000` in `ℤ[i]` (kernel computation over the 240 roots, doubled coordinates). -/
theorem sum_roots_iso14 :
    ∑ x ∈ e8RootsDbl, (⟨x 0 + x 1 + x 2 + x 3 + x 4, x 5 + 2 * x 6⟩ : GaussianInt) ^ 14 = ⟨-147603456000, 0⟩ := by
  decide +kernel

open RH.Thesis.PackingE8 in
/-- `∑_{roots} (x·u14)⁸ = 1873920` in `ℤ[i]` (kernel computation over the 240 roots, doubled coordinates). -/
theorem sum_roots_iso8 :
    ∑ x ∈ e8RootsDbl, (⟨x 0 + x 1 + x 2 + x 3 + x 4, x 5 + 2 * x 6⟩ : GaussianInt) ^ 8 = ⟨1873920, 0⟩ := by
  decide +kernel

/-- `∑_{v root of E8} (v·u14)¹⁴ = −9009000`. -/
theorem harmCoeffV_u14_fourteen_one : harmCoeffV u14 14 1 = -9009000 := by
  unfold harmCoeffV
  rw [set_norm_two_eq_roots, Finset.tsum_subtype' RH.Thesis.PackingE8.e8RootsDbl (fun x ↦ (dotV u14 x / 2) ^ 14)]
  simp only [div_pow, ← Finset.sum_div, dotV_u14, ← map_pow, ← map_sum, sum_roots_iso14]
  simp [GaussianInt.toComplex_def]
  norm_num

/-- `∑_{v root of E8} (v·u14)⁸ = 7320`. -/
theorem harmCoeffV_u14_eight_one : harmCoeffV u14 8 1 = 7320 := by
  unfold harmCoeffV
  rw [set_norm_two_eq_roots, Finset.tsum_subtype' RH.Thesis.PackingE8.e8RootsDbl (fun x ↦ (dotV u14 x / 2) ^ 8)]
  simp only [div_pow, ← Finset.sum_div, dotV_u14, ← map_pow, ← map_sum, sum_roots_iso8]
  simp [GaussianInt.toComplex_def]
  norm_num

/-- **`∑_{S_n} (y·u14)¹⁴ = −147603456000 b(n)`** on every shell of `E8`, `b(n)` the `q`-coefficients of `Δ E₆`. -/
theorem shell_harm_iso14 (n : ℕ) :
    ∑ x ∈ RH.E8Anisotropy.e8ShellDbl n, dotV u14 x ^ 14 = -147603456000 * bDE n := by
  rw [shell_harmV, harmCoeffV_fourteen u14_isotropic, harmCoeffV_u14_fourteen_one]
  ring

/-- **`∑_{S_n} (y·u14)⁸ = 1873920 τ(n)`** on every shell of `E8`. -/
theorem shell_harm_iso8 (n : ℕ) :
    ∑ x ∈ RH.E8Anisotropy.e8ShellDbl n, dotV u14 x ^ 8 = 1873920 * RH.HeckeTau.tau n := by
  rw [shell_harmV, harmCoeffV_eight u14_isotropic, harmCoeffV_u14_eight_one]
  ring

/-- **`∑_{S_n} (y·u14)⁴ = 0`** on every shell of `E8`. -/
theorem shell_harm_iso4 (n : ℕ) : ∑ x ∈ RH.E8Anisotropy.e8ShellDbl n, dotV u14 x ^ 4 = 0 :=
  shell_harmV_four u14_isotropic n

end RH.DimensionVelocity.HarmTheta

#print axioms RH.DimensionVelocity.HarmTheta.dotV
#print axioms RH.DimensionVelocity.HarmTheta.summable_lattice_boundV
#print axioms RH.DimensionVelocity.HarmTheta.summable_harmTermV
#print axioms RH.DimensionVelocity.HarmTheta.hasSum_jacobiE8_isoV
#print axioms RH.DimensionVelocity.HarmTheta.harmSumV_S
#print axioms RH.DimensionVelocity.HarmTheta.harmSumV_add_one
#print axioms RH.DimensionVelocity.HarmTheta.differentiableOn_harmSumV
#print axioms RH.DimensionVelocity.HarmTheta.thetaV
#print axioms RH.DimensionVelocity.HarmTheta.thetaV_coeff
#print axioms RH.DimensionVelocity.HarmTheta.harmCoeffV_zero
#print axioms RH.DimensionVelocity.HarmTheta.shell_harmV
#print axioms RH.DimensionVelocity.HarmTheta.harmCoeffV_four
#print axioms RH.DimensionVelocity.HarmTheta.shell_harmV_four
#print axioms RH.DimensionVelocity.HarmTheta.harmCoeffV_eight
#print axioms RH.DimensionVelocity.HarmTheta.harmCoeffV_twelve
#print axioms RH.DimensionVelocity.HarmTheta.harmCoeffV_fourteen
#print axioms RH.DimensionVelocity.HarmTheta.harmCoeffV_sixteen
#print axioms RH.DimensionVelocity.HarmTheta.u14_isotropic
#print axioms RH.DimensionVelocity.HarmTheta.sum_roots_iso14
#print axioms RH.DimensionVelocity.HarmTheta.sum_roots_iso8
#print axioms RH.DimensionVelocity.HarmTheta.harmCoeffV_u14_fourteen_one
#print axioms RH.DimensionVelocity.HarmTheta.harmCoeffV_u14_eight_one
#print axioms RH.DimensionVelocity.HarmTheta.shell_harm_iso14
#print axioms RH.DimensionVelocity.HarmTheta.shell_harm_iso8
#print axioms RH.DimensionVelocity.HarmTheta.shell_harm_iso4
