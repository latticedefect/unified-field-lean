import Vendor.Whole.Dec29.ThroatNodes.ThroatResidues
import Vendor.Whole.Dec29.ThroatLattice.ThroatLattice
import Vendor.Whole.Dec24.PlaneJoins.ThetaPair

/-!
# LatticeLevels: the throat over a code's lattice, level by level

Tom 2026-12-29: "Join ThroatLattice. Read join 295 (the throat over a code's lattice) and expand it level by level".

Join 295 (`RH.ThroatLattice.throat_lattice`): the throat's integrand `(U_a ξₙ)(U_b ξₙ)` summed over the Construction A lattice of a code is the
code's weight enumerator `W_C(Qₑ, Qₒ)`; the same integrand integrated over `ℝⁿ` is `cosh(a − b)^{−n/2}` (`throat_rank`). It left open "the comparison
of the lattice sum with the integral, which is Poisson summation". The tree has Poisson for these lattices already: `RH.PlaneJoins.thetaA_S`, the `S`
law `Θ_L(−1/τ) = τ^{4l} Θ_L(τ)` of the theta function of every doubly-even self-dual (Type II) code of length `8l`, from Jacobi's `S` law and
MacWilliams (`macwilliams_selfDual`). Here it is joined to the throat, with `s = e^{2a} + e^{2b}`:

* **`lattice_throat_theta`**: the lattice throat is `K^n Θ_L(i s)`, `K = √2 e^{(a+b)/2}`, for every code with independent generators.
* **`lattice_throat_poisson`**: for a Type II code, the lattice throat is `cosh(a − b)^{−4l} Θ_L(i/s)`: **the integral throat times the lattice's theta
  function at the dual point**.
* **`lattice_throat_shells`**: shell by shell, `Σ_m r_L(m) cosh(a − b)^{−4l} e^{−2πm/s}`, with `r_L(m)` the number of lattice vectors with
  `½ x·x = 2m` (`RH.PlaneJoins.rA`). **`zero_shell_is_integral`**: the shell `m = 0` is the integral throat exactly (`r_L(0) = 1`).
* **`lattice_throat_levels`**: level by level, for `a ≠ b`, a double series over the throat's levels `k` (the ladder `4l + 2k`, weights
  `2^{4l} C(−4l, k)`, alternating) and the lattice's shells `m` (weights `r_L(m) > 0`):
  `Σ_{k, m} 2^{4l} C(−4l, k) e^{−(4l + 2k)|a − b|} · r_L(m) e^{−2πm/s}`.
* **`e8_lattice_levels`**, **`golay_lattice_levels`**: at rank 8 the `E₈` code (shells `1, 240, 2160, …`), at rank 24 the Golay code in the form
  `golayLeech` (shells `1, 48, 195408, …`).

**What it teaches.** The lattice throat is the integral throat corrected shell by shell. In the throat's own variable `a − b` it has the ladder's
levels with alternating weights; in the lattice's variable `s` it has the shells with positive counts, the theta series. The two scales are dual:
the shells decay like `e^{−2πm/(e^{2a} + e^{2b})}`, so when both Gaussians are wide (`a, b → −∞`) every shell but the first dies and the lattice sum is
the integral; when one is narrow the lattice sees only the origin. The rank enters twice, as the exponent `4l = n/2` of the throat and as the weight
`4l` of the modular form `Θ_L`: join 295's "same count", now an identity.

**What it does not say.** Poisson is used only for Type II codes, where `thetaA_S` holds; for other codes (Golay's odd form `golayGen`, `ℤⁿ`) the
dual lattice differs from the lattice and is not treated. The Leech lattice is not Construction A of a binary code and is not here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThroatNodes

open Real Filter Topology Complex RH.OpenAIERH.Tensor RH.CodeLadder RH.Thesis.Throat RH.ThroatLattice

variable {n k : ℕ}

/-- The per-coordinate constant of the throat's integrand on the lattice. -/
def latK (a b : ℝ) : ℝ := (Real.exp (a / 2) * 2 ^ (1 / 4 : ℝ)) * (Real.exp (b / 2) * 2 ^ (1 / 4 : ℝ))

/-- The lattice scale `s = e^{2a} + e^{2b}`. -/
def latS (a b : ℝ) : ℝ := Real.exp a ^ 2 + Real.exp b ^ 2

theorem latS_pos (a b : ℝ) : 0 < latS a b := by unfold latS; positivity

theorem latK_sq (a b : ℝ) : latK a b ^ 2 = 2 * Real.exp (a + b) := by
  unfold latK
  have h4 : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have ha : Real.exp (a / 2) ^ 2 = Real.exp a := by rw [← Real.exp_nat_mul]; ring_nf
  have hb : Real.exp (b / 2) ^ 2 = Real.exp b := by rw [← Real.exp_nat_mul]; ring_nf
  calc ((Real.exp (a / 2) * 2 ^ (1 / 4 : ℝ)) * (Real.exp (b / 2) * 2 ^ (1 / 4 : ℝ))) ^ 2
      = Real.exp (a / 2) ^ 2 * Real.exp (b / 2) ^ 2 * ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by ring
    _ = 2 * Real.exp (a + b) := by rw [ha, hb, h4, Real.exp_add]; ring

/-- `2 e^{a+b}/s = 1/cosh(a − b)`. -/
theorem latK_sq_div (a b : ℝ) : latK a b ^ 2 / latS a b = (Real.cosh (a - b))⁻¹ := by
  rw [latK_sq, latS, Real.cosh_eq]
  have e1 : Real.exp a ^ 2 = Real.exp (a + b) * Real.exp (a - b) := by rw [← Real.exp_add, ← Real.exp_nat_mul]; ring_nf
  have e2 : Real.exp b ^ 2 = Real.exp (a + b) * Real.exp (-(a - b)) := by rw [← Real.exp_add, ← Real.exp_nat_mul]; ring_nf
  rw [e1, e2]
  have h0 : 0 < Real.exp (a + b) := Real.exp_pos _
  field_simp

/-! ## 1. The lattice throat is the lattice's theta function -/

theorem integrand_eq (a b : ℝ) (v : Fin n → ℤ) :
    dilateN n a (fun i => (v i : ℝ) / √2) * dilateN n b (fun i => (v i : ℝ) / √2) =
      latK a b ^ n * Real.exp (-(π * (latS a b / 2)) * ((v ⬝ᵥ v : ℤ) : ℝ)) := by
  rw [dilateN_lattice]
  simp only [thr1_eq]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  unfold latK latS
  congr 2
  rw [dotProduct]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem cexp_theta_eq (a b : ℝ) (v : Fin n → ℤ) :
    Complex.exp (π * I * (I * (latS a b : ℂ)) * ((v ⬝ᵥ v : ℤ) : ℂ) / 2) =
      ((Real.exp (-(π * (latS a b / 2)) * ((v ⬝ᵥ v : ℤ) : ℝ)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination ((π : ℂ) * (latS a b : ℂ) * ((v ⬝ᵥ v : ℤ) : ℂ) / 2) * Complex.I_sq

/-- **The lattice throat is `Kⁿ Θ_L(i s)`**, for every code with independent generators. -/
theorem lattice_throat_theta (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (hinj : Function.Injective fun v : Fin k → ZMod 2 => Matrix.vecMul v gen) (a b : ℝ) :
    HasSum (fun v : constrA gen =>
        ((dilateN n a (fun i => ((v : Fin n → ℤ) i : ℝ) / √2) * dilateN n b (fun i => ((v : Fin n → ℤ) i : ℝ) / √2) : ℝ) : ℂ))
      ((latK a b : ℂ) ^ n * RH.PlaneJoins.thetaA gen (I * (latS a b : ℂ))) := by
  have hτ : 0 < (I * (latS a b : ℂ)).im := by simpa using latS_pos a b
  have h := (RH.PlaneJoins.hasSum_constrA gen hinj hτ).mul_left ((latK a b : ℂ) ^ n)
  rw [← RH.PlaneJoins.thetaA_eq_wEnum gen hinj hτ] at h
  refine h.congr_fun fun v => ?_
  rw [integrand_eq, cexp_theta_eq]
  push_cast; ring

/-! ## 2. Poisson: the integral throat times the theta function at the dual point -/

/-- **For a Type II code of length `8l`, the lattice throat is the integral throat `cosh(a − b)^{−4l}` times `Θ_L(i/s)`.** -/
theorem lattice_throat_poisson {gen : Matrix (Fin k) (Fin n) (ZMod 2)} {l : ℕ} (h : RH.PlaneJoins.TypeII gen l) (a b : ℝ) :
    HasSum (fun v : constrA gen =>
        ((dilateN n a (fun i => ((v : Fin n → ℤ) i : ℝ) / √2) * dilateN n b (fun i => ((v : Fin n → ℤ) i : ℝ) / √2) : ℝ) : ℂ))
      ((((Real.cosh (a - b))⁻¹ ^ (4 * l) : ℝ) : ℂ) * RH.PlaneJoins.thetaA gen (I / (latS a b : ℂ))) := by
  have hs : (latS a b : ℂ) ≠ 0 := by exact_mod_cast (latS_pos a b).ne'
  have hτ0 : 0 < (I / (latS a b : ℂ)).im := by
    rw [Complex.div_ofReal_im, Complex.I_im]; exact div_pos one_pos (latS_pos a b)
  have hS := RH.PlaneJoins.thetaA_S h hτ0
  have e1 : -1 / (I / (latS a b : ℂ)) = I * (latS a b : ℂ) := by
    field_simp
    linear_combination (-1 : ℂ) * Complex.I_sq
  rw [e1] at hS
  have hK : (latK a b : ℂ) ^ n = (((latK a b ^ 2 : ℝ)) : ℂ) ^ (4 * l) := by
    rw [h.len]; push_cast; rw [← pow_mul]; ring_nf
  have hI : (I / (latS a b : ℂ)) ^ (4 * l) = (((1 / latS a b) ^ (4 * l) : ℝ) : ℂ) := by
    rw [div_pow, pow_mul, Complex.I_pow_four, one_pow]; push_cast; rw [one_div_pow]
  have hv : (latK a b : ℂ) ^ n * RH.PlaneJoins.thetaA gen (I * (latS a b : ℂ)) =
      ((((Real.cosh (a - b))⁻¹ ^ (4 * l) : ℝ) : ℂ) * RH.PlaneJoins.thetaA gen (I / (latS a b : ℂ))) := by
    rw [hS, hK, hI, ← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← mul_pow, ← div_eq_mul_one_div, latK_sq_div]
  rw [← hv]
  exact lattice_throat_theta gen h.inj a b

/-! ## 3. Shell by shell -/

theorem qParam_dual (a b : ℝ) (m : ℕ) :
    Function.Periodic.qParam 1 (I / (latS a b : ℂ)) ^ m = ((Real.exp (-2 * π * m / latS a b) : ℝ) : ℂ) := by
  have hs : (latS a b : ℂ) ≠ 0 := by exact_mod_cast (latS_pos a b).ne'
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul, Complex.ofReal_exp]
  congr 1
  push_cast
  field_simp
  linear_combination (m : ℂ) * Complex.I_sq

/-- **Shell by shell**: the lattice throat is `Σ_m r_L(m) cosh(a − b)^{−4l} e^{−2πm/s}`. -/
theorem lattice_throat_shells {gen : Matrix (Fin k) (Fin n) (ZMod 2)} {l : ℕ} (h : RH.PlaneJoins.TypeII gen l) (a b : ℝ) :
    HasSum (fun m : ℕ => (Real.cosh (a - b))⁻¹ ^ (4 * l) * ((RH.PlaneJoins.rA gen m : ℝ) * Real.exp (-2 * π * m / latS a b)))
      (wEnum gen (thrQ a b 0) (thrQ a b 1)) := by
  obtain ⟨R, hR⟩ := h.rinv
  have hτ0 : 0 < (I / (latS a b : ℂ)).im := by
    rw [Complex.div_ofReal_im, Complex.I_im]; exact div_pos one_pos (latS_pos a b)
  have hq := (RH.PlaneJoins.hasSum_thetaA_q gen h.inj h.dbl hτ0).mul_left ((((Real.cosh (a - b))⁻¹ ^ (4 * l) : ℝ) : ℂ))
  have hval : ((((Real.cosh (a - b))⁻¹ ^ (4 * l) : ℝ) : ℂ)) * RH.PlaneJoins.thetaA gen (I / (latS a b : ℂ)) =
      ((wEnum gen (thrQ a b 0) (thrQ a b 1) : ℝ) : ℂ) :=
    (lattice_throat_poisson h a b).unique (Complex.hasSum_ofReal.2 (throat_lattice gen R hR a b))
  rw [hval] at hq
  refine Complex.hasSum_ofReal.1 (hq.congr_fun fun m => ?_)
  rw [smul_eq_mul, qParam_dual]
  push_cast; ring

/-- **The zero shell is the integral throat**: `r_L(0) = 1`, and its term is `∫_{ℝⁿ} (U_a ξₙ)(U_b ξₙ) = cosh(a − b)^{−4l}`. -/
theorem zero_shell_is_integral {gen : Matrix (Fin k) (Fin n) (ZMod 2)} {l : ℕ} (h : RH.PlaneJoins.TypeII gen l) (a b : ℝ) :
    (Real.cosh (a - b))⁻¹ ^ (4 * l) * ((RH.PlaneJoins.rA gen 0 : ℝ) * Real.exp (-2 * π * ((0 : ℕ) : ℝ) / latS a b)) =
      ∫ u : Fin n → ℝ, dilateN n a u * dilateN n b u := by
  have hc : 0 < Real.cosh (a - b) := Real.cosh_pos _
  rw [RH.PlaneJoins.rA_zero, throat_rank, h.len]
  have e : (1 / √(Real.cosh (a - b))) ^ (8 * l) = (Real.cosh (a - b))⁻¹ ^ (4 * l) := by
    rw [show 8 * l = 2 * (4 * l) by ring, pow_mul, one_div, inv_pow, Real.sq_sqrt hc.le]
  rw [e]
  simp

/-! ## 4. Level by level: the ladder times the shells -/

theorem abs_binomial_summable {A u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) : Summable fun k : ℕ => ‖Ring.choose A k * u ^ k‖ := by
  have hp := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := A)
  have hmem1 : u ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.enorm_eq_ofReal hu0]
    exact ENNReal.ofReal_lt_one.2 hu1
  have hmem : u ∈ Metric.eball (0 : ℝ) (binomialSeries ℝ A).radius := Metric.eball_subset_eball hp.r_le hmem1
  refine ((binomialSeries ℝ A).summable_norm_apply hmem).congr fun k => ?_
  rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]

/-- **Level by level**: for a Type II code of length `8l` and `a ≠ b`, the lattice throat is the double series over the throat's levels `k` and the
lattice's shells `m`: `Σ_{k, m} 2^{4l} C(−4l, k) e^{−(4l + 2k)|a − b|} · r_L(m) e^{−2πm/s}`. -/
theorem lattice_throat_levels {gen : Matrix (Fin k) (Fin n) (ZMod 2)} {l : ℕ} (h : RH.PlaneJoins.TypeII gen l) {a b : ℝ} (hab : a ≠ b) :
    HasSum (fun p : ℕ × ℕ =>
        (2 ^ ((4 * l : ℕ) : ℝ) * Ring.choose (-((4 * l : ℕ) : ℝ)) p.1 * Real.exp (-(((4 * l : ℕ) : ℝ) + 2 * p.1) * |a - b|)) *
          ((RH.PlaneJoins.rA gen p.2 : ℝ) * Real.exp (-2 * π * p.2 / latS a b)))
      (wEnum gen (thrQ a b 0) (thrQ a b 1)) := by
  set A : ℝ := ((4 * l : ℕ) : ℝ) with hA
  have hx : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  have hf := throat_levels_real (a := A) hx
  have hcosh : Real.cosh |a - b| ^ (-A) = (Real.cosh (a - b))⁻¹ ^ (4 * l) := by
    rw [Real.cosh_abs, Real.rpow_neg (Real.cosh_pos _).le, hA, Real.rpow_natCast, inv_pow]
  rw [hcosh] at hf
  set C : ℝ := (Real.cosh (a - b))⁻¹ ^ (4 * l) with hC
  have hC0 : C ≠ 0 := by rw [hC]; exact pow_ne_zero _ (inv_ne_zero (Real.cosh_pos _).ne')
  set g : ℕ → ℝ := fun m => (RH.PlaneJoins.rA gen m : ℝ) * Real.exp (-2 * π * m / latS a b) with hg
  have hS := lattice_throat_shells h a b
  have hgs : Summable g := by
    have := hS.summable.mul_left C⁻¹
    refine this.congr fun m => ?_
    rw [← mul_assoc, inv_mul_cancel₀ hC0, one_mul]
  have hL : wEnum gen (thrQ a b 0) (thrQ a b 1) = C * ∑' m, g m := hS.unique (hgs.hasSum.mul_left C)
  rw [hL]
  have hg0 : ∀ m, 0 ≤ g m := fun m => by rw [hg]; positivity
  have hgn : Summable fun m => ‖g m‖ := hgs.congr fun m => by rw [Real.norm_of_nonneg (hg0 m)]
  have hu0 : 0 ≤ Real.exp (-2 * |a - b|) := (Real.exp_pos _).le
  have hu1 : Real.exp (-2 * |a - b|) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hfn : Summable fun k : ℕ => ‖2 ^ A * Ring.choose (-A) k * Real.exp (-(A + 2 * k) * |a - b|)‖ := by
    refine ((abs_binomial_summable (A := -A) hu0 hu1).mul_left ‖2 ^ A * Real.exp (-A * |a - b|)‖).congr fun k => ?_
    have e : Real.exp (-(A + 2 * k) * |a - b|) = Real.exp (-A * |a - b|) * Real.exp (-2 * |a - b|) ^ k := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    rw [e, ← norm_mul]
    congr 1; ring
  exact hf.mul hgs.hasSum (summable_mul_of_summable_norm hfn hgn)

/-! ## 5. `E₈` at rank 8, Golay at rank 24 -/

theorem typeII_ham : RH.PlaneJoins.TypeII hamGen 1 := ⟨ham_orth, ⟨hamR, ham_R⟩, by norm_num, by norm_num, ham_rows⟩

/-- `E₈`'s first shells from the code: `1, 240, 2160`. -/
theorem e8_shells : RH.PlaneJoins.rA hamGen 0 = 1 ∧ RH.PlaneJoins.rA hamGen 1 = 240 ∧ RH.PlaneJoins.rA hamGen 2 = 2160 := by
  refine ⟨RH.PlaneJoins.rA_zero _, ?_, ?_⟩
  · rw [RH.PlaneJoins.rA_one typeII_ham.inj typeII_ham.dbl, ham_wcount]; decide
  · rw [RH.PlaneJoins.rA_two typeII_ham.inj typeII_ham.dbl, ham_wcount, ham_wcount]; decide

/-- **Rank 8, `E₈`, level by level**: the throat over `E₈` is `cosh(a − b)^{−4} Θ_{E₈}(i/s)`, and for `a ≠ b` the double series of the throat's levels
and `E₈`'s shells `1, 240, 2160, …`. -/
theorem e8_lattice_levels (a b : ℝ) (hab : a ≠ b) :
    HasSum (fun v : constrA hamGen =>
        ((dilateN 8 a (fun i => ((v : Fin 8 → ℤ) i : ℝ) / √2) * dilateN 8 b (fun i => ((v : Fin 8 → ℤ) i : ℝ) / √2) : ℝ) : ℂ))
      ((((Real.cosh (a - b))⁻¹ ^ (4 * 1) : ℝ) : ℂ) * RH.PlaneJoins.thetaA hamGen (I / (latS a b : ℂ))) ∧
    HasSum (fun p : ℕ × ℕ =>
        (2 ^ ((4 * 1 : ℕ) : ℝ) * Ring.choose (-((4 * 1 : ℕ) : ℝ)) p.1 * Real.exp (-(((4 * 1 : ℕ) : ℝ) + 2 * p.1) * |a - b|)) *
          ((RH.PlaneJoins.rA hamGen p.2 : ℝ) * Real.exp (-2 * π * p.2 / latS a b)))
      (wEnum hamGen (thrQ a b 0) (thrQ a b 1)) ∧
    (RH.PlaneJoins.rA hamGen 0 = 1 ∧ RH.PlaneJoins.rA hamGen 1 = 240 ∧ RH.PlaneJoins.rA hamGen 2 = 2160) :=
  ⟨lattice_throat_poisson typeII_ham a b, lattice_throat_levels typeII_ham hab, e8_shells⟩

/-- **Rank 24, the Golay code (`golayLeech`), level by level**: shells `1, 48, 195408, …`. -/
theorem golay_lattice_levels (a b : ℝ) (hab : a ≠ b) :
    HasSum (fun v : constrA RH.LeechLattice.golayLeech =>
        ((dilateN 24 a (fun i => ((v : Fin 24 → ℤ) i : ℝ) / √2) * dilateN 24 b (fun i => ((v : Fin 24 → ℤ) i : ℝ) / √2) : ℝ) : ℂ))
      ((((Real.cosh (a - b))⁻¹ ^ (4 * 3) : ℝ) : ℂ) * RH.PlaneJoins.thetaA RH.LeechLattice.golayLeech (I / (latS a b : ℂ))) ∧
    HasSum (fun p : ℕ × ℕ =>
        (2 ^ ((4 * 3 : ℕ) : ℝ) * Ring.choose (-((4 * 3 : ℕ) : ℝ)) p.1 * Real.exp (-(((4 * 3 : ℕ) : ℝ) + 2 * p.1) * |a - b|)) *
          ((RH.PlaneJoins.rA RH.LeechLattice.golayLeech p.2 : ℝ) * Real.exp (-2 * π * p.2 / latS a b)))
      (wEnum RH.LeechLattice.golayLeech (thrQ a b 0) (thrQ a b 1)) ∧
    (RH.PlaneJoins.rA RH.LeechLattice.golayLeech 0 = 1 ∧ RH.PlaneJoins.rA RH.LeechLattice.golayLeech 1 = 48 ∧
      RH.PlaneJoins.rA RH.LeechLattice.golayLeech 2 = 195408) :=
  ⟨lattice_throat_poisson RH.PlaneJoins.typeII_golay a b, lattice_throat_levels RH.PlaneJoins.typeII_golay hab,
    ⟨RH.PlaneJoins.rA_zero _, RH.PlaneJoins.roots_twentyfour.1, RH.PlaneJoins.golay_second_shell⟩⟩

end RH.ThroatNodes
