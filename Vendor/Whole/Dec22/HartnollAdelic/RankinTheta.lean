import Vendor.Whole.Dec22.HartnollAdelic.EisensteinTheta
import Vendor.Whole.Dec22.HartnollAdelic.RankinAverage
import Vendor.Whole.Dec22.HartnollAdelic.RankinPole

/-!
# The Rankin–Selberg integral of a Hecke wave, continued

`θ(a) = ∑_n e^{−πan²}`, and `Θ_z` the lattice theta of `RH.Paths.Scattering.latTheta`.

* `tsum_shift_le`: a shifted Gaussian sum is at most the unshifted one, `∑_n e^{−πa(n + c)²} ≤ θ(a)` (Poisson summation).
* `latThetaR_le`: so `Θ_z(t) ≤ θ(t/y) θ(ty)`, whatever the real part of `z`.
* `thetaR_sub_one_le`, `latThetaR_sub_one_le`: `θ(a) − 1 ≤ k! Z_k/(πa)^k`, so `Θ_z(t) − 1 ≤ C_k (y^k + 1) t^{−k}` for `t ≥ 1`
  and `y > ½`, for every `k ≥ 1`.
* `ofReal_im_rpow_le_eisW`, `HeckeWave.integrableOn_sq_mul_rpow`: `y^σ ≤ E(z, σ)` on the tile, so `|ψ|² y^σ` is integrable
  there for every `σ > 1` (`HeckeWave.lintegral_lt_top`).
* `rsF ψ t = ∫_tile |ψ|² Θ_z(t) dμ`: finite for `t > 0` (`HeckeWave.integrableOn_rsF`), `F(1/t) = t F(t)` (`rsF_inv`), and
  `F(t) − ‖ψ‖²_tile` decays faster than every power (`HeckeWave.rsF_isBigO`).
* `HeckeWave.rsPair`: so `(F, F)` is a weak functional-equation pair of weight `1` with constant terms `‖ψ‖²_tile`, and
  `R(w) = Λ_ψ(w)/2` (`HeckeWave.rsR`) is holomorphic off `w = 0, 1` (`differentiableAt_rsR`), `R(1 − w) = R(w)`
  (`rsR_one_sub`), with residues `±½‖ψ‖²_tile` (`rsR_residue_one`, `rsR_residue_zero`).
* `HeckeWave.rsR_eq`: for real `σ > 1`, `R(σ) = Λ(2σ) ∫_tile |ψ|² E(·, σ) dμ` (Tonelli on `(0, ∞) × tile`, with
  `latThetaR_mellin`: the Mellin transform of `Θ_z − 1` is `2Λ(2σ)E(z, σ)`).
* `HeckeWave.rankin_continuation`: so `R(σ) = Λ(2σ) · ½ (2π)^{−σ} besselSq (s − ½) σ ∑_n |C_n|² |n|^{−σ}` for `σ > 1`.

On the proof path: this is Rankin–Selberg's theorem for every odd Hecke wave on Hartnoll–Yang's table: the completed
Rankin–Selberg series `Λ(2w)(2π)^{−w} besselSq ∑|C_n|²|n|^{−w}` continues to the plane, holomorphic off `0, 1`, with the
functional equation `w ↔ 1 − w`; with `HeckeWave.rankin_symSq` it carries `ζ(w) L(Sym², w)/ζ(2w)` past `σ = 1`.
-/

set_option autoImplicit false

namespace RH.Paths.Scattering

open Complex Real Filter Topology Asymptotics MeasureTheory Set UpperHalfPlane

/-! ## 1. The real theta and the comparison `Θ_z(t) ≤ θ(t/y) θ(ty)` -/

/-- `θ(a) = ∑_n e^{−πan²}`. -/
noncomputable def thetaR (a : ℝ) : ℝ := ∑' n : ℤ, rexp (-π * a * (n : ℝ) ^ 2)

/-- The real lattice theta, `Θ_z(t) = ∑_{(m,n)} e^{−πtQ_z(m,n)}`. -/
noncomputable def latThetaR (z : ℍ) (t : ℝ) : ℝ := ∑' p : ℤ × ℤ, rexp (-π * t * latQ z p)

theorem latTheta_eq_ofReal (z : ℍ) (t : ℝ) : latTheta z t = (latThetaR z t : ℂ) := by
  unfold latTheta latThetaR
  rw [Complex.ofReal_tsum]

theorem latThetaR_inv (z : ℍ) {t : ℝ} (ht : 0 < t) : latThetaR z (1 / t) = t * latThetaR z t := by
  have h := latTheta_inv z ht
  rw [latTheta_eq_ofReal, latTheta_eq_ofReal, ← Complex.ofReal_mul] at h
  exact_mod_cast h

theorem norm_gauss_term (a c : ℝ) (k : ℤ) :
    ‖cexp (-π / a * (k : ℂ) ^ 2 + 2 * π * Complex.I * c * k)‖ = rexp (-π / a * (k : ℝ) ^ 2) := by
  have e : (-π / a * (k : ℂ) ^ 2 + 2 * π * Complex.I * c * k : ℂ) =
      ((-π / a * (k : ℝ) ^ 2 : ℝ) : ℂ) + ((2 * π * c * k : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero]

theorem summable_gauss_inv {a : ℝ} (ha : 0 < a) : Summable fun k : ℤ => rexp (-π / a * (k : ℝ) ^ 2) := by
  have h := summable_gauss (one_div_pos.2 ha)
  refine h.congr fun k => ?_
  congr 1
  ring

/-- `θ(a) = a^{−½} ∑_k e^{−πk²/a}` (Poisson). -/
theorem thetaR_eq {a : ℝ} (ha : 0 < a) : thetaR a = (Real.sqrt a)⁻¹ * ∑' k : ℤ, rexp (-π / a * (k : ℝ) ^ 2) := by
  have h0 := poisson_shift ha 0
  have hL : ∑' n : ℤ, ((rexp (-π * a * ((n : ℝ) + 0) ^ 2) : ℝ) : ℂ) = (thetaR a : ℂ) := by
    rw [← Complex.ofReal_tsum]
    unfold thetaR
    simp
  have hR : ∀ k : ℤ, cexp (-π / a * (k : ℂ) ^ 2 + 2 * π * Complex.I * ((0 : ℝ) : ℂ) * k) =
      ((rexp (-π / a * (k : ℝ) ^ 2) : ℝ) : ℂ) := by
    intro k
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hL, tsum_congr hR, ← Complex.ofReal_tsum, ← Complex.ofReal_mul] at h0
  exact_mod_cast h0

/-- **A shifted Gaussian sum is at most the unshifted one**: `∑_n e^{−πa(n + c)²} ≤ θ(a)`. -/
theorem tsum_shift_le {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∑' n : ℤ, rexp (-π * a * ((n : ℝ) + c) ^ 2) ≤ thetaR a := by
  have h1 := poisson_shift ha c
  have hS : ‖∑' n : ℤ, ((rexp (-π * a * ((n : ℝ) + c) ^ 2) : ℝ) : ℂ)‖ =
      ∑' n : ℤ, rexp (-π * a * ((n : ℝ) + c) ^ 2) := by
    rw [← Complex.ofReal_tsum, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le)]
  have hsum : Summable fun k : ℤ => ‖cexp (-π / a * (k : ℂ) ^ 2 + 2 * π * Complex.I * c * k)‖ := by
    simp_rw [norm_gauss_term]
    exact summable_gauss_inv ha
  rw [← hS, h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), thetaR_eq ha]
  refine mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hsum).trans (le_of_eq ?_))
    (inv_nonneg.2 (Real.sqrt_nonneg _))
  exact tsum_congr fun k => norm_gauss_term a c k

theorem one_le_thetaR {a : ℝ} (ha : 0 < a) : 1 ≤ thetaR a := by
  have h := (summable_gauss ha).le_tsum 0 (fun _ _ => (Real.exp_pos _).le)
  unfold thetaR
  simpa using h

theorem thetaR_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : thetaR b ≤ thetaR a := by
  unfold thetaR
  refine (summable_gauss (lt_of_lt_of_le ha hab)).tsum_le_tsum (fun n => ?_) (summable_gauss ha)
  apply Real.exp_le_exp.2
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hab (sq_nonneg (n : ℝ))) Real.pi_pos.le
  linarith

/-- **`Θ_z(t) ≤ θ(t/y) θ(ty)`**, whatever the real part of `z`. -/
theorem latThetaR_le (z : ℍ) {t : ℝ} (ht : 0 < t) : latThetaR z t ≤ thetaR (t / z.im) * thetaR (t * z.im) := by
  have hy := z.im_pos
  have hS := summable_latTerm z ht
  unfold latThetaR
  rw [hS.tsum_prod' fun m => hS.prod_factor m]
  have hrow : ∀ m : ℤ, ∑' n : ℤ, rexp (-π * t * latQ z (m, n)) ≤
      rexp (-π * (t * z.im) * (m : ℝ) ^ 2) * thetaR (t / z.im) := by
    intro m
    have e : ∀ n : ℤ, rexp (-π * t * latQ z (m, n)) =
        rexp (-π * (t * z.im) * (m : ℝ) ^ 2) * rexp (-π * (t / z.im) * ((n : ℝ) + (m : ℝ) * z.re) ^ 2) := by
      intro n
      rw [← Real.exp_add, latQ_mk]
      congr 1
      field_simp
      ring
    simp_rw [e]
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (tsum_shift_le (div_pos ht hy) _) (Real.exp_pos _).le
  have hsum2 : Summable fun m : ℤ => rexp (-π * (t * z.im) * (m : ℝ) ^ 2) * thetaR (t / z.im) :=
    (summable_gauss (mul_pos ht hy)).mul_right _
  calc ∑' m : ℤ, ∑' n : ℤ, rexp (-π * t * latQ z (m, n))
      ≤ ∑' m : ℤ, rexp (-π * (t * z.im) * (m : ℝ) ^ 2) * thetaR (t / z.im) :=
        Summable.tsum_le_tsum hrow hS.prod hsum2
    _ = thetaR (t / z.im) * thetaR (t * z.im) := by
        rw [tsum_mul_right, mul_comm]
        rfl

/-! ## 2. Polynomial decay -/

/-- `Z_k = ∑_{n ≠ 0} n^{−2k}` (the `n = 0` term is `1/0 = 0`). -/
noncomputable def zk (k : ℕ) : ℝ := ∑' n : ℤ, 1 / ((n : ℝ) ^ 2) ^ k

theorem summable_zk {k : ℕ} (hk : 1 ≤ k) : Summable fun n : ℤ => 1 / ((n : ℝ) ^ 2) ^ k := by
  have h := Real.summable_one_div_int_pow.2 (show 1 < 2 * k by omega)
  refine h.congr fun n => ?_
  rw [← pow_mul]

/-- `e^{−u} ≤ k!/u^k` for `u > 0`. -/
theorem exp_neg_le_factorial_div {u : ℝ} (hu : 0 < u) (k : ℕ) : rexp (-u) ≤ (k.factorial : ℝ) / u ^ k := by
  have h := Real.pow_div_factorial_le_exp u hu.le k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hf] at h
  rw [Real.exp_neg, le_div_iff₀ (pow_pos hu k)]
  calc (rexp u)⁻¹ * u ^ k ≤ (rexp u)⁻¹ * (rexp u * k.factorial) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 (Real.exp_pos _).le)
    _ = k.factorial := by field_simp

/-- **`θ(a) − 1 ≤ k! Z_k/(πa)^k`** for `a > 0`, `k ≥ 1`. -/
theorem thetaR_sub_one_le {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 1 ≤ k) :
    thetaR a - 1 ≤ (k.factorial : ℝ) / (π * a) ^ k * zk k := by
  classical
  have hS := (summable_gauss ha).hasSum
  have hU := hS.update 0 0
  have h0 : rexp (-π * a * ((0 : ℤ) : ℝ) ^ 2) = 1 := by simp
  rw [h0, zero_sub, neg_add_eq_sub] at hU
  have hg : Summable fun n : ℤ => (k.factorial : ℝ) / (π * a) ^ k * (1 / ((n : ℝ) ^ 2) ^ k) :=
    (summable_zk hk).mul_left _
  have hb : ∀ n : ℤ, Function.update (fun n : ℤ => rexp (-π * a * (n : ℝ) ^ 2)) 0 0 n ≤
      (k.factorial : ℝ) / (π * a) ^ k * (1 / ((n : ℝ) ^ 2) ^ k) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp only [Function.update_self]
      exact mul_nonneg (div_nonneg (by positivity) (pow_nonneg (mul_pos Real.pi_pos ha).le _)) (by positivity)
    · rw [Function.update_of_ne hn]
      have hn2 : 0 < (n : ℝ) ^ 2 := by
        have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        positivity
      have hu : 0 < π * a * (n : ℝ) ^ 2 := by positivity
      have := exp_neg_le_factorial_div hu k
      calc rexp (-π * a * (n : ℝ) ^ 2) = rexp (-(π * a * (n : ℝ) ^ 2)) := by ring_nf
        _ ≤ (k.factorial : ℝ) / (π * a * (n : ℝ) ^ 2) ^ k := this
        _ = (k.factorial : ℝ) / (π * a) ^ k * (1 / ((n : ℝ) ^ 2) ^ k) := by
          rw [mul_pow]
          field_simp
  have hval : thetaR a - 1 = ∑' n : ℤ, Function.update (fun n : ℤ => rexp (-π * a * (n : ℝ) ^ 2)) 0 0 n := by
    unfold thetaR
    exact hU.tsum_eq.symm
  rw [hval, zk, ← tsum_mul_left]
  exact hU.summable.tsum_le_tsum hb hg

/-- **`Θ_z(t) − 1 ≤ k! Z_k π^{−k} (θ(½) y^k + 2^k) t^{−k}`** for `t ≥ 1`, `y > ½`, `k ≥ 1`. -/
theorem latThetaR_sub_one_le (z : ℍ) (hy : 1 / 2 < z.im) {t : ℝ} (ht : 1 ≤ t) {k : ℕ} (hk : 1 ≤ k) :
    latThetaR z t - 1 ≤ (k.factorial : ℝ) * zk k / π ^ k * (thetaR (1 / 2) * z.im ^ k + 2 ^ k) / t ^ k := by
  have hy0 : 0 < z.im := by linarith
  have ht0 : 0 < t := by linarith
  have h1 := latThetaR_le z ht0
  set A := thetaR (t / z.im) - 1 with hA
  set T := thetaR (t * z.im) with hT
  have hA0 : 0 ≤ A := by rw [hA]; linarith [one_le_thetaR (div_pos ht0 hy0)]
  have hty : 1 / 2 ≤ t * z.im := by
    linarith [mul_le_mul ht hy.le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by linarith : (0 : ℝ) ≤ t)]
  have hTle : T ≤ thetaR (1 / 2) := thetaR_antitone (by norm_num) hty
  have hAle := thetaR_sub_one_le (div_pos ht0 hy0) hk
  have hBle := thetaR_sub_one_le (mul_pos ht0 hy0) hk
  have hZ : 0 ≤ zk k := tsum_nonneg fun n => by positivity
  have hf : (0 : ℝ) ≤ k.factorial := by positivity
  have hpk : 0 < π ^ k := pow_pos Real.pi_pos k
  have htk : 0 < t ^ k := pow_pos ht0 k
  have hK : 0 ≤ (k.factorial : ℝ) * zk k / π ^ k / t ^ k := div_nonneg (div_nonneg (mul_nonneg hf hZ) hpk.le) htk.le
  have hA' : A ≤ (k.factorial : ℝ) * zk k / π ^ k * z.im ^ k / t ^ k := by
    rw [hA]
    refine hAle.trans (le_of_eq ?_)
    rw [mul_pow, div_pow]
    field_simp
  have hB' : T - 1 ≤ (k.factorial : ℝ) * zk k / π ^ k * 2 ^ k / t ^ k := by
    rw [hT]
    refine hBle.trans ?_
    have hiy : (1 / z.im) ^ k ≤ 2 ^ k :=
      pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ hy0]; linarith) k
    have e : (k.factorial : ℝ) / (π * (t * z.im)) ^ k * zk k =
        (k.factorial : ℝ) * zk k / π ^ k / t ^ k * (1 / z.im) ^ k := by
      rw [mul_pow, mul_pow, div_pow]
      field_simp
      ring
    rw [e, show (k.factorial : ℝ) * zk k / π ^ k * 2 ^ k / t ^ k =
      (k.factorial : ℝ) * zk k / π ^ k / t ^ k * 2 ^ k by ring]
    exact mul_le_mul_of_nonneg_left hiy hK
  calc latThetaR z t - 1 ≤ thetaR (t / z.im) * thetaR (t * z.im) - 1 := by linarith
    _ = A * T + (T - 1) := by rw [hA, hT]; ring
    _ ≤ A * thetaR (1 / 2) + (T - 1) := by gcongr
    _ ≤ (k.factorial : ℝ) * zk k / π ^ k * z.im ^ k / t ^ k * thetaR (1 / 2) +
          (k.factorial : ℝ) * zk k / π ^ k * 2 ^ k / t ^ k := by
        gcongr
        linarith [one_le_thetaR (show (0 : ℝ) < 1 / 2 by norm_num)]
    _ = (k.factorial : ℝ) * zk k / π ^ k * (thetaR (1 / 2) * z.im ^ k + 2 ^ k) / t ^ k := by ring

/-! ## 3. Measurability, and `Θ ≥ 1`, antitone -/

theorem continuous_latTerm (p : ℤ × ℤ) (t : ℝ) : Continuous fun z : ℍ => rexp (-π * t * latQ z p) := by
  unfold latQ
  have : Continuous fun z : ℍ => Complex.normSq ((p.1 : ℂ) * z + p.2) / z.im := by
    refine Continuous.div (by fun_prop) UpperHalfPlane.continuous_im fun z => z.im_pos.ne'
  fun_prop

theorem latThetaR_eq_toReal (z : ℍ) {t : ℝ} (ht : 0 < t) :
    latThetaR z t = (∑' p : ℤ × ℤ, ENNReal.ofReal (rexp (-π * t * latQ z p))).toReal := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) (summable_latTerm z ht),
    ENNReal.toReal_ofReal (tsum_nonneg fun _ => (Real.exp_pos _).le)]
  rfl

theorem measurable_latThetaR {t : ℝ} (ht : 0 < t) : Measurable fun z : ℍ => latThetaR z t := by
  have h : Measurable fun z : ℍ => (∑' p : ℤ × ℤ, ENNReal.ofReal (rexp (-π * t * latQ z p))).toReal :=
    (Measurable.tsum fun p => (continuous_latTerm p t).measurable.ennreal_ofReal).ennreal_toReal
  have e : (fun z : ℍ => latThetaR z t) =
      fun z => (∑' p : ℤ × ℤ, ENNReal.ofReal (rexp (-π * t * latQ z p))).toReal :=
    funext fun z => latThetaR_eq_toReal z ht
  rw [e]
  exact h

theorem one_le_latThetaR (z : ℍ) {t : ℝ} (ht : 0 < t) : 1 ≤ latThetaR z t := by
  have h := (summable_latTerm z ht).le_tsum 0 (fun _ _ => (Real.exp_pos _).le)
  unfold latThetaR
  simpa [latQ] using h

theorem latThetaR_anti (z : ℍ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : latThetaR z t ≤ latThetaR z s := by
  unfold latThetaR
  refine (summable_latTerm z (lt_of_lt_of_le hs hst)).tsum_le_tsum (fun p => ?_) (summable_latTerm z hs)
  apply Real.exp_le_exp.2
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hst (latQ_nonneg z p)) Real.pi_pos.le
  linarith

end RH.Paths.Scattering

namespace RH.BilliardBound

open Complex Real Filter Topology Asymptotics MeasureTheory Set UpperHalfPlane RH.Paths.Scattering

open scoped ENNReal

/-! ## 4. The weights `y^σ` against `|ψ|²` on the tile -/

/-- `y^σ ≤ E(z, σ)` on the tile: the identity coset of the unfolded series. -/
theorem ofReal_im_rpow_le_eisW (σ : ℝ) {z : ℍ} (hz : z ∈ tile) : ENNReal.ofReal (z.im ^ σ) ≤ eisW σ z := by
  have hs : z ∈ halfStrip := ⟨hz.1, hz.2.1⟩
  unfold eisW
  calc ENNReal.ofReal (z.im ^ σ) = halfStrip.indicator (fun w : ℍ => ENNReal.ofReal (w.im ^ σ)) ((1 : W) • z) := by
        rw [one_smul, Set.indicator_of_mem hs]
    _ ≤ _ := ENNReal.le_tsum (f := fun g : W => halfStrip.indicator (fun w : ℍ => ENNReal.ofReal (w.im ^ σ)) (g • z)) 1

/-- `|ψ|² y^σ` is integrable on the tile for `σ > 1`. -/
theorem HeckeWave.integrableOn_sq_mul_rpow {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) {σ : ℝ}
    (hσ : 1 < σ) : IntegrableOn (fun z : ℍ => ‖ψ z‖ ^ 2 * z.im ^ σ) tile := by
  have hc := h.continuous_upper
  have him : Continuous fun z : ℍ => z.im ^ σ :=
    UpperHalfPlane.continuous_im.rpow_const fun z => Or.inl z.im_pos.ne'
  have hmeas : Measurable fun z : ℍ => ‖ψ z‖ ^ 2 * z.im ^ σ := ((hc.norm.pow 2).mul him).measurable
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => mul_nonneg (by positivity)
    (Real.rpow_nonneg z.im_pos.le _))]
  have hlt := h.lintegral_lt_top hσ
  have hlt' : ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * eisW σ z < ⊤ := ENNReal.lt_top_of_mul_ne_top_right hlt.ne two_ne_zero
  calc ∫⁻ z in tile, ENNReal.ofReal (‖ψ z‖ ^ 2 * z.im ^ σ) = ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * ENNReal.ofReal (z.im ^ σ) :=
        lintegral_congr fun z => by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ ≤ ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * eisW σ z :=
        setLIntegral_mono' measurableSet_tile fun z hz => mul_le_mul_right (ofReal_im_rpow_le_eisW σ hz) _
    _ < ⊤ := hlt'

theorem HeckeWave.integrableOn_sq {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    IntegrableOn (fun z : ℍ => ‖ψ z‖ ^ 2) tile := by
  have hmeas : Measurable fun z : ℍ => ‖ψ z‖ ^ 2 := (h.continuous_upper.norm.pow 2).measurable
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => by positivity)]
  calc ∫⁻ z in tile, ENNReal.ofReal (‖ψ z‖ ^ 2) = ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 :=
        lintegral_congr fun z => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ < ⊤ := lt_top_iff_ne_top.2 h.lintegral_tile_ne_top

/-! ## 5. The function `F(t) = ∫_tile |ψ|² Θ_z(t)` -/

/-- `F(t) = ∫_tile |ψ(z)|² Θ_z(t) dμ`. -/
noncomputable def rsF (ψ : ℂ → ℂ) (t : ℝ) : ℝ := ∫ z in tile, ‖ψ z‖ ^ 2 * latThetaR z t

/-- `‖ψ‖²_tile = ∫_tile |ψ|²`. -/
noncomputable def rsM (ψ : ℂ → ℂ) : ℝ := ∫ z in tile, ‖ψ z‖ ^ 2

/-- The bound: `|ψ|² (Θ_z(t) − 1) ≤ C_k t^{−k} (θ(½) |ψ|² y^k + 2^k |ψ|²)` on the tile, `t ≥ 1`. -/
theorem sq_mul_latThetaR_sub_one_le {ψ : ℂ → ℂ} {z : ℍ} (hz : z ∈ tile) {t : ℝ} (ht : 1 ≤ t) {k : ℕ} (hk : 1 ≤ k) :
    ‖ψ z‖ ^ 2 * (latThetaR z t - 1) ≤ (k.factorial : ℝ) * zk k / π ^ k / t ^ k *
      (thetaR (1 / 2) * (‖ψ z‖ ^ 2 * z.im ^ (k : ℝ)) + 2 ^ k * ‖ψ z‖ ^ 2) := by
  have hy := tile_im_gt hz
  have hb := latThetaR_sub_one_le z hy ht hk
  rw [Real.rpow_natCast]
  calc ‖ψ z‖ ^ 2 * (latThetaR z t - 1) ≤ ‖ψ z‖ ^ 2 *
        ((k.factorial : ℝ) * zk k / π ^ k * (thetaR (1 / 2) * z.im ^ k + 2 ^ k) / t ^ k) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

theorem HeckeWave.integrableOn_rsF_one {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) {t : ℝ}
    (ht : 1 ≤ t) : IntegrableOn (fun z : ℍ => ‖ψ z‖ ^ 2 * latThetaR z t) tile := by
  have ht0 : 0 < t := by linarith
  have hb : IntegrableOn (fun z : ℍ => ‖ψ z‖ ^ 2 + (2 : ℕ).factorial * zk 2 / π ^ 2 / t ^ 2 *
      (thetaR (1 / 2) * (‖ψ z‖ ^ 2 * z.im ^ ((2 : ℕ) : ℝ)) + 2 ^ 2 * ‖ψ z‖ ^ 2)) tile :=
    h.integrableOn_sq.add ((((h.integrableOn_sq_mul_rpow (by norm_num)).const_mul _).add
      (h.integrableOn_sq.const_mul _)).const_mul _)
  refine hb.mono' ((h.continuous_upper.norm.pow 2).measurable.mul (measurable_latThetaR ht0)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_tile).2 (ae_of_all _ fun z hz => ?_))
  have h1 := one_le_latThetaR z ht0
  have h2 := sq_mul_latThetaR_sub_one_le (ψ := ψ) hz ht (k := 2) (by norm_num)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (by linarith))]
  nlinarith

theorem HeckeWave.integrableOn_rsF {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) {t : ℝ}
    (ht : 0 < t) : IntegrableOn (fun z : ℍ => ‖ψ z‖ ^ 2 * latThetaR z t) tile := by
  rcases le_or_gt 1 t with h1 | h1
  · exact h.integrableOn_rsF_one h1
  · have ht' : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
    have hI : IntegrableOn (fun z : ℍ => t⁻¹ * (‖ψ z‖ ^ 2 * latThetaR z (1 / t))) tile :=
      (h.integrableOn_rsF_one ht').const_mul t⁻¹
    refine IntegrableOn.congr_fun hI (fun z _ => ?_) measurableSet_tile
    have e := latThetaR_inv z (one_div_pos.2 ht)
    rw [one_div_one_div] at e
    show t⁻¹ * (‖ψ z‖ ^ 2 * latThetaR z (1 / t)) = ‖ψ z‖ ^ 2 * latThetaR z t
    rw [e]
    field_simp

/-- **`F(1/t) = t F(t)`**. -/
theorem rsF_inv (ψ : ℂ → ℂ) {t : ℝ} (ht : 0 < t) : rsF ψ (1 / t) = t * rsF ψ t := by
  unfold rsF
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_tile fun z _ => ?_
  rw [latThetaR_inv z ht]
  ring

theorem HeckeWave.rsF_sub_le {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) {t : ℝ} (ht : 1 ≤ t)
    {k : ℕ} (hk : 2 ≤ k) :
    |rsF ψ t - rsM ψ| ≤ (k.factorial : ℝ) * zk k / π ^ k / t ^ k *
      (thetaR (1 / 2) * (∫ z in tile, ‖ψ z‖ ^ 2 * z.im ^ (k : ℝ)) + 2 ^ k * rsM ψ) := by
  have ht0 : 0 < t := by linarith
  have hI1 := h.integrableOn_rsF ht0
  have hI0 := h.integrableOn_sq
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hIk := h.integrableOn_sq_mul_rpow hk1
  have hdiff : rsF ψ t - rsM ψ = ∫ z in tile, ‖ψ z‖ ^ 2 * (latThetaR z t - 1) := by
    unfold rsF rsM
    rw [← integral_sub hI1 hI0]
    exact setIntegral_congr_fun measurableSet_tile fun z _ => by ring
  have hnn : 0 ≤ ∫ z in tile, ‖ψ z‖ ^ 2 * (latThetaR z t - 1) :=
    setIntegral_nonneg measurableSet_tile fun z _ =>
      mul_nonneg (by positivity) (by linarith [one_le_latThetaR z ht0])
  rw [hdiff, abs_of_nonneg hnn]
  have hf : IntegrableOn (fun z : ℍ => ‖ψ z‖ ^ 2 * (latThetaR z t - 1)) tile :=
    (hI1.sub hI0).congr_fun (fun z _ => by simp only [Pi.sub_apply]; ring) measurableSet_tile
  have hA := hIk.const_mul (thetaR (1 / 2))
  have hB := hI0.const_mul ((2 : ℝ) ^ k)
  have hbound : IntegrableOn (fun z : ℍ => (k.factorial : ℝ) * zk k / π ^ k / t ^ k *
      (thetaR (1 / 2) * (‖ψ z‖ ^ 2 * z.im ^ (k : ℝ)) + 2 ^ k * ‖ψ z‖ ^ 2)) tile := by
    have := (hA.add hB).const_mul ((k.factorial : ℝ) * zk k / π ^ k / t ^ k)
    exact this
  calc ∫ z in tile, ‖ψ z‖ ^ 2 * (latThetaR z t - 1)
      ≤ ∫ z in tile, (k.factorial : ℝ) * zk k / π ^ k / t ^ k *
          (thetaR (1 / 2) * (‖ψ z‖ ^ 2 * z.im ^ (k : ℝ)) + 2 ^ k * ‖ψ z‖ ^ 2) :=
        setIntegral_mono_on hf hbound measurableSet_tile fun z hz =>
          sq_mul_latThetaR_sub_one_le hz ht (by omega)
    _ = (k.factorial : ℝ) * zk k / π ^ k / t ^ k *
          (thetaR (1 / 2) * (∫ z in tile, ‖ψ z‖ ^ 2 * z.im ^ (k : ℝ)) + 2 ^ k * rsM ψ) := by
        rw [integral_const_mul, integral_add hA hB, integral_const_mul, integral_const_mul]
        rfl

/-- `F(t) − ‖ψ‖²` decays faster than every power. -/
theorem HeckeWave.rsF_isBigO {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) (r : ℝ) :
    (fun t : ℝ => (rsF ψ t : ℂ) - rsM ψ) =O[atTop] (· ^ r) := by
  obtain ⟨k, hk2, hkr⟩ : ∃ k : ℕ, 2 ≤ k ∧ -(k : ℝ) ≤ r := by
    refine ⟨max 2 ⌈-r⌉₊, le_max_left _ _, ?_⟩
    have h1 := Nat.le_ceil (-r)
    have h2 : ((⌈-r⌉₊ : ℕ) : ℝ) ≤ ((max 2 ⌈-r⌉₊ : ℕ) : ℝ) := by exact_mod_cast le_max_right _ _
    linarith
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  set C := (k.factorial : ℝ) * zk k / π ^ k *
    (thetaR (1 / 2) * (∫ z in tile, ‖ψ z‖ ^ 2 * z.im ^ (k : ℝ)) + 2 ^ k * rsM ψ) with hC
  have hZ : 0 ≤ zk k := tsum_nonneg fun n => by positivity
  have hθ : 0 ≤ thetaR (1 / 2) := by linarith [one_le_thetaR (show (0 : ℝ) < 1 / 2 by norm_num)]
  have hI : 0 ≤ ∫ z in tile, ‖ψ z‖ ^ 2 * z.im ^ (k : ℝ) :=
    setIntegral_nonneg measurableSet_tile fun z _ => mul_nonneg (by positivity) (Real.rpow_nonneg z.im_pos.le _)
  have hMn : 0 ≤ rsM ψ := setIntegral_nonneg measurableSet_tile fun z _ => by positivity
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) hZ) (by positivity))
      (add_nonneg (mul_nonneg hθ hI) (mul_nonneg (by positivity) hMn))
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht0 : 0 < t := by linarith
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
  have hpow : (t ^ k)⁻¹ ≤ t ^ r := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg ht0.le]
    exact Real.rpow_le_rpow_of_exponent_le ht hkr
  calc |rsF ψ t - rsM ψ| ≤ (k.factorial : ℝ) * zk k / π ^ k / t ^ k *
        (thetaR (1 / 2) * (∫ z in tile, ‖ψ z‖ ^ 2 * z.im ^ (k : ℝ)) + 2 ^ k * rsM ψ) := h.rsF_sub_le ht hk2
    _ = C * (t ^ k)⁻¹ := by rw [hC]; ring
    _ ≤ C * t ^ r := mul_le_mul_of_nonneg_left hpow hC0

theorem HeckeWave.rsF_antitoneOn {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    AntitoneOn (rsF ψ) (Ioi 0) := fun a ha b hb hab => by
  unfold rsF
  exact setIntegral_mono_on (h.integrableOn_rsF hb) (h.integrableOn_rsF ha) measurableSet_tile fun z _ =>
    mul_le_mul_of_nonneg_left (latThetaR_anti z ha hab) (by positivity)

theorem HeckeWave.locallyIntegrableOn_rsF {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    LocallyIntegrableOn (fun t : ℝ => (rsF ψ t : ℂ)) (Ioi 0) := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro K hK hKc
  exact Integrable.ofReal ((h.rsF_antitoneOn.mono hK).integrableOn_isCompact hKc)

/-! ## 6. The pair and the continued Rankin–Selberg integral -/

/-- `(F, F)` is a weak functional-equation pair of weight `1`, root number `1`, constant terms `‖ψ‖²_tile`. -/
noncomputable def HeckeWave.rsPair {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) : WeakFEPair ℂ where
  f := fun t => (rsF ψ t : ℂ)
  g := fun t => (rsF ψ t : ℂ)
  k := 1
  ε := 1
  f₀ := (rsM ψ : ℂ)
  g₀ := (rsM ψ : ℂ)
  hf_int := h.locallyIntegrableOn_rsF
  hg_int := h.locallyIntegrableOn_rsF
  hk := one_pos
  hε := one_ne_zero
  h_feq := fun x hx => by
    show (rsF ψ (1 / x) : ℂ) = _
    rw [rsF_inv ψ hx]
    simp
  hf_top := h.rsF_isBigO
  hg_top := h.rsF_isBigO

theorem HeckeWave.rsPair_symm_Λ {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    h.rsPair.symm.Λ = h.rsPair.Λ := by
  funext w
  simp [WeakFEPair.Λ, WeakFEPair.Λ₀, WeakFEPair.f_modif, WeakFEPair.symm, HeckeWave.rsPair]

/-- **The Rankin–Selberg integral, continued**: `R(w) = Λ_ψ(w)/2`, `Λ_ψ` the completed `L`-function of `(F, F)`. -/
noncomputable def HeckeWave.rsR {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) (w : ℂ) : ℂ :=
  h.rsPair.Λ w / 2

theorem HeckeWave.differentiableAt_rsR {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) {w : ℂ}
    (hw0 : w ≠ 0) (hw1 : w ≠ 1) : DifferentiableAt ℂ h.rsR w := by
  have hd := h.rsPair.differentiableAt_Λ (s := w) (Or.inl hw0)
    (Or.inl (by simpa [HeckeWave.rsPair] using hw1))
  exact hd.div_const 2

/-- **`R(1 − w) = R(w)`**. -/
theorem HeckeWave.rsR_one_sub {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) (w : ℂ) :
    h.rsR (1 - w) = h.rsR w := by
  have hfe := h.rsPair.functional_equation w
  rw [h.rsPair_symm_Λ] at hfe
  have hk : (h.rsPair.k : ℂ) = 1 := by simp [HeckeWave.rsPair]
  have hε : h.rsPair.ε = 1 := rfl
  rw [hk, hε, one_smul] at hfe
  unfold HeckeWave.rsR
  rw [hfe]

/-- The pole at `w = 1`, of residue `½ ‖ψ‖²_tile`. -/
theorem HeckeWave.rsR_residue_one {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    Tendsto (fun w : ℂ => (w - 1) * h.rsR w) (𝓝[≠] 1) (𝓝 ((rsM ψ : ℂ) / 2)) := by
  have hr := h.rsPair.Λ_residue_k
  have hk : (h.rsPair.k : ℂ) = 1 := by simp [HeckeWave.rsPair]
  have h2 : h.rsPair.ε • h.rsPair.g₀ = (rsM ψ : ℂ) := by simp [HeckeWave.rsPair]
  rw [hk, h2] at hr
  refine (hr.div_const 2).congr fun w => ?_
  unfold HeckeWave.rsR
  rw [smul_eq_mul]
  ring

/-- The pole at `w = 0`, of residue `−½ ‖ψ‖²_tile`. -/
theorem HeckeWave.rsR_residue_zero {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    Tendsto (fun w : ℂ => w * h.rsR w) (𝓝[≠] 0) (𝓝 (-(rsM ψ : ℂ) / 2)) := by
  have hr := h.rsPair.Λ_residue_zero
  have h2 : -h.rsPair.f₀ = -(rsM ψ : ℂ) := by simp [HeckeWave.rsPair]
  rw [h2] at hr
  refine (hr.div_const 2).congr fun w => ?_
  unfold HeckeWave.rsR
  rw [smul_eq_mul]
  ring

/-! ## 7. `R(σ) = Λ(2σ) ∫_tile |ψ|² E(·, σ)` for real `σ > 1` -/

/-- `Λ(2σ)` is a positive real for `σ > ½`. -/
theorem completedZeta_two_mul_re {σ : ℝ} (hσ : 1 / 2 < σ) :
    0 < (completedRiemannZeta (2 * σ)).re ∧ completedRiemannZeta (2 * σ) = ((completedRiemannZeta (2 * σ)).re : ℂ) := by
  have hσ0 : 0 < (σ : ℂ).re := by simp; linarith
  have hz := zeta_eq_tsum_one_div_nat_cpow (s := 2 * (σ : ℂ)) (by simp; linarith)
  have hterm : ∀ n : ℕ, 1 / (n : ℂ) ^ (2 * (σ : ℂ)) = ((1 / (n : ℝ) ^ (2 * σ) : ℝ) : ℂ) := fun n => by
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast
    rfl
  have hsum : Summable fun n : ℕ => 1 / (n : ℝ) ^ (2 * σ) := Real.summable_one_div_nat_rpow.2 (by linarith)
  have hpos : 0 < ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * σ) := by
    have h1 := hsum.le_tsum 1 (fun n _ => by positivity)
    simp only [Nat.cast_one, Real.one_rpow, div_one] at h1
    linarith
  set c : ℝ := π ^ (-σ) * Real.Gamma σ * ∑' n : ℕ, 1 / (n : ℝ) ^ (2 * σ) with hc
  have hcpos : 0 < c :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by linarith))) hpos
  have hΛ : completedRiemannZeta (2 * σ) = (c : ℂ) := by
    rw [completedZeta_two_mul hσ0, hz, tsum_congr hterm, ← Complex.ofReal_tsum, hc, Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_cpow Real.pi_pos.le, Complex.ofReal_neg, ← Complex.Gamma_ofReal]
  rw [hΛ, Complex.ofReal_re]
  exact ⟨hcpos, rfl⟩

/-- **The real Mellin transform of `Θ_z − 1`**: for `σ > 1`, `t^{σ−1}(Θ_z(t) − 1)` is integrable on `(0, ∞)` and its integral
is `2Λ(2σ)E(z, σ)`. -/
theorem latThetaR_mellin (z : ℍ) {σ : ℝ} (hσ : 1 < σ) :
    IntegrableOn (fun t : ℝ => t ^ (σ - 1) * (latThetaR z t - 1)) (Ioi 0) ∧
      ((∫ t in Ioi (0 : ℝ), t ^ (σ - 1) * (latThetaR z t - 1) : ℝ) : ℂ) =
        2 * (completedRiemannZeta (2 * σ) * eisensteinE σ z) := by
  have hM := (latPair z).hasMellin (s := (σ : ℂ)) (by simpa [latPair] using hσ)
  have hpt : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ ((σ : ℂ) - 1) • (latTheta z t - 1) =
      ((t ^ (σ - 1) * (latThetaR z t - 1) : ℝ) : ℂ) := by
    intro t ht
    rw [latTheta_eq_ofReal, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_cpow (le_of_lt ht)]
    push_cast
    ring
  have hconv : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((σ : ℂ) - 1) • (latTheta z t - 1)) (Ioi 0) := hM.1
  have hc2 : IntegrableOn (fun t : ℝ => ((t ^ (σ - 1) * (latThetaR z t - 1) : ℝ) : ℂ)) (Ioi 0) :=
    IntegrableOn.congr_fun hconv hpt measurableSet_Ioi
  refine ⟨(Integrable.re hc2).congr (ae_of_all _ fun _ => rfl), ?_⟩
  have hval : mellin (fun t : ℝ => latTheta z t - 1) σ = (latPair z).Λ σ := hM.2
  rw [← integral_complex_ofReal, ← setIntegral_congr_fun measurableSet_Ioi hpt]
  change mellin (fun t : ℝ => latTheta z t - 1) σ = _
  exact mellin_latTheta z (by simpa using hσ)

/-- At a generic point, `∫₀^∞ t^{σ−1}(Θ_z(t) − 1) dt = 2Λ(2σ) E(z, σ)` in `ℝ≥0∞`, with `E` the unfolded series. -/
theorem lintegral_latThetaR_mellin {z : ℍ} (hz : z ∈ generic) {σ : ℝ} (hσ : 1 < σ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (σ - 1) * (latThetaR z t - 1)) =
      ENNReal.ofReal (2 * (completedRiemannZeta (2 * σ)).re) * eisW σ z := by
  obtain ⟨hint, hval⟩ := latThetaR_mellin z hσ
  obtain ⟨hcpos, hΛ⟩ := completedZeta_two_mul_re (σ := σ) (by linarith)
  obtain ⟨hW, him⟩ := eisW_eq_eisensteinE hσ hz
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ t ^ (σ - 1) * (latThetaR z t - 1) := fun t ht =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (by linarith [one_le_latThetaR z ht])
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hnn))]
  set r := ∫ t in Ioi (0 : ℝ), t ^ (σ - 1) * (latThetaR z t - 1) with hr
  have hr0 : 0 ≤ r := setIntegral_nonneg measurableSet_Ioi hnn
  set E := eisensteinE σ z with hEdef
  have hE : E = (E.re : ℂ) := Complex.ext (by simp) (by simp [him])
  have hreal : r = 2 * (completedRiemannZeta (2 * σ)).re * E.re := by
    have h2 := hval
    rw [hΛ, hE] at h2
    have h3 : ((r : ℝ) : ℂ) = ((2 * (completedRiemannZeta (2 * σ)).re * E.re : ℝ) : ℂ) := by
      rw [h2]
      push_cast
      ring
    exact_mod_cast h3
  have hEre : 0 ≤ E.re := by
    by_contra hneg
    have : 2 * (completedRiemannZeta (2 * σ)).re * E.re < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (lt_of_not_ge hneg)
    linarith
  rw [hreal, ENNReal.ofReal_mul (by linarith), hW]

theorem HeckeWave.rsF_sub_eq {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) {t : ℝ} (ht : 0 < t) :
    rsF ψ t - rsM ψ = ∫ z in tile, ‖ψ z‖ ^ 2 * (latThetaR z t - 1) := by
  unfold rsF rsM
  rw [← integral_sub (h.integrableOn_rsF ht) h.integrableOn_sq]
  exact setIntegral_congr_fun measurableSet_tile fun z _ => by ring

theorem measurable_latTerm₂ (p : ℤ × ℤ) : Measurable fun q : ℝ × ℍ => rexp (-π * q.1 * latQ q.2 p) := by
  have hQ : Continuous fun q : ℝ × ℍ => latQ q.2 p := by
    unfold latQ
    exact Continuous.div (by fun_prop) (UpperHalfPlane.continuous_im.comp continuous_snd)
      fun q => q.2.im_pos.ne'
  have : Continuous fun q : ℝ × ℍ => rexp (-π * q.1 * latQ q.2 p) := by fun_prop
  exact this.measurable

/-- **The continued Rankin–Selberg integral is the Rankin–Selberg integral**: for real `σ > 1`,
`R(σ) = Λ(2σ) ∫_tile |ψ|² E(·, σ) dμ`, with `E` the unfolded series and `Λ` the completed Riemann zeta. -/
theorem HeckeWave.rsR_eq {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) {σ : ℝ} (hσ : 1 < σ) :
    h.rsR σ = completedRiemannZeta (2 * σ) * ((∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * eisW σ z).toReal : ℂ) := by
  obtain ⟨hcpos, hΛ⟩ := completedZeta_two_mul_re (σ := σ) (by linarith)
  set c := (completedRiemannZeta (2 * σ)).re with hc
  have hM := h.rsPair.hasMellin (s := (σ : ℂ)) (by simpa [HeckeWave.rsPair] using hσ)
  set D : ℝ → ℝ := fun t => ∫ z in tile, ‖ψ z‖ ^ 2 * (latThetaR z t - 1) with hD
  have hpt : ∀ t ∈ Ioi (0 : ℝ), (t : ℂ) ^ ((σ : ℂ) - 1) • ((rsF ψ t : ℂ) - (rsM ψ : ℂ)) =
      ((t ^ (σ - 1) * D t : ℝ) : ℂ) := by
    intro t ht
    rw [← Complex.ofReal_sub, h.rsF_sub_eq ht, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_cpow (le_of_lt ht)]
    push_cast
    ring
  have hconv : IntegrableOn (fun t : ℝ => (t : ℂ) ^ ((σ : ℂ) - 1) • ((rsF ψ t : ℂ) - (rsM ψ : ℂ))) (Ioi 0) := hM.1
  have hc2 := IntegrableOn.congr_fun hconv hpt measurableSet_Ioi
  have hIr : IntegrableOn (fun t : ℝ => t ^ (σ - 1) * D t) (Ioi 0) :=
    (Integrable.re hc2).congr (ae_of_all _ fun _ => rfl)
  have hval : h.rsPair.Λ σ = ((∫ t in Ioi (0 : ℝ), t ^ (σ - 1) * D t : ℝ) : ℂ) := by
    rw [← hM.2, ← integral_complex_ofReal, ← setIntegral_congr_fun measurableSet_Ioi hpt]
    rfl
  have hDnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ t ^ (σ - 1) * D t := fun t ht =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (setIntegral_nonneg measurableSet_tile fun z _ =>
      mul_nonneg (by positivity) (by linarith [one_le_latThetaR z ht]))
  have hlin : ∫ t in Ioi (0 : ℝ), t ^ (σ - 1) * D t =
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (σ - 1) * D t)).toReal :=
    integral_eq_lintegral_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hDnn))
      hIr.aestronglyMeasurable
  -- the integrand on the product, measurable
  set H : ℝ → ℍ → ℝ≥0∞ := fun t z => ENNReal.ofReal (t ^ (σ - 1)) * (‖ψ z‖ₑ ^ 2 *
      (∑' p : ℤ × ℤ, ENNReal.ofReal (rexp (-π * t * latQ z p)) - 1)) with hH
  have hHm : Measurable (Function.uncurry H) := by
    have h1 : Measurable fun q : ℝ × ℍ => ENNReal.ofReal (q.1 ^ (σ - 1)) :=
      (measurable_fst.pow_const (σ - 1)).ennreal_ofReal
    have h2 : Measurable fun q : ℝ × ℍ => ‖ψ q.2‖ₑ ^ 2 :=
      ((h.continuous_upper.measurable.comp measurable_snd).enorm).pow_const 2
    have h3 : Measurable fun q : ℝ × ℍ => ∑' p : ℤ × ℤ, ENNReal.ofReal (rexp (-π * q.1 * latQ q.2 p)) :=
      Measurable.tsum fun p => (measurable_latTerm₂ p).ennreal_ofReal
    exact h1.mul (h2.mul (h3.sub measurable_const))
  have hHeq : ∀ t ∈ Ioi (0 : ℝ), ∀ z : ℍ,
      H t z = ENNReal.ofReal (t ^ (σ - 1) * (‖ψ z‖ ^ 2 * (latThetaR z t - 1))) := by
    intro t ht z
    have hS : ∑' p : ℤ × ℤ, ENNReal.ofReal (rexp (-π * t * latQ z p)) = ENNReal.ofReal (latThetaR z t) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le) (summable_latTerm z ht)).symm
    simp only [hH]
    rw [hS, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt ht) _)]
  -- the t-integrand as an integral over the tile
  have hrow : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ (σ - 1) * D t) = ∫⁻ z in tile, H t z := by
    intro t ht
    have hf : IntegrableOn (fun z : ℍ => ‖ψ z‖ ^ 2 * (latThetaR z t - 1)) tile :=
      ((h.integrableOn_rsF ht).sub h.integrableOn_sq).congr_fun
        (fun z _ => by simp only [Pi.sub_apply]; ring) measurableSet_tile
    have hnn : 0 ≤ᵐ[volume.restrict tile] fun z : ℍ => t ^ (σ - 1) * (‖ψ z‖ ^ 2 * (latThetaR z t - 1)) :=
      ae_of_all _ fun z => mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _)
        (mul_nonneg (by positivity) (by linarith [one_le_latThetaR z ht]))
    rw [hD]
    simp only []
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hf.const_mul _) hnn]
    exact lintegral_congr fun z => (hHeq t ht z).symm
  -- the z-integrand as a Mellin transform
  have hcol : ∀ᵐ z ∂(volume.restrict tile), ∫⁻ t in Ioi (0 : ℝ), H t z =
      ENNReal.ofReal (2 * c) * (‖ψ z‖ₑ ^ 2 * eisW σ z) := by
    filter_upwards [ae_restrict_of_ae ae_generic] with z hz
    have e1 : ∀ t ∈ Ioi (0 : ℝ), H t z =
        ‖ψ z‖ₑ ^ 2 * ENNReal.ofReal (t ^ (σ - 1) * (latThetaR z t - 1)) := by
      intro t ht
      rw [hHeq t ht z, show t ^ (σ - 1) * (‖ψ z‖ ^ 2 * (latThetaR z t - 1)) =
        ‖ψ z‖ ^ 2 * (t ^ (σ - 1) * (latThetaR z t - 1)) by ring, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [setLIntegral_congr_fun measurableSet_Ioi e1, lintegral_const_mul' _ _ (by simp),
      lintegral_latThetaR_mellin hz hσ]
    ring
  have hswap : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ z in tile, H t z = ∫⁻ z in tile, ∫⁻ t in Ioi (0 : ℝ), H t z :=
    lintegral_lintegral_swap hHm.aemeasurable
  have hX : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (σ - 1) * D t) =
      ENNReal.ofReal (2 * c) * ∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * eisW σ z := by
    rw [setLIntegral_congr_fun measurableSet_Ioi hrow, hswap, lintegral_congr_ae hcol,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold HeckeWave.rsR
  rw [hval, hlin, hX, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), hΛ]
  push_cast
  ring

/-- **The Rankin–Selberg theorem for an odd Hecke wave**: with `a_n(y) = C_n √y K_{s−½}(2π|n|y)`, the function
`R(w)` is holomorphic on `ℂ` off `w = 0, 1`, `R(1 − w) = R(w)`, `(w − 1)R(w) → ½ ‖ψ‖²_tile` at `w = 1`, and for real `σ > 1`
`R(σ) = Λ(2σ) · ½ (2π)^{−σ} (∫₀^∞ t^{σ−1}|K_{s−½}|² dt) ∑_n |C_n|² |n|^{−σ}`: the completed Rankin–Selberg Dirichlet series
of the wave continues to the plane with the functional equation `w ↔ 1 − w`. -/
theorem HeckeWave.rankin_continuation {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    ∃ C : ℤ → ℂ,
      (∀ n : ℤ, n ≠ 0 → ∀ y : ℝ, 0 < y →
        coeffLine ψ n y = C n * RH.BilliardBound.prof (s - 1 / 2) (freq n) y) ∧
      (∀ w : ℂ, w ≠ 0 → w ≠ 1 → DifferentiableAt ℂ h.rsR w) ∧
      (∀ w : ℂ, h.rsR (1 - w) = h.rsR w) ∧
      Tendsto (fun w : ℂ => (w - 1) * h.rsR w) (𝓝[≠] 1) (𝓝 ((rsM ψ : ℂ) / 2)) ∧
      ∀ σ : ℝ, 1 < σ → h.rsR σ = completedRiemannZeta (2 * σ) *
        (((2 * π) ^ (-σ) * besselSq (s - 1 / 2) σ * (∑' n : ℤ, ‖C n‖ ^ 2 * |(n : ℝ)| ^ (-σ)) / 2 : ℝ) : ℂ) := by
  obtain ⟨C, hC, -, -, hsum, -⟩ := h.rankin_average
  refine ⟨C, hC, fun w h0 h1 => h.differentiableAt_rsR h0 h1, h.rsR_one_sub, h.rsR_residue_one, fun σ hσ => ?_⟩
  have hσ0 : 0 < σ := by linarith
  have ha : 0 ≤ (2 * π) ^ (-σ) * besselSq (s - 1 / 2) σ :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (besselSq_nonneg _ _)
  have hS0 : 0 ≤ ∑' n : ℤ, ‖C n‖ ^ 2 * |(n : ℝ)| ^ (-σ) :=
    tsum_nonneg fun n => mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _)
  have hRS := rankin_selberg_of_coeff h.smooth h.inv h.odd h.half hC hσ0
  have e : ∀ n : ℤ, ‖C n‖ₑ ^ 2 * ENNReal.ofReal (|(n : ℝ)| ^ (-σ)) =
      ENNReal.ofReal (‖C n‖ ^ 2 * |(n : ℝ)| ^ (-σ)) := fun n => by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  simp only [e] at hRS
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _))
    (hsum σ hσ), ← ENNReal.ofReal_mul ha] at hRS
  have hX : (∫⁻ z in tile, ‖ψ z‖ₑ ^ 2 * eisW σ z).toReal =
      (2 * π) ^ (-σ) * besselSq (s - 1 / 2) σ * (∑' n : ℤ, ‖C n‖ ^ 2 * |(n : ℝ)| ^ (-σ)) / 2 := by
    have h2 := congrArg ENNReal.toReal hRS
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg ha hS0)] at h2
    have h22 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h22] at h2
    linarith
  rw [h.rsR_eq hσ, hX]

end RH.BilliardBound
