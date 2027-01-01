import Vendor.Whole.Dec25.YmGapSupplied.ClassStep

/-!
# One network step sees few states: the finite-rank bound of the half-step with a holonomy

The half-step with a holonomy (`holonomyStep`, ym_gap's, `Dec25/YmGapSupplied/ClassStep.lean`) acts on functions of a class and **one** group
element. Its kernel is `e^{-β} exp (β Re tr (x⁻¹ y)/d)`, a power series in the `2d²` real coordinates of `y`. Cut at the order `K`, it only reads the
`|ι| K^{2d²}` moments of an observable, and what is left is `β^K/K!`.

* `exp_rem`: the remainder of the exponential series.
* `ret_inv_mul`: the normalised trace of `x⁻¹ y` in coordinates.
* **`linkStep_small`**: on a function whose moments below `K` vanish the one-link step is at most `β^K/K! e^β` times its mean size.
* **`exists_killed`**: among more than `|ι| K^{2d²} + 1` observables some combination with largest coefficient `1` has no moments below `K`.
* **`pair_small`**: on it one half-step is at most a constant times `β^K/K!`, and the constant does not depend on `K`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.FixedNetwork

open MeasureTheory YM Finset YangMills RH.YmGapSupplied
open YangMills.LatticeLetter
open scoped BigOperators Nat

/-- The remainder of the exponential series. -/
theorem exp_rem {b t : ℝ} (ht : |t| ≤ b) (K : ℕ) :
    |Real.exp t - ∑ m ∈ range K, t ^ m / m !| ≤ b ^ K / K ! * Real.exp b := by
  have h1 : |Real.exp t - ∑ m ∈ range K, t ^ m / m !| ≤ Real.exp |t| - ∑ m ∈ range K, |t| ^ m / m ! := by
    have h := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (t : ℂ) K
    have e : Complex.exp (t : ℂ) - ∑ m ∈ range K, (t : ℂ) ^ m / (m ! : ℂ) = ((Real.exp t - ∑ m ∈ range K, t ^ m / m ! : ℝ) : ℂ) := by
      push_cast; rfl
    rwa [e, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h
  refine h1.trans ?_
  have h0 : 0 ≤ |t| := abs_nonneg t
  have hs : Summable fun m : ℕ => |t| ^ m / m ! := Real.summable_pow_div_factorial |t|
  have he : Real.exp |t| = ∑' m : ℕ, |t| ^ m / m ! := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have h2 : Real.exp |t| - ∑ m ∈ range K, |t| ^ m / m ! = ∑' m : ℕ, |t| ^ (m + K) / (m + K)! := by
    rw [he, ← hs.sum_add_tsum_nat_add K]; ring
  have h3 : ∑' m : ℕ, |t| ^ (m + K) / (m + K)! ≤ ∑' m : ℕ, |t| ^ K / K ! * (|t| ^ m / m !) := by
    refine ((summable_nat_add_iff K).2 hs).tsum_le_tsum (fun m => ?_) (hs.mul_left _)
    have hf : ((m ! * K ! : ℕ) : ℝ) ≤ ((m + K)! : ℕ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add m K)
    have hp : (0 : ℝ) < ((m ! * K ! : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    calc |t| ^ (m + K) / ((m + K)! : ℕ) ≤ |t| ^ (m + K) / ((m ! * K ! : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (pow_nonneg h0 _) hp hf
      _ = |t| ^ K / K ! * (|t| ^ m / m !) := by
          push_cast; rw [pow_add]; field_simp
  rw [h2]
  refine h3.trans ?_
  rw [tsum_mul_left, ← he]
  have hK : (0 : ℝ) < K ! := by exact_mod_cast Nat.factorial_pos K
  exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 ht K) hK.le) (Real.exp_le_exp.2 ht) (Real.exp_pos _).le
    (div_nonneg (pow_nonneg (h0.trans ht) _) hK.le)

variable (G : Gauge)

/-- The real coordinates of a group element. -/
abbrev Co : Type := (Fin G.repDim × Fin G.repDim) × Bool

/-- A coordinate: the real or the imaginary part of an entry. -/
def co (r : Co G) (x : G.El) : ℝ := if r.2 then (G.mat x r.1.1 r.1.2).im else (G.mat x r.1.1 r.1.2).re

@[fun_prop] theorem continuous_co (r : Co G) : Continuous (co G r) := by
  unfold co
  split
  · exact Complex.continuous_im.comp (G.continuous_mat.matrix_elem _ _)
  · exact Complex.continuous_re.comp (G.continuous_mat.matrix_elem _ _)

/-- The normalised trace of `x⁻¹ y` in coordinates. -/
theorem ret_inv_mul (x y : G.El) : ret G (x⁻¹ * y) = ∑ r : Co G, co G r x / G.repDim * co G r y := by
  have h : (G.mat (x⁻¹ * y)).trace.re = ∑ r : Co G, co G r x * co G r y := by
    rw [Gauge.mat_mul, Gauge.mat_inv, Matrix.trace, Complex.re_sum, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool, Matrix.star_apply]
    simp only [co, if_true, Bool.false_eq_true, if_false, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [ret_eq, h, Finset.sum_div]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- The monomial with the exponents `α`. -/
def mon {K : ℕ} (α : Co G → Fin K) (y : G.El) : ℝ := ∏ r, co G r y ^ (α r : ℕ)

@[fun_prop] theorem continuous_mon {K : ℕ} (α : Co G → Fin K) : Continuous (mon G α) :=
  continuous_finsetProd _ fun r _ => (continuous_co G r).pow _

/-- With no moments below `K`, no power below `K` of the trace is seen. -/
theorem integral_pow_eq_zero {K : ℕ} {f : G.El → ℝ} (hf : Continuous f) (h : ∀ α : Co G → Fin K, ∫ y, mon G α y * f y ∂G.probHaar = 0)
    (x : G.El) {m : ℕ} (hm : m < K) : ∫ y, ret G (x⁻¹ * y) ^ m * f y ∂G.probHaar = 0 := by
  have e : ∀ y, ret G (x⁻¹ * y) ^ m * f y = ∑ k ∈ Finset.piAntidiag (Finset.univ : Finset (Co G)) m,
      ((Nat.multinomial Finset.univ k : ℝ) * ∏ r, (co G r x / G.repDim) ^ k r) * ((∏ r, co G r y ^ k r) * f y) := fun y => by
    rw [ret_inv_mul, Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib]; ring
  simp_rw [e]
  have hk : ∀ k ∈ Finset.piAntidiag (Finset.univ : Finset (Co G)) m, ∀ r, k r < K := fun k hk r => by
    have h1 := (Finset.mem_piAntidiag.1 hk).1
    calc k r ≤ Finset.univ.sum k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      _ = m := h1
      _ < K := hm
  rw [integral_finsetSum _ fun k _ => ?_]
  · refine Finset.sum_eq_zero fun k hk' => ?_
    rw [integral_const_mul]
    have := h fun r => ⟨k r, hk k hk' r⟩
    unfold mon at this
    rw [this, mul_zero]
  · refine (integrable_of_continuous G ?_).const_mul _
    exact (continuous_finsetProd _ fun r _ => (continuous_co G r).pow _).mul hf

/-- **With no moments below `K` the one-link step is at most `β^K/K! e^β` times the mean size.** -/
theorem linkStep_small {β : ℝ} (hβ : 0 ≤ β) {K : ℕ} {f : G.El → ℝ} (hf : Continuous f)
    (h : ∀ α : Co G → Fin K, ∫ y, mon G α y * f y ∂G.probHaar = 0) (x : G.El) :
    |linkStep G β f x| ≤ β ^ K / K ! * Real.exp β * ∫ y, |f y| ∂G.probHaar := by
  have hr : Continuous fun y : G.El => ret G (x⁻¹ * y) := (continuous_ret G).comp (continuous_const.mul continuous_id)
  set P : G.El → ℝ := fun y => ∑ m ∈ range K, (β * ret G (x⁻¹ * y)) ^ m / m ! with hP
  have hPc : Continuous P := continuous_finsetSum _ fun m _ => ((continuous_const.mul hr).pow m).div_const _
  have h0 : ∫ y, P y * f y ∂G.probHaar = 0 := by
    have e : ∀ y, P y * f y = ∑ m ∈ range K, β ^ m / m ! * (ret G (x⁻¹ * y) ^ m * f y) := fun y => by
      rw [hP]; simp only []
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ => by rw [mul_pow]; ring
    simp_rw [e]
    have i1 : ∀ m : ℕ, Integrable (fun y => β ^ m / m ! * (ret G (x⁻¹ * y) ^ m * f y)) G.probHaar := fun m =>
      integrable_of_continuous G (continuous_const.mul ((hr.pow m).mul hf))
    rw [integral_finsetSum _ fun m _ => i1 m]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [integral_const_mul, integral_pow_eq_zero G hf h x (Finset.mem_range.1 hm), mul_zero]
  have hE : Continuous fun y : G.El => Real.exp (β * ret G (x⁻¹ * y)) := Real.continuous_exp.comp (continuous_const.mul hr)
  have h1 : linkStep G β f x = Real.exp (-β) * ∫ y, (Real.exp (β * ret G (x⁻¹ * y)) - P y) * f y ∂G.probHaar := by
    have e : ∀ y, (Real.exp (β * ret G (x⁻¹ * y)) - P y) * f y = Real.exp (β * ret G (x⁻¹ * y)) * f y - P y * f y := fun y => by ring
    simp_rw [e]
    have i1 : Integrable (fun y => Real.exp (β * ret G (x⁻¹ * y)) * f y) G.probHaar := integrable_of_continuous G (hE.mul hf)
    have i2 : Integrable (fun y => P y * f y) G.probHaar := integrable_of_continuous G (hPc.mul hf)
    rw [integral_sub i1 i2, h0, sub_zero, ← integral_const_mul]
    unfold linkStep
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show linkWeight G β (x⁻¹ * y) * f y = Real.exp (-β) * (Real.exp (β * ret G (x⁻¹ * y)) * f y)
    unfold linkWeight ret
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hb : ∀ y, |β * ret G (x⁻¹ * y)| ≤ β := fun y => by
    rw [abs_mul, abs_of_nonneg hβ]
    exact mul_le_of_le_one_right hβ (abs_le.2 (ret_mem G _))
  have h2 : |∫ y, (Real.exp (β * ret G (x⁻¹ * y)) - P y) * f y ∂G.probHaar| ≤ ∫ y, β ^ K / K ! * Real.exp β * |f y| ∂G.probHaar := by
    refine (abs_integral_le_integral_abs).trans (integral_mono ?_ ?_ fun y => ?_)
    · exact integrable_of_continuous G ((hE.sub hPc).mul hf).abs
    · exact integrable_of_continuous G (continuous_const.mul hf.abs)
    · show |(Real.exp (β * ret G (x⁻¹ * y)) - P y) * f y| ≤ _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (exp_rem (hb y) K) (abs_nonneg _)
  rw [h1, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [integral_const_mul] at h2
  have h3 : Real.exp (-β) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  exact (mul_le_of_le_one_left (abs_nonneg _) h3).trans h2

variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **Among many observables some combination has no moments below `K`**, and a further linear condition can be asked of it. -/
theorem exists_killed {J : Type*} [Fintype J] [DecidableEq J] (K : ℕ) (h : J → ι → G.El → ℝ) (p : J → ℝ)
    (hJ : Fintype.card ι * K ^ Fintype.card (Co G) + 1 < Fintype.card J) :
    ∃ a : J → ℝ, (∃ j, |a j| = 1) ∧ (∀ j, |a j| ≤ 1) ∧ ∑ j, a j * p j = 0 ∧
      ∀ (i : ι) (α : Co G → Fin K), ∑ j, a j * ∫ y, mon G α y * h j i y ∂G.probHaar = 0 := by
  let I := Option (ι × (Co G → Fin K))
  let M : Matrix I J ℝ := fun o j => match o with
    | none => p j
    | some q => ∫ y, mon G q.2 y * h j q.1 y ∂G.probHaar
  have hc : Fintype.card I < Fintype.card J := by
    have e : Fintype.card I = Fintype.card ι * K ^ Fintype.card (Co G) + 1 := by
      rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [e]; exact hJ
  have hker : LinearMap.ker (Matrix.mulVecLin M) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hc)
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hb' : Matrix.mulVec M b = 0 := by simpa using hb
  have hne : Nonempty J := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨j₀, hj₀⟩ := Finite.exists_max fun j => |b j|
  have hpos : 0 < |b j₀| := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hb0
    exact (abs_pos.2 hj).trans_le (hj₀ j)
  have hrow : ∀ o : I, ∑ j, b j * M o j = 0 := fun o => by
    have := congrFun hb' o
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
    rw [← this]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hdiv : ∀ c : J → ℝ, ∑ j, b j / |b j₀| * c j = (∑ j, b j * c j) / |b j₀| := fun c => by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨fun j => b j / |b j₀|, ⟨j₀, ?_⟩, fun j => ?_, ?_, fun i α => ?_⟩
  · rw [abs_div, abs_abs, div_self hpos.ne']
  · rw [abs_div, abs_abs, div_le_one hpos]; exact hj₀ j
  · rw [hdiv]; have := hrow none; simp only [M] at this; rw [this, zero_div]
  · rw [hdiv]; have := hrow (some (i, α)); simp only [M] at this; rw [this, zero_div]

/-- A mean size from a square norm. -/
theorem mean_abs_le {f : ι → G.El → ℝ} (hf : ∀ j, Continuous (f j)) {A : ℝ} (hA : sqNorm G F f ≤ A) (i : ι) :
    F.mass i * ∫ y, |f i y| ∂G.probHaar ≤ F.mass i + A := by
  have h1 : ∫ y, |f i y| ∂G.probHaar ≤ 1 + ∫ y, f i y ^ 2 ∂G.probHaar := by
    have e : (1 : ℝ) + ∫ y, f i y ^ 2 ∂G.probHaar = ∫ y, (1 + f i y ^ 2) ∂G.probHaar := by
      have i2 : Integrable (fun y => f i y ^ 2) G.probHaar := integrable_of_continuous G ((hf i).pow 2)
      rw [integral_add (integrable_const _) i2]; simp
    rw [e]
    refine integral_mono (integrable_of_continuous G (hf i).abs) (integrable_of_continuous G (continuous_const.add ((hf i).pow 2))) fun y => ?_
    show |f i y| ≤ 1 + f i y ^ 2
    nlinarith [sq_nonneg (|f i y| - 1), sq_abs (f i y), abs_nonneg (f i y)]
  have h2 : F.mass i * ∫ y, f i y ^ 2 ∂G.probHaar ≤ A :=
    (Finset.single_le_sum (f := fun j => F.mass j * ∫ y, f j y ^ 2 ∂G.probHaar)
      (fun j _ => mul_nonneg (F.mass_pos j).le (integral_nonneg fun _ => sq_nonneg _)) (Finset.mem_univ i)).trans hA
  nlinarith [mul_le_mul_of_nonneg_left h1 (F.mass_pos i).le]

/-- **One half-step on a killed combination is at most a constant times `β^K/K!`.** -/
theorem pair_small {β : ℝ} (hβ : 0 ≤ β) {K : ℕ} {J : Type*} [Fintype J] {h : J → ι → G.El → ℝ} (hh : ∀ j i, Continuous (h j i))
    {A : ℝ} (hA : 0 ≤ A) (hhA : ∀ j, sqNorm G F (h j) ≤ A) {a : J → ℝ} (ha : ∀ j, |a j| ≤ 1)
    (hkill : ∀ (i : ι) (α : Co G → Fin K), ∑ j, a j * ∫ y, mon G α y * h j i y ∂G.probHaar = 0)
    {e : ι → G.El → ℝ} (he : ∀ i, Continuous (e i)) (heA : sqNorm G F e ≤ A) :
    |∑ j, a j * pair G F e (holonomyStep G F β (h j))| ≤
      (∑ i, (F.mass i + A)) * ((∑ i, (F.mass i + A) / F.mass i) * Fintype.card J * Real.exp β / linkZ G β) * (β ^ K / K !) := by
  have hZ := linkZ_pos G hβ
  set P := F.walk.P with hPdef
  have hP0 : ∀ i l, 0 ≤ P i l := F.walk.P_nonneg
  have hP1 : ∀ i l, P i l ≤ 1 := fun i l => by
    rw [← F.walk.ward i]; exact Finset.single_le_sum (fun l _ => hP0 i l) (Finset.mem_univ l)
  set f : ι → G.El → ℝ := fun i y => ∑ j, a j * ∑ l, P i l * h j l y with hf
  have hfc : ∀ i, Continuous (f i) := fun i => continuous_finsetSum _ fun j _ => continuous_const.mul
    (continuous_finsetSum _ fun l _ => continuous_const.mul (hh j l))
  have hmom : ∀ i (α : Co G → Fin K), ∫ y, mon G α y * f i y ∂G.probHaar = 0 := fun i α => by
    have e1 : ∀ y, mon G α y * f i y = ∑ l, P i l * ∑ j, a j * (mon G α y * h j l y) := fun y => by
      rw [hf]; simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
    have i1 : ∀ l j, Integrable (fun y => a j * (mon G α y * h j l y)) G.probHaar := fun l j =>
      (integrable_of_continuous G ((continuous_mon G α).mul (hh j l))).const_mul _
    simp_rw [e1]
    rw [integral_finsetSum _ fun l _ => (integrable_finsetSum _ fun j _ => i1 l j).const_mul _]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun j _ => i1 l j]
    simp_rw [integral_const_mul]
    rw [hkill l α, mul_zero]
  set B := (∑ i, (F.mass i + A) / F.mass i) with hB
  have habs : ∀ j l, ∫ y, |h j l y| ∂G.probHaar ≤ (F.mass l + A) / F.mass l := fun j l => by
    rw [le_div_iff₀ (F.mass_pos l), mul_comm]; exact mean_abs_le G F (hh j) (hhA j) l
  have hmean : ∀ i, ∫ y, |f i y| ∂G.probHaar ≤ Fintype.card J * B := fun i => by
    have i1 : ∀ j l, Integrable (fun y => |h j l y|) G.probHaar := fun j l => integrable_of_continuous G (hh j l).abs
    calc ∫ y, |f i y| ∂G.probHaar ≤ ∫ y, ∑ j, ∑ l, |h j l y| ∂G.probHaar := by
          refine integral_mono (integrable_of_continuous G (hfc i).abs) (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => i1 j l) fun y => ?_
          show |∑ j, a j * ∑ l, P i l * h j l y| ≤ _
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          refine (mul_le_of_le_one_left (abs_nonneg _) (ha j)).trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_))
          rw [abs_mul, abs_of_nonneg (hP0 i l)]
          exact mul_le_of_le_one_left (abs_nonneg _) (hP1 i l)
      _ = ∑ j, ∑ l, ∫ y, |h j l y| ∂G.probHaar := by
          rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => i1 j l]
          exact Finset.sum_congr rfl fun j _ => integral_finsetSum _ fun l _ => i1 j l
      _ ≤ ∑ _j : J, B := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => habs j l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  set ε := β ^ K / K ! * Real.exp β * (Fintype.card J * B) / linkZ G β with hε
  have hstep : ∀ i g, |linkStep G β (f i) g / linkZ G β| ≤ ε := fun i g => by
    rw [abs_div, abs_of_pos hZ]
    refine div_le_div_of_nonneg_right ((linkStep_small G hβ (hfc i) (hmom i) g).trans ?_) hZ.le
    exact mul_le_mul_of_nonneg_left (hmean i) (by positivity)
  have hsum : ∑ j, a j * pair G F e (holonomyStep G F β (h j)) =
      ∑ i, F.mass i * ∫ g, e i g * (linkStep G β (f i) g / linkZ G β) ∂G.probHaar := by
    have hlin : ∀ i g, linkStep G β (f i) g / linkZ G β = ∑ j, a j * holonomyStep G F β (h j) i g := fun i g => by
      have hc : ∀ j, Continuous fun y => ∑ l, P i l * h j l y := fun j => continuous_finsetSum _ fun l _ => continuous_const.mul (hh j l)
      rw [show f i = fun y => ∑ j, a j * ∑ l, P i l * h j l y from rfl,
        linkStep_sum G β Finset.univ (fun j y => a j * ∑ l, P i l * h j l y) (fun j => continuous_const.mul (hc j)), Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [linkStep_const_mul, mul_div_assoc]; rfl
    unfold pair
    simp_rw [hlin, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have i1 : ∀ j, Integrable (fun g => e i g * (a j * holonomyStep G F β (h j) i g)) G.probHaar := fun j =>
      integrable_of_continuous G ((he i).mul (continuous_const.mul (continuous_holonomyStep G F β (hh j) i)))
    rw [integral_finsetSum _ fun j _ => i1 j, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (fun g => e i g * (a j * holonomyStep G F β (h j) i g)) = fun g => a j * (e i g * holonomyStep G F β (h j) i g) from
      funext fun g => by ring, integral_const_mul]; ring
  rw [hsum]
  have hε0 : 0 ≤ ε := by
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => div_nonneg (add_nonneg (F.mass_pos i).le hA) (F.mass_pos i).le
    positivity
  calc |∑ i, F.mass i * ∫ g, e i g * (linkStep G β (f i) g / linkZ G β) ∂G.probHaar|
      ≤ ∑ i, (F.mass i + A) * ε := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul, abs_of_pos (F.mass_pos i)]
        have h1 : |∫ g, e i g * (linkStep G β (f i) g / linkZ G β) ∂G.probHaar| ≤ ε * ∫ g, |e i g| ∂G.probHaar := by
          rw [← integral_const_mul]
          refine (abs_integral_le_integral_abs).trans (integral_mono ?_ (integrable_of_continuous G (continuous_const.mul (he i).abs)) fun g => ?_)
          · exact integrable_of_continuous G ((he i).mul ((continuous_linkStep G β (hfc i)).div_const _)).abs
          · show |e i g * (linkStep G β (f i) g / linkZ G β)| ≤ ε * |e i g|
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hstep i g) (abs_nonneg _)
        have h2 := mean_abs_le G F he heA i
        calc F.mass i * |∫ g, e i g * (linkStep G β (f i) g / linkZ G β) ∂G.probHaar| ≤ F.mass i * (ε * ∫ g, |e i g| ∂G.probHaar) :=
              mul_le_mul_of_nonneg_left h1 (F.mass_pos i).le
          _ = ε * (F.mass i * ∫ g, |e i g| ∂G.probHaar) := by ring
          _ ≤ ε * (F.mass i + A) := mul_le_mul_of_nonneg_left h2 hε0
          _ = _ := mul_comm _ _
    _ = _ := by rw [← Finset.sum_mul, hε]; ring

end RH.FixedNetwork
