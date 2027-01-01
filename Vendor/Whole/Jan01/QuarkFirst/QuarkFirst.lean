import Vendor.Whole.Jan01.QuarkFirst.Scalar
import Vendor.Whole.Jan01.QuarkFirst.ClassTrace
import Vendor.Whole.Jan01.FixedNetwork.Truncate
import Vendor.Whole.Dec27.ColourOrbits.ColourKernel
import Vendor.Whole.Dec23.TransferOperator.KernelTrace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# The colours of one `SU(3)` link under Wilson's weight

* `L_walk`, `L_weight`: the average of the colour `(p, q)` under Wilson's weight is a positive sum over the steps of the walk of `Walk.lean`, so it lies between `0` and the
  quark's, for every colour but the empty one and every `β ≥ 0`. `L_quark`: the quark's is `RH.ColourOrbits.quarkLink 3 β`.
* **`zero_of_L`**: a class function with no colour is zero. The averages against all colours give those against all polynomials in `tr g` and its conjugate (`Steps.lean`);
  those are dense in the functions of the trace (Stone and Weierstrass), and a class function is one (`ClassTrace.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

noncomputable section

namespace RH.QuarkFirst

open MeasureTheory StatementsV3 RH.TransferOperator RH.PrimeOrbits RH.ColourOrbits Filter Topology Finset
open scoped ComplexConjugate Matrix Nat

/-! ## The averages under the weight -/

theorem Cl.mul {c d : Su → ℂ} (hc : Cl c) (hd : Cl d) : Cl fun g => c g * d g := ⟨hc.cont.mul hd.cont, fun h g => by rw [hc.cls, hd.cls]⟩

theorem cl_tr3 : Cl tr3 := ⟨((continuous_en 0 0).add (continuous_en 1 1)).add (continuous_en 2 2), fun h g => by
  have e : ∀ g : Su, tr3 g = Matrix.trace (g : Matrix (Fin 3) (Fin 3) ℂ) := fun g => by rw [Matrix.trace_fin_three]; rfl
  rw [e, e]; exact trace_conj_SUN h g⟩

theorem qt_eq' (g : Su) : ((qt 3 g : ℝ) : ℂ) = (tr3 g + conj (tr3 g)) / 2 := by
  have e : tr3 g = Matrix.trace (g : Matrix (Fin 3) (Fin 3) ℂ) := by rw [Matrix.trace_fin_three]; rfl
  rw [Complex.add_conj, e]; push_cast; rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)]; rfl

/-- `1 + Re tr g / 3`. -/
def xx (g : Su) : ℝ := 1 + qt 3 g / 3

theorem continuous_xx : Continuous xx := continuous_const.add ((qt 3).continuous.div_const _)

theorem xx_mem (g : Su) : |xx g| ≤ 2 := by
  have h := abs_le.1 (abs_qt_le g)
  push_cast at h
  unfold xx
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

theorem cl_real {f : Su → ℝ} (hf : Continuous f) (hc : ∀ h g, f (h * g * h⁻¹) = f g) : Cl fun g => (f g : ℂ) := ⟨Complex.continuous_ofReal.comp hf, fun h g => by rw [hc]⟩

theorem cl_xx (m : ℕ) : Cl fun g => ((xx g ^ m : ℝ) : ℂ) := cl_real (continuous_xx.pow m) fun h g => by unfold xx; rw [qt_conj]

theorem L_add {c d : Su → ℂ} (hc : Cl c) (hd : Cl d) (p q : ℕ) : L (fun g => c g + d g) p q = L c p q + L d p q := by
  unfold L
  rw [← int_add (cont_L hc p q) (cont_L hd p q)]
  exact integral_congr_ae (Eventually.of_forall fun g => by show (c g + d g) * _ = _; ring)

theorem L_smul (z : ℂ) (c : Su → ℂ) (p q : ℕ) : L (fun g => z * c g) p q = z * L c p q := by
  unfold L
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun g => by show z * c g * _ = _; ring)

/-- The colour `(p, q)` has Haar mean zero, unless it is empty. -/
theorem L_one (p q : ℕ) : L (fun _ => 1) p q = if p = 0 ∧ q = 0 then 1 else 0 := by
  unfold L
  simp only [one_mul]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp [Fn, Fm]
  · have hn : p + q ≠ 0 := by omega
    have hn' : ((p + q : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hn
    set s : ℂ := Complex.exp ((Real.pi / (p + q : ℕ) : ℝ) * Complex.I) with hs
    have h1 : s * conj s = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hs, Complex.norm_exp_ofReal_mul_I]; simp
    have h2 : s ^ (p + q) = -1 := by
      rw [hs, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
      congr 1
      push_cast
      have : ((p : ℂ) + q) ≠ 0 := by exact_mod_cast hn
      field_simp
    have h3 : ∀ g, Fn p q (dt s h1 * g) = s ^ (p + q) * Fn p q g := fun g => by
      have e0 : ∀ i j, en (dt s h1 * g) i j = ![s, 1, conj s] i * en g i j := fun i j => by
        show (Matrix.diagonal ![s, 1, conj s] * (g : Matrix (Fin 3) (Fin 3) ℂ)) i j = _
        rw [Matrix.diagonal_mul]; rfl
      rw [Fn_eq, Fn_eq, e0, e0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val, map_mul, Complex.conj_conj, mul_pow, pow_add]; ring
    have h4 := integral_mul_left_eq_self (μ := sunHaar 3) (fun g => Fn p q g) (dt s h1)
    simp only [h3, h2] at h4
    rw [integral_const_mul] at h4
    have h5 : (2 : ℂ) * ∫ g, Fn p q g ∂sunHaar 3 = 0 := by linear_combination -h4
    exact (mul_eq_zero.1 h5).resolve_left (by norm_num)

/-- **The averages of the powers are the walk.** -/
theorem L_walk (m p q : ℕ) : L (fun g => ((xx g ^ m : ℝ) : ℂ)) p q = (walk m p q : ℂ) := by
  induction m generalizing p q with
  | zero =>
    have := L_one p q
    simp only [pow_zero, Complex.ofReal_one]
    rw [this]; show _ = (((if p = 0 ∧ q = 0 then (1 : ℝ) else 0) : ℝ) : ℂ)
    split_ifs <;> simp
  | succ m ih =>
    have hm := cl_xx m
    have h1 := cl_tr3.mul hm
    have h2 := cl_tr3.conj.mul hm
    have e : (fun g => ((xx g ^ (m + 1) : ℝ) : ℂ)) = fun g => ((xx g ^ m : ℝ) : ℂ) + (1 / 6 : ℂ) * (tr3 g * ((xx g ^ m : ℝ) : ℂ) + conj (tr3 g) * ((xx g ^ m : ℝ) : ℂ)) := by
      funext g
      have hq := qt_eq' g
      have hx : (xx g : ℂ) = 1 + (tr3 g + conj (tr3 g)) / 6 := by unfold xx; push_cast; rw [hq]; ring
      rw [pow_succ]; push_cast; rw [hx]; ring
    have h12 : Cl fun g => tr3 g * ((xx g ^ m : ℝ) : ℂ) + conj (tr3 g) * ((xx g ^ m : ℝ) : ℂ) := ⟨h1.cont.add h2.cont, fun h g => congrArg₂ (· + ·) (h1.cls h g) (h2.cls h g)⟩
    have h6 : Cl fun g => (1 / 6 : ℂ) * (tr3 g * ((xx g ^ m : ℝ) : ℂ) + conj (tr3 g) * ((xx g ^ m : ℝ) : ℂ)) := ⟨continuous_const.mul h12.cont, fun h g =>
      congrArg (fun z => (1 / 6 : ℂ) * z) (h12.cls h g)⟩
    rw [e, L_add hm h6, L_smul, L_add h1 h2, trace_step hm, trace_conj_step hm]
    simp only [ih]
    show _ = ((st (walk m) p q : ℝ) : ℂ)
    unfold st up dn
    push_cast; ring

theorem norm_Fn_le (p q : ℕ) (g : Su) : ‖Fn p q g‖ ≤ 1 := by
  have h : ∀ i j, ‖en g i j‖ ≤ 1 := fun i j => entry_norm_bound_of_unitary (Matrix.mem_specialUnitaryGroup_iff.1 g.2).1 i j
  rw [Fn_eq, norm_mul, norm_pow, norm_pow, RCLike.norm_conj]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (h 0 0)) (by positivity) (pow_le_one₀ (norm_nonneg _) (h 2 2))

/-- **The average of a colour under the weight**, as a limit of positive sums over the walk. -/
theorem L_exp (β : ℝ) (hβ : 0 ≤ β) (p q : ℕ) :
    Tendsto (fun K : ℕ => ((∑ m ∈ range K, β ^ m / m ! * walk m p q : ℝ) : ℂ)) atTop (𝓝 (L (fun g => ((Real.exp (β * xx g) : ℝ) : ℂ)) p q)) := by
  have hc : Continuous fun g => ((Real.exp (β * xx g) : ℝ) : ℂ) := Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_xx))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun K : ℕ => (β * 2) ^ K / K ! * Real.exp (β * 2)) atTop (𝓝 0) := by
    have := (FloorSemiring.tendsto_pow_div_factorial_atTop (β * 2)).mul_const (Real.exp (β * 2)); simpa using this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun K => ?_) hlim
  have e : ((∑ m ∈ range K, β ^ m / m ! * walk m p q : ℝ) : ℂ) = ∫ g, ((∑ m ∈ range K, (β * xx g) ^ m / m ! : ℝ) : ℂ) * Fn p q g ∂sunHaar 3 := by
    have i1 : ∀ m : ℕ, Integrable (fun g => ((β ^ m / m ! : ℝ) : ℂ) * (((xx g ^ m : ℝ) : ℂ) * Fn p q g)) (sunHaar 3) := fun m => (ic (cont_L (cl_xx m) p q)).const_mul _
    have e1 : ∀ g, ((∑ m ∈ range K, (β * xx g) ^ m / m ! : ℝ) : ℂ) * Fn p q g = ∑ m ∈ range K, ((β ^ m / m ! : ℝ) : ℂ) * (((xx g ^ m : ℝ) : ℂ) * Fn p q g) := fun g => by
      push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ => by rw [mul_pow]; ring
    simp_rw [e1]
    rw [integral_finsetSum _ fun m _ => i1 m]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : ∫ g, ((xx g ^ m : ℝ) : ℂ) * Fn p q g ∂sunHaar 3 = (walk m p q : ℂ) := L_walk m p q
    rw [integral_const_mul, h1, Complex.ofReal_mul]
  have c1 : Continuous fun g => ((∑ m ∈ range K, (β * xx g) ^ m / m ! : ℝ) : ℂ) * Fn p q g :=
    (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun m _ => ((continuous_const.mul continuous_xx).pow m).div_const _)).mul (continuous_Fn p q)
  have c2 : Continuous fun g => ((Real.exp (β * xx g) : ℝ) : ℂ) * Fn p q g := hc.mul (continuous_Fn p q)
  rw [e]
  unfold L
  rw [← int_sub c1 c2]
  refine (norm_integral_le_of_norm_le_const (C := (β * 2) ^ K / K ! * Real.exp (β * 2)) (Eventually.of_forall fun g => ?_)).trans (by simp)
  rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have h1 : |β * xx g| ≤ β * 2 := by rw [abs_mul, abs_of_nonneg hβ]; exact mul_le_mul_of_nonneg_left (xx_mem g) hβ
  exact (mul_le_of_le_one_right (abs_nonneg _) (norm_Fn_le p q g)).trans (RH.FixedNetwork.exp_rem h1 K)

/-- The weight of one link, as a class function. -/
def wc (β : ℝ) (g : Su) : ℂ := (wt 3 β g : ℂ)

theorem cl_wc (β : ℝ) : Cl (wc β) := cl_real (wt 3 β).continuous fun h g => wt_conj h g

theorem wc_eq (β : ℝ) : wc β = fun g => ((Real.exp (-β) / Zq 3 β : ℝ) : ℂ) * ((Real.exp (β * xx g) : ℝ) : ℂ) := by
  funext g
  show ((ew 3 β g / Zq 3 β : ℝ) : ℂ) = _
  rw [← Complex.ofReal_mul]
  congr 1
  have : ew 3 β g = Real.exp (-β) * Real.exp (β * xx g) := by
    show Real.exp (β / (3 : ℕ) * qt 3 g) = _
    rw [← Real.exp_add]; congr 1; unfold xx; push_cast; ring
  rw [this]; ring

/-- **The average of each colour is a number between `0` and the quark's.** -/
theorem L_weight (β : ℝ) (hβ : 0 ≤ β) : ∃ a : ℕ → ℕ → ℝ, (∀ p q, L (wc β) p q = a p q) ∧ (∀ p q, 0 ≤ a p q) ∧ ∀ p q, ¬ (p = 0 ∧ q = 0) → a p q ≤ a 1 0 := by
  set k := Real.exp (-β) / Zq 3 β with hk
  have hk0 : 0 ≤ k := div_nonneg (Real.exp_pos _).le (Zq_pos 3 β).le
  have hL : ∀ p q, L (wc β) p q = k * L (fun g => ((Real.exp (β * xx g) : ℝ) : ℂ)) p q := fun p q => by rw [wc_eq, L_smul]
  have hre : ∀ p q, Tendsto (fun K : ℕ => ∑ m ∈ range K, β ^ m / m ! * walk m p q) atTop (𝓝 (L (fun g => ((Real.exp (β * xx g) : ℝ) : ℂ)) p q).re) := fun p q => by
    have := (Complex.continuous_re.tendsto _).comp (L_exp β hβ p q)
    simpa only [Function.comp_def, Complex.ofReal_re] using this
  have him : ∀ p q, (L (fun g => ((Real.exp (β * xx g) : ℝ) : ℂ)) p q).im = 0 := fun p q => by
    have := (Complex.continuous_im.tendsto _).comp (L_exp β hβ p q)
    simp only [Function.comp_def, Complex.ofReal_im] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  have hw : ∀ m : ℕ, 0 ≤ β ^ m / m ! := fun m => div_nonneg (pow_nonneg hβ m) (Nat.cast_nonneg _)
  refine ⟨fun p q => k * (L (fun g => ((Real.exp (β * xx g) : ℝ) : ℂ)) p q).re, fun p q => ?_, fun p q => ?_, fun p q h => ?_⟩
  · rw [hL, Complex.ofReal_mul]; congr 1
    exact Complex.ext (Complex.ofReal_re _).symm ((him p q).trans (Complex.ofReal_im _).symm)
  · exact mul_nonneg hk0 (ge_of_tendsto' (hre p q) fun K => Finset.sum_nonneg fun m _ => mul_nonneg (hw m) (walk_nonneg m p q))
  · exact mul_le_mul_of_nonneg_left (le_of_tendsto_of_tendsto' (hre p q) (hre 1 0) fun K =>
      Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (walk_le_quark m h) (hw m)) hk0

/-- The quark's average is `quarkLink`. -/
theorem L_quark (β : ℝ) : (L (wc β) 1 0).re = quarkLink 3 β := by
  have h := trace_step (cl_wc β) 0 0
  have e1 : w1 0 0 = 3 := by unfold w1; norm_num
  have e2 : w2 0 0 = 0 := by unfold w2; norm_num
  have e3 : w3 0 0 = 0 := by unfold w3; norm_num
  rw [e1, e2, e3] at h
  have h2 : L (fun g => tr3 g * wc β g) 0 0 = ∫ g, tr3 g * wc β g ∂sunHaar 3 := by
    unfold L; exact integral_congr_ae (Eventually.of_forall fun g => by show _ * Fn 0 0 g = _; simp [Fn, Fm])
  have h3 : (∫ g, tr3 g * wc β g ∂sunHaar 3).re = ∫ g, wt 3 β g * qt 3 g ∂sunHaar 3 := by
    have hi := ic (cl_tr3.mul (cl_wc β)).cont
    have := Complex.reCLM.integral_comp_comm hi
    rw [← Complex.reCLM_apply, ← this]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    show (tr3 g * ((wt 3 β g : ℝ) : ℂ)).re = wt 3 β g * qt 3 g
    have e : tr3 g = Matrix.trace (g : Matrix (Fin 3) (Fin 3) ℂ) := by rw [Matrix.trace_fin_three]; rfl
    rw [Complex.re_mul_ofReal, e, mul_comm]; rfl
  have h4 := congrArg Complex.re h
  rw [h2, h3] at h4
  unfold quarkLink
  rw [h4]; simp

/-! ## A class function with no colour is zero -/

/-- A class function is a function of the trace. -/
theorem class_factor {c : Su → ℂ} (hc : Cl c) : ∃ ψ : C(Set.range tr3, ℂ), ∀ g, c g = ψ ⟨tr3 g, Set.mem_range_self g⟩ := by
  let F : C(Su, Set.range tr3) := ⟨fun g => ⟨tr3 g, Set.mem_range_self g⟩, Continuous.subtype_mk cl_tr3.cont _⟩
  let c' : C(Su, ℂ) := ⟨c, hc.cont⟩
  have hs : Function.Surjective F := fun ⟨_, g, hg⟩ => ⟨g, Subtype.ext hg⟩
  have hq : Topology.IsQuotientMap F := F.continuous.isClosedMap.isQuotientMap F.continuous hs
  have hfac : Function.FactorsThrough c' F := fun g h hgh => by
    obtain ⟨u, rfl⟩ := conj_of_trace (congrArg Subtype.val hgh)
    exact (hc.cls u g).symm
  exact ⟨hq.lift c' hfac, fun g => (DFunLike.congr_fun (hq.lift_comp c' hfac) g).symm⟩

instance : CompactSpace (Set.range tr3) := isCompact_iff_compactSpace.1 (isCompact_range cl_tr3.cont)

/-- A function of the trace, back on the group. -/
def pl (η : C(Set.range tr3, ℂ)) (g : Su) : ℂ := η ⟨tr3 g, Set.mem_range_self g⟩

theorem cl_pl (η : C(Set.range tr3, ℂ)) : Cl (pl η) := ⟨η.continuous.comp (Continuous.subtype_mk cl_tr3.cont _), fun h g => by
  unfold pl; congr 1; exact Subtype.ext (cl_tr3.cls h g)⟩

/-- **Without colours, a class function is orthogonal to every function of the trace.** -/
theorem no_colour (η : C(Set.range tr3, ℂ)) : ∀ c : Su → ℂ, Cl c → (∀ p q, L c p q = 0) → ∀ p q, L (fun g => pl η g * c g) p q = 0 := by
  induction η using ContinuousMap.induction_on_of_compact with
  | const r => intro c _ h p q; exact (L_smul r c p q).trans (by rw [h, mul_zero])
  | id => intro c hc h p q; refine (trace_step hc p q).trans ?_; rw [h, h, h]; simp
  | star_id => intro c hc h p q; refine (trace_conj_step hc p q).trans ?_; rw [h, h, h]; simp
  | add f g hf hg =>
    intro c hc h p q
    have e : (fun x => pl (f + g) x * c x) = fun x => pl f x * c x + pl g x * c x := funext fun x => add_mul _ _ _
    rw [e, L_add ((cl_pl f).mul hc) ((cl_pl g).mul hc), hf c hc h, hg c hc h, add_zero]
  | mul f g hf hg =>
    intro c hc h p q
    have e : (fun x => pl (f * g) x * c x) = fun x => pl f x * (pl g x * c x) := funext fun x => mul_assoc _ _ _
    rw [e]; exact hf _ ((cl_pl g).mul hc) (hg c hc h) p q
  | frequently f hf =>
    intro c hc h p q
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (cont_L hc p q).continuousOn
    have hB' : ∀ x, ‖c x * Fn p q x‖ ≤ max B 0 := fun x => (hB x (Set.mem_univ x)).trans (le_max_left _ _)
    have key : ∀ ε > 0, ‖L (fun x => pl f x * c x) p q‖ ≤ ε * max B 0 := fun ε hε => by
      obtain ⟨g, hg, hgf⟩ := (hf.and_eventually (Metric.ball_mem_nhds f hε)).exists
      have h0 := hg c hc h p q
      have c1 := cont_L ((cl_pl f).mul hc) p q
      have c2 := cont_L ((cl_pl g).mul hc) p q
      have e : L (fun x => pl f x * c x) p q = ∫ x, (pl f x * c x * Fn p q x - pl g x * c x * Fn p q x) ∂sunHaar 3 := by
        rw [int_sub c1 c2]; exact (sub_eq_self.2 h0).symm
      rw [e]
      refine (norm_integral_le_of_norm_le_const (C := ε * max B 0) (Eventually.of_forall fun x => ?_)).trans (by simp)
      rw [show pl f x * c x * Fn p q x - pl g x * c x * Fn p q x = (pl f x - pl g x) * (c x * Fn p q x) by ring, norm_mul]
      refine mul_le_mul ?_ (hB' x) (norm_nonneg _) hε.le
      have h1 : dist (f ⟨tr3 x, Set.mem_range_self x⟩) (g ⟨tr3 x, Set.mem_range_self x⟩) ≤ dist f g := ContinuousMap.dist_apply_le_dist _
      rw [dist_eq_norm] at h1
      exact h1.trans (by rw [dist_comm]; exact (Metric.mem_ball.1 hgf).le)
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    have hM : 0 ≤ max B 0 := le_max_right _ _
    have h1 := key (ε / (max B 0 + 1)) (by positivity)
    have h2 : ε / (max B 0 + 1) * max B 0 ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith

/-- **A class function with no colour is zero.** -/
theorem zero_of_L {c : Su → ℂ} (hc : Cl c) (h : ∀ p q, L c p q = 0) (g : Su) : c g = 0 := by
  obtain ⟨ψ, hψ⟩ := class_factor hc.conj
  have h1 := no_colour ψ c hc h 0 0
  have h2 : ∫ x, ‖c x‖ ^ 2 ∂sunHaar 3 = 0 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, Complex.ofReal_zero, ← h1]
    unfold L
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show ((‖c x‖ ^ 2 : ℝ) : ℂ) = pl ψ x * c x * Fn 0 0 x
    have : pl ψ x = conj (c x) := (hψ x).symm
    rw [this, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]; simp [Fn, Fm]
  have hcn : Continuous fun x => ‖c x‖ ^ 2 := hc.cont.norm.pow 2
  by_contra hne
  have h3 := hcn.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := sunHaar 3) (HasCompactSupport.of_compactSpace _) (fun x => sq_nonneg _) (x := g) (by
    have := norm_pos_iff.2 hne; positivity)
  exact h3.ne' h2

end RH.QuarkFirst
