import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.MayerOp
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# The traces of the powers of Mayer's operator as sums over words

* `Tr_wordOp`: the operator of a word `l` has trace `μ^{−2s}/(1 − (−1)^{|l|} μ^{−2})`, `μ = den l x` at the fixed point `x` of
  the word.
* `hasSum_Tr_pow`: `Tr (mayerOp s ^ n)` is the sum of these over the words of length `n ≥ 1`, for `Re s > ½`.

On the proof path: a word of length `n` is a closed orbit of the Gauss map with a base point; this is the trace of the
transfer operator read on the closed orbits.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.ClassicalLimit

open scoped BigOperators Topology Real
open Filter Metric Set RH.BilliardBound

/-- The weight of a closed orbit of `n` steps and multiplier `μ`: `μ^{−2s}/(1 − (−1)ⁿ μ^{−2})`. -/
def wt (s : ℂ) (n : ℕ) (μ : ℝ) : ℂ := (μ : ℂ) ^ (-(2 * s)) / (1 - (-1) ^ n / (μ : ℂ) ^ 2)

theorem rowBound_wordOp {s : ℂ} (hs : 0 < s.re) {l : List ℕ} (hl : l ≠ []) :
    ∃ R, RowBound (entry (wordOp s l)) R := by
  induction l with
  | nil => exact absurd rfl hl
  | cons m l ih =>
    rcases eq_or_ne l [] with rfl | hl'
    · exact ⟨_, by simpa [wordOp] using rowBound_branch hs m⟩
    · obtain ⟨R, hR⟩ := ih hl'
      have h1 := (rowBound_branch hs m).mul hR
      have e : entry (wordOp s (m :: l)) = fun i k => ∑' j, entry (branch s m) i j * entry (wordOp s l) j k := by
        funext i k
        rw [← entry_mul]; simp [wordOp]
      rw [← e] at h1
      exact ⟨_, h1⟩

/-- **The trace of the operator of a word**, at its fixed point. -/
theorem Tr_wordOp {s : ℂ} (hs : 0 < s.re) {l : List ℕ} (hl : l ≠ []) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hfx : psiR l x = x) :
    Tr (wordOp s l) = wt s l.length (den l x) := by
  obtain ⟨R, hR⟩ := rowBound_wordOp hs hl
  have hfc : psi l x = x := by rw [psi_ofReal, hfx]
  have hx1 : ‖tz (x : ℂ)‖ < 1 := by
    rw [norm_tz, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [hx.2])]
    linarith [hx.1]
  have hder : HasDerivAt (gtau l) ((-1) ^ l.length / (den l x : ℂ) ^ 2) (tz (x : ℂ)) := by
    have h1 := hasDerivAt_psi l hx.1.le
    have h2 : HasDerivAt zt (3 / 2) (tz (x : ℂ)) := by
      unfold zt
      simpa using ((hasDerivAt_id (tz (x : ℂ))).const_mul (3 / 2 : ℂ)).const_add 1
    rw [← zt_tz (x : ℂ)] at h1
    have h3 := ((HasDerivAt.comp (tz (x : ℂ)) h1 h2).sub_const 1).const_mul (2 / 3 : ℂ)
    convert! h3 using 1
    ring
  have hden := den_gt_one hl hx.1
  have hne : deriv (gtau l) (tz (x : ℂ)) ≠ 1 := by
    rw [hder.deriv]
    intro h
    have h4 := congrArg norm h
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)] at h4
    have : (1 : ℝ) < den l x ^ 2 := one_lt_pow₀ hden two_ne_zero
    rw [div_eq_one_iff_eq (by positivity)] at h4
    linarith
  have h := tendsto_diag (T := wordOp s l) (φ := gphi s l) (τ := gtau l) (r := 4 / 3) (q := 2 / 3) (t₀ := tz x)
    (by norm_num) (differentiableOn_gphi s l) (differentiableOn_gtau l) (by norm_num) (fun t ht => norm_gtau_le hl ht)
    (fun k t ht => ?_) (by rw [gtau, zt_tz, hfc]) hx1 (fun t ht h5 => ?_) hne
  · rw [Tr_eq_of_tendsto hR h, hder.deriv, gphi, zt_tz, phi_ofReal s l hx.1.le, wt]
  · have hz : zt t ∈ disc := by
      simp only [disc, mem_closedBall, dist_eq_norm]
      have : ‖tz (zt t)‖ ≤ 1 := by rwa [tz_zt]
      rw [norm_tz] at this; linarith
    have h6 := acts_wordOp hs l (e k) (zt t) hz
    have ht' : ‖tz (zt t)‖ ≤ 1 := norm_tz_le hz
    have ht'' := norm_tz_le (psi_mem_disc (l := l) hz)
    rw [fn_eq_pt _ ht', fn_eq_pt _ ht'', pt_e] at h6
    rw [gphi, gtau, ← h6]
    simp only [pt_apply, tz_zt]
  · have hz : -(1 / 2) ≤ (zt t).re := by linarith [zt_re ht]
    have h6 : psi l (zt t) = zt t := by
      rw [← zt_tz (psi l (zt t))]
      exact congrArg zt h5
    rw [← tz_zt t, fixed_unique hl hx.1 hfc hz h6]

/-! ## Sums of operators -/

/-- Traces of a sum of operators whose columns are dominated by a product `b x · c i`. -/
theorem hasSum_Tr {ι : Type*} {F : ι → W →L[ℂ] W} {S : W →L[ℂ] W} (hF : HasSum F S) {b : ι → ℝ} {c : ℕ → ℝ}
    (hb : Summable b) (hc : Summable c) (hb0 : ∀ x, 0 ≤ b x) (hc0 : ∀ i, 0 ≤ c i)
    (h : ∀ x i, ‖F x (e i)‖ ≤ b x * c i) : HasSum (fun x => Tr (F x)) (Tr S) := by
  have h1 : Summable (Function.uncurry fun x i => entry (F x) i i) := by
    refine Summable.of_norm_bounded (hb.mul_of_nonneg hc hb0 hc0) fun p => ?_
    exact (lp.norm_apply_le_norm (by simp) (F p.1 (e p.2)) p.2).trans (h p.1 p.2)
  have h2 : ∀ i, ∑' x, entry (F x) i i = entry S i i := fun i =>
    (((ev i).comp (ContinuousLinearMap.apply ℂ W (e i))).hasSum hF).tsum_eq
  have h3 : Summable fun x => Tr (F x) := h1.prod
  rw [h3.hasSum_iff]
  show ∑' x, ∑' i, entry (F x) i i = ∑' i, entry S i i
  rw [Summable.tsum_comm (f := fun i x => entry (F x) i i) h1.prod_symm]
  exact tsum_congr h2

theorem summable_prod_words {f : ℕ → ℝ} (hf : Summable f) (h0 : ∀ m, 0 ≤ f m) (n : ℕ) :
    Summable fun w : Fin n → ℕ => ∏ i, f (w i) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℕ).summable_iff]
    have := hf.mul_of_nonneg ih h0 fun w => Finset.prod_nonneg fun i _ => h0 (w i)
    refine this.congr fun p => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

theorem norm_wordOp_le (s : ℂ) (l : List ℕ) : ‖wordOp s l‖ ≤ (l.map fun m => 28 * brC s m).prod := by
  induction l with
  | nil => simpa [wordOp] using! ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := W)
  | cons m l ih =>
    simp only [wordOp, List.map_cons, List.prod_cons] at ih ⊢
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_branch_le s m) ih (norm_nonneg _)
      (mul_nonneg (by norm_num) (brC_nonneg s m)))

theorem norm_branch_e_le {s : ℂ} (hs : 0 < s.re) (m k : ℕ) : ‖branch s m (e k)‖ ≤ 28 * brC s m * (5 / 6) ^ k := by
  rw [branch, dif_pos hs, ofCol_e, norm_W]
  have h1 : ∑' i, ‖brCol hs m k i‖ ≤ brC s m * (5 / 6) ^ k * 28 := by
    rw [← (hasSum_geo.mul_left (brC s m * (5 / 6) ^ k)).tsum_eq]
    exact (summable_arr hs m k).tsum_le_tsum (fun i => norm_arr_le hs m i k) (hasSum_geo.summable.mul_left _)
  linarith

theorem norm_wordOp_e_le {s : ℂ} (hs : 0 < s.re) {l : List ℕ} (hl : l ≠ []) (k : ℕ) :
    ‖wordOp s l (e k)‖ ≤ (l.map fun m => 28 * brC s m).prod * (5 / 6) ^ k := by
  induction l with
  | nil => exact absurd rfl hl
  | cons m l ih =>
    have h0 : 0 ≤ 28 * brC s m := mul_nonneg (by norm_num) (brC_nonneg s m)
    rcases eq_or_ne l [] with rfl | hl'
    · simpa [wordOp] using norm_branch_e_le hs m k
    · have h1 : wordOp s (m :: l) (e k) = branch s m (wordOp s l (e k)) := by simp [wordOp]
      rw [h1, List.map_cons, List.prod_cons, mul_assoc]
      exact ((branch s m).le_opNorm _).trans (mul_le_mul (norm_branch_le s m) (ih hl') (norm_nonneg _) h0)

theorem prod_ofFn_map {n : ℕ} (f : ℕ → ℝ) (w : Fin n → ℕ) : ((List.ofFn w).map f).prod = ∏ i, f (w i) := by
  rw [List.map_ofFn, List.prod_ofFn]; rfl

theorem summable_words {s : ℂ} (hs : 1 / 2 < s.re) (n : ℕ) :
    Summable fun w : Fin n → ℕ => ((List.ofFn w).map fun m => 28 * brC s m).prod := by
  simp_rw [prod_ofFn_map]
  exact summable_prod_words ((summable_brC hs).mul_left 28) (fun m => mul_nonneg (by norm_num) (brC_nonneg s m)) n

theorem hasSum_mul_ring {R ι κ : Type*} [NormedRing R] [CompleteSpace R] {f : ι → R} {g : κ → R} {a b : R}
    (hf : HasSum f a) (hg : HasSum g b) (hf' : Summable fun x => ‖f x‖) (hg' : Summable fun x => ‖g x‖) :
    HasSum (fun p : ι × κ => f p.1 * g p.2) (a * b) :=
  hf.mul hg (summable_mul_of_summable_norm hf' hg')

/-- **The powers of Mayer's operator are sums over words.** -/
theorem hasSum_pow {s : ℂ} (hs : 1 / 2 < s.re) (n : ℕ) :
    HasSum (fun w : Fin n → ℕ => wordOp s (List.ofFn w)) (mayerOp s ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    have : (fun w : Fin 0 → ℕ => wordOp s (List.ofFn w)) = fun _ => 1 := by funext w; simp [wordOp]
    rw [this]
    exact hasSum_unique (fun _ : Fin 0 → ℕ => (1 : W →L[ℂ] W))
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℕ).hasSum_iff, pow_succ']
    have hn : Summable fun w : Fin n → ℕ => ‖wordOp s (List.ofFn w)‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => norm_wordOp_le s _) (summable_words hs n)
    have h1 := hasSum_mul_ring (hasSum_branch hs) ih (summable_norm_branch hs) hn
    refine h1.congr_fun fun p => ?_
    simp [Fin.consEquiv, List.ofFn_succ, wordOp]

/-- **The trace of the `n`-th power is the sum of the traces of the words of length `n ≥ 1`.** -/
theorem hasSum_Tr_pow {s : ℂ} (hs : 1 / 2 < s.re) {n : ℕ} (hn : n ≠ 0) :
    HasSum (fun w : Fin n → ℕ => Tr (wordOp s (List.ofFn w))) (Tr (mayerOp s ^ n)) := by
  refine hasSum_Tr (hasSum_pow hs n) (summable_words hs n) hasSum_geo'.summable (fun w => ?_) (fun i => by positivity)
    fun w i => norm_wordOp_e_le (by linarith) ?_ i
  · exact (norm_nonneg _).trans (norm_wordOp_le s _)
  · intro h
    have := congrArg List.length h
    simp at this
    exact hn this

end RH.GravityLaw.ClassicalLimit
