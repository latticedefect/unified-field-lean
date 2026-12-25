import Vendor.Whole.Dec25.YmChainJoins.TwistTrace
import Vendor.Whole.Dec24.CentreFlux.CentreSectors

/-!
# The twisted trace against many charged functions, and the defect from the neutral weight

`K` is a continuous symmetric kernel with a positive operator on a compact probability space.

* **`twAt_le_of_charges`**: `TwistTrace.tw_le_of_charge` for a finite family `f_p` of functions, any symmetry `g` of the kernel in
  place of an involution, and the error kept: if `K(x, y) ≤ exp(-c ∑ (f_p x - f_p y)²)`, `s F(x) ≤ ∑ (f_p x - f_p (g x))²` with
  `F ≤ 1`, and `F` has thermal average at least `δ`, then `tr(T^n g) ≤ (1 - δ + ε) tr T^n + exp(-c s ε/n)`. A family of `R`
  loops makes `s` grow with `R`: this is what turns the power of the side in the threshold from `7` into `4`.
* **`top_split`**: for a symmetry of order `n` (`RH.CentreFlux.TwistN`), the top eigenvalue `ℓ` of `T^m` is at most the neutral
  weight, `tr T^{2m} ≤ ℓ² + (tr T^m - ℓ)²` and `tr T^{2m} ≤ ℓ tr T^m`.
* **`defect_ge_of_neutral`**: so a neutral weight at most `(1 - q) tr T^m`, `q ≤ 1/2`, gives a defect of at least `2q(1 - q)`,
  where `chargedFrac_le_boxDefect` gives `q`.

Used by name: `iter`, `twAt`, `trZ`, `TwistN`, `nker`, `compOp_top`, `hasSum_sq_le`. New: the statements. `ℓ ≤ neutral` is a
step inside the proof of `RH.CentreFlux.TwistN.double_le` that is not stated there; it is written out here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.YmChainJoins

open MeasureTheory Filter Topology RH.TransferOperator RH.OneBox RH.CentreFlux

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {K : C(X × X, ℝ)}

/-- A Gaussian bound of one step in a family of functions gives one of `n + 1` steps. -/
theorem iter_le_exp_sum {P : Type*} [Fintype P] {f : P → X → ℝ} {c : ℝ} (hc : 0 ≤ c) (h0 : ∀ p, 0 ≤ K p)
    (h : ∀ x y, K (x, y) ≤ Real.exp (-(c * ∑ p, (f p x - f p y) ^ 2))) (n : ℕ) (x y : X) :
    0 ≤ iter μ K n (x, y) ∧ iter μ K n (x, y) ≤ Real.exp (-(c * (∑ p, (f p x - f p y) ^ 2) / (n + 1))) := by
  induction n generalizing x with
  | zero =>
    refine ⟨h0 _, (h x y).trans (le_of_eq ?_)⟩
    simp
  | succ n ih =>
    have hcont : Continuous fun z => K (x, z) * iter μ K n (z, y) :=
      (K.continuous.comp (Continuous.prodMk_right x)).mul ((iter μ K n).continuous.comp (Continuous.prodMk_left y))
    refine ⟨integral_nonneg fun z => mul_nonneg (h0 _) (ih z).1, ?_⟩
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hle : ∀ z, K (x, z) * iter μ K n (z, y) ≤
        Real.exp (-(c * (∑ p, (f p x - f p y) ^ 2) / ((n + 1 : ℕ) + 1))) := fun z => by
      refine (mul_le_mul (h x z) (ih z).2 (ih z).1 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have key1 : ∀ p, (f p x - f p y) ^ 2 / ((n + 1 : ℕ) + 1) ≤ (f p x - f p z) ^ 2 + (f p z - f p y) ^ 2 / (n + 1) :=
        fun p => by
        rw [div_le_iff₀ (by positivity), ← sub_nonneg]
        push_cast
        have : ((f p x - f p z) ^ 2 + (f p z - f p y) ^ 2 / (n + 1)) * (↑n + 1 + 1) - (f p x - f p y) ^ 2 =
            ((n + 1) * (f p x - f p z) - (f p z - f p y)) ^ 2 / (n + 1) := by
          field_simp; ring
        rw [this]
        positivity
      have key : (∑ p, (f p x - f p y) ^ 2) / ((n + 1 : ℕ) + 1) ≤
          ∑ p, (f p x - f p z) ^ 2 + (∑ p, (f p z - f p y) ^ 2) / (n + 1) := by
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun p _ => key1 p
      have := mul_le_mul_of_nonneg_left key hc
      rw [mul_div_assoc, mul_div_assoc]
      linarith
    have := integral_mono (cint μ hcont) (integrable_const _) hle
    rw [integral_const, probReal_univ, one_smul] at this
    exact this

/-- The twisted weight of a point is at most its weight, for any symmetry `g` of the iterated kernel. -/
theorem iter_sym_le {g : X → X} {k : ℕ} (hg : ∀ x y, iter μ K (k + 1) (g x, g y) = iter μ K (k + 1) (x, y))
    (hK : ∀ x y, K (x, y) = K (y, x)) (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f)) (x : X) :
    iter μ K (k + 1) (x, g x) ≤ iter μ K (k + 1) (x, x) := by
  have h := pow_form_nonneg hK hpos k (rowVec μ K x - rowVec μ K (g x))
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, ← iter_eq_inner hK, ← iter_eq_inner hK,
    ← iter_eq_inner hK, ← iter_eq_inner hK, hg] at h
  have e : iter μ K (k + 1) (g x, x) = iter μ K (k + 1) (x, g x) := by
    rw [iter_eq_inner hK, iter_eq_inner hK, ← pow_symm hK, real_inner_comm]
  linarith

/-- **The twisted trace against a family of charged functions**, `n = k + 2`. -/
theorem twAt_le_of_charges {g : X → X} (hgc : Continuous g) {k : ℕ}
    (hg : ∀ x y, iter μ K (k + 1) (g x, g y) = iter μ K (k + 1) (x, y))
    (hK : ∀ x y, K (x, y) = K (y, x)) (hK0 : ∀ p, 0 ≤ K p) (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f))
    {P : Type*} [Fintype P] {f : P → X → ℝ} {F : X → ℝ} (hF : Continuous F) (hF1 : ∀ x, F x ≤ 1)
    {s : ℝ} (hs : 0 ≤ s) (hsF : ∀ x, s * F x ≤ ∑ p, (f p x - f p (g x)) ^ 2) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ x y, K (x, y) ≤ Real.exp (-(c * ∑ p, (f p x - f p y) ^ 2)))
    {δ : ℝ} (hδ : δ * trZ μ K (k + 2) ≤ ∫ x, F x * iter μ K (k + 1) (x, x) ∂μ) {ε : ℝ} (hε : 0 < ε) :
    twAt μ K g (k + 2) ≤ (1 - δ + ε) * trZ μ K (k + 2) + Real.exp (-(c * s * ε / (k + 2))) := by
  set G : X → ℝ := fun x => iter μ K (k + 1) (x, x) with hG
  set H : X → ℝ := fun x => iter μ K (k + 1) (x, g x) with hH
  set E := Real.exp (-(c * s * ε / (k + 2))) with hE
  have cG : Continuous G := (iter μ K (k + 1)).continuous.comp (by fun_prop)
  have cH : Continuous H := (iter μ K (k + 1)).continuous.comp (continuous_id.prodMk hgc)
  have hHG : ∀ x, H x ≤ G x := iter_sym_le hg hK hpos
  have hH0 : ∀ x, 0 ≤ H x := fun x => (iter_le_exp_sum hc hK0 hb (k + 1) x (g x)).1
  have hE0 : 0 < E := Real.exp_pos _
  have hpt : ∀ x, H x ≤ (1 + ε) * G x - F x * G x + E := fun x => by
    have h1 : F x * H x ≤ ε * G x + E := by
      rcases le_or_gt (F x) ε with h | h
      · have := mul_le_mul h (hHG x) (hH0 x) hε.le
        linarith
      · have h2 := (iter_le_exp_sum hc hK0 hb (k + 1) x (g x) (μ := μ)).2
        have h3 : H x ≤ E := by
          refine h2.trans (Real.exp_le_exp.2 (neg_le_neg ?_))
          have e : ((k + 1 : ℕ) : ℝ) + 1 = k + 2 := by push_cast; ring
          rw [e]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h.le hs).trans (hsF x)) hc
        have h4 := mul_le_mul (hF1 x) h3 (hH0 x) zero_le_one
        have := mul_nonneg hε.le ((hH0 x).trans (hHG x))
        linarith
    have h5 := mul_le_mul_of_nonneg_left (hHG x) (sub_nonneg.2 (hF1 x))
    linarith
  have i1 := cint μ cG
  have i2 : Integrable (fun x => F x * G x) μ := cint μ (hF.mul cG)
  have i3 : Integrable (fun x => (1 + ε) * G x - F x * G x) μ := (i1.const_mul (1 + ε)).sub i2
  have h : ∫ x, H x ∂μ ≤ ∫ x, ((1 + ε) * G x - F x * G x + E) ∂μ :=
    integral_mono (cint μ cH) (i3.add (integrable_const _)) hpt
  have e : ∫ x, ((1 + ε) * G x - F x * G x + E) ∂μ = (1 + ε) * trZ μ K (k + 2) - ∫ x, F x * G x ∂μ + E := by
    rw [integral_add i3 (integrable_const _), integral_sub (i1.const_mul (1 + ε)) i2,
      integral_const_mul, integral_const, probReal_univ, one_smul]
    rfl
  have h' : twAt μ K g (k + 2) ≤ (1 + ε) * trZ μ K (k + 2) - ∫ x, F x * G x ∂μ + E := by
    rw [← e]; exact h
  linarith

theorem iter_iterate {n : ℕ} (τ : TwistN μ K n) (m j : ℕ) (x y : X) :
    iter μ K m ((⇑τ.κ)^[j] x, (⇑τ.κ)^[j] y) = iter μ K m (x, y) := by
  induction j generalizing x y with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, τ.iter_κ]

/-- The neutral trace is the mean of the twisted traces. -/
theorem neutral_eq {n : ℕ} (τ : TwistN μ K n) (m : ℕ) :
    τ.neutral m = (n : ℝ)⁻¹ * ∑ j : Fin n, twAt μ K (⇑τ.κ)^[j] m := rfl

/-- **The top eigenvalue split off**: `ℓ` is the top eigenvalue of `T^m`. -/
theorem top_split {n : ℕ} (τ : TwistN μ K n) (hn : 0 < n) (hK : ∀ x y, K (x, y) = K (y, x))
    (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f)) (hKpos : ∀ p, 0 < K p) {m : ℕ} (hm : 2 ≤ m) :
    ∃ ℓ : ℝ, ℓ ≤ τ.neutral m ∧ trZ μ K (2 * m) ≤ ℓ ^ 2 + (trZ μ K m - ℓ) ^ 2 ∧ trZ μ K (2 * m) ≤ ℓ * trZ μ K m := by
  classical
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := X × X)) K.continuous.continuousOn
  obtain ⟨r, -, hr1, lam, Ω, hl, hΩ1, hΩ, hf⟩ := exists_hasRatio μ hK (hKpos p) (fun q => hp (Set.mem_univ q)) hpos
  have hsymm := kerOp_symm μ hK
  have hle := norm_le_of_ratio hsymm hl hr1.le hΩ1 hΩ hf
  have hfix : τ.J Ω = Ω := compOp_top hKpos τ.κ τ.mp τ.inv hl hr1 hΩ1 hΩ hf hsymm
  have hfixj : ∀ j, (τ.J ^ j) Ω = Ω := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih, hfix]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hproj : τ.proj Ω = Ω := by
    rw [τ.proj_apply]
    simp only [hfixj, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn', one_smul]
  have hPΩ : kerOp μ τ.nker Ω = lam • Ω := by rw [τ.kerOp_nker, mul_apply_eq_comp, hproj, hΩ]
  -- in any eigenbasis of a symmetric operator with `Ω ↦ λ Ω`, `λ` is one of the eigenvalues
  have hidx : ∀ {ι : Type} (e : HilbertBasis ι ℝ (L2 μ)) (ls : ι → ℝ) (T : L2 μ →L[ℝ] L2 μ),
      (∀ a b, inner ℝ (T a) b = inner ℝ a (T b)) → (∀ i, T (e i) = ls i • e i) → T Ω = lam • Ω → ∃ i, ls i = lam := by
    intro ι e ls T hT he hTΩ
    obtain ⟨i, hi⟩ : ∃ i, inner ℝ (e i) Ω ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h := e.hasSum_inner_mul_inner Ω Ω
      have h0 : (fun i => inner ℝ Ω (e i) * inner ℝ (e i) Ω) = fun _ => (0 : ℝ) :=
        funext fun i => by rw [hcon i, mul_zero]
      rw [h0, real_inner_self_eq_norm_sq, hΩ1] at h
      have := h.unique hasSum_zero
      norm_num at this
    refine ⟨i, ?_⟩
    have e1 := hT (e i) Ω
    rw [he, hTΩ, real_inner_smul_left, inner_smul_right] at e1
    exact mul_right_cancel₀ hi e1
  have h1 : lam ^ m ≤ τ.neutral m := by
    obtain ⟨ι, -, e, ms, he, hs⟩ := hasSum_eigenvalues μ (K := τ.nker) (τ.nker_symm hK)
    have hnn : ∀ i, 0 ≤ ms i := fun i => by
      have h := τ.nker_nonneg hn hpos (e i)
      rw [he, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
      simpa using h
    obtain ⟨i, hi⟩ := hidx e ms (kerOp μ τ.nker) (fun a b => kerOp_symm μ (τ.nker_symm hK) a b) he hPΩ
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hs' := hs k
    rw [← trZ_eq_cyclic, τ.trZ_nker hn] at hs'
    rw [← hi]
    exact le_hasSum hs' i fun j _ => pow_nonneg (hnn j) _
  obtain ⟨ι, -, e, ls, he, hs⟩ := hasSum_eigenvalues μ hK
  have hnn : ∀ i, 0 ≤ ls i := fun i => by
    have h := hpos (e i)
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
    simpa using h
  have hlei : ∀ i, ls i ≤ lam := fun i => by
    have h := hle (e i)
    rw [he, norm_smul, e.orthonormal.1 i, mul_one, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hz : ∀ k, 2 ≤ k → HasSum (fun i => ls i ^ k) (trZ μ K k) := fun k hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [trZ_eq_cyclic]
    exact hs j
  obtain ⟨i₀, hi₀⟩ := hidx e ls (kerOp μ K) (fun a b => hsymm a b) he hΩ
  have hrem : ∀ k, 2 ≤ k → HasSum (fun i => if i = i₀ then 0 else ls i ^ k) (trZ μ K k - lam ^ k) := fun k hk => by
    refine ((hz k hk).sub (hasSum_ite_eq i₀ (lam ^ k))).congr_fun fun i => ?_
    by_cases hi : i = i₀
    · subst hi; simp [hi₀]
    · simp [hi]
  refine ⟨lam ^ m, h1, ?_, ?_⟩
  · have h2 := hasSum_sq_le (fun i => by split_ifs; exacts [le_rfl, pow_nonneg (hnn i) _]) (hrem m hm)
      ((hrem (2 * m) (by omega)).congr_fun fun i => by
        split_ifs
        · simp
        · rw [← pow_mul, mul_comm])
    have e3 : lam ^ (2 * m) = (lam ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [e3] at h2
    linarith
  · refine hasSum_le (fun i => ?_) (hz (2 * m) (by omega)) ((hz m hm).mul_left (lam ^ m))
    rw [two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hnn i) (hlei i) m) (pow_nonneg (hnn i) m)

/-- **The defect from the neutral weight**: `neutral ≤ (1 - q) tr T^m` with `q ≤ 1/2` gives
`tr T^{2m} ≤ (1 - 2q(1 - q)) (tr T^m)²`. -/
theorem defect_ge_of_neutral {n : ℕ} (τ : TwistN μ K n) (hn : 0 < n) (hK : ∀ x y, K (x, y) = K (y, x))
    (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f)) (hKpos : ∀ p, 0 < K p) {m : ℕ} (hm : 2 ≤ m)
    (hZ : 0 < trZ μ K m) {q : ℝ} (hq : q ≤ 1 / 2) (h : τ.neutral m ≤ (1 - q) * trZ μ K m) :
    2 * q * (1 - q) ≤ 1 - trZ μ K (2 * m) / trZ μ K m ^ 2 := by
  obtain ⟨ℓ, h1, h2, h3⟩ := top_split τ hn hK hpos hKpos hm
  set Z := trZ μ K m
  have h4 : ℓ ≤ (1 - q) * Z := h1.trans h
  have key : trZ μ K (2 * m) ≤ (1 - 2 * q * (1 - q)) * Z ^ 2 := by
    rcases le_or_gt (q * Z) ℓ with h5 | h5
    · have := mul_nonneg (sub_nonneg.2 h4) (sub_nonneg.2 h5)
      nlinarith
    · have a1 := mul_le_mul_of_nonneg_right h5.le hZ.le
      have a2 : 0 ≤ (1 - 2 * q) * (1 - q) * Z ^ 2 :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      nlinarith
  have h6 := (div_le_iff₀ (by positivity : 0 < Z ^ 2)).2 key
  linarith

end RH.YmChainJoins

#print axioms RH.YmChainJoins.twAt_le_of_charges
#print axioms RH.YmChainJoins.top_split
#print axioms RH.YmChainJoins.defect_ge_of_neutral
