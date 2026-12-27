import Vendor.Whole.Dec27.DefectClimb.WeakExcess
import Vendor.Whole.Dec24.CentreFlux.SpectralBox

/-!
# A flip done slowly: only the pairs of configurations that a low-lying state uses count

Tom, 2026-12-27: "now use typical configurations to get the exponent down".

`odd_contract` (`WeakExcess.lean`) pays for the whole flip in one step, at the worst pair of configurations. Here the flip may take `n + 1` steps, and it has to be possible only between configurations `x`, `κ y` with `K(x, y) ≥ ε`: a state with an
eigenvalue well above `ε` does not see the others.

* **`slow_flip`**: if `ρ (K(x, y) − ε) ≤ K_n(x, κ y)` for all `x`, `y`, `K_n` the kernel of `n + 1` steps, then an odd eigenvalue `λ` has `λ^{n+1} ≤ Λ^{n+1} − 2ρ (λ − ε)`, `Λ` the norm. Proof: `∫ K_n (|f f'| − f f')` is unchanged under the flip of the
  second variable, where it is `∫ K_n(x, κ y)(|f f'| + f f')`, at least `ρ ∫ (K − ε)(|f f'| + f f')`.
* **`trace_slow`**: so, with `ε = c/4` and `c` a lower bound of the mean of the kernel, the odd sector is at most `(1 − ρ/2)^j c^{−2}` of the whole after `(n + 1) j + 2` steps.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DefectClimb

open MeasureTheory Filter RH.TransferOperator RH.OneBox

section Kernel

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
  [IsProbabilityMeasure μ] {K : C(X × X, ℝ)}

/-- The absolute value of a state, inside a form. -/
theorem abs_form (k : C(X × X, ℝ)) (e : L2 μ) :
    Integrable (fun p : X × X => k p * (|e p.1| * |e p.2|)) (μ.prod μ) ∧ ∫ p, k p * (|e p.1| * |e p.2|) ∂(μ.prod μ) = inner ℝ |e| (kerOp μ k |e|) := by
  have h := Lp.coeFn_abs e
  have h1 : ∀ᵐ p ∂(μ.prod μ), k p * ((|e| : L2 μ) p.1 * (|e| : L2 μ) p.2) = k p * (|e p.1| * |e p.2|) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h, Measure.quasiMeasurePreserving_snd.ae h] with p a b
    rw [a, b]
  exact ⟨(integrable_form μ k |e| |e|).congr h1, by rw [inner_kerOp]; exact (integral_congr_ae h1).symm⟩

theorem sq_form (e : L2 μ) (he : ‖e‖ = 1) : Integrable (fun p : X × X => e p.1 ^ 2 + e p.2 ^ 2) (μ.prod μ) ∧ ∫ p, (e p.1 ^ 2 + e p.2 ^ 2) ∂(μ.prod μ) = 2 := by
  have h : Integrable (fun x => e x ^ 2) μ := (Lp.memLp e).integrable_sq
  have h1 : ∫ x, e x ^ 2 ∂μ = 1 := by
    have h2 := real_inner_self_eq_norm_sq e
    rw [he, one_pow, L2.inner_def] at h2
    rw [← h2]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp [sq])
  have a := h.comp_fst μ
  have b := h.comp_snd μ
  refine ⟨a.add b, ?_⟩
  rw [integral_add a b, integral_fun_fst (fun x => e x ^ 2), integral_fun_snd (fun x => e x ^ 2)]
  simp only [probReal_univ, one_smul, h1]; norm_num

/-- **The slow flip.** -/
theorem slow_flip (τ : Twist μ K) (hK0 : ∀ p, 0 ≤ K p) {n : ℕ} {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (h : ∀ x y, ρ * (K (x, y) - ε) ≤ iter μ K n (x, τ.κ y)) {Λ lam : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ∀ f : L2 μ, ‖kerOp μ K f‖ ≤ Λ * ‖f‖)
    {e : L2 μ} (he : ‖e‖ = 1) (hT : kerOp μ K e = lam • e) (hJ : τ.J e = -e) :
    lam ^ (n + 1) ≤ Λ ^ (n + 1) - 2 * ρ * (lam - ε) := by
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hp : ∀ m : ℕ, (kerOp μ K ^ m) e = lam ^ m • e := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', ContinuousLinearMap.mul_apply, ih, map_smul, hT, smul_smul, pow_succ]
  have hn : ∀ (m : ℕ) (f : L2 μ), ‖(kerOp μ K ^ m) f‖ ≤ Λ ^ m * ‖f‖ := fun m f => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply]
      calc _ ≤ Λ * ‖(kerOp μ K ^ m) f‖ := hΛ _
        _ ≤ Λ * (Λ ^ m * ‖f‖) := mul_le_mul_of_nonneg_left ih hΛ0
        _ = _ := by rw [pow_succ]; ring
  -- the four forms
  have i1 : ∫ p, iter μ K n p * (e p.1 * e p.2) ∂(μ.prod μ) = lam ^ (n + 1) := by
    rw [← inner_kerOp, kerOp_iter, hp, inner_smul_right, hee, mul_one]
  obtain ⟨j2, i2⟩ := abs_form (iter μ K n) e
  have b2 : ∫ p, iter μ K n p * (|e p.1| * |e p.2|) ∂(μ.prod μ) ≤ Λ ^ (n + 1) := by
    rw [i2, kerOp_iter]
    calc _ ≤ ‖|e|‖ * ‖(kerOp μ K ^ (n + 1)) |e|‖ := real_inner_le_norm _ _
      _ ≤ 1 * (Λ ^ (n + 1) * 1) := by rw [norm_abs_eq_norm, he]; exact mul_le_mul_of_nonneg_left (by have := hn (n + 1) |e|; rwa [norm_abs_eq_norm, he] at this) zero_le_one
      _ = _ := by ring
  have i3 : ∫ p, K p * (e p.1 * e p.2) ∂(μ.prod μ) = lam := by rw [← inner_kerOp, hT, inner_smul_right, hee, mul_one]
  obtain ⟨j4, -⟩ := abs_form K e
  have j1 := integrable_form μ (iter μ K n) e e
  have j3 := integrable_form μ K e e
  have b4 : lam ≤ ∫ p, K p * (|e p.1| * |e p.2|) ∂(μ.prod μ) := by
    rw [← i3]
    refine integral_mono j3 j4 fun p => mul_le_mul_of_nonneg_left ?_ (hK0 p)
    rw [← abs_mul]; exact le_abs_self _
  obtain ⟨j5, i5⟩ := sq_form e he
  -- flip the second variable
  have hodd : ∀ᵐ x ∂μ, e (τ.κ x) = -e x := by
    filter_upwards [τ.J_ae e, Lp.coeFn_neg e] with x a b
    rw [← a, hJ, b]; rfl
  have hmp : MeasurePreserving ((MeasurableEquiv.refl X).prodCongr τ.κ) (μ.prod μ) (μ.prod μ) := (MeasurePreserving.id μ).prod τ.mp
  have hflip := hmp.integral_comp' fun p : X × X => iter μ K n p * (|e p.1| * |e p.2| - e p.1 * e p.2)
  have hdiff : ∫ p, iter μ K n p * (|e p.1| * |e p.2| - e p.1 * e p.2) ∂(μ.prod μ) ≤ Λ ^ (n + 1) - lam ^ (n + 1) := by
    have : ∫ p, iter μ K n p * (|e p.1| * |e p.2| - e p.1 * e p.2) ∂(μ.prod μ) = (∫ p, iter μ K n p * (|e p.1| * |e p.2|) ∂(μ.prod μ)) - ∫ p, iter μ K n p * (e p.1 * e p.2) ∂(μ.prod μ) := by
      rw [← integral_sub j2 j1]; exact integral_congr_ae (Eventually.of_forall fun p => by simp only; ring)
    rw [this, i1]; linarith
  have hint : Integrable (fun p : X × X => iter μ K n p * (|e p.1| * |e p.2| - e p.1 * e p.2)) (μ.prod μ) :=
    (j2.sub j1).congr (Eventually.of_forall fun p => by simp only [Pi.sub_apply]; ring)
  have hint2 : Integrable (fun p : X × X => ρ * (K p * (|e p.1| * |e p.2|) + K p * (e p.1 * e p.2) - ε * (e p.1 ^ 2 + e p.2 ^ 2))) (μ.prod μ) :=
    ((j4.add j3).sub (j5.const_mul ε)).const_mul ρ
  have hlow : ρ * (2 * lam - 2 * ε) ≤ ∫ p, iter μ K n p * (|e p.1| * |e p.2| - e p.1 * e p.2) ∂(μ.prod μ) := by
    rw [← hflip]
    have hv : ρ * (2 * lam - 2 * ε) ≤ ∫ p, ρ * (K p * (|e p.1| * |e p.2|) + K p * (e p.1 * e p.2) - ε * (e p.1 ^ 2 + e p.2 ^ 2)) ∂(μ.prod μ) := by
      have q1 := integral_sub (μ := μ.prod μ) (f := fun p : X × X => K p * (|e p.1| * |e p.2|) + K p * (e p.1 * e p.2)) (g := fun p => ε * (e p.1 ^ 2 + e p.2 ^ 2)) (j4.add j3) (j5.const_mul ε)
      have q2 := integral_add (μ := μ.prod μ) (f := fun p : X × X => K p * (|e p.1| * |e p.2|)) (g := fun p => K p * (e p.1 * e p.2)) j4 j3
      rw [integral_const_mul, q1, q2, integral_const_mul, i5, i3]
      exact mul_le_mul_of_nonneg_left (by linarith) hρ
    refine hv.trans (integral_mono_ae hint2 ((hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hint) ?_)
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hodd] with p a
    show _ ≤ iter μ K n (p.1, τ.κ p.2) * (|e p.1| * |e (τ.κ p.2)| - e p.1 * e (τ.κ p.2))
    rw [a, abs_neg]
    have h1 := h p.1 p.2
    have h2 : 0 ≤ |e p.1| * |e p.2| + e p.1 * e p.2 := by rw [← abs_mul]; linarith [neg_abs_le (e p.1 * e p.2)]
    have h3 : |e p.1| * |e p.2| + e p.1 * e p.2 ≤ e p.1 ^ 2 + e p.2 ^ 2 := by
      rw [← abs_mul]
      have := le_abs_self (e p.1 * e p.2)
      have h4 : |e p.1 * e p.2| * 2 ≤ e p.1 ^ 2 + e p.2 ^ 2 := by
        rw [abs_mul, ← sq_abs (e p.1), ← sq_abs (e p.2)]; nlinarith [sq_nonneg (|e p.1| - |e p.2|)]
      linarith
    have h5 := mul_le_mul_of_nonneg_right h1 h2
    have h6 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hρ hε)
    calc _ ≤ ρ * (K (p.1, p.2) - ε) * (|e p.1| * |e p.2| + e p.1 * e p.2) := by
          show ρ * (K (p.1, p.2) * (|e p.1| * |e p.2|) + K (p.1, p.2) * (e p.1 * e p.2) - ε * (e p.1 ^ 2 + e p.2 ^ 2)) ≤ _
          nlinarith
      _ ≤ iter μ K n (p.1, τ.κ p.2) * (|e p.1| * |e p.2| + e p.1 * e p.2) := h5
      _ = _ := by ring
  linarith

theorem form_le_one (k : C(X × X, ℝ)) (hk0 : ∀ p, 0 ≤ k p) (hk1 : ∀ p, k p ≤ 1) {e : L2 μ} (he : ‖e‖ = 1) : inner ℝ e (kerOp μ k e) ≤ (1 : ℝ) := by
  obtain ⟨j5, i5⟩ := sq_form e he
  rw [inner_kerOp]
  have h : ∫ p, k p * (e p.1 * e p.2) ∂(μ.prod μ) ≤ ∫ p, (1 / 2 : ℝ) * (e p.1 ^ 2 + e p.2 ^ 2) ∂(μ.prod μ) :=
    integral_mono (integrable_form μ k e e) (j5.const_mul _) fun p => by
      show k p * (e p.1 * e p.2) ≤ 1 / 2 * (e p.1 ^ 2 + e p.2 ^ 2)
      have h1 : e p.1 * e p.2 ≤ 1 / 2 * (e p.1 ^ 2 + e p.2 ^ 2) := by nlinarith [sq_nonneg (e p.1 - e p.2)]
      have h2 : 0 ≤ 1 / 2 * (e p.1 ^ 2 + e p.2 ^ 2) := by positivity
      calc _ ≤ k p * (1 / 2 * (e p.1 ^ 2 + e p.2 ^ 2)) := mul_le_mul_of_nonneg_left h1 (hk0 p)
        _ ≤ _ := mul_le_of_le_one_left h2 (hk1 p)
  rw [integral_const_mul, i5] at h
  linarith

/-- **The odd sector after many steps**, from a flip in `n + 1` steps between the pairs with `K(x, y) ≥ c/4`. -/
theorem trace_slow (τ : Twist μ K) (hK : ∀ x y, K (x, y) = K (y, x)) (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f)) (hK0 : ∀ p, 0 < K p) (hK1 : ∀ p, K p ≤ 1)
    {n : ℕ} {ρ c : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hc : 0 < c) (hcK : c ≤ ∫ p, K p ∂(μ.prod μ))
    (h : ∀ x y, ρ * (K (x, y) - c / 4) ≤ iter μ K n (x, τ.κ y)) {j m : ℕ} (hm : (n + 1) * j ≤ m) :
    τ.sec (-1) (m + 2) ≤ (1 - ρ / 2) ^ j / c ^ 2 * trZ μ K (m + 2) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have : NeZero μ := ⟨IsProbabilityMeasure.ne_zero μ⟩
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  -- the top of the kernel
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := X × X)) K.continuous.continuousOn
  obtain ⟨r, hr0, hr1, L, Ω, hL, hΩ1, hΩ, hf⟩ := exists_hasRatio μ hK (hK0 q) (fun p => hq (Set.mem_univ p)) hpos
  have hle := norm_le_of_ratio (kerOp_symm μ hK) hL hr1.le hΩ1 hΩ hf
  have hL1 : L ≤ 1 := by
    have := form_le_one K (fun p => (hK0 p).le) hK1 hΩ1
    rwa [hΩ, inner_smul_right, real_inner_self_eq_norm_sq, hΩ1, one_pow, mul_one] at this
  have hcL : c ≤ L := by
    set one : L2 μ := cls μ (1 : C(X, ℝ))
    have h1 : ‖one‖ = 1 := by
      have := inner_cls μ (1 : C(X, ℝ)) 1
      rw [real_inner_self_eq_norm_sq] at this
      simp only [ContinuousMap.one_apply, mul_one, integral_const, probReal_univ, smul_eq_mul] at this
      nlinarith [norm_nonneg one]
    have h2 : inner ℝ one (kerOp μ K one) = ∫ p, K p ∂(μ.prod μ) := by
      rw [inner_kerOp]
      refine integral_congr_ae ?_
      have h3 := cls_ae μ (1 : C(X, ℝ))
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h3, Measure.quasiMeasurePreserving_snd.ae h3] with p a b
      rw [a, b]; simp
    rw [← h2] at hcK
    calc c ≤ _ := hcK
      _ ≤ ‖one‖ * ‖kerOp μ K one‖ := real_inner_le_norm _ _
      _ ≤ L := by rw [h1, one_mul]; have := hle one; rwa [h1, mul_one] at this
  have hθ0 : 0 ≤ 1 - ρ / 2 := by linarith
  -- the whole is at least the power of the top
  have hZ : L ^ (m + 2) ≤ trZ μ K (m + 2) := by
    obtain ⟨ι, -, e, ls, he, hs⟩ := hasSum_eigenvalues μ hK
    have hnn : ∀ i, 0 ≤ ls i := fun i => by
      have h := hpos (e i)
      rw [he i, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
      simpa using h
    obtain ⟨i₀, hi₀⟩ : ∃ i, inner ℝ (e i) Ω ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h := e.hasSum_inner_mul_inner Ω Ω
      have h0 : (fun i => inner ℝ Ω (e i) * inner ℝ (e i) Ω) = fun _ => (0 : ℝ) := funext fun i => by rw [hcon i, mul_zero]
      rw [h0, real_inner_self_eq_norm_sq, hΩ1] at h
      have := h.unique hasSum_zero
      norm_num at this
    have hl0 : ls i₀ = L := by
      have e1 : inner ℝ (kerOp μ K (e i₀)) Ω = inner ℝ (e i₀) (kerOp μ K Ω) := kerOp_symm μ hK (e i₀) Ω
      rw [he i₀, hΩ, real_inner_smul_left, inner_smul_right] at e1
      exact mul_right_cancel₀ hi₀ e1
    rw [trZ_eq_cyclic]
    have := le_hasSum (hs m) i₀ fun j _ => pow_nonneg (hnn j) _
    rwa [hl0] at this
  -- the odd eigenvalues
  obtain ⟨ι, -, e, ls, he, hs⟩ := hasSum_eigenvalues μ (K := τ.ker (-1)) (τ.ker_symm hK (-1))
  have hnn : ∀ i, 0 ≤ ls i := fun i => by
    have h := τ.kerOp_ker_nonneg hpos (s := -1) (by norm_num) (e i)
    rw [he i, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
    simpa using h
  have hone : ∀ i, ls i ^ (n + 1) ≤ (1 - ρ / 2) * L ^ (n + 1) := fun i => by
    rcases le_or_gt (ls i) (L / 2) with hs2 | hs2
    · calc ls i ^ (n + 1) ≤ (L / 2) ^ (n + 1) := pow_le_pow_left₀ (hnn i) hs2 _
        _ = (1 / 2) ^ (n + 1) * L ^ (n + 1) := by rw [← mul_pow]; congr 1; ring
        _ ≤ (1 - ρ / 2) * L ^ (n + 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
              _ ≤ _ := by linarith
    · have hne : ls i ≠ 0 := by linarith
      have hTk := τ.kerOp_ker (-1) (e i)
      have hJ : τ.J (e i) = -e i := by
        have h1 : τ.J (kerOp μ (τ.ker (-1)) (e i)) = -kerOp μ (τ.ker (-1)) (e i) := by
          rw [hTk, map_smul, map_add, map_smul, τ.J_kerOp, τ.J_kerOp, τ.J_J, ← smul_neg]
          congr 1; module
        rw [he i, map_smul, ← smul_neg] at h1
        exact smul_right_injective _ hne h1
      have hT : kerOp μ K (e i) = ls i • e i := by
        rw [hJ, map_neg, he i] at hTk
        rw [hTk]; module
      have h1 := slow_flip τ (fun p => (hK0 p).le) hρ (by positivity : 0 ≤ c / 4) h hL.le hle (e.orthonormal.1 i) hT hJ
      have h2 : L ^ (n + 1) ≤ L := pow_le_of_le_one hL.le hL1 (by omega)
      nlinarith [mul_le_mul_of_nonneg_left h2 hρ, mul_le_mul_of_nonneg_left (by linarith : L / 4 ≤ ls i - c / 4) hρ]
  have hF2 : τ.sec (-1) 2 ≤ 1 := by
    have hk : ∀ p, |τ.ker (-1) p| ≤ 1 := fun p => by
      obtain ⟨x, y⟩ := p
      rw [τ.ker_apply, abs_le]
      constructor <;> linarith [hK0 (x, y), hK1 (x, y), hK0 (x, τ.κ y), hK1 (x, τ.κ y)]
    have c2 : ∀ x, Integrable (fun z => τ.ker (-1) (x, z) * τ.ker (-1) (z, x)) μ := fun x => cint μ (((τ.ker (-1)).continuous.comp (Continuous.prodMk_right x)).mul ((τ.ker (-1)).continuous.comp (Continuous.prodMk_left x)))
    show ∫ x, iter μ (τ.ker (-1)) 1 (x, x) ∂μ ≤ 1
    calc _ ≤ ∫ _x, (1 : ℝ) ∂μ := integral_mono (cint μ ((iter μ (τ.ker (-1)) 1).continuous.comp (continuous_id.prodMk continuous_id))) (integrable_const _) fun x => by
          show ∫ z, τ.ker (-1) (x, z) * τ.ker (-1) (z, x) ∂μ ≤ 1
          calc _ ≤ ∫ _z, (1 : ℝ) ∂μ := integral_mono (c2 x) (integrable_const _) fun z => by
                have := mul_le_mul (hk (x, z)) (hk (z, x)) (abs_nonneg _) zero_le_one
                rw [← abs_mul, one_mul] at this
                exact (le_abs_self _).trans this
            _ = 1 := by simp
      _ = 1 := by simp
  have hs2 : HasSum (fun i => ls i ^ 2) (τ.sec (-1) 2) := by
    have h := hs 0
    rw [← trZ_eq_cyclic] at h
    exact h
  have hsm := hs m
  rw [← trZ_eq_cyclic] at hsm
  have hlsL : ∀ i, ls i ≤ L := fun i => by
    by_contra hc'
    have h1 := hone i
    have h2 : L ^ (n + 1) < ls i ^ (n + 1) := pow_lt_pow_left₀ (not_le.1 hc') hL.le (by omega)
    nlinarith [pow_pos hL (n + 1)]
  have hbound : τ.sec (-1) (m + 2) ≤ (1 - ρ / 2) ^ j * L ^ m * τ.sec (-1) 2 := by
    refine hasSum_le (fun i => ?_) hsm (hs2.mul_left ((1 - ρ / 2) ^ j * L ^ m))
    obtain ⟨s, hs'⟩ := Nat.exists_eq_add_of_le hm
    calc ls i ^ (m + 2) = (ls i ^ (n + 1)) ^ j * ls i ^ s * ls i ^ 2 := by rw [← pow_mul, ← pow_add, ← pow_add, hs']
      _ ≤ ((1 - ρ / 2) * L ^ (n + 1)) ^ j * L ^ s * ls i ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (pow_nonneg (hnn i) _) (hone i) _) (pow_le_pow_left₀ (hnn i) (hlsL i) _) (pow_nonneg (hnn i) _) ?_) (sq_nonneg _)
          positivity
      _ = _ := by rw [mul_pow, ← pow_mul, hs', pow_add L]; ring
  have hj0 : 0 ≤ (1 - ρ / 2) ^ j := pow_nonneg hθ0 _
  calc _ ≤ (1 - ρ / 2) ^ j * L ^ m * 1 := hbound.trans (mul_le_mul_of_nonneg_left hF2 (by positivity))
    _ ≤ (1 - ρ / 2) ^ j / c ^ 2 * L ^ (m + 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), pow_add L m 2]
        have h1 : c ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hc.le hcL 2
        have h2 : 0 ≤ (1 - ρ / 2) ^ j * L ^ m := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h1 h2]
    _ ≤ _ := mul_le_mul_of_nonneg_left hZ (by positivity)

end Kernel

end RH.DefectClimb

end
