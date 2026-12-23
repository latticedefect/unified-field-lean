import Vendor.Whole.Dec23.OneBox.Doubling
import Vendor.Whole.Dec23.TransferOperator.KernelTrace

/-!
# Flux sectors of a positive kernel with an involution

`K` is a continuous symmetric kernel on a compact space with a probability measure `μ`, positive as a form, and `κ` a
continuous measure-preserving involution with `K(κx, κy) = K(x, y)` (`Twist`). Then `J f = f ∘ κ` commutes with the
operator `T` of `K`, and `T` splits into its parts on the even and the odd functions under `J`.

* `trZ K n = ∫ iter_{n-1}(x, x)`, the trace of `T^n`; `tw n = ∫ iter_{n-1}(x, κx)`, the trace of `T^n J`.
* `sec s n` for `s = ±1`: the trace of `T^n` on the functions with `J f = s f`, the trace of the kernel
  `(K(x, y) + s K(x, κy))/2`; `sec_eq`: `sec s n = (trZ n + s tw n)/2`; `spectral_sec`: each is a sum of powers of
  eigenvalues `≥ 0`.
* `double_le`: if `tw n ≥ 0`, then `trZ (2n) ≤ sec 1 n · trZ n`; `sec_double_le`: `sec 1 (2n) ≤ trZ (2n)`.

Why it is here: with `K` the transfer kernel of the 4D Wilson lattice and `κ` a centre transformation, the odd functions
are the states with electric flux, and these two inequalities bound the box defect of `RH.OneBox.SmallBox` from both sides
by the weight of the flux and the defect of the sector with no flux.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.OneBox

open MeasureTheory Filter Topology RH.TransferOperator

theorem Spectral.nonneg {z : ℕ → ℝ} (h : Spectral z) {n : ℕ} (hn : 2 ≤ n) : 0 ≤ z n := by
  obtain ⟨ι, lam, h0, hs⟩ := h
  exact (hs n hn).nonneg fun i => pow_nonneg (h0 i) n

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- An involution of the space that is a symmetry of the kernel. -/
structure Twist (K : C(X × X, ℝ)) where
  κ : X ≃ᵐ X
  cont : Continuous κ
  invol : ∀ x, κ (κ x) = x
  mp : MeasurePreserving κ μ μ
  inv : ∀ x y, K (κ x, κ y) = K (x, y)

theorem cint {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The trace of `T^n`. -/
noncomputable def trZ (K : C(X × X, ℝ)) (n : ℕ) : ℝ := ∫ x, iter μ K (n - 1) (x, x) ∂μ

theorem trZ_eq_cyclic (K : C(X × X, ℝ)) (n : ℕ) [NeZero n] : trZ μ K n = cyclic μ K n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  rw [cyclic_eq_iter]
  rfl

namespace Twist

variable {μ} {K : C(X × X, ℝ)} (τ : Twist μ K)

theorem integral_comp (g : X → ℝ) : ∫ x, g (τ.κ x) ∂μ = ∫ x, g x ∂μ := τ.mp.integral_comp' g

theorem iter_κ (n : ℕ) (x y : X) : iter μ K n (τ.κ x, τ.κ y) = iter μ K n (x, y) := by
  induction n generalizing x y with
  | zero => exact τ.inv x y
  | succ n ih =>
    show ∫ z, K (τ.κ x, z) * iter μ K n (z, τ.κ y) ∂μ = ∫ z, K (x, z) * iter μ K n (z, y) ∂μ
    rw [← τ.integral_comp fun z => K (τ.κ x, z) * iter μ K n (z, τ.κ y)]
    simp only [τ.inv, ih]

/-- The trace of `T^n J`. -/
noncomputable def tw (n : ℕ) : ℝ := ∫ x, iter μ K (n - 1) (x, τ.κ x) ∂μ

/-- The kernel of `T` on the functions with `J f = s f`. -/
noncomputable def ker (s : ℝ) : C(X × X, ℝ) :=
  ⟨fun p => (K p + s * K (p.1, τ.κ p.2)) / 2,
    (K.continuous.add (continuous_const.mul (K.continuous.comp (continuous_fst.prodMk (τ.cont.comp continuous_snd))))).div_const
      _⟩

theorem ker_apply (s : ℝ) (x y : X) : τ.ker s (x, y) = (K (x, y) + s * K (x, τ.κ y)) / 2 := rfl

theorem ker_symm (hK : ∀ x y, K (x, y) = K (y, x)) (s : ℝ) (x y : X) : τ.ker s (x, y) = τ.ker s (y, x) := by
  rw [ker_apply, ker_apply, hK x y]
  congr 3
  rw [← τ.inv x (τ.κ y), τ.invol, hK]

theorem continuous_iter_snd (n : ℕ) (x : X) : Continuous fun y => iter μ K n (x, y) :=
  (iter μ K n).continuous.comp (Continuous.prodMk_right x)

theorem iter_ker {s : ℝ} (hs : s * s = 1) (n : ℕ) (x y : X) :
    iter μ (τ.ker s) n (x, y) = (iter μ K n (x, y) + s * iter μ K n (x, τ.κ y)) / 2 := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    show ∫ z, τ.ker s (x, z) * iter μ (τ.ker s) n (z, y) ∂μ =
      ((∫ z, K (x, z) * iter μ K n (z, y) ∂μ) + s * ∫ z, K (x, z) * iter μ K n (z, τ.κ y) ∂μ) / 2
    simp only [ih, ker_apply]
    have hK1 : Continuous fun z => K (x, z) := K.continuous.comp (Continuous.prodMk_right x)
    have hK2 : Continuous fun z => K (x, τ.κ z) := hK1.comp τ.cont
    have hI1 : Continuous fun z => iter μ K n (z, y) := (iter μ K n).continuous.comp (Continuous.prodMk_left y)
    have hI2 : Continuous fun z => iter μ K n (z, τ.κ y) :=
      (iter μ K n).continuous.comp (Continuous.prodMk_left (τ.κ y))
    -- the two cross terms and the last term, by `z ↦ κ z`
    have e1 : ∫ z, K (x, τ.κ z) * iter μ K n (z, y) ∂μ = ∫ z, K (x, z) * iter μ K n (z, τ.κ y) ∂μ := by
      rw [← τ.integral_comp fun z => K (x, z) * iter μ K n (z, τ.κ y)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only
      rw [← τ.iter_κ n z y]
    have e2 : ∫ z, K (x, τ.κ z) * iter μ K n (z, τ.κ y) ∂μ = ∫ z, K (x, z) * iter μ K n (z, y) ∂μ := by
      rw [← τ.integral_comp fun z => K (x, z) * iter μ K n (z, y)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only
      rw [← τ.iter_κ n z (τ.κ y), τ.invol]
    have hsplit : ∀ z, (K (x, z) + s * K (x, τ.κ z)) / 2 * ((iter μ K n (z, y) + s * iter μ K n (z, τ.κ y)) / 2) =
        (K (x, z) * iter μ K n (z, y) + s * (K (x, z) * iter μ K n (z, τ.κ y)) +
          s * (K (x, τ.κ z) * iter μ K n (z, y)) + (s * s) * (K (x, τ.κ z) * iter μ K n (z, τ.κ y))) / 4 :=
      fun z => by ring
    simp only [hsplit]
    have i1 := cint μ (hK1.mul hI1)
    have i2 := cint μ (hK1.mul hI2)
    have i3 := cint μ (hK2.mul hI1)
    have i4 := cint μ (hK2.mul hI2)
    rw [integral_div, integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
      integral_const_mul, e1, e2, hs]
    · ring
    all_goals first
      | exact (i1.add (i2.const_mul s)).add (i3.const_mul s)
      | exact i4.const_mul _
      | exact i1.add (i2.const_mul s)
      | exact i3.const_mul s
      | exact i1
      | exact i2.const_mul s

/-- The trace of `T^n` on the functions with `J f = s f`. -/
noncomputable def sec (s : ℝ) (n : ℕ) : ℝ := trZ μ (τ.ker s) n

theorem sec_eq {s : ℝ} (hs : s * s = 1) (n : ℕ) : τ.sec s n = (trZ μ K n + s * τ.tw n) / 2 := by
  unfold sec trZ tw
  simp only [τ.iter_ker hs]
  have h1 : Continuous fun x => iter μ K (n - 1) (x, x) := (iter μ K (n - 1)).continuous.comp (by fun_prop)
  have h2 : Continuous fun x => iter μ K (n - 1) (x, τ.κ x) :=
    (iter μ K (n - 1)).continuous.comp (continuous_id.prodMk τ.cont)
  rw [integral_div, integral_add (cint μ h1) ((cint μ h2).const_mul s), integral_const_mul]

/-! ## The operator `J` -/

/-- `J f = f ∘ κ` on `L²`. -/
noncomputable def J : L2 μ →L[ℝ] L2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ τ.κ τ.mp).toContinuousLinearMap

theorem J_ae (f : L2 μ) : (τ.J f : X → ℝ) =ᵐ[μ] fun x => f (τ.κ x) :=
  Lp.coeFn_compMeasurePreserving f τ.mp

theorem comp_ae {g g' : X → ℝ} (h : g =ᵐ[μ] g') : (fun x => g (τ.κ x)) =ᵐ[μ] fun x => g' (τ.κ x) :=
  τ.mp.quasiMeasurePreserving.ae_eq_comp h

theorem integrable_mul (x : X) (f : L2 μ) : Integrable (fun y => K (x, y) * f y) μ :=
  (integrable_L2 μ f).bdd_mul (c := ‖K‖) (K.continuous.comp (Continuous.prodMk_right x)).aestronglyMeasurable
    (Eventually.of_forall fun _ => K.norm_coe_le_norm _)

/-- `∫ K(x, κy) f(y) dy = (T J f)(x)`. -/
theorem integral_twist (x : X) (f : L2 μ) :
    ∫ y, K (x, τ.κ y) * f y ∂μ = ∫ y, K (x, y) * τ.J f y ∂μ := by
  have h := τ.integral_comp fun y => K (x, y) * f (τ.κ y)
  simp only [τ.invol] at h
  rw [h]
  refine integral_congr_ae ?_
  filter_upwards [τ.J_ae f] with y hy
  rw [hy]

/-- **The operator of the sector kernel** is `(T + s T J)/2`. -/
theorem kerOp_ker (s : ℝ) (f : L2 μ) :
    kerOp μ (τ.ker s) f = (1 / 2 : ℝ) • (kerOp μ K f + s • kerOp μ K (τ.J f)) := by
  apply Lp.ext
  filter_upwards [kerOp_ae μ (τ.ker s) f, kerOp_ae μ K f, kerOp_ae μ K (τ.J f),
    Lp.coeFn_smul (1 / 2 : ℝ) (kerOp μ K f + s • kerOp μ K (τ.J f)), Lp.coeFn_add (kerOp μ K f) (s • kerOp μ K (τ.J f)),
    Lp.coeFn_smul s (kerOp μ K (τ.J f))] with x h1 h2 h3 h4 h5 h6
  rw [h1, h4, Pi.smul_apply, h5, Pi.add_apply, h6, Pi.smul_apply, h2, h3, ← τ.integral_twist x f]
  have hc : Integrable (fun y => K (x, τ.κ y) * f y) μ :=
    (integrable_L2 μ f).bdd_mul (c := ‖K‖)
      ((K.continuous.comp (Continuous.prodMk_right x)).comp τ.cont).aestronglyMeasurable
      (Eventually.of_forall fun y => K.norm_coe_le_norm _)
  have e : ∀ y, τ.ker s (x, y) * f y = (1 / 2) * (K (x, y) * f y + s * (K (x, τ.κ y) * f y)) := fun y => by
    rw [ker_apply]; ring
  simp only [e]
  rw [integral_const_mul, integral_add (integrable_mul (K := K) x f) (hc.const_mul s), integral_const_mul]
  simp [smul_eq_mul]

/-- `J` commutes with `T`. -/
theorem J_kerOp (f : L2 μ) : τ.J (kerOp μ K f) = kerOp μ K (τ.J f) := by
  apply Lp.ext
  filter_upwards [τ.J_ae (kerOp μ K f), τ.comp_ae (kerOp_ae μ K f), kerOp_ae μ K (τ.J f)] with x h1 h2 h3
  rw [h1, h2, h3, ← τ.integral_twist x f]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [← τ.inv (τ.κ x) y, τ.invol]

theorem J_J (f : L2 μ) : τ.J (τ.J f) = f := by
  apply Lp.ext
  filter_upwards [τ.J_ae (τ.J f), τ.comp_ae (τ.J_ae f)] with x h1 h2
  rw [h1, h2]
  exact congrArg f (τ.invol x)

theorem inner_J (f g : L2 μ) : inner ℝ (τ.J f) g = inner ℝ f (τ.J g) := by
  rw [L2.inner_def, L2.inner_def]
  have h : ∫ x, inner ℝ (τ.J f x) (g x) ∂μ = ∫ x, f (τ.κ x) * g x ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [τ.J_ae f] with x hx
    rw [hx]
    simp [mul_comm]
  have h' : ∫ x, inner ℝ (f x) (τ.J g x) ∂μ = ∫ x, f x * g (τ.κ x) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [τ.J_ae g] with x hx
    rw [hx]
    simp [mul_comm]
  rw [h, h', ← τ.integral_comp fun x => f x * g (τ.κ x)]
  simp only [τ.invol]

/-- **The sector operators are positive.** -/
theorem kerOp_ker_nonneg (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f)) {s : ℝ} (hs : s * s = 1) (f : L2 μ) :
    0 ≤ inner ℝ f (kerOp μ (τ.ker s) f) := by
  set T := kerOp μ K
  set g : L2 μ := (1 / 2 : ℝ) • (f + s • τ.J f)
  have hg := hpos g
  have e1 : inner ℝ (τ.J f) (T f) = inner ℝ f (T (τ.J f)) := by rw [τ.inner_J, τ.J_kerOp]
  have e2 : inner ℝ (τ.J f) (T (τ.J f)) = inner ℝ f (T f) := by rw [τ.inner_J, ← τ.J_kerOp, τ.J_J]
  have hgT : inner ℝ g (T g) = (1 / 2) * (inner ℝ f (T f) + s * inner ℝ f (T (τ.J f))) := by
    simp only [g, map_smul, map_add, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, e1, e2,
      conj_trivial]
    linear_combination (1 / 4 : ℝ) * inner ℝ f (T f) * hs
  rw [τ.kerOp_ker, inner_smul_right, inner_add_right, inner_smul_right]
  rw [hgT] at hg
  linarith

/-- **Each sector is a sum of powers of eigenvalues `≥ 0`.** -/
theorem spectral_sec (hK : ∀ x y, K (x, y) = K (y, x)) (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f)) {s : ℝ}
    (hs : s * s = 1) : Spectral (τ.sec s) := by
  obtain ⟨ι, -, e, lam, he, hsum⟩ := hasSum_eigenvalues μ (K := τ.ker s) (τ.ker_symm hK s)
  refine ⟨ι, lam, fun i => ?_, fun n hn => ?_⟩
  · have h := τ.kerOp_ker_nonneg hpos hs (e i)
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
    simpa using h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    unfold sec
    rw [trZ_eq_cyclic]
    exact hsum m

/-- The twisted trace is positive when the kernel is. -/
theorem tw_pos (hKpos : ∀ p, 0 < K p) (n : ℕ) : 0 < τ.tw n := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have hit : ∀ m p, 0 < iter μ K m p := by
    intro m
    induction m with
    | zero => exact hKpos
    | succ m ih =>
      intro p
      show 0 < ∫ z, K (p.1, z) * iter μ K m (z, p.2) ∂μ
      have hc : Continuous fun z => K (p.1, z) * iter μ K m (z, p.2) :=
        (K.continuous.comp (Continuous.prodMk_right p.1)).mul
          ((iter μ K m).continuous.comp (Continuous.prodMk_left p.2))
      obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := X)) hc.continuousOn
      have hm : 0 < K (p.1, z₀) * iter μ K m (z₀, p.2) := mul_pos (hKpos _) (ih _)
      have h := integral_mono (integrable_const (K (p.1, z₀) * iter μ K m (z₀, p.2))) (cint μ hc)
        fun z => hz₀ (Set.mem_univ z)
      simp only [integral_const, probReal_univ, one_smul] at h
      linarith
  have hc : Continuous fun x => iter μ K (n - 1) (x, τ.κ x) :=
    (iter μ K (n - 1)).continuous.comp (continuous_id.prodMk τ.cont)
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := X)) hc.continuousOn
  have h := integral_mono (integrable_const (iter μ K (n - 1) (x₀, τ.κ x₀))) (cint μ hc) fun x => hx₀ (Set.mem_univ x)
  simp only [integral_const, probReal_univ, one_smul] at h
  unfold tw
  linarith [hit (n - 1) (x₀, τ.κ x₀)]

/-! ## The two inequalities -/

/-- **The sectors add up**: `trZ = sec 1 + sec (-1)`, `tw = sec 1 - sec (-1)`. -/
theorem trZ_eq_sec (n : ℕ) : trZ μ K n = τ.sec 1 n + τ.sec (-1) n := by
  rw [τ.sec_eq (by norm_num), τ.sec_eq (by norm_num)]; ring

theorem tw_eq_sec (n : ℕ) : τ.tw n = τ.sec 1 n - τ.sec (-1) n := by
  rw [τ.sec_eq (by norm_num), τ.sec_eq (by norm_num)]; ring

/-- **Doubling the period is bounded by the sector with no flux**: `trZ (2n) ≤ sec 1 n · trZ n` when `tw n ≥ 0`. -/
theorem double_le (hK : ∀ x y, K (x, y) = K (y, x)) (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f)) {n : ℕ}
    (hn : 2 ≤ n) (htw : 0 ≤ τ.tw n) : trZ μ K (2 * n) ≤ τ.sec 1 n * trZ μ K n := by
  have hP := τ.spectral_sec hK hpos (s := 1) (by norm_num)
  have hF := τ.spectral_sec hK hpos (s := -1) (by norm_num)
  have h1 := hP.sq_le hn
  have h2 := hF.sq_le hn
  have hF0 := hF.nonneg hn
  have hFP : τ.sec (-1) n ≤ τ.sec 1 n := by have := τ.tw_eq_sec n; linarith
  rw [τ.trZ_eq_sec (2 * n), τ.trZ_eq_sec n]
  nlinarith [mul_le_mul_of_nonneg_left hFP hF0]

theorem sec_double_le (hK : ∀ x y, K (x, y) = K (y, x)) (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f)) {n : ℕ}
    (hn : 2 ≤ n) : τ.sec 1 n ≤ trZ μ K n := by
  have hF0 := (τ.spectral_sec hK hpos (s := -1) (by norm_num)).nonneg hn
  rw [τ.trZ_eq_sec n]
  linarith

end Twist

end RH.OneBox
