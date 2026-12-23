import Vendor.Whole.Dec23.TransferOperator.LatticeGap
import Vendor.Whole.Dec23.TransferOperator.SlabWeight
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The lattice mass gap at small coupling, uniform in the volume

For `SU(N)` on the 4D Wilson lattice, every `N` and every side `L`:

* `eigen_pow_le`: if `λ` is the top eigenvalue of the transfer operator and `κ > 0` another with an orthogonal eigenvector,
  then `(κ/λ)^n ≤ C n (40 (1 - e^{-4β}))^n` for every `n ≥ 1`. The constant `C` depends on `L`; the rate does not.
* `transfer_hasRatio_rate`: so the ratio of the transfer operator is at most `40 (1 - e^{-4β})`, at every side `L ≥ 1`.
* `uniformGap_of_rate`, **`uniformGap_small`**: `UniformGap N β` for `40 (1 - e^{-4β}) < 1`, in particular for
  `0 ≤ β ≤ 1/160`.

The proof takes two copies of the slab of `n` steps. With `ω`, `h` the two eigenfunctions, the antisymmetric function
`(ω h' - h ω')` on the first slice times the same on the last has integral `2 λ^n κ^n`, and the swap of the two copies kills
every term that does not contain a chain of `n` plaquettes; there are at most `|P| 40^(n-1)` chains, each worth
`(1 - e^{-4β})^n`.

Why it is here: it is `UniformGap`, the volume-independent gap, at the strong end of the coupling.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.TransferOperator

open MeasureTheory StatementsV3 Filter Topology

variable {N n L : ℕ} [NeZero L]

/-- Integration over two copies. -/
theorem integral_two {I G : Type*} [Fintype I] [MeasurableSpace G] (ν : Measure G) [IsProbabilityMeasure ν]
    (f g : (I → G) → ℝ) :
    ∫ x : I → G × G, f (fun i => (x i).1) * g (fun i => (x i).2) ∂(Measure.pi fun _ : I => ν.prod ν) =
      (∫ x, f x ∂(Measure.pi fun _ : I => ν)) * ∫ x, g x ∂(Measure.pi fun _ : I => ν) := by
  have h := (measurePreserving_arrowProdEquivProdArrow G G I (fun _ => ν) fun _ => ν).integral_comp'
    (f := MeasurableEquiv.arrowProdEquivProdArrow G G I) fun p : (I → G) × (I → G) => f p.1 * g p.2
  rw [← integral_prod_mul f g, ← h]
  rfl

/-- The weight of `n` steps between `a` on the first slice and `b` on the last, over the links of the slab. -/
noncomputable def slabForm (β : ℝ) (a b : C(SliceConfig N L, ℝ)) (x : SLink n L → SUN N) : ℝ :=
  a (slabSlice x 0) * b (slabSlice x (Fin.last n)) * ∏ p, slabWeight N β p x

theorem continuous_slabSlice (t : Fin (n + 1)) : Continuous fun x : SLink n L → SUN N => slabSlice x t := by
  unfold slabSlice; fun_prop

theorem continuous_slabForm (β : ℝ) (a b : C(SliceConfig N L, ℝ)) : Continuous (slabForm (n := n) β a b) :=
  ((a.continuous.comp (continuous_slabSlice 0)).mul (b.continuous.comp (continuous_slabSlice (Fin.last n)))).mul
    (continuous_finsetProd _ fun p _ => continuous_slabWeight β p)

/-- Two forms on two copies. -/
theorem integral_slabForm_two (β : ℝ) (a b a' b' : C(SliceConfig N L, ℝ)) :
    ∫ x : SLink n L → SUN N × SUN N, slabForm β a b (fun i => (x i).1) * slabForm β a' b' (fun i => (x i).2)
        ∂(Measure.pi fun _ : SLink n L => (sunHaar N).prod (sunHaar N)) =
      chainZ (sliceHaar N L) (transferKernel N L β) n a b * chainZ (sliceHaar N L) (transferKernel N L β) n a' b' := by
  rw [integral_two (sunHaar N) (slabForm β a b) (slabForm β a' b')]
  exact congrArg₂ (· * ·) (slab_integral β a b) (slab_integral β a' b')

theorem integrable_slabForm_two (β : ℝ) (a b a' b' : C(SliceConfig N L, ℝ)) :
    Integrable (fun x : SLink n L → SUN N × SUN N => slabForm β a b (fun i => (x i).1) * slabForm β a' b' (fun i => (x i).2))
      (Measure.pi fun _ : SLink n L => (sunHaar N).prod (sunHaar N)) :=
  (((continuous_slabForm β a b).comp (by fun_prop)).mul
    ((continuous_slabForm β a' b').comp (by fun_prop))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_four {α : Type*} [MeasurableSpace α] {m : Measure α} {f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Integrable f₁ m)
    (h₂ : Integrable f₂ m) (h₃ : Integrable f₃ m) (h₄ : Integrable f₄ m) :
    ∫ x, ((f₁ x - f₂ x) - (f₃ x - f₄ x)) ∂m = (∫ x, f₁ x ∂m - ∫ x, f₂ x ∂m) - (∫ x, f₃ x ∂m - ∫ x, f₄ x ∂m) :=
  (integral_sub (h₁.sub h₂) (h₃.sub h₄)).trans (congrArg₂ (· - ·) (integral_sub h₁ h₂) (integral_sub h₃ h₄))

/-- The antisymmetric function of two copies on the first and the last slice. -/
noncomputable def twist (ω h : C(SliceConfig N L, ℝ)) (x : SLink n L → SUN N × SUN N) : ℝ :=
  (ω (slabSlice (fun i => (x i).1) 0) * h (slabSlice (fun i => (x i).2) 0) -
      h (slabSlice (fun i => (x i).1) 0) * ω (slabSlice (fun i => (x i).2) 0)) *
    (ω (slabSlice (fun i => (x i).1) (Fin.last n)) * h (slabSlice (fun i => (x i).2) (Fin.last n)) -
      h (slabSlice (fun i => (x i).1) (Fin.last n)) * ω (slabSlice (fun i => (x i).2) (Fin.last n)))

theorem prod_dw (β : ℝ) (x : SLink n L → SUN N × SUN N) :
    ∏ p : SCell n L, dw (slabWeight N β) p x =
      (∏ p : SCell n L, slabWeight N β p fun i => (x i).1) * ∏ p : SCell n L, slabWeight N β p fun i => (x i).2 := by
  unfold dw
  exact Finset.prod_mul_distrib

/-- The integral of the antisymmetric function. -/
theorem integral_twist (β : ℝ) (ω h : C(SliceConfig N L, ℝ)) :
    ∫ x, twist (n := n) ω h x * ∏ p : SCell n L, dw (slabWeight N β) p x
        ∂(Measure.pi fun _ : SLink n L => (sunHaar N).prod (sunHaar N)) =
      2 * (chainZ (sliceHaar N L) (transferKernel N L β) n ω ω * chainZ (sliceHaar N L) (transferKernel N L β) n h h -
        chainZ (sliceHaar N L) (transferKernel N L β) n ω h * chainZ (sliceHaar N L) (transferKernel N L β) n h ω) := by
  have e : ∀ x : SLink n L → SUN N × SUN N, twist (n := n) ω h x * ∏ p : SCell n L, dw (slabWeight N β) p x =
      (slabForm β ω ω (fun i => (x i).1) * slabForm β h h (fun i => (x i).2) -
        slabForm β ω h (fun i => (x i).1) * slabForm β h ω (fun i => (x i).2)) -
      (slabForm β h ω (fun i => (x i).1) * slabForm β ω h (fun i => (x i).2) -
        slabForm β h h (fun i => (x i).1) * slabForm β ω ω (fun i => (x i).2)) := fun x => by
    rw [prod_dw]
    unfold twist slabForm
    ring
  simp only [e]
  refine (integral_four (integrable_slabForm_two β ω ω h h) (integrable_slabForm_two β ω h h ω)
    (integrable_slabForm_two β h ω ω h) (integrable_slabForm_two β h h ω ω)).trans ?_
  rw [integral_slabForm_two, integral_slabForm_two, integral_slabForm_two, integral_slabForm_two]
  ring

/-- The spatial links of the slice at the time `t`. -/
def sliceLinks (t : Fin (n + 1)) : Finset (SLink n L) :=
  Finset.univ.image fun a : SliceSite L × Fin 3 => Sum.inl (t, a.1, a.2)

theorem mem_sliceLinks (t : Fin (n + 1)) (y : SliceSite L) (i : Fin 3) :
    (Sum.inl (t, y, i) : SLink n L) ∈ sliceLinks t := Finset.mem_image.2 ⟨(y, i), Finset.mem_univ _, rfl⟩

/-- **The antisymmetric function changes sign** when the copies are exchanged on the first slice and not on the last. -/
theorem twist_swap (ω h : C(SliceConfig N L, ℝ)) (C : Finset (SLink n L)) (h0 : sliceLinks 0 ⊆ C)
    (h1 : Disjoint C (sliceLinks (Fin.last n))) (x : SLink n L → SUN N × SUN N) :
    twist ω h (swapOn C x) = -twist ω h x := by
  have a1 : slabSlice (fun i => (swapOn C x i).1) 0 = slabSlice (fun i => (x i).2) 0 := by
    funext y i; simp [slabSlice, swapOn, h0 (mem_sliceLinks 0 y i)]
  have a2 : slabSlice (fun i => (swapOn C x i).2) 0 = slabSlice (fun i => (x i).1) 0 := by
    funext y i; simp [slabSlice, swapOn, h0 (mem_sliceLinks 0 y i)]
  have hn : ∀ y i, (Sum.inl (Fin.last n, y, i) : SLink n L) ∉ C := fun y i hC =>
    Finset.disjoint_left.1 h1 hC (mem_sliceLinks _ y i)
  have b1 : slabSlice (fun i => (swapOn C x i).1) (Fin.last n) = slabSlice (fun i => (x i).1) (Fin.last n) := by
    funext y i; simp [slabSlice, swapOn, hn y i]
  have b2 : slabSlice (fun i => (swapOn C x i).2) (Fin.last n) = slabSlice (fun i => (x i).2) (Fin.last n) := by
    funext y i; simp [slabSlice, swapOn, hn y i]
  unfold twist
  rw [a1, a2, b1, b2]
  ring

theorem continuous_twist (ω h : C(SliceConfig N L, ℝ)) : Continuous (twist (n := n) ω h) := by
  have c1 : ∀ t : Fin (n + 1), Continuous fun x : SLink n L → SUN N × SUN N => slabSlice (fun i => (x i).1) t := fun t =>
    (continuous_slabSlice t).comp (f := fun (x : SLink n L → SUN N × SUN N) i => (x i).1) (by fun_prop)
  have c2 : ∀ t : Fin (n + 1), Continuous fun x : SLink n L → SUN N × SUN N => slabSlice (fun i => (x i).2) t := fun t =>
    (continuous_slabSlice t).comp (f := fun (x : SLink n L → SUN N × SUN N) i => (x i).2) (by fun_prop)
  unfold twist
  exact (((ω.continuous.comp (c1 _)).mul (h.continuous.comp (c2 _))).sub
    ((h.continuous.comp (c1 _)).mul (ω.continuous.comp (c2 _)))).mul
      (((ω.continuous.comp (c1 _)).mul (h.continuous.comp (c2 _))).sub ((h.continuous.comp (c1 _)).mul (ω.continuous.comp (c2 _))))

theorem abs_twist_le (ω h : C(SliceConfig N L, ℝ)) (x : SLink n L → SUN N × SUN N) :
    |twist ω h x| ≤ (2 * (‖ω‖ * ‖h‖)) ^ 2 := by
  have h1 : ∀ U V : SliceConfig N L, |ω U * h V - h U * ω V| ≤ 2 * (‖ω‖ * ‖h‖) := fun U V => by
    have a1 : |ω U * h V| ≤ ‖ω‖ * ‖h‖ := by
      rw [abs_mul]
      exact mul_le_mul (ω.norm_coe_le_norm U) (h.norm_coe_le_norm V) (abs_nonneg _) (norm_nonneg _)
    have a2 : |h U * ω V| ≤ ‖ω‖ * ‖h‖ := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul (ω.norm_coe_le_norm V) (h.norm_coe_le_norm U) (abs_nonneg _) (norm_nonneg _)
    have a3 := abs_sub (ω U * h V) (h U * ω V)
    linarith
  unfold twist
  rw [abs_mul, sq]
  exact mul_le_mul (h1 _ _) (h1 _ _) (abs_nonneg _) (by positivity)

/-- The rate: `40` neighbouring cells, each worth `1 - e^{-4β}`. -/
noncomputable def rate (β : ℝ) : ℝ := 40 * (1 - Real.exp (-(4 * β)))

theorem rate_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ rate β := by
  have : Real.exp (-(4 * β)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  unfold rate
  linarith

/-- **The second eigenvalue decays at a rate that does not depend on the volume.** -/
theorem eigen_pow_le (N L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) {lam κ : ℝ} {Ω η : L2 (sliceHaar N L)} (hl : 0 < lam)
    (hκ : 0 < κ) (hΩ1 : ‖Ω‖ = 1) (hη1 : ‖η‖ = 1) (hΩ : transfer N L β Ω = lam • Ω) (hη : transfer N L β η = κ • η)
    (ho : inner ℝ Ω η = 0) (hle : ∀ g, ‖transfer N L β g‖ ≤ lam * ‖g‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, (κ / lam) ^ (k + 1) ≤ C * ((k + 1 : ℕ) * rate β ^ (k + 1)) := by
  obtain ⟨ω, hω, hωe⟩ := exists_continuous_eigen (sliceHaar N L) (transferKernel N L β) hl.ne' hΩ
  obtain ⟨h, hh, hhe⟩ := exists_continuous_eigen (sliceHaar N L) (transferKernel N L β) hκ.ne' hη
  have i1 : ∫ x, ω x * ω x ∂sliceHaar N L = 1 := by
    rw [← inner_cls, hω, real_inner_self_eq_norm_sq, hΩ1]; norm_num
  have i2 : ∫ x, h x * h x ∂sliceHaar N L = 1 := by
    rw [← inner_cls, hh, real_inner_self_eq_norm_sq, hη1]; norm_num
  have i3 : ∫ x, ω x * h x ∂sliceHaar N L = 0 := by rw [← inner_cls, hω, hh, ho]
  set M := (2 * (‖ω‖ * ‖h‖)) ^ 2 with hM
  set S := Fintype.card (SliceSite L) with hS
  have hr := rate_nonneg hβ
  refine ⟨M * (S * 9), by positivity, fun k => ?_⟩
  have hJ : ∫ x, twist (n := k + 1) ω h x * ∏ p : SCell (k + 1) L, dw (slabWeight N β) p x
      ∂(Measure.pi fun _ : SLink (k + 1) L => (sunHaar N).prod (sunHaar N)) = 2 * (lam ^ (k + 1) * κ ^ (k + 1)) := by
    rw [integral_twist, chainZ_eigen _ _ _ ω hωe, chainZ_eigen _ _ _ h hhe, chainZ_eigen _ _ _ ω hhe, i1, i2, i3]
    ring
  have hW : ∫ x, ∏ p : SCell (k + 1) L, dw (slabWeight N β) p x
      ∂(Measure.pi fun _ : SLink (k + 1) L => (sunHaar N).prod (sunHaar N)) ≤ lam ^ (k + 1) * lam ^ (k + 1) := by
    have h1 : ∀ x : SLink (k + 1) L → SUN N × SUN N, ∏ p : SCell (k + 1) L, dw (slabWeight N β) p x =
        slabForm β 1 1 (fun i => (x i).1) * slabForm β 1 1 (fun i => (x i).2) := fun x => by
      rw [prod_dw]; simp [slabForm]
    simp only [h1]
    rw [integral_slabForm_two]
    have h2 := chainZ_one_le (sliceHaar N L) (transferKernel N L β) hl.le hle (k + 1)
    have h3 : 0 ≤ chainZ (sliceHaar N L) (transferKernel N L β) (k + 1) 1 1 := by
      unfold chainZ
      exact integral_nonneg fun u => mul_nonneg (by simp) (Finset.prod_nonneg fun t _ => (transferKernel_pos β _ _).le)
    exact mul_le_mul h2 h2 h3 (by positivity)
  have hb := swap_bound (sunHaar N) (slabWeight_local (n := k + 1) (L := L) N hβ) (Real.exp_le_one_iff.2 (by linarith))
    (S₀ := sliceLinks 0) (S₁ := sliceLinks (Fin.last (k + 1))) level
    (fun i hi => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hi; rfl) (k := k)
    (fun i hi => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hi; exact le_of_eq rfl)
    level_cell card_cells_le (continuous_twist ω h).measurable (abs_twist_le ω h) (twist_swap ω h)
  rw [hJ, abs_of_pos (by positivity)] at hb
  have hcard : Fintype.card (SCell (k + 1) L) = (k + 1) * (S * 9) := by
    simp [SCell, Kind, hS, Fintype.card_prod, Fintype.card_sum]
  have hc2 : 1 - Real.exp (-(2 * β)) ^ 2 = 1 - Real.exp (-(4 * β)) := by
    rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hq : 0 ≤ 1 - Real.exp (-(4 * β)) := by
    have : Real.exp (-(4 * β)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  rw [hcard, hc2] at hb
  set q := 1 - Real.exp (-(4 * β)) with hqdef
  have hP : 0 ≤ M * (((k + 1) * (S * 9) * 40 ^ k : ℕ) : ℝ) * q ^ (k + 1) := by positivity
  have hb2 : 2 * (lam ^ (k + 1) * κ ^ (k + 1)) ≤
      M * (((k + 1) * (S * 9) * 40 ^ k : ℕ) : ℝ) * q ^ (k + 1) * (lam ^ (k + 1) * lam ^ (k + 1)) :=
    hb.trans (mul_le_mul_of_nonneg_left hW hP)
  have hlp : 0 < lam ^ (k + 1) := pow_pos hl _
  have hb3 : 2 * κ ^ (k + 1) ≤ M * (((k + 1) * (S * 9) * 40 ^ k : ℕ) : ℝ) * q ^ (k + 1) * lam ^ (k + 1) := by
    refine le_of_mul_le_mul_left ?_ hlp
    calc lam ^ (k + 1) * (2 * κ ^ (k + 1)) = 2 * (lam ^ (k + 1) * κ ^ (k + 1)) := by ring
      _ ≤ _ := hb2
      _ = _ := by ring
  rw [div_pow, div_le_iff₀ hlp]
  have hrate : rate β ^ (k + 1) = 40 * 40 ^ k * q ^ (k + 1) := by
    unfold rate; rw [mul_pow, pow_succ (40 : ℝ) k]; ring
  have hX : 0 ≤ M * (((k + 1) * (S * 9) * 40 ^ k : ℕ) : ℝ) * q ^ (k + 1) * lam ^ (k + 1) := mul_nonneg hP hlp.le
  calc κ ^ (k + 1) ≤ M * (((k + 1) * (S * 9) * 40 ^ k : ℕ) : ℝ) * q ^ (k + 1) * lam ^ (k + 1) := by
        linarith [pow_pos hκ (k + 1)]
    _ ≤ 40 * (M * (((k + 1) * (S * 9) * 40 ^ k : ℕ) : ℝ) * q ^ (k + 1) * lam ^ (k + 1)) := by linarith
    _ = M * (S * 9) * ((k + 1 : ℕ) * rate β ^ (k + 1)) * lam ^ (k + 1) := by
        rw [hrate]; push_cast; ring

/-- **The ratio of the transfer operator is at most `40 (1 - e^{-4β})` at every side of the lattice.** -/
theorem transfer_hasRatio_rate (N L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) : HasRatio (transfer N L β) (rate β) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨r₀, -, hr₀, lam, Ω, hl, hΩ1, hΩ, hf⟩ := transfer_hasRatio N L hβ
  refine hasRatio_of_eigen (transfer_compact N L β) (transfer_symm N L β) (transfer_nonneg N L hβ) hl hr₀ (rate_nonneg hβ)
    hΩ1 hΩ hf fun κ η hκ hη1 hη ho => ?_
  obtain ⟨C, hC, hb⟩ := eigen_pow_le N L hβ hl hκ hΩ1 hη1 hΩ hη ho
    (norm_le_of_ratio (transfer_symm N L β) hl hr₀.le hΩ1 hΩ hf)
  by_contra hcon
  push Not at hcon
  set ρ := κ / lam with hρ
  have hρ0 : 0 < ρ := div_pos hκ hl
  have hlt : rate β < ρ := by rwa [hρ, lt_div_iff₀ hl]
  set s := rate β / ρ with hs
  have hs0 : 0 ≤ s := div_nonneg (rate_nonneg hβ) hρ0.le
  have hs1 : s < 1 := (div_lt_one hρ0).2 hlt
  have ht : Tendsto (fun k : ℕ => C * (((k + 1 : ℕ) : ℝ) * s ^ (k + 1))) atTop (𝓝 0) := by
    have h1 := ((tendsto_self_mul_const_pow_of_lt_one hs0 hs1).comp (tendsto_add_atTop_nat 1)).const_mul C
    simpa using h1
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds one_pos)).exists
  have h2 := hb k
  have h3 : rate β ^ (k + 1) = s ^ (k + 1) * ρ ^ (k + 1) := by
    rw [← mul_pow, hs, div_mul_cancel₀ _ hρ0.ne']
  rw [h3] at h2
  have h4 : 0 < ρ ^ (k + 1) := pow_pos hρ0 _
  have h5 : 1 * ρ ^ (k + 1) ≤ C * (((k + 1 : ℕ) : ℝ) * s ^ (k + 1)) * ρ ^ (k + 1) := by linarith
  linarith [le_of_mul_le_mul_right h5 h4]

/-- **The uniform gap from the rate.** -/
theorem uniformGap_of_rate (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (h : rate β < 1) : UniformGap N β := by
  have hm : max (rate β) (1 / 2) < 1 := max_lt h (by norm_num)
  have hp : 0 < max (rate β) (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  refine ⟨-Real.log (max (rate β) (1 / 2)), neg_pos.2 (Real.log_neg hp hm), 0, fun L _ _ => ?_⟩
  rw [neg_neg, Real.exp_log hp]
  exact (transfer_hasRatio_rate N L hβ).mono (le_max_left _ _)

/-- **The lattice mass gap of 4D `SU(N)` Wilson theory at small coupling, uniform in the volume**: `UniformGap N β` for every
`N` and every `0 ≤ β ≤ 1/160`. -/
theorem uniformGap_small (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 1 / 160) : UniformGap N β := by
  refine uniformGap_of_rate N hβ ?_
  rcases hβ.eq_or_lt with h0 | h0
  · rw [← h0]; simp [rate]
  · have h1 := Real.add_one_lt_exp (x := -(4 * β)) (by linarith)
    unfold rate
    linarith

end RH.TransferOperator
