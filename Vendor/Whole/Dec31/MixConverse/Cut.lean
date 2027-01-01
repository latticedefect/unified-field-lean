import Vendor.Whole.Dec30.EinsteinLimit.Only

/-!
# Cutting a state and letting it move: the two in either order

A smooth factor `G` of the positions, with a small gradient, against the Hamiltonian of the lattice. First file of the converse for mixtures.

* `comm`: `⟪G A, H B⟫ − ⟪H A, G B⟫` has only the products of the gradient of `G` with those of `A` and `B`; the bonds and `G ∇A·∇B` cancel.
* `C_le`: those products, when the gradient of `G` is at most `p ϑ`.
* `far_en`: the kinetic energy of `F` where `ϑ ≠ 0` is small when `ϑ F` is small and `H F` is bounded (`energy_far` for a general cut-off).

Used by name: `Fac.isForm`, `Fac.comp_mulF`, `Fac.inner_int`, `Fac.re_cross_ge`, `green_two_core`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.MixConverse

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit RH.GravityLaw.EinsteinLimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate BoundedContinuousFunction

variable {N : ℕ} {G : (Fin N → ℂ) → ℝ} {K : ℝ}

theorem int2 (A B : Core N) (k l : Comp N) {g : (Fin N → ℍ) → ℝ} (hg : Continuous g) {c : ℝ} (hc : ∀ z, |g z| ≤ c) : Integrable (fun z => (g z : ℂ) * (conj (comp A.1 k z) * comp B.1 l z)) (muN N) :=
  ((IsCore.memc A.2 k).star.integrable_mul (IsCore.memc B.2 l)).bdd_mul (c := c) (f := fun z => ((g z : ℝ) : ℂ)) (Complex.continuous_ofReal.comp hg).aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Complex.norm_real]; exact hc z)

theorem cont_G (hG : Fac G K) : Continuous fun z : Fin N → ℍ => G (cz z) := hG.smooth.continuousOn.comp_continuous ManyPoints.continuous_cz cz_mem

/-- The products of the gradients at the point `i`. -/
def dot (A B : Core N) (i : Fin N) (z : Fin N → ℍ) : ℂ := conj (comp A.1 (some (i, true)) z) * comp B.1 (some (i, true)) z + conj (comp A.1 (some (i, false)) z) * comp B.1 (some (i, false)) z

theorem int_dot (hG : Fac G K) (A B : Core N) (i : Fin N) : Integrable (fun z => (G (cz z) : ℂ) * dot A B i z) (muN N) := by
  refine ((int2 A B (some (i, true)) (some (i, true)) (cont_G hG) hG.bd).add (int2 A B (some (i, false)) (some (i, false)) (cont_G hG) hG.bd)).congr (ae_of_all _ fun z => ?_)
  simp only [Pi.add_apply, dot]; ring

theorem int_cross (hG : Fac G K) (A B : Core N) (i : Fin N) : Integrable (fun z => conj (A.1 (cz z)) * Fac.cross G B i z) (muN N) := by
  refine ((int2 A B none (some (i, true)) (hG.continuous_gc (some (i, true))) (hG.abs_gc_le _)).add (int2 A B none (some (i, false)) (hG.continuous_gc (some (i, false))) (hG.abs_gc_le _))).congr (ae_of_all _ fun z => ?_)
  simp only [Pi.add_apply, Fac.cross]
  show _ * (conj (A.1 (cz z)) * _) + _ * (conj (A.1 (cz z)) * _) = _
  ring

/-- The gradient of the factor against that of `B`. -/
def CC (G : (Fin N → ℂ) → ℝ) (A B : Core N) : ℂ := ∑ i, ∫ z, conj (A.1 (cz z)) * Fac.cross G B i z ∂muN N

/-- The part of the form that is symmetric. -/
def SS (G : (Fin N → ℂ) → ℝ) (ε : ℝ) (A B : Core N) : ℂ := ∑ i, ∫ z, (G (cz z) : ℂ) * dot A B i z ∂muN N + (ε : ℂ) * ∑ j, ∫ z, ((G (cz z) * ManyPoints.gap j z ^ 2 : ℝ) : ℂ) * (conj (A.1 (cz z)) * B.1 (cz z)) ∂muN N

theorem SS_conj (ε : ℝ) (A B : Core N) : conj (SS G ε B A) = SS G ε A B := by
  simp only [SS, map_add, map_mul, map_sum, Complex.conj_ofReal, ← integral_conj]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [dot, map_mul, map_add, Complex.conj_ofReal, Complex.conj_conj]; ring
  · congr 1
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring

theorem ham2 (hG : Fac G K) (ε : ℝ) (A B : Core N) {M : HN N} (hM : (M : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (G (cz z) : ℂ) * A.1 (cz z)) :
    ⟪M, hamF ε B⟫_ℂ = SS G ε A B + CC G A B := by
  have hf := hG.isForm A
  have e0 : M = (hf.memc none).toLp _ := Lp.ext (hM.trans (hf.memc none).coeFn_toLp.symm)
  have h1 : ∀ i, ⟪M, lv i B⟫_ℂ = ∫ z, (G (cz z) : ℂ) * dot A B i z ∂muN N + ∫ z, conj (A.1 (cz z)) * Fac.cross G B i z ∂muN N := fun i => by
    obtain ⟨a1, b1⟩ := Fac.inner_int (hf.memc (some (i, true))).coeFn_toLp (cv_ae (some (i, true)) B)
    obtain ⟨a2, b2⟩ := Fac.inner_int (hf.memc (some (i, false))).coeFn_toLp (cv_ae (some (i, false)) B)
    rw [e0, green_two_core i hf B, a1, a2, ← integral_add b1 b2, ← integral_add (int_dot hG A B i) (int_cross hG A B i)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hG.comp_mulF (IsCore.c1 A.2), Fac.cross, dot, map_add, map_mul, Complex.conj_ofReal]
    ring
  have h2 : ∀ j, ⟪M, RootIILimit.bv B j⟫_ℂ = ∫ z, ((G (cz z) * ManyPoints.gap j z ^ 2 : ℝ) : ℂ) * (conj (A.1 (cz z)) * B.1 (cz z)) ∂muN N := fun j => by
    rw [(Fac.inner_int hM (bv_ae B j)).1]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [map_mul, Complex.conj_ofReal]
    push_cast; ring
  rw [hamF, inner_add_right, inner_smul_right, inner_sum, inner_sum, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_add_distrib, SS, CC]
  ring

/-- **The commutator of a factor with the Hamiltonian.** -/
theorem comm (hG : Fac G K) (ε : ℝ) (A B : Core N) {MA MB : HN N} (hA : (MA : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (G (cz z) : ℂ) * A.1 (cz z))
    (hB : (MB : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (G (cz z) : ℂ) * B.1 (cz z)) : ⟪MA, hamF ε B⟫_ℂ - ⟪hamF ε A, MB⟫_ℂ = CC G A B - conj (CC G B A) := by
  rw [ham2 hG ε A B hA, ← inner_conj_symm (hamF ε A) MB, ham2 hG ε B A hB, map_add, SS_conj]; ring

/-- The products of the gradients, when that of the factor is at most `p ϑ`. The two squares are free to be split. -/
theorem C_le (hG : Fac G K) {ϑ : (Fin N → ℍ) → ℝ} {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 < lam) (h0 : ∀ z, 0 ≤ ϑ z) (hgc : ∀ k z, |Fac.gc G k z| ≤ p * ϑ z) (A B : Core N) {a b : (Fin N → ℍ) → ℝ}
    (ha : Integrable a (muN N)) (hb : Integrable b (muN N)) (hab : ∀ z, 2 * (‖A.1 (cz z)‖ * ϑ z * √(∑ i, grad2 B i z)) ≤ lam * a z + b z / lam) :
    ‖CC G A B‖ ≤ p * √(2 * N) / 2 * (lam * ∫ z, a z ∂muN N + (∫ z, b z ∂muN N) / lam) := by
  rw [CC, ← integral_finsetSum _ fun i _ => int_cross hG A B i, ← integral_const_mul, ← integral_div, ← integral_add (ha.const_mul _) (hb.div_const _), ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (ae_of_all _ fun z => norm_nonneg _) (((ha.const_mul _).add (hb.div_const _)).const_mul _) (ae_of_all _ fun z => ?_))
  simp only
  have h1 : ∀ i, ‖Fac.cross G B i z‖ ≤ p * ϑ z * (√2 * √(grad2 B i z)) := fun i => by
    have a1 := hgc (some (i, true)) z
    have a2 := hgc (some (i, false)) z
    have a3 : ‖comp B.1 (some (i, true)) z‖ + ‖comp B.1 (some (i, false)) z‖ ≤ √2 * √(grad2 B i z) := by
      rw [← Real.sqrt_mul (by norm_num)]
      refine Real.le_sqrt_of_sq_le ?_
      unfold grad2
      nlinarith [sq_nonneg (‖comp B.1 (some (i, true)) z‖ - ‖comp B.1 (some (i, false)) z‖)]
    calc _ ≤ |Fac.gc G (some (i, true)) z| * ‖comp B.1 (some (i, true)) z‖ + |Fac.gc G (some (i, false)) z| * ‖comp B.1 (some (i, false)) z‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]; rfl
      _ ≤ p * ϑ z * ‖comp B.1 (some (i, true)) z‖ + p * ϑ z * ‖comp B.1 (some (i, false)) z‖ := by gcongr
      _ = p * ϑ z * (‖comp B.1 (some (i, true)) z‖ + ‖comp B.1 (some (i, false)) z‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a3 (mul_nonneg hp (h0 z))
  have h2 : ∑ i, √(grad2 B i z) ≤ √N * √(∑ i, grad2 B i z) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg N)]
    refine Real.le_sqrt_of_sq_le ?_
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => √(grad2 B j z))
    simpa only [Finset.card_univ, Fintype.card_fin, Real.sq_sqrt (Fac.grad2_nonneg B _ z)] using this
  have h3 : √(2 * N) = √2 * √(N : ℝ) := Real.sqrt_mul (by norm_num) _
  have hq : 0 ≤ p * √(2 * N) / 2 := by positivity
  rw [← Finset.mul_sum, norm_mul, RCLike.norm_conj]
  calc _ ≤ ‖A.1 (cz z)‖ * ∑ i, p * ϑ z * (√2 * √(grad2 B i z)) := mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h1 i)) (norm_nonneg _)
    _ = ‖A.1 (cz z)‖ * (p * ϑ z * √2) * ∑ i, √(grad2 B i z) := by rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ‖A.1 (cz z)‖ * (p * ϑ z * √2) * (√N * √(∑ i, grad2 B i z)) := mul_le_mul_of_nonneg_left h2 (mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hp (h0 z)) (Real.sqrt_nonneg _)))
    _ = p * √(2 * N) / 2 * (2 * (‖A.1 (cz z)‖ * ϑ z * √(∑ i, grad2 B i z))) := by rw [h3]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hab z) hq

/-- **The kinetic energy where a cut-off lives.** -/
theorem far_en {T : (Fin N → ℂ) → ℝ} (hT : Fac T K) {ϑ : (Fin N → ℍ) → ℝ} {Q ε : ℝ} (hε : 0 ≤ ε) (hϑ : ∀ z, T (cz z) = ϑ z ^ 2) (hg : ∀ (k : Comp N) (z : Fin N → ℍ), ∃ g : ℝ, |g| ≤ Q ∧ Fac.gc T k z = 2 * ϑ z * g) (F : Core N)
    {M : HN N} (hM : (M : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (T (cz z) : ℂ) * F.1 (cz z)) :
    ∑ i, ∫ z, ϑ z ^ 2 * grad2 F i z ∂muN N ≤ 2 * (‖M‖ * ‖hamF ε F‖ + N * (4 * Q ^ 2 * ‖cv none F‖ ^ 2)) := by
  have e1 := congrArg Complex.re (hT.ham ε F hM)
  rw [Complex.add_re, Complex.ofReal_re, Complex.re_sum] at e1
  simp only [hϑ] at e1
  have e3 : (⟪M, hamF ε F⟫_ℂ).re ≤ ‖M‖ * ‖hamF ε F‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have c0 : 0 ≤ ∫ z, ϑ z ^ 2 * (coupling z * ‖F.1 (cz z)‖ ^ 2) ∂muN N := integral_nonneg fun z => mul_nonneg (sq_nonneg _) (VF_nonneg F z)
  obtain ⟨n1, j1⟩ := norm_sq_int (cv_ae none F)
  have e6 : ∀ i, -(1 / 2 * ∫ z, ϑ z ^ 2 * grad2 F i z ∂muN N + 4 * Q ^ 2 * ‖cv none F‖ ^ 2) ≤ (∫ z, conj (F.1 (cz z)) * Fac.cross T F i z ∂muN N).re := fun i => by
    have k1 : Integrable (fun z => ϑ z ^ 2 * grad2 F i z) (muN N) := by simpa only [hϑ] using hT.integrable_mul (Fac.integrable_grad2 F i)
    have j2 : Integrable (fun z => ‖F.1 (cz z)‖ ^ 2) (muN N) := j1
    have k2 : -(1 / 2 * ∫ z, ϑ z ^ 2 * grad2 F i z ∂muN N + 4 * Q ^ 2 * ‖cv none F‖ ^ 2) = ∫ z, -(1 / 2 * (ϑ z ^ 2 * grad2 F i z) + 4 * Q ^ 2 * ‖F.1 (cz z)‖ ^ 2) ∂muN N := by
      rw [integral_neg, integral_add (k1.const_mul _) (j2.const_mul _), integral_const_mul, integral_const_mul, n1]; rfl
    have k3 : (∫ z, conj (F.1 (cz z)) * Fac.cross T F i z ∂muN N).re = ∫ z, (conj (F.1 (cz z)) * Fac.cross T F i z).re ∂muN N := (integral_re (hT.integrable_cross F i)).symm
    rw [k2, k3]
    exact integral_mono ((k1.const_mul _).add (j2.const_mul _)).neg (hT.integrable_cross F i).re fun z => Fac.re_cross_ge F i z fun k => hg k z
  have e7 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => e6 i
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e7
  have e10 := mul_nonneg hε c0
  linarith

/-! ## Two slow curves and a factor -/

/-- A bounded real factor can go to the other side. -/
theorem mul_side {w : (Fin N → ℍ) →ᵇ ℂ} (hw : ∀ z, conj (w z) = w z) (a b : HN N) : ⟪a, mulOp w b⟫_ℂ = ⟪mulOp w a, b⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_ae w a, mulOp_ae w b] with z h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, map_mul, hw]; ring

theorem mul_le_one {w : (Fin N → ℍ) →ᵇ ℂ} (hw : ∀ z, ‖w z‖ ≤ 1) (a : HN N) : ‖mulOp w a‖ ≤ ‖a‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [mulOp_ae w a] with z h
  rw [h, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hw z)

section curves
variable {n : ℕ} {κ : Type*} {T : WaveSystem κ} {L ħ σ τ : ℝ} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {x y : HN (n + 1)} {k μ μ' s η E : ℝ} {A A' B B' : ℝ → Core (n + 1)}

/-- **The product of two slow curves with a factor between them moves only by the commutator.** -/
theorem slow_pair (hA : Slow T L ħ n σ τ V y k μ s η E A A') (hB : Slow T L ħ n σ τ V x k μ' s η E B B') (hr : ∀ t, 0 ≤ rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t) {G : (Fin (n + 1) → ℂ) → ℝ} (hG : Fac G K)
    {w : (Fin (n + 1) → ℍ) →ᵇ ℂ} (hwG : ∀ z, w z = (G (cz z) : ℂ)) (hw1 : ∀ z, ‖w z‖ ≤ 1) {bd : ℝ → ℝ} (hbd : ContinuousOn bd (Icc σ τ))
    (hD : ∀ t ∈ Icc σ τ, rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t * (‖CC G (A t) (B t)‖ + ‖CC G (B t) (A t)‖) ≤ bd t) {t : ℝ} (ht : t ∈ Icc σ τ) :
    ‖⟪cv none (A t), mulOp w (cv none (B t))⟫_ℂ - ⟪cv none (A σ), mulOp w (cv none (B σ))⟫_ℂ‖ ≤ ∫ u in σ..t, (bd u + 2 * η) := by
  have hsub : Icc σ t ⊆ Icc σ τ := Icc_subset_Icc_right ht.2
  have hreal : ∀ z, conj (w z) = w z := fun z => by rw [hwG, Complex.conj_ofReal]
  obtain ⟨dA, cA'⟩ := hA.deriv (cv none)
  obtain ⟨dB, cB'⟩ := hB.deriv ((mulOp w : HN (n + 1) →L[ℂ] HN (n + 1)).toLinearMap ∘ₗ cv none)
  have cA : ContinuousOn (fun t => cv none (A t)) (Icc σ τ) := fun t ht => (dA t ht).continuousWithinAt
  have cB : ContinuousOn (fun t => mulOp w (cv none (B t))) (Icc σ τ) := fun t ht => (dB t ht).continuousWithinAt
  have d : ∀ u ∈ Icc σ τ, HasDerivWithinAt (fun t => ⟪cv none (A t), mulOp w (cv none (B t))⟫_ℂ) (⟪cv none (A u), mulOp w (cv none (B' u))⟫_ℂ + ⟪cv none (A' u), mulOp w (cv none (B u))⟫_ℂ) (Icc σ τ) u :=
    fun u hu => (dA u hu).inner ℂ (dB u hu)
  have hc : ContinuousOn (fun u => ⟪cv none (A u), mulOp w (cv none (B' u))⟫_ℂ + ⟪cv none (A' u), mulOp w (cv none (B u))⟫_ℂ) (Icc σ τ) := (cA.inner cB').add (cA'.inner cB)
  have hi : IntervalIntegrable (fun u => ⟪cv none (A u), mulOp w (cv none (B' u))⟫_ℂ + ⟪cv none (A' u), mulOp w (cv none (B u))⟫_ℂ) volume σ t := ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht.1]; exact hc.mono hsub)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (fun u hu => ((d u (hsub hu)).continuousWithinAt).mono hsub)
    (fun u hu => (d u (hsub (Ioo_subset_Icc_self hu))).hasDerivAt (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2))) hi]
  refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ fun u hu => ?_) (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le ht.1]; exact (hbd.mono hsub).add continuousOn_const))
  have hu : u ∈ Icc σ τ := hsub (Ioc_subset_Icc_self hu)
  obtain ⟨r, hrd⟩ : ∃ r, r = rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n u := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = lamN T (n + 1) 0 (eps (gRen (fun _ _ => 1) ħ) n u) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = eps (gRen (fun _ _ => 1) ħ) n u := ⟨_, rfl⟩
  have qA := hA.eqn u hu
  have qB := hB.eqn u hu
  have nA := hA.unit u hu
  have nB := hB.unit u hu
  have h1 := hD u hu
  have hr0 := hr u
  rw [← hl, ← hε, ← hrd] at qA qB
  rw [← hrd] at h1 hr0
  have aA : (mulOp w (cv none (A u)) : (Fin (n + 1) → ℍ) → ℂ) =ᵐ[muN (n + 1)] fun z => (G (cz z) : ℂ) * (A u).1 (cz z) := by
    filter_upwards [mulOp_ae w (cv none (A u)), cv_ae none (A u)] with z a b; rw [a, b, hwG]; rfl
  have aB : (mulOp w (cv none (B u)) : (Fin (n + 1) → ℍ) → ℂ) =ᵐ[muN (n + 1)] fun z => (G (cz z) : ℂ) * (B u).1 (cz z) := by
    filter_upwards [mulOp_ae w (cv none (B u)), cv_ae none (B u)] with z a b; rw [a, b, hwG]; rfl
  have hcm := comm hG ε (A u) (B u) aA aB
  obtain ⟨eA, heA⟩ : ∃ e, e = cv none (A' u) + (Complex.I * (r : ℂ)) • (hamF ε (A u) - (l : ℂ) • cv none (A u)) := ⟨_, rfl⟩
  obtain ⟨eB, heB⟩ : ∃ e, e = cv none (B' u) + (Complex.I * (r : ℂ)) • (hamF ε (B u) - (l : ℂ) • cv none (B u)) := ⟨_, rfl⟩
  rw [← heA] at qA
  rw [← heB] at qB
  have sA : cv none (A' u) = eA - (Complex.I * (r : ℂ)) • (hamF ε (A u) - (l : ℂ) • cv none (A u)) := by rw [heA]; abel
  have sB : cv none (B' u) = eB - (Complex.I * (r : ℂ)) • (hamF ε (B u) - (l : ℂ) • cv none (B u)) := by rw [heB]; abel
  have key : ⟪cv none (A u), mulOp w (cv none (B' u))⟫_ℂ + ⟪cv none (A' u), mulOp w (cv none (B u))⟫_ℂ =
      ⟪mulOp w (cv none (A u)), eB⟫_ℂ + ⟪eA, mulOp w (cv none (B u))⟫_ℂ - Complex.I * r * (CC G (A u) (B u) - conj (CC G (B u) (A u))) := by
    rw [mul_side hreal, sB, sA, ← hcm]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, map_mul, Complex.conj_I, Complex.conj_ofReal, mul_side hreal (cv none (A u)) (cv none (B u))]
    ring
  rw [key]
  have b1 : ‖⟪mulOp w (cv none (A u)), eB⟫_ℂ‖ ≤ η := (norm_inner_le_norm _ _).trans ((mul_le_mul ((mul_le_one hw1 _).trans nA) qB (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have b2 : ‖⟪eA, mulOp w (cv none (B u))⟫_ℂ‖ ≤ η := (norm_inner_le_norm _ _).trans ((mul_le_mul qA ((mul_le_one hw1 _).trans nB) (norm_nonneg _) ((norm_nonneg _).trans qA)).trans_eq (mul_one _))
  have b3 : ‖Complex.I * r * (CC G (A u) (B u) - conj (CC G (B u) (A u)))‖ ≤ bd u := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    refine le_trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq ?_) hr0) h1
    rw [RCLike.norm_conj]
  have := (norm_sub_le (⟪mulOp w (cv none (A u)), eB⟫_ℂ + ⟪eA, mulOp w (cv none (B u))⟫_ℂ) (Complex.I * r * (CC G (A u) (B u) - conj (CC G (B u) (A u))))).trans (add_le_add_left (norm_add_le _ _) _)
  linarith
end curves

end RH.GravityLaw.MixConverse

#print axioms RH.GravityLaw.MixConverse.comm
#print axioms RH.GravityLaw.MixConverse.far_en
#print axioms RH.GravityLaw.MixConverse.slow_pair
