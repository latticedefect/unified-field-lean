import Vendor.Whole.Dec30.EinsteinLimit.OnlyCurrentOne

/-!
# The current on the lattice

Move all points of the lattice by one motion of the half plane, cut off inside the table: the field `X = χ (α + β z)`, with a weight `h j` at the point `j`. Its operator is
`𝒳 F = ∑_j h_j (X(z_j)·∇_j F + ½ q(z_j) F)`, `q` the divergence of `X` for the area `dx dy/y²`. It is linear in the velocities.

* **`XF`**: the operator from the core to the state space. **`XF_anti`**: `⟪G, 𝒳 F⟫ = −⟪𝒳 G, F⟫`.
* **`XF_bonds`**: `2 Re ⟪∑ d² F, 𝒳 F⟫ = −∫ (∑_j h_j X(z_j)·∇_j ∑ d²) |F|²`. The bonds are not bounded on the table; `fderiv_cpl_le` bounds their derivative by `4C (N + ∑ d²)`, which is integrable against `|F|²`.
* **`XF_norm_le`**: `‖𝒳 F‖` is at most a constant times `H N (√energy + ‖F‖)`.

One point at a time is in `OnlyCurrentOne.lean`, the Laplacians are in `OnlyCurrentKin.lean`. The lemmas on the way are in the namespace `Current`.

Used by name: `integral_xj_anti` (`OnlyCurrentOne.lean`), `cv_ae` (`ManyPoints/Geometry.lean`), `memLp_coupling_core` (`ManyPoints/Coupled.lean`),
`fderiv_sB`, `dB_near`, `dB_far`, `bv_ae` (`RootIILimit/ConeBond.lean`), `grad_diag`, `two_cs` (`RootIILimit/ConeGrad.lean`), `contDiffOn_cpl` (`Dist.lean`), `fderiv_cpl_sum` (`Uniform.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate

open Current

variable {N : ℕ}

/-! ## 1. The operator on the state space -/

theorem memLp_xF {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) (h : Fin N → ℝ) (F : Core N) : MemLp (fun z => xF (vf χ α β) h F.1 (cz z)) 2 (muN N) := by
  simp only [xF_eq _ h (IsCore.c1 F.2)]
  exact memLp_finsetSum _ fun j _ => (memLp_xj (fld_vf hχ α β) F.2 j).const_mul _

/-- The first-order operator as a map to the state space. -/
def XF {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) (h : Fin N → ℝ) : Core N →ₗ[ℂ] HN N where
  toFun F := (memLp_xF hχ α β h F).toLp _
  map_add' F G := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun z => ?_)
    show xF _ h (F.1 + G.1) (cz z) = xF _ h F.1 (cz z) + xF _ h G.1 (cz z)
    simp only [xF]
    rw [fderiv_add (differentiableAt_up (IsCore.c1 F.2) z).differentiableAt (differentiableAt_up (IsCore.c1 G.2) z).differentiableAt, add_apply, Pi.add_apply]
    ring
  map_smul' a F := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun z => ?_)
    show xF _ h (a • F.1) (cz z) = a • xF _ h F.1 (cz z)
    simp only [xF]
    rw [fderiv_const_smul (differentiableAt_up (IsCore.c1 F.2) z).differentiableAt, smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring

theorem Current.XF_ae {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) (h : Fin N → ℝ) (F : Core N) : (XF hχ α β h F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ∑ j, (h j : ℂ) * xj (vf χ α β) j F.1 z := by
  filter_upwards [(memLp_xF hχ α β h F).coeFn_toLp] with z hz
  exact hz.trans (xF_eq _ h (IsCore.c1 F.2) z)

theorem Current.inner_ae {u v : HN N} {a b : (Fin N → ℍ) → ℂ} (hu : (u : (Fin N → ℍ) → ℂ) =ᵐ[muN N] a) (hv : (v : (Fin N → ℍ) → ℂ) =ᵐ[muN N] b) : ⟪u, v⟫_ℂ = ∫ z, conj (a z) * b z ∂muN N := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu, hv] with z h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

theorem Current.integrable_conj_mul {a b : (Fin N → ℍ) → ℂ} (ha : MemLp a 2 (muN N)) (hb : MemLp b 2 (muN N)) : Integrable (fun z => conj (a z) * b z) (muN N) := ha.star.integrable_mul hb

/-- **The operator of the field is antisymmetric.** -/
theorem XF_anti {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) (h : Fin N → ℝ) (F G : Core N) : ⟪cv none G, XF hχ α β h F⟫_ℂ = -⟪XF hχ α β h G, cv none F⟫_ℂ := by
  have hX := fld_vf hχ α β
  have i1 : ∀ j, Integrable (fun z => conj (G.1 (cz z)) * xj (vf χ α β) j F.1 z) (muN N) := fun j => integrable_conj_mul (IsCore.mem G.2) (memLp_xj hX F.2 j)
  have i2 : ∀ j, Integrable (fun z => conj (xj (vf χ α β) j G.1 z) * F.1 (cz z)) (muN N) := fun j => integrable_conj_mul (memLp_xj hX G.2 j) (IsCore.mem F.2)
  have e : ∀ z, conj (G.1 (cz z)) * ∑ j, (h j : ℂ) * xj (vf χ α β) j F.1 z + conj (∑ j, (h j : ℂ) * xj (vf χ α β) j G.1 z) * F.1 (cz z) =
      ∑ j, (h j : ℂ) * (conj (G.1 (cz z)) * xj (vf χ α β) j F.1 z + conj (xj (vf χ α β) j G.1 z) * F.1 (cz z)) := fun z => by
    rw [map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_ofReal]; ring
  have k1 : MemLp (fun z => ∑ j, (h j : ℂ) * xj (vf χ α β) j F.1 z) 2 (muN N) := memLp_finsetSum _ fun j _ => (memLp_xj hX F.2 j).const_mul _
  have k2 : MemLp (fun z => ∑ j, (h j : ℂ) * xj (vf χ α β) j G.1 z) 2 (muN N) := memLp_finsetSum _ fun j _ => (memLp_xj hX G.2 j).const_mul _
  refine eq_neg_of_add_eq_zero_left ?_
  rw [inner_ae (cv_ae none G) (XF_ae hχ α β h F), inner_ae (XF_ae hχ α β h G) (cv_ae none F)]
  refine (integral_add (integrable_conj_mul (IsCore.mem G.2) k1) (integrable_conj_mul k2 (IsCore.mem F.2))).symm.trans ?_
  have i3 : ∀ j, Integrable (fun z => (h j : ℂ) * (conj (G.1 (cz z)) * xj (vf χ α β) j F.1 z + conj (xj (vf χ α β) j G.1 z) * F.1 (cz z))) (muN N) := fun j => ((i1 j).add (i2 j)).const_mul _
  rw [integral_congr_ae (ae_of_all _ e), integral_finsetSum _ fun j _ => i3 j]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_const_mul]
  rw [integral_xj_anti hX (IsCore.c1 F.2) (IsCore.c1 G.2) j ((i1 j).add (i2 j)), mul_zero]

/-! ## 2. The bonds -/

theorem Current.fderiv_cpl_sB (z : Fin N → ℍ) (v : Fin N → ℂ) : fderiv ℝ cpl (cz z) v = ∑ l, fderiv ℝ (sB l) (cz z) v := by
  rw [fderiv_cpl_sum (cz_mem z)]
  exact Finset.sum_congr rfl fun l _ => (fderiv_sB l z v).symm

/-- The derivative of a bond when one point moves is at most `2 d` times the length of the motion. -/
theorem Current.fderiv_sB_le (l j : Fin N) (z : Fin N → ℍ) {v : ℂ} {C : ℝ} (h0 : 0 ≤ C) (h1 : |v.re / (z j).im| ≤ C) (h2 : |v.im / (z j).im| ≤ C) : |fderiv ℝ (sB l) (cz z) (Pi.single j v)| ≤ 4 * C * ManyPoints.gap l z := by
  have hy := (z j).im_pos
  have hg := gap_nonneg l z
  have e : fderiv ℝ (sB l) (cz z) (Pi.single j v) = dB l j 1 z * (v.re / (z j).im) + dB l j Complex.I z * (v.im / (z j).im) := by
    have e1 := split_one ((fderiv ℝ (sB l) (cz z)) ∘L (ContinuousLinearMap.single ℝ (fun _ : Fin N => ℂ) j)) v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply, smul_eq_mul] at e1
    rw [e1, dB, dB]
    field_simp
  by_cases hl : finRotate N l = l
  · have h3 : fderiv ℝ (sB l) (cz z) (Pi.single j v) = 0 := by rw [fderiv_sB, hl, grad_diag]; rfl
    rw [h3, abs_zero]; positivity
  by_cases hj : j = l ∨ j = finRotate N l
  · rw [e]
    refine (two_cs (s := 2 * C) (by positivity) (by positivity) (dB_near hl hj z) ?_).trans (le_of_eq (by ring))
    have := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    have := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
    nlinarith
  · push Not at hj
    rw [e, dB_far hj.1 hj.2, dB_far hj.1 hj.2]
    simp only [zero_mul, add_zero, abs_zero]; positivity

/-- **The derivative of the bonds along the field is at most a constant times `N + ∑ d²`.** -/
theorem Current.fderiv_cpl_le (j : Fin N) (z : Fin N → ℍ) {v : ℂ} {C : ℝ} (h0 : 0 ≤ C) (h1 : |v.re / (z j).im| ≤ C) (h2 : |v.im / (z j).im| ≤ C) :
    |fderiv ℝ cpl (cz z) (Pi.single j v)| ≤ 4 * C * (N + coupling z) := by
  rw [fderiv_cpl_sB]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h3 : (N : ℝ) + coupling z = ∑ l : Fin N, (1 + ManyPoints.gap l z ^ 2) := by rw [Finset.sum_add_distrib, coupling]; simp
  rw [h3, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => (fderiv_sB_le l j z h0 h1 h2).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  nlinarith [sq_nonneg (ManyPoints.gap l z - 1), sq_nonneg (ManyPoints.gap l z)]

/-- `∑ d²` with complex values. -/
def Current.cplC (ζ : Fin N → ℂ) : ℂ := (cpl ζ : ℂ)

theorem Current.contDiffOn_cplC : ContDiffOn ℝ 1 (cplC (N := N)) (upN N) := Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_cpl one_ne_zero)

/-- The operator on the bonds times a function. -/
theorem Current.xj_cpl (X : ℂ → ℂ) {F : (Fin N → ℂ) → ℂ} (hF : ContDiffOn ℝ 1 F (upN N)) (j : Fin N) (z : Fin N → ℍ) :
    xj X j (fun ζ => cplC ζ * F ζ) z = (coupling z : ℂ) * xj X j F z + ((fderiv ℝ cpl (cz z) (Pi.single j (X (z j))) : ℝ) : ℂ) * F (cz z) := by
  have h1 := differentiableAt_up (contDiffOn_cpl (N := N) (n := 1) one_ne_zero) z
  have h2 : HasFDerivAt cplC (Complex.ofRealCLM ∘L fderiv ℝ cpl (cz z)) (cz z) := Complex.ofRealCLM.hasFDerivAt.comp (cz z) h1
  have h3 := (h2.mul (differentiableAt_up hF z)).fderiv
  rw [xj_eq' X (contDiffOn_cplC.mul hF), xj_eq' X hF]
  rw [show fderiv ℝ (fun ζ => cplC ζ * F ζ) (cz z) = _ from h3]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, cplC, cpl_cz, Complex.ofRealCLM_apply]
  ring

theorem Current.sum_bv_ae (F : Core N) : ((∑ j, RootIILimit.bv F j : HN N) : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => (coupling z : ℂ) * F.1 (cz z) := by
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have h1 : ∀ᵐ z ∂muN N, ∀ j, (RootIILimit.bv F j : (Fin N → ℍ) → ℂ) z = ((ManyPoints.gap j z ^ 2 : ℝ) : ℂ) * F.1 (cz z) := ae_all_iff.2 fun j => bv_ae F j
  filter_upwards [h1] with z hz
  rw [Finset.sum_apply, Finset.sum_congr rfl fun j _ => hz j, ← Finset.sum_mul, coupling]
  push_cast; rfl

/-- The derivative of the bonds along the field at the point `j`, times `|F|²`, is integrable. -/
theorem Current.integrable_dcpl {X : ℂ → ℂ} {K : Set ℂ} (hX : Fld X K) (F : Core N) (j : Fin N) :
    Integrable (fun z => ((fderiv ℝ cpl (cz z) (Pi.single j (X (z j))) : ℝ) : ℂ) * (conj (F.1 (cz z)) * F.1 (cz z))) (muN N) := by
  obtain ⟨C, h0, h1, h2, -⟩ := hX.bounds
  have m1 := IsCore.mem F.2
  have m2 := memLp_coupling_core N F.2
  have i1 := ((integrable_conj_mul m1 m1).norm.const_mul (N : ℝ)).add (integrable_conj_mul m1 m2).norm
  have cF := continuous_F (IsCore.c1 F.2)
  have c1 : Continuous fun z : Fin N → ℍ => fderiv ℝ cpl (cz z) := ((contDiffOn_cpl (n := 1) one_ne_zero).continuousOn_fderiv_of_isOpen isOpen_upN le_rfl).comp_continuous continuous_cz cz_mem
  have c2 : Continuous fun z : Fin N → ℍ => (Pi.single j (X (z j)) : Fin N → ℂ) :=
    (ContinuousLinearMap.single ℝ (fun _ : Fin N => ℂ) j).continuous.comp (hX.smooth.continuous.comp (continuous_coe.comp (continuous_apply j)))
  refine (i1.const_mul (4 * C)).mono' ((Complex.continuous_ofReal.comp (c1.clm_apply c2)).mul ((Complex.continuous_conj.comp cF).mul cF)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have h3 := fderiv_cpl_le j z h0 (h1 (z j)) (h2 (z j))
  have h4 := coupling_nonneg N z
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Pi.add_apply]
  refine (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans (le_of_eq ?_)
  simp only [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg h4]
  ring

/-- **The rate of the bonds along the field.** -/
theorem XF_bonds {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) (h : Fin N → ℝ) (F : Core N) : 2 * (⟪∑ j, RootIILimit.bv F j, XF hχ α β h F⟫_ℂ).re =
    -∫ z, fderiv ℝ cpl (cz z) (fun j => h j • vf χ α β (z j)) * ‖F.1 (cz z)‖ ^ 2 ∂muN N := by
  have hX := fld_vf hχ α β
  obtain ⟨X, hXd⟩ : ∃ X, X = vf χ α β := ⟨_, rfl⟩
  rw [inner_ae (sum_bv_ae F) (XF_ae hχ α β h F), ← hXd]
  rw [← hXd] at hX
  have cF := IsCore.c1 F.2
  have mV := memLp_coupling_core N F.2
  have mF := IsCore.mem F.2
  have mS : MemLp (fun z => ∑ j, (h j : ℂ) * xj X j F.1 z) 2 (muN N) := memLp_finsetSum _ fun j _ => (memLp_xj hX F.2 j).const_mul _
  obtain ⟨m, hm⟩ : ∃ m : Fin N → (Fin N → ℍ) → ℝ, m = fun j z => fderiv ℝ cpl (cz z) (Pi.single j (X (z j))) := ⟨_, rfl⟩
  have em : ∀ z : Fin N → ℍ, fderiv ℝ cpl (cz z) (fun j => h j • X (z j)) = ∑ j, h j * m j z := fun z => by
    have e : (fun j => h j • X (z j)) = ∑ j, h j • (Pi.single j (X (z j)) : Fin N → ℂ) := by
      funext k
      rw [Finset.sum_apply, Finset.sum_eq_single k (fun j _ hj => by simp [Pi.single_eq_of_ne hj.symm]) (by simp)]
      simp
    rw [e, map_sum, hm]
    simp only [map_smul, smul_eq_mul]
  have iB := integrable_conj_mul mV mS
  have iB' : Integrable (fun z => conj (conj ((coupling z : ℂ) * F.1 (cz z)) * ∑ j, (h j : ℂ) * xj X j F.1 z)) (muN N) := memLp_one_iff_integrable.1 (memLp_one_iff_integrable.2 iB).star
  have iM : ∀ j, Integrable (fun z => ((m j z : ℝ) : ℂ) * (conj (F.1 (cz z)) * F.1 (cz z))) (muN N) := fun j => by rw [hm]; exact integrable_dcpl hX F j
  -- the operator is antisymmetric between `V F` and `F`
  have hj : ∀ j, Integrable (fun z => conj (cplC (cz z) * F.1 (cz z)) * xj X j F.1 z + conj (xj X j (fun ζ => cplC ζ * F.1 ζ) z) * F.1 (cz z)) (muN N) := fun j => by
    have a1 := integrable_conj_mul mV (memLp_xj hX F.2 j)
    have a2 := integrable_conj_mul (memLp_xj hX F.2 j) mV
    refine ((a1.add a2).add (iM j)).congr (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply, xj_cpl X cF]
    simp only [cplC, cpl_cz, hm, map_add, map_mul, Complex.conj_ofReal]
    ring
  have h0 : ∀ j, ∫ z, (conj (cplC (cz z) * F.1 (cz z)) * xj X j F.1 z + conj (xj X j (fun ζ => cplC ζ * F.1 ζ) z) * F.1 (cz z)) ∂muN N = 0 := fun j =>
    integral_xj_anti hX cF (contDiffOn_cplC.mul cF) j (hj j)
  have iS : Integrable (fun z => ((∑ j, h j * m j z : ℝ) : ℂ) * (conj (F.1 (cz z)) * F.1 (cz z))) (muN N) := by
    refine (integrable_finsetSum Finset.univ fun j _ => (iM j).const_mul (h j : ℂ)).congr (ae_of_all _ fun z => ?_)
    simp only
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have key : ∫ z, conj ((coupling z : ℂ) * F.1 (cz z)) * (∑ j, (h j : ℂ) * xj X j F.1 z) ∂muN N +
      ∫ z, conj (conj ((coupling z : ℂ) * F.1 (cz z)) * ∑ j, (h j : ℂ) * xj X j F.1 z) ∂muN N + ∫ z, ((∑ j, h j * m j z : ℝ) : ℂ) * (conj (F.1 (cz z)) * F.1 (cz z)) ∂muN N = 0 := by
    refine ((congrArg (· + _) (integral_add iB iB').symm).trans (integral_add (iB.add iB') iS).symm).trans ?_
    have e : ∀ z, conj ((coupling z : ℂ) * F.1 (cz z)) * (∑ j, (h j : ℂ) * xj X j F.1 z) + conj (conj ((coupling z : ℂ) * F.1 (cz z)) * ∑ j, (h j : ℂ) * xj X j F.1 z) +
        ((∑ j, h j * m j z : ℝ) : ℂ) * (conj (F.1 (cz z)) * F.1 (cz z)) =
        ∑ j, (h j : ℂ) * (conj (cplC (cz z) * F.1 (cz z)) * xj X j F.1 z + conj (xj X j (fun ζ => cplC ζ * F.1 ζ) z) * F.1 (cz z)) := fun z => by
      simp only [xj_cpl X cF]
      simp only [cplC, cpl_cz, map_add, map_mul, map_sum, Complex.conj_ofReal, Complex.conj_conj, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hm]
      ring
    have hj' : ∀ j, Integrable (fun z => (h j : ℂ) * (conj (cplC (cz z) * F.1 (cz z)) * xj X j F.1 z + conj (xj X j (fun ζ => cplC ζ * F.1 ζ) z) * F.1 (cz z))) (muN N) := fun j => (hj j).const_mul _
    refine (integral_congr_ae (ae_of_all _ e)).trans ?_
    rw [integral_finsetSum _ fun j _ => hj' j]
    exact Finset.sum_eq_zero fun j _ => by rw [integral_const_mul, h0 j, mul_zero]
  rw [integral_conj, Complex.add_conj] at key
  have eM : ∫ z, ((∑ j, h j * m j z : ℝ) : ℂ) * (conj (F.1 (cz z)) * F.1 (cz z)) ∂muN N = ((∫ z, fderiv ℝ cpl (cz z) (fun j => h j • X (z j)) * ‖F.1 (cz z)‖ ^ 2 ∂muN N : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [em, Complex.conj_mul']
    push_cast; ring
  rw [eM] at key
  have key' : 2 * (∫ z, conj ((coupling z : ℂ) * F.1 (cz z)) * (∑ j, (h j : ℂ) * xj X j F.1 z) ∂muN N).re + ∫ z, fderiv ℝ cpl (cz z) (fun j => h j • X (z j)) * ‖F.1 (cz z)‖ ^ 2 ∂muN N = 0 := by exact_mod_cast key
  linarith

/-! ## 3. The norm -/

theorem Current.norm_sq_cv (c : Comp N) (F : Core N) : ‖cv c F‖ ^ 2 = ∫ z, ‖comp F.1 c z‖ ^ 2 ∂muN N := by
  have h1 : ((‖cv c F‖ ^ 2 : ℝ) : ℂ) = ⟪cv c F, cv c F⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [inner_ae (cv_ae c F) (cv_ae c F)] at h1
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal] at h1
  exact_mod_cast h1

theorem Current.integrable_sq_comp (c : Comp N) (F : Core N) : Integrable (fun z => ‖comp F.1 c z‖ ^ 2) (muN N) := (memLp_two_iff_integrable_sq_norm (IsCore.memc F.2 c).1).1 (IsCore.memc F.2 c)

theorem Current.integrable_grad2 (F : Core N) (j : Fin N) : Integrable (grad2 F j) (muN N) := (integrable_sq_comp _ F).add (integrable_sq_comp _ F)

theorem Current.integral_grad2 (F : Core N) (j : Fin N) : ∫ z, grad2 F j z ∂muN N = ‖cv (some (j, true)) F‖ ^ 2 + ‖cv (some (j, false)) F‖ ^ 2 := by
  rw [norm_sq_cv, norm_sq_cv]
  exact integral_add (integrable_sq_comp _ F) (integrable_sq_comp _ F)

theorem Current.exists_mul {u : (Fin N → ℍ) → ℝ} (hu : Continuous u) {C : ℝ} (hC : ∀ z, |u z| ≤ C) (c : Comp N) (F : Core N) : ∃ w : HN N, (w : (Fin N → ℍ) → ℂ) =ᵐ[muN N] (fun z => (u z : ℂ) * comp F.1 c z) ∧ ‖w‖ ≤ C * ‖cv c F‖ := by
  have hb : ∀ z, ‖(u z : ℂ) * comp F.1 c z‖ ≤ C * ‖comp F.1 c z‖ := fun z => by
    rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _)
  have hm : MemLp (fun z => (u z : ℂ) * comp F.1 c z) 2 (muN N) :=
    MemLp.of_le_mul (c := C) (IsCore.memc F.2 c) ((Complex.continuous_ofReal.comp hu).aestronglyMeasurable.mul (IsCore.memc F.2 c).1) (ae_of_all _ hb)
  refine ⟨hm.toLp _, hm.coeFn_toLp, Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
  filter_upwards [hm.coeFn_toLp, cv_ae c F] with z a b
  rw [a, b]; exact hb z

/-- **The size of the operator**: a constant times the root of the energy and the norm. -/
theorem XF_norm_le {χ : ℂ → ℝ} {U : Set ℂ} (hχ : CutF χ U) (α β : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (h : Fin N → ℝ) (H : ℝ), (∀ j, |h j| ≤ H) →
    ∀ F : Core N, ‖XF hχ α β h F‖ ≤ C * H * N * (√(∑ j, ∫ z, grad2 F j z ∂muN N) + ‖cv none F‖) := by
  have hX := fld_vf hχ α β
  obtain ⟨C, h0, h1, h2, h3⟩ := hX.bounds
  refine ⟨2 * C, by positivity, fun N h H hH F => ?_⟩
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ j, ∫ z, grad2 F j z ∂muN N := ⟨_, rfl⟩
  rw [← hG]
  have hg : ∀ j, ‖cv (some (j, true)) F‖ ≤ √G ∧ ‖cv (some (j, false)) F‖ ≤ √G := fun j => by
    have a1 : ∫ z, grad2 F j z ∂muN N ≤ G := by
      rw [hG]
      exact Finset.single_le_sum (f := fun j => ∫ z, grad2 F j z ∂muN N) (fun j _ => by rw [integral_grad2]; positivity) (Finset.mem_univ j)
    rw [integral_grad2] at a1
    exact ⟨Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖cv (some (j, false)) F‖]), Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖cv (some (j, true)) F‖])⟩
  have hw : ∀ j, ∃ w : HN N, (w : (Fin N → ℍ) → ℂ) =ᵐ[muN N] xj (vf χ α β) j F.1 ∧ ‖w‖ ≤ 2 * C * (√G + ‖cv none F‖) := fun j => by
    have c1 : Continuous fun z : Fin N → ℍ => vf χ α β (z j) := hX.smooth.continuous.comp (continuous_coe.comp (continuous_apply j))
    have c2 : Continuous fun z : Fin N → ℍ => (z j).im := continuous_im.comp (continuous_apply j)
    have c3 : Continuous fun z : Fin N → ℍ => divX (vf χ α β) (z j) := hX.contDiffOn_divX.continuousOn.comp_continuous (continuous_coe.comp (continuous_apply j)) fun z => (z j).im_pos
    have hn : ∀ z : Fin N → ℍ, (z j).im ≠ 0 := fun z => (z j).im_pos.ne'
    obtain ⟨w1, a1, b1⟩ := exists_mul ((Complex.continuous_re.comp c1).div c2 hn) (fun z => h1 (z j)) (some (j, true)) F
    obtain ⟨w2, a2, b2⟩ := exists_mul ((Complex.continuous_im.comp c1).div c2 hn) (fun z => h2 (z j)) (some (j, false)) F
    obtain ⟨w3, a3, b3⟩ := exists_mul (continuous_const.mul c3) (fun z => h3 (z j)) none F
    refine ⟨w1 + w2 + w3, ?_, ?_⟩
    · filter_upwards [a1, a2, a3, Lp.coeFn_add (w1 + w2) w3, Lp.coeFn_add w1 w2] with z k1 k2 k3 k4 k5
      rw [k4, Pi.add_apply, k5, Pi.add_apply, k1, k2, k3, xj_eq _ (IsCore.c1 F.2)]
      rfl
    · have := norm_add₃_le (a := w1) (b := w2) (c := w3)
      have := mul_le_mul_of_nonneg_left (hg j).1 h0
      have := mul_le_mul_of_nonneg_left (hg j).2 h0
      nlinarith [mul_nonneg h0 (norm_nonneg (cv none F))]
  choose w w1 w2 using hw
  have e : XF hχ α β h F = ∑ j, (h j : ℂ) • w j := by
    refine Lp.ext ?_
    have k1 : ∀ᵐ z ∂muN N, ∀ j, (w j : (Fin N → ℍ) → ℂ) z = xj (vf χ α β) j F.1 z := ae_all_iff.2 w1
    have k2 : ∀ᵐ z ∂muN N, ∀ j, (((h j : ℂ) • w j : HN N) : (Fin N → ℍ) → ℂ) z = (h j : ℂ) * w j z := ae_all_iff.2 fun j => Lp.coeFn_smul _ _
    filter_upwards [XF_ae hχ α β h F, Lp.coeFn_finsetSum Finset.univ fun j => (h j : ℂ) • w j, k1, k2] with z a b c d
    rw [a, b, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [d, c]
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _j : Fin N, H * (2 * C * (√G + ‖cv none F‖)) := Finset.sum_le_sum fun j _ => by
        rw [norm_smul, Complex.norm_real]
        exact mul_le_mul (hH j) (w2 j) (norm_nonneg _) ((abs_nonneg _).trans (hH j))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.memLp_xF
#print axioms RH.GravityLaw.EinsteinLimit.XF_anti
#print axioms RH.GravityLaw.EinsteinLimit.XF_bonds
#print axioms RH.GravityLaw.EinsteinLimit.XF_norm_le
