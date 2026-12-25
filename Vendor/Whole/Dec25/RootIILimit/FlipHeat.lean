import Vendor.Whole.Dec25.RootIILimit.SeedGap
import Vendor.Whole.Dec25.RootIILimit.FlipForm

/-!
# The flip is the energy

`enN T n ε q` is the energy of a state above the lowest one at the coupling `ε`, before the rate: the heat. `flipProb` is the probability that the state is not in the lowest
state of the Hamiltonian at the coupling `ε`: that it has flipped.

* **`heat_hasSum`**: the heat is the sum over the levels of (level − lowest) times the probability of the level. `flipProb_hasSum`: `flipProb` is the sum of the
  probabilities of the excited levels.
* **`gap_flip_le_heat`**: `gap · flipProb ≤ heat`. **`heat_eq_zero_iff`**: the heat is `0` exactly when the state has not flipped.
* `heat_le_top`: if the state has no weight above the level number `m`, `heat ≤ (λ_m − λ_0) · flipProb`. **`heat_unbounded`**: without such a hypothesis there is no upper bound:
  for every `P` in `(0, 1]` and every `E` there is a state with `flipProb = P` and heat larger than `E`.
* **`hasDerivWithinAt_lowest`** (Hellmann–Feynman): the lowest energy is differentiable in the coupling at every `ε ≥ 0`, with derivative the mean of the coupling
  `∑ d(z_i, z_{i+1})²` in the lowest state. The tree had that it is continuous and monotone (`lamN_continuousOn`, `lamN_bounds`).

How much of this is about the table: the sums, the bound by the gap and the absence of an upper bound hold for any Hamiltonian with a basis of eigenvectors and levels that
tend to infinity. The gap being positive (`gapN_pos`, from the uniqueness of the lowest state) is a theorem about the lattice; it is what makes `heat_eq_zero_iff` and
`hasDerivWithinAt_lowest` true.

Used by name: `gap_le_enN`, `gapN`, `gapN_pos` (`SeedGap.lean`), `enN`, `enN_eq` (`TimesEnergy.lean`), `eigB`, `vac` (`ManyPoints/Lattice.lean`), `rayleigh`, `isGround_vac`,
`IsGround.energy`, `lamN_bounds`, `mem_op_iff`, `inner_coupOp` (`ManyPoints/`), `exists_coupC` (`FlowUnique.lean`), `hasSum_form`, `form_sub` (`FlipForm.lean`).
New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal Real ComplexConjugate

variable {κ : Type*} (T : WaveSystem κ) (n : ℕ)

/-! ## 1. The mean of the coupling -/

/-- The mean of the coupling `∑_i d(z_i, z_{i+1})²` in a state. -/
def meanV {N : ℕ} (x : HN N) : ℝ := ∫ z, coupling z * ‖x z‖ ^ 2 ∂muN N

theorem re_coup {N : ℕ} (q : QN N) : (⟪q, coupOp N q⟫_ℂ).re = meanV (embN N q) := by
  rw [inner_coupOp, meanV]
  have h : ∫ z, ((coupling z : ℝ) : ℂ) * (conj (embN N q z) * embN N q z) ∂muN N = ((∫ z, coupling z * ‖embN N q z‖ ^ 2 ∂muN N : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [Complex.conj_mul']
    push_cast
    rfl
  rw [h, Complex.ofReal_re]

theorem meanV_nonneg {N : ℕ} (x : HN N) : 0 ≤ meanV x := integral_nonneg fun z => mul_nonneg (coupling_nonneg N z) (by positivity)

theorem meanV_smul {N : ℕ} (c : ℂ) (x : HN N) : meanV (c • x) = ‖c‖ ^ 2 * meanV x := by
  rw [meanV, meanV, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c x] with z hz
  rw [hz, Pi.smul_apply, norm_smul]; ring

/-- The form at two couplings. -/
theorem form_shift {N : ℕ} (ε ε' : ℝ) (q : QN N) :
    (⟪q, formM N ε q⟫_ℂ).re = (⟪q, formM N ε' q⟫_ℂ).re + (ε - ε') * meanV (embN N q) := by
  have h1 : (⟪q, formM N ε q⟫_ℂ).re = ‖q‖ ^ 2 + ε * (⟪q, coupOp N q⟫_ℂ).re := re_inner_pert _ _ _
  have h2 : (⟪q, formM N ε' q⟫_ℂ).re = ‖q‖ ^ 2 + ε' * (⟪q, coupOp N q⟫_ℂ).re := re_inner_pert _ _ _
  rw [h1, h2, re_coup]; ring

/-! ## 2. The heat is the flips -/

/-- The tree's eigenbasis of the Hamiltonian, with its vectors in the form domain. -/
def eigSpec {ε : ℝ} (hε : 0 ≤ ε) : Spectral (formE T (n + 1)) (formM (n + 1) ε) :=
  have h := fun k => (mem_op_iff (formE T (n + 1)) (one_le_formM (n + 1) hε) _ _).1 (eigB_eigen T (n + 1) hε k)
  { e := eigB T (n + 1) hε
    φ := fun k => (h k).choose
    lam := fun k => lamN T (n + 1) k ε
    emb_φ := fun k => (h k).choose_spec.1
    eig := fun k v => by
      have h1 := (h k).choose_spec.2 v
      rw [(h k).choose_spec.1, inner_smul_right] at h1
      linear_combination h1
    mono := lamN_mono T (n + 1) hε
    tend := (exists_ham_eigenbasis T (n + 1) hε).choose_spec.2.2 }

theorem hasSum_norm_sq {ε : ℝ} (hε : 0 ≤ ε) (x : HN (n + 1)) : HasSum (fun k => ‖⟪eigB T (n + 1) hε k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h2 := Complex.hasSum_re ((eigB T (n + 1) hε).hasSum_inner_mul_inner x x)
  have e1 : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [e1] at h2
  refine h2.congr_fun fun k => ?_
  rw [← inner_conj_symm x, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- **The heat is the sum over the levels of (level − lowest) times the probability of the level.** -/
theorem heat_hasSum {ε : ℝ} (hε : 0 ≤ ε) (q : QN (n + 1)) :
    HasSum (fun k => (lamN T (n + 1) k ε - lamN T (n + 1) 0 ε) * ‖⟪eigB T (n + 1) hε k, embN (n + 1) q⟫_ℂ‖ ^ 2) (enN T n ε q) := by
  have h1 := hasSum_form (eigSpec T n hε) (one_le_formM (n + 1) hε) q
  have h2 := (hasSum_norm_sq T n hε (embN (n + 1) q)).mul_left (1 + lamN T (n + 1) 0 ε)
  rw [enN_eq]
  refine (h1.sub h2).congr_fun fun k => ?_
  show _ = (1 + lamN T (n + 1) k ε) * ‖⟪eigB T (n + 1) hε k, embN (n + 1) q⟫_ℂ‖ ^ 2 - _
  ring

/-- **The probability that a state (of norm `1`) is not in the lowest state** of the Hamiltonian at the coupling `ε`: that it has flipped. -/
def flipProb {ε : ℝ} (hε : 0 ≤ ε) (x : HN (n + 1)) : ℝ := 1 - ‖⟪vac T (n + 1) hε, x⟫_ℂ‖ ^ 2

variable {n}

theorem flipProb_hasSum {ε : ℝ} (hε : 0 ≤ ε) {x : HN (n + 1)} (hx : ‖x‖ = 1) :
    HasSum (fun k => ‖⟪eigB T (n + 1) hε (k + 1), x⟫_ℂ‖ ^ 2) (flipProb T n hε x) := by
  have h := hasSum_norm_sq T n hε x
  rw [hx, one_pow] at h
  have h1 := (hasSum_nat_add_iff' (f := fun k => ‖⟪eigB T (n + 1) hε k, x⟫_ℂ‖ ^ 2) 1).2 h
  rw [Finset.range_one, Finset.sum_singleton] at h1
  exact h1

theorem flipProb_nonneg {ε : ℝ} (hε : 0 ≤ ε) {x : HN (n + 1)} (hx : ‖x‖ = 1) : 0 ≤ flipProb T n hε x :=
  (flipProb_hasSum T hε hx).nonneg fun _ => by positivity

theorem flipProb_le_one {ε : ℝ} (hε : 0 ≤ ε) (x : HN (n + 1)) : flipProb T n hε x ≤ 1 := by
  rw [flipProb]; linarith [sq_nonneg ‖⟪vac T (n + 1) hε, x⟫_ℂ‖]

theorem off_line {ε : ℝ} (hε : 0 ≤ ε) {x : HN (n + 1)} (hx : ‖x‖ = 1) :
    ‖x - ⟪vac T (n + 1) hε, x⟫_ℂ • vac T (n + 1) hε‖ ^ 2 = flipProb T n hε x := by
  have h1 := @norm_sub_sq ℂ _ _ _ _ x (⟪vac T (n + 1) hε, x⟫_ℂ • vac T (n + 1) hε)
  rw [inner_smul_right, ← inner_conj_symm x, Complex.mul_conj', norm_smul, norm_vac, mul_one, hx] at h1
  rw [h1, flipProb]
  have : RCLike.re ((‖⟪vac T (n + 1) hε, x⟫_ℂ‖ : ℂ) ^ 2) = ‖⟪vac T (n + 1) hε, x⟫_ℂ‖ ^ 2 := by
    rw [← Complex.ofReal_pow]; exact Complex.ofReal_re _
  rw [this]; ring

/-- **The heat is at least the gap times the probability of having flipped.** -/
theorem gap_flip_le_heat {ε : ℝ} (hε : 0 ≤ ε) {q : QN (n + 1)} (hq : ‖embN (n + 1) q‖ = 1) :
    gapN T n ε * flipProb T n hε (embN (n + 1) q) ≤ enN T n ε q := by
  rw [← off_line T hε hq]; exact gap_le_enN T n hε q

/-- **The heat of a state with no weight above the level number `m`** is at most the height of that level times the probability of having flipped. -/
theorem heat_le_top {ε : ℝ} (hε : 0 ≤ ε) {q : QN (n + 1)} (hq : ‖embN (n + 1) q‖ = 1) (m : ℕ)
    (hm : ∀ k, m < k → ⟪eigB T (n + 1) hε k, embN (n + 1) q⟫_ℂ = 0) :
    enN T n ε q ≤ (lamN T (n + 1) m ε - lamN T (n + 1) 0 ε) * flipProb T n hε (embN (n + 1) q) := by
  have h1 := (hasSum_nat_add_iff' (f := fun k => (lamN T (n + 1) k ε - lamN T (n + 1) 0 ε) * ‖⟪eigB T (n + 1) hε k, embN (n + 1) q⟫_ℂ‖ ^ 2) 1).2
    (heat_hasSum T n hε q)
  simp only [Finset.range_one, Finset.sum_singleton, sub_self, zero_mul, sub_zero] at h1
  refine hasSum_le (fun k => ?_) h1 ((flipProb_hasSum T hε hq).mul_left _)
  by_cases hk : m < k + 1
  · rw [hm _ hk]; simp
  · have := lamN_mono T (n + 1) hε (show k + 1 ≤ m by omega)
    beta_reduce at this
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- **The heat is zero exactly when the state has not flipped.** -/
theorem heat_eq_zero_iff {ε : ℝ} (hε : 0 ≤ ε) {q : QN (n + 1)} (hq : ‖embN (n + 1) q‖ = 1) :
    enN T n ε q = 0 ↔ flipProb T n hε (embN (n + 1) q) = 0 := by
  constructor
  · intro h
    have h1 := gap_flip_le_heat T hε hq
    rw [h] at h1
    have h2 := gapN_pos T n hε
    have h3 := flipProb_nonneg T hε hq
    exact le_antisymm (nonpos_of_mul_nonpos_right h1 h2) h3
  · intro h
    have h1 := heat_hasSum T n hε q
    have h2 := flipProb_hasSum T hε hq
    rw [h] at h2
    have h3 := (hasSum_zero_iff_of_nonneg fun k => by positivity).1 h2
    refine h1.unique ((hasSum_zero (α := ℝ) (β := ℕ)).congr_fun fun k => ?_)
    rcases k with _ | k
    · simp
    · have := congrFun h3 k
      simp only [Pi.zero_apply] at this
      rw [this, mul_zero]

/-- **There is no upper bound of the heat by the probability of having flipped**: the levels are not bounded. -/
theorem heat_unbounded {ε : ℝ} (hε : 0 ≤ ε) {P : ℝ} (hP : 0 < P) (hP1 : P ≤ 1) (E : ℝ) :
    ∃ q : QN (n + 1), ‖embN (n + 1) q‖ = 1 ∧ flipProb T n hε (embN (n + 1) q) = P ∧ E < enN T n ε q := by
  let S := eigSpec T n hε
  have ht : Tendsto (fun k => lamN T (n + 1) k ε) atTop atTop := S.tend
  obtain ⟨k, hk1, hk⟩ := ((eventually_ge_atTop 1).and (ht.eventually_gt_atTop (E / P + lamN T (n + 1) 0 ε))).exists
  set b := eigB T (n + 1) hε with hb
  have on := orthonormal_iff_ite.1 b.orthonormal
  set q : QN (n + 1) := ((√(1 - P) : ℝ) : ℂ) • S.φ 0 + ((√P : ℝ) : ℂ) • S.φ k with hq
  have e : embN (n + 1) q = ((√(1 - P) : ℝ) : ℂ) • b 0 + ((√P : ℝ) : ℂ) • b k := by
    have h1 : embN (n + 1) (S.φ 0) = b 0 := S.emb_φ 0
    have h2 : embN (n + 1) (S.φ k) = b k := S.emb_φ k
    rw [hq, map_add, map_smul, map_smul, h1, h2]
  have c : ∀ m, ⟪b m, embN (n + 1) q⟫_ℂ = ((√(1 - P) : ℝ) : ℂ) * (if m = 0 then 1 else 0) + ((√P : ℝ) : ℂ) * (if m = k then 1 else 0) := fun m => by
    rw [e, inner_add_right, inner_smul_right, inner_smul_right, on, on]
  have hk0 : k ≠ 0 := by omega
  have c0 : ‖⟪b 0, embN (n + 1) q⟫_ℂ‖ ^ 2 = 1 - P := by
    rw [c, if_pos rfl, if_neg hk0.symm, mul_one, mul_zero, add_zero, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
  have ck : ‖⟪b k, embN (n + 1) q⟫_ℂ‖ ^ 2 = P := by
    rw [c, if_pos rfl, if_neg hk0, mul_one, mul_zero, zero_add, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hP.le]
  have co : ∀ m, m ∉ ({0, k} : Finset ℕ) → ‖⟪b m, embN (n + 1) q⟫_ℂ‖ ^ 2 = 0 := fun m hm => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    rw [c, if_neg hm.1, if_neg hm.2]; simp
  have hn : ‖embN (n + 1) q‖ = 1 := by
    have h1 := (hasSum_norm_sq T n hε (embN (n + 1) q)).unique (hasSum_sum_of_ne_finset_zero co)
    rw [Finset.sum_pair hk0.symm, c0, ck] at h1
    have : ‖embN (n + 1) q‖ ^ 2 = 1 := by rw [h1]; ring
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  refine ⟨q, hn, ?_, ?_⟩
  · have : ‖⟪vac T (n + 1) hε, embN (n + 1) q⟫_ℂ‖ ^ 2 = 1 - P := c0
    rw [flipProb, this]; ring
  · have h1 := (heat_hasSum T n hε q).unique (hasSum_sum_of_ne_finset_zero (s := {0, k}) fun m hm => by rw [co m hm, mul_zero])
    rw [Finset.sum_pair hk0.symm, sub_self, zero_mul, zero_add, ck] at h1
    rw [h1, ← div_lt_iff₀ hP]
    linarith

/-! ## 3. Hellmann–Feynman -/

variable (n)

/-- The mean of the coupling in the lowest state, as a function of the coupling `ε` (`0` for `ε < 0`). -/
def lowV (ε : ℝ) : ℝ := if h : 0 ≤ ε then meanV (vac T (n + 1) h) else 0

theorem lowV_eq {ε : ℝ} (hε : 0 ≤ ε) : lowV T n ε = meanV (vac T (n + 1) hε) := dif_pos hε

theorem lowV_nonneg (ε : ℝ) : 0 ≤ lowV T n ε := by
  unfold lowV; split_ifs
  · exact meanV_nonneg _
  · exact le_rfl

/-- The lowest energy lies below its tangent, from every coupling. -/
theorem lowest_le {ε ε' : ℝ} (hε : 0 ≤ ε) (hε' : 0 ≤ ε') : lamN T (n + 1) 0 ε - lamN T (n + 1) 0 ε' ≤ (ε - ε') * lowV T n ε' := by
  obtain ⟨q, h1, h2⟩ := isGround_vac T (n + 1) hε'
  have h3 := rayleigh T (n + 1) hε q
  have h4 := IsGround.energy h1 h2
  rw [form_shift ε ε' q, h4, h1, norm_vac, ← lowV_eq T n hε'] at h3
  linarith

/-- The mean of the coupling in the lowest state is continuous in the coupling. -/
theorem lowV_continuous {ε : ℝ} (hε : 0 ≤ ε) : ContinuousWithinAt (lowV T n) (Ici 0) ε := by
  obtain ⟨C, hC⟩ := exists_coupC (n + 1)
  have hC' : ∀ v q, ⟪v, coupOp (n + 1) q⟫_ℂ = ⟪(formE T (n + 1)).emb v, C q⟫_ℂ := hC
  set K := √(1 + lamN T (n + 1) 0 (ε + 1)) with hK
  have hl : ∀ a, 0 ≤ a → 0 ≤ lamN T (n + 1) 0 a := fun a ha => le_trans (by positivity) (lamN_lower_bound T (n + 1) ha 0)
  have hK2 : K ^ 2 = 1 + lamN T (n + 1) 0 (ε + 1) := Real.sq_sqrt (by linarith [hl (ε + 1) (by linarith)])
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  set M := ‖coupOp (n + 1)‖ * K ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  set γ := gapN T n ε with hγ
  have hγ0 : 0 < γ := gapN_pos T n hε
  -- the lowest state at a coupling below `ε + 1`
  have hb : ∀ a, 0 ≤ a → a ≤ ε + 1 → ∀ q, IsGround T (n + 1) a (embN (n + 1) q) → ‖embN (n + 1) q‖ ≤ 1 → ‖q‖ ≤ K := fun a ha ha1 q hq hn => by
    obtain ⟨q', h1, h2⟩ := hq
    obtain rfl := embN_injective h1
    refine le_of_sq_le_sq ?_ hK0
    rw [hK2]
    have h3 := norm_sq_le_inner (one_le_formM (n + 1) ha) q'
    rw [IsGround.energy rfl h2] at h3
    have h4 := (lamN_bounds T (n + 1) ha ha1 0).1
    have h5 : ‖embN (n + 1) q'‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hn
    nlinarith [hl a ha]
  have hV : ∀ a, 0 ≤ a → a ≤ ε + 1 → lowV T n a ≤ M := fun a ha ha1 => by
    have hg := isGround_vac T (n + 1) ha
    obtain ⟨q, h1, h2⟩ := id hg
    have h3 := hb a ha ha1 q (by rw [h1]; exact hg) (by rw [h1, norm_vac])
    rw [lowV_eq T n ha, ← h1, ← re_coup]
    calc _ ≤ ‖⟪q, coupOp (n + 1) q⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖q‖ * (‖coupOp (n + 1)‖ * ‖q‖) := (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ((coupOp (n + 1)).le_opNorm q) (norm_nonneg _))
      _ = ‖coupOp (n + 1)‖ * ‖q‖ ^ 2 := by ring
      _ ≤ M := by rw [hM]; gcongr
  have key : ∀ a, 0 ≤ a → a ≤ ε + 1 → |lowV T n a - lowV T n ε| ≤
      2 * (‖C‖ * K) * √(|a - ε| * (2 * M) / γ) + |a - ε| * (2 * M) / γ * M := fun a ha ha1 => by
    obtain ⟨q, h1, h2⟩ := isGround_vac T (n + 1) ha
    obtain ⟨q₀, k1, k2⟩ := isGround_vac T (n + 1) hε
    set v := vac T (n + 1) hε with hv
    set x := vac T (n + 1) ha with hx
    set c := ⟪v, x⟫_ℂ with hc
    have nx : ‖x‖ = 1 := norm_vac _ _ _
    have hc1 : ‖c‖ ≤ 1 := by have := norm_inner_le_norm (𝕜 := ℂ) v x; rwa [nx, norm_vac, mul_one] at this
    set d := ‖x - c • v‖ with hd
    have d2 : d ^ 2 = 1 - ‖c‖ ^ 2 := off_line T hε nx
    have hen : enN T n ε q ≤ |a - ε| * (2 * M) := by
      rw [enN_eq, form_shift ε a q, IsGround.energy h1 h2, h1, nx, ← lowV_eq T n ha]
      have m1 := lowest_le T n ha hε
      have b1 := hV a ha ha1
      have b2 := hV ε hε (by linarith)
      have b3 := lowV_nonneg T n a
      have b4 := lowV_nonneg T n ε
      have b5 : (a - ε) * (lowV T n ε - lowV T n a) ≤ |a - ε| * (2 * M) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _)
      linarith
    have hd2 : d ^ 2 ≤ |a - ε| * (2 * M) / γ := by
      rw [le_div_iff₀ hγ0, mul_comm]
      have := gap_le_enN T n hε q
      rw [h1] at this
      exact this.trans hen
    have hd1 : d ≤ √(|a - ε| * (2 * M) / γ) := Real.le_sqrt_of_sq_le hd2
    have nq : ‖q‖ ≤ K := hb a ha ha1 q (by rw [h1]; exact isGround_vac T (n + 1) ha) (by rw [h1, nx])
    have nq₀ : ‖c • q₀‖ ≤ K := by
      have : ‖q₀‖ ≤ K := hb ε hε (by linarith) q₀ (by rw [k1]; exact isGround_vac T (n + 1) hε) (by rw [k1, norm_vac])
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc1).trans this
    have h3 := form_sub (coupOp_isPositive (n + 1)) hC' nq nq₀
    have e1 : (formE T (n + 1)).emb q = x := h1
    have e2 : (formE T (n + 1)).emb (c • q₀) = c • v := by rw [map_smul]; exact congrArg _ k1
    rw [e1, e2, re_coup, re_coup, h1, map_smul, k1, meanV_smul, ← lowV_eq T n ha, ← lowV_eq T n hε] at h3
    have h4 : ‖c‖ ^ 2 = 1 - d ^ 2 := by linarith
    rw [h4] at h3
    have b2 := hV ε hε (by linarith)
    have b4 := lowV_nonneg T n ε
    have h5 : 2 * (‖C‖ * K) * d ≤ 2 * (‖C‖ * K) * √(|a - ε| * (2 * M) / γ) := by gcongr
    have h6 : d ^ 2 * lowV T n ε ≤ |a - ε| * (2 * M) / γ * M := mul_le_mul hd2 b2 b4 ((sq_nonneg _).trans hd2)
    have h7 := abs_le.1 (h3.trans h5)
    have h8 : 0 ≤ d ^ 2 * lowV T n ε := by positivity
    rw [abs_le]
    constructor <;> linarith [h7.1, h7.2]
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun a => 2 * (‖C‖ * K) * √(|a - ε| * (2 * M) / γ) + |a - ε| * (2 * M) / γ * M) (𝓝[Ici 0] ε) (𝓝 0) := by
    have : Continuous fun a => 2 * (‖C‖ * K) * √(|a - ε| * (2 * M) / γ) + |a - ε| * (2 * M) / γ * M := by fun_prop
    have h := (this.tendsto ε).mono_left (nhdsWithin_le_nhds (s := Ici 0))
    simpa using h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds (show ε < ε + 1 by linarith))] with a h1 h2
  exact key a h1 h2

/-- **Hellmann–Feynman for the lattice**: the lowest energy of `n + 1` points is differentiable in the coupling at every `ε ≥ 0`, and its derivative is the mean of the
coupling in the lowest state. -/
theorem hasDerivWithinAt_lowest {ε : ℝ} (hε : 0 ≤ ε) : HasDerivWithinAt (lamN T (n + 1) 0) (meanV (vac T (n + 1) hε)) (Ici 0) ε := by
  rw [← lowV_eq T n hε, hasDerivWithinAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  have h1 := tendsto_iff_norm_sub_tendsto_zero.1 ((lowV_continuous T n hε).mono (sdiff_subset (t := {ε})))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha0 : 0 ≤ a := ha.1
  have hne : a - ε ≠ 0 := sub_ne_zero.2 ha.2
  have k1 := lowest_le T n ha0 hε
  have k2 := lowest_le T n hε ha0
  have e : slope (lamN T (n + 1) 0) ε a - lowV T n ε = (lamN T (n + 1) 0 a - lamN T (n + 1) 0 ε - (a - ε) * lowV T n ε) / (a - ε) := by
    rw [slope_def_field]; field_simp
  rw [e, norm_div, div_le_iff₀ (norm_pos_iff.2 hne), Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul]
  have k3 : (a - ε) * lowV T n a ≤ lamN T (n + 1) 0 a - lamN T (n + 1) 0 ε := by linarith
  rw [abs_of_nonpos (by linarith)]
  refine le_trans ?_ (neg_le_abs _)
  linarith

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.heat_hasSum
#print axioms RH.GravityLaw.RootIILimit.flipProb_hasSum
#print axioms RH.GravityLaw.RootIILimit.gap_flip_le_heat
#print axioms RH.GravityLaw.RootIILimit.heat_eq_zero_iff
#print axioms RH.GravityLaw.RootIILimit.heat_le_top
#print axioms RH.GravityLaw.RootIILimit.heat_unbounded
#print axioms RH.GravityLaw.RootIILimit.hasDerivWithinAt_lowest
