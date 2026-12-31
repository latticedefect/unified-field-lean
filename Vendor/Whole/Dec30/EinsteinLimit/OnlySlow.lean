import Vendor.Whole.Dec30.EinsteinLimit.OnlySplit

/-!
# Every evolution of bounded energy has a slow curve near it, on which the Hamiltonian is bounded

A state of bounded energy can have a small part that is very fast. The Schrödinger equation is linear, so that part is split off at the start, and what is left stays slow.

* **`exists_slow`**: for `E`, `k` there is `Λ` such that for every lattice, every `ħ`, every number of points and every unit vector of energy at most `E` in the units of the classical lattice, some `μ ∈ [1, Λ]` has a curve of finite sums of waves with
  `Slow`: it solves the Schrödinger equation up to `η`, is within `√(k/μ) + η` of the evolution, has no more energy, and on it the Hamiltonian has norm at most `√(k μ)` plus a term of the order `ħ (n + 1)²` that does not depend on `E`, `k`.
* **`bond_lower`**: `Re ⟪d(z_j, z_{j+1})² F, −y_i²Δ_i F⟫ ≥ −‖F‖²` for the two points `i = j, j + 1` of the bond, and `≥ 0` for the others, with no bound on the bond: `∫ d²|∇F|² − 2 d |F| |∇F| = ∫ (d|∇F| − |F|)² − ∫ |F|²`.
  `bonds_lower`: the sum over the bonds and the points is at least `−2 (n + 1) ‖F‖²`. So the norm of the Hamiltonian grows slowly along the evolution.
* `hamM_wF`, `hamF_wF`: the Hamiltonian on the first `M` waves, and what the bonds send out of them.

Used by name: `exists_split`, `slow_start`, `sol_growth`, `sol_energy`, `sol_unif` (`OnlySplit.lean`), `regF`, `isForm_regF`, `fderiv_regF`, `bond_reg`, `dB_near`, `dB_far` (`ConeBond.lean`), `green_two_core` (`ManyPoints/GreenTwo.lean`),
`bond_tail`, `inCore_spec0`, `inner_coupOp_core` (`ConeEnergy.lean`), `Sys.eq_V`, `latSys`, `weakAt_of_flow`, `gRen_data` (`FlowUnique.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.Root.Sys RH.GravityLaw.RootIILimit

open scoped Topology InnerProductSpace ComplexConjugate

/-! ## 1. A bond against the Laplacians, from below -/

section bond

variable {N : ℕ} (F : Core N)

theorem bond_pt {g s f c p e : ℝ} (hp : 1 ≤ p) (he : |e| ≤ 2 * c * g / p ^ 2 * (f * s)) : -(c ^ 2 * f ^ 2) ≤ g ^ 2 / p * s ^ 2 + e := by
  have h1 := (abs_le.1 he).1
  have hp0 : 0 < p := by linarith
  have h2 : g ^ 2 / p * s ^ 2 - 2 * c * g / p ^ 2 * (f * s) + c ^ 2 * f ^ 2 = ((g * s - c * f) ^ 2 + (p - 1) * (g * s) ^ 2 + (p ^ 2 - 1) * (c * f) ^ 2) / p ^ 2 := by
    field_simp; ring
  have h3 : 0 ≤ ((g * s - c * f) ^ 2 + (p - 1) * (g * s) ^ 2 + (p ^ 2 - 1) * (c * f) ^ 2) / p ^ 2 := by
    have a1 : 0 ≤ p - 1 := by linarith
    have a2 : 0 ≤ p ^ 2 - 1 := by nlinarith
    positivity
  linarith

/-- The bounded bond against a Laplacian, from below. -/
theorem reg_lower (hN : ∀ j : Fin N, finRotate N j ≠ j) {δ : ℝ} (hδ : 0 < δ) {j i : Fin N} {c : ℝ} (hc : 0 ≤ c)
    (hG : ∀ z, dB j i 1 z ^ 2 + dB j i Complex.I z ^ 2 ≤ (2 * c * ManyPoints.gap j z) ^ 2) : -(c ^ 2 * ‖cv none F‖ ^ 2) ≤ (⟪mulOp (wB hδ j) (cv none F), lv i F⟫_ℂ).re := by
  have hf := isForm_regF F hN hδ j
  have e0 : (hf.memc none).toLp _ = mulOp (wB hδ j) (cv none F) := by
    refine Lp.ext ?_
    filter_upwards [(hf.memc none).coeFn_toLp, mulOp_ae (wB hδ j) (cv none F), cv_ae none F] with z a b d
    rw [a, b, d, wB_apply, wR]
    show _ * F.1 (cz z) = _
    rw [sB_cz]; rfl
  rw [← e0, green_two_core i hf F]
  obtain ⟨X, hX⟩ : ∃ X, X = fun z : Fin N → ℍ => Dx i F.1 z := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = fun z : Fin N → ℍ => Dy i F.1 z := ⟨_, rfl⟩
  obtain ⟨f, hfd⟩ : ∃ f, f = fun z : Fin N → ℍ => F.1 (cz z) := ⟨_, rfl⟩
  have ex : ∀ z, Dx i (regF F δ j) z = ((wR δ j z : ℝ) : ℂ) * X z + ((dB j i 1 z / (1 + δ * ManyPoints.gap j z ^ 2) ^ 2 : ℝ) : ℂ) * f z := fun z => by
    rw [Dx_eq hf.smooth, fderiv_regF F hδ, hX, hfd]; beta_reduce; rw [Dx_eq (IsCore.c1 F.2)]
  have ey : ∀ z, Dy i (regF F δ j) z = ((wR δ j z : ℝ) : ℂ) * Y z + ((dB j i Complex.I z / (1 + δ * ManyPoints.gap j z ^ 2) ^ 2 : ℝ) : ℂ) * f z := fun z => by
    rw [Dy_eq hf.smooth, fderiv_regF F hδ, hY, hfd]; beta_reduce; rw [Dy_eq (IsCore.c1 F.2)]
  have ix : Integrable (fun z => conj (Dx i (regF F δ j) z) * X z) (muN N) := by rw [hX]; exact (hf.memc (some (i, true))).star.integrable_mul (IsCore.memx F.2 i)
  have iy : Integrable (fun z => conj (Dy i (regF F δ j) z) * Y z) (muN N) := by rw [hY]; exact (hf.memc (some (i, false))).star.integrable_mul (IsCore.memy F.2 i)
  have a1 : ⟪(hf.memc (some (i, true))).toLp _, cv (some (i, true)) F⟫_ℂ = ∫ z, conj (Dx i (regF F δ j) z) * X z ∂muN N := by
    rw [L2.inner_def, hX]; refine integral_congr_ae ?_
    filter_upwards [(hf.memc (some (i, true))).coeFn_toLp, cv_ae (some (i, true)) F] with z a b
    rw [a, b, RCLike.inner_apply, mul_comm]; rfl
  have a2 : ⟪(hf.memc (some (i, false))).toLp _, cv (some (i, false)) F⟫_ℂ = ∫ z, conj (Dy i (regF F δ j) z) * Y z ∂muN N := by
    rw [L2.inner_def, hY]; refine integral_congr_ae ?_
    filter_upwards [(hf.memc (some (i, false))).coeFn_toLp, cv_ae (some (i, false)) F] with z a b
    rw [a, b, RCLike.inner_apply, mul_comm]; rfl
  rw [a1, a2, ← integral_add ix iy]
  obtain ⟨n1, j1⟩ := norm_sq_int (cv_ae none F)
  have n1 : ‖cv none F‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂muN N := by rw [n1, hfd]; rfl
  have j1 : Integrable (fun z => ‖f z‖ ^ 2) (muN N) := by rw [hfd]; exact j1
  have hre : (∫ z, (conj (Dx i (regF F δ j) z) * X z + conj (Dy i (regF F δ j) z) * Y z) ∂muN N).re =
      ∫ z, (conj (Dx i (regF F δ j) z) * X z + conj (Dy i (regF F δ j) z) * Y z).re ∂muN N := (integral_re (ix.add iy)).symm
  rw [hre, n1, ← integral_const_mul, ← integral_neg]
  refine integral_mono (j1.const_mul _).neg (ix.add iy).re fun z => ?_
  beta_reduce
  obtain ⟨p, hp⟩ : ∃ p, p = 1 + δ * ManyPoints.gap j z ^ 2 := ⟨_, rfl⟩
  have hp1 : 1 ≤ p := by rw [hp]; nlinarith [mul_nonneg hδ.le (sq_nonneg (ManyPoints.gap j z))]
  have h0 := gap_nonneg j z
  have hs := Real.sq_sqrt (show 0 ≤ ‖X z‖ ^ 2 + ‖Y z‖ ^ 2 by positivity)
  obtain ⟨s, hsd⟩ : ∃ s, s = √(‖X z‖ ^ 2 + ‖Y z‖ ^ 2) := ⟨_, rfl⟩
  rw [← hsd] at hs
  have hs0 : 0 ≤ s := by rw [hsd]; exact Real.sqrt_nonneg _
  have r1 : (conj (Dx i (regF F δ j) z) * X z + conj (Dy i (regF F δ j) z) * Y z).re =
      ManyPoints.gap j z ^ 2 / p * s ^ 2 + (dB j i 1 z / p ^ 2 * (conj (f z) * X z).re + dB j i Complex.I z / p ^ 2 * (conj (f z) * Y z).re) := by
    rw [ex, ey, hs, wR, ← hp]
    have q : ∀ (w : ℂ), (conj w * w).re = ‖w‖ ^ 2 := fun w => by rw [Complex.conj_mul']; norm_cast
    simp only [map_add, map_mul, Complex.conj_ofReal, add_mul, mul_assoc, Complex.add_re, Complex.re_ofReal_mul, q]
    ring
  rw [r1]
  refine bond_pt hp1 (abs_le_of_sq_le_sq ?_ (by positivity))
  have b1 : (conj (f z) * X z).re ^ 2 ≤ ‖f z‖ ^ 2 * ‖X z‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs, ← RCLike.norm_conj (f z), ← norm_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have b2 : (conj (f z) * Y z).re ^ 2 ≤ ‖f z‖ ^ 2 * ‖Y z‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs, ← RCLike.norm_conj (f z), ← norm_mul]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  have b3 : (dB j i 1 z / p ^ 2) ^ 2 + (dB j i Complex.I z / p ^ 2) ^ 2 ≤ (2 * c * ManyPoints.gap j z / p ^ 2) ^ 2 := by
    rw [div_pow, div_pow, div_pow, ← add_div]
    exact div_le_div_of_nonneg_right (hG z) (by positivity)
  generalize (conj (f z) * X z).re = a at b1 ⊢
  generalize (conj (f z) * Y z).re = b at b2 ⊢
  generalize dB j i 1 z / p ^ 2 = P at b3 ⊢
  generalize dB j i Complex.I z / p ^ 2 = R at b3 ⊢
  calc _ ≤ (P ^ 2 + R ^ 2) * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (P * b - R * a)]
    _ ≤ (2 * c * ManyPoints.gap j z / p ^ 2) ^ 2 * (‖f z‖ ^ 2 * (‖X z‖ ^ 2 + ‖Y z‖ ^ 2)) := mul_le_mul b3 (by linarith) (by positivity) (by positivity)
    _ = _ := by rw [← hs]; ring

theorem lower_aux (hN : ∀ j : Fin N, finRotate N j ≠ j) {j i : Fin N} {c : ℝ} (hc : 0 ≤ c) (hG : ∀ z, dB j i 1 z ^ 2 + dB j i Complex.I z ^ 2 ≤ (2 * c * ManyPoints.gap j z) ^ 2) :
    -(c ^ 2 * ‖cv none F‖ ^ 2) ≤ (⟪RootIILimit.bv F j, lv i F⟫_ℂ).re := by
  have h1 : ∀ δ : ℝ, 0 < δ → -(c ^ 2 * ‖cv none F‖ ^ 2) - 54 * √δ * ‖toQ F‖ * ‖lv i F‖ ≤ (⟪RootIILimit.bv F j, lv i F⟫_ℂ).re := fun δ hδ => by
    have e : ⟪RootIILimit.bv F j, lv i F⟫_ℂ = ⟪mulOp (wB hδ j) (cv none F), lv i F⟫_ℂ + ⟪RootIILimit.bv F j - mulOp (wB hδ j) (cv none F), lv i F⟫_ℂ := by rw [← inner_add_left, add_sub_cancel]
    have h2 := (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) (RootIILimit.bv F j - mulOp (wB hδ j) (cv none F)) (lv i F)).trans (mul_le_mul_of_nonneg_right (bond_reg F hδ j) (norm_nonneg _)))
    have h3 := (abs_le.1 h2).1
    have h4 := reg_lower F hN hδ hc hG
    rw [e, Complex.add_re]
    linarith
  have h2 : Tendsto (fun δ : ℝ => -(c ^ 2 * ‖cv none F‖ ^ 2) - 54 * √δ * ‖toQ F‖ * ‖lv i F‖) (𝓝[>] 0) (𝓝 (-(c ^ 2 * ‖cv none F‖ ^ 2) - 54 * √0 * ‖toQ F‖ * ‖lv i F‖)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact Continuous.tendsto (by fun_prop) 0
  rw [Real.sqrt_zero, mul_zero, zero_mul, zero_mul, sub_zero] at h2
  exact le_of_tendsto h2 (by filter_upwards [self_mem_nhdsWithin] with δ hδ using h1 δ hδ)

/-- **A bond against the Laplacian of one of its points is at least `−‖F‖²`**, with no bound on the bond. -/
theorem bond_lower (hN : ∀ j : Fin N, finRotate N j ≠ j) {j i : Fin N} (h : i = j ∨ i = finRotate N j) : -‖cv none F‖ ^ 2 ≤ (⟪RootIILimit.bv F j, lv i F⟫_ℂ).re := by
  have := lower_aux F hN (j := j) (i := i) zero_le_one fun z => by rw [dB_near (hN j) h, mul_one]
  rwa [one_pow, one_mul] at this

/-- **A bond against the Laplacian of another point is not negative.** -/
theorem bond_lower_far (hN : ∀ j : Fin N, finRotate N j ≠ j) {j i : Fin N} (h1 : i ≠ j) (h2 : i ≠ finRotate N j) : 0 ≤ (⟪RootIILimit.bv F j, lv i F⟫_ℂ).re := by
  have := lower_aux F hN (j := j) (i := i) le_rfl fun z => by rw [dB_far h1 h2, dB_far h1 h2]; simp
  simpa using this

/-- **The bonds against the Laplacians**: at least `−2 N ‖F‖²`. -/
theorem bonds_lower (hN : ∀ j : Fin N, finRotate N j ≠ j) : -(2 * N * ‖cv none F‖ ^ 2) ≤ (⟪∑ j, RootIILimit.bv F j, ∑ i, lv i F⟫_ℂ).re := by
  rw [sum_inner, Complex.re_sum]
  have h1 : ∀ j ∈ (Finset.univ : Finset (Fin N)), -(2 * ‖cv none F‖ ^ 2) ≤ (⟪RootIILimit.bv F j, ∑ i, lv i F⟫_ℂ).re := fun j _ => by
    rw [inner_sum, Complex.re_sum]
    have h2 : ∀ i ∈ (Finset.univ : Finset (Fin N)), (if i = j then -‖cv none F‖ ^ 2 else 0) + (if i = finRotate N j then -‖cv none F‖ ^ 2 else 0) ≤ (⟪RootIILimit.bv F j, lv i F⟫_ℂ).re := fun i _ => by
      have h3 := sq_nonneg ‖cv none F‖
      by_cases a : i = j
      · rw [if_pos a, if_neg fun b => hN j (b.symm.trans a), add_zero]; exact bond_lower F hN (Or.inl a)
      · by_cases b : i = finRotate N j
        · rw [if_neg a, if_pos b, zero_add]; exact bond_lower F hN (Or.inr b)
        · rw [if_neg a, if_neg b, add_zero]; exact bond_lower_far F hN a b
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum h2)
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j, Finset.sum_ite_eq' Finset.univ (finRotate N j), if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
    ring
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum h1)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end bond

/-! ## 2. The first waves -/

section core

variable {κ : Type*} (T : WaveSystem κ) {n : ℕ} (Y : Sys (QN (n + 1)) (HN (n + 1))) (g : ℕ → Fin (n + 1) → κ)

/-- The first `M` components of a state as a function of the core. -/
def wF (M : ℕ) (x : HN (n + 1)) : Core (n + 1) := ∑ k ∈ Finset.range M, ⟪Y.S.e k, x⟫_ℂ • T.waveC (g k)

variable {T Y g} (hj : ∀ q, Y.j.emb q = embN (n + 1) q) (hB : Y.B = coupOp (n + 1)) (hg : ∀ k, Y.S.e k = T.waveBasis (n + 1) (g k) ∧ Y.S.φ k = toQ (T.waveC (g k)))
include hj hB hg

omit hj hB in
theorem toQ_wF (M : ℕ) (x : HN (n + 1)) : toQ (wF T Y g M x) = Y.J M x := by
  rw [J_apply, wF, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, (hg k).2]

omit hB in
theorem cv_wF (M : ℕ) (x : HN (n + 1)) : cv none (wF T Y g M x) = Y.P M x := by
  show embN (n + 1) (toQ (wF T Y g M x)) = Y.j.emb (Y.J M x)
  rw [toQ_wF hg, hj]

omit hj hB in
/-- The Laplacians keep the first waves. -/
theorem P_lv_wF (M : ℕ) (x : HN (n + 1)) (i : Fin (n + 1)) : Y.P M (lv i (wF T Y g M x)) = lv i (wF T Y g M x) := by
  have h1 : lv i (wF T Y g M x) = ∑ k ∈ Finset.range M, (⟪Y.S.e k, x⟫_ℂ * (T.ev (g k i) : ℂ)) • Y.S.e k := by
    rw [wF, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, T.lv_waveC, (hg k).1, smul_smul]
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [map_smul]
  congr 1
  rw [P_apply, Finset.sum_eq_single k]
  · rw [orthonormal_iff_ite.1 Y.S.e.orthonormal, if_pos rfl, one_smul]
  · intro m _ hm; rw [orthonormal_iff_ite.1 Y.S.e.orthonormal, if_neg hm, zero_smul]
  · exact fun h => absurd hk h

/-- **The coupling on the first waves**: the bonds, cut to the first waves. -/
theorem bondM_wF (M : ℕ) (x : HN (n + 1)) : bondM Y M x = Y.P M (∑ j, RootIILimit.bv (wF T Y g M x) j) := ext_inner_left ℂ fun z => by
  rw [inner_bondM, ← toQ_wF hg M x, hB, inner_coupOp_core, ← hj, ← P_symm]; rfl

/-- **The Hamiltonian on the first waves**: the Laplacians, and the bonds cut to the first waves. -/
theorem hamM_wF (M : ℕ) (t : ℝ) (x : HN (n + 1)) : hamM Y M t x = ∑ i, lv i (wF T Y g M x) + (Y.ε t : ℂ) • Y.P M (∑ j, RootIILimit.bv (wF T Y g M x) j) := ext_inner_left ℂ fun z => by
  have h1 : Y.P M (∑ i, lv i (wF T Y g M x)) = ∑ i, lv i (wF T Y g M x) := by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => P_lv_wF hg M x i
  rw [inner_add_right, inner_smul_right, ← bondM_wF hj hB hg, inner_bondM, inner_hamM, inner_pert]
  have h2 : ⟪Y.J M z, Y.J M x⟫_ℂ = ⟪Y.P M z, Y.P M x⟫_ℂ + ⟪z, ∑ i, lv i (wF T Y g M x)⟫_ℂ := by
    have h3 : ⟪z, ∑ i, lv i (wF T Y g M x)⟫_ℂ = ⟪Y.P M z, ∑ i, lv i (wF T Y g M x)⟫_ℂ := by rw [P_symm, h1]
    rw [h3, ← toQ_wF hg M x, inner_toQ, cv_wF hj hg, inner_add_right, ← hj]
    rfl
  rw [h2]; ring

/-- **The Hamiltonian on a function of the first waves**, and what the bonds send out of the first waves. -/
theorem hamF_wF (M : ℕ) (t : ℝ) (x : HN (n + 1)) : hamF (Y.ε t) (wF T Y g M x) =
    hamM Y M t x + (Y.ε t : ℂ) • ((∑ j, RootIILimit.bv (wF T Y g M x) j) - Y.P M (∑ j, RootIILimit.bv (wF T Y g M x) j)) := by
  rw [hamM_wF hj hB hg, hamF, smul_sub]; abel

/-- The Hamiltonian against the coupling, from below. -/
theorem bondM_lower (hn : 1 ≤ n) (M : ℕ) (t : ℝ) {x : HN (n + 1)} (hx : ‖x‖ ≤ 1) : -(2 * ((n : ℝ) + 1)) ≤ (⟪hamM Y M t x, bondM Y M x⟫_ℂ).re := by
  obtain ⟨F, hF⟩ : ∃ F, F = wF T Y g M x := ⟨_, rfl⟩
  have h1 : Y.P M (∑ i, lv i F) = ∑ i, lv i F := by rw [map_sum, hF]; exact Finset.sum_congr rfl fun i _ => P_lv_wF hg M x i
  have h2 := bonds_lower F (rot_ne hn)
  have h3 : ‖cv none F‖ ^ 2 ≤ 1 := by
    rw [hF, cv_wF hj hg]; exact pow_le_one₀ (norm_nonneg _) ((norm_P_le Y M x).trans hx)
  rw [hamM_wF hj hB hg, bondM_wF hj hB hg, ← hF, re_add_smul_left, re_inner_self', ← P_symm, h1, re_inner_comm']
  have h4 : 0 ≤ Y.ε t * ‖Y.P M (∑ j, RootIILimit.bv F j)‖ ^ 2 := mul_nonneg (Y.nε t) (sq_nonneg _)
  push_cast at h2
  nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * ((n : ℝ) + 1))]

omit hg in
/-- The energy of the first waves is the form of the Hamiltonian on them. -/
theorem energyN_J (M : ℕ) (t : ℝ) (x : HN (n + 1)) : energyN (n + 1) (Y.ε t) (Y.J M x) = (⟪x, hamM Y M t x⟫_ℂ).re := by
  have e : Y.M t = formM (n + 1) (Y.ε t) := by show pert Y.B _ = _; rw [hB]
  rw [← re_inner_formM, re_hamM, e, ← hj]; rfl

omit hj hB hg in
theorem P_A (M : ℕ) (t : ℝ) {x : HN (n + 1)} (hx : Y.P M x = x) : Y.P M (Y.A M t x) = Y.A M t x := by
  rw [A_eq Y M t hx, map_smul, map_sub, map_smul, P_hamM, hx]

/-! ## 3. The slow curve -/

/-- **The finite evolution of the slow part**: it stays in the first waves, keeps its norm, does not gain energy, and the norm of the Hamiltonian on it grows slowly. -/
theorem curve_bounds (hε : ∀ t, Y.ε' t = -2 * Y.ε t) (hn : 1 ≤ n) {M : ℕ} {σ τ : ℝ} (hσ : σ ∈ Icc (-(M : ℝ)) M) (hτ : τ ∈ Icc (-(M : ℝ)) M) {u₀ : HN (n + 1)} (hP : Y.P M u₀ = u₀) (h1 : ‖u₀‖ ≤ 1) {t : ℝ} (ht : t ∈ Icc σ τ) :
    Y.P M (Y.sol M σ u₀ t) = Y.sol M σ u₀ t ∧ ‖Y.sol M σ u₀ t‖ = ‖u₀‖ ∧ (⟪Y.sol M σ u₀ t, hamM Y M t (Y.sol M σ u₀ t)⟫_ℂ).re ≤ (⟪u₀, hamM Y M σ u₀⟫_ℂ).re ∧
      ‖hamM Y M t (Y.sol M σ u₀ t)‖ ^ 2 ≤ ‖hamM Y M σ u₀‖ ^ 2 + 8 * Y.ε σ * ((n : ℝ) + 1) * (τ - σ) ∧ Y.ε t ≤ Y.ε σ := by
  have hε0 : ∀ t, Y.ε' t ≤ 0 := fun t => by rw [hε]; nlinarith [Y.nε t]
  have hanti : Antitone Y.ε := antitone_of_hasDerivAt_nonpos Y.dε hε0
  have hsub : Icc σ τ ⊆ Icc (-(M : ℝ)) M := Icc_subset_Icc hσ.1 hτ.2
  obtain ⟨u, hud⟩ : ∃ u, u = Y.sol M σ u₀ := ⟨_, rfl⟩
  have hu : Solves (Y.A M) M u := by rw [hud]; exact sol_solves hσ u₀
  have h0 : u σ = u₀ := by rw [hud]; exact sol_start hσ u₀
  have hPσ : Y.P M (u σ) = u σ := by rw [h0, hP]
  have hnorm : ∀ r ∈ Icc σ τ, ‖u r‖ = ‖u₀‖ := fun r hr => by rw [hud]; exact norm_sol hσ (hsub hr) u₀
  rw [← hud]
  have hE := sol_energy hu hε0 hσ hPσ (hsub ht) ht.1
  have hG := sol_growth hu (d := 2 * Y.ε σ) (b := 2 * ((n : ℝ) + 1)) hsub hPσ (fun r hr => ⟨hε0 r, by rw [hε]; linarith [hanti hr.1]⟩) (by have := Y.nε σ; positivity) (by positivity)
    (fun r hr => bondM_lower hj hB hg hn M r ((hnorm r hr).le.trans h1)) ht
  rw [h0] at hE hG
  refine ⟨sol_mem hu hσ hPσ (hsub ht), hnorm t ht, hE, hG.trans (add_le_add_right ?_ _), hanti ht.1⟩
  have h2 : 0 ≤ 8 * Y.ε σ * ((n : ℝ) + 1) := by have := Y.nε σ; positivity
  calc 2 * (2 * Y.ε σ) * (2 * ((n : ℝ) + 1)) * (t - σ) = 8 * Y.ε σ * ((n : ℝ) + 1) * (t - σ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [ht.2]) h2

/-- **The slow curve of a time-dependent system on the lattice.** `R` is the rate, `ħ R` the unit of the classical lattice. -/
theorem slow_of_sys (hε : ∀ t, Y.ε' t = -2 * Y.ε t) (hn : 1 ≤ n) {K : ℕ} {E k : ℝ} (hE : 0 ≤ E) (hk : 0 < k)
    (hK : ∀ {S : HN (n + 1) →L[ℂ] HN (n + 1)}, S.IsPositive → ∀ y : HN (n + 1), (⟪y, S y⟫_ℂ).re ≤ E + 1 →
      ∃ (i : ℕ) (u : HN (n + 1)), 1 ≤ i ∧ i ≤ K ∧ u + ((((2 : ℝ) ^ i)⁻¹ : ℝ) : ℂ) • S u = y ∧ (2 : ℝ) ^ i * ‖y - u‖ ^ 2 ≤ k ∧ ‖u‖ ≤ ‖y‖ ∧ (⟪u, S u⟫_ℂ).re ≤ (⟪y, S y⟫_ℂ).re)
    {L ħ R σ τ s η : ℝ} (hħ : 0 < ħ) (hR : 0 < R) (hrR : ∀ t, rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t = R) (hYr : ∀ t, Y.r t = R)
    (hYε : ∀ t, eps (gRen (fun _ _ => 1) ħ) n t = Y.ε t) (hYl : ∀ t, lamN T (n + 1) 0 (Y.ε t) = Y.l t) {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ t, V t σ = Y.V t σ)
    (hs : 0 ≤ s) (hs2 : (ħ * R) ^ 2 * (8 * Y.ε σ * ((n : ℝ) + 1) * (τ - σ)) ≤ s ^ 2) (hη : 0 < η) (q : QN (n + 1)) (hq1 : ‖embN (n + 1) q‖ ≤ 1) (hqE : ħ * R * energyN (n + 1) (Y.ε σ) q ≤ E) :
    ∃ (i : ℕ) (F F' : ℝ → Core (n + 1)), i ≤ K ∧ Slow T L ħ n σ τ V (embN (n + 1) q) k (2 ^ i) s η E F F' := by
  obtain ⟨ρ, hρd⟩ : ∃ ρ, ρ = ħ * R := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρd]; positivity
  rw [← hρd] at hs2 hqE
  obtain ⟨D, hD⟩ : ∃ D, D = √((E + η) / ρ + 1) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; exact Real.sqrt_nonneg _
  have hεσ := Y.nε σ
  obtain ⟨ζ, hζd⟩ : ∃ ζ, ζ = η / ((R + ρ) * Y.ε σ * D + 1) := ⟨_, rfl⟩
  have hζ : 0 < ζ := by rw [hζd]; positivity
  have hζ2 : (R + ρ) * Y.ε σ * (ζ * D) ≤ η := by
    have h1 : 0 < (R + ρ) * Y.ε σ * D + 1 := by positivity
    calc (R + ρ) * Y.ε σ * (ζ * D) = η * (((R + ρ) * Y.ε σ * D) / ((R + ρ) * Y.ε σ * D + 1)) := by rw [hζd]; field_simp
      _ ≤ η * 1 := mul_le_mul_of_nonneg_left ((div_le_one h1).2 (by linarith)) hη.le
      _ = η := mul_one _
  have hq2 : ρ * ((⟪q, Y.M σ q⟫_ℂ).re - ‖Y.j.emb q‖ ^ 2) ≤ E := by
    have e : Y.M σ = formM (n + 1) (Y.ε σ) := by show pert Y.B _ = _; rw [hB]
    rw [e, hj, re_inner_formM]; exact hqE
  have ev1 := (slow_start Y hK (σ := σ) hρ (half_pos hη) q (by rw [hj]; exact hq1) hq2).filter_mono ulf_le
  have ev2 := (bond_tail (Y := Y) hj (fun _ => 1) hζ).filter_mono ulf_le
  have ev3 : ∀ᶠ M : ℕ in (ulf : Filter ℕ), ‖Y.P M (Y.j.emb q) - Y.j.emb q‖ ≤ η / 2 := by
    have h := ((Y.P_tendsto (Y.j.emb q)).sub_const (Y.j.emb q)).norm
    rw [sub_self, norm_zero] at h
    exact ulf_le (h.eventually_le_const (half_pos hη))
  obtain ⟨M, ⟨i, u₀, -, i2, hP, hu1, hu2, hu3, hu4⟩, hM2, hM3, hM4, hσ, hτ⟩ := (ev1.and (ev2.and (ev3.and ((sol_unif Y σ τ q (half_pos hη)).and ((ev_mem σ).and (ev_mem τ)))))).exists
  have hsub : Icc σ τ ⊆ Icc (-(M : ℝ)) M := Icc_subset_Icc hσ.1 hτ.2
  have hb := fun {t : ℝ} (ht : t ∈ Icc σ τ) => curve_bounds hj hB hg hε hn hσ hτ hP hu1 ht
  have hsol : Solves (Y.A M) M (Y.sol M σ u₀) := sol_solves hσ u₀
  have hdist : ∀ t ∈ Icc σ τ, ‖Y.sol M σ u₀ t - Y.sol M σ (Y.j.emb q) t‖ ≤ √(k / 2 ^ i) + η / 2 := fun t ht => by
    rw [dist_sol hσ (hsub ht), ← sub_add_sub_cancel u₀ (Y.P M (Y.j.emb q))]
    refine (norm_add_le _ _).trans (add_le_add ?_ hM3)
    rw [norm_sub_rev]; exact hu2
  generalize Y.sol M σ u₀ = u at hb hsol hdist
  -- the energy, the form norm and the part that leaves the first waves
  have hen : ∀ t ∈ Icc σ τ, ρ * (⟪u t, hamM Y M t (u t)⟫_ℂ).re ≤ E + η / 2 := fun t ht => (mul_le_mul_of_nonneg_left (hb ht).2.2.1 hρ.le).trans hu4
  have hJ : ∀ t ∈ Icc σ τ, ‖toQ (wF T Y g M (u t))‖ ≤ D := fun t ht => by
    rw [toQ_wF hg, hD]
    refine Real.le_sqrt_of_sq_le ((norm_sq_le_inner (Y.oneM t) _).trans ?_)
    have h1 := re_hamM Y M t (u t)
    have h2 : (⟪u t, hamM Y M t (u t)⟫_ℂ).re ≤ (E + η) / ρ := by rw [le_div_iff₀ hρ, mul_comm]; linarith [hen t ht]
    have h3 : ‖Y.P M (u t)‖ ^ 2 ≤ 1 := by rw [(hb ht).1, (hb ht).2.1]; exact pow_le_one₀ (norm_nonneg _) hu1
    linarith
  obtain ⟨w, hw⟩ : ∃ w : ℝ → HN (n + 1), w = fun t => (∑ j, RootIILimit.bv (wF T Y g M (u t)) j) - Y.P M (∑ j, RootIILimit.bv (wF T Y g M (u t)) j) := ⟨_, rfl⟩
  have hw1 : ∀ t ∈ Icc σ τ, (R + ρ) * (Y.ε t * ‖w t‖) ≤ η := fun t ht => by
    have h1 : ‖w t‖ ≤ ζ * ‖toQ (wF T Y g M (u t))‖ := by
      have := hM2 (wF T Y g M (u t))
      simp only [Complex.ofReal_one, one_smul] at this
      rw [hw]; exact this
    have h2 : ‖w t‖ ≤ ζ * D := h1.trans (mul_le_mul_of_nonneg_left (hJ t ht) hζ.le)
    calc (R + ρ) * (Y.ε t * ‖w t‖) ≤ (R + ρ) * (Y.ε σ * (ζ * D)) := mul_le_mul_of_nonneg_left (mul_le_mul (hb ht).2.2.2.2 h2 (norm_nonneg _) hεσ) (by positivity)
      _ = (R + ρ) * Y.ε σ * (ζ * D) := by ring
      _ ≤ η := hζ2
  have hw2 : ∀ t ∈ Icc σ τ, 0 ≤ Y.ε t * ‖w t‖ := fun t _ => mul_nonneg (Y.nε t) (norm_nonneg _)
  have hham : ∀ t, hamF (Y.ε t) (wF T Y g M (u t)) = hamM Y M t (u t) + (Y.ε t : ℂ) • w t := fun t => by rw [hamF_wF hj hB hg, hw]
  have hnw : ∀ t, ‖(Y.ε t : ℂ) • w t‖ = Y.ε t * ‖w t‖ := fun t => by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Y.nε t)]
  have hcu : ContinuousOn u (Icc σ τ) := fun t ht => ((hsol t (hsub ht)).mono hsub).continuousWithinAt
  refine ⟨i, fun t => wF T Y g M (u t), fun t => wF T Y g M (Y.A M t (u t)), i2, ?_⟩
  constructor
  · refine ⟨M, g, fun k t => ⟪Y.S.e k, u t⟫_ℂ, fun k t => ⟪Y.S.e k, Y.A M t (u t)⟫_ℂ, fun _ => rfl, fun _ => rfl, fun k => ⟨fun t ht => ?_, ?_⟩⟩
    · have h1 := (hasDerivWithinAt_const t (Icc σ τ) (Y.S.e k)).inner ℂ ((hsol t (hsub ht)).mono hsub)
      rwa [inner_zero_left, add_zero] at h1
    · exact continuousOn_const.inner ((Y.cA M).continuousOn.clm_apply hcu)
  · intro t ht
    have h1 := (hb ht).1
    rw [hYε, hrR, hham, hYl, cv_wF hj hg, cv_wF hj hg, P_A M t h1, h1, A_eq Y M t h1, hYr]
    have e : (-Complex.I * (R : ℂ)) • (hamM Y M t (u t) - (Y.l t : ℂ) • u t) + (Complex.I * (R : ℂ)) • (hamM Y M t (u t) + (Y.ε t : ℂ) • w t - (Y.l t : ℂ) • u t) =
        (Complex.I * (R : ℂ)) • ((Y.ε t : ℂ) • w t) := by module
    rw [e, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, hnw]
    refine le_trans ?_ (hw1 t ht)
    exact mul_le_mul_of_nonneg_right (by linarith) (hw2 t ht)
  · intro t ht
    rw [cv_wF hj hg, (hb ht).1, hV, ← hj, ← sub_add_sub_cancel (u t) (Y.sol M σ (Y.j.emb q) t)]
    refine (norm_add_le _ _).trans ((add_le_add (hdist t ht) (hM4 t ht)).trans (le_of_eq ?_))
    ring
  · intro t ht
    rw [cv_wF hj hg, (hb ht).1, (hb ht).2.1]; exact hu1
  · intro t ht
    rw [hYε, hrR, ← hρd, toQ_wF hg, energyN_J hj hB]
    linarith [hen t ht]
  · intro t ht
    rw [hYε, hrR, ← hρd, hham]
    have h1 : ρ * ‖hamM Y M t (u t)‖ ≤ √(k * 2 ^ i) + s := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have h2 := mul_le_mul_of_nonneg_left (hb ht).2.2.2.1 (sq_nonneg ρ)
      have h3 : (ρ * ‖hamM Y M σ u₀‖) ^ 2 ≤ √(k * 2 ^ i) ^ 2 := pow_le_pow_left₀ (by positivity) hu3 2
      have h4 : 0 ≤ √(k * 2 ^ i) * s := by positivity
      nlinarith
    have h5 : ρ * ‖(Y.ε t : ℂ) • w t‖ ≤ η := by
      rw [hnw]; exact (mul_le_mul_of_nonneg_right (by linarith) (hw2 t ht)).trans (hw1 t ht)
    calc _ ≤ ρ * (‖hamM Y M t (u t)‖ + ‖(Y.ε t : ℂ) • w t‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hρ.le
      _ ≤ _ := by rw [mul_add]; exact add_le_add h1 h5

end core

/-! ## 4. The Gowdy lattices -/

/-- **Every evolution of bounded energy of the quantised Gowdy lattice has a slow curve near it.** The bound `Λ` of the cut `μ` depends only on `E` and `k`; the distance to the evolution is at most `√(k/μ)`, the norm of the Hamiltonian on the curve
`√(k μ)`, so their product is at most `k`; both up to `η`, and up to a term `ħ (n + 1)²/L · e^{−σ} √(8 (τ − σ))` that comes from the bonds. -/
theorem exists_slow {E k : ℝ} (hE : 0 ≤ E) (hk : 0 < k) : ∃ Λ : ℝ, 1 ≤ Λ ∧ ∀ {κ : Type*} (T : WaveSystem κ) {L ħ σ τ : ℝ} {n : ℕ} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}, 0 < L → 0 < ħ → 1 ≤ n → σ ≤ τ →
    IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V → ∀ q : QN (n + 1), ‖embN (n + 1) q‖ ≤ 1 →
      ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n σ * energyN (n + 1) (eps (gRen (fun _ _ => 1) ħ) n σ) q ≤ E → ∀ η : ℝ, 0 < η →
        ∃ μ ∈ Icc 1 Λ, ∃ F F' : ℝ → Core (n + 1), Slow T L ħ n σ τ V (embN (n + 1) q) k μ (ħ * ((n : ℝ) + 1) ^ 2 / L * (Real.exp (-σ) * √(8 * (τ - σ)))) η E F F' := by
  obtain ⟨K, hK⟩ := exists_split (E := E + 1) (k := k) (by linarith) hk
  refine ⟨2 ^ K, one_le_pow₀ one_le_two, fun {κ} T {L ħ σ τ n V} hL hħ hn hστ hV q hq1 hqE η hη => ?_⟩
  have hZ : 0 < ħ * (fun (_ : ℝ) (_ : ℕ) => (1 : ℝ)) ħ n := by simpa using hħ
  obtain ⟨hd, hc, hr⟩ := gRen_data (Z := fun _ _ => 1) (ħ := ħ) (L := L) n hZ hL
  obtain ⟨Cc, hCc⟩ := exists_coupC (n + 1)
  have hVY : ∀ t, V t σ = (latSys T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n hd hc hr).V t σ := fun t =>
    (latSys T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n hd hc hr).eq_V Cc hCc hV.refl hV.continuous (fun σ x => weakAt_of_flow T hd hc hr hV Cc hCc σ x) t σ
  obtain ⟨g, hg⟩ := inCore_spec0 (Y := latSys T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n hd hc hr) T rfl HEq.rfl
  have hrate : ∀ t, rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t = ħ * ((n : ℝ) + 1) / (2 * L) := fun t => by rw [gRen_rate (Z := fun _ _ => 1) (ħ := ħ) n hZ hL t, mul_one]
  have heps : ∀ t, eps (gRen (fun _ _ => 1) ħ) n t = Real.exp (-2 * t) / ħ ^ 2 := fun t => by rw [gRen_eps (Z := fun _ _ => 1) (ħ := ħ) n hZ.le t, mul_one]
  have hs2 : (ħ * (ħ * ((n : ℝ) + 1) / (2 * L))) ^ 2 * (8 * eps (gRen (fun _ _ => 1) ħ) n σ * ((n : ℝ) + 1) * (τ - σ)) ≤ (ħ * ((n : ℝ) + 1) ^ 2 / L * (Real.exp (-σ) * √(8 * (τ - σ)))) ^ 2 := by
    have e1 : Real.exp (-2 * σ) = Real.exp (-σ) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h0 : 0 ≤ τ - σ := sub_nonneg.2 hστ
    rw [heps, e1, mul_pow (ħ * ((n : ℝ) + 1) ^ 2 / L), mul_pow (Real.exp (-σ)), Real.sq_sqrt (by positivity)]
    have e2 : (ħ * (ħ * ((n : ℝ) + 1) / (2 * L))) ^ 2 * (8 * (Real.exp (-σ) ^ 2 / ħ ^ 2) * ((n : ℝ) + 1) * (τ - σ)) = (ħ ^ 2 * Real.exp (-σ) ^ 2 * (8 * (τ - σ)) / L ^ 2) * (((n : ℝ) + 1) ^ 3 / 4) := by
      field_simp; ring
    have e3 : (ħ * ((n : ℝ) + 1) ^ 2 / L) ^ 2 * (Real.exp (-σ) ^ 2 * (8 * (τ - σ))) = (ħ ^ 2 * Real.exp (-σ) ^ 2 * (8 * (τ - σ)) / L ^ 2) * ((n : ℝ) + 1) ^ 4 := by
      field_simp
    rw [e2, e3]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : ((n : ℝ) + 1) ^ 3 ≤ ((n : ℝ) + 1) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    have h3 : 0 ≤ ((n : ℝ) + 1) ^ 3 := by positivity
    linarith
  obtain ⟨i, F, F', hi, hF⟩ := slow_of_sys (T := T) (Y := latSys T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n hd hc hr) (fun _ => rfl) rfl hg
    (fun t => by
      show -2 * Real.exp (-2 * t) / (ħ * 1) ^ 2 = -2 * eps (gRen (fun _ _ => 1) ħ) n t
      rw [heps, mul_one]; ring)
    hn hE hk hK (L := L) (R := ħ * ((n : ℝ) + 1) / (2 * L)) hħ (by positivity) hrate hrate (fun _ => rfl) (fun _ => rfl) hVY (by have := sub_nonneg.2 hστ; positivity) hs2 hη q hq1
    (by rw [hrate] at hqE; exact hqE)
  exact ⟨2 ^ i, ⟨one_le_pow₀ one_le_two, pow_le_pow_right₀ one_le_two hi⟩, F, F', hF⟩

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.bonds_lower
#print axioms RH.GravityLaw.EinsteinLimit.curve_bounds
#print axioms RH.GravityLaw.EinsteinLimit.exists_slow
