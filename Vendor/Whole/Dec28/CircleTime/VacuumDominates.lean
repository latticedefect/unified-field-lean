import Vendor.Whole.Dec25.RootIILimit.GibbsLattice
import Vendor.Whole.Dec25.CircleBox.SpaceHeat

/-!
# Every word lies under the vacuum, and `UniformField` is a statement about the vacuum alone

* **`heat_nonneg`**: the Euclidean evolution of the **coupled** circle, `e^{−t(H − E₀)}` at every coupling `ε ≥ 0`, maps nonnegative states to nonnegative states. The tree had it for
  uncoupled tables (`CircleBox.heatN_nonneg`); the proof is that one, with the resolvent of the coupled form.
* `exists_heat_kernel`: so for `t > 0` it has a nonnegative square-integrable kernel; **`heat_dominated`**: so it keeps `|x| ≤ |y|` for `y ≥ 0`.
* **`word_le_vac`**: `|word w| ≤ |vac|` almost everywhere, for every word, at every number of points, every coupling and all insertions: the evolution fixes the vacuum and an
  exponential does not change the modulus.
* `phase_word_le`: so `‖(e^{iΦ} − 1) word w‖ ≤ ‖(e^{iΦ} − 1) vac‖`.
* **`uniformField_iff_vacuum`**: `UniformField` (`ManyPoints/Compactness.lean`), a statement about all words, is `VacuumField`: the characteristic function `⟪vac, e^{iΦ_v(h)} vac⟫`
  of each smeared field in the vacuum tends to `1` as `h → 0`, uniformly in the number of points. Nothing is assumed about the insertions or the couplings.

**Triviality.** Positivity and domination hold for any Hamiltonian whose form the modulus does not increase. The reduction to the vacuum uses that every letter is an evolution or a
multiplication by a phase; it would fail for letters that are not multiplications.

Used by name: `res_nonneg'`, `massOp`, `isClosed_nonneg`, `nonneg_smul`, `diag_tendsto`, `ext_basis`, `diag_basis` (`CircleBox/SpaceHeat.lean`), `HasK`, `ae_row`, `integrable_row_mul`
(`SpaceKernel.lean`), `exists_kernel` (`SpacePositive.lean`), `abs_energy` (`Modulus.lean`), `Nonneg`, `nonneg_absV` (`GroundState.lean`), `IsGround.abs`, `vac_unique`, `isGround_vac`,
`heat_vac` (`ManyPoints/`), `eigSpec` (`FlipHeat.lean`), `levels_lattice` (`GibbsLattice.lean`), `contraction_sub_sq` (`Compactness.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.CircleTime

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.CircleBox

open scoped Topology InnerProductSpace NNReal ENNReal ComplexConjugate

variable {κ : Type*} (T : WaveSystem κ)

/-! ## 1. The coupled evolution is positive -/

/-- The form of `H + 1 + r`, `H` the coupled Hamiltonian. -/
def formR (N : ℕ) (ε r : ℝ) : QN N →L[ℂ] QN N := formM N ε + (r : ℂ) • massOp N

theorem one_le_formR (N : ℕ) {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 ≤ r) : 1 ≤ formR N ε r := by
  refine (one_le_formM N hε).trans ?_
  rw [formR, ContinuousLinearMap.le_def, add_sub_cancel_left]
  exact massOp_pos.smul_of_nonneg (by exact_mod_cast hr)

theorem inner_formR {N : ℕ} (ε r : ℝ) (u v : QN N) :
    ⟪u, formR N ε r v⟫_ℂ = ⟪u, formM N ε v⟫_ℂ + r * ⟪embN N u, embN N v⟫_ℂ := by
  rw [formR, add_apply, smul_apply, inner_add_right, inner_smul_right, inner_massOp]

/-- `(H + 1 + r)⁻¹`. -/
def resE (N : ℕ) (ε r : ℝ) : HN N →L[ℂ] HN N := res (formE T N) (formR N ε r)

theorem resE_nonneg {N : ℕ} {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 ≤ r) {f : HN N} (hf : Nonneg f) : Nonneg (resE T N ε r f) := by
  refine res_nonneg' T (one_le_formR N hε hr) (fun u => ?_) hf
  obtain ⟨v, h1, h2⟩ := abs_energy T ε u
  refine ⟨v, h1, ?_⟩
  have hs : ∀ w : QN N, (⟪w, formR N ε r w⟫_ℂ).re = (⟪w, formM N ε w⟫_ℂ).re + r * ‖embN N w‖ ^ 2 := fun w => by
    rw [inner_formR, Complex.add_re, Complex.re_ofReal_mul]
    congr 2
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hs, hs, h1, norm_absV]
  linarith

section heat

variable (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)

theorem resE_basis {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : resE T (n + 1) ε r (eigB T (n + 1) hε k) =
    (((1 + r + lamN T (n + 1) k ε)⁻¹ : ℝ) : ℂ) • eigB T (n + 1) hε k := by
  have hl : 0 ≤ lamN T (n + 1) k ε := (lam_nonneg (N := n + 1) T hε).trans (lamN_mono T (n + 1) hε (Nat.zero_le k))
  have hne : ((1 + r + lamN T (n + 1) k ε : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (1 + r + lamN T (n + 1) k ε : ℝ) ≠ 0)
  have h := (res_eq_iff (formE T (n + 1)) (one_le_formR (n + 1) hε hr)
    ((((1 + r + lamN T (n + 1) k ε)⁻¹ : ℝ) : ℂ) • (eigSpec T n hε).φ k) ((eigSpec T n hε).e k)).2 fun v => by
      have e1 : ⟪v, formM (n + 1) ε ((eigSpec T n hε).φ k)⟫_ℂ = (1 + (lamN T (n + 1) k ε : ℂ)) * ⟪(formE T (n + 1)).emb v, (eigSpec T n hε).e k⟫_ℂ :=
        (eigSpec T n hε).eig k v
      have e2 : ⟪embN (n + 1) v, embN (n + 1) ((eigSpec T n hε).φ k)⟫_ℂ = ⟪(formE T (n + 1)).emb v, (eigSpec T n hε).e k⟫_ℂ := by
        rw [← (eigSpec T n hε).emb_φ]; rfl
      rw [map_smul, qsmul_right, inner_formR, e1, e2]
      push_cast at hne ⊢
      field_simp
      ring
  refine h.trans ?_
  rw [map_smul, (eigSpec T n hε).emb_φ]
  rfl

theorem heat_basis (c t : ℝ≥0) (k : ℕ) : heat T (n + 1) hε c t (eigB T (n + 1) hε k) =
    ((Real.exp (-(t * c * levN T n ε k)) : ℝ) : ℂ) • eigB T (n + 1) hε k :=
  diag_basis (eigB T (n + 1) hε) (norm_decay_le T (n + 1) hε c t) k

/-- **The coupled evolution maps nonnegative states to nonnegative states.** -/
theorem heat_nonneg (c t : ℝ≥0) {f : HN (n + 1)} (hf : Nonneg f) : Nonneg (heat T (n + 1) hε c t f) := by
  set s : ℝ := t * c with hs
  have hh : 0 ≤ s := by positivity
  have hl : ∀ j, 0 ≤ levN T n ε j := (levels_lattice T n hε).nonneg
  have hl0 : 0 ≤ lamN T (n + 1) 0 ε := lam_nonneg (N := n + 1) T hε
  rcases hh.eq_or_lt with h0 | hpos
  · have : heat T (n + 1) hε c t = 1 := ext_basis (eigB T (n + 1) hε) fun k => by rw [heat_basis, ← hs, ← h0]; simp
    rw [this]; exact hf
  -- the multipliers `(1 + s (λ − λ₀) / m)^{-m}`
  have hb : ∀ (m j : ℕ), ‖(((1 + s * levN T n ε j / m) ^ m)⁻¹ : ℝ)‖ ≤ 1 := fun m j => by
    have h1 : 1 ≤ 1 + s * levN T n ε j / m := le_add_of_nonneg_right (by have := hl j; positivity)
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  have hb' : ∀ (m j : ℕ), ‖((((1 + s * levN T n ε j / m) ^ m)⁻¹ : ℝ) : ℂ)‖ ≤ 1 := fun m j => by
    rw [Complex.norm_real]; exact hb m j
  have hlim := diag_tendsto (eigB T (n + 1) hε) hb' (norm_decay_le T (n + 1) hε c t) (fun j => by
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    rw [Real.exp_neg]
    exact (Real.tendsto_one_add_div_pow_exp (s * levN T n ε j)).inv₀ (Real.exp_pos _).ne') f
  refine isClosed_nonneg.mem_of_tendsto hlim ?_
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (s * (1 + lamN T (n + 1) 0 ε))
  filter_upwards [eventually_ge_atTop (m₀ + 1)] with m hm
  have hm1 : s * (1 + lamN T (n + 1) 0 ε) ≤ m := hm₀.trans (by exact_mod_cast (Nat.le_succ m₀).trans hm)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (Nat.succ_pos m₀).trans_le hm
  have hr : 0 ≤ (m : ℝ) / s - 1 - lamN T (n + 1) 0 ε := by
    have : 1 + lamN T (n + 1) 0 ε ≤ (m : ℝ) / s := by rw [le_div_iff₀ hpos]; linarith
    linarith
  let X : HN (n + 1) →L[ℂ] HN (n + 1) := (((m : ℝ) / s : ℝ) : ℂ) • resE T (n + 1) ε ((m : ℝ) / s - 1 - lamN T (n + 1) 0 ε)
  have hX : ∀ j, X (eigB T (n + 1) hε j) = (((1 + s * levN T n ε j / m)⁻¹ : ℝ) : ℂ) • eigB T (n + 1) hε j := fun j => by
    show (((m : ℝ) / s : ℝ) : ℂ) • resE T (n + 1) ε _ _ = _
    rw [resE_basis T n hε hr, smul_smul, ← Complex.ofReal_mul]
    congr 2
    have hj := hl j
    have hp : 0 < (m : ℝ) + s * levN T n ε j := by positivity
    rw [show 1 + ((m : ℝ) / s - 1 - lamN T (n + 1) 0 ε) + lamN T (n + 1) j ε = ((m : ℝ) + s * levN T n ε j) / s by rw [levN]; field_simp; ring,
      show 1 + s * levN T n ε j / m = ((m : ℝ) + s * levN T n ε j) / m by field_simp, inv_div, inv_div]
    field_simp
  have hXp : ∀ (p j : ℕ), (X ^ p) (eigB T (n + 1) hε j) = (((1 + s * levN T n ε j / m)⁻¹ : ℝ) : ℂ) ^ p • eigB T (n + 1) hε j := fun p j => by
    induction p with
    | zero => simp
    | succ p ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hX, smul_smul, pow_succ]
  have e : Evolution.diag (eigB T (n + 1) hε) (fun j => ((((1 + s * levN T n ε j / m) ^ m)⁻¹ : ℝ) : ℂ)) 1 (hb' m) = X ^ m :=
    ext_basis (eigB T (n + 1) hε) fun j => by
      rw [diag_basis, hXp, ← Complex.ofReal_pow, inv_pow]
  have hXn : ∀ p : ℕ, Nonneg ((X ^ p) f) := fun p => by
    induction p with
    | zero => simpa using hf
    | succ p ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact nonneg_smul (by positivity) (resE_nonneg T hε hr ih)
  show Nonneg _
  rw [e]
  exact hXn m

/-- **The coupled evolution has a nonnegative square-integrable kernel.** -/
theorem exists_heat_kernel {c t : ℝ≥0} (h : 0 < (t : ℝ) * c) : ∃ K : (Fin (n + 1) → ℍ) → (Fin (n + 1) → ℍ) → ℝ≥0∞,
    HasK (muN (n + 1)) (heat T (n + 1) hε c t) K := by
  refine exists_kernel (ν := muN (n + 1)) (eigB T (n + 1) hε) (m := fun k => Real.exp (-(t * c * levN T n ε k))) ?_ (heat_basis T n hε c t)
    fun f hf => heat_nonneg T n hε c t hf
  refine ((levels_lattice T n hε).summable (2 * (t * c)) (by positivity)).congr fun k => ?_
  rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- **The coupled evolution keeps an inequality of moduli.** -/
theorem heat_dominated (c t : ℝ≥0) {x y : HN (n + 1)} (hy : Nonneg y) (h : ∀ᵐ z ∂muN (n + 1), ‖x z‖ ≤ ‖y z‖) :
    ∀ᵐ z ∂muN (n + 1), ‖heat T (n + 1) hε c t x z‖ ≤ ‖heat T (n + 1) hε c t y z‖ := by
  rcases (show 0 ≤ (t : ℝ) * c by positivity).eq_or_lt with h0 | hpos
  · have : heat T (n + 1) hε c t = 1 := ext_basis (eigB T (n + 1) hε) fun k => by rw [heat_basis, ← h0]; simp
    rw [this]; exact h
  obtain ⟨K, hK⟩ := exists_heat_kernel T n hε hpos
  filter_upwards [hK.ae x, hK.ae y, ae_row hK.meas hK.fin] with z a b hr
  have nk : ∀ (u : HN (n + 1)) z', ‖((K z z').toReal : ℂ) * u z'‖ = (K z z').toReal * ‖u z'‖ := fun u z' => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have e : ∫ z', ((K z z').toReal : ℂ) * y z' ∂muN (n + 1) = ((∫ z', (K z z').toReal * ‖y z'‖ ∂muN (n + 1) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (hy.mono fun z' hz => ?_)
    show ((K z z').toReal : ℂ) * y z' = (((K z z').toReal * ‖y z'‖ : ℝ) : ℂ)
    rw [Complex.ofReal_mul, ← hz]
  rw [a, b, e, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg fun z' => mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (integrable_row_mul hK.meas hr x).norm
    ((integrable_row_mul hK.meas hr y).norm.congr (ae_of_all _ fun z' => nk y z')) ?_)
  filter_upwards [h] with z' hz
  show ‖((K z z').toReal : ℂ) * x z'‖ ≤ (K z z').toReal * ‖y z'‖
  rw [nk]
  exact mul_le_mul_of_nonneg_left hz ENNReal.toReal_nonneg

theorem norm_absV_ae {N : ℕ} (F : HN N) : ∀ᵐ z ∂muN N, ‖absV F z‖ = ‖F z‖ := by
  filter_upwards [absV_ae F] with z a
  rw [a, Complex.norm_real, norm_norm]

/-- The evolution fixes the modulus of the vacuum. -/
theorem heat_absV_vac (c t : ℝ≥0) : heat T (n + 1) hε c t (absV (vac T (n + 1) hε)) = absV (vac T (n + 1) hε) := by
  obtain ⟨a, -, ha⟩ := vac_unique T (n + 1) hε ((isGround_vac T (n + 1) hε).abs hε) (by rw [norm_absV, norm_vac])
  rw [ha, map_smul, heat_vac]

end heat

/-! ## 2. The words -/

section words

variable (L : ℝ) (g : ℕ → ℝ) (A : ℕ → ℕ → Obs)

/-- **Every word is at most the vacuum in modulus, almost everywhere**, whatever the number of points, the couplings and the insertions. -/
theorem word_le_vac (n : ℕ) (w : List (Letter L)) : ∀ᵐ z ∂muN (n + 1), ‖word T L g A n w z‖ ≤ ‖vac T (n + 1) (epsL_nonneg g n) z‖ := by
  induction w with
  | nil => exact ae_of_all _ fun _ => le_rfl
  | cons l w ih =>
    cases l with
    | evolve t =>
      have k := norm_absV_ae (vac T (n + 1) (epsL_nonneg g n))
      have h := heat_dominated T n (epsL_nonneg g n) (scaleL L g n) t (nonneg_absV (vac T (n + 1) (epsL_nonneg g n)))
        (x := word T L g A n w) (by filter_upwards [ih, k] with z a b; rwa [b])
      rw [heat_absV_vac] at h
      filter_upwards [h, k] with z a b
      rw [b] at a
      exact a
    | weyl v h =>
      filter_upwards [ih, phaseOp_ae (smear L A n v h) (word T L g A n w)] with z a b
      show ‖phaseOp (smear L A n v h) (word T L g A n w) z‖ ≤ _
      rw [b, norm_mul, norm_phase, one_mul]
      exact a

/-- **A phase moves no word more than it moves the vacuum.** -/
theorem phase_word_le (n : ℕ) (s : C(Fin (n + 1) → ℍ, ℝ)) (w : List (Letter L)) : ‖phaseOp s (word T L g A n w) - word T L g A n w‖ ≤
    ‖phaseOp s (vac T (n + 1) (epsL_nonneg g n)) - vac T (n + 1) (epsL_nonneg g n)‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Lp.coeFn_sub (phaseOp s (word T L g A n w)) (word T L g A n w), phaseOp_ae s (word T L g A n w),
    Lp.coeFn_sub (phaseOp s (vac T (n + 1) (epsL_nonneg g n))) (vac T (n + 1) (epsL_nonneg g n)), phaseOp_ae s (vac T (n + 1) (epsL_nonneg g n)),
    word_le_vac T L g A n w] with z a b c d e
  rw [a, c, Pi.sub_apply, Pi.sub_apply, b, d, ← sub_one_mul, ← sub_one_mul, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left e (norm_nonneg _)

/-- The bound of `UniformField` at one word, from the vacuum. -/
theorem latK_field_le (n v : ℕ) (h : Test L) (w : List (Letter L)) : ‖latK T L g A n w (Letter.weyl v h :: w) - latK T L g A n w w‖ ≤
    ‖phaseOp (smear L A n v h) (vac T (n + 1) (epsL_nonneg g n)) - vac T (n + 1) (epsL_nonneg g n)‖ := by
  have e : latK T L g A n w (Letter.weyl v h :: w) - latK T L g A n w w =
      ⟪word T L g A n w, phaseOp (smear L A n v h) (word T L g A n w) - word T L g A n w⟫_ℂ := by
    rw [inner_sub_right]; rfl
  rw [e]
  exact ((norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_word_le T L g A n w))).trans (phase_word_le T L g A n _ w)

/-- **The characteristic function of each smeared field in the vacuum is continuous at `0`, uniformly in the number of points.** -/
def VacuumField : Prop := ∀ (v : ℕ) (η : ℝ), 0 < η → ∃ (r : ℕ) (δ : ℝ), 0 < δ ∧ ∀ (n : ℕ) (h : Test L), Test.Small r δ h →
  ‖latK T L g A n [] [Letter.weyl v h] - 1‖ ≤ η

/-- **`UniformField` is a statement about the vacuum alone.** -/
theorem uniformField_iff_vacuum : UniformField T g A L ↔ VacuumField T L g A := by
  constructor
  · intro H v η hη
    obtain ⟨r, δ, h1, h2⟩ := H v [] η hη
    refine ⟨r, δ, h1, fun n h hh => ?_⟩
    have := h2 n h hh
    rwa [(latK_axioms T L g A n).normalised] at this
  · intro H v w η hη
    obtain ⟨r, δ, h1, h2⟩ := H v (η ^ 2 / 2) (by positivity)
    refine ⟨r, δ, h1, fun n h hh => (latK_field_le T L g A n v h w).trans ?_⟩
    have k := h2 n h hh
    rw [← (latK_axioms T L g A n).normalised] at k
    exact le_of_sq_bound hη (contraction_sub_sq (norm_phaseOp_le _ _)) k

end words

end RH.GravityLaw.CircleTime

#print axioms RH.GravityLaw.CircleTime.heat_nonneg
#print axioms RH.GravityLaw.CircleTime.exists_heat_kernel
#print axioms RH.GravityLaw.CircleTime.heat_dominated
#print axioms RH.GravityLaw.CircleTime.word_le_vac
#print axioms RH.GravityLaw.CircleTime.phase_word_le
#print axioms RH.GravityLaw.CircleTime.uniformField_iff_vacuum
