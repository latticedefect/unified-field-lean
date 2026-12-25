import Vendor.Whole.Dec25.RootIILimit.TimesEnergy

/-!
# The gap of the lattice Hamiltonian of one time, and what a smeared field does to the lowest state

`gapN T n ε = λ_1(ε) − λ_0(ε)`: the gap of the Hamiltonian of `n + 1` points at the coupling `ε`, before the rate of the evolution (which is of the size `n + 1`).

* **`gap_le_enN`**: `gapN · ‖x − ⟪vac, x⟫ vac‖² ≤ enN`: a state of the form domain with little energy above the lowest one is near the line of the lowest state.
* **`insertion_near_line`**: for an insertion with `Slope C`, `(n + 1) · gapN · ‖e^{iΦ} vac − ⟪vac, e^{iΦ} vac⟫ vac‖² ≤ 4 C² L² sup|h|²`, at every coupling and every `n`.
  So where `(n + 1) · gapN → ∞` the exponential of a smeared field only multiplies the lowest state by a number.
* `gap_zero`: at the coupling `0` the gap is at least one `γ > 0` for every number of points; `gap_lower`: `gapN ε ≥ γ − ε (n + 1) e₀/π²`, `e₀` the lowest
  eigenvalue of one point.

Used by name: `Spectral.rayleigh_ge`, `lamAt_eq` (`ManyPoints/Eigenvalues.lean`, `Perturbation.lean`), `lamN_zero`, `lamN_bounds` (`Coupled.lean`), `isGround_vac`, `vac_unique`
(`Vacuum.lean`), `lowest_wave` (`GroundOne.lean`), `insertion_energy`, `enN_vac` (`TimesEnergy.lean`). New: the statements above. The first is a fact about any closed form with
compact embedding; the table enters through `Slope`, `lowest_wave` and the constants.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal Real ComplexConjugate

/-! ## 1. The gap controls the distance to the lowest state -/

universe u

/-- For a closed form with compact embedding whose lowest state is `v`. -/
theorem gap_form {H : Type u} {Q : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    [CompleteSpace Q] {j : FormEmb Q H} {M : Q →L[ℂ] Q} (S : Spectral j M) (hM : 1 ≤ M) {v : H} {q₀ : Q} (hv : j.emb q₀ = v) (hn : ‖v‖ = 1)
    (h2 : ∀ w, ⟪w, M q₀⟫_ℂ = ((1 + S.lam 0 : ℝ) : ℂ) * ⟪j.emb w, v⟫_ℂ) (h3 : ∃ c : ℂ, S.e 0 = c • v) (q : Q) :
    (S.lam 1 - S.lam 0) * ‖j.emb q - ⟪v, j.emb q⟫_ℂ • v‖ ^ 2 ≤ (⟪q, M q⟫_ℂ).re - (1 + S.lam 0) * ‖j.emb q‖ ^ 2 := by
  set c := ⟪v, j.emb q⟫_ℂ with hc
  set p := q - c • q₀ with hp
  have e1 : j.emb p = j.emb q - c • v := by rw [hp, map_sub, map_smul, hv]
  have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hn]; simp
  have o1 : ⟪v, j.emb p⟫_ℂ = 0 := by rw [e1, inner_sub_right, inner_smul_right, hvv, ← hc]; ring
  have o2 : ⟪j.emb p, v⟫_ℂ = 0 := by rw [← inner_conj_symm, o1, map_zero]
  obtain ⟨d, hd⟩ := h3
  have k1 := S.rayleigh_ge hM 1 p fun k hk => by
    obtain rfl : k = 0 := by omega
    rw [hd, inner_smul_left, o1, mul_zero]
  have e2 : q = p + c • q₀ := by rw [hp]; abel
  have m1 : ⟪p, M q₀⟫_ℂ = 0 := by rw [h2, o2, mul_zero]
  have m2 : ⟪q₀, M p⟫_ℂ = 0 := by rw [← symm_of_one_le hM, ← inner_conj_symm, m1, map_zero]
  have m3 : ⟪q₀, M q₀⟫_ℂ = ((1 + S.lam 0 : ℝ) : ℂ) := by rw [h2, hv, hvv, mul_one]
  have e3 : ⟪q, M q⟫_ℂ = ⟪p, M p⟫_ℂ + ((‖c‖ ^ 2 * (1 + S.lam 0) : ℝ) : ℂ) := by
    conv_lhs => rw [e2]
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right, m1, m2, m3]
    have := Complex.conj_mul' c
    push_cast
    rw [← this]
    ring
  have e4 : ‖j.emb q‖ ^ 2 = ‖j.emb p‖ ^ 2 + ‖c‖ ^ 2 := by
    have e5 : j.emb q = j.emb p + c • v := by rw [e1]; abel
    have := @norm_add_sq ℂ _ _ _ _ (j.emb p) (c • v)
    rw [← e5, inner_smul_right, o2, mul_zero, norm_smul, hn, mul_one] at this
    simpa using this
  have e6 : (⟪q, M q⟫_ℂ).re = (⟪p, M p⟫_ℂ).re + ‖c‖ ^ 2 * (1 + S.lam 0) := by rw [e3, Complex.add_re, Complex.ofReal_re]
  rw [← e1, e6, e4]
  nlinarith

variable {κ : Type*} (T : WaveSystem κ) (n : ℕ)

/-- The gap of the Hamiltonian of `n + 1` points at the coupling `ε`. -/
def gapN (ε : ℝ) : ℝ := lamN T (n + 1) 1 ε - lamN T (n + 1) 0 ε

theorem gapN_pos {ε : ℝ} (hε : 0 ≤ ε) : 0 < gapN T n ε := sub_pos.2 (lamN_gap T hε)

/-- **A state with little energy above the lowest one is near the line of the lowest state.** -/
theorem gap_le_enN {ε : ℝ} (hε : 0 ≤ ε) (q : QN (n + 1)) :
    gapN T n ε * ‖embN (n + 1) q - ⟪vac T (n + 1) hε, embN (n + 1) q⟫_ℂ • vac T (n + 1) hε‖ ^ 2 ≤ enN T n ε q := by
  have := separable_HN T (n + 1)
  let S := specAt (not_finiteDimensional_HN T (n + 1)) (spec0 T (n + 1)) (coupOp_isPositive (n + 1)) ε hε
  have h : ∀ k, lamN T (n + 1) k ε = S.lam k := fun k =>
    lamAt_eq (not_finiteDimensional_HN T (n + 1)) (spec0 T (n + 1)) (coupOp_isPositive (n + 1)) hε S k
  obtain ⟨q₀, h1, h2⟩ := isGround_vac T (n + 1) hε
  have hg : IsGround T (n + 1) ε (S.e 0) := (isGround_iff_ham T (n + 1) hε _).2 (by
    rw [h]; exact S.op_eigen (one_le_formM (n + 1) hε) 0)
  obtain ⟨c, -, hc⟩ := vac_unique T (n + 1) hε hg (S.e.orthonormal.1 0)
  have k := gap_form S (one_le_formM (n + 1) hε) (v := vac T (n + 1) hε) (q₀ := q₀) h1 (norm_vac _ _ _)
    (fun w => by rw [h2, h]; push_cast; rfl) ⟨c, hc⟩ q
  rw [enN_eq, gapN, h, h]
  exact k

/-! ## 2. One insertion on the lowest state -/

variable {L : ℝ}

/-- **An insertion moves the lowest state off its line by at most `(gap · (n + 1))^{-1/2}`**, whatever the coupling. -/
theorem insertion_near_line {B : ℕ → ℕ → Obs} {C b : ℝ} {v : ℕ} (hB : Slope C (B n v)) (h : Test L) (hb : ∀ x, |h.1 x| ≤ b) {ε : ℝ} (hε : 0 ≤ ε) :
    ((n : ℝ) + 1) * gapN T n ε * ‖phaseU (smear L B n v h) (vac T (n + 1) hε) -
      ⟪vac T (n + 1) hε, phaseU (smear L B n v h) (vac T (n + 1) hε)⟫_ℂ • vac T (n + 1) hε‖ ^ 2 ≤ 4 * C ^ 2 * (L ^ 2 * b ^ 2) := by
  obtain ⟨m, m', γ, -, h1, h2, -, h3⟩ := insertion_energy T hB h hb
  obtain ⟨q, e1, e2⟩ := enN_vac T n hε
  have k1 := h3 ε q
  rw [e2, e1, norm_vac] at k1
  have k2 := enN_nonneg T n hε (m' q)
  have k3 := gap_le_enN T n hε (m q)
  rw [h2, e1] at k3
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [mul_assoc]
  have k4 := mul_le_mul_of_nonneg_left (k3.trans (show enN T n ε (m q) ≤ 2 * γ by linarith)) hn.le
  linarith

/-! ## 3. A gap that does not depend on the number of points, at weak coupling of neighbours -/

/-- **At the coupling `0` the gap is bounded below uniformly in the number of points**, and the lowest eigenvalue is `(n + 1) e₀`. -/
theorem gap_zero : ∃ γ : ℝ, 0 < γ ∧ ∀ n : ℕ, γ ≤ gapN T n 0 ∧ lamN T (n + 1) 0 0 = ((n : ℝ) + 1) * lamN T 1 0 0 := by
  classical
  obtain ⟨k₀, h1, h2, h3, -⟩ := lowest_wave T
  -- the next eigenvalue of one point
  obtain ⟨γ, hγ, hg⟩ : ∃ γ : ℝ, 0 < γ ∧ ∀ k, k ≠ k₀ → T.ev k₀ + γ ≤ T.ev k := by
    set F := (T.finite_ev (T.ev k₀ + 1)).toFinset.erase k₀ with hF
    by_cases hne : F.Nonempty
    · obtain ⟨m, hm, hmin⟩ := F.exists_min_image T.ev hne
      have hm0 : m ≠ k₀ := (Finset.mem_erase.1 hm).1
      have hlt : T.ev k₀ < T.ev m := lt_of_le_of_ne (h2 m) fun e => hm0 (h3 m e.symm)
      refine ⟨min 1 (T.ev m - T.ev k₀), lt_min one_pos (sub_pos.2 hlt), fun k hk => ?_⟩
      by_cases hk1 : T.ev k ≤ T.ev k₀ + 1
      · have := hmin k (Finset.mem_erase.2 ⟨hk, (Set.Finite.mem_toFinset _).2 hk1⟩)
        linarith [min_le_right 1 (T.ev m - T.ev k₀)]
      · push Not at hk1
        linarith [min_le_left 1 (T.ev m - T.ev k₀)]
    · refine ⟨1, one_pos, fun k hk => ?_⟩
      by_contra hlt
      push Not at hlt
      exact hne ⟨k, Finset.mem_erase.2 ⟨hk, (Set.Finite.mem_toFinset _).2 hlt.le⟩⟩
  refine ⟨γ, hγ, fun n => ?_⟩
  obtain ⟨g, hg'⟩ := lamN_zero T (n + 1)
  have low : ∀ J : Fin (n + 1) → κ, J ≠ (fun _ => k₀) → ((n : ℝ) + 1) * T.ev k₀ + γ ≤ T.evN J := fun J hJ => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hJ
    have k1 : ∑ l : Fin (n + 1), (T.ev k₀ + if l = i then γ else 0) ≤ ∑ l, T.ev (J l) := Finset.sum_le_sum fun l _ => by
      split_ifs with hl
      · rw [hl]; exact hg _ hi
      · rw [add_zero]; exact h2 _
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq' Finset.univ i,
      if_pos (Finset.mem_univ i)] at k1
    push_cast at k1
    exact k1
  have hc : T.evN (fun _ : Fin (n + 1) => k₀) = ((n : ℝ) + 1) * T.ev k₀ := by
    rw [WaveSystem.evN, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
  have g0 : g 0 = fun _ => k₀ := by
    by_contra hne
    have a := low _ hne
    have b := lam_le_evN T (n + 1) (fun _ => k₀)
    rw [hc, hg'] at b
    linarith
  have l0 : lamN T (n + 1) 0 0 = ((n : ℝ) + 1) * T.ev k₀ := by rw [hg', g0, hc]
  refine ⟨?_, by rw [l0, h1]⟩
  have a := low (g 1) fun e => one_ne_zero (g.injective (e.trans g0.symm))
  rw [gapN, l0, hg']
  linarith

/-- The lowest eigenvalue moves by at most `ε (n + 1) e₀/π²`. -/
theorem lam_shift {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) : lamN T (n + 1) 0 ε - lamN T (n + 1) 0 0 ≤ ε * (((n : ℝ) + 1) * (lamN T 1 0 0 / π ^ 2)) := by
  obtain ⟨γ, -, h⟩ := gap_zero T
  have h1 := (lamN_bounds T (n + 1) le_rfl hε 0).2
  rw [(h n).2] at h1 ⊢
  rw [sub_zero] at h1
  have e : (1 + 1 / π ^ 2 * ε) * (((n : ℝ) + 1) * lamN T 1 0 0) = ((n : ℝ) + 1) * lamN T 1 0 0 + ε * (((n : ℝ) + 1) * (lamN T 1 0 0 / π ^ 2)) := by ring
  linarith

/-- **The gap at the coupling `ε` is at least `γ − ε (n + 1) e₀/π²`.** -/
theorem gap_lower : ∃ γ : ℝ, 0 < γ ∧ ∀ (n : ℕ) (ε : ℝ), 0 ≤ ε → γ - ε * (((n : ℝ) + 1) * (lamN T 1 0 0 / π ^ 2)) ≤ gapN T n ε := by
  obtain ⟨γ, hγ, h⟩ := gap_zero T
  refine ⟨γ, hγ, fun n ε hε => ?_⟩
  have h1 := lam_shift T hε n
  have h2 := (lamN_bounds T (n + 1) le_rfl hε 1).1
  have h3 := (h n).1
  rw [gapN] at h3 ⊢
  linarith

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.gap_le_enN
#print axioms RH.GravityLaw.RootIILimit.insertion_near_line
#print axioms RH.GravityLaw.RootIILimit.gap_zero
#print axioms RH.GravityLaw.RootIILimit.gap_lower
