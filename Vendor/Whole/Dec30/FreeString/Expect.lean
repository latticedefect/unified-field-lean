import Vendor.Whole.Dec30.FreeString.Circ

/-!
# Vacuum expectations of the kicks, and the choice of the couplings

* `omg T N g c = ⟪Ω, ψ_c⟫`. `inner_kick`: `⟪ψ_c, ψ_c'⟫ = omg (c' − c)`.
* `expect_zero`: for kicks of total momentum zero it tends to `exp(−½ quad covF c c)` as `g → 0`; `expect_mom`: for a total momentum away from zero it tends to `0`.
  Both because the evolution fixes the vacuum and turns the kicks as those of a string.
* `Tuned`, `exists_tuned`: couplings `0 < g n ≤ 1/(n + 1)` for which, on `n + 1` tables, all these errors are at most a prescribed `er n`, for kicks and times up to `sz n = (n + 2)²`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.FreeString

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.CircleTime

open scoped Topology InnerProductSpace NNReal ComplexConjugate Real

/-! ## 1. Kicks -/

section kicks

variable {N : ℕ}

theorem strPhase_add (g : ℝ) (c c' : Fin N → ℝ) : strPhase g (c + c') = strPhase g c + strPhase g c' := by
  ext z
  rw [ContinuousMap.add_apply, strPhase_apply, strPhase_apply, strPhase_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply]; ring

theorem strPhase_neg (g : ℝ) (c : Fin N → ℝ) : strPhase g (-c) = -strPhase g c := by
  ext z
  rw [ContinuousMap.neg_apply, strPhase_apply, strPhase_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.neg_apply]; ring

theorem strPhase_zero (g : ℝ) : strPhase g (0 : Fin N → ℝ) = 0 := by
  ext z
  rw [strPhase_apply]
  simp

theorem norm_phaseOp (s : C(Fin N → ℍ, ℝ)) (F : HN N) : ‖phaseOp s F‖ = ‖F‖ := by
  refine le_antisymm (norm_phaseOp_le s F) ?_
  have h := norm_phaseOp_le (-s) (phaseOp s F)
  rwa [phaseOp_add, neg_add_cancel, phaseOp_zero] at h

variable {κ : Type*} (T : WaveSystem κ) [NeZero N] (g : ℝ)

theorem kick_zero : kick T N g 0 = vac T N (cpl_nonneg g) := by rw [kick, strPhase_zero, phaseOp_zero]

theorem phase_kick (c c' : Fin N → ℝ) : phaseOp (strPhase g c) (kick T N g c') = kick T N g (c + c') := by
  rw [kick, kick, phaseOp_add, strPhase_add]

theorem norm_kick (c : Fin N → ℝ) : ‖kick T N g c‖ = 1 := by rw [kick, norm_phaseOp, norm_vac]

/-- **The vacuum expectation of a kick.** -/
def omg (c : Fin N → ℝ) : ℂ := ⟪vac T N (cpl_nonneg g), kick T N g c⟫_ℂ

theorem inner_kick (c c' : Fin N → ℝ) : ⟪kick T N g c, kick T N g c'⟫_ℂ = omg T g (c' - c) := by
  rw [omg, kick, phaseOp_adjoint, ← strPhase_neg, phase_kick, sub_eq_neg_add]

theorem norm_omg_le (c : Fin N → ℝ) : ‖omg T g c‖ ≤ 1 := by
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_vac, norm_kick, one_mul]

theorem omg_zero : omg T g (0 : Fin N → ℝ) = 1 := by
  rw [omg, kick_zero, inner_self_eq_norm_sq_to_K, norm_vac]; simp

theorem norm_kick_sub_sq (c c' : Fin N → ℝ) : ‖kick T N g c - kick T N g c'‖ ^ 2 = 2 - 2 * (omg T g (c' - c)).re := by
  have h := @norm_sub_sq ℂ _ _ _ _ (kick T N g c) (kick T N g c')
  rw [h, norm_kick, norm_kick, inner_kick]
  show 1 ^ 2 - 2 * (omg T g (c' - c)).re + 1 ^ 2 = _
  ring

/-- The evolution fixes the vacuum, so it does not change the expectation. -/
theorem omg_step {c c' : Fin N → ℝ} {d δ : ℝ} {b s : ℝ≥0} (h : ‖heat T N (cpl_nonneg g) b s (kick T N g c) - (d : ℂ) • kick T N g c'‖ ≤ δ) :
    ‖omg T g c - d * omg T g c'‖ ≤ δ := by
  have e : omg T g c - d * omg T g c' = ⟪vac T N (cpl_nonneg g), heat T N (cpl_nonneg g) b s (kick T N g c) - (d : ℂ) • kick T N g c'⟫_ℂ := by
    rw [inner_sub_right, inner_smul_right, ← heat_symm, heat_vac]; rfl
  rw [e]
  refine (norm_inner_le_norm _ _).trans ?_
  rwa [norm_vac, one_mul]

end kicks

/-! ## 2. The limits `g → 0` -/

theorem abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have key : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := fun {a b} ha hab => by
    have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    have h2 := Real.add_one_le_exp (a - b)
    have h3 : Real.exp (-b) = Real.exp (-a) * Real.exp (a - b) := by rw [← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h5 := Real.exp_pos (-a)
    rw [h3]
    nlinarith [Real.exp_pos (a - b)]
  rcases le_total a b with h | h
  · exact key ha h
  · rw [abs_sub_comm, abs_sub_comm a b]; exact key hb h

theorem costF_nonneg {s ν : ℝ} (hs : 0 ≤ s) (hν : 0 ≤ ν) : 0 ≤ costF s ν := by
  unfold costF
  split_ifs with h
  · exact hs
  · exact div_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hs hν]))) (by linarith)

theorem covF_nonneg {ν : ℝ} (hν : 0 ≤ ν) : 0 ≤ covF ν := by
  unfold covF
  split_ifs
  · exact le_rfl
  · positivity

section limits

variable {κ : Type*} (T : WaveSystem κ) {N : ℕ} [NeZero N]

theorem sum_sq_le_of_abs {c : Fin N → ℝ} {R : ℝ} (hc : ∀ j, |c j| ≤ R) : ∑ j, c j ^ 2 ≤ N * R ^ 2 := by
  have h : ∀ j ∈ (Finset.univ : Finset (Fin N)), c j ^ 2 ≤ R ^ 2 := fun j _ => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc j) 2
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem four_div_pos : (0 : ℝ) < 4 / N := div_pos (by norm_num) (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N)))

/-- Without total momentum the kick dies at the rate of the lowest mode. -/
theorem damp_sq_le {c : Fin N → ℝ} (h0 : ∑ j, c j = 0) {s : ℝ} (hs : 0 ≤ s) :
    ∑ j, act (dampF s) c j ^ 2 ≤ Real.exp (-(4 * s * (4 / N))) * ∑ j, c j ^ 2 := by
  have e : ∑ j, act (dampF s) c j ^ 2 = quad (fun ν => dampF s ν * 1 * dampF s ν) c c := by
    rw [← quad_act (fun _ => (1 : ℝ)) (dampF s) (dampF s) c c, quad_one]
    exact Finset.sum_congr rfl fun j _ => sq _
  have hB := (Real.exp_pos (-(4 * s * (4 / (N : ℝ))))).le
  have h := abs_quad_le_of_sum (f := fun ν => dampF s ν * 1 * dampF s ν) h0 hB (fun k h1 h2 => by
    show |dampF s (nu N k) * 1 * dampF s (nu N k)| ≤ _
    rw [mul_one, dampF, ← Real.exp_add, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (nu_ge h1 h2) hs
    linarith) c
  rw [Real.mul_self_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)] at h
  rw [e]
  exact (le_abs_self _).trans h

/-- The energy spent tends to half the Green function. -/
theorem cost_sub_le {c : Fin N → ℝ} (h0 : ∑ j, c j = 0) {s : ℝ} (hs : 0 ≤ s) :
    |quad (costF s) c c - quad covF c c / 2| ≤ Real.exp (-(4 * s * (4 / N))) / (4 * (4 / N)) * ∑ j, c j ^ 2 := by
  have hμ := four_div_pos (N := N)
  have e : quad (costF s) c c - quad covF c c / 2 = quad (fun ν => costF s ν + -(1 / 2) * covF ν) c c := by
    rw [quad_add_fun, quad_mul_const]; ring
  have hB : 0 ≤ Real.exp (-(4 * s * (4 / (N : ℝ)))) / (4 * (4 / N)) := by positivity
  have h := abs_quad_le_of_sum (f := fun ν => costF s ν + -(1 / 2) * covF ν) h0 hB (fun k h1 h2 => by
    have hk := nu_ge h1 h2
    have hk0 : 0 < nu N k := lt_of_lt_of_le hμ hk
    show |costF s (nu N k) + -(1 / 2) * covF (nu N k)| ≤ _
    have e1 : costF s (nu N k) + -(1 / 2) * covF (nu N k) = -(Real.exp (-(4 * s * nu N k)) / (4 * nu N k)) := by
      rw [costF, covF, if_neg hk0.ne', if_neg hk0.ne']; field_simp; ring
    rw [e1, abs_neg, abs_of_pos (by positivity)]
    refine div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 ?_) (by positivity) (by linarith)
    have := mul_le_mul_of_nonneg_left hk hs
    linarith) c
  rw [Real.mul_self_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)] at h
  rwa [e]

theorem exists_time {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A : ℝ) : ∃ s : ℝ≥0, Real.exp (-((s : ℝ) * a)) * A ≤ b := by
  have h1 : Tendsto (fun s : ℝ => Real.exp (-(s * a)) * A) atTop (𝓝 (0 * A)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const ha)).mul_const A
  rw [zero_mul] at h1
  obtain ⟨s, h2, h3⟩ := ((h1.eventually (gt_mem_nhds hb)).and (eventually_ge_atTop 0)).exists
  exact ⟨⟨s, h3⟩, h2.le⟩

/-- **Kicks without total momentum have the expectation of a string.** -/
theorem expect_zero (h1 : OneStep T N) (h2 : NearRest T N) (R δ : ℝ) (hδ : 0 < δ) : ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g < g₀ →
    ∀ c : Fin N → ℝ, (∀ j, |c j| ≤ R) → ∑ j, c j = 0 → ‖omg T g c - ((Real.exp (-(quad covF c c / 2)) : ℝ) : ℂ)‖ ≤ δ := by
  obtain ⟨C, g₂, hC, hg₂, h2⟩ := h2
  have hμ := four_div_pos (N := N)
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  set A : ℝ := N * R ^ 2 with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨s, hs⟩ := exists_time (a := 4 * (4 / N)) (b := min (δ / 3 * (4 * (4 / N))) ((δ / (3 * (C + 1))) ^ 2 / N)) (by positivity) (by positivity) A
  have hs1 := hs.trans (min_le_left _ _)
  have hs2 := hs.trans (min_le_right _ _)
  have es : Real.exp (-(4 * (s : ℝ) * (4 / N))) = Real.exp (-((s : ℝ) * (4 * (4 / N)))) := by congr 1; ring
  obtain ⟨g₁, hg₁, h1⟩ := h1 (max R s) (δ / 3) (by positivity)
  refine ⟨min g₁ g₂, lt_min hg₁ hg₂, fun g hg hgg c hc h0 => ?_⟩
  have k1 := omg_step T g (h1 g hg (hgg.trans_le (min_le_left _ _)) c (fun j => (hc j).trans (le_max_left _ _)) s (le_max_right _ _))
  have hcA : ∑ j, c j ^ 2 ≤ A := sum_sq_le_of_abs hc
  have k2 := cost_sub_le h0 s.2
  have k3 := damp_sq_le h0 s.2
  change |quad (costF (s : ℝ)) c c - _| ≤ _ at k2
  change ∑ j, act (dampF (s : ℝ)) c j ^ 2 ≤ _ at k3
  rw [NNReal.val_eq_coe, es] at k2 k3
  have hD0 : 0 ≤ quad (costF (s : ℝ)) c c := quad_nonneg (fun k hk => costF_nonneg s.2 (nu_nonneg hk)) c
  have hG0 : 0 ≤ quad covF c c := quad_nonneg (fun k hk => covF_nonneg (nu_nonneg hk)) c
  -- the factor
  have k4 : |quad (costF (s : ℝ)) c c - quad covF c c / 2| ≤ δ / 3 := by
    refine k2.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left hcA (Real.exp_pos _).le).trans hs1
  -- the rest of the kick
  have hsum0 : ∑ j, act (dampF (s : ℝ)) c j = 0 := by rw [sum_act, h0, mul_zero]
  have k5 : ‖omg T g (act (dampF (s : ℝ)) c) - 1‖ ≤ δ / 3 := by
    have e : omg T g (act (dampF (s : ℝ)) c) - 1 = ⟪vac T N (cpl_nonneg g), kick T N g (act (dampF (s : ℝ)) c) - vac T N (cpl_nonneg g)⟫_ℂ := by
      rw [inner_sub_right, inner_self_eq_norm_sq_to_K, norm_vac]; simp [omg]
    rw [e]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_vac, one_mul]
    refine (h2 g hg (hgg.trans_le (min_le_right _ _)) _ hsum0).trans ?_
    have m1 : (∑ j, |act (dampF (s : ℝ)) c j|) ^ 2 ≤ N * ∑ j, act (dampF (s : ℝ)) c j ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := fun j => |act (dampF (s : ℝ)) c j|)
      simpa only [Finset.card_univ, Fintype.card_fin, sq_abs] using this
    have m2 : N * ∑ j, act (dampF (s : ℝ)) c j ^ 2 ≤ (δ / (3 * (C + 1))) ^ 2 := by
      have := (k3.trans (mul_le_mul_of_nonneg_left hcA (Real.exp_pos _).le)).trans hs2
      rwa [le_div_iff₀ hN, mul_comm] at this
    have m3 := abs_le_of_sq_le_sq' (m1.trans m2) (by positivity)
    calc C * ∑ j, |act (dampF (s : ℝ)) c j| ≤ C * (δ / (3 * (C + 1))) := mul_le_mul_of_nonneg_left m3.2 hC
      _ = δ / 3 * (C / (C + 1)) := by field_simp
      _ ≤ δ / 3 * 1 := mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (by linarith) (by linarith)) (by positivity)
      _ = δ / 3 := mul_one _
  have hE1 : ‖((Real.exp (-quad (costF (s : ℝ)) c c) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]; linarith
  have k6 : ‖((Real.exp (-quad (costF (s : ℝ)) c c) : ℝ) : ℂ) - ((Real.exp (-(quad covF c c / 2)) : ℝ) : ℂ)‖ ≤ δ / 3 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact (abs_exp_neg_sub_le hD0 (by linarith)).trans k4
  set E : ℂ := ((Real.exp (-quad (costF (s : ℝ)) c c) : ℝ) : ℂ)
  set W : ℂ := omg T g (act (dampF (s : ℝ)) c)
  have e : omg T g c - ((Real.exp (-(quad covF c c / 2)) : ℝ) : ℂ) = (omg T g c - E * W) + E * (W - 1) + (E - ((Real.exp (-(quad covF c c / 2)) : ℝ) : ℂ)) := by ring
  rw [e]
  have k7 : ‖E * (W - 1)‖ ≤ δ / 3 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hE1).trans k5
  refine (norm_add₃_le).trans ?_
  linarith

/-- **Kicks with a total momentum have expectation zero.** -/
theorem expect_mom (h1 : OneStep T N) (R η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ) : ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g < g₀ →
    ∀ c : Fin N → ℝ, (∀ j, |c j| ≤ R) → η ≤ |∑ j, c j| → ‖omg T g c‖ ≤ δ := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  obtain ⟨s, hs⟩ := exists_time (a := η ^ 2 / N) (b := δ / 2) (by positivity) (by positivity) 1
  rw [mul_one] at hs
  obtain ⟨g₁, hg₁, h1⟩ := h1 (max R s) (δ / 2) (by positivity)
  refine ⟨g₁, hg₁, fun g hg hgg c hc h0 => ?_⟩
  have k1 := omg_step T g (h1 g hg hgg c (fun j => (hc j).trans (le_max_left _ _)) s (le_max_right _ _))
  have k2 : (s : ℝ) * (η ^ 2 / N) ≤ quad (costF (s : ℝ)) c c := by
    have h := sq_sum_le_quad (f := costF (s : ℝ)) (fun k hk => costF_nonneg s.2 (nu_nonneg hk)) c
    have e0 : costF (s : ℝ) 0 = s := if_pos rfl
    rw [e0] at h
    refine le_trans ?_ h
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hN.le) s.2
    rw [← sq_abs (∑ i, c i)]
    exact pow_le_pow_left₀ hη.le h0 2
  have k3 : ‖((Real.exp (-quad (costF (s : ℝ)) c c) : ℝ) : ℂ) * omg T g (act (dampF (s : ℝ)) c)‖ ≤ δ / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_of_le_one_right (Real.exp_pos _).le (norm_omg_le T g _)).trans (le_trans (Real.exp_le_exp.2 ?_) hs)
    linarith
  have := norm_add_le (omg T g c - ((Real.exp (-quad (costF (s : ℝ)) c c) : ℝ) : ℂ) * omg T g (act (dampF (s : ℝ)) c))
    (((Real.exp (-quad (costF (s : ℝ)) c c) : ℝ) : ℂ) * omg T g (act (dampF (s : ℝ)) c))
  rw [sub_add_cancel] at this
  linarith

end limits

/-! ## 3. The couplings -/

/-- The size of the kicks and times that are controlled on `n + 1` tables. -/
def sz (n : ℕ) : ℝ := ((n : ℝ) + 2) ^ 2

theorem sz_pos (n : ℕ) : 0 < sz n := by unfold sz; positivity

/-- **The couplings are so small that on `n + 1` tables the kicks up to size `sz n` are those of a string up to the error `er n`.** -/
structure Tuned {κ : Type*} (T : WaveSystem κ) (er : ℕ → ℝ) (g : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < g n
  small : ∀ n, g n ≤ ((n : ℝ) + 1)⁻¹
  step : ∀ (n : ℕ) (c : Fin (n + 1) → ℝ), (∀ j, |c j| ≤ sz n) → ∀ s : ℝ≥0, (s : ℝ) ≤ sz n →
    ‖heat T (n + 1) (cpl_nonneg (g n)) (Real.toNNReal (g n ^ 2)) s (kick T (n + 1) (g n) c) -
      ((Real.exp (-quad (costF s) c c) : ℝ) : ℂ) • kick T (n + 1) (g n) (act (dampF s) c)‖ ≤ er n
  zero : ∀ (n : ℕ) (c : Fin (n + 1) → ℝ), (∀ j, |c j| ≤ sz n) → ∑ j, c j = 0 → ‖omg T (g n) c - ((Real.exp (-(quad covF c c / 2)) : ℝ) : ℂ)‖ ≤ er n
  mom : ∀ (n : ℕ) (c : Fin (n + 1) → ℝ), (∀ j, |c j| ≤ sz n) → (sz n)⁻¹ ≤ |∑ j, c j| → ‖omg T (g n) c‖ ≤ er n

theorem exists_tuned {κ : Type*} (T : WaveSystem κ) (h1 : ∀ (N : ℕ) [NeZero N], OneStep T N) (h2 : ∀ (N : ℕ) [NeZero N], NearRest T N)
    (er : ℕ → ℝ) (her : ∀ n, 0 < er n) : ∃ g, Tuned T er g := by
  have key : ∀ n : ℕ, ∃ g : ℝ, 0 < g ∧ g ≤ ((n : ℝ) + 1)⁻¹ ∧ (∀ c : Fin (n + 1) → ℝ, (∀ j, |c j| ≤ sz n) → ∀ s : ℝ≥0, (s : ℝ) ≤ sz n →
      ‖heat T (n + 1) (cpl_nonneg g) (Real.toNNReal (g ^ 2)) s (kick T (n + 1) g c) -
        ((Real.exp (-quad (costF s) c c) : ℝ) : ℂ) • kick T (n + 1) g (act (dampF s) c)‖ ≤ er n) ∧
      (∀ c : Fin (n + 1) → ℝ, (∀ j, |c j| ≤ sz n) → ∑ j, c j = 0 → ‖omg T g c - ((Real.exp (-(quad covF c c / 2)) : ℝ) : ℂ)‖ ≤ er n) ∧
      ∀ c : Fin (n + 1) → ℝ, (∀ j, |c j| ≤ sz n) → (sz n)⁻¹ ≤ |∑ j, c j| → ‖omg T g c‖ ≤ er n := fun n => by
    obtain ⟨a, ha, h3⟩ := h1 (n + 1) (sz n) (er n) (her n)
    obtain ⟨b, hb, h4⟩ := expect_zero T (h1 (n + 1)) (h2 (n + 1)) (sz n) (er n) (her n)
    obtain ⟨d, hd, h5⟩ := expect_mom T (h1 (n + 1)) (sz n) (sz n)⁻¹ (er n) (inv_pos.2 (sz_pos n)) (her n)
    have hn : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    have hm : 0 < min (min a (min b d)) ((n : ℝ) + 1)⁻¹ := lt_min (lt_min ha (lt_min hb hd)) hn
    set m := min (min a (min b d)) ((n : ℝ) + 1)⁻¹
    have hl : m / 2 < min a (min b d) := (half_lt_self hm).trans_le (min_le_left _ _)
    exact ⟨m / 2, half_pos hm, (half_lt_self hm).le.trans (min_le_right _ _), h3 _ (half_pos hm) (hl.trans_le (min_le_left _ _)),
      h4 _ (half_pos hm) (hl.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
      h5 _ (half_pos hm) (hl.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩
  choose g h using key
  exact ⟨g, fun n => (h n).1, fun n => (h n).2.1, fun n => (h n).2.2.1, fun n => (h n).2.2.2.1, fun n => (h n).2.2.2.2⟩

/-- The couplings tend to `0`. -/
theorem Tuned.tendsto_zero {κ : Type*} {T : WaveSystem κ} {er : ℕ → ℝ} {g : ℕ → ℝ} (hg : Tuned T er g) : Tendsto g atTop (𝓝 0) :=
  squeeze_zero (fun n => (hg.pos n).le) hg.small (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

end RH.GravityLaw.FreeString
