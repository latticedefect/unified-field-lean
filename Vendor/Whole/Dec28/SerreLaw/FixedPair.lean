import Vendor.Whole.Dec28.SerreLaw.Coprime

/-!
# The thesis's fixed-pair limit on the supersingular networks

Tom, 2026-12-28: "The full fixed-pair limit".

The thesis's RHClose chain has one arithmetic input, `RHClose.SSCarrier.ss_fixedPair_limit` (`sorry`, "EXTERNAL INPUT",
`intake/raw/thesis_rh/lean_rh_final/RHClose/SupersingularTowerInput.lean`): for every two prime-power teeth `(q, a)`,
`(r, b)`, `a, b ≥ 1`, on the tower at the levels `lvl k` (the least prime `≥ k + 5`),

  `vClassError = 12/(p − 1) · Tr(V_{q^a} V_{r^b}) − massInnerVAll q r a b → 0`,

with `V_q = T_q`, `V_{q^a} = T_{q^a} − T_{q^{a−2}}`, which is the cyclic matrix `c_a(T_q)`. The thesis's own lemmas give
`massInnerVAll q r a b = q^{a−1} + q^a` if `(q, a) = (r, b)` and `0` otherwise (`BrandtAllPrimePowerV.massInnerVAll_self`,
`massInnerVAll_same_prime_zero`, `massInnerVAll_distinct_primes_zero`). Here, on the supersingular networks at the same
levels (`level 0 j` is `lvl j`), with the FLT body's Hecke matrices:

* **`single_trace`**, **`distinct_trace`**: `(1/h) Tr c_m(T_q) → [m = 0]`, and for `q ≠ r`,
  `(1/h) Tr c_a(T_q) c_b(T_r) → [a = b = 0]`, eventually in the level (`Coprime.pairTrace` on one sequence of levels for
  every pair of primes at once).
* **`same_trace`**: `(1/h) Tr c_a(T_q) c_b(T_q) → [a = b] · N_a`, `N_0 = 1`, `N_a = (q + 1) q^{a−1}`, the number of
  non-backtracking walks of length `a` from a vertex of the tree. From the recursion `T c_b = c_{b+1} + w_b c_{b−1}`
  (`cyc_shift`): the traces satisfy `J(a+1, b) + w_a J(a−1, b) = J(a, b+1) + w_b J(a, b−1)` at every level
  (`trace_cyc_rec`), and the limits follow by induction (`tendsto_of_cyc_rec`).
* **`ratio_tendsto`**: `12 h/(p − 1) → 1`, from the class-number formula `h = (p − 1)/12 + O(1)` (`card_ssPlaces_le`).
* **`fixedPair_limit`**, **`fixedPair_error`**: `12/(p − 1) · Tr c_a(T_q) c_b(T_r) → q^{a−1} + q^a` if `(q, a) = (r, b)` and
  `→ 0` otherwise, for all prime-power teeth: the thesis's fixed-pair input, on the actual networks.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

noncomputable section

open Real Filter Topology Matrix AlgebraicCurve ModularCurve

namespace RH.SerreLaw

open RH.PastExtremal RH.PastExtremal.HeckeMatrix RH.PastExtremal.SupersingularSerre RH.GapSurvival

/-! ## The recursion of the cyclic traces -/

/-- The weight of `c_{b−1}` in `T c_b = c_{b+1} + w_b c_{b−1}`: `w₀ = 0`, `w₁ = q + 1`, `w_b = q` for `b ≥ 2`. -/
def cwt (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => q + 1
  | _ + 2 => q

/-- The tree's count of non-backtracking walks of length `a` from a vertex: `N₀ = 1`, `N_a = (q + 1) q^{a−1}`. -/
def cnorm (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (q + 1) * q ^ k

theorem cwt_zero (q : ℝ) : cwt q 0 = 0 := rfl
theorem cwt_one (q : ℝ) : cwt q 1 = q + 1 := rfl
theorem cwt_two (q : ℝ) (k : ℕ) : cwt q (k + 2) = q := rfl
theorem cnorm_zero (q : ℝ) : cnorm q 0 = 1 := rfl
theorem cnorm_succ (q : ℝ) (k : ℕ) : cnorm q (k + 1) = (q + 1) * q ^ k := rfl

/-- **`T c_b = c_{b+1} + w_b c_{b−1}`**: the cyclic matrices are the non-backtracking walks, and one more step either
extends a walk or backs up along it. -/
theorem cyc_shift {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ) (T : Matrix ι ι ℝ) (b : ℕ) :
    T * cycMat q T b = cycMat q T (b + 1) + cwt q b • cycMat q T (b - 1) := by
  match b with
  | 0 => simp [cycMat, cwt]
  | 1 =>
    show T * T = (T * T - (q + 1) • 1) + (q + 1) • (1 : Matrix ι ι ℝ)
    abel
  | k + 2 =>
    show T * cycMat q T (k + 2) = (T * cycMat q T (k + 2) - q • cycMat q T (k + 1)) + q • cycMat q T (k + 1)
    abel

/-- **The recursion of the traces**: `J(a+1, b) + w_a J(a−1, b) = J(a, b+1) + w_b J(a, b−1)`, `J(a, b) = Tr c_a c_b`. -/
theorem trace_cyc_rec {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ) (T : Matrix ι ι ℝ) (a b : ℕ) :
    (cycMat q T (a + 1) * cycMat q T b).trace + cwt q a * (cycMat q T (a - 1) * cycMat q T b).trace =
      (cycMat q T a * cycMat q T (b + 1)).trace + cwt q b * (cycMat q T a * cycMat q T (b - 1)).trace := by
  have h : (cycMat q T (a + 1) + cwt q a • cycMat q T (a - 1)) * cycMat q T b =
      cycMat q T a * (cycMat q T (b + 1) + cwt q b • cycMat q T (b - 1)) := by
    rw [← cyc_shift, ← cyc_shift, ← Matrix.mul_assoc, ← cycMat_comm]
  have h2 := congrArg Matrix.trace h
  rwa [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at h2

theorem cnorm_rec (q : ℝ) (a b : ℕ) :
    (if a + 1 = b + 1 then cnorm q (a + 1) else 0) + cwt q b * (if a + 1 = b - 1 then cnorm q (a + 1) else 0) -
        cwt q (a + 1) * (if a = b then cnorm q a else 0) = if a + 2 = b then cnorm q (a + 2) else 0 := by
  rcases Nat.lt_trichotomy b a with h | h | h
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring
  · rw [h, if_pos rfl, if_neg (by omega), if_pos rfl, if_neg (by omega)]
    rcases a with _ | k
    · rw [cnorm_succ, cnorm_zero, cwt_one]
      ring
    · rw [cnorm_succ, cnorm_succ, cwt_two]
      ring
  · by_cases h2 : b = a + 2
    · rw [h2, if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos rfl, cwt_two, cnorm_succ, cnorm_succ]
      ring
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      ring

/-- **The limits from the recursion**: if `J_j(0, b) → [b = 0]`, then `J_j(a, b) → [a = b] N_a`. -/
theorem tendsto_of_cyc_rec {J : ℕ → ℕ → ℕ → ℝ} (q : ℝ)
    (hrec : ∀ j a b, J j (a + 1) b + cwt q a * J j (a - 1) b = J j a (b + 1) + cwt q b * J j a (b - 1))
    (h0 : ∀ b, Tendsto (fun j => J j 0 b) atTop (𝓝 (if b = 0 then 1 else 0))) :
    ∀ a b, Tendsto (fun j => J j a b) atTop (𝓝 (if a = b then cnorm q a else 0)) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b
    match a, ih with
    | 0, _ =>
      have e : (if 0 = b then cnorm q 0 else 0) = (if b = 0 then 1 else 0) := by
        by_cases hb : b = 0
        · rw [if_pos hb.symm, if_pos hb, cnorm_zero]
        · rw [if_neg (Ne.symm hb), if_neg hb]
      rw [e]
      exact h0 b
    | 1, _ =>
      have hJ : ∀ j, J j 1 b = J j 0 (b + 1) + cwt q b * J j 0 (b - 1) := fun j => by
        have h1 := hrec j 0 b
        rw [cwt_zero, zero_mul, add_zero] at h1
        exact h1
      have hlim := (h0 (b + 1)).add ((h0 (b - 1)).const_mul (cwt q b))
      have hv : ((if b + 1 = 0 then (1 : ℝ) else 0) + cwt q b * (if b - 1 = 0 then 1 else 0)) =
          if 1 = b then cnorm q 1 else 0 := by
        rcases b with _ | _ | b
        · rw [if_neg (by omega), if_pos rfl, if_neg (by omega), cwt_zero]
          ring
        · rw [if_neg (by omega), if_pos rfl, if_pos rfl, cwt_one, cnorm_succ]
          ring
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), cwt_two]
          ring
      rw [← hv]
      exact hlim.congr fun j => (hJ j).symm
    | a + 2, ih =>
      have hJ : ∀ j, J j (a + 2) b =
          J j (a + 1) (b + 1) + cwt q b * J j (a + 1) (b - 1) - cwt q (a + 1) * J j a b := fun j => by
        have h1 := hrec j (a + 1) b
        rw [show a + 1 + 1 = a + 2 from rfl, show a + 1 - 1 = a from rfl] at h1
        linarith
      have hlim := ((ih (a + 1) (by omega) (b + 1)).add ((ih (a + 1) (by omega) (b - 1)).const_mul (cwt q b))).sub
        ((ih a (by omega) b).const_mul (cwt q (a + 1)))
      rw [← cnorm_rec q a b]
      exact hlim.congr fun j => (hJ j).symm

/-! ## The traces on one sequence of levels -/

theorem level_tendsto (L : ℕ) : Tendsto (level L) atTop atTop :=
  tendsto_atTop_mono (fun j => le_trans ((Nat.le_add_right j L).trans (Nat.le_add_right _ 5)) (le_level L j))
    tendsto_id

theorem cyc_eq_nmat (L : ℕ) (ℓ : Nat.Primes) (j m : ℕ) (hp5 : 5 ≤ level L j) (hℓp : (ℓ : ℕ) ≠ level L j) :
    haveI : NeZero (ℓ : ℕ) := ⟨ℓ.2.ne_zero⟩
    haveI : NeZero ((ℓ : ℕ) ^ m) := ⟨pow_ne_zero _ ℓ.2.ne_zero⟩
    cycMat ((ℓ : ℕ) : ℝ) (ssStep L ℓ j) m = (Nmat (level L j) (fld L j) (pd ((ℓ : ℕ) ^ m))).transpose := by
  haveI : NeZero (ℓ : ℕ) := ⟨ℓ.2.ne_zero⟩
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rw [step_eq L ℓ j hℓp, cycMat_transpose, ← nmat_eq_cycMat (K := fld L j) hp5 ℓ.2 hℓp m]

/-- **A trace that is eventually `Tr N_n`, `n ≥ 2`, is `o(h)`.** -/
theorem tendsto_trace_zero (L : ℕ) {n : ℕ} [NeZero n] (hn : 2 ≤ n) (M : ∀ j, Matrix (vert L j) (vert L j) ℝ)
    (hM : ∀ᶠ j in atTop, (M j).trace = (Nmat (level L j) (fld L j) (pd n)).trace) :
    Tendsto (fun j => (Fintype.card (vert L j) : ℝ)⁻¹ * (M j).trace) atTop (𝓝 0) := by
  have hcard := card_vert_tendsto L
  have hup : Tendsto (fun j => ((dedekindPsi n * (TraceBound.diagPoly (pd n)).natDegree : ℕ) : ℝ) *
      (Fintype.card (vert L j) : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (hcard.inv_tendsto_atTop).const_mul ((dedekindPsi n * (TraceBound.diagPoly (pd n)).natDegree : ℕ) : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hM] with j hj
    rw [hj]
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (trace_nmat_nonneg _)
  · filter_upwards [hM, (level_tendsto L).eventually_gt_atTop ((TraceBound.diagPoly (pd n)).leadingCoeff.natAbs),
      (level_tendsto L).eventually_ge_atTop 5] with j hj hlc hp5
    rw [hj]
    calc (Fintype.card (vert L j) : ℝ)⁻¹ * (Nmat (level L j) (fld L j) (pd n)).trace
        = (Nmat (level L j) (fld L j) (pd n)).trace * (Fintype.card (vert L j) : ℝ)⁻¹ := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (trace_nmat_le (K := fld L j) hp5 hn _ hlc) (inv_nonneg.2 (Nat.cast_nonneg _))

theorem tendsto_card_one (L : ℕ) :
    Tendsto (fun j => (Fintype.card (vert L j) : ℝ)⁻¹ * (Fintype.card (vert L j) : ℝ)) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(card_vert_tendsto L).eventually_gt_atTop 0] with j hj
  rw [inv_mul_cancel₀ hj.ne']

/-- **One prime**: `(1/h) Tr c_m(T_ℓ) → [m = 0]`. -/
theorem single_trace (L : ℕ) (ℓ : Nat.Primes) (m : ℕ) :
    haveI : NeZero (ℓ : ℕ) := ⟨ℓ.2.ne_zero⟩
    Tendsto (fun j => (Fintype.card (vert L j) : ℝ)⁻¹ * (cycMat ((ℓ : ℕ) : ℝ) (ssStep L ℓ j) m).trace) atTop
      (𝓝 (if m = 0 then 1 else 0)) := by
  haveI : NeZero (ℓ : ℕ) := ⟨ℓ.2.ne_zero⟩
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [if_pos rfl]
    refine (tendsto_card_one L).congr fun j => ?_
    rw [show cycMat ((ℓ : ℕ) : ℝ) (ssStep L ℓ j) 0 = 1 from rfl, Matrix.trace_one]
  · rw [if_neg hm.ne']
    haveI : NeZero ((ℓ : ℕ) ^ m) := ⟨pow_ne_zero _ ℓ.2.ne_zero⟩
    refine tendsto_trace_zero L (le_trans ℓ.2.two_le (Nat.le_self_pow hm.ne' _)) _ ?_
    filter_upwards [(level_tendsto L).eventually_gt_atTop (ℓ : ℕ), (level_tendsto L).eventually_ge_atTop 5]
      with j hj h5
    rw [cyc_eq_nmat L ℓ j m h5 hj.ne, Matrix.trace_transpose]

/-- **Two distinct primes**: `(1/h) Tr c_a(T_q) c_b(T_r) → [a = b = 0]`. -/
theorem distinct_trace (L : ℕ) (q r : Nat.Primes) (hqr : (q : ℕ) ≠ r) (a b : ℕ) :
    haveI : NeZero (q : ℕ) := ⟨q.2.ne_zero⟩
    haveI : NeZero (r : ℕ) := ⟨r.2.ne_zero⟩
    Tendsto (fun j => (Fintype.card (vert L j) : ℝ)⁻¹ *
        (cycMat ((q : ℕ) : ℝ) (ssStep L q j) a * cycMat ((r : ℕ) : ℝ) (ssStep L r j) b).trace) atTop
      (𝓝 (if a = 0 ∧ b = 0 then 1 else 0)) := by
  haveI : NeZero (q : ℕ) := ⟨q.2.ne_zero⟩
  haveI : NeZero (r : ℕ) := ⟨r.2.ne_zero⟩
  haveI : NeZero ((q : ℕ) ^ a * (r : ℕ) ^ b) := ⟨mul_ne_zero (pow_ne_zero _ q.2.ne_zero) (pow_ne_zero _ r.2.ne_zero)⟩
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    rw [if_pos ⟨rfl, rfl⟩]
    refine (tendsto_card_one L).congr fun j => ?_
    rw [show cycMat ((q : ℕ) : ℝ) (ssStep L q j) 0 = 1 from rfl, show cycMat ((r : ℕ) : ℝ) (ssStep L r j) 0 = 1 from rfl,
      Matrix.one_mul, Matrix.trace_one]
  · rw [if_neg hab]
    have h1 : 1 ≤ (q : ℕ) ^ a := Nat.one_le_pow _ _ q.2.pos
    have h1' : 1 ≤ (r : ℕ) ^ b := Nat.one_le_pow _ _ r.2.pos
    have hn2 : 2 ≤ (q : ℕ) ^ a * (r : ℕ) ^ b := by
      by_cases ha : a = 0
      · have hb : b ≠ 0 := fun hb => hab ⟨ha, hb⟩
        exact le_trans (by norm_num) (Nat.mul_le_mul h1 (le_trans r.2.two_le (Nat.le_self_pow hb _)))
      · exact le_trans (by norm_num) (Nat.mul_le_mul (le_trans q.2.two_le (Nat.le_self_pow ha _)) h1')
    refine tendsto_trace_zero L hn2 _ ?_
    filter_upwards [(level_tendsto L).eventually_gt_atTop (q : ℕ), (level_tendsto L).eventually_gt_atTop (r : ℕ),
      (level_tendsto L).eventually_ge_atTop 5] with j hq hr h5
    rw [cycMat_mul_eq q r hqr L a b j h5 hq.ne hr.ne, Matrix.trace_transpose]

/-- **One prime twice**: `(1/h) Tr c_a(T_q) c_b(T_q) → [a = b] N_a`. -/
theorem same_trace (L : ℕ) (q : Nat.Primes) (a b : ℕ) :
    haveI : NeZero (q : ℕ) := ⟨q.2.ne_zero⟩
    Tendsto (fun j => (Fintype.card (vert L j) : ℝ)⁻¹ *
        (cycMat ((q : ℕ) : ℝ) (ssStep L q j) a * cycMat ((q : ℕ) : ℝ) (ssStep L q j) b).trace) atTop
      (𝓝 (if a = b then cnorm ((q : ℕ) : ℝ) a else 0)) := by
  haveI : NeZero (q : ℕ) := ⟨q.2.ne_zero⟩
  refine tendsto_of_cyc_rec (J := fun j a b => (Fintype.card (vert L j) : ℝ)⁻¹ *
    (cycMat ((q : ℕ) : ℝ) (ssStep L q j) a * cycMat ((q : ℕ) : ℝ) (ssStep L q j) b).trace) ((q : ℕ) : ℝ) ?_ ?_ a b
  · intro j a b
    beta_reduce
    have h := trace_cyc_rec ((q : ℕ) : ℝ) (ssStep L q j) a b
    linear_combination (Fintype.card (vert L j) : ℝ)⁻¹ * h
  · intro b
    refine (single_trace L q b).congr fun j => ?_
    beta_reduce
    rw [show cycMat ((q : ℕ) : ℝ) (ssStep L q j) 0 = 1 from rfl, Matrix.one_mul]

/-! ## The normalization `12/(p − 1)` -/

/-- **The class count is at most `(p − 1)/12 + 7/6`**, from the class-number formula. -/
theorem card_ssPlaces_le {p : ℕ} [Fact p.Prime] (K : Type*) [Field K] [CharP K p] [IsAlgClosed K]
    [DecidableEq K] [Fintype ↥(ssPlaces p 1 K)] :
    (Fintype.card ↥(ssPlaces p 1 K) : ℝ) ≤ ((p : ℝ) - 1) / 12 + 7 / 6 := by
  classical
  have hp1 : ¬ p ∣ 1 := Nat.Prime.not_dvd_one Fact.out
  have h := card_eq_ssCountFormula_of_ssPlaces p 1 hp1 K (ssPlaces_finite p 1 K).toFinset
    (fun w => Set.Finite.mem_toFinset _)
  have hc : (ssPlaces_finite p 1 K).toFinset.card = Fintype.card ↥(ssPlaces p 1 K) := by
    rw [Set.Finite.card_toFinset]
  rw [hc] at h
  unfold ssCountFormula eichlerMass at h
  rw [ModularCurve.dedekindPsi_one, RH.PastExtremal.TraceBound.nuTwo_one, RH.PastExtremal.TraceBound.nuThree_one] at h
  have h2 : (0 : ℚ) ≤ nuTwo p := Nat.cast_nonneg _
  have h3 : (0 : ℚ) ≤ nuThree p := Nat.cast_nonneg _
  have hq : (Fintype.card ↥(ssPlaces p 1 K) : ℚ) ≤ ((p : ℚ) - 1) / 12 + 7 / 6 := by
    rw [h]; push_cast; linarith
  have := (Rat.cast_le (K := ℝ)).2 hq
  push_cast at this
  exact this

/-- **`12 h/(p − 1) → 1`**: the class count is `(p − 1)/12 + O(1)`. -/
theorem ratio_tendsto (L : ℕ) :
    Tendsto (fun j => 12 * (Fintype.card (vert L j) : ℝ) / (((level L j : ℕ) : ℝ) - 1)) atTop (𝓝 1) := by
  have hlev := level_tendsto L
  have hP : Tendsto (fun j => ((level L j : ℕ) : ℝ) - 1) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-1 : ℝ) (tendsto_natCast_atTop_atTop.comp hlev)).congr fun j => by
      simp only [Function.comp_apply]
      ring
  have hup : Tendsto (fun j => 1 + 14 * (((level L j : ℕ) : ℝ) - 1)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add ((hP.inv_tendsto_atTop).const_mul 14)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hlev.eventually_ge_atTop 5] with j h5
    have h5' : (5 : ℝ) ≤ ((level L j : ℕ) : ℝ) := by exact_mod_cast h5
    have hp1 : (0 : ℝ) < ((level L j : ℕ) : ℝ) - 1 := by linarith
    have hge := card_ssPlaces_ge h5 (fld L j)
    rw [le_div_iff₀ hp1]
    linarith
  · filter_upwards [hlev.eventually_ge_atTop 5] with j h5
    have h5' : (5 : ℝ) ≤ ((level L j : ℕ) : ℝ) := by exact_mod_cast h5
    have hp1 : (0 : ℝ) < ((level L j : ℕ) : ℝ) - 1 := by linarith
    have hle := card_ssPlaces_le (p := level L j) (fld L j)
    rw [div_le_iff₀ hp1, add_mul, mul_assoc, inv_mul_cancel₀ hp1.ne', mul_one, one_mul]
    linarith

theorem ratio_mul (h P T : ℝ) (hh : h ≠ 0) : 12 * h / P * (h⁻¹ * T) = 12 / P * T := by
  rw [show 12 * h / P * (h⁻¹ * T) = 12 / P * T * (h * h⁻¹) by ring, mul_inv_cancel₀ hh, mul_one]

/-! ## The fixed-pair limit -/

/-- **The tree's value of a pair**: `[a = b] N_a` for one prime, `[a = b = 0]` for two. -/
def pairMass (q r a b : ℕ) : ℝ :=
  if q = r then (if a = b then cnorm (q : ℝ) a else 0) else (if a = 0 ∧ b = 0 then 1 else 0)

theorem pair_trace (L : ℕ) (q r : Nat.Primes) (a b : ℕ) :
    haveI : NeZero (q : ℕ) := ⟨q.2.ne_zero⟩
    haveI : NeZero (r : ℕ) := ⟨r.2.ne_zero⟩
    Tendsto (fun j => (Fintype.card (vert L j) : ℝ)⁻¹ *
        (cycMat ((q : ℕ) : ℝ) (ssStep L q j) a * cycMat ((r : ℕ) : ℝ) (ssStep L r j) b).trace) atTop
      (𝓝 (pairMass q r a b)) := by
  by_cases hqr : (q : ℕ) = r
  · have e : q = r := Subtype.ext hqr
    subst e
    rw [pairMass, if_pos rfl]
    exact same_trace L q a b
  · rw [pairMass, if_neg hqr]
    exact distinct_trace L q r hqr a b

/-- **The fixed-pair limit**: on the supersingular networks at the thesis's levels (`level 0 j`, the least prime
`≥ j + 5`), for all primes `q, r` and exponents `a, b`, `12/(p − 1) · Tr c_a(T_q) c_b(T_r) → pairMass q r a b`. -/
theorem fixedPair_limit (q r : Nat.Primes) (a b : ℕ) :
    haveI : NeZero (q : ℕ) := ⟨q.2.ne_zero⟩
    haveI : NeZero (r : ℕ) := ⟨r.2.ne_zero⟩
    Tendsto (fun j => 12 / (((level 0 j : ℕ) : ℝ) - 1) *
        (cycMat ((q : ℕ) : ℝ) (ssStep 0 q j) a * cycMat ((r : ℕ) : ℝ) (ssStep 0 r j) b).trace) atTop
      (𝓝 (pairMass q r a b)) := by
  haveI : NeZero (q : ℕ) := ⟨q.2.ne_zero⟩
  haveI : NeZero (r : ℕ) := ⟨r.2.ne_zero⟩
  have h := (ratio_tendsto 0).mul (pair_trace 0 q r a b)
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [(card_vert_tendsto 0).eventually_gt_atTop 0] with j hj
  exact ratio_mul _ _ _ hj.ne'

/-- On prime-power teeth (`a, b ≥ 1`) the tree's value is the thesis's `massInnerVAll`: `q^{a−1} + q^a` on the diagonal
`(q, a) = (r, b)`, `0` off it. -/
theorem pairMass_teeth (q r : Nat.Primes) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    pairMass q r a b = if (q : ℕ) = r ∧ a = b then ((q : ℕ) : ℝ) ^ (a - 1) + ((q : ℕ) : ℝ) ^ a else 0 := by
  unfold pairMass
  by_cases hqr : (q : ℕ) = r
  · by_cases hab : a = b
    · obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
      rw [if_pos hqr, if_pos hab, if_pos ⟨hqr, hab⟩, cnorm_succ, show k + 1 - 1 = k from rfl, pow_succ]
      ring
    · rw [if_pos hqr, if_neg hab, if_neg (fun h => hab h.2)]
  · rw [if_neg hqr, if_neg (by omega), if_neg (fun h => hqr h.1)]

/-- **The thesis's fixed-pair input, on the actual networks**: for every two prime-power teeth `(q, a)`, `(r, b)`,
`12/(p − 1) · Tr V_{q^a} V_{r^b} − [(q, a) = (r, b)] (q^{a−1} + q^a) → 0` (`ss_fixedPair_limit`, its `vClassError`). -/
theorem fixedPair_error (q r : Nat.Primes) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    haveI : NeZero (q : ℕ) := ⟨q.2.ne_zero⟩
    haveI : NeZero (r : ℕ) := ⟨r.2.ne_zero⟩
    Tendsto (fun j => 12 / (((level 0 j : ℕ) : ℝ) - 1) *
        (cycMat ((q : ℕ) : ℝ) (ssStep 0 q j) a * cycMat ((r : ℕ) : ℝ) (ssStep 0 r j) b).trace -
          (if (q : ℕ) = r ∧ a = b then ((q : ℕ) : ℝ) ^ (a - 1) + ((q : ℕ) : ℝ) ^ a else 0)) atTop (𝓝 0) := by
  rw [← pairMass_teeth q r ha hb]
  exact tendsto_sub_nhds_zero_iff.2 (fixedPair_limit q r a b)

end RH.SerreLaw

#print axioms RH.SerreLaw.tendsto_of_cyc_rec
#print axioms RH.SerreLaw.single_trace
#print axioms RH.SerreLaw.distinct_trace
#print axioms RH.SerreLaw.same_trace
#print axioms RH.SerreLaw.ratio_tendsto
#print axioms RH.SerreLaw.fixedPair_limit
#print axioms RH.SerreLaw.fixedPair_error
