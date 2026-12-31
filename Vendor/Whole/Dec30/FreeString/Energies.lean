import Vendor.Whole.Dec30.FreeString.Speed

/-!
# The energies are not those of finitely many free fields with zero modes on a flat torus

* `freeEnergies_gap`: the energies of finitely many free fields on the circle, with zero modes on a flat torus, are `0` or at least some `α > 0`.
* `mode_overlap`: the field number `v` with a small constant test function makes, from the vacuum, a state that overlaps the state of momentum `p_v`, by an amount that does not depend on `n`.
* `slow_mode`: so in every limit the correlation of that insertion with itself decays no faster than `e^{−t p_v²/(2L)}`.
* **`interacting`**: `p_v²/(2L) → 0`, so no limit has the spectrum `FreeSpectrum`: the clause `Interacting`. The limit is one free field whose zero mode is not compact; the clause holds for
  that reason and says nothing of an interaction. `no_mass_gap`: no limit has a mass gap.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.FreeString

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.GravityLaw.CircleTime

open scoped Topology InnerProductSpace NNReal ComplexConjugate Real

/-! ## 1. The energies of finitely many free fields -/

/-- A positive definite form is bounded below on the integer vectors other than `0`. -/
theorem posDef_int_gap {q : ℕ} {Q : Matrix (Fin q) (Fin q) ℝ} (hQ : Q.PosDef) : ∃ μ : ℝ, 0 < μ ∧ ∀ n : Fin q → ℤ, n ≠ 0 → μ ≤ ∑ a, ∑ b, (n a : ℝ) * Q a b * n b := by
  let f : (Fin q → ℝ) → ℝ := fun x => ∑ a, ∑ b, x a * Q a b * x b
  have hf : Continuous f := by fun_prop
  have hpos : ∀ x, x ≠ 0 → 0 < f x := fun x hx => by
    have h := hQ.dotProduct_mulVec_pos hx
    refine lt_of_lt_of_eq h ?_
    simp only [f, dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial, Pi.star_apply]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hhom : ∀ (t : ℝ) x, f (t • x) = t ^ 2 * f x := fun t x => by
    simp only [f, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rcases (Metric.sphere (0 : Fin q → ℝ) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun n hn => ?_⟩
    exfalso
    have hx : (fun a => (n a : ℝ)) ≠ 0 := fun h => hn (funext fun a => by
      have h' : (n a : ℝ) = 0 := congrFun h a
      exact_mod_cast h')
    have : (‖(fun a => (n a : ℝ))‖⁻¹ • fun a => (n a : ℝ)) ∈ Metric.sphere (0 : Fin q → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
    rw [he] at this; exact this
  · obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : Fin q → ℝ) 1).exists_isMinOn hne hf.continuousOn
    have hx₀0 : x₀ ≠ 0 := fun h => by rw [h] at hx₀; simp at hx₀
    refine ⟨f x₀, hpos x₀ hx₀0, fun n hn => ?_⟩
    set x : Fin q → ℝ := fun a => (n a : ℝ) with hxd
    have hx : x ≠ 0 := fun h => hn (funext fun a => by
      have h' : (n a : ℝ) = 0 := congrFun h a
      exact_mod_cast h')
    have h1 : 1 ≤ ‖x‖ := by
      obtain ⟨a, ha⟩ : ∃ a, n a ≠ 0 := by by_contra hc; push Not at hc; exact hn (funext hc)
      have h2 : (1 : ℝ) ≤ |(n a : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs ha
      exact h2.trans (norm_le_pi_norm x a)
    have h2 : (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : Fin q → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
    have h3 := hmin h2
    rw [Set.mem_ofPred_eq, hhom] at h3
    show f x₀ ≤ f x
    have h4 : 0 < f x := hpos x hx
    refine h3.trans (mul_le_of_le_one_left h4.le ?_)
    rw [inv_pow]; exact inv_le_one_of_one_le₀ (one_le_pow₀ h1)

/-- **The energies of finitely many free fields, with zero modes on a flat torus, are `0` or at least some `α > 0`.** -/
theorem freeEnergies_gap {L : ℝ} (hL : 0 < L) {r q : ℕ} (m : Fin r → ℝ) (Q : Matrix (Fin q) (Fin q) ℝ) (hm : ∀ j, 0 ≤ m j) (hQ : Q.PosDef) :
    ∃ α : ℝ, 0 < α ∧ ∀ E ∈ freeEnergies L m Q, E = 0 ∨ α ≤ E := by
  obtain ⟨μ, hμ, h1⟩ := posDef_int_gap hQ
  -- the masses that are not zero
  obtain ⟨ν, hν, h2⟩ : ∃ ν : ℝ, 0 < ν ∧ ∀ j, m j = 0 ∨ ν ≤ m j := by
    classical
    have : ∀ s : Finset (Fin r), ∃ ν : ℝ, 0 < ν ∧ ∀ j ∈ s, m j = 0 ∨ ν ≤ m j := fun s => by
      induction s using Finset.induction_on with
      | empty => exact ⟨1, one_pos, fun j hj => absurd hj (Finset.notMem_empty j)⟩
      | insert a s ha ih =>
        obtain ⟨ν, hν, h⟩ := ih
        rcases (hm a).eq_or_lt with h0 | h0
        · exact ⟨ν, hν, fun j hj => (Finset.mem_insert.1 hj).elim (fun e => Or.inl (by rw [e, ← h0])) (h j)⟩
        · refine ⟨min ν (m a), lt_min hν h0, fun j hj => (Finset.mem_insert.1 hj).elim (fun e => Or.inr (by rw [e]; exact min_le_right _ _)) fun h' =>
            (h j h').imp_right fun h3 => (min_le_left _ _).trans h3⟩
    obtain ⟨ν, hν, h⟩ := this Finset.univ
    exact ⟨ν, hν, fun j => h j (Finset.mem_univ j)⟩
  set α := min μ (min ν (2 * π / L)) with hα
  have hα0 : 0 < α := by positivity
  have h3 : ∀ e ∈ AddSubmonoid.closure (range fun p : Fin r × ℤ => quantum L (m p.1) p.2), e = 0 ∨ α ≤ e := fun e he => by
    induction he using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨⟨j, k⟩, rfl⟩ := hx
      show quantum L (m j) k = 0 ∨ α ≤ quantum L (m j) k
      rcases h2 j with h0 | h0
      · rcases eq_or_ne k 0 with hk | hk
        · left; simp [quantum, h0, hk]
        · right
          have h4 : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
          rw [quantum, h0, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * π), abs_of_pos hL]
          refine ((min_le_right _ _).trans (min_le_right _ _)).trans ?_
          exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) h4) hL.le
      · right
        refine ((min_le_right _ _).trans (min_le_left _ _)).trans (h0.trans ?_)
        exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (2 * π * k / L)])
    | zero => exact Or.inl rfl
    | add x y _ _ hx hy =>
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · left; rw [hx, hy, add_zero]
      · right; rw [hx, zero_add]; exact hy
      · right; rw [hy, add_zero]; exact hx
      · right; linarith
  refine ⟨α, hα0, ?_⟩
  rintro E ⟨n, e, he, rfl⟩
  by_cases hn : n = 0
  · subst hn; simpa using h3 e he
  · right
    have h4 := (min_le_left μ (min ν (2 * π / L))).trans (h1 n hn)
    have h5 : 0 ≤ e := (h3 e he).elim (fun h => h.ge) fun h => hα0.le.trans h
    linarith

/-! ## 2. The state of momentum `p_v` -/

section lattice

variable {κ : Type*} {T : WaveSystem κ} {L : ℝ} {g : ℕ → ℝ} (hg : Tuned T errN g)
include hg

/-- The kick of the centre of mass by the momentum `p_v`. -/
def cm (v n : ℕ) : Fin (n + 1) → ℝ := fun _ => pv v / ((n : ℝ) + 1)

omit hg in
theorem sum_cm (v n : ℕ) : ∑ j, cm v n j = pv v := by
  simp only [cm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp

omit hg in
theorem adm_cm (v n : ℕ) : Adm 1 (v + 1) n (cm v n) := by
  refine ⟨?_, 1, by rw [sum_cm, pv]; push_cast; rfl⟩
  simp only [cm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow]
  have h1 := pv_sq_le v
  have e : ((n : ℝ) + 1) * (((n + 1 : ℕ) : ℝ) * (pv v ^ 2 / ((n : ℝ) + 1) ^ 2)) = pv v ^ 2 := by push_cast; field_simp
  rw [e]; exact h1

omit hg in
theorem act_cm (f : ℝ → ℝ) (v n : ℕ) : act f (cm v n) = fun _ => f 0 * (pv v / ((n : ℝ) + 1)) := quad_const_mode f fun _ => rfl

/-- **The state of momentum `p_v` is an eigenvector of the evolution**, up to a small error. -/
theorem cm_heat (hL : 0 < L) (v : ℕ) (t : ℝ≥0) : ∀ᶠ n : ℕ in atTop, ‖heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) t (kick T (n + 1) (g n) (cm v n)) -
    ((Real.exp (-(t * (pv v ^ 2 / (2 * L)))) : ℝ) : ℂ) • kick T (n + 1) (g n) (cm v n)‖ ≤ errN n := by
  filter_upwards [heat_kick hg hL t 1 (v + 1)] with n hn
  have h := hn _ (adm_cm v n)
  have e1 : act (dampF (tst hL n t)) (cm v n) = cm v n := by rw [act_cm, dampF, mul_zero, neg_zero, Real.exp_zero]; funext j; rw [one_mul, cm]
  have e2 : quad (costF (tst hL n t)) (cm v n) (cm v n) = t * (pv v ^ 2 / (2 * L)) := by
    rw [quad, act_cm]
    have : costF (tst hL n t) 0 = tst hL n t := if_pos rfl
    rw [this, ← Finset.sum_mul, sum_cm, tst_coe]; field_simp
  rwa [e1, e2] at h

omit hg in
theorem one_le_renN (n v : ℕ) : 1 ≤ renN n v := by
  refine Real.one_le_exp ?_
  have h : 0 ≤ circ (n + 1) covF 0 := by
    rw [← quad_pt (0 : Fin (n + 1))]; exact quad_nonneg (fun k hk => covF_nonneg (nu_nonneg hk)) _
  have := pv_sq_nonneg v
  positivity

/-- The field on the vacuum overlaps the state of momentum `p_v` by half the integral of the test function. -/
theorem cm_field (hL : 0 < L) (v : ℕ) (h : Test L) {b : ℝ} (hb : ∀ x, |h.1 x| ≤ b) : ∀ᶠ n : ℕ in atTop,
    ‖⟪kick T (n + 1) (g n) (cm v n), fv T L g n v h⟫_ℂ - (((∑ i, wgt L n h i) / 2 : ℝ) : ℂ)‖ ≤ L * b * ((n : ℝ) + 1)⁻¹ := by
  filter_upwards [eventually_ge_atTop (v + 1)] with n hn
  obtain ⟨p1, p2⟩ := momentum_ok hn
  have hw := wb_wgt hL hb n
  have hpv := pv_pos v
  rw [abs_of_pos hpv] at p1 p2
  have hsz : (sz n)⁻¹ ≤ 2 * pv v := p2
  have hcm : ∀ j, |cm v n j| ≤ pv v := fun j => by
    rw [cm, abs_of_pos (by positivity)]
    exact div_le_self hpv.le (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hptj : ∀ i j : Fin (n + 1), |(pv v • pt i) j| ≤ pv v := fun i j => by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hpv]
    exact mul_le_of_le_one_right hpv.le (abs_pt_le i j)
  have spt : ∀ i : Fin (n + 1), ∑ j, (pv v • pt i) j = pv v := fun i => by
    simp only [Pi.smul_apply, smul_eq_mul]; rw [← Finset.mul_sum, sum_pt, mul_one]
  have kk : ∀ c : Fin (n + 1) → ℝ, phaseOp (strPhase (g n) c) (Om T g n) = kick T (n + 1) (g n) c := fun _ => rfl
  set E := Real.exp (-(pv v ^ 2 * circ (n + 1) covF 0 / 2))
  have h1 : ∀ i, ‖omg T (g n) (pv v • pt i - cm v n) - ((E : ℝ) : ℂ)‖ ≤ errN n := fun i => by
    have a1 := hg.zero n (pv v • pt i - cm v n) (fun j => (abs_sub _ _).trans (by linarith [hcm j, hptj i j])) (by
      simp only [Pi.sub_apply]; rw [Finset.sum_sub_distrib, spt, sum_cm, sub_self])
    have a2 : quad covF (pv v • pt i - cm v n) (pv v • pt i - cm v n) = pv v ^ 2 * circ (n + 1) covF 0 := by
      have z : ∀ d : Fin (n + 1) → ℝ, quad covF d (cm v n) = 0 := fun d => by
        rw [quad, act_cm, covF_zero]; simp
      rw [quad_sub_left, quad_sub_right, quad_sub_right, z, z, quad_symm covF (cm v n), z, quad_smul_left, quad_smul_right, quad_pt]; ring
    rwa [a2] at a1
  have h2 : ∀ i, ‖omg T (g n) (-(pv v • pt i) - cm v n)‖ ≤ errN n := fun i => by
    refine hg.mom n _ (fun j => ?_) ?_
    · rw [Pi.sub_apply, Pi.neg_apply, ← neg_add', abs_neg]; exact (abs_add_le _ _).trans (by linarith [hcm j, hptj i j])
    · simp only [Pi.sub_apply, Pi.neg_apply]
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, spt, sum_cm, ← neg_add', abs_neg, ← two_mul, abs_of_pos (by positivity)]; exact hsz
  have e1 : ⟪kick T (n + 1) (g n) (cm v n), fv T L g n v h⟫_ℂ = ∑ i, ((amp (pv v) pt (wgt L n h) i / 2 : ℝ) : ℂ) * (omg T (g n) (pv v • pt i - cm v n) + omg T (g n) (-(pv v • pt i) - cm v n)) := by
    rw [fv, vop_apply, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, inner_add_right, kk, kk, inner_kick, inner_kick]
  have hamp : ∀ i, amp (pv v) pt (wgt L n h) i = wgt L n h i * renN n v := fun i => by rw [amp, quad_pt, renN]
  have hRE : renN n v * E = 1 := by rw [renN, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have e2 : (((∑ i, wgt L n h i) / 2 : ℝ) : ℂ) = ∑ i, ((amp (pv v) pt (wgt L n h) i / 2 : ℝ) : ℂ) * ((E : ℝ) : ℂ) := by
    rw [Finset.sum_div, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_mul, hamp, show wgt L n h i * renN n v / 2 * E = wgt L n h i / 2 * (renN n v * E) by ring, hRE, mul_one]
  rw [e1, e2, ← Finset.sum_sub_distrib]
  have t : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), ‖((amp (pv v) pt (wgt L n h) i / 2 : ℝ) : ℂ) * (omg T (g n) (pv v • pt i - cm v n) + omg T (g n) (-(pv v • pt i) - cm v n)) -
      ((amp (pv v) pt (wgt L n h) i / 2 : ℝ) : ℂ) * ((E : ℝ) : ℂ)‖ ≤ |wgt L n h i| * (renN n v * errN n) := fun i _ => by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, hamp, abs_div, abs_mul, abs_two, abs_of_pos (show 0 < renN n v from Real.exp_pos _)]
    have a1 : ‖omg T (g n) (pv v • pt i - cm v n) + omg T (g n) (-(pv v • pt i) - cm v n) - ((E : ℝ) : ℂ)‖ ≤ 2 * errN n := by
      rw [add_sub_right_comm]; exact (norm_add_le _ _).trans (by linarith [h1 i, h2 i])
    refine (mul_le_mul_of_nonneg_left a1 (by have := Real.exp_pos (pv v ^ 2 * circ (n + 1) covF 0 / 2); unfold renN; positivity)).trans (le_of_eq (by ring))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum t).trans ?_)
  rw [← Finset.sum_mul]
  have h3 : renN n v * errN n ≤ ((n : ℝ) + 1)⁻¹ := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (errN_pos n).le) (ren_sq_err_le n v)
    have := one_le_renN n v; nlinarith
  exact mul_le_mul hw.sum_le h3 (mul_nonneg (Real.exp_pos _).le (errN_pos n).le) hw.nonneg

/-- **A small constant test function makes, from the vacuum, a state that overlaps the state of momentum `p_v`**, by an amount independent of `n`. -/
theorem mode_overlap (hL : 0 < L) (v : ℕ) : ∃ (h : Test L) (b : ℝ), 0 < b ∧ ∀ᶠ n : ℕ in atTop,
    b ≤ ‖⟪phaseOp (smear L (insA g) n v h) (Om T g n), kick T (n + 1) (g n) (cm v n)⟫_ℂ‖ := by
  let one : Test L := ⟨fun _ => 1, contDiff_const, fun _ => rfl⟩
  obtain ⟨ε, hε, h1⟩ := word_linear hg hL v one (L / 16) (by positivity)
  refine ⟨ε • one, ε * L / 8, by positivity, ?_⟩
  have hs : ∀ n, ∑ i, wgt L n one i = L := fun n => by
    simp only [wgt, one, mul_one]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp
  have h3 : Tendsto (fun n : ℕ => ε * (L * 1 * ((n : ℝ) + 1)⁻¹) + errN n) atTop (𝓝 (ε * (L * 1 * 0) + 0)) := by
    have h : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact ((h.const_mul _).const_mul _).add errN_tendsto
  rw [mul_zero, mul_zero, add_zero] at h3
  filter_upwards [h1, cm_field hg hL v one (b := 1) (fun x => by simp [one]), h3.eventually (gt_mem_nhds (show (0 : ℝ) < ε * L / 16 by positivity)), eventually_ge_atTop (v + 1)] with n k1 k2 k3 hn
  have k1' := k1 ε (by rw [abs_of_pos hε])
  rw [abs_of_pos hε] at k1'
  rw [hs] at k2
  set x := phaseOp (smear L (insA g) n v (ε • one)) (Om T g n)
  set y := kick T (n + 1) (g n) (cm v n)
  set d := fv T L g n v one
  have a1 : ‖⟪y, Om T g n⟫_ℂ‖ ≤ errN n := by
    rw [← norm_inner_symm]
    refine hg.mom n (cm v n) (fun j => (adm_cm v n).abs_le ?_ j) ?_
    · rw [Real.sqrt_one]; unfold sz; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · rw [sum_cm]
      have := (momentum_ok hn).2
      have hD : ((v : ℝ) + 1) ≤ sz n := by
        have : ((v : ℝ) + 1) ≤ n := by exact_mod_cast hn
        unfold sz; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      rw [abs_of_pos (pv_pos v), pv, one_div]; exact inv_anti₀ (by positivity) hD
  have a2 : ‖⟪y, x - Om T g n - ((ε : ℂ) * Complex.I) • d⟫_ℂ‖ ≤ L / 16 * ε := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_kick, one_mul]; exact k1'
  have e : ((ε : ℂ) * Complex.I) * ((L / 2 : ℝ) : ℂ) = ⟪y, x⟫_ℂ - ⟪y, Om T g n⟫_ℂ - ⟪y, x - Om T g n - ((ε : ℂ) * Complex.I) • d⟫_ℂ - ((ε : ℂ) * Complex.I) * (⟪y, d⟫_ℂ - ((L / 2 : ℝ) : ℂ)) := by
    rw [inner_sub_right, inner_sub_right, inner_smul_right]; ring
  have a3 : ‖((ε : ℂ) * Complex.I) * ((L / 2 : ℝ) : ℂ)‖ = ε * (L / 2) := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hε.le, Real.norm_of_nonneg (by positivity)]
  have a4 : ‖((ε : ℂ) * Complex.I) * (⟪y, d⟫_ℂ - ((L / 2 : ℝ) : ℂ))‖ ≤ ε * (L * 1 * ((n : ℝ) + 1)⁻¹) := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hε.le]
    exact mul_le_mul_of_nonneg_left k2 hε.le
  rw [norm_inner_symm]
  rw [e] at a3
  have b1 := norm_sub_le (⟪y, x⟫_ℂ - ⟪y, Om T g n⟫_ℂ - ⟪y, x - Om T g n - ((ε : ℂ) * Complex.I) • d⟫_ℂ) (((ε : ℂ) * Complex.I) * (⟪y, d⟫_ℂ - ((L / 2 : ℝ) : ℂ)))
  have b2 := norm_sub_le (⟪y, x⟫_ℂ - ⟪y, Om T g n⟫_ℂ) ⟪y, x - Om T g n - ((ε : ℂ) * Complex.I) • d⟫_ℂ
  have b3 := norm_sub_le ⟪y, x⟫_ℂ ⟪y, Om T g n⟫_ℂ
  rw [a3] at b1
  have hεL := mul_pos hε hL
  linarith

/-! ## 3. The clause -/

/-- **The correlation of the insertion with itself decays no faster than the energy `p_v²/(2L)`**, in every limit. -/
theorem slow_mode (hL : 0 < L) {p : ℕ → ℕ} (hp : StrictMono p) {K : List (Letter L) → List (Letter L) → ℂ} (hK : Converges L T g (insA g) p K) (v : ℕ) :
    ∃ (h : Test L) (b : ℝ), 0 < b ∧ ∀ t : ℝ≥0, b ^ 2 * Real.exp (-(t * (pv v ^ 2 / (2 * L)))) ≤
      ‖K [Letter.weyl v h] (Letter.evolve t :: [Letter.weyl v h]) - K [Letter.weyl v h] [] * K [] [Letter.weyl v h]‖ := by
  obtain ⟨h, b, hb, h1⟩ := mode_overlap hg hL v
  refine ⟨h, b / 2, by positivity, fun t => ?_⟩
  set w : List (Letter L) := [Letter.weyl v h]
  have h2 : Tendsto (fun k => latK T L g (insA g) (p k) w (Letter.evolve t :: w) - latK T L g (insA g) (p k) w [] * latK T L g (insA g) (p k) [] w) atTop
      (𝓝 (K w (Letter.evolve t :: w) - K w [] * K [] w)) := (hK _ _).sub ((hK _ _).mul (hK _ _))
  set E := Real.exp (-(((t / 2 : ℝ≥0) : ℝ) * (pv v ^ 2 / (2 * L))))
  have hE : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hEE : E * E = Real.exp (-(t * (pv v ^ 2 / (2 * L)))) := by
    rw [← Real.exp_add]; congr 1; rw [NNReal.coe_div, NNReal.coe_ofNat]; ring
  have h3 : Tendsto (fun n => 2 * errN n) atTop (𝓝 (2 * 0)) := errN_tendsto.const_mul 2
  rw [mul_zero] at h3
  suffices key : ∀ᶠ n : ℕ in atTop, (b / 2) ^ 2 * Real.exp (-(t * (pv v ^ 2 / (2 * L)))) ≤
      ‖latK T L g (insA g) n w (Letter.evolve t :: w) - latK T L g (insA g) n w [] * latK T L g (insA g) n [] w‖ from
    ge_of_tendsto h2.norm (hp.tendsto_atTop.eventually key)
  filter_upwards [h1, cm_heat hg hL v (t / 2), h3.eventually (gt_mem_nhds (show (0 : ℝ) < b / 2 * E by positivity)), eventually_ge_atTop (v + 1)] with n k1 k2 k3 hn
  set x := phaseOp (smear L (insA g) n v h) (Om T g n) with hx
  set y := kick T (n + 1) (g n) (cm v n)
  set V := heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) (t / 2)
  set z := x - ⟪Om T g n, x⟫_ℂ • Om T g n with hz
  have hO : ‖Om T g n‖ = 1 := norm_vac _ _ _
  have hVO : V (Om T g n) = Om T g n := heat_vac _ _ _ _ _
  have hVs : ∀ a c, ⟪V a, c⟫_ℂ = ⟪a, V c⟫_ℂ := fun a c => heat_symm _ _ _ _ _ _ _
  have hOO : ⟪Om T g n, Om T g n⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hO]; simp
  -- the connected correlation is the square of a norm
  have e1 : latK T L g (insA g) n w (Letter.evolve t :: w) - latK T L g (insA g) n w [] * latK T L g (insA g) n [] w = ((‖V z‖ ^ 2 : ℝ) : ℂ) := by
    have c1 : latK T L g (insA g) n w (Letter.evolve t :: w) = ⟪V x, V x⟫_ℂ := by
      rw [hVs]
      show ⟪x, heat T (n + 1) (epsL_nonneg g n) (scaleL L g n) t x⟫_ℂ = ⟪x, V (V x)⟫_ℂ
      rw [heat_add, add_halves]
    have c2 : latK T L g (insA g) n w [] * latK T L g (insA g) n [] w = ⟪x, Om T g n⟫_ℂ * ⟪Om T g n, x⟫_ℂ := rfl
    have c3 : ((‖V z‖ ^ 2 : ℝ) : ℂ) = ⟪V z, V z⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have c4 : ⟪V x, Om T g n⟫_ℂ = ⟪x, Om T g n⟫_ℂ := by rw [hVs, hVO]
    have c5 : ⟪Om T g n, V x⟫_ℂ = ⟪Om T g n, x⟫_ℂ := by rw [← hVs, hVO]
    rw [c1, c2, c3, hz, map_sub, map_smul, hVO, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, hOO, c4, c5, inner_conj_symm]
    ring
  show _ ≤ ‖latK T L g (insA g) n w (Letter.evolve t :: w) - latK T L g (insA g) n w [] * latK T L g (insA g) n [] w‖
  rw [e1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  -- its overlap with the state of momentum `p_v`
  have a1 : ‖⟪Om T g n, y⟫_ℂ‖ ≤ errN n := by
    refine hg.mom n (cm v n) (fun j => (adm_cm v n).abs_le ?_ j) ?_
    · rw [Real.sqrt_one]; unfold sz; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · rw [sum_cm]
      have hD : ((v : ℝ) + 1) ≤ sz n := by
        have : ((v : ℝ) + 1) ≤ n := by exact_mod_cast hn
        unfold sz; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      rw [abs_of_pos (pv_pos v), pv, one_div]; exact inv_anti₀ (by positivity) hD
  have hx1 : ‖x‖ ≤ 1 := (norm_phaseOp_le _ _).trans hO.le
  have hz1 : ‖V z‖ ≥ ‖⟪V z, y⟫_ℂ‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) (V z) y
    rwa [norm_kick, mul_one] at this
  have hox : ‖⟪Om T g n, x⟫_ℂ‖ ≤ 1 := (norm_inner_le_norm _ _).trans (by rw [hO, one_mul]; exact hx1)
  have e2 : (E : ℂ) * ⟪x, y⟫_ℂ = ⟪V z, y⟫_ℂ + conj ⟪Om T g n, x⟫_ℂ * ⟪Om T g n, y⟫_ℂ - ⟪x, V y - (E : ℂ) • y⟫_ℂ := by
    have c5 : ⟪V z, y⟫_ℂ = ⟪x, V y⟫_ℂ - conj ⟪Om T g n, x⟫_ℂ * ⟪Om T g n, y⟫_ℂ := by
      rw [hVs, hz, inner_sub_left, inner_smul_left, ← hVs (Om T g n), hVO]
    rw [c5, inner_sub_right, inner_smul_right]; ring
  have a2 : ‖(E : ℂ) * ⟪x, y⟫_ℂ‖ = E * ‖⟪x, y⟫_ℂ‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hE.le]
  have a3 : ‖⟪x, V y - (E : ℂ) • y⟫_ℂ‖ ≤ errN n := (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx1).trans k2)
  have a4 : ‖conj ⟪Om T g n, x⟫_ℂ * ⟪Om T g n, y⟫_ℂ‖ ≤ errN n := by
    rw [norm_mul, RCLike.norm_conj]; exact (mul_le_of_le_one_left (norm_nonneg _) hox).trans a1
  rw [e2] at a2
  have a5 := norm_sub_le (⟪V z, y⟫_ℂ + conj ⟪Om T g n, x⟫_ℂ * ⟪Om T g n, y⟫_ℂ) ⟪x, V y - (E : ℂ) • y⟫_ℂ
  have a6 := norm_add_le ⟪V z, y⟫_ℂ (conj ⟪Om T g n, x⟫_ℂ * ⟪Om T g n, y⟫_ℂ)
  have a7 := mul_le_mul_of_nonneg_left k1 hE.le
  have a8 : b / 2 * E ≤ ‖V z‖ := by nlinarith
  calc (b / 2) ^ 2 * Real.exp (-(t * (pv v ^ 2 / (2 * L)))) = (b / 2 * E) ^ 2 := by rw [← hEE]; ring
    _ ≤ ‖V z‖ ^ 2 := pow_le_pow_left₀ (by positivity) a8 2

omit hg in
/-- An energy `p_v²/(2L)` lies below any `α > 0`. -/
theorem exists_slow (hL : 0 < L) {α : ℝ} (hα : 0 < α) : ∃ v : ℕ, pv v ^ 2 / (2 * L) < α := by
  have h1 : Tendsto (fun v : ℕ => pv v ^ 2 / (2 * L)) atTop (𝓝 (0 ^ 2 / (2 * L))) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).div_const _
  rw [zero_pow two_ne_zero, zero_div] at h1
  exact (h1.eventually (gt_mem_nhds hα)).exists

/-- **No limit has a mass gap**: at every rate `α > 0` some connected correlation decays more slowly than `A e^{−αt}`, for every `A`. -/
theorem no_mass_gap (hL : 0 < L) {p : ℕ → ℕ} (hp : StrictMono p) {K : List (Letter L) → List (Letter L) → ℂ} (hK : Converges L T g (insA g) p K) {α : ℝ} (hα : 0 < α) :
    ∃ w : List (Letter L), ∀ A : ℝ, ∃ t : ℝ≥0, A * Real.exp (-(t * α)) < ‖K w (Letter.evolve t :: w) - K w [] * K [] w‖ := by
  obtain ⟨v, hv⟩ := exists_slow (L := L) hL hα
  obtain ⟨h, b, hb, h2⟩ := slow_mode hg hL hp hK v
  refine ⟨[Letter.weyl v h], fun A => ?_⟩
  set e := pv v ^ 2 / (2 * L)
  have h3 : Tendsto (fun s : ℝ≥0 => A * Real.exp (-((s : ℝ) * (α - e)))) atTop (𝓝 (A * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((NNReal.tendsto_coe_atTop.2 tendsto_id).atTop_mul_const (sub_pos.2 hv))).const_mul _
  rw [mul_zero] at h3
  obtain ⟨t, ht⟩ := (h3.eventually (gt_mem_nhds (show (0 : ℝ) < b ^ 2 by positivity))).exists
  refine ⟨t, lt_of_lt_of_le ?_ (h2 t)⟩
  have h4 := mul_lt_mul_of_pos_right ht (Real.exp_pos (-(t * e)))
  rw [mul_assoc, ← Real.exp_add, show -((t : ℝ) * (α - e)) + -(t * e) = -(t * α) by ring] at h4
  exact h4

/-- **No limit has the spectrum of finitely many free fields with zero modes on a flat torus**: the clause `Interacting`. -/
theorem interacting (hL : 0 < L) {p : ℕ → ℕ} (hp : StrictMono p) {K : List (Letter L) → List (Letter L) → ℂ} (hK : Converges L T g (insA g) p K) : Interacting K := by
  rintro ⟨r, q, m, Q, hm, hQ, H⟩
  obtain ⟨α, hα, hS⟩ := freeEnergies_gap hL m Q hm hQ
  -- a momentum whose energy is below `α`
  have h1 : Tendsto (fun v : ℕ => pv v ^ 2 / (2 * L)) atTop (𝓝 (0 ^ 2 / (2 * L))) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).div_const _
  rw [zero_pow two_ne_zero, zero_div] at h1
  obtain ⟨v, hv⟩ := (h1.eventually (gt_mem_nhds hα)).exists
  set e := pv v ^ 2 / (2 * L)
  obtain ⟨h, b, hb, h2⟩ := slow_mode hg hL hp hK v
  set w : List (Letter L) := [Letter.weyl v h]
  obtain ⟨ι, E, c, hE, h3⟩ := H w w
  -- the sum of exponentials converges absolutely at time one
  have h4 := (h3 1 one_pos).summable.norm
  set A := ∑' i, ‖c i * ((Real.exp (-(((1 : ℝ≥0) : ℝ) * E i)) : ℝ) : ℂ)‖
  have hE0 : ∀ i, 0 ≤ E i := fun i => (hS _ (hE i)).elim (fun h => h.ge) fun h => hα.le.trans h
  have h5 : ∀ s t : ℝ≥0, 1 ≤ s → s ≤ t → ‖K w (Letter.evolve s :: w) - K w (Letter.evolve t :: w)‖ ≤ A * Real.exp (-(((s : ℝ) - 1) * α)) := fun s t hs hst => by
    have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
    have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
    have k1 := (h3 s (one_pos.trans_le hs)).sub (h3 t (one_pos.trans_le (hs.trans hst)))
    rw [← k1.tsum_eq]
    refine tsum_of_norm_bounded (h4.hasSum.mul_right _) fun i => ?_
    rw [← mul_sub, norm_mul, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp, ← Real.exp_add]
    rcases hS _ (hE i) with h0 | h0
    · rw [h0]; simp; positivity
    · have k2 : Real.exp (-(t * E i)) ≤ Real.exp (-(s * E i)) := Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hst' (hE0 i)))
      rw [abs_of_nonneg (sub_nonneg.2 k2)]
      refine (sub_le_self _ (Real.exp_pos _).le).trans (Real.exp_le_exp.2 ?_)
      have := mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hs')
      rw [NNReal.coe_one]; linarith
  -- so the connected correlation decays at the rate `α`
  have h6 : ∀ s : ℝ≥0, 1 ≤ s → b ^ 2 * Real.exp (-(s * e)) ≤ A * Real.exp (-(((s : ℝ) - 1) * α)) := fun s hs => by
    refine (h2 s).trans (le_of_tendsto ((tendsto_const_nhds.sub (clustering hg hL hp hK w w)).norm) ?_)
    filter_upwards [eventually_ge_atTop s] with t ht
    exact h5 s t hs ht
  have h7 : ∀ s : ℝ≥0, 1 ≤ s → b ^ 2 ≤ A * Real.exp α * Real.exp (-((s : ℝ) * (α - e))) := fun s hs => by
    have k1 := mul_le_mul_of_nonneg_right (h6 s hs) (Real.exp_pos (s * e)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at k1
    refine k1.trans (le_of_eq ?_)
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have h8 : Tendsto (fun s : ℝ≥0 => A * Real.exp α * Real.exp (-((s : ℝ) * (α - e)))) atTop (𝓝 (A * Real.exp α * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((NNReal.tendsto_coe_atTop.2 tendsto_id).atTop_mul_const (sub_pos.2 hv))).const_mul _
  rw [mul_zero] at h8
  have h9 := ge_of_tendsto h8 ((eventually_ge_atTop 1).mono h7)
  exact absurd h9 (not_le.2 (by positivity))

end lattice

end RH.GravityLaw.FreeString
