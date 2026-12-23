import Vendor.Whole.Dec23.OneBox.BoxTorus

/-!
# One box gives the gap of the 4D Wilson lattice at every larger volume

For `SU(N)`, `β ≥ 0` and `L₀ ≥ 2`, `boxDefect N β L₀ = 1 - Z(2L₀, 2L₀, 2L₀, 2L₀) / Z(L₀, 2L₀, 2L₀, 2L₀)²`, with `Z` the
partition function on the periodic box: the weight off the vacuum in the thermal state of the slice `(2L₀)³` at the
period `L₀`.

* `hasRatio_of_eigenbasis`: a ratio of the eigenvalues in a Hilbert basis is the spectral ratio of the operator.
* `transfer_hasRatio_of_box`: if `boxDefect N β L₀ ≤ u` with `0 < u < 1/80`, then for every side `L ≥ 2L₀` the transfer
  operator has the ratio `e^{-δ}`, `δ = -log(80u)/L₀`.
* `uniformGap_of_box`: if `boxDefect N β L₀ < 1/80` for one `L₀ ≥ 2`, then `UniformGap N β`.
* `SmallBox N β`: there is such an `L₀`; `uniformGap_of_smallBox`.
* `smallBox_strong`, `uniformGap_strong`: for `0 ≤ β < 1/245760` the box `L₀ = 2` is small, so `UniformGap N β` holds there.

Why it is here: `UniformGap` asks for one gap at every large volume. This replaces it by one inequality between two
partition functions on finite boxes at the coupling `β`, which is the open input at weak coupling.
-/

set_option autoImplicit false

namespace RH.OneBox

open MeasureTheory StatementsV3 Filter RH.TransferOperator

/-- **A ratio of the eigenvalues is the spectral ratio of the operator.** -/
theorem hasRatio_of_eigenbasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}
    (e : HilbertBasis ι ℝ H) {T : H →L[ℝ] H} (hsymm : (T : H →ₗ[ℝ] H).IsSymmetric) {lam : ι → ℝ}
    (he : ∀ i, T (e i) = lam i • e i) (hnn : ∀ i, 0 ≤ lam i) {i₀ : ι} (h0 : 0 < lam i₀) {r : ℝ} (hr : 0 ≤ r)
    (hle : ∀ i, i ≠ i₀ → lam i ≤ r * lam i₀) : HasRatio T r := by
  have hei : ∀ i (g : H), inner ℝ (e i) (T g) = lam i * inner ℝ (e i) g := fun i g => by
    have h : inner ℝ (T (e i)) g = inner ℝ (e i) (T g) := hsymm (e i) g
    rw [← h, he, real_inner_smul_left]
  have hnorm : ∀ g : H, HasSum (fun i => inner ℝ (e i) g ^ 2) (‖g‖ ^ 2) := fun g => by
    have h := e.hasSum_inner_mul_inner g g
    rw [real_inner_self_eq_norm_sq] at h
    refine h.congr_fun fun i => ?_
    rw [real_inner_comm (e i) g]; ring
  have hTnorm : ∀ g : H, HasSum (fun i => lam i ^ 2 * inner ℝ (e i) g ^ 2) (‖T g‖ ^ 2) := fun g => by
    refine (hnorm (T g)).congr_fun fun i => ?_
    rw [hei]; ring
  refine ⟨lam i₀, e i₀, h0, e.orthonormal.1 i₀, he i₀, fun f hf => ?_⟩
  refine le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg hr h0.le) (norm_nonneg f))
  rw [mul_pow]
  refine hasSum_le (fun i => ?_) (hTnorm f) ((hnorm f).mul_left _)
  by_cases hi : i = i₀
  · rw [hi, hf]; simp
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hnn i) (hle i hi) 2) (sq_nonneg _)

/-- The defect of one box: `1 - Z(2L₀, 2L₀, 2L₀, 2L₀) / Z(L₀, 2L₀, 2L₀, 2L₀)²`. -/
noncomputable def boxDefect (N : ℕ) (β : ℝ) (L₀ : ℕ) : ℝ :=
  1 - boxZ N β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2

/-- **One box gives the gap at every larger side, with its rate.** -/
theorem transfer_hasRatio_of_box {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {u : ℝ} (hu0 : 0 < u)
    (hu : u < 1 / 80) (hbox : boxDefect N β L₀ ≤ u) (L : ℕ) [NeZero L] (hL : 2 * L₀ ≤ L) :
    HasRatio (transfer N L β) (Real.exp (-(-Real.log (80 * u) / L₀))) := by
  obtain ⟨k, hk⟩ := (box_boxZ N hβ).purity_cube hL₀ hu0.le hu.le (by unfold boxDefect at hbox; linarith) hL
  set n := 2 ^ (k + 1) * L₀ with hn
  have hL₀' : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  have hn2 : 2 ≤ n := hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have : NeZero n := ⟨by omega⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  obtain ⟨ι, -, e, lam, he, hs⟩ := hasSum_eigenvalues (sliceHaar N L) (K := transferKernel N L β) (transferKernel_symm β)
  have hnn : ∀ i, 0 ≤ lam i := fun i => by
    have h : 0 ≤ inner ℝ (e i) (kerOp (sliceHaar N L) (transferKernel N L β) (e i)) := transfer_nonneg N L hβ (e i)
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
    simpa using h
  have hZ : ∀ m, 2 ≤ m → HasSum (fun i => lam i ^ m) (boxZ N β m L L L) := fun m hm => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [← boxZ_cube N L β (j + 2)]
    exact hs j
  -- `x = r ^ n` with `r` the ratio claimed
  set r := Real.exp (-(-Real.log (80 * u) / L₀)) with hr
  have hx : r ^ n = (80 * u) ^ 2 ^ (k + 1) := by
    rw [hr, ← Real.exp_nat_mul, hn]
    push_cast
    rw [show (2 : ℝ) ^ (k + 1) * L₀ * -(-Real.log (80 * u) / L₀) = ((2 ^ (k + 1) : ℕ) : ℝ) * Real.log (80 * u) by
      push_cast; field_simp, Real.exp_nat_mul, Real.exp_log (by linarith)]
  rw [← hx] at hk
  have hx0 : 0 < r ^ n := pow_pos (Real.exp_pos _) n
  have hx1 : r ^ n ≤ 1 := by rw [hx]; exact pow_le_one₀ (by linarith) (by linarith)
  obtain ⟨i₀, h0, htop⟩ := exists_top hnn (by omega) (hZ n hn2) (hZ (2 * n) (by omega)) (siteZ_pos _ β)
    (u := 1 / 80 * r ^ n) (by linarith) hk
  refine hasRatio_of_eigenbasis e (transfer_symm N L β) he hnn h0 (Real.exp_pos _).le fun i hi => ?_
  refine le_of_pow_le_pow_left₀ (n := n) (by omega) (mul_nonneg (Real.exp_pos _).le h0.le) ?_
  rw [mul_pow]
  refine (htop i hi).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg h0.le n))
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **One box gives the lattice mass gap at the coupling `β`**: if `boxDefect N β L₀ < 1/80` for one `L₀ ≥ 2`, the ratio of
the transfer operator stays below one `e^{-δ}` at every side `L ≥ 2L₀`. -/
theorem uniformGap_of_box {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) (hbox : boxDefect N β L₀ < 1 / 80) :
    UniformGap N β := by
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt hbox (by norm_num : (0 : ℝ) < 1 / 80))
  have hu0 : 0 < u := (le_max_right _ _).trans_lt hu1
  have hL₀' : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  refine ⟨-Real.log (80 * u) / L₀, div_pos (neg_pos.2 (Real.log_neg (by linarith) (by linarith))) hL₀', 2 * L₀,
    fun L _ hL => transfer_hasRatio_of_box hβ hL₀ hu0 hu2 ((le_max_left _ _).trans hu1.le) L hL⟩

/-- **The one input**: one box whose defect is below `1/80`. -/
def SmallBox (N : ℕ) (β : ℝ) : Prop := ∃ L₀ : ℕ, 2 ≤ L₀ ∧ boxDefect N β L₀ < 1 / 80

theorem uniformGap_of_smallBox {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) (h : SmallBox N β) : UniformGap N β := by
  obtain ⟨L₀, hL₀, hbox⟩ := h
  exact uniformGap_of_box hβ hL₀ hbox

/-! ## The input holds at small coupling -/

theorem plaq_le_two (N : ℕ) (g : SUN N) : plaq N g ≤ 2 := by
  have h := (abs_le.1 (abs_re_trace_le g)).1
  have h1 : -1 ≤ (Matrix.trace (g : Matrix (Fin N) (Fin N) ℂ)).re / (N : ℝ) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [le_div_iff₀ (by exact_mod_cast hN)]; linarith
  unfold plaq
  linarith

/-- The action is at most `12` for each site: six planes, each at most `2`. -/
theorem act4_le {N : ℕ} {X : Type} [Fintype X] (sh : Fin 4 → X → X) (U : X → Fin 4 → SUN N) :
    act4 sh U ≤ 12 * Fintype.card X := by
  have h : ∀ x : X, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), plaq N (plaq4 sh U x μ ν) ≤ 12 :=
    fun x => by
      calc _ ≤ ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), (2 : ℝ) :=
            Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => plaq_le_two N _
        _ = 12 := by
            simp only [Finset.sum_filter, Fin.sum_univ_four]
            norm_num [Fin.lt_def]
  calc act4 sh U ≤ ∑ _x : X, (12 : ℝ) := Finset.sum_le_sum fun x _ => h x
    _ = 12 * Fintype.card X := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

theorem act4_nonneg {N : ℕ} {X : Type} [Fintype X] (sh : Fin 4 → X → X) (U : X → Fin 4 → SUN N) : 0 ≤ act4 sh U :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => plaq_nonneg N _

/-- `e^{-12 β |X|} ≤ Z ≤ 1` for `β ≥ 0`. -/
theorem siteZ_bounds {N : ℕ} {X : Type} [Fintype X] (sh : Fin 4 → X → X) {β : ℝ} (hβ : 0 ≤ β) :
    Real.exp (-(β * (12 * Fintype.card X))) ≤ siteZ N sh β ∧ siteZ N sh β ≤ 1 := by
  have hi : Integrable (fun U : X → Fin 4 → SUN N => Real.exp (-(β * act4 sh U)))
      (Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N) :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_act4 sh)).neg)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  constructor
  · have h := integral_mono (integrable_const (Real.exp (-(β * (12 * Fintype.card X))))) hi fun U =>
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (act4_le sh U) hβ))
    simpa [siteZ] using h
  · have h := integral_mono hi (integrable_const (1 : ℝ)) fun U =>
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hβ (act4_nonneg sh U)))
    simpa [siteZ] using h

/-- **At small coupling the box `L₀ = 2` is small.** -/
theorem smallBox_strong (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1 / 245760) : SmallBox N β := by
  refine ⟨2, le_rfl, ?_⟩
  have h1 : 1 - 3072 * β ≤ boxZ N β (2 * 2) (2 * 2) (2 * 2) (2 * 2) := by
    have h := (siteZ_bounds (N := N) (boxSh (2 * 2) (2 * 2) (2 * 2) (2 * 2)) hβ).1
    have hc : (Fintype.card (Fin (2 * 2) × Fin (2 * 2) × Fin (2 * 2) × Fin (2 * 2)) : ℝ) = 256 := by
      simp only [Fintype.card_prod, Fintype.card_fin]; norm_num
    rw [hc] at h
    have h2 := Real.add_one_le_exp (-(β * (12 * 256)))
    unfold boxZ
    linarith
  have h2 : boxZ N β 2 (2 * 2) (2 * 2) (2 * 2) ≤ 1 := (siteZ_bounds _ hβ).2
  have h3 : 0 < boxZ N β 2 (2 * 2) (2 * 2) (2 * 2) := siteZ_pos _ β
  have h4 : boxZ N β (2 * 2) (2 * 2) (2 * 2) (2 * 2) ≤
      boxZ N β (2 * 2) (2 * 2) (2 * 2) (2 * 2) / boxZ N β 2 (2 * 2) (2 * 2) (2 * 2) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    exact mul_le_of_le_one_right (siteZ_pos _ β).le (pow_le_one₀ h3.le h2)
  unfold boxDefect
  linarith

/-- **A uniform gap at small coupling**, for every `SU(N)`. -/
theorem uniformGap_strong (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (hβ1 : β < 1 / 245760) : UniformGap N β :=
  uniformGap_of_smallBox hβ (smallBox_strong N hβ hβ1)

end RH.OneBox
