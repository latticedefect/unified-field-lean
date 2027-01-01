import Vendor.Whole.Dec27.PastExtremal.Root

/-!
# The one statement at each volume, at every coupling; what is left is one `q` for all volumes

* **`volume_root`**: for every `SU(N)`, every `β ≥ 0` and every side `L` there is `q > 1` at which the transfer operator of the 4D lattice is
  a strict root (`RH.PastExtremal.StrictRootAt`). No hypothesis, weak coupling included. From `transfer_hasRatio`, a gap at each volume.
* `RH.PastExtremal.uniformGap_iff_root` has the same words in the other order: one `q` for every large `L`. So the open part of the gap is the
  exchange of `∀ L, ∃ q` for `∃ q, ∀ L`, and nothing else.
* **`exchange_fails`**: the exchange is not a fact about steps. The operators `diag(1, 1 − 1/(n + 2))` are each a strict root, and no `q` serves
  for all large `n`. So the root being proved on other objects, or at each volume, gives no gap: what bounds `q` has to come from the lattice.
* **`WeakGap`**: the gap from some coupling on, for each `SU(N)`; `weakGap_iff_root`. It follows from the gap at every coupling
  (`weakGap_of_gap`) and is where the continuum is. For `N ≥ 5` simulations show a first-order transition of Wilson's action at one
  coupling, where a gap at every coupling should fail; `WeakGap` does not ask anything there. That is not proved here.

**Triviality check.** `volume_root` is the gap of one compact positive kernel in the words of the root, and `q` may run to `1` as `L` grows.
It is not progress on the gap: it says where the open part is.
-/

set_option autoImplicit false

noncomputable section

namespace RH.VolumeRoot

open Real RH.PastExtremal RH.TransferOperator RH.ClosedLine RH.ClosedLine.FullStep RH.ClosedLine.Overspin RH.HeckeHoles RH.ClassGaugeBridge YMCentre.Toy2D

/-- **Any ratio below `1` is a strict root at some `q > 1`.** -/
theorem root_of_ratio {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H →L[ℝ] H} {r : ℝ} (hr : r < 1) (h : HasRatio T r) :
    ∃ q, 1 < q ∧ StrictRootAt q T := by
  set s := max r (1 / 2) with hs
  have s0 : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have s1 : s < 1 := max_lt hr (by norm_num)
  set δ := -log s with hδ
  have hδ0 : 0 < δ := neg_pos.2 (log_neg s0 s1)
  have hs' : exp (-δ) = s := by rw [hδ, neg_neg, exp_log s0]
  obtain ⟨q, hq, hc⟩ := exists_hole (eff_pos (half_pos hδ0))
  have e := cHat_eq_exp_tension (two_couplingStar_pos hq)
  rw [hc, tension_eff (half_pos hδ0), ← hc] at e
  have hlt : r < cHat (2 * couplingStar q) 1 := by
    rw [e]
    refine (le_max_left r (1 / 2)).trans_lt ?_
    rw [← hs, ← hs']
    exact exp_lt_exp.2 (by linarith)
  exact ⟨q, hq, (pastBy_one_iff (by linarith) _).1 (pastBy_of_ratio hq h hlt (by rw [one_mul]; exact hlt.le))⟩

/-- **The one statement at each volume, at every coupling**, for every `SU(N)`. No hypothesis. -/
theorem volume_root (N L : ℕ) [NeZero L] {β : ℝ} (hβ : 0 ≤ β) : ∃ q, 1 < q ∧ StrictRootAt q (transfer N L β) := by
  obtain ⟨r, -, hr, h⟩ := transfer_hasRatio N L hβ
  exact root_of_ratio hr h

/-! ## The exchange is not automatic -/

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `diag(1, 1 − 1/(n + 2))`. -/
def slow (n : ℕ) : Plane →L[ℝ] Plane :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2) (Matrix.diagonal ![1, 1 - 1 / ((n : ℝ) + 2)])

theorem slow_apply (n : ℕ) (f : Plane) (i : Fin 2) : slow n f i = ![1, 1 - 1 / ((n : ℝ) + 2)] i * f i := by
  simp [slow, Matrix.mulVec_diagonal]

theorem rate_mem (n : ℕ) : 0 < 1 - 1 / ((n : ℝ) + 2) ∧ 1 - 1 / ((n : ℝ) + 2) < 1 := by
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h : (0 : ℝ) < n + 2 := by positivity
  have h1 : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one h]; linarith
  have h2 : 0 < 1 / ((n : ℝ) + 2) := by positivity
  constructor <;> linarith

theorem slow_ratio (n : ℕ) : HasRatio (slow n) (1 - 1 / ((n : ℝ) + 2)) := by
  obtain ⟨c0, -⟩ := rate_mem n
  refine ⟨1, EuclideanSpace.single 0 1, one_pos, by simp, ?_, fun f hf => ?_⟩
  · ext i; rw [slow_apply]; fin_cases i <;> simp
  · have h0 : f 0 = 0 := by simpa [EuclideanSpace.inner_single_left] using hf
    have e : slow n f = (1 - 1 / ((n : ℝ) + 2)) • f := by
      ext i; rw [slow_apply]; fin_cases i <;> simp [h0]
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos c0, mul_one]

/-- Each is a strict root. -/
theorem slow_root (n : ℕ) : ∃ q, 1 < q ∧ StrictRootAt q (slow n) := root_of_ratio (rate_mem n).2 (slow_ratio n)

/-- At one `q` the rate of `slow n` is in the open band. -/
theorem band_of_slow {q : ℝ} (hq : 1 < q) {n : ℕ} (h : StrictRootAt q (slow n)) : ((q + 1) * (1 - 1 / ((n : ℝ) + 2))) ^ 2 < 4 * q := by
  obtain ⟨c0, c1⟩ := rate_mem n
  have s0 : ∀ f : Plane, slow n f 0 = f 0 := fun f => by rw [slow_apply]; simp
  have s1 : ∀ f : Plane, slow n f 1 = (1 - 1 / ((n : ℝ) + 2)) * f 1 := fun f => by rw [slow_apply]; simp
  generalize 1 - 1 / ((n : ℝ) + 2) = c at c0 c1 s1 ⊢
  obtain ⟨lam, Ω, hl, hΩ, hT, hr⟩ := h
  have a0 : Ω 0 = lam * Ω 0 := by
    have h2 := s0 Ω
    rw [hT, PiLp.smul_apply, smul_eq_mul] at h2
    exact h2.symm
  have a1 : c * Ω 1 = lam * Ω 1 := by
    have h2 := s1 Ω
    rw [hT, PiLp.smul_apply, smul_eq_mul] at h2
    exact h2.symm
  have hne : Ω 0 ≠ 0 ∨ Ω 1 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have : Ω = 0 := by ext i; fin_cases i <;> simp [hcon.1, hcon.2]
    rw [this, norm_zero] at hΩ
    exact zero_ne_one hΩ
  rcases hne with h0 | h1
  · have l1 : lam = 1 := (mul_right_cancel₀ h0 (by rw [one_mul]; exact a0)).symm
    have z1 : Ω 1 = 0 := by
      have h2 : (1 - c) * Ω 1 = 0 := by rw [l1] at a1; linarith
      exact (mul_eq_zero.1 h2).resolve_left (by linarith)
    have h3 := hr c ⟨EuclideanSpace.single 1 1, by simp [EuclideanSpace.inner_single_right, z1], by simp, by
      ext i; fin_cases i
      · simpa using s0 (EuclideanSpace.single 1 1)
      · simpa using s1 (EuclideanSpace.single 1 1)⟩
    simpa [Step.hole, opStep, l1] using h3
  · have l1 : lam = c := (mul_right_cancel₀ h1 a1).symm
    have z0 : Ω 0 = 0 := by
      have h2 : (1 - c) * Ω 0 = 0 := by rw [l1] at a0; linarith
      exact (mul_eq_zero.1 h2).resolve_left (by linarith)
    have h3 := hr 1 ⟨EuclideanSpace.single 0 1, by simp [EuclideanSpace.inner_single_right, z0], by simp, by
      ext i; fin_cases i
      · simpa using s0 (EuclideanSpace.single 0 1)
      · simpa using s1 (EuclideanSpace.single 0 1)⟩
    have h4 : ((q + 1) * 1 / c) ^ 2 < 4 * q := by simpa [Step.hole, opStep, l1] using h3
    refine lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) ?_ 2) h4
    rw [mul_one, le_div_iff₀ c0, mul_assoc]
    exact mul_le_of_le_one_right (by linarith) (by nlinarith)

/-- **The exchange fails**: every `slow n` is a strict root at some `q > 1`, and no `q > 1` serves for all large `n`. -/
theorem exchange_fails : (∀ n, ∃ q, 1 < q ∧ StrictRootAt q (slow n)) ∧ ¬ ∃ q, 1 < q ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → StrictRootAt q (slow n) := by
  refine ⟨slow_root, ?_⟩
  rintro ⟨q, hq, n₀, h⟩
  have hlim : Filter.Tendsto (fun n : ℕ => ((q + 1) * (1 - 1 / ((n : ℝ) + 2))) ^ 2) Filter.atTop (nhds (((q + 1) * (1 - 0)) ^ 2)) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 : Filter.Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      h1.inv_tendsto_atTop.congr fun n => (one_div _).symm
    exact ((tendsto_const_nhds.sub h2).const_mul _).pow 2
  have hle := le_of_tendsto hlim (Filter.eventually_atTop.2 ⟨n₀, fun n hn => (band_of_slow hq (h n hn)).le⟩)
  nlinarith [mul_pos (sub_pos.2 hq) (sub_pos.2 hq)]

/-! ## The gap from some coupling on -/

/-- **The gap at weak coupling**: for every `SU(N)`, one ratio for every large volume at each coupling from some `β₀` on. Open. -/
def WeakGap : Prop := ∀ N : ℕ, 2 ≤ N → ∃ β₀ : ℝ, 0 ≤ β₀ ∧ ∀ β, β₀ ≤ β → UniformGap N β

/-- It is the root at one `q` for every large volume, at each coupling from some `β₀` on. -/
theorem weakGap_iff_root : WeakGap ↔ ∀ N : ℕ, 2 ≤ N → ∃ β₀ : ℝ, 0 ≤ β₀ ∧ ∀ β, β₀ ≤ β →
    ∃ q, 1 < q ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → StrictRootAt q (transfer N L β) :=
  forall_congr' fun _ => forall_congr' fun _ => exists_congr fun _ => and_congr_right fun h0 =>
    forall_congr' fun _ => forall_congr' fun hb => uniformGap_iff_root (h0.trans hb)

/-- The gap at every coupling gives it. -/
theorem weakGap_of_gap (h : ∀ N : ℕ, 2 ≤ N → ∀ β : ℝ, 0 ≤ β → UniformGap N β) : WeakGap :=
  fun N hN => ⟨0, le_rfl, h N hN⟩

end RH.VolumeRoot

end

#print axioms RH.VolumeRoot.volume_root
#print axioms RH.VolumeRoot.exchange_fails
#print axioms RH.VolumeRoot.weakGap_iff_root
#print axioms RH.VolumeRoot.weakGap_of_gap
