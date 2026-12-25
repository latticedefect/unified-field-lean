import Vendor.Whole.Dec24.GravityLaw.ManyPoints.FreeSpeed
import Vendor.Whole.Dec24.GravityLaw.WeylLaw
import Vendor.Whole.Dec25.CircleBox.TwoWay

/-!
# The partition function of the circle of tables

`circleZ T ε t N = ∑_n e^{-t λ_n}`, `λ_n = lamN T N n ε`: the trace of `e^{-tH}` for the Hamiltonian `H = ham T N ε` of a circle of
`N` tables at coupling `ε`.

* `summable_ev`: `∑_k e^{-t e_k} < ∞` over the waves of one table, from Weyl's law with its remainder.
* `hasSum_circleZ`: the trace converges for every `t > 0`, `ε ≥ 0`, `N ≥ 1`. `circleZ_zero`: at `ε = 0` it is `z(t)^N`, `z = tableZ`.
* `circleZ_ge`, `circleZ_le`: `∑_n e^{-t(1 + ε/π²) λ_n(0)} ≤ Z ≤ ∑_n e^{-t λ_n(0)}`.
* `circle_time`: in the time the trace is a sum of powers of nonnegative numbers. No hypothesis.
* `SpaceSpectral T ε`: **the named input.** At each inverse temperature `t` the trace is, in the number of points, a sum of powers
  `∑ a_i^N`, `N ≥ 2`, with real `a_i`: `Z = Tr (T_t)^N` for the transfer operator that carries one table's closed path of length `t`
  to its neighbour's, a symmetric operator with kernel `√G(ω) e^{-ε ∫_0^t d(ω, ω')²} √G(ω')`. The tree has no path integral for the
  table, so this is not proved here for `ε > 0`. `spaceSpectral_zero`: it holds at `ε = 0`, with one number `a = z(t)`.
* `circle_twoWay`: with it the circle is a `TwoWay`, so the one-box method applies. `circle_ratio`: the ratio in the eigenvalues.

Used by name: `WeylLaw.weyl_remainder`, `finite_waves`; `lamN_zero`, `lamN_bounds`, `exists_ham_eigenbasis`, `lamN_gap`
(`ManyPoints/Coupled.lean`, `GroundState.lean`); `hasSum_tuples` (`ManyPoints/FreeSpeed.lean`); `TwoWay.ratio`. New: the trace, its two
directions, the link to the one-box method.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.CircleBox

open RH.GravityLaw.ManyPoints RH.OneBox Filter Set

open scoped Topology Real

variable {κ : Type*} (T : WaveSystem κ)

/-! ## 1. One table -/

theorem summable_ev {t : ℝ} (ht : 0 < t) : Summable fun k => Real.exp (-(t * T.ev k)) := by
  classical
  have hbase : Summable fun m : ℕ => 24 * ((m : ℝ) + 1) ^ 2 * Real.exp (-(t * m)) := by
    have h := ((summable_nat_add_iff 1).2 (Real.summable_pow_mul_exp_neg_nat_mul 2 ht)).mul_left (24 * Real.exp t)
    refine h.congr fun m => ?_
    have : Real.exp (-t * ((m + 1 : ℕ) : ℝ)) = Real.exp (-t) * Real.exp (-(t * m)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [this]
    have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    push_cast
    linear_combination (24 * ((m : ℝ) + 1) ^ 2 * Real.exp (-(t * m))) * h2
  refine summable_of_sum_le (c := ∑' m : ℕ, 24 * ((m : ℝ) + 1) ^ 2 * Real.exp (-(t * m))) (fun k => (Real.exp_pos _).le) fun F => ?_
  let fl : κ → ℕ := fun k => ⌊|(T.s k).im|⌋₊
  have hterm : ∀ k, Real.exp (-(t * T.ev k)) ≤ Real.exp (-(t * fl k)) := fun k => by
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ ht.le))
    have h1 : (fl k : ℝ) ≤ |(T.s k).im| := Nat.floor_le (abs_nonneg _)
    have h2 : T.ev k = 1 / 4 + |(T.s k).im| ^ 2 := by rw [sq_abs]; rfl
    rw [h2]
    nlinarith [sq_nonneg (|(T.s k).im| - 1 / 2)]
  have hcard : ∀ m : ℕ, ((F.filter fun k => fl k = m).card : ℝ) ≤ 24 * ((m : ℝ) + 1) ^ 2 := fun m => by
    have hT : (1 : ℝ) ≤ (m : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) m; linarith
    have hf := WeylLaw.finite_waves T.b T.wave T.rep ((m : ℝ) + 1)
    have h1 : (F.filter fun k => fl k = m).card ≤ WeylLaw.waveCount T.s ((m : ℝ) + 1) := by
      rw [WeylLaw.waveCount, Set.ncard_eq_toFinset_card _ hf]
      refine Finset.card_le_card fun k hk => hf.mem_toFinset.2 ?_
      have h2 := (Finset.mem_filter.1 hk).2
      have h3 := (Nat.lt_floor_add_one |(T.s k).im|).le
      show |(T.s k).im| ≤ (m : ℝ) + 1
      rw [← h2]; exact h3
    have h2 := (abs_le.1 (WeylLaw.weyl_remainder T.b T.wave T.rep hT)).2
    have h3 : ((m : ℝ) + 1) ^ (5 / 3 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    have h4 : ((F.filter fun k => fl k = m).card : ℝ) ≤ WeylLaw.waveCount T.s ((m : ℝ) + 1) := by exact_mod_cast h1
    nlinarith [sq_nonneg ((m : ℝ) + 1)]
  calc ∑ k ∈ F, Real.exp (-(t * T.ev k)) ≤ ∑ k ∈ F, Real.exp (-(t * fl k)) := Finset.sum_le_sum fun k _ => hterm k
    _ = ∑ m ∈ F.image fl, ∑ k ∈ F.filter (fun k => fl k = m), Real.exp (-(t * fl k)) :=
        (Finset.sum_fiberwise_of_maps_to (fun k hk => Finset.mem_image_of_mem fl hk) _).symm
    _ ≤ ∑ m ∈ F.image fl, 24 * ((m : ℝ) + 1) ^ 2 * Real.exp (-(t * m)) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.1 hk).2], Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hcard m) (Real.exp_pos _).le
    _ ≤ _ := hbase.sum_le_tsum _ fun m _ => by positivity

/-- The partition function of one table. -/
def tableZ (t : ℝ) : ℝ := ∑' k, Real.exp (-(t * T.ev k))

theorem hasSum_evN {t : ℝ} (ht : 0 < t) (N : ℕ) :
    HasSum (fun J : Fin N → κ => Real.exp (-(t * T.evN J))) (tableZ T t ^ N) := by
  have hx : Summable fun k => ‖((Real.exp (-(t * T.ev k)) : ℝ) : ℂ)‖ := by
    refine (summable_ev T ht).congr fun k => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h := (hasSum_tuples hx N).2
  rw [← Complex.hasSum_ofReal]
  rw [← Complex.ofReal_tsum, ← Complex.ofReal_pow] at h
  refine h.congr_fun fun J => ?_
  rw [← Complex.ofReal_prod, ← Real.exp_sum, WaveSystem.evN, Finset.mul_sum, Finset.sum_neg_distrib]

/-! ## 2. The circle -/

/-- **The partition function of the circle of `N` tables** at coupling `ε` and inverse temperature `t` (`1` at `N = 0`). -/
def circleZ (ε t : ℝ) (N : ℕ) : ℝ :=
  if h : N = 0 then 1 else haveI : NeZero N := ⟨h⟩; ∑' n, Real.exp (-(t * lamN T N n ε))

theorem circleZ_eq (ε t : ℝ) (N : ℕ) [NeZero N] : circleZ T ε t N = ∑' n, Real.exp (-(t * lamN T N n ε)) := by
  rw [circleZ, dif_neg (NeZero.ne N)]

section circle

variable (N : ℕ) [NeZero N]

theorem hasSum_zero {t : ℝ} (ht : 0 < t) : HasSum (fun n => Real.exp (-(t * lamN T N n 0))) (tableZ T t ^ N) := by
  obtain ⟨g, hg⟩ := lamN_zero T N
  refine ((g.hasSum_iff (f := fun J => Real.exp (-(t * T.evN J)))).2 (hasSum_evN T ht N)).congr_fun fun n => ?_
  rw [Function.comp_apply, hg]

/-- **The partition function converges** at every number of points, coupling and temperature. -/
theorem hasSum_circleZ {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) :
    HasSum (fun n => Real.exp (-(t * lamN T N n ε))) (circleZ T ε t N) := by
  rw [circleZ_eq]
  refine (Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) (hasSum_zero T N ht).summable).hasSum
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (lamN_bounds T N le_rfl hε n).1 ht.le))

/-- The uncoupled circle: `z(t)^N`. -/
theorem circleZ_zero {t : ℝ} (ht : 0 < t) : circleZ T 0 t N = tableZ T t ^ N :=
  (hasSum_circleZ T N le_rfl ht).unique (hasSum_zero T N ht)

theorem circleZ_le {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) : circleZ T ε t N ≤ tableZ T t ^ N :=
  hasSum_le (fun n => Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (lamN_bounds T N le_rfl hε n).1 ht.le)))
    (hasSum_circleZ T N hε ht) (hasSum_zero T N ht)

theorem circleZ_ge {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) : tableZ T (t * (1 + ε / π ^ 2)) ^ N ≤ circleZ T ε t N := by
  have h1 : 0 < 1 + ε / π ^ 2 := by positivity
  refine hasSum_le (fun n => Real.exp_le_exp.2 (neg_le_neg ?_)) (hasSum_zero T N (mul_pos ht h1)) (hasSum_circleZ T N hε ht)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ht.le
  have := (lamN_bounds T N le_rfl hε n).2
  rwa [sub_zero, one_div_mul_eq_div] at this

theorem circleZ_pos {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) : 0 < circleZ T ε t N := by
  rw [circleZ_eq]
  exact (hasSum_circleZ T N hε ht).summable.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)

theorem hasSum_pow {ε t₀ : ℝ} (hε : 0 ≤ ε) (ht : 0 < t₀) {n : ℕ} (hn : 2 ≤ n) :
    HasSum (fun i => Real.exp (-(t₀ * lamN T N i ε)) ^ n) (circleZ T ε (n * t₀) N) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine (hasSum_circleZ T N hε (mul_pos hn0 ht)).congr_fun fun i => ?_
  rw [← Real.exp_nat_mul]; congr 1; ring

/-- **In the time the partition function is a sum of powers of nonnegative numbers.** -/
theorem circle_time {ε t₀ : ℝ} (hε : 0 ≤ ε) (ht : 0 < t₀) : Spectral fun n => circleZ T ε (n * t₀) N :=
  ⟨ℕ, fun i => Real.exp (-(t₀ * lamN T N i ε)), fun _ => (Real.exp_pos _).le, fun _ hn => hasSum_pow T N hε ht hn⟩

end circle

/-! ## 3. The transfer operator along the circle -/

/-- **The named input**: at every inverse temperature the partition function is, in the number of points, the trace of the powers of one
symmetric operator: a sum of powers of real numbers. -/
def SpaceSpectral (ε : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ (ι : Type) (a : ι → ℝ), ∀ N, 2 ≤ N → HasSum (fun i => a i ^ N) (circleZ T ε t N)

/-- It holds for the uncoupled circle, with the one number `z(t)`. -/
theorem spaceSpectral_zero : SpaceSpectral T 0 := fun t ht => ⟨Unit, fun _ => tableZ T t, fun N hN => by
  have : NeZero N := ⟨by omega⟩
  rw [circleZ_zero T N ht]
  simpa using hasSum_fintype fun _ : Unit => tableZ T t ^ N⟩

theorem circle_twoWay {ε t₀ : ℝ} (hε : 0 ≤ ε) (ht : 0 < t₀) (H : SpaceSpectral T ε) :
    TwoWay fun n N => circleZ T ε (n * t₀) N where
  pos n N hn hN := by
    have : NeZero N := ⟨by omega⟩
    exact circleZ_pos T N hε (mul_pos (by exact_mod_cast (by omega : 0 < n)) ht)
  time N hN := by
    have : NeZero N := ⟨by omega⟩
    exact circle_time T N hε ht
  space n hn := H _ (mul_pos (by exact_mod_cast (by omega : 0 < n)) ht)

/-- **The defect of one box of the circle**, both directions doubled: `1 - Z(2t, 2N)/Z(t, N)⁴`. -/
def circleBox (ε t : ℝ) (N : ℕ) : ℝ := 1 - circleZ T ε (2 * t) (2 * N) / circleZ T ε t N ^ 4

/-- **One box gives one gap at every larger number of points**: if the box `t × N`, `N ≥ 2` even, has defect at most `u`,
`0 < u < 1/20`, then `λ_1 - λ_0 ≥ -log(5u)/t` for every circle of `M ≥ N` tables, even or odd. -/
theorem circle_gap_of_box {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) (H : SpaceSpectral T ε) {N : ℕ} (hN : 2 ≤ N) (he : Even N) {u : ℝ}
    (hu0 : 0 < u) (hu : u < 1 / 20) (hD : circleBox T ε t N ≤ u) (M : ℕ) [NeZero M] (hM : N ≤ M) :
    -Real.log (5 * u) / t ≤ lamN T M 1 ε - lamN T M 0 ε := by
  have ht2 : 0 < t / 2 := by linarith
  have hW := circle_twoWay T hε ht2 H
  have hD' : boxTwo (fun n N => circleZ T ε (n * (t / 2)) N) 2 N ≤ u := by
    refine le_trans (le_of_eq ?_) hD
    unfold boxTwo circleBox
    push_cast
    rw [show (4 : ℝ) * (t / 2) = 2 * t by ring, show (2 : ℝ) * (t / 2) = t by ring]
  obtain ⟨i₀, h1, h2⟩ := hW.ratio le_rfl hN he hu0 hu hD' hM (lam := fun i => Real.exp (-(t / 2 * lamN T M i ε)))
    (fun _ => (Real.exp_pos _).le) fun n hn => hasSum_pow T M hε ht2 hn
  have hlog : Real.log (5 * u) < 0 := Real.log_neg (by linarith) (by linarith)
  have hx : Real.exp (Real.log (5 * u) / ((2 : ℕ) : ℝ)) < 1 := Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos hlog (by norm_num))
  have hi : i₀ = 0 := by
    by_contra hne
    have h3 := h2 0 (Ne.symm hne)
    have h4 : Real.exp (-(t / 2 * lamN T M i₀ ε)) ≤ Real.exp (-(t / 2 * lamN T M 0 ε)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (lamN_mono T M hε (Nat.zero_le i₀)) ht2.le))
    nlinarith
  subst hi
  have h5 := h2 1 one_ne_zero
  rw [← Real.exp_add, Real.exp_le_exp] at h5
  rw [div_le_iff₀ ht]
  push_cast at h5
  linarith

end RH.GravityLaw.CircleBox

#print axioms RH.GravityLaw.CircleBox.hasSum_circleZ
#print axioms RH.GravityLaw.CircleBox.circle_time
#print axioms RH.GravityLaw.CircleBox.spaceSpectral_zero
#print axioms RH.GravityLaw.CircleBox.circle_gap_of_box
