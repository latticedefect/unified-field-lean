import Vendor.Whole.Dec30.FreeString.Core
import Vendor.Whole.Dec30.ThesisDirac.OneWilson

/-!
# The string's one massless wave is the network's light

Tom, 2026-12-30: "doesn't only light get the continuum".

The tables on a circle are a network: `ring N`, stay with chance `½`, step to each neighbour with chance `¼`. It is `Alive`, so the theorem on light at 167, `RH.ThesisDirac.only_light`, is a theorem on
the tables.

* `ring_step`: a step of the walk is `1 − ν²/4`, `ν` the frequency of the string. `own_ring`: so Wilson's term over the ring is `¾` of the string's restoring force. They are one operator.
* **`light_on_tables`**: for a wave `c ≠ 0` of the circle of tables these are one condition: the one Wilson operator over the ring has nothing left on it at rest; the string has frequency zero on it; it is the
  same at every table; the evolution of the string never changes it.
* **`cm_is_light`**: the state that shows that no limit has a mass gap (`no_mass_gap`), all tables kicked alike, is light.
* **`grid_goes_massless`**: for EVERY solution of `ContinuumCore`, whatever its couplings and insertions, the lattice gap times the spacing tends to `0`: the
  lattice has to lose its gap for a limit to exist at all.
* `waves_close`: on the ring the other waves have a frequency at each number of tables, and it tends to `0` as tables are added. At 167 the network does not grow and the others stay massive
  (`RH.ThesisDirac.window_through_flow`). That is where the two differ, and why in the limit all the waves of the ring together are one massless field.

**What this does not say.** Not that only a massless field can have a continuum limit. A mass survives when the coupling is tuned with the number of points so that the lattice gap closes like the spacing and no
faster; that is what the Yang–Mills gap asks (`RunBound`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.FreeString

open Filter RH.ThesisDirac RH.GravityLaw.ManyPoints RH.GravityLaw.CircleBox

open YangMills (Walk)

open scoped Topology NNReal

attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. The ring of tables as a network -/

section ring

variable {N : ℕ} [NeZero N]

/-- The matrix of the bonds: `2` on the point, `−1` on each neighbour. -/
theorem circ_sq_entry (i j : Fin N) : circ N (fun ν => ν ^ 2) ((i : ℝ) - (j : ℝ)) =
    2 * (if i = j then 1 else 0) - (if j = finRotate N i then 1 else 0) - (if i = finRotate N j then 1 else 0) := by
  have h1 : ∀ i j : Fin N, circ N (fun _ => 1) ((i : ℝ) - (j : ℝ) + 1) = if j = finRotate N i then 1 else 0 := fun i j => by
    rw [show (i : ℝ) - (j : ℝ) + 1 = ((((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) + 1 : ℤ) : ℝ) by push_cast; ring, circ_one]
    simp only [fin_dvd_succ_iff]
  have h2 : circ N (fun _ => 1) ((i : ℝ) - (j : ℝ) - 1) = if i = finRotate N j then 1 else 0 := by
    rw [← h1 j i, ← circ_neg]; congr 1; ring
  rw [circ_sq, circ_one_sub, h1, h2]
  split_ifs <;> norm_num

/-- **The circle of tables as a network**: stay with chance `½`, step to each neighbour with chance `¼`. -/
def ring (N : ℕ) [NeZero N] : Walk (Fin N) where
  π _ := 1
  P i j := (1 / 2) * (if i = j then 1 else 0) + (1 / 4) * (if j = finRotate N i then 1 else 0) + (1 / 4) * (if i = finRotate N j then 1 else 0)
  π_pos _ := one_pos
  P_nonneg i j := by split_ifs <;> norm_num
  ward i := by
    have h : ∑ j : Fin N, (if i = finRotate N j then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single ((finRotate N).symm i)]
      · simp
      · intro j _ hj; rw [if_neg]; intro h; exact hj (by rw [h, Equiv.symm_apply_apply])
      · exact fun h => absurd (Finset.mem_univ _) h
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h]
    simp; norm_num
  balance i j := by
    simp only [one_mul, eq_comm (a := i) (b := j)]; ring

theorem ring_P (i j : Fin N) : (ring N).P i j = (if i = j then 1 else 0) - circ N (fun ν => ν ^ 2) ((i : ℝ) - (j : ℝ)) / 4 := by
  rw [circ_sq_entry]
  show (1 / 2) * (if i = j then (1 : ℝ) else 0) + (1 / 4) * (if j = finRotate N i then 1 else 0) + (1 / 4) * (if i = finRotate N j then 1 else 0) = _
  ring

/-- **A step of the walk is `1 − ν²/4`.** -/
theorem ring_step (c : Fin N → ℝ) (i : Fin N) : ∑ j, (ring N).P i j * c j = c i - act (fun ν => ν ^ 2) c i / 4 := by
  simp only [ring_P, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [act, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The ring is alive**: one piece, and it can stay where it is. -/
theorem ring_alive : Alive (ring N) where
  joined f hf := by
    have h1 : ∀ i, f i = f (finRotate N i) := fun i => hf i _ (by
      show 0 < (1 / 2) * (if i = finRotate N i then (1 : ℝ) else 0) + (1 / 4) * (if finRotate N i = finRotate N i then 1 else 0) + (1 / 4) * (if i = finRotate N (finRotate N i) then 1 else 0)
      rw [if_pos (rfl : finRotate N i = finRotate N i)]
      split_ifs <;> norm_num)
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := NeZero.pos N; omega⟩
    have h2 : ∀ i : Fin (M + 1), f i = f 0 := fun i => by
      induction i using Fin.induction with
      | zero => rfl
      | succ i ih => rw [← ih, h1 i.castSucc, finRotate_apply, Fin.coeSucc_eq_succ]
    exact fun i j => (h2 i).trans (h2 j).symm
  odd f hf := by
    funext i
    have h1 := hf i i (by
      show 0 < (1 / 2) * (if i = i then (1 : ℝ) else 0) + (1 / 4) * (if i = finRotate N i then 1 else 0) + (1 / 4) * (if i = finRotate N i then 1 else 0)
      rw [if_pos (rfl : i = i)]
      split_ifs <;> norm_num)
    show f i = 0
    linarith

/-! ## 2. Light -/

/-- A real wave on the tables, the same in the four components of the spin. -/
def spread (c : Fin N → ℝ) : Matrix (Fin 4) (Fin N) ℂ := Matrix.of fun _ i => (c i : ℂ)

/-- **Wilson's term over the ring is `¾` of the string's restoring force.** -/
theorem own_ring (c : Fin N → ℝ) (s : Fin 4) (i : Fin N) : own (ring N) (spread c) s i = ((3 / 4 * act (fun ν => ν ^ 2) c i : ℝ) : ℂ) := by
  rw [own_apply]
  have h : ∑ j, ((ring N).P i j : ℂ) * spread c s j = ((∑ j, (ring N).P i j * c j : ℝ) : ℂ) := by
    push_cast; rfl
  rw [h, ring_step]
  show 3 * (c i : ℂ) - _ = _
  push_cast; ring

/-- A wave of frequency zero is the same at every table. -/
theorem same_of_still {c : Fin N → ℝ} (h : act id c = 0) (i j : Fin N) : c i = c j := by
  by_cases hc : c = 0
  · rw [hc]; rfl
  have h2 : act (fun ν => ν ^ 2) c = 0 := by
    have h3 := act_act id id c
    rw [h] at h3
    have h4 : act id (0 : Fin N → ℝ) = 0 := by funext i; simp [act]
    rw [h4] at h3
    rw [h3]; exact act_congr (fun k _ => by simp [sq]) c
  exact (wave_range ring_alive hc (μ := 1) fun i => by rw [ring_step, h2, Pi.zero_apply, zero_div, sub_zero, one_mul]).2.2 rfl i j

/-- **Light on the tables.** For a wave `c ≠ 0` these are one condition: the network's Wilson operator has nothing left on it at rest; the string has frequency zero on it; it is the same at every table; the
evolution of the string never changes it. -/
theorem light_on_tables {c : Fin N → ℝ} (hc : c ≠ 0) : List.TFAE [
    ∀ x, oneWilson (ring N) (fun y => wave (phase4 0) y • spread c) x = 0,
    act id c = 0,
    ∀ i j, c i = c j,
    ∀ s : ℝ, act (dampF s) c = c] := by
  have hu : spread c ≠ 0 := fun h => hc (funext fun i => by
    have h1 : ((c i : ℝ) : ℂ) = 0 := congrFun (congrFun h 0) i
    exact_mod_cast h1)
  tfae_have 1 ↔ 3 := by
    rw [only_light ring_alive 0 hu]
    constructor
    · rintro ⟨-, h⟩ i j
      have h1 : ((c i : ℝ) : ℂ) = c j := h 0 i j
      exact_mod_cast h1
    · exact fun h => ⟨Or.inl fun μ => by simp, fun s i j => by show ((c i : ℝ) : ℂ) = ((c j : ℝ) : ℂ); rw [h i j]⟩
  tfae_have 2 → 3 := fun h => same_of_still h
  tfae_have 3 → 4 := fun h s => by
    rw [quad_const_mode (dampF s) fun i => h i 0, dampF, mul_zero, neg_zero, Real.exp_zero]
    funext i; rw [one_mul]; exact h 0 i
  tfae_have 4 → 2 := fun h => by
    funext i
    have h1 := hasDerivAt_act_damp c i 0
    have h2 : (fun s => act (dampF s) c i) = fun _ => c i := funext fun s => by rw [h s]
    rw [h2, h 0] at h1
    have h3 := h1.unique (hasDerivAt_const (0 : ℝ) (c i))
    show act id c i = 0
    linarith
  tfae_finish

end ring

/-! ## 3. The circle of tables -/

/-- **The state behind `no_mass_gap` is light**: all the tables kicked alike by `p_v/(n + 1)`. -/
theorem cm_is_light (v n : ℕ) : ∀ x, oneWilson (ring (n + 1)) (fun y => wave (phase4 0) y • spread (cm v n)) x = 0 := by
  have hc : cm v n ≠ 0 := fun h => by
    have h1 : pv v / ((n : ℝ) + 1) = 0 := congrFun h 0
    have h2 : 0 < pv v / ((n : ℝ) + 1) := div_pos (pv_pos v) (by positivity)
    exact h2.ne' h1
  exact ((light_on_tables hc).out 0 2).2 fun _ _ => rfl

/-- **Every wave of the string has a frequency at each number of tables, and it tends to `0` as tables are added.** -/
theorem waves_close (k : ℕ) (hk : 1 ≤ k) : (∀ N, k < N → 0 < nu N k) ∧ Tendsto (fun N : ℕ => nu N k) atTop (𝓝 0) := by
  refine ⟨fun N hN => ?_, ?_⟩
  · have hN0 : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_le k).trans_lt hN
    exact lt_of_lt_of_le (by positivity) (nu_ge hk hN)
  · have h1 : Tendsto (fun N : ℕ => Real.pi * k / N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    have h2 := (Real.continuous_sin.tendsto 0).comp h1
    rw [Real.sin_zero] at h2
    simpa [nu] using h2.const_mul 2

/-- **Every solution of `ContinuumCore` goes massless on the grid**: the energy gap times the spacing `L/(n + 1)` tends to `0`, whatever the couplings and the insertions. -/
theorem grid_goes_massless {κ : Type*} (T : WaveSystem κ) {L : ℝ} (hL : 0 < L) {g : ℕ → ℝ} {A : ℕ → ℕ → Obs} (H : CoreAt T L g A) :
    Tendsto (fun n : ℕ => physGap T L g n * (L / ((n : ℝ) + 1))) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := H.gap_bounded T hL
  have h1 : Tendsto (fun n : ℕ => B * (L / ((n : ℝ) + 1))) atTop (𝓝 (B * 0)) :=
    (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).const_mul B
  rw [mul_zero] at h1
  refine squeeze_zero (fun n => ?_) (fun n => mul_le_mul_of_nonneg_right (hB n) (by positivity)) h1
  exact mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.2 (lamN_mono T (n + 1) (epsL_nonneg g n) (Nat.zero_le 1)))) (by positivity)

end RH.GravityLaw.FreeString
