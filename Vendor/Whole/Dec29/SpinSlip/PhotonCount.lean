import Mathlib.Probability.Distributions.Poisson.Basic
import Vendor.Whole.Dec29.SpinSlip.EmitReturn

/-!
# The photons a kicked electron gives off are counted by Poisson's law, so what it gives off is a probability

**Status: speculative and exploratory** as far as `α` goes (Tom, 2026-12-29, on all the `α` work). The theorems are proved mathematics; the size of `α` is put in.

Tom, 2026-12-29: "alpha relates to the probbabilt of an electron absorbing or emitting a photon"; "prove the poisson part so it's an actual probability".

**What the tree had**, used here by name: the mean number of photons a kick gives off for each e-fold of frequency, `given α η = (2α/π)(η coth η − 1)`, from the current of the kicked charge (`kick`, `kick_sideways`,
`given_eq`, `given_free`, `given_pos`). `EmitReturn.lean` named the Poisson law as missing. Mathlib has the Poisson measure (`poissonMeasure`). The ladder equation below has the form of the throat's
(`RH.JacobiThroat.hasDerivAt_F`), with the steps `√n` in place of the throat's.

**One mode of light**, an oscillator with the states `n = 0, 1, 2, …` photons, driven by a classical current `j(t)` (in the interaction picture; the mode's own frequency is in `j`):
`i ψ_n' = j √n ψ_{n−1} + j̄ √(n+1) ψ_{n+1}` (`step`).
* **`emit_absorb`**: from `n` photons it adds one with weight `n + 1` and takes one with weight `n`. With no light there it can only emit.
* `Driven j ψ`: a state that solves this, starts with no photons, and has total probability 1 at every time.
* **`glow_driven`**: there is one, for every continuous drive. **`driven_unique`**: there is only one. The steps grow like `√n`, so the operator is not bounded; the proof is Carleman's: `Σ 1/(n+1)` diverges.
* **`photon_law`**: so the chance of `n` photons at the time `t` is Poisson's, `e^{−m} mⁿ/n!`, with the mean `m = |∫₀ᵗ j|²`. `driven_to`: any mean can be reached.

**All the modes.** **`many_modes`**: for any finite number of modes, driven each on its own, the total number of photons is Poisson's with the sum of the means.

**The kick.** Cut the directions and a window of `L` e-folds of frequency into cells in any way (`cell`, `cells_sum`). **`kick_law`**: if each cell is a mode driven to the cell's mean number, the chance of `N`
photons in the window is `e^{−gL} (gL)^N/N!`, `g = given α η`, whatever the cutting.
* `chance α η L = 1 − e^{−gL}`: **`chance_is`**: the chance that the kick gives off light in the window. `chance_mem`: it is in `[0, 1)`. `chance_free`: no kick, no light. `chance_le`: at most the mean number.
* **`chance_first`**: for small `α` it is `α` times `(2/π)(η coth η − 1) L`. **`never_dark`**: as the window opens to all low frequencies it goes to `1`: a kicked electron always gives off light.

**What it teaches.** `α` is a chance in this sense: for one window and one kick the chance of giving off light is `α` times a number that the kick and the window fix, until it is no longer small; and then it is `1 − e^{−gL}`, which stays under 1
where the mean number does not.

**Triviality check.** That a driven oscillator is in a coherent state is Glauber's, and Bloch and Nordsieck's for the photons. The content here is `driven_unique`, for an unbounded ladder with a drive that changes in time, and that the chance does not
depend on how the light is cut into modes. **Put in**: that a mode's mean number is the classical energy it receives over the energy of one photon, that is, that the cell's drive has `|∫ j|² = cell`; the size of `α`.

What is not here: recoil (the photons take no momentum from the electron), so it holds for soft light only; light that is there before the kick, beyond `emit_absorb`; a value for `α`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinSlip

open Real Set Filter Topology MeasureTheory RH.RunningElectron Finset
open scoped ComplexConjugate NNReal

/-! ## One mode of light, driven -/

/-- What the drive `j` does to the amplitudes: `−i (j √n φ_{n−1} + j̄ √(n+1) φ_{n+1})`. -/
def step (φ : ℕ → ℂ) (j : ℂ) (n : ℕ) : ℂ :=
  -Complex.I * (j * ((√(n : ℝ) : ℝ) : ℂ) * φ (n - 1) + conj j * ((√((n : ℝ) + 1) : ℝ) : ℂ) * φ (n + 1))

/-- **From `n` photons the drive adds one with weight `n + 1` and takes one with weight `n`.** -/
theorem emit_absorb (j : ℂ) (n : ℕ) : ‖step (Pi.single n 1) j (n + 1)‖ ^ 2 = ‖j‖ ^ 2 * (n + 1) ∧
    (1 ≤ n → ‖step (Pi.single n 1) j (n - 1)‖ ^ 2 = ‖j‖ ^ 2 * n) := by
  constructor
  · have h : (Pi.single n 1 : ℕ → ℂ) (n + 1 + 1) = 0 := Pi.single_eq_of_ne (by omega) _
    rw [step, h, Nat.add_sub_cancel, Pi.single_eq_same]
    simp only [mul_one, mul_zero, add_zero, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, norm_of_nonneg (sqrt_nonneg _), mul_pow]
    rw [sq_sqrt (by positivity)]; push_cast; ring
  · intro hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h : (Pi.single (m + 1) 1 : ℕ → ℂ) (m - 1) = 0 := Pi.single_eq_of_ne (by omega) _
    rw [Nat.add_sub_cancel, step, h, Pi.single_eq_same]
    simp only [mul_one, mul_zero, zero_add, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, norm_of_nonneg (sqrt_nonneg _), mul_pow, RCLike.norm_conj]
    rw [sq_sqrt (by positivity)]; push_cast; ring

/-- **A mode of light driven from no photons**: it solves the equation, starts empty, and its chances add to 1. -/
structure Driven (j : ℝ → ℂ) (ψ : ℝ → ℕ → ℂ) : Prop where
  start : ψ 0 = Pi.single 0 1
  eq : ∀ t n, HasDerivAt (fun s => ψ s n) (step (ψ t) (j t) n) t
  total : ∀ t, HasSum (fun n => ‖ψ t n‖ ^ 2) 1

/-! ### There is only one -/

/-- What flows from the states up to `n` to those above. -/
def flow (d : ℕ → ℂ) (j : ℂ) (n : ℕ) : ℝ := 2 * √((n : ℝ) + 1) * (conj (d n) * conj j * d (n + 1)).im

theorem flow_zero (d : ℕ → ℂ) (j : ℂ) : 2 * (conj (d 0) * step d j 0).re = flow d j 0 := by
  simp [step, flow, Complex.mul_re, Complex.mul_im]; ring

theorem flow_succ (d : ℕ → ℂ) (j : ℂ) (n : ℕ) : 2 * (conj (d (n + 1)) * step d j (n + 1)).re = flow d j (n + 1) - flow d j n := by
  simp only [step, flow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem flow_sum (d : ℕ → ℂ) (j : ℂ) (N : ℕ) : ∑ n ∈ range (N + 1), 2 * (conj (d n) * step d j n).re = flow d j N := by
  induction N with
  | zero => simpa using flow_zero d j
  | succ N ih => rw [sum_range_succ, ih, flow_succ]; ring

theorem flow_le (d : ℕ → ℂ) (j : ℂ) (n : ℕ) : |flow d j n| / (n + 1) ≤ ‖j‖ * (‖d n‖ ^ 2 + ‖d (n + 1)‖ ^ 2) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : √((n : ℝ) + 1) ≤ n + 1 := by
    rw [sqrt_le_left hn.le]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have h2 : |(conj (d n) * conj j * d (n + 1)).im| ≤ ‖j‖ * (‖d n‖ * ‖d (n + 1)‖) := by
    refine (Complex.abs_im_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]; ring
  have h3 : 2 * (‖d n‖ * ‖d (n + 1)‖) ≤ ‖d n‖ ^ 2 + ‖d (n + 1)‖ ^ 2 := by nlinarith [sq_nonneg (‖d n‖ - ‖d (n + 1)‖)]
  rw [div_le_iff₀ hn, flow, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * √((n : ℝ) + 1))]
  calc 2 * √((n : ℝ) + 1) * |(conj (d n) * conj j * d (n + 1)).im| ≤ 2 * (n + 1) * (‖j‖ * (‖d n‖ * ‖d (n + 1)‖)) := by gcongr
    _ = ‖j‖ * (2 * (‖d n‖ * ‖d (n + 1)‖)) * (n + 1) := by ring
    _ ≤ _ := by gcongr

/-- **A driven mode has one state only.** Carleman's argument: what leaves the first `n` states has to pass every later step, and `Σ 1/(n + 1)` diverges. -/
theorem driven_unique {j : ℝ → ℂ} (hj : Continuous j) {ψ φ : ℝ → ℕ → ℂ} (h : Driven j ψ) (h' : Driven j φ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : ψ t n = φ t n := by
  let d : ℝ → ℕ → ℂ := fun s n => ψ s n - φ s n
  have hd : ∀ s n, HasDerivAt (fun s => d s n) (step (d s) (j s) n) s := fun s n => by
    refine ((h.eq s n).fun_sub (h'.eq s n)).congr_deriv ?_
    simp only [step, d]; ring
  have hD : ∀ s K, ∑ n ∈ range K, ‖d s n‖ ^ 2 ≤ 4 := fun s K => by
    have h1 := sum_le_hasSum (range K) (fun n _ => sq_nonneg _) (h.total s)
    have h2 := sum_le_hasSum (range K) (fun n _ => sq_nonneg _) (h'.total s)
    have h3 : ∀ n ∈ range K, ‖d s n‖ ^ 2 ≤ 2 * ‖ψ s n‖ ^ 2 + 2 * ‖φ s n‖ ^ 2 := fun n _ => by
      have := norm_sub_le (ψ s n) (φ s n)
      have h0 := norm_nonneg (ψ s n - φ s n)
      simp only [d]
      nlinarith [sq_nonneg (‖ψ s n‖ - ‖φ s n‖)]
    have h4 := sum_le_sum h3
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h4
    linarith
  let S : ℕ → ℝ → ℝ := fun N s => ∑ n ∈ range (N + 1), ‖d s n‖ ^ 2
  have hS : ∀ N s, HasDerivAt (S N) (flow (d s) (j s) N) s := fun N s => by
    rw [← flow_sum]
    refine HasDerivAt.fun_sum fun n _ => ?_
    refine (hd s n).norm_sq.congr_deriv ?_
    rw [Complex.inner, mul_comm (step _ _ _)]
  let G : ℕ → ℝ → ℝ := fun K s => ∑ N ∈ range K, S N s / (N + 1)
  have hG : ∀ K s, HasDerivAt (G K) (∑ N ∈ range K, flow (d s) (j s) N / (N + 1)) s := fun K s =>
    HasDerivAt.fun_sum fun N _ => (hS N s).div_const _
  obtain ⟨J, hJ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 t) hj.continuousOn
  have hJ0 : 0 ≤ J := (norm_nonneg _).trans (hJ 0 ⟨le_rfl, ht⟩)
  have hb : ∀ K, ∀ s ∈ Ico 0 t, ‖∑ N ∈ range K, flow (d s) (j s) N / (N + 1)‖ ≤ 8 * J := fun K s hs => by
    calc ‖∑ N ∈ range K, flow (d s) (j s) N / (N + 1)‖ ≤ ∑ N ∈ range K, ‖flow (d s) (j s) N / (N + 1)‖ := norm_sum_le _ _
      _ ≤ ∑ N ∈ range K, J * (‖d s N‖ ^ 2 + ‖d s (N + 1)‖ ^ 2) := sum_le_sum fun N _ => by
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
          exact (flow_le _ _ _).trans (mul_le_mul_of_nonneg_right (hJ s ⟨hs.1, hs.2.le⟩) (by positivity))
      _ = J * (∑ N ∈ range K, ‖d s N‖ ^ 2 + ∑ N ∈ range K, ‖d s (N + 1)‖ ^ 2) := by rw [← mul_sum, sum_add_distrib]
      _ ≤ J * (4 + 4) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (hD s K) ?_) hJ0
          have := hD s (K + 1)
          rw [sum_range_succ'] at this
          linarith [sq_nonneg ‖d s 0‖]
      _ = 8 * J := by ring
  have hd0 : ∀ n, d 0 n = 0 := fun n => by simp only [d, h.start, h'.start, sub_self]
  have hup : ∀ K, G K t ≤ 8 * J * t := fun K => by
    have h1 := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t) (fun s _ => (hG K s).hasDerivWithinAt) (hb K) t ⟨ht, le_rfl⟩
    have h2 : G K 0 = 0 := by simp [G, S, hd0]
    rw [h2, sub_zero, sub_zero] at h1
    exact (le_abs_self _).trans h1
  have hlow : ∀ M, ‖d t n‖ ^ 2 / (n + 1) * ∑ i ∈ range M, 1 / ((i : ℝ) + 1) ≤ G (n + M) t := fun M => by
    have h0 : ∀ N, 0 ≤ S N t := fun N => sum_nonneg fun _ _ => sq_nonneg _
    have h1 : ∑ i ∈ range M, S (n + i) t / (((n + i : ℕ) : ℝ) + 1) ≤ G (n + M) t := by
      simp only [G]; rw [sum_range_add]
      exact le_add_of_nonneg_left (sum_nonneg fun N _ => div_nonneg (h0 N) (by positivity))
    refine le_trans ?_ h1
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h2 : ‖d t n‖ ^ 2 ≤ S (n + i) t :=
      single_le_sum (f := fun k => ‖d t k‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_range.2 (by omega))
    rw [div_mul_div_comm, mul_one]
    refine div_le_div₀ (h0 _) h2 (by positivity) ?_
    push_cast; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg i : (0 : ℝ) ≤ i), mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  by_contra hne
  have hpos : 0 < ‖d t n‖ ^ 2 / (n + 1) := by
    have : d t n ≠ 0 := sub_ne_zero.2 hne
    positivity
  have hT := (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hpos).eventually_gt_atTop (8 * J * t)
  obtain ⟨M, hM⟩ := hT.exists
  linarith [hlow M, hup (n + M)]

/-! ### And this is it -/

/-- How far the drive has carried the mode: `−i ∫₀ᵗ j`. -/
def reach (j : ℝ → ℂ) (t : ℝ) : ℂ := -Complex.I * ∫ s in (0 : ℝ)..t, j s

/-- The phase it gathers on the way. -/
def phase (j : ℝ → ℂ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, (conj (reach j s) * (-Complex.I * j s)).im

/-- **The driven state**: Glauber's coherent state. -/
def glow (j : ℝ → ℂ) (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (Complex.I * phase j t - ((‖reach j t‖ ^ 2 / 2 : ℝ) : ℂ)) * (reach j t ^ n / ((√(n.factorial : ℝ) : ℝ) : ℂ))

theorem reach_deriv {j : ℝ → ℂ} (hj : Continuous j) (t : ℝ) : HasDerivAt (reach j) (-Complex.I * j t) t :=
  (hj.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul _

theorem phase_deriv {j : ℝ → ℂ} (hj : Continuous j) (t : ℝ) : HasDerivAt (phase j) (conj (reach j t) * (-Complex.I * j t)).im t := by
  have hr : Continuous (reach j) := continuous_iff_continuousAt.2 fun s => (reach_deriv hj s).continuousAt
  have hc : Continuous fun s => (conj (reach j s) * (-Complex.I * j s)).im :=
    Complex.continuous_im.comp ((Complex.continuous_conj.comp hr).mul (continuous_const.mul hj))
  exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem root_succ (n : ℕ) : √((n + 1).factorial : ℝ) = √((n : ℝ) + 1) * √(n.factorial : ℝ) := by
  rw [Nat.factorial_succ, Nat.cast_mul, sqrt_mul (by positivity)]; push_cast; rfl

theorem glow_norm (j : ℝ → ℂ) (t : ℝ) (n : ℕ) : ‖glow j t n‖ ^ 2 = exp (-‖reach j t‖ ^ 2) * (‖reach j t‖ ^ 2) ^ n / n.factorial := by
  rw [glow, norm_mul, Complex.norm_exp, norm_div, norm_pow, Complex.norm_real, norm_of_nonneg (sqrt_nonneg _), mul_pow, div_pow, sq_sqrt (by positivity), ← exp_nat_mul]
  have e : (Complex.I * (phase j t : ℂ) - ((‖reach j t‖ ^ 2 / 2 : ℝ) : ℂ)).re = -(‖reach j t‖ ^ 2 / 2) := by
    rw [Complex.sub_re, Complex.I_mul_re, Complex.ofReal_im, Complex.ofReal_re]; ring
  rw [e, show ((2 : ℕ) : ℝ) * -(‖reach j t‖ ^ 2 / 2) = -‖reach j t‖ ^ 2 by push_cast; ring]
  ring

/-- **The coherent state is the driven state.** -/
theorem glow_driven {j : ℝ → ℂ} (hj : Continuous j) : Driven j (glow j) where
  start := by
    have h0 : reach j 0 = 0 := by simp [reach]
    have h1 : phase j 0 = 0 := by simp [phase]
    funext n
    rcases n with _ | n
    · simp [glow, h0, h1]
    · simp [glow, h0]
  eq t n := by
    have hz := reach_deriv hj t
    have hθ := phase_deriv hj t
    set z := reach j t with hz0
    have hN : HasDerivAt (fun s => ((‖reach j s‖ ^ 2 / 2 : ℝ) : ℂ)) (((conj z * (-Complex.I * j t)).re : ℝ) : ℂ) t := by
      have h := (hz.norm_sq.div_const 2).ofReal_comp
      refine h.congr_deriv ?_
      rw [Complex.inner, ← hz0]; congr 1; ring
    have hE : HasDerivAt (fun s => Complex.exp (Complex.I * phase j s - ((‖reach j s‖ ^ 2 / 2 : ℝ) : ℂ)))
        (Complex.exp (Complex.I * phase j t - ((‖z‖ ^ 2 / 2 : ℝ) : ℂ)) * (-Complex.I * conj (j t) * z)) t := by
      refine ((hθ.ofReal_comp.const_mul Complex.I).fun_sub hN).cexp.congr_deriv ?_
      congr 1
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
    have hP := (hz.fun_pow n).div_const ((√(n.factorial : ℝ) : ℝ) : ℂ)
    refine (hE.mul hP).congr_deriv ?_
    have hs : ∀ m : ℕ, ((√(m.factorial : ℝ) : ℝ) : ℂ) ≠ 0 := fun m => by
      have : 0 < √(m.factorial : ℝ) := sqrt_pos.2 (by exact_mod_cast m.factorial_pos)
      exact_mod_cast this.ne'
    have hr : ∀ m : ℕ, ((√((m : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := fun m => by
      have : 0 < √((m : ℝ) + 1) := sqrt_pos.2 (by positivity)
      exact_mod_cast this.ne'
    have hq : ∀ m : ℕ, ((√((m : ℝ) + 1) : ℝ) : ℂ) ^ 2 = (m : ℂ) + 1 := fun m => by
      rw [← Complex.ofReal_pow, sq_sqrt (by positivity)]; push_cast; rfl
    have hup : ((√((n : ℝ) + 1) : ℝ) : ℂ) * (z ^ (n + 1) / ((√((n + 1).factorial : ℝ) : ℝ) : ℂ)) = z * (z ^ n / ((√(n.factorial : ℝ) : ℝ) : ℂ)) := by
      rw [root_succ, Complex.ofReal_mul]
      have h1 := hs n; have h2 := hr n
      field_simp
      ring
    rw [step]
    simp only [glow, ← hz0]
    rcases n with _ | m
    · have h1 := hup
      simp only [Nat.cast_zero, zero_add, pow_one, sqrt_zero, Complex.ofReal_zero, mul_zero, zero_mul, pow_zero, Nat.factorial_zero, Nat.cast_one, sqrt_one, Complex.ofReal_one, div_one, mul_one, add_zero, zero_div] at h1 ⊢
      linear_combination Complex.I * conj (j t) * Complex.exp (Complex.I * phase j t - ((‖z‖ ^ 2 / 2 : ℝ) : ℂ)) * h1
    · have hdn : ((m + 1 : ℕ) : ℂ) * z ^ (m + 1 - 1) / ((√((m + 1).factorial : ℝ) : ℝ) : ℂ) = ((√(((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * (z ^ m / ((√(m.factorial : ℝ) : ℝ) : ℂ)) := by
        rw [root_succ, Complex.ofReal_mul, Nat.add_sub_cancel]
        have h1 := hs m; have h2 := hr m; have h3 := hq m
        push_cast
        rw [div_eq_iff (mul_ne_zero h2 h1)]
        field_simp
        linear_combination -(z ^ m) * h3
      simp only [Nat.add_sub_cancel] at hdn ⊢
      linear_combination Complex.I * conj (j t) * Complex.exp (Complex.I * phase j t - ((‖z‖ ^ 2 / 2 : ℝ) : ℂ)) * hup +
        Complex.exp (Complex.I * phase j t - ((‖z‖ ^ 2 / 2 : ℝ) : ℂ)) * (-Complex.I * j t) * hdn
  total t := by
    have h := ProbabilityTheory.hasSum_one_poissonMeasure ⟨‖reach j t‖ ^ 2, sq_nonneg _⟩
    refine h.congr_fun fun n => ?_
    rw [glow_norm]; rfl

theorem reach_norm (j : ℝ → ℂ) (t : ℝ) : ‖reach j t‖ = ‖∫ s in (0 : ℝ)..t, j s‖ := by rw [reach, norm_mul, norm_neg, Complex.norm_I, one_mul]

/-- **The photons of a driven mode are counted by Poisson's law**, with the mean `|∫₀ᵗ j|²`. -/
theorem photon_law {j : ℝ → ℂ} (hj : Continuous j) {ψ : ℝ → ℕ → ℂ} (h : Driven j ψ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ‖ψ t n‖ ^ 2 = exp (-‖∫ s in (0 : ℝ)..t, j s‖ ^ 2) * (‖∫ s in (0 : ℝ)..t, j s‖ ^ 2) ^ n / n.factorial := by
  rw [driven_unique hj h (glow_driven hj) ht n, glow_norm, reach_norm]

/-- Any mean number can be reached, so the laws below are not empty. -/
theorem driven_to {m : ℝ} (hm : 0 ≤ m) : ∃ (j : ℝ → ℂ) (ψ : ℝ → ℕ → ℂ), Continuous j ∧ Driven j ψ ∧ ‖∫ s in (0 : ℝ)..1, j s‖ ^ 2 = m := by
  refine ⟨fun _ => ((√m : ℝ) : ℂ), _, continuous_const, glow_driven continuous_const, ?_⟩
  rw [intervalIntegral.integral_const, sub_zero, one_smul, Complex.norm_real, norm_of_nonneg (sqrt_nonneg _), sq_sqrt hm]

/-! ## All the modes -/

/-- Poisson's chances for several modes add to Poisson's chances for the total. -/
theorem counts_add {ι : Type*} [DecidableEq ι] (s : Finset ι) (m : ι → ℝ) (N : ℕ) :
    ∑ n ∈ piAntidiag s N, ∏ k ∈ s, exp (-m k) * m k ^ n k / (n k).factorial = exp (-∑ k ∈ s, m k) * (∑ k ∈ s, m k) ^ N / N.factorial := by
  rw [sum_pow_eq_sum_piAntidiag, mul_sum, sum_div]
  refine sum_congr rfl fun n hn => ?_
  have hs : ∑ k ∈ s, n k = N := (mem_piAntidiag.1 hn).1
  have h := Nat.multinomial_spec s n
  rw [hs] at h
  have h1 : (N.factorial : ℝ) = (∏ k ∈ s, ((n k).factorial : ℝ)) * Nat.multinomial s n := by rw [← h]; push_cast; rfl
  have h2 : (∏ k ∈ s, ((n k).factorial : ℝ)) ≠ 0 := prod_ne_zero_iff.2 fun k _ => by positivity
  have h3 : (N.factorial : ℝ) ≠ 0 := by positivity
  rw [prod_div_distrib, prod_mul_distrib, ← exp_sum, sum_neg_distrib, div_eq_div_iff h2 h3, h1]
  ring

/-- **The total number of photons in any finite number of driven modes is Poisson's**, with the sum of the means. -/
theorem many_modes {ι : Type*} [Fintype ι] [DecidableEq ι] {j : ι → ℝ → ℂ} (hj : ∀ k, Continuous (j k)) {ψ : ι → ℝ → ℕ → ℂ} (h : ∀ k, Driven (j k) (ψ k)) {t : ℝ} (ht : 0 ≤ t) (N : ℕ) :
    ∑ n ∈ piAntidiag univ N, ‖∏ k, ψ k t (n k)‖ ^ 2 =
      exp (-∑ k, ‖∫ s in (0 : ℝ)..t, j k s‖ ^ 2) * (∑ k, ‖∫ s in (0 : ℝ)..t, j k s‖ ^ 2) ^ N / N.factorial := by
  rw [← counts_add]
  refine sum_congr rfl fun n _ => ?_
  rw [norm_prod, ← Finset.prod_pow]
  exact prod_congr rfl fun k _ => photon_law (hj k) (h k) ht (n k)

/-! ## The kick -/

/-- The mean number of photons in a cell: the directions with cosines from `c` to `c'`, and `ℓ` e-folds of frequency. -/
def cell (α η c c' ℓ : ℝ) : ℝ := α / (2 * π) * ℓ * ∫ x in c..c', kick η x

theorem kick_cont (η : ℝ) : ContinuousOn (kick η) (Icc (-1) 1) := by
  have hc : ContinuousOn (fun c => ahead η c) (Icc (-1) 1) := by unfold ahead; fun_prop
  have hn : ∀ c ∈ Icc (-1 : ℝ) 1, ahead η c ≠ 0 := fun c hc => (ahead_pos η hc.1 hc.2).ne'
  unfold kick
  exact ((continuousOn_const.div hc hn).pow 2).sub (((continuousOn_const.div hc hn).sub continuousOn_const).pow 2)

/-- **However the directions and the window are cut, the cells' means add to `given α η · L`.** -/
theorem cells_sum (α η : ℝ) {A B : ℕ} (a : ℕ → ℝ) (ha : ∀ i ≤ A, a i ∈ Icc (-1 : ℝ) 1) (h0 : a 0 = -1) (h1 : a A = 1) (ℓ : Fin B → ℝ) :
    ∑ k : Fin A × Fin B, cell α η (a k.1) (a (k.1 + 1)) (ℓ k.2) = given α η * ∑ q, ℓ q := by
  have hi : ∀ i < A, IntervalIntegrable (kick η) volume (a i) (a (i + 1)) := fun i hi =>
    ((kick_cont η).mono (uIcc_subset_Icc (ha i hi.le) (ha (i + 1) hi))).intervalIntegrable
  have h := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [h0, h1, ← Fin.sum_univ_eq_sum_range (fun i => ∫ x in a i..a (i + 1), kick η x) A] at h
  rw [Fintype.sum_prod_type, given, ← h]
  simp only [cell, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun q _ => sum_congr rfl fun i _ => by ring

/-- **The kick's photons.** Cut the directions and a window of `Σ ℓ` e-folds of frequency into cells in any way, and drive each cell's mode from no light to the cell's mean number. The chance of `N` photons in all is Poisson's with the mean
`given α η · Σ ℓ`: the cutting drops out. -/
theorem kick_law (α η : ℝ) {A B : ℕ} (a : ℕ → ℝ) (ha : ∀ i ≤ A, a i ∈ Icc (-1 : ℝ) 1) (h0 : a 0 = -1) (h1 : a A = 1) (ℓ : Fin B → ℝ) {j : Fin A × Fin B → ℝ → ℂ} (hj : ∀ k, Continuous (j k))
    {ψ : Fin A × Fin B → ℝ → ℕ → ℂ} (h : ∀ k, Driven (j k) (ψ k)) {t : ℝ} (ht : 0 ≤ t)
    (hm : ∀ k, ‖∫ s in (0 : ℝ)..t, j k s‖ ^ 2 = cell α η (a k.1) (a (k.1 + 1)) (ℓ k.2)) (N : ℕ) :
    ∑ n ∈ piAntidiag univ N, ‖∏ k, ψ k t (n k)‖ ^ 2 = exp (-(given α η * ∑ q, ℓ q)) * (given α η * ∑ q, ℓ q) ^ N / N.factorial := by
  rw [many_modes hj h ht N, sum_congr rfl fun k _ => hm k, cells_sum α η a ha h0 h1 ℓ]

/-- **The chance that a kick `η` gives off light in a window of `L` e-folds of frequency.** -/
def chance (α η L : ℝ) : ℝ := 1 - exp (-(given α η * L))

/-- It is one less the chance of no photon, that is, the chance of one or more. -/
theorem chance_is (α η : ℝ) {A B : ℕ} (a : ℕ → ℝ) (ha : ∀ i ≤ A, a i ∈ Icc (-1 : ℝ) 1) (h0 : a 0 = -1) (h1 : a A = 1) (ℓ : Fin B → ℝ) {j : Fin A × Fin B → ℝ → ℂ} (hj : ∀ k, Continuous (j k))
    {ψ : Fin A × Fin B → ℝ → ℕ → ℂ} (h : ∀ k, Driven (j k) (ψ k)) {t : ℝ} (ht : 0 ≤ t)
    (hm : ∀ k, ‖∫ s in (0 : ℝ)..t, j k s‖ ^ 2 = cell α η (a k.1) (a (k.1 + 1)) (ℓ k.2)) :
    chance α η (∑ q, ℓ q) = 1 - ‖∏ k, ψ k t 0‖ ^ 2 ∧
      HasSum (fun N => ∑ n ∈ piAntidiag univ (N + 1), ‖∏ k, ψ k t (n k)‖ ^ 2) (chance α η (∑ q, ℓ q)) := by
  have hL := kick_law α η a ha h0 h1 ℓ hj h ht hm
  have hp : 0 ≤ given α η * ∑ q, ℓ q := by
    rw [← cells_sum α η a ha h0 h1 ℓ]; exact sum_nonneg fun k _ => by rw [← hm k]; positivity
  constructor
  · have h2 := hL 0
    rw [piAntidiag_zero, sum_singleton, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at h2
    rw [chance, ← h2]; rfl
  · have h2 := ProbabilityTheory.hasSum_one_poissonMeasure ⟨given α η * ∑ q, ℓ q, hp⟩
    have h3 := (hasSum_nat_add_iff' 1).2 h2
    rw [sum_range_one, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at h3
    simp only [hL]; exact h3

/-- **It is a probability.** -/
theorem chance_mem {α η L : ℝ} (hα : 0 < α) (hη : 0 < η) (hL : 0 ≤ L) : 0 ≤ chance α η L ∧ chance α η L < 1 := by
  have h := mul_nonneg (given_pos hα hη).le hL
  have h1 : exp (-(given α η * L)) ≤ 1 := exp_le_one_iff.2 (by linarith)
  exact ⟨by rw [chance]; linarith, by rw [chance]; linarith [exp_pos (-(given α η * L))]⟩

/-- No kick, no light. -/
theorem chance_free (α L : ℝ) : chance α 0 L = 0 := by simp [chance, given_free]

/-- It is never more than the mean number. -/
theorem chance_le (α η L : ℝ) : chance α η L ≤ given α η * L := by rw [chance]; linarith [add_one_le_exp (-(given α η * L))]

/-- **For small `α` the chance is `α` times a number that the kick and the window fix**, `(2/π)(η coth η − 1) L`. -/
theorem chance_first {η : ℝ} (hη : 0 < η) (L : ℝ) : Tendsto (fun α => chance α η L / α) (𝓝[≠] 0) (𝓝 (2 / π * bend η * L)) := by
  have hd : HasDerivAt (fun α => chance α η L) (2 / π * bend η * L) 0 := by
    have h1 : HasDerivAt (fun α : ℝ => -(2 * α / π * bend η * L)) (-(2 / π * bend η * L)) 0 := by
      refine ((hasDerivAt_id' (0 : ℝ)).const_mul (-(2 / π * bend η * L))).congr_deriv (by ring) |>.congr_of_eventuallyEq (Eventually.of_forall fun α => by simp only []; ring)
    have h2 := h1.exp.const_sub 1
    refine (h2.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun α => ?_)
    simp only [chance, given_eq α hη]
  refine (hasDerivAt_iff_tendsto_slope.1 hd).congr fun α => ?_
  have h0 : chance 0 η L = 0 := by simp [chance, given]
  rw [slope_def_field, h0, sub_zero, sub_zero]

/-- **A kicked electron always gives off light**: as the window opens to all the low frequencies the chance goes to 1. -/
theorem never_dark {α η : ℝ} (hα : 0 < α) (hη : 0 < η) : Tendsto (chance α η) atTop (𝓝 1) := by
  have h := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (given_pos hα hη))).const_sub 1
  rw [sub_zero] at h
  exact h

end RH.SpinSlip

end
