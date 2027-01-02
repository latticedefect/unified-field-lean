import Vendor.Whole.Jan02.AlphaEmission.Mode
import Vendor.Whole.Jan02.AlphaEmission.Box
import Vendor.Whole.Jan01.OneLagrangian.Between

/-!
# The derived `α` is the chance that a kicked electron gives off a photon

Tom, 2027-01-02: "what does this tell us about alpha and alpha is similar squred probability of electron emitting or capturing a photon"; "Write that join".

**In plain words.** The tree had two `α`s that no theorem joined. One comes out of the cell of light: one strength at which its open waves hold one unit, `1/α = 137.0359991494009…`, and with it the action of the 24 ways gives Maxwell's equation with `4πα` (`RH.OneLagrangian.light_between`). The other was put in by hand as the size of the light that a kicked electron gives off (`RH.SpinSlip.given`). Here they are one.

* **`one_photon`**: in one wave of light, the chance for each unit of time squared to add a photon to `n`, or to take one away, is `α · (2πJ²/ω)` times `n + 1`, or times `n`. So `√α` is the amplitude for one photon and `α` its square, for giving off and for taking in alike.
* **`emission`**. A charge at rest is kicked to the rapidity `η` and then slowly let go of by light, at the rate `δ`. Take every standing wave of light in a box of side `2πn` with its frequency between `a` and `b`, in both directions across; push each by the charge as Maxwell's equation with `4πα` has it (`mode_maxwell`, `wave_photons`); and start with no light. Count the photons after a long time, then let `δ` go to nothing, then let the box grow. The chance of `N` photons tends to Poisson's, with the mean `given α η · log (b/a)`, `given α η = (2α/π)(η coth η − 1)`.
* **`alpha_emission`**: with the `α` of the cell. The strength is the only one at which the cell holds one unit, it gives Maxwell's equation, and it is the chance of giving off light.
* **`alpha_read`**: read the other way: count the photons and `α` is what comes out.

**What it teaches.** `PhotonCount.lean` had put in two things: the size of `α`, and that a wave's mean number of photons is the energy it takes over its frequency. Both are now theorems (`energy_taken` for the second). And `kick_law` held for any cutting of the sky and the frequencies into cells with the right means; here the cells are the waves of light and the means are not put in.

**What is put in.** (1) That each wave of light is quantised as an oscillator. (2) That light in the box is the sum of its standing waves `ε (cos k·x + sin k·x)/√V`, each of square one over the box; neither is proved here. (3) Real time, by signs. (4) The slow letting go `e^{−δt}`: with it, the field that the charge carries along with it is not counted as light given off. (5) No recoil, so soft light only. (6) In `α` itself, what `light_between` puts in: that the open waves of a cell hold one unit, the network at 167, and the rule for `δ`.

**Triviality check.** The formula `(2α/π)(η coth η − 1)` is Bloch and Nordsieck's and is in the books. New is that the whole way from the cell's equation to this chance is in one theorem, with the waves of a box summed in the limit.
-/

set_option autoImplicit false

noncomputable section

namespace RH.AlphaEmission

open Real Filter Topology MeasureTheory Set WithLp RH.GravityLaw RH.OneLagrangian RH.ThesisDirac
open RH.SpinSlip (Driven step given chance)
open RH.RunningElectron (bend)
open RH.CuspDressing (deltaRule)

/-! ## 1. One photon -/

/-- **`α` is the chance for one photon, `√α` its amplitude**: in a wave of frequency `ω` that holds `n` photons, a charge that pushes it by `J` adds one with the weight `α (2πJ²/ω)(n + 1)` and takes one with the weight `α (2πJ²/ω) n`. -/
theorem one_photon {α ω : ℝ} (hα : 0 ≤ α) (hω : 0 < ω) (J : ℝ → ℝ) (t : ℝ) (n : ℕ) :
    ‖step (Pi.single n 1) (drive α ω J t) (n + 1)‖ ^ 2 = α * (2 * π * J t ^ 2 / ω) * (n + 1) ∧
      (1 ≤ n → ‖step (Pi.single n 1) (drive α ω J t) (n - 1)‖ ^ 2 = α * (2 * π * J t ^ 2 / ω) * n) := by
  have h : ‖drive α ω J t‖ ^ 2 = α * (2 * π * J t ^ 2 / ω) := by
    have := pi_pos
    rw [drive, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_eq_abs, sq_abs, mul_pow, sq_sqrt (by positivity)]; ring
  rw [← h]; exact RH.SpinSlip.emit_absorb _ n

/-! ## 2. The kicked charge pushes a wave -/

/-- The charge: at rest at the origin, and from the time `0` on its way along the third axis with the speed `tanh η`. -/
def charge (η t : ℝ) : Coord 4 := ![t, 0, 0, tanh η * t]

/-- Its speed. -/
def speed (η : ℝ) : Coord 4 := ![1, 0, 0, tanh η]

theorem charge_moves (η t : ℝ) : HasDerivAt (charge η) (speed η) t := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · exact hasDerivAt_id' t
  · exact hasDerivAt_const t 0
  · exact hasDerivAt_const t 0
  · simpa [charge, speed] using (hasDerivAt_id' t).const_mul (tanh η)

/-- **The part of its current along a wave** of a box of side `2πn`: its speed along the wave where the charge is, with light letting go of it at the rate `δ`. -/
def push (η δ : ℝ) (n : ℕ) (k ε : Fin 3 → ℝ) (t : ℝ) : ℝ := exp (-(δ * t)) * (∑ μ, speed η μ * (lift ε μ * cas (along k (charge η t))) / √((2 * π * n) ^ 3))

theorem push_eq (η δ : ℝ) (n : ℕ) (k ε : Fin 3 → ℝ) (t : ℝ) : push η δ n k ε t = exp (-(δ * t)) * (tanh η * ε 2 / √((2 * π * n) ^ 3) * cas (tanh η * k 2 * t)) := by
  have h : along k (charge η t) = tanh η * k 2 * t := by simp [along, charge, Fin.sum_univ_three, Fin.succ]; ring
  rw [push, h, Fin.sum_univ_succ, Fin.sum_univ_three]
  simp only [lift, Fin.cons_zero, Fin.cons_succ, show speed η (Fin.succ 0) = 0 from rfl, show speed η (Fin.succ 1) = 0 from rfl, show speed η (Fin.succ 2) = tanh η from rfl]
  ring

theorem push_cont (η δ : ℝ) (n : ℕ) (k ε : Fin 3 → ℝ) : Continuous (push η δ n k ε) := by
  rw [show push η δ n k ε = _ from funext (push_eq η δ n k ε)]; unfold cas; fun_prop

/-- **One wave, from Maxwell's equation to the count**: if the standing wave starts at rest and obeys Maxwell's equation with `4πα` and the charge's current along it, its photons are counted by Poisson's law, with the energy it has taken over its frequency for the mean. -/
theorem wave_photons {α : ℝ} (hα : 0 < α) (η δ : ℝ) (n : ℕ) {k ε : Fin 3 → ℝ} (hk : 0 < freq k) (hs : ∑ j, k j * ε j = 0) (hε : ε ≠ 0) {a p f : ℝ → ℝ} (ha : ∀ t, HasDerivAt a (p t) t) (hp : ∀ t, HasDerivAt p (f t) t)
    (a0 : a 0 = 0) (p0 : p 0 = 0)
    (hM : ∀ x μ, ∑ ν, RH.ThesisCh12.Maxwell.e ν * coordPartial ν (field (standing k ε a) ν μ) x = -(4 * π * α) * (push η δ n k ε (x 0) * (lift ε μ * cas (along k x))))
    {ψ : ℝ → ℕ → ℂ} (h : Driven (drive α (freq k) (push η δ n k ε)) ψ) {T : ℝ} (hT : 0 ≤ T) (N : ℕ) :
    ‖ψ T N‖ ^ 2 = exp (-(has α (freq k) (a T) (p T) / freq k)) * (has α (freq k) (a T) (p T) / freq k) ^ N / N.factorial := by
  have o := (mode_maxwell ha hp hs hε α _).1 hM
  refine photons_of_wave hα hk (push_cont η δ n k ε) ha (fun t => (hp t).congr_deriv ?_) a0 p0 h hT N
  rw [freq_sq]; linarith [o t]

/-- What the drive adds up to, if light lets go at the rate `δ`. -/
def sum_up (A ω κ δ : ℝ) : ℂ := A / 2 * ((1 - Complex.I) / (δ - Complex.I * (ω + κ)) + (1 + Complex.I) / (δ - Complex.I * (ω - κ)))

theorem away {δ : ℝ} (hδ : 0 < δ) (Ω : ℝ) : (δ : ℂ) - Complex.I * Ω ≠ 0 := fun h => hδ.ne' (by simpa using congrArg Complex.re h)

theorem exp_out {δ : ℝ} (hδ : 0 < δ) (Ω : ℝ) : Tendsto (fun T : ℝ => ∫ s in (0 : ℝ)..T, Complex.exp (-((δ : ℂ) - Complex.I * Ω) * s)) atTop (𝓝 (1 / ((δ : ℂ) - Complex.I * Ω))) := by
  have hc := neg_ne_zero.2 (away hδ Ω)
  have h0 : Tendsto (fun T : ℝ => Complex.exp (-((δ : ℂ) - Complex.I * Ω) * T)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun T : ℝ => exp (-(δ * T))) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)
    refine h1.congr fun T => ?_
    rw [Complex.norm_exp]; congr 1; simp
  simp only [integral_exp_mul_complex hc]
  have h2 := (h0.sub_const 1).div_const (-((δ : ℂ) - Complex.I * Ω))
  refine (h2.congr fun T => by simp).trans_eq ?_
  rw [zero_sub, neg_div_neg_eq]

/-- **In the long run** the drive of a wave adds up to `sum_up`. -/
theorem long_run (α ω κ g : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun T : ℝ => ∫ s in (0 : ℝ)..T, drive α ω (fun t => exp (-(δ * t)) * (g * cas (κ * t))) s) atTop (𝓝 (sum_up (√(2 * π * α / ω) * g) ω κ δ)) := by
  have e : ∀ s : ℝ, drive α ω (fun t => exp (-(δ * t)) * (g * cas (κ * t))) s =
      ((√(2 * π * α / ω) * g : ℝ) : ℂ) / 2 * ((1 - Complex.I) * Complex.exp (-((δ : ℂ) - Complex.I * (ω + κ : ℝ)) * s) + (1 + Complex.I) * Complex.exp (-((δ : ℂ) - Complex.I * (ω - κ : ℝ)) * s)) := fun s => by
    have h1 : Complex.exp (-((δ : ℂ) - Complex.I * (ω + κ : ℝ)) * s) = Complex.exp (-(δ * s)) * Complex.exp (Complex.I * (ω * s)) * Complex.exp (κ * s * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (-((δ : ℂ) - Complex.I * (ω - κ : ℝ)) * s) = Complex.exp (-(δ * s)) * Complex.exp (Complex.I * (ω * s)) * Complex.exp (-(κ * s) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, h2, drive, cas]; push_cast
    rw [Complex.cos, Complex.sin]; ring
  simp only [e]
  have i : ∀ (Ω T : ℝ), IntervalIntegrable (fun s : ℝ => Complex.exp (-((δ : ℂ) - Complex.I * Ω) * s)) volume 0 T := fun Ω T => (by fun_prop : Continuous _).intervalIntegrable _ _
  have h := (((exp_out hδ (ω + κ)).const_mul (1 - Complex.I)).add ((exp_out hδ (ω - κ)).const_mul (1 + Complex.I))).const_mul (((√(2 * π * α / ω) * g : ℝ) : ℂ) / 2)
  refine (h.congr fun T => ?_).trans_eq ?_
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add ((i _ T).const_mul _) ((i _ T).const_mul _), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  · rw [sum_up]; push_cast; ring_nf

/-- **Let go of ever more slowly**: the mean number of photons of the wave. -/
theorem slow {A ω κ : ℝ} (h : |κ| < ω) : Tendsto (fun δ : ℝ => ‖sum_up A ω κ δ‖ ^ 2) (𝓝[>] 0) (𝓝 (A ^ 2 / 2 * (1 / (ω - κ) ^ 2 + 1 / (ω + κ) ^ 2))) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have p : ω + κ ≠ 0 := by linarith
  have m : ω - κ ≠ 0 := by linarith
  have p' : (ω : ℂ) + κ ≠ 0 := by exact_mod_cast p
  have m' : (ω : ℂ) - κ ≠ 0 := by exact_mod_cast m
  have c : ContinuousAt (fun δ : ℝ => ‖sum_up A ω κ δ‖ ^ 2) 0 := by
    unfold sum_up
    refine ContinuousAt.pow (ContinuousAt.norm (continuousAt_const.mul ((continuousAt_const.div (by fun_prop) ?_).add (continuousAt_const.div (by fun_prop) ?_)))) 2
    · simpa using p'
    · simpa using m'
  refine (c.tendsto.mono_left nhdsWithin_le_nhds).trans_eq ?_
  congr 1
  have e : sum_up A ω κ 0 = ⟨A / 2 * (1 / (ω + κ) - 1 / (ω - κ)), A / 2 * (1 / (ω + κ) + 1 / (ω - κ))⟩ := by
    have : sum_up A ω κ 0 = A / 2 * ((1 / (ω + κ) - 1 / (ω - κ)) + (1 / (ω + κ) + 1 / (ω - κ)) * Complex.I) := by
      rw [sum_up]; push_cast
      have i := Complex.I_ne_zero
      rw [zero_sub, zero_sub]
      field_simp
      linear_combination (-(A : ℂ) * (2 * ω)) * Complex.I_sq
    rw [this]; apply Complex.ext <;> simp [← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_inv]
  rw [e, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
  field_simp; ring

/-! ## 3. Both directions across -/

/-- **Two directions across `k`**, of length one and at a right angle. -/
structure Across (k : Fin 3 → ℝ) (ε : Fin 2 → Fin 3 → ℝ) : Prop where
  side : ∀ s, ∑ j, k j * ε s j = 0
  unit : ∀ s t, ∑ j, ε s j * ε t j = if s = t then 1 else 0

/-- What both directions see of the axis. -/
theorem across_axis {k : Fin 3 → ℝ} {ε : Fin 2 → Fin 3 → ℝ} (h : Across k ε) (hk : 0 < freq k) : ∑ s, ε s 2 ^ 2 = 1 - (k 2 / freq k) ^ 2 := by
  have q := freq_sq k
  have w := hk.ne'
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![fun j => k j / freq k, ε 0, ε 1]
  have s0 := h.side 0; have s1 := h.side 1
  have u00 := h.unit 0 0; have u01 := h.unit 0 1; have u11 := h.unit 1 1
  simp only [Fin.sum_univ_three, if_true, Fin.isValue, zero_ne_one, if_false] at s0 s1 u00 u01 u11 q
  have hM : M * M.transpose = 1 := by
    ext i j
    change ∑ l, M i l * M j l = _
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [M] <;> first | linarith | (field_simp; linarith)
  have hN : M.transpose * M = 1 := mul_eq_one_comm.1 hM
  have hT := congrFun (congrFun hN 2) 2
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply_eq] at hT
  have hT : k 2 / freq k * (k 2 / freq k) + ε 0 2 * ε 0 2 + ε 1 2 * ε 1 2 = 1 := hT
  rw [Fin.sum_univ_two]; linear_combination hT

/-- There always are two. -/
theorem across_exists {k : Fin 3 → ℝ} (hk : k ≠ 0) : ∃ ε, Across k ε := by
  have hK : (toLp 2 k : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h => hk (congrArg ofLp h)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  obtain ⟨B⟩ : Nonempty (OrthonormalBasis (Fin 2) ℝ (Submodule.span ℝ {(toLp 2 k : EuclideanSpace ℝ (Fin 3))})ᗮ) := ⟨(stdOrthonormalBasis ℝ (Submodule.span ℝ {(toLp 2 k : EuclideanSpace ℝ (Fin 3))})ᗮ).reindex (finCongr (Submodule.finrank_orthogonal_span_singleton (n := 2) hK))⟩
  refine ⟨fun s => ofLp (B s : EuclideanSpace ℝ (Fin 3)), fun s => ?_, fun s t => ?_⟩
  · have h := Submodule.mem_orthogonal_singleton_iff_inner_right.1 (B s).2
    rw [PiLp.inner_apply] at h
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    rw [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _
  · have h := orthonormal_iff_ite.1 B.orthonormal s t
    rw [Submodule.coe_inner, PiLp.inner_apply] at h
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-! ## 4. All the waves of the box -/

/-- Poisson's chance of `N`, with the mean `m`. -/
def pois (m : ℝ) (N : ℕ) : ℝ := exp (-m) * m ^ N / N.factorial

theorem pois_cont (N : ℕ) : Continuous fun m => pois m N := by unfold pois; fun_prop

open Classical in
/-- **The chance of `N` photons in all** the waves at the time `T`. -/
def count {ι : Type*} [Fintype ι] (ψ : ι → ℝ → ℕ → ℂ) (T : ℝ) (N : ℕ) : ℝ := ∑ n ∈ Finset.piAntidiag Finset.univ N, ‖∏ k, ψ k T (n k)‖ ^ 2

/-- **The light of a kicked charge, with the strength `α`**: whatever two directions across are taken for each wave, and whatever states the waves are in that start with no light and obey their equation, the chance of `N` photons with frequencies from `a` to `b`, after a long time, with the charge let go of ever more slowly, and in an ever larger box, is Poisson's with the mean `m`. -/
def Emits (α η a b m : ℝ) : Prop :=
  ∀ ε : (Fin 3 → ℝ) → Fin 2 → Fin 3 → ℝ, (∀ k, k ≠ 0 → Across k (ε k)) →
    ∀ ψ : (n : ℕ) → ℝ → waves a b n × Fin 2 → ℝ → ℕ → ℂ, (∀ n δ q, Driven (drive α (freq q.1) (push η δ n q.1 (ε q.1 q.2))) (ψ n δ q)) →
      ∃ (P₁ : ℕ → ℝ → ℕ → ℝ) (P₂ : ℕ → ℕ → ℝ), (∀ n, ∀ δ > 0, ∀ N, Tendsto (fun T => count (ψ n δ) T N) atTop (𝓝 (P₁ n δ N))) ∧
        (∀ n N, Tendsto (fun δ => P₁ n δ N) (𝓝[>] 0) (𝓝 (P₂ n N))) ∧ ∀ N, Tendsto (fun n => P₂ n N) atTop (𝓝 (pois m N))

/-- **What a kicked charge gives off**: the sum over the waves of light is `given α η` for each e-fold of frequency. -/
theorem emission {α : ℝ} (hα : 0 < α) (η : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : Emits α η a b (given α η * log (b / a)) := by
  classical
  intro ε hε ψ hψ
  have hπ := pi_pos
  have fp : ∀ {n : ℕ} (k : waves a b n), 0 < freq k.1 := fun k => ha.trans_le k.2.1.1
  have k0 : ∀ {n : ℕ} (k : waves a b n), k.1 ≠ 0 := fun k h => by have := fp k; rw [h] at this; simp [freq] at this
  let g : (n : ℕ) → waves a b n × Fin 2 → ℝ := fun n q => tanh η * ε q.1 q.2 2 / √((2 * π * n) ^ 3)
  let A : (n : ℕ) → waves a b n × Fin 2 → ℝ := fun n q => √(2 * π * α / freq q.1) * g n q
  let m₁ : ℕ → ℝ → ℝ := fun n δ => ∑ q : waves a b n × Fin 2, ‖sum_up (A n q) (freq q.1) (tanh η * q.1.1 2) δ‖ ^ 2
  let m₂ : ℕ → ℝ := fun n => ∑ k : waves a b n, share α η a k / (n : ℝ) ^ 3
  refine ⟨fun n δ N => pois (m₁ n δ) N, fun n N => pois (m₂ n) N, fun n δ hδ N => ?_, fun n N => ?_, fun N => ?_⟩
  · have h : Tendsto (fun T : ℝ => ∑ q : waves a b n × Fin 2, ‖∫ s in (0 : ℝ)..T, drive α (freq q.1) (push η δ n q.1 (ε q.1 q.2)) s‖ ^ 2) atTop (𝓝 (m₁ n δ)) := by
      refine tendsto_finsetSum _ fun q _ => ?_
      rw [show push η δ n q.1 (ε q.1 q.2) = fun t => exp (-(δ * t)) * (g n q * cas (tanh η * q.1.1 2 * t)) from funext (push_eq _ _ _ _ _)]
      exact (long_run α (freq q.1) (tanh η * q.1.1 2) (g n q) hδ).norm.pow 2
    refine (((pois_cont N).tendsto _).comp h).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with T hT
    have hm := RH.SpinSlip.many_modes (fun q => drive_cont _ _ (push_cont _ _ _ _ _)) (hψ n δ) hT N
    simp only [count, pois, Function.comp]
    convert hm.symm
  · refine ((pois_cont N).tendsto _).comp ?_
    have h : Tendsto (m₁ n) (𝓝[>] 0) (𝓝 (∑ q : waves a b n × Fin 2, A n q ^ 2 / 2 * (1 / (freq q.1 - tanh η * q.1.1 2) ^ 2 + 1 / (freq q.1 + tanh η * q.1.1 2) ^ 2))) :=
      tendsto_finsetSum _ fun q _ => slow (slower η (fp q.1) (abs_le_freq _ _))
    refine h.trans_eq ?_
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hn : n ≠ 0 := by
      rintro rfl
      obtain ⟨y, -, hy⟩ := k.2.2
      refine k0 k ?_
      rw [← hy]; simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hw := fp k
    have x := across_axis (hε k.1 (k0 k)) hw
    change ∑ i, A n (k, i) ^ 2 / 2 * (1 / (freq k.1 - tanh η * k.1 2) ^ 2 + 1 / (freq k.1 + tanh η * k.1 2) ^ 2) = _
    rw [← Finset.sum_mul, ← Finset.sum_div]
    have s : ∑ i, A n (k, i) ^ 2 = 2 * π * α / freq k.1 * (tanh η ^ 2 / (2 * π * n) ^ 3) * (1 - (k.1 2 / freq k.1) ^ 2) := by
      rw [← x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [A, g]
      rw [mul_pow, div_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]; ring
    rw [s, share, max_eq_left k.2.1.1]
    field_simp; ring
  · exact ((pois_cont N).tendsto _).comp (box_sum α η ha hab)

/-- The states of the theorem are there: every wave has one, and only one. -/
theorem emits_something (α η δ : ℝ) (n : ℕ) (k ε : Fin 3 → ℝ) : ∃ ψ, Driven (drive α (freq k) (push η δ n k ε)) ψ := ⟨_, RH.SpinSlip.glow_driven (drive_cont _ _ (push_cont _ _ _ _ _))⟩

/-- **The chance of any light at all** is the tree's `chance`: one less Poisson's chance of none. -/
theorem chance_pois (α η L : ℝ) : chance α η L = 1 - pois (given α η * L) 0 := by simp [chance, pois]

/-! ## 5. The `α` of the cell -/

/-- **With the strength `1/β` the action of the 24 ways gives Maxwell's equation with `4π/β`.** -/
def GivesMaxwell (β : ℝ) : Prop := ∀ {A : Coord 4 → Coord 4}, ContDiff ℝ 2 A → ∀ {η χ : Coord 4 → Fin 4 → ℂ} {x : Coord 4}, ContinuousAt η x → ContinuousAt χ x →
  ((∀ v ∈ ways, Tendsto (fun a : ℝ => (((6 * strength β * feel (spaced a) (phase A a) x v : ℝ) : ℂ) + Complex.I * ((a : ℂ) ^ 3 * flow (spaced a) η χ (phase A a) x v)) / (a : ℂ) ^ 3) (𝓝[≠] 0) (𝓝 0)) ↔
    ∀ μ, ((∑ ν, coordPartial ν (field A μ ν) x : ℝ) : ℂ) = -((4 * π * β⁻¹ : ℝ) : ℂ) * (Complex.I * current η χ x μ))

/-- **The `α` of the cell is the chance that a kicked electron gives off light.** There is one strength at which a cell of light holds one unit, `1/α = 137.0359991494009…`. With it the action gives Maxwell's equation with `4πα`. And with it an electron that is kicked to the rapidity `η` gives off photons by Poisson's law, in the mean `(2α/π)(η coth η − 1)` for each e-fold of frequency. -/
theorem alpha_emission : ∃ β : ℝ, CellHoldsOne (deltaRule : ℝ) β ∧ (∀ y, CellHoldsOne (deltaRule : ℝ) y → y = β) ∧ (137035999149400900 / 10 ^ 15 : ℝ) < β ∧ β < 137035999149400901 / 10 ^ 15 ∧
    GivesMaxwell β ∧ ∀ η > 0, ∀ a b : ℝ, 0 < a → a ≤ b → Emits β⁻¹ η a b (2 * β⁻¹ / π * bend η * log (b / a)) := by
  obtain ⟨β, h, hu, lo, hi, -, -, hM⟩ := light_between
  have hβ : 0 < β⁻¹ := inv_pos.2 (by linarith [h.1])
  refine ⟨β, h, hu, lo, hi, hM, fun η hη a b ha hab => ?_⟩
  rw [← RH.SpinSlip.given_eq _ hη]; exact emission hβ η ha hab

/-- **Read the other way**: count the photons of a known kick, and `α` comes out. -/
theorem alpha_read {α η g : ℝ} (hη : 0 < η) (h : g = 2 * α / π * bend η) : α = π * g / (2 * bend η) := by
  have hb : 0 < bend η := by
    have := RH.SpinSlip.given_pos one_pos hη
    rw [RH.SpinSlip.given_eq _ hη] at this
    exact pos_of_mul_pos_right this (by positivity)
  have := pi_pos.ne'
  rw [h]; field_simp

end RH.AlphaEmission

end

#print axioms RH.AlphaEmission.one_photon
#print axioms RH.AlphaEmission.wave_photons
#print axioms RH.AlphaEmission.across_exists
#print axioms RH.AlphaEmission.emission
#print axioms RH.AlphaEmission.alpha_emission
#print axioms RH.AlphaEmission.alpha_read
