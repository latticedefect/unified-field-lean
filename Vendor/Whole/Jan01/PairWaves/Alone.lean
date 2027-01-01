import Vendor.Whole.Jan01.PairWaves.Solve
import Vendor.Whole.Jan01.PairWaves.Stamps
import Vendor.Whole.Jan01.PairWaves.OnLattice
import Vendor.Whole.Dec30.WaysJoins.SpinGrow
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# One pair alone on the lattice, in every direction

Tom, 2027-01-01: "Prove it". The rule that solves the lattice's equation is in `Solve.lean`, the two whole-number loads in `Stamps.lean`. `OnLattice.lean` has the pair as a source on the lattice, with one pair over each unit of a layer and seen from straight above. Here is one pair, and the whole field round it.

* `green ω n = (2π)⁻³ ∫ e^{i k·n} / cayley(ω, k) dk` over all real wave numbers `k`: every direction and every length of wave. **`green_eq`**: its two shells add up to 1 at `n = 0` and to 0 elsewhere.
* **`compact_load`**: let a load be kept, go as `e^{−ω t}` in time, and sit on finitely many places of space. If `cosh ω` is not real there is a field of lengths with that load as its curvature on every link, the same from both ends of a link, and bounded over all of space at each time. It is the load spread by `green` and put through the rule of `Solve.lean`.
* `pairAlone`: the load of one pair with the whole stress `P (xx − yy) + X (xy + yx)` at the tone `ω`. **`pair_work`**: at every free wave of smooth space it does the work of that quadrupole, in every direction and for every polarisation, with the one number `128π/ω²`. **`same_source`**: that is the work of the stress that `OnLattice.lean` puts on the links of the layer. **`one_pair_alone`**: and it is the curvature of a field on the lattice, `P`, `X` those of Kepler's two bodies (`ampP`, `ampX`).

**Why `cosh ω` is not real.** At a real tone the integral meets the free waves of the lattice, which all have `cosh ω` real (`RH.WaysJoins.cosh_real`). A tone with a small part besides is a source that was switched on slowly; then there is no free wave at any real `k` (`no_wave`).

**What it teaches.** The balance of a site, `Σ v t(x, v) = 0`, is all that the lattice asks of a source. Both halves of the pair's quadrupole meet it on one site and its neighbours.

**Triviality check.** `compact_load` is a Fourier integral once `solvedC` is there; the work is `one_link`, and that the cubic has no zero.

**What it is not.** The field at a real tone, as the limit, and how it falls off far away. That the field is the only bounded one. Of the pair only its quadrupole is put on the lattice and not its size. Times are turned as in `WaysJoins`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open MeasureTheory RH.ThesisDirac RH.WaysJoins RH.ThesisCh8
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. No free wave at a complex tone -/

/-- The cubic at the tone `ω` and the real wave numbers `k`. -/
def cub (ω : ℂ) (k : Fin 3 → ℝ) : ℂ := cayley (meanPhase (inStep ω k) 0) (meanPhase (inStep ω k) 1) (meanPhase (inStep ω k) 2)

/-- **Where `cosh ω` is not real the cubic is nowhere 0**: the lattice has no free wave at that tone. -/
theorem no_wave {ω : ℂ} (hω : (Complex.cosh ω).im ≠ 0) (k : Fin 3 → ℝ) : cub ω k ≠ 0 := fun h => by
  have c := cubic_is_crosses (inStep ω k)
  obtain ⟨a0, a1, a2⟩ := along_inStep ω k
  rw [show cayley (meanPhase (inStep ω k) 0) (meanPhase (inStep ω k) 1) (meanPhase (inStep ω k) 2) = 0 from h, mul_zero, a0, a1, a2] at c
  have e : Complex.cosh ω = ((Complex.cosh ω).re : ℂ) + ((Complex.cosh ω).im : ℂ) * Complex.I := (Complex.re_add_im _).symm
  rw [e] at c
  exact hω (cosh_real (cos_sq_le (k 0)) (cos_sq_le (k 1)) (cos_sq_le (k 2)) c.symm)

theorem cub_cont (ω : ℂ) : Continuous (cub ω) := by
  have i : ∀ a, Continuous fun k : Fin 3 → ℝ => inStep ω k a := fun a => by fin_cases a <;> simp only [inStep] <;> fun_prop
  have p : ∀ y, Continuous fun k : Fin 3 → ℝ => phase (inStep ω k) y := fun y => by
    unfold phase
    exact Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun a _ => ((i a).mul continuous_const).div_const _))
  have m : ∀ d, Continuous fun k : Fin 3 → ℝ => meanPhase (inStep ω k) d := fun d => (continuous_finsetSum _ fun z _ => p z).div_const _
  unfold cub cayley
  exact (((continuous_const.sub ((m 0).pow 2)).sub ((m 1).pow 2)).sub ((m 2).pow 2)).add (((continuous_const.mul (m 0)).mul (m 1)).mul (m 2))

/-! ## 2. Every direction at once -/

/-- All real wave numbers, once. -/
def zone : Set (Fin 3 → ℝ) := Set.Icc 0 fun _ => 2 * Real.pi

/-- The turn of the wave `k` at the place `n`. -/
def turn3 (k : Fin 3 → ℝ) (n : Fin 3 → ℤ) : ℂ := Complex.exp (Complex.I * (k 0 * n 0 + k 1 * n 1 + k 2 * n 2))

theorem turn3_cont (n : Fin 3 → ℤ) : Continuous fun k => turn3 k n := by unfold turn3; fun_prop

theorem turn3_add (k : Fin 3 → ℝ) (n m : Fin 3 → ℤ) : turn3 k (n + m) = turn3 k n * turn3 k m := by
  rw [turn3, turn3, turn3, ← Complex.exp_add]; congr 1; simp only [Pi.add_apply]; push_cast; ring

/-- **The field of a unit at one place**, as the sum of all waves at the tone `ω`, each over the cubic. -/
def green (ω : ℂ) (n : Fin 3 → ℤ) : ℂ := (2 * Real.pi : ℂ)⁻¹ ^ 3 * ∫ k in zone, turn3 k n / cub ω k

theorem one_turn (n : ℤ) : ∫ x in Set.Icc 0 (2 * Real.pi), Complex.exp (Complex.I * (x * n)) = if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity)]
  split_ifs with h
  · subst h; simp
  · have c : Complex.I * n ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
    have e : ∀ x : ℝ, Complex.exp (Complex.I * (x * n)) = Complex.exp (Complex.I * n * x) := fun x => by congr 1; ring
    simp only [e]
    rw [integral_exp_mul_complex c]
    have : Complex.exp (Complex.I * n * (2 * Real.pi : ℝ)) = 1 := by
      rw [show Complex.I * n * (2 * Real.pi : ℝ) = n * (2 * Real.pi * Complex.I) by push_cast; ring]; exact Complex.exp_int_mul_two_pi_mul_I n
    rw [this]; simp

theorem all_turns (n : Fin 3 → ℤ) : ∫ k in zone, turn3 k n = if n = 0 then (2 * Real.pi : ℂ) ^ 3 else 0 := by
  have z : zone = Set.univ.pi fun _ : Fin 3 => Set.Icc 0 (2 * Real.pi) := by rw [Set.pi_univ_Icc]; rfl
  rw [z, volume_pi, Measure.restrict_pi_pi]
  have e : ∀ k : Fin 3 → ℝ, turn3 k n = ∏ i, Complex.exp (Complex.I * (k i * n i)) := fun k => by
    rw [turn3, Fin.prod_univ_three, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
  simp only [e]
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => Complex.exp (Complex.I * (x * n i)))]
  simp only [one_turn, Fin.prod_univ_three]
  by_cases h : n = 0
  · subst h; simp; ring
  · rw [if_neg h]
    have : ∃ i, n i ≠ 0 := by by_contra c; push Not at c; exact h (funext c)
    obtain ⟨i, hi⟩ := this
    fin_cases i
    · have hi : n 0 ≠ 0 := hi
      rw [if_neg hi]; ring
    · have hi : n 1 ≠ 0 := hi
      rw [if_neg hi]; ring
    · have hi : n 2 ≠ 0 := hi
      rw [if_neg hi]; ring

/-- The place of an event in space. -/
def sp (x : V4) : Fin 3 → ℤ := ![x 1, x 2, x 3]

theorem sp_add (x y : V4) : sp (x + y) = sp x + sp y := by funext i; fin_cases i <;> rfl

theorem phase_turn (ω : ℂ) (k : Fin 3 → ℝ) (x : V4) : phase (inStep ω k) (x + x) = Complex.exp (-ω) ^ (x 0) * turn3 k (sp x) := by
  rw [phase_inStep]; rfl

section green
variable {ω : ℂ} (hω : (Complex.cosh ω).im ≠ 0)
include hω

theorem green_int (n : Fin 3 → ℤ) : IntegrableOn (fun k => turn3 k n / cub ω k) zone :=
  (((turn3_cont n).div (cub_cont ω) (no_wave hω)).continuousOn).integrableOn_compact isCompact_Icc

/-- **The equation of `green`**: its two shells, with the step of time, are 1 at the place itself and 0 elsewhere. -/
theorem green_eq (n : Fin 3 → ℤ) : (192 * green ω n - 12 * ∑ w ∈ ways, Complex.exp (-ω) ^ (w 0) * green ω (n + sp w) + ∑ s ∈ six, Complex.exp (-ω) ^ (s 0) * green ω (n + sp s)) / 256 = if n = 0 then 1 else 0 := by
  have g : ∀ s : V4, Complex.exp (-ω) ^ (s 0) * green ω (n + sp s) = (2 * Real.pi : ℂ)⁻¹ ^ 3 * ∫ k in zone, phase (inStep ω k) (s + s) * (turn3 k n / cub ω k) := fun s => by
    rw [green, mul_left_comm, ← integral_const_mul]; congr 1
    refine integral_congr_ae (.of_forall fun k => ?_)
    simp only [phase_turn, turn3_add]; ring
  have i1 : ∀ s : V4, IntegrableOn (fun k => phase (inStep ω k) (s + s) * (turn3 k n / cub ω k)) zone := fun s => by
    have := (green_int hω (n + sp s)).const_mul (Complex.exp (-ω) ^ (s 0))
    refine this.congr (.of_forall fun k => ?_)
    simp only [phase_turn, turn3_add]; ring
  have i0 := green_int hω n
  simp only [g, ← Finset.mul_sum]
  rw [← integral_finsetSum _ fun s _ => i1 s, ← integral_finsetSum _ fun s _ => i1 s, green]
  have j1 : IntegrableOn (fun k => ∑ w ∈ ways, phase (inStep ω k) (w + w) * (turn3 k n / cub ω k)) zone := integrable_finsetSum _ fun s _ => i1 s
  have j2 : IntegrableOn (fun k => ∑ w ∈ six, phase (inStep ω k) (w + w) * (turn3 k n / cub ω k)) zone := integrable_finsetSum _ fun s _ => i1 s
  have tot : 192 * (∫ k in zone, turn3 k n / cub ω k) - 12 * (∫ k in zone, ∑ w ∈ ways, phase (inStep ω k) (w + w) * (turn3 k n / cub ω k)) + ∫ k in zone, ∑ w ∈ six, phase (inStep ω k) (w + w) * (turn3 k n / cub ω k) = 256 * ∫ k in zone, turn3 k n := by
    have a0 := i0.const_mul 192
    have a1 := j1.const_mul 12
    have a01 : Integrable (fun k => 192 * (turn3 k n / cub ω k) - 12 * ∑ w ∈ ways, phase (inStep ω k) (w + w) * (turn3 k n / cub ω k)) (volume.restrict zone) := a0.sub a1
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub a0 a1, ← integral_add a01 j2, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun k => ?_)
    have c := cubic_is_shells (inStep ω k)
    have n0 := no_wave hω k
    simp only [← Finset.sum_mul]
    have : 192 * (turn3 k n / cub ω k) - 12 * ((∑ w ∈ ways, phase (inStep ω k) (w + w)) * (turn3 k n / cub ω k)) + (∑ w ∈ six, phase (inStep ω k) (w + w)) * (turn3 k n / cub ω k) = 256 * cub ω k * (turn3 k n / cub ω k) := by
      rw [cub, c]; ring
    rw [this]; field_simp
  have p : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * Real.pi ≠ 0)
  have q : (192 * ((2 * Real.pi : ℂ)⁻¹ ^ 3 * ∫ k in zone, turn3 k n / cub ω k) - 12 * ((2 * Real.pi : ℂ)⁻¹ ^ 3 * ∫ k in zone, ∑ w ∈ ways, phase (inStep ω k) (w + w) * (turn3 k n / cub ω k)) + (2 * Real.pi : ℂ)⁻¹ ^ 3 * ∫ k in zone, ∑ w ∈ six, phase (inStep ω k) (w + w) * (turn3 k n / cub ω k)) / 256 = (2 * Real.pi : ℂ)⁻¹ ^ 3 * ∫ k in zone, turn3 k n := by
    linear_combination ((2 * Real.pi : ℂ)⁻¹ ^ 3 / 256) * tot
  rw [q, all_turns]
  split_ifs
  · rw [← mul_pow, inv_mul_cancel₀ p, one_pow]
  · rw [mul_zero]

/-- It is bounded. -/
theorem green_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖green ω n‖ ≤ C := by
  have i := (green_int hω 0).norm
  refine ⟨‖(2 * Real.pi : ℂ)⁻¹ ^ 3‖ * ∫ k in zone, ‖turn3 k 0 / cub ω k‖, mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _), fun n => ?_⟩
  rw [green, norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans (le_of_eq ?_)) (norm_nonneg _)
  have one : ∀ k m, ‖turn3 k m‖ = 1 := fun k m => by
    rw [turn3, show Complex.I * ((k 0 : ℂ) * m 0 + k 1 * m 1 + k 2 * m 2) = ((k 0 * m 0 + k 1 * m 1 + k 2 * m 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  exact integral_congr_ae (.of_forall fun k => by simp only [norm_div, one])

end green

/-! ## 3. A load of finite size -/

/-- The event at the time `t` and the place `n`. -/
def at4 (t : ℤ) (n : Fin 3 → ℤ) : V4 := ![t, n 0, n 1, n 2]

theorem at4_sp (x : V4) : at4 (x 0) (sp x) = x := by funext i; fin_cases i <;> rfl
theorem at4_add (t s : ℤ) (n m : Fin 3 → ℤ) : at4 t n + at4 s m = at4 (t + s) (n + m) := by funext i; fin_cases i <;> rfl
theorem sp_at4 (t : ℤ) (n : Fin 3 → ℤ) : sp (at4 t n) = n := by funext i; fin_cases i <;> rfl

/-- A load that goes as `e^{−ω t}` and sits on the finitely many places of `F`. -/
structure Compact (ω : ℂ) (F : Finset (Fin 3 → ℤ)) (t : V4 → V4 → ℂ) : Prop where
  steady : ∀ (s r : ℤ) n v, t (at4 (s + r) n) v = Complex.exp (-ω) ^ r * t (at4 s n) v
  supp : ∀ x v, sp x ∉ F → t x v = 0

/-- The load, spread by `green`. -/
def spreadG (ω : ℂ) (F : Finset (Fin 3 → ℤ)) (t : V4 → V4 → ℂ) (x v : V4) : ℂ := ∑ m ∈ F, green ω (sp x - m) * t (at4 (x 0) m) v

section compact
variable {ω : ℂ} {F : Finset (Fin 3 → ℤ)} {t : V4 → V4 → ℂ}

theorem spread_kept (h : KeptC t) (c : Compact ω F t) : KeptC (spreadG ω F t) := by
  refine ⟨fun x v hv => ?_, fun x μ => ?_⟩
  · rw [spreadG, spreadG]
    have nz : ∀ {m : Fin 3 → ℤ} {y u : V4}, green ω m * t y u ≠ 0 → t y u ≠ 0 := fun h => right_ne_zero_of_mul h
    have inF : ∀ {s : ℤ} {m : Fin 3 → ℤ} {u : V4}, t (at4 s m) u ≠ 0 → m ∈ F := fun {s m u} h => by
      by_contra hn; exact h (c.supp _ _ (by rwa [sp_at4]))
    have b : ∀ m : Fin 3 → ℤ, t (at4 ((x + v) 0) (m + sp v)) (-v) = t (at4 (x 0) m) v := fun m => by
      have := h.back (at4 (x 0) m) v hv
      rw [← at4_sp v, at4_add, at4_sp] at this; exact this
    symm
    refine Finset.sum_bij_ne_zero (fun m _ _ => m + sp v) (fun m _ h => ?_) (fun a _ _ b _ _ h => add_right_cancel h) (fun m _ h => ?_) (fun m _ _ => ?_)
    · exact inF (by rw [b]; exact nz h)
    · have e : t (at4 (x 0) (m - sp v)) v ≠ 0 := by rw [← b, sub_add_cancel]; exact nz h
      refine ⟨m - sp v, inF e, ?_, sub_add_cancel _ _⟩
      rw [← b, sub_add_cancel]
      rw [sp_add, show sp x + sp v - m = sp x - (m - sp v) by abel] at h; exact h
    · rw [b, sp_add, show sp x + sp v - (m + sp v) = sp x - m by abel]
  · simp only [spreadG, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ => ?_
    have := h.kept (at4 (x 0) m) μ
    rw [← mul_zero (green ω (sp x - m)), ← this, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring

theorem spread_wide (hω : (Complex.cosh ω).im ≠ 0) (c : Compact ω F t) (x v : V4) : wideC (spreadG ω F t) x v = t x v := by
  have e : ∀ s : V4, spreadG ω F t (x + s) v = ∑ m ∈ F, Complex.exp (-ω) ^ (s 0) * green ω (sp x - m + sp s) * t (at4 (x 0) m) v := fun s => by
    rw [spreadG]; refine Finset.sum_congr rfl fun m _ => ?_
    rw [sp_add, Pi.add_apply, c.steady, show sp x + sp s - m = sp x - m + sp s by abel]; ring
  have sw : ∀ S : Finset V4, ∑ s ∈ S, spreadG ω F t (x + s) v = ∑ m ∈ F, (∑ s ∈ S, Complex.exp (-ω) ^ (s 0) * green ω (sp x - m + sp s)) * t (at4 (x 0) m) v := fun S => by
    simp only [e]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ => by rw [Finset.sum_mul]
  have all : wideC (spreadG ω F t) x v = ∑ m ∈ F, (if sp x - m = 0 then 1 else 0) * t (at4 (x 0) m) v := by
    rw [wideC, sw, sw, spreadG, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← green_eq hω (sp x - m)]; ring
  rw [all]
  by_cases hx : sp x ∈ F
  · rw [Finset.sum_eq_single (sp x) (fun m _ hm => by rw [if_neg (sub_ne_zero.2 (Ne.symm hm)), zero_mul]) (fun hn => absurd hx hn), sub_self, if_pos rfl, one_mul, at4_sp]
  · rw [c.supp x v hx]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [if_neg (sub_ne_zero.2 fun h => hx (by rw [h]; exact hm)), zero_mul]

/-- The field of a load of finite size. -/
def fieldOf (ω : ℂ) (F : Finset (Fin 3 → ℤ)) (t : V4 → V4 → ℂ) : V4 → V4 → ℂ := solveC (spreadG ω F t)

/-- **Every kept load of finite size has its field on the whole lattice**, at every tone at which the lattice has no free wave: the same from both ends of a link, with the load as its curvature on every link, and at each time bounded over all of space. -/
theorem compact_load (hω : (Complex.cosh ω).im ≠ 0) (h : KeptC t) (c : Compact ω F t) :
    BothWays (fieldOf ω F t) ∧ (∀ x, ∀ v ∈ ways, curvC (fieldOf ω F t) x v = t x v) ∧ ∃ C : ℝ, ∀ x, ∀ v ∈ ways, ‖fieldOf ω F t x v‖ ≤ C * ‖Complex.exp (-ω)‖ ^ (x 0) := by
  refine ⟨solve_back _, fun x v hv => by rw [fieldOf, solvedC (spread_kept h c) x hv, spread_wide hω c], ?_⟩
  obtain ⟨G, G0, hG⟩ := green_bdd hω
  have e0 : Complex.exp (-ω) ≠ 0 := Complex.exp_ne_zero _
  have b1 : ∀ x v, ‖spreadG ω F t x v‖ ≤ (G * ∑ m ∈ F, ‖t (at4 0 m) v‖) * ‖Complex.exp (-ω)‖ ^ (x 0) := fun x v => by
    rw [spreadG, Finset.mul_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    have := c.steady 0 (x 0) m v
    rw [zero_add] at this
    rw [this, norm_mul, norm_mul, norm_zpow]
    calc _ = ‖green ω (sp x - m)‖ * (‖t (at4 0 m) v‖ * ‖Complex.exp (-ω)‖ ^ x 0) := by ring
      _ ≤ G * (‖t (at4 0 m) v‖ * ‖Complex.exp (-ω)‖ ^ x 0) := mul_le_mul_of_nonneg_right (hG _) (mul_nonneg (norm_nonneg _) (zpow_nonneg (norm_nonneg _) _))
      _ = _ := by ring
  refine ⟨∑ v ∈ ways, ∑ s ∈ near12, ∑ w ∈ ways, ‖(pc v w (s + s + w - v) : ℂ)‖ * ((G * ∑ m ∈ F, ‖t (at4 0 m) w‖) * ‖Complex.exp (-ω)‖ ^ (s 0)), fun x v hv => ?_⟩
  have one : ‖fieldOf ω F t x v‖ ≤ (∑ s ∈ near12, ∑ w ∈ ways, ‖(pc v w (s + s + w - v) : ℂ)‖ * ((G * ∑ m ∈ F, ‖t (at4 0 m) w‖) * ‖Complex.exp (-ω)‖ ^ (s 0))) * ‖Complex.exp (-ω)‖ ^ (x 0) := by
    rw [fieldOf, solveC, norm_div]
    have n : ‖(512 : ℂ)‖ = 512 := by norm_num
    rw [n]
    refine (div_le_self (norm_nonneg _) (by norm_num)).trans ?_
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((b1 _ _).trans (le_of_eq ?_)) (norm_nonneg _)
    rw [Pi.add_apply, zpow_add₀ (norm_ne_zero_iff.2 e0)]; ring
  refine one.trans (mul_le_mul_of_nonneg_right ?_ (zpow_nonneg (norm_nonneg _) _))
  exact Finset.single_le_sum (f := fun v => ∑ s ∈ near12, ∑ w ∈ ways, ‖(pc v w (s + s + w - v) : ℂ)‖ * ((G * ∑ m ∈ F, ‖t (at4 0 m) w‖) * ‖Complex.exp (-ω)‖ ^ (s 0))) (fun v _ => Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun w _ => mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg G0 (Finset.sum_nonneg fun _ _ => norm_nonneg _)) (zpow_nonneg (norm_nonneg _) _))) hv

end compact

/-! ## 4. One pair -/

/-- A stamp that goes as `e^{−ω t}`: at every time the stamp, with its weight. -/
def rain (ω : ℂ) (S : V4 → V4 → ℂ) (x v : V4) : ℂ := ∑ j ∈ Finset.Icc (-1 : ℤ) 1, Complex.exp (-ω) ^ (x 0 - j) * S (at4 j (sp x)) v

/-- The places of a stamp. -/
def near3 : Finset (Fin 3 → ℤ) := box3.image sp

/-- **The load of one pair** with the whole stress `P (xx − yy) + X (xy + yx)` at the tone `ω`. -/
def pairStamp (P X ω : ℂ) (x v : V4) : ℂ := 24 * Real.pi * P / ω ^ 2 * cellStar x v + 2 * Real.pi * X / ω ^ 2 * siteStar x v

def pairAlone (P X ω : ℂ) : V4 → V4 → ℂ := rain ω (pairStamp P X ω)

theorem stamp_supp (P X ω : ℂ) {x v : V4} (h : pairStamp P X ω x v ≠ 0) : x ∈ box3 := by
  by_contra hn
  have a : cellStar x v = 0 := by by_contra c; exact hn (cell_stamp.supp x v c)
  have b : siteStar x v = 0 := by by_contra c; exact hn (site_stamp.supp x v c)
  exact h (by rw [pairStamp, a, b]; simp)

theorem stamp_back (P X ω : ℂ) (x : V4) {v : V4} (hv : v ∈ ways) : pairStamp P X ω (x + v) (-v) = pairStamp P X ω x v := by
  rw [pairStamp, pairStamp, cell_stamp.back x v hv, site_stamp.back x v hv]

theorem pair_kept (P X ω : ℂ) : KeptC (pairAlone P X ω) := by
  refine ⟨fun x v hv => ?_, fun x μ => ?_⟩
  · rw [pairAlone, rain, rain]
    have b : ∀ j : ℤ, pairStamp P X ω (at4 (j + v 0) (sp (x + v))) (-v) = pairStamp P X ω (at4 j (sp x)) v := fun j => by
      have := stamp_back P X ω (at4 j (sp x)) hv
      rw [← at4_sp v, at4_add, at4_sp, ← sp_add] at this; exact this
    have inJ : ∀ {j : ℤ} {n : Fin 3 → ℤ} {u : V4}, pairStamp P X ω (at4 j n) u ≠ 0 → j ∈ Finset.Icc (-1 : ℤ) 1 := fun {j n u} h => by
      have := (mem_box3 _).1 (stamp_supp P X ω h) 0; exact Finset.mem_Icc.2 this
    symm
    refine Finset.sum_bij_ne_zero (fun j _ _ => j + v 0) (fun j _ h => ?_) (fun a _ _ b _ _ h => add_right_cancel h) (fun j _ h => ?_) (fun j _ _ => ?_)
    · exact inJ (by rw [b]; exact right_ne_zero_of_mul h)
    · have e : pairStamp P X ω (at4 (j - v 0) (sp x)) v ≠ 0 := by rw [← b, sub_add_cancel]; exact right_ne_zero_of_mul h
      refine ⟨j - v 0, inJ e, mul_ne_zero (zpow_ne_zero _ (Complex.exp_ne_zero _)) e, sub_add_cancel _ _⟩
    · rw [b, Pi.add_apply]; congr 2; ring
  · simp only [pairAlone, rain, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have c : ∑ v ∈ ways, ((v μ * cellStar (at4 j (sp x)) v : ℤ) : ℂ) = 0 := by rw [← Int.cast_sum, cell_stamp.kept]; simp
    have d : ∑ v ∈ ways, ((v μ * siteStar (at4 j (sp x)) v : ℤ) : ℂ) = 0 := by rw [← Int.cast_sum, site_stamp.kept]; simp
    have : ∑ v ∈ ways, (v μ : ℂ) * (Complex.exp (-ω) ^ (x 0 - j) * pairStamp P X ω (at4 j (sp x)) v) = Complex.exp (-ω) ^ (x 0 - j) * (24 * Real.pi * P / ω ^ 2 * ∑ v ∈ ways, ((v μ * cellStar (at4 j (sp x)) v : ℤ) : ℂ) + 2 * Real.pi * X / ω ^ 2 * ∑ v ∈ ways, ((v μ * siteStar (at4 j (sp x)) v : ℤ) : ℂ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by rw [pairStamp]; push_cast; ring
    rw [this, c, d]; ring

theorem pair_compact (P X ω : ℂ) : Compact ω near3 (pairAlone P X ω) := by
  refine ⟨fun s r n v => ?_, fun x v hx => ?_⟩
  · rw [pairAlone, rain, rain, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sp_at4, sp_at4, show (at4 (s + r) n) 0 - j = r + ((at4 s n) 0 - j) by show s + r - j = r + (s - j); ring, zpow_add₀ (Complex.exp_ne_zero _)]; ring
  · rw [pairAlone, rain]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : pairStamp P X ω (at4 j (sp x)) v = 0 := by
      by_contra h; exact hx (Finset.mem_image.2 ⟨_, stamp_supp P X ω h, sp_at4 _ _⟩)
    rw [this, mul_zero]

/-- **The load does the work of the pair's quadrupole on every free wave of smooth space**, in every direction and for every polarisation: `128π/ω²` times the stress `P (xx − yy) + X (xy + yx)` against the tide of the wave. -/
theorem pair_work (P X ω : ℂ) {K : Fin 4 → ℂ} {e : Fin 4 → Fin 4 → ℂ} (h : FreeTT K e) :
    work (pairStamp P X ω) K e = 128 * Real.pi / ω ^ 2 * (P * tide K e 1 1 - P * tide K e 2 2 + 2 * (X * tide K e 1 2)) := by
  have l : work (pairStamp P X ω) K e = 24 * Real.pi * P / ω ^ 2 * work (fun x v => (cellStar x v : ℂ)) K e + 2 * Real.pi * X / ω ^ 2 * work (fun x v => (siteStar x v : ℂ)) K e := by
    simp only [work, Finset.mul_sum (s := box3), Finset.mul_sum (s := ways), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => by rw [pairStamp]; ring
  rw [l, work_cell h, work_site h]; ring

/-- The stress of the pair along the 24 ways, against two of their numbers. -/
theorem way_squares : ∀ a b : Fin 4, ∑ v ∈ ways, (v 1 ^ 2 - v 2 ^ 2) * (v a * v b) = 8 * qP a b ∧ ∑ v ∈ ways, v 1 * v 2 * (v a * v b) = 4 * qX a b := by decide +kernel

/-- **The same source as in the layer.** `pairLoad` puts `8π T(v, v)` on each link, `T` the whole stress. On a wave of the tone `ω` without numbers in time the load of the one pair does the work that this stress does along the 24 ways. The half is that of `(K·y)²/2` in `e^{K·y}`, which `work` leaves out. -/
theorem same_source (P X : ℂ) {ω : ℂ} (h0 : ω ≠ 0) {K : Fin 4 → ℂ} {e : Fin 4 → Fin 4 → ℂ} (h : FreeTT K e) (hK : K 0 * K 0 = ω ^ 2) (g : ∀ i, e 0 i = 0) :
    work (pairStamp P X ω) K e / 2 = ∑ v ∈ ways, 8 * Real.pi * (P * ((v 1 : ℂ) ^ 2 - (v 2 : ℂ) ^ 2) + 2 * X * ((v 1 : ℂ) * v 2)) * ∑ a, ∑ b, e a b * (v a * v b) := by
  have m : ∀ a b, ∑ v ∈ ways, 8 * Real.pi * (P * ((v 1 : ℂ) ^ 2 - (v 2 : ℂ) ^ 2) + 2 * X * ((v 1 : ℂ) * v 2)) * (e a b * (v a * v b)) = 8 * Real.pi * (P * (8 * qP a b) + 2 * X * (4 * qX a b)) * e a b := fun a b => by
    have p : ∑ v ∈ ways, ((v 1 : ℂ) ^ 2 - (v 2 : ℂ) ^ 2) * ((v a : ℂ) * v b) = 8 * qP a b := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (way_squares a b).1
    have x : ∑ v ∈ ways, (v 1 : ℂ) * v 2 * ((v a : ℂ) * v b) = 4 * qX a b := by exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (way_squares a b).2
    rw [← p, ← x, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => by ring
  have s : ∑ v ∈ ways, 8 * Real.pi * (P * ((v 1 : ℂ) ^ 2 - (v 2 : ℂ) ^ 2) + 2 * X * ((v 1 : ℂ) * v 2)) * ∑ a, ∑ b, e a b * (v a * v b) = ∑ a, ∑ b, 8 * Real.pi * (P * (8 * qP a b) + 2 * X * (4 * qX a b)) * e a b := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => m a b
  have w : work (pairStamp P X ω) K e = 128 * Real.pi * (P * e 1 1 - P * e 2 2 + 2 * (X * e 1 2)) := by
    rw [pair_work P X ω h]; simp only [tide, g, hK]; field_simp; ring
  have e21 := h.symm 2 1
  rw [s, w]; simp [Fin.sum_univ_four, qP, qX, e21]; ring

/-- **One pair alone on the lattice.** For Kepler's two bodies, with their whole stress at the tone `ω` (`amps_are_the_pair`), at every tone at which the lattice has no free wave there is a field of lengths on the whole lattice whose curvature, by the lattice's own rule, is the load of the one pair on every link; at each time it is bounded over all of space. -/
theorem one_pair_alone (m : Fin 2 → ℝ) (r : ℝ) {ω : ℂ} (hω : (Complex.cosh ω).im ≠ 0) :
    ∃ ψ : V4 → V4 → ℂ, BothWays ψ ∧ (∀ x, ∀ v ∈ ways, curvC ψ x v = pairAlone (ampP m r) (ampX m r) ω x v) ∧ ∃ C : ℝ, ∀ x, ∀ v ∈ ways, ‖ψ x v‖ ≤ C * ‖Complex.exp (-ω)‖ ^ (x 0) :=
  ⟨_, compact_load hω (pair_kept _ _ _) (pair_compact _ _ _)⟩

end RH.PairWaves

end

#print axioms RH.PairWaves.no_wave
#print axioms RH.PairWaves.green_eq
#print axioms RH.PairWaves.compact_load
#print axioms RH.PairWaves.pair_work
#print axioms RH.PairWaves.same_source
#print axioms RH.PairWaves.one_pair_alone
