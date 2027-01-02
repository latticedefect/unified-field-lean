import Vendor.Whole.Jan01.ShrinkingPair.ElectronWave
import Vendor.Whole.Jan01.ShrinkingPair.PairMaking
import Vendor.Whole.Nov08.ThetaOrbits
import Theorems.Thm_RH_RiemannRochAttack_thetaR_pos

/-!
# How often pairs form: `ε²/(4π³) · e^(−πm²/ε)` for each volume and time

Tom, 2027-01-01: "now prove how often pairs form". A uniform field that pulls an electron of mass `m` with the force `ε`, `ħ = c = 1`. `ElectronWave.electron_chance` has the chance for one wave. Here the waves are counted, in a box of side `L` for a time `T`.

* `passes_iff`: a wave of momentum `p₃` is where the two levels are nearest at the time `−p₃/ε`; those with `−εT < p₃ ≤ 0` pass in the time `T`, and there are `⌈εTL/2π⌉` of them (`passes_count`).
* **`across_sum`**: the sum over the momenta across the field is the sum of the tree over the lattice `cℤ`, `c = 2π/(L√ε)`, which is `e^{h⁰}` of the Arakelov divisor of degree `log (L√ε/2π)` (`RH.JacobianSpecZ.hasSum_lattice`). Riemann and Roch's theorem there, `h⁰(D) − h⁰(−D) = deg D`, splits it into the size of the box and a remainder that dies.
* **`made_eq`**: so the number of pairs made in a box is known exactly, for every box.
* **`how_often`**: for each unit of volume and time it goes to **`ε²/(4π³) · e^(−πm²/ε)`** as the box grows, for every `T`.
* **`none_at_all`**: the chance that none is made falls as `e^(−w · volume · time)`, `w = ε²/(4π³) · Σ e^(−jπm²/ε)/j²`. `no_mass`: without mass the sum is `ζ(2)`, and `w = ε²/(24π)`.
* **`edge_exponent`**, `often_at_edge_iff`: with the field at the edge of a charged hole the exponent is `π · (r₊ in lengths of the electron's wave)/(eΦ)`, `Φ` the potential of `PairMaking.edge_potential`. `free_not_often`: at a fixed `eΦ > 1`, where pairs cost nothing, they are made ever more rarely as the hole is larger.

**What it teaches.** Two numbers rule it. The energy says whether a pair can be made: charge times potential over rest mass. The wave says how often: charge times field over the square of the mass. And the count of waves in a box is Riemann and Roch's count on the whole numbers.

**Put in.** That the field holds still and is the same everywhere, and that the electrons do not act on each other. That each level below is full, that each electron that comes up is a pair, two for each momentum, and that each wave is for itself, was put in here and is proved in `FullSea.lean`. At a hole the field is not uniform: there the law is for holes large against the electron's wave, of `3.9 · 10⁻¹³` m.

**Triviality check.** Schwinger, 1951; Nikishov, 1969. For an electron the exponent is one at `4 · 10¹⁸` V/m, so no one has seen it yet in a plain field. New in the tree, with the count by `h⁰`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.HowOften

open Filter Topology RH.RiemannRochAttack RH.JacobianSpecZ
open scoped Real

local macro "fsr" : tactic => `(tactic| first | (field_simp; done) | (field_simp; ring))

/-! ## 1. The waves in a box -/

/-- The momenta in a box of side `L`. -/
def step (L : ℝ) (n : ℤ) : ℝ := 2 * π / L * n

/-- The chance for one wave, with the momenta `p`, `q` across the field (`ElectronWave.electron_chance`). -/
def share (m ε p q : ℝ) : ℝ := Real.exp (-(π * ((m ^ 2 + p ^ 2 + q ^ 2) / ε)))

/-- **It is the chance of Dirac's equation**, for every wave of that momentum that starts wholly below. -/
theorem share_is_chance {α : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ} {β : Matrix (Fin 4) (Fin 4) ℂ} {m ε : ℝ} (D : ElectronWave.IsDirac α β) (hm : 0 < m) (hε : 0 < ε) {p : Fin 3 → ℝ} {ψ : ℝ → Fin 4 → ℂ} (h : ElectronWave.Dirac α β m ε (ElectronWave.plane p ψ))
    (sea : Tendsto (fun t => ElectronWave.weight (ElectronWave.dn (α 2) (ψ t))) atBot (𝓝 0)) (one : ElectronWave.weight (ψ 0) = 1) : Tendsto (fun t => ElectronWave.weight (ElectronWave.up (α 2) (ψ t))) atTop (𝓝 (share m ε (p 0) (p 1))) :=
  ElectronWave.electron_chance D hm hε h sea one

/-- The waves that pass the nearest point of the two levels in the time `T`. -/
def passes (ε L T : ℝ) : Set ℤ := {n | -(ε * T) < step L n ∧ step L n ≤ 0}

theorem passes_iff {ε L T : ℝ} (hε : 0 < ε) (n : ℤ) : n ∈ passes ε L T ↔ ∃ t, 0 ≤ t ∧ t < T ∧ step L n + ε * t = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨-step L n / ε, div_nonneg (by linarith) hε.le, ?_, by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hε.ne']; ring⟩
    rw [div_lt_iff₀ hε]; linarith
  · rintro ⟨t, h1, h2, h3⟩
    have := mul_nonneg hε.le h1
    have := mul_lt_mul_of_pos_left h2 hε
    exact ⟨by linarith, by linarith⟩

/-- The same waves, counted. -/
def list (ε L T : ℝ) : Finset ℤ := (Finset.range ⌈ε * T / (2 * π) * L⌉₊).image fun k : ℕ => -(k : ℤ)

theorem mem_list {ε L T : ℝ} (hL : 0 < L) (n : ℤ) : n ∈ list ε L T ↔ n ∈ passes ε L T := by
  have hp := Real.pi_pos
  have key : ∀ k : ℤ, (k : ℝ) < ε * T / (2 * π) * L ↔ -(ε * T) < step L (-k) := fun k => by
    rw [step]; push_cast
    rw [show ε * T / (2 * π) * L = ε * T * L / (2 * π) by ring, lt_div_iff₀ (by positivity), show 2 * π / L * -(k : ℝ) = -(2 * π * k / L) by ring, neg_lt_neg_iff, div_lt_iff₀ hL, mul_comm (k : ℝ)]
  simp only [list, Finset.mem_image, Finset.mem_range, Nat.lt_ceil]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨(key k).1 (by exact_mod_cast hk), ?_⟩
    rw [step]; push_cast
    have : 0 ≤ 2 * π / L * (k : ℝ) := by positivity
    linarith
  · rintro ⟨h1, h2⟩
    have h3 : n ≤ 0 := by
      by_contra hc
      push Not at hc
      have h4 : (0 : ℝ) < n := by exact_mod_cast hc
      have : 0 < step L n := by rw [step]; positivity
      linarith
    refine ⟨n.natAbs, ?_, by omega⟩
    have h5 : ((n.natAbs : ℤ) : ℝ) < ε * T / (2 * π) * L := (key _).2 (by rw [show -(n.natAbs : ℤ) = n by omega]; exact h1)
    rwa [Int.cast_natCast] at h5

/-- **How many pass.** -/
theorem passes_count {ε L T : ℝ} (hL : 0 < L) : (passes ε L T).ncard = ⌈ε * T / (2 * π) * L⌉₊ := by
  have h1 : passes ε L T = (list ε L T : Set ℤ) := by ext n; exact (mem_list hL n).symm
  rw [h1, Set.ncard_coe_finset, list, Finset.card_image_of_injective _ fun a b h => by simpa using h, Finset.card_range]

/-- The degree of the box: how many lengths of the field fit in its side, in logarithms. -/
def deg (ε L : ℝ) : ℝ := Real.log (L * √ε / (2 * π))

/-- **The sum over the momenta across the field, by Riemann and Roch's theorem on the whole numbers.** -/
theorem across_sum {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) : HasSum (fun n : ℤ => Real.exp (-(π * (step L n ^ 2 / ε)))) (L * √ε / (2 * π) * Real.exp (h0Ar (-deg ε L))) := by
  have hp := Real.pi_pos
  have s0 : 0 < √ε := Real.sqrt_pos.2 hε
  have ss : √ε ^ 2 = ε := Real.sq_sqrt hε.le
  have c0 : 0 < 2 * π / (L * √ε) := by positivity
  have h1 := hasSum_lattice c0.ne'
  have h2 : Real.exp (deg ε L) = L * √ε / (2 * π) := Real.exp_log (by positivity)
  have h3 : thetaR ((2 * π / (L * √ε)) ^ 2) = L * √ε / (2 * π) * Real.exp (h0Ar (-deg ε L)) := by
    have h4 := h0_scale c0
    rw [show -Real.log (2 * π / (L * √ε)) = deg ε L by rw [deg, ← Real.log_inv, inv_div]] at h4
    rw [← h2, ← Real.exp_add, ← Real.exp_log (thetaR_pos ((2 * π / (L * √ε)) ^ 2)), h4]
    congr 1
    linarith [arakelov_rr (deg ε L)]
  rw [h3] at h1
  refine h1.congr_fun fun n => ?_
  have : (2 * π / (L * √ε) * (n : ℝ)) ^ 2 = step L n ^ 2 / ε := by
    have e1 : (2 * π / (L * √ε) * (n : ℝ)) ^ 2 = (2 * π * n) ^ 2 / (L ^ 2 * √ε ^ 2) := by ring
    rw [e1, ss, step]; ring
  rw [this]; congr 1; ring

theorem rest_dies {ε : ℝ} (hε : 0 < ε) : Tendsto (fun L => Real.exp (h0Ar (-deg ε L))) atTop (𝓝 1) := by
  have s0 : 0 < √ε := Real.sqrt_pos.2 hε
  have h1 : Tendsto (fun L : ℝ => L * √ε / (2 * π)) atTop atTop := (tendsto_id.atTop_mul_const s0).atTop_div_const (by positivity)
  have h2 := (Real.continuous_exp.tendsto 0).comp (tendsto_h0Ar_neg.comp (Real.tendsto_log_atTop.comp h1))
  rw [Real.exp_zero] at h2
  exact h2

/-! ## 2. The number of pairs -/

/-- **The number of pairs made** in a box of side `L` in the time `T`: two for each momentum that passes, each with its chance. -/
def made (m ε L T : ℝ) : ℝ := ∑' n : ℤ × ℤ × ℤ, (list ε L T : Set ℤ).indicator (fun _ => (1 : ℝ)) n.1 * (2 * share m ε (step L n.2.1) (step L n.2.2))

theorem share_split (m ε p q : ℝ) : share m ε p q = Real.exp (-(π * (m ^ 2 / ε))) * (Real.exp (-(π * (p ^ 2 / ε))) * Real.exp (-(π * (q ^ 2 / ε)))) := by
  rw [share, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- Sums over the waves that pass and the two momenta across. -/
theorem sum_waves (S : Finset ℤ) {g : ℤ × ℤ → ℝ} (hg : Summable g) (g0 : ∀ n, 0 ≤ g n) : ∑' n : ℤ × ℤ × ℤ, (S : Set ℤ).indicator (fun _ => (1 : ℝ)) n.1 * g n.2 = S.card * ∑' n, g n := by
  have f0 : ∀ n, 0 ≤ (S : Set ℤ).indicator (fun _ => (1 : ℝ)) n := fun n => Set.indicator_nonneg (fun _ _ => zero_le_one) n
  have hz : ∀ n ∉ S, (S : Set ℤ).indicator (fun _ => (1 : ℝ)) n = 0 := fun n hn => Set.indicator_of_notMem (by simpa using hn) _
  have h1 : HasSum (fun n => (S : Set ℤ).indicator (fun _ => (1 : ℝ)) n) (S.card : ℝ) := by
    have h2 : HasSum (fun n => (S : Set ℤ).indicator (fun _ => (1 : ℝ)) n) (∑ n ∈ S, (S : Set ℤ).indicator (fun _ => (1 : ℝ)) n) := hasSum_sum_of_ne_finset_zero hz
    have h3 : ∑ n ∈ S, (S : Set ℤ).indicator (fun _ => (1 : ℝ)) n = (S.card : ℝ) := by
      rw [Finset.sum_congr rfl fun n hn => Set.indicator_of_mem (by simpa using hn) _]; simp
    rwa [h3] at h2
  have n1 : Summable fun n => ‖(S : Set ℤ).indicator (fun _ => (1 : ℝ)) n‖ := h1.summable.congr fun n => (Real.norm_of_nonneg (f0 n)).symm
  have n2 : Summable fun n => ‖g n‖ := hg.congr fun n => (Real.norm_of_nonneg (g0 n)).symm
  rw [← h1.tsum_eq, tsum_mul_tsum_of_summable_norm n1 n2]

theorem share_sum {m ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) : HasSum (fun n : ℤ × ℤ => share m ε (step L n.1) (step L n.2)) (Real.exp (-(π * (m ^ 2 / ε))) * (L * √ε / (2 * π) * Real.exp (h0Ar (-deg ε L))) ^ 2) := by
  have h1 := across_sum hε hL
  have n1 : Summable fun n : ℤ => ‖Real.exp (-(π * (step L n ^ 2 / ε)))‖ := h1.summable.congr fun n => (Real.norm_of_nonneg (Real.exp_pos _).le).symm
  have h2 : HasSum (fun n : ℤ × ℤ => Real.exp (-(π * (step L n.1 ^ 2 / ε))) * Real.exp (-(π * (step L n.2 ^ 2 / ε)))) ((L * √ε / (2 * π) * Real.exp (h0Ar (-deg ε L))) ^ 2) := by
    have h3 := (n1.mul_norm n1).of_norm.hasSum
    rw [← tsum_mul_tsum_of_summable_norm n1 n1, h1.tsum_eq, ← sq] at h3
    exact h3
  simp only [share_split]
  exact h2.mul_left _

/-- **The number of pairs in a box, exactly**, for every box and every time. -/
theorem made_eq {m ε L T : ℝ} (hε : 0 < ε) (hL : 0 < L) : made m ε L T = ⌈ε * T / (2 * π) * L⌉₊ * (2 * (Real.exp (-(π * (m ^ 2 / ε))) * (L * √ε / (2 * π) * Real.exp (h0Ar (-deg ε L))) ^ 2)) := by
  have h1 := (share_sum (m := m) hε hL).mul_left 2
  rw [made, sum_waves _ h1.summable fun n => mul_nonneg two_pos.le (Real.exp_pos _).le, h1.tsum_eq]
  congr 2
  rw [list, Finset.card_image_of_injective _ fun a b h => by simpa using h, Finset.card_range]

theorem count_rate {ε T : ℝ} (hε : 0 < ε) (hT : 0 < T) : Tendsto (fun L : ℝ => (⌈ε * T / (2 * π) * L⌉₊ : ℝ) / L) atTop (𝓝 (ε * T / (2 * π))) := tendsto_nat_ceil_mul_div_atTop (by positivity)

/-- **How often pairs form**: for each unit of volume and time `ε²/(4π³) · e^(−πm²/ε)`. -/
theorem how_often {ε T : ℝ} (m : ℝ) (hε : 0 < ε) (hT : 0 < T) : Tendsto (fun L => made m ε L T / (L ^ 3 * T)) atTop (𝓝 (ε ^ 2 / (4 * π ^ 3) * Real.exp (-(π * (m ^ 2 / ε))))) := by
  have hp := Real.pi_pos
  have ss : √ε ^ 2 = ε := Real.sq_sqrt hε.le
  have h1 := ((count_rate hε hT).div_const T).mul (((rest_dies hε).pow 2).const_mul (2 * (Real.exp (-(π * (m ^ 2 / ε))) * (√ε / (2 * π)) ^ 2)))
  have e : ε * T / (2 * π) / T * (2 * (Real.exp (-(π * (m ^ 2 / ε))) * (√ε / (2 * π)) ^ 2) * 1 ^ 2) = ε ^ 2 / (4 * π ^ 3) * Real.exp (-(π * (m ^ 2 / ε))) := by
    rw [div_pow, ss]; fsr
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [made_eq hε hL]
  have hL' := hL.ne'
  fsr

/-! ## 3. The chance that there is none -/

/-- Minus the logarithm of the chance that no wave brings a pair. -/
def quiet (m ε L T : ℝ) : ℝ := ∑' n : ℤ × ℤ × ℤ, (list ε L T : Set ℤ).indicator (fun _ => (1 : ℝ)) n.1 * (2 * -Real.log (1 - share m ε (step L n.2.1) (step L n.2.2)))

theorem share_pow (m ε p q : ℝ) (j : ℕ) : share m ε p q ^ (j + 1) = share m (ε / (j + 1)) p q := by
  have : (0 : ℝ) < j + 1 := by positivity
  rw [share, share, ← Real.exp_nat_mul]
  congr 1; push_cast
  rw [div_div_eq_mul_div]; ring

theorem share_lt {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε) (p q : ℝ) : share m ε p q < 1 := by
  rw [share, Real.exp_lt_one_iff, neg_lt_zero]
  have := Real.pi_pos
  positivity

/-- The side of the box drops out of the sum across. -/
def level (ε L : ℝ) : ℝ := (√ε / (2 * π) * Real.exp (h0Ar (-deg ε L))) ^ 2

/-- Rows and columns have one sum. -/
theorem swap_sums {ι : Type*} {f : ℕ → ι → ℝ} {r : ℕ → ℝ} {c : ι → ℝ} (f0 : ∀ j n, 0 ≤ f j n) (row : ∀ j, HasSum (f j) (r j)) (col : ∀ n, HasSum (fun j => f j n) (c n)) (hc : Summable c) : HasSum c (∑' j, r j) := by
  have sw : Summable fun x : ι × ℕ => f x.2 x.1 := (summable_prod_of_nonneg fun x => f0 _ _).2 ⟨fun n => (col n).summable, (summable_congr fun n => (col n).tsum_eq).2 hc⟩
  have h1 : HasSum c (∑' x : ι × ℕ, f x.2 x.1) := sw.hasSum.prod_fiberwise col
  have h2 : HasSum (fun x : ℕ × ι => f x.1 x.2) (∑' x : ι × ℕ, f x.2 x.1) := ((Equiv.prodComm ℕ ι).hasSum_iff (f := fun x : ι × ℕ => f x.2 x.1)).2 sw.hasSum
  have h3 : HasSum r (∑' x : ι × ℕ, f x.2 x.1) := h2.prod_fiberwise row
  rw [h3.tsum_eq]; exact h1

theorem log_small {s x : ℝ} (s0 : 0 < s) (sx : s ≤ x) (x1 : x < 1) : -Real.log (1 - s) ≤ s * (1 - x)⁻¹ := by
  have a : 0 < 1 - s := by linarith
  have b : 0 < 1 - x := by linarith
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 a)
  have h3 : (1 - s)⁻¹ - 1 = s * (1 - s)⁻¹ := by
    have := a.ne'
    fsr
  rw [Real.log_inv, h3] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left (inv_anti₀ b (by linarith)) s0.le)

theorem share_le {m ε : ℝ} (hε : 0 < ε) (p q : ℝ) : share m ε p q ≤ Real.exp (-(π * (m ^ 2 / ε))) := by
  rw [share]
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg p, sq_nonneg q]) hε.le) Real.pi_pos.le))

theorem quiet_row {m ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) (j : ℕ) :
    HasSum (fun n : ℤ × ℤ => share m ε (step L n.1) (step L n.2) ^ (j + 1) / ((j : ℝ) + 1)) (Real.exp (-(π * (m ^ 2 / (ε / (j + 1))))) * (L ^ 2 * level (ε / (j + 1)) L) / (j + 1)) := by
  have hε' : 0 < ε / ((j : ℝ) + 1) := by positivity
  have h1 := (share_sum (m := m) hε' hL).div_const ((j : ℝ) + 1)
  have e : (L * √(ε / (j + 1)) / (2 * π) * Real.exp (h0Ar (-deg (ε / (j + 1)) L))) ^ 2 = L ^ 2 * level (ε / (j + 1)) L := by rw [level]; ring
  rw [e] at h1
  refine h1.congr_fun fun n => ?_
  rw [share_pow]

theorem quiet_sum {m ε L : ℝ} (hm : 0 < m) (hε : 0 < ε) (hL : 0 < L) :
    HasSum (fun n : ℤ × ℤ => -Real.log (1 - share m ε (step L n.1) (step L n.2))) (∑' j : ℕ, Real.exp (-(π * (m ^ 2 / (ε / (j + 1))))) * (L ^ 2 * level (ε / (j + 1)) L) / (j + 1)) := by
  have x1 : Real.exp (-(π * (m ^ 2 / ε))) < 1 := by
    have := Real.pi_pos
    rw [Real.exp_lt_one_iff, neg_lt_zero]; positivity
  have s0 : ∀ n : ℤ × ℤ, 0 < share m ε (step L n.1) (step L n.2) := fun n => Real.exp_pos _
  have s1 : ∀ n : ℤ × ℤ, share m ε (step L n.1) (step L n.2) < 1 := fun n => share_lt hm hε _ _
  have hc : Summable fun n : ℤ × ℤ => -Real.log (1 - share m ε (step L n.1) (step L n.2)) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => log_small (s0 n) (share_le hε _ _) x1) ((share_sum (m := m) hε hL).summable.mul_right _)
    have := Real.log_nonpos (sub_nonneg.2 (s1 n).le) (by linarith [s0 n])
    linarith
  exact swap_sums (fun j n => div_nonneg (pow_nonneg (s0 n).le _) (by positivity)) (quiet_row hε hL) (fun n => Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_pos (s0 n)]; exact s1 n)) hc

theorem level_le {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L) (j : ℕ) : level (ε / (j + 1)) L ≤ level ε L := by
  have hε' : 0 < ε / ((j : ℝ) + 1) := by positivity
  have hp := Real.pi_pos
  have h1 : L * √(ε / (j + 1)) / (2 * π) * Real.exp (h0Ar (-deg (ε / (j + 1)) L)) ≤ L * √ε / (2 * π) * Real.exp (h0Ar (-deg ε L)) := by
    refine hasSum_le (fun n => ?_) (across_sum hε' hL) (across_sum hε hL)
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hp.le))
    exact div_le_div_of_nonneg_left (sq_nonneg _) hε' (div_le_self hε.le (by simp))
  have h2 : √(ε / (j + 1)) / (2 * π) * Real.exp (h0Ar (-deg (ε / (j + 1)) L)) ≤ √ε / (2 * π) * Real.exp (h0Ar (-deg ε L)) := by
    refine le_of_mul_le_mul_left ?_ hL
    calc _ = L * √(ε / (j + 1)) / (2 * π) * Real.exp (h0Ar (-deg (ε / (j + 1)) L)) := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  exact pow_le_pow_left₀ (by positivity) h2 2

theorem level_limit {ε : ℝ} (hε : 0 < ε) : Tendsto (level ε) atTop (𝓝 (ε / (4 * π ^ 2))) := by
  have h1 := ((rest_dies hε).const_mul (√ε / (2 * π))).pow 2
  have e : (√ε / (2 * π) * 1) ^ 2 = ε / (4 * π ^ 2) := by rw [mul_one, div_pow, Real.sq_sqrt hε.le]; ring
  rwa [e] at h1

/-- **The chance that no pair is made falls as `e^(−w · volume · time)`**, `w = ε²/(4π³) · Σ e^(−jπm²/ε)/j²`. -/
theorem none_at_all {m ε T : ℝ} (hm : 0 < m) (hε : 0 < ε) (hT : 0 < T) :
    Tendsto (fun L => quiet m ε L T / (L ^ 3 * T)) atTop (𝓝 (ε ^ 2 / (4 * π ^ 3) * ∑' j : ℕ, Real.exp (-(π * (m ^ 2 / ε) * (j + 1))) / (j + 1) ^ 2)) := by
  have hp := Real.pi_pos
  have hε' : ∀ j : ℕ, 0 < ε / ((j : ℝ) + 1) := fun j => by positivity
  have ex1 : ∀ j : ℕ, Real.exp (-(π * (m ^ 2 / (ε / (j + 1))))) = Real.exp (-(π * (m ^ 2 / ε))) ^ (j + 1) := fun j => by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; rw [div_div_eq_mul_div]; ring
  set x := Real.exp (-(π * (m ^ 2 / ε))) with hx
  have x0 : 0 < x := Real.exp_pos _
  have x1 : x < 1 := Real.exp_lt_one_iff.2 (by rw [neg_lt_zero]; positivity)
  have lim : Tendsto (fun L => ∑' j : ℕ, x ^ (j + 1) * level (ε / (j + 1)) L / (j + 1)) atTop (𝓝 (∑' j : ℕ, x ^ (j + 1) * (ε / (j + 1) / (4 * π ^ 2)) / (j + 1))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun j : ℕ => x ^ (j + 1) * (ε / (4 * π ^ 2) + 1)) ?_ (fun j => ((level_limit (hε' j)).const_mul _).div_const _) ?_
    · exact ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one x0.le x1)).mul_right _
    · filter_upwards [eventually_gt_atTop 0, (level_limit hε).eventually (gt_mem_nhds (lt_add_one (ε / (4 * π ^ 2))))] with L hL hl j
      have l0 : 0 ≤ level (ε / (j + 1)) L := sq_nonneg _
      have l1 := (level_le hε hL j).trans hl.le
      have j1 : (1 : ℝ) ≤ j + 1 := by simp
      have n0 : 0 ≤ x ^ (j + 1) * level (ε / (j + 1)) L := mul_nonneg (pow_nonneg x0.le _) l0
      rw [Real.norm_of_nonneg (div_nonneg n0 (by positivity))]
      refine (div_le_self n0 j1).trans (mul_le_mul_of_nonneg_left l1 (by positivity))
  have h1 := ((count_rate hε hT).div_const T).mul (lim.const_mul 2)
  have e : ε * T / (2 * π) / T * (2 * ∑' j : ℕ, x ^ (j + 1) * (ε / (j + 1) / (4 * π ^ 2)) / (j + 1)) = ε ^ 2 / (4 * π ^ 3) * ∑' j : ℕ, Real.exp (-(π * (m ^ 2 / ε) * (j + 1))) / (j + 1) ^ 2 := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    have : Real.exp (-(π * (m ^ 2 / ε) * (j + 1))) = x ^ (j + 1) := by rw [hx, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this]; fsr
  rw [e] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have h2 := (quiet_sum hm hε hL).mul_left 2
  have g0 : ∀ n : ℤ × ℤ, 0 ≤ 2 * -Real.log (1 - share m ε (step L n.1) (step L n.2)) := fun n => by
    have s0 : 0 < share m ε (step L n.1) (step L n.2) := Real.exp_pos _
    have := Real.log_nonpos (sub_nonneg.2 (share_lt hm hε (step L n.1) (step L n.2)).le) (by linarith)
    linarith
  have h3 : quiet m ε L T = ⌈ε * T / (2 * π) * L⌉₊ * (2 * ∑' j : ℕ, x ^ (j + 1) * (L ^ 2 * level (ε / (j + 1)) L) / (j + 1)) := by
    rw [quiet, sum_waves _ h2.summable g0, h2.tsum_eq]
    simp only [ex1]
    congr 1
    rw [list, Finset.card_image_of_injective _ fun a b h => by simpa using h, Finset.card_range]
  have h4 : ∑' j : ℕ, x ^ (j + 1) * (L ^ 2 * level (ε / (j + 1)) L) / (j + 1) = L ^ 2 * ∑' j : ℕ, x ^ (j + 1) * level (ε / (j + 1)) L / (j + 1) := by
    rw [← tsum_mul_left]; exact tsum_congr fun j => by ring
  rw [h3, h4]
  have hL' := hL.ne'
  fsr

/-- **Without mass it is `ζ(2)`.** -/
theorem no_mass (ε : ℝ) : ε ^ 2 / (4 * π ^ 3) * ∑' j : ℕ, Real.exp (-(π * ((0 : ℝ) ^ 2 / ε) * (j + 1))) / (j + 1) ^ 2 = ε ^ 2 / (24 * π) := by
  have h1 : ∑' j : ℕ, Real.exp (-(π * ((0 : ℝ) ^ 2 / ε) * (j + 1))) / ((j : ℝ) + 1) ^ 2 = π ^ 2 / 6 := by
    have h2 := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, sub_zero, Nat.cast_add, Nat.cast_one] at h2
    rw [← h2.tsum_eq]
    exact tsum_congr fun j => by simp
  have hp := Real.pi_pos.ne'
  rw [h1]; fsr

/-! ## 4. At the edge of a charged hole -/

/-- **The exponent at the edge of a charged hole.** The radius is `(C + 1)σ`, the charge `Kσ`, the field `q/r₊²`; an electron of mass `m` and charge `e` for each unit of mass feels the force `m e q/r₊²`. -/
theorem edge_exponent {σ C K e m : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C) (hK : 0 < K) (he : 0 < e) (hm : 0 < m) :
    π * (m ^ 2 / (m * e * (K * σ / ((C + 1) * σ) ^ 2))) = π * (m * ((C + 1) * σ)) / (e * (K / (C + 1))) := by
  have : 0 < C + 1 := by linarith
  fsr

/-- **Made often, or only for nothing**: the chance for one wave at the edge is at least `1/e` exactly if the radius in lengths of the electron's wave is at most `eΦ/π`. -/
theorem often_at_edge_iff {R x : ℝ} (hx : 0 < x) : Real.exp (-1) ≤ Real.exp (-(π * R / x)) ↔ R ≤ x / π := by
  rw [Real.exp_le_exp, neg_le_neg_iff, div_le_one hx, le_div_iff₀ Real.pi_pos, mul_comm]

/-- **Free is not often**: at a fixed charge times potential `x` the chance goes to zero as the hole grows. -/
theorem free_not_often {x : ℝ} (hx : 0 < x) : Tendsto (fun R => Real.exp (-(π * R / x))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ => π * R / x) atTop atTop := (tendsto_id.const_mul_atTop Real.pi_pos).atTop_div_const hx
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h1

end RH.ShrinkingPair.HowOften

end

#print axioms RH.ShrinkingPair.HowOften.share_is_chance
#print axioms RH.ShrinkingPair.HowOften.passes_iff
#print axioms RH.ShrinkingPair.HowOften.passes_count
#print axioms RH.ShrinkingPair.HowOften.across_sum
#print axioms RH.ShrinkingPair.HowOften.made_eq
#print axioms RH.ShrinkingPair.HowOften.how_often
#print axioms RH.ShrinkingPair.HowOften.none_at_all
#print axioms RH.ShrinkingPair.HowOften.no_mass
#print axioms RH.ShrinkingPair.HowOften.edge_exponent
#print axioms RH.ShrinkingPair.HowOften.often_at_edge_iff
#print axioms RH.ShrinkingPair.HowOften.free_not_often
