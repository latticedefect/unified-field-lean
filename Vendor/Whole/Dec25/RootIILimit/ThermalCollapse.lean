import Vendor.Whole.Dec25.RootIILimit.GibbsLattice
import Vendor.Whole.Dec25.RootIILimit.FlipGap

/-!
# The thermal states of the gravity lattice collapse onto the lowest state at a fixed low temperature

The Arrhenius bound, `(weight off the lowest state) ≤ (prefactor) · e^{−gap · t}`, on the levels of the Hamiltonian of `n + 1` points of the table, `t` the inverse temperature before the rate.

* **`gZ_sub_one_le`** (any list of levels with a gap `γ`): `gZ t − 1 ≤ e^{−γ(t−s)} (gZ s − 1)` for `0 < s ≤ t`. **`thermal_weight_le`**: on the lattice at every coupling and every number of points,
  with the lattice's own gap: `1 − 1/thermZ(t) ≤ e^{−gapN (t−s)} (thermZ(s) − 1)`.
* **`thermZ_one_le`**, **`thermal_weight_weak`**: for `0 ≤ ε ≤ epsStar`: `thermZ(1) ≤ K^(n+1)`, and `1 − 1/thermZ(t) ≤ e^{−gammaStar (t−1)} K^(n+1)` for `t > 0`. `gammaStar` and `K = kStar T > 1` do not
  depend on the number of points.
* **`thermZ_free`**, **`thermZ_ge_pow`**, **`thermal_weight_tendsto_one`**: the prefactor is an entropy. With no coupling `thermZ` is the `(n+1)`-th power of that of one table; at every `t > 0`
  there are a window of couplings and a `c > 1` with `c^(n+1) ≤ thermZ(t)` for all `n`; so at a fixed `t` the weight off the lowest state tends to `1`, and a bound at fixed `t` uniform in the number
  of points is false. `free_weight_tendsto_one`: with no coupling.
* **`gowdy_arrhenius`**, **`thermal_collapse`**: on the Gowdy lattice, with its rate `ħZ(n+1)/2L` and `Z ≥ z > 0`, a state thermal at the temperature `ϑ` has flipped with probability at most
  `e^γ · exp(−(n+1)(γ ħz/(2Lϑ) − log K))`, `γ = gammaStar`, at late times. Below `thetaStar = γ ħz/(2L log K)` this is `C e^{−δ(n+1)}`, `δ > 0`.
* **`thermal_states_one_line`**: there, thermal states exist in the form domain at every number of points, and any two sequences of them have flips tending to `0` and overlap tending to `1`.

**What it says in plain words.** Each point adds at most a fixed entropy, and the rate multiplies the gap by the number of points. Below a fixed temperature the gap wins, and
the thermal state becomes the lowest state exponentially fast in the number of points; at a temperature that grows like the number of points (a fixed `t`) the entropy wins and the lowest state is
lost. So with `Z` bounded below the thermal vectors of these lattices at a fixed low temperature and one fixed late time approach the lowest state (a statement about sequences of thermal vectors, not about a constructed limit theory). This is the tension of `flips_vanish` (`FlipGap.lean`: bounded heat, no flips) and of
`split_no_small_heat` (`SplitHeat.lean`), reached from the thermal side.

**What it does not say.** Nothing about the states made by insertions, which are not thermal. Nothing where `Z → 0`: there the coupling `e^{−2τ}/(ħZ)²` leaves the window `ε ≤ epsStar` and the rate per
point goes to `0`. Nothing about temperatures between `thetaStar` and those that grow like `n`: `thetaStar` is where this bound stops, not a transition that has been located. No dynamics: nothing
brings a state to thermal probabilities. The states are pure states with the thermal probabilities, as in `exists_thermal_state`.

**How thin.** `gZ_sub_one_le` holds for any list of levels with a gap. The content is the gap uniform in the number of points (`CircleBox.gap_small`, the theorem behind `weakGap`), the bound of the
prefactor by a power, and the factor `n + 1` of the rate. In the units of the Gowdy lattice the gap itself grows like `n + 1`, that is like one over the spacing; that is why the temperature is beaten.
Not vacuous: the thermal states exist, and `K > 1`, so `thetaStar` is a true finite temperature.

Used by name: `Levels`, `gZ`, `hasSum_gZ`, `hasSum_gW` (`GibbsSum.lean`), `levN`, `levW`, `thermZ`, `thermW`, `levels_lattice`, `thermZ_eq`, `one_le_thermZ`, `exists_thermal_state`, `thermal_flipProb`
(`GibbsLattice.lean`), `overlap_of_flips` (`FlipGap.lean`), `gapN` (`SeedGap.lean`), `flipProb`, `flipProb_nonneg`, `hasSum_norm_sq` (`FlipHeat.lean`), `gap_small` (`CircleBox/SpaceGap.lean`), `tableZ`, `circleZ`,
`circleZ_zero`, `circleZ_le`, `circleZ_ge`, `circleZ_pos` (`CircleBox/CircleTrace.lean`), `e0`, `zero_levels`, `tableZ_ge`, `cTable`, `epsStar`, `gammaStar` (`CircleBox/SmallCoupling.lean`), `lamN_mono`,
`lamN_bounds` (`ManyPoints/Coupled.lean`, `ManyPoints/Lattice.lean`), `gRen_eps`, `gRen_rate` (`Root/Lattice.lean`, `Root/LatticeFlow.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Set Filter RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit.Gibbs

open scoped Topology InnerProductSpace

/-! ## 1. Any list of levels with a gap -/

/-- **The Arrhenius factor of a list of levels.** If every level but the lowest is at least `γ` high, then from the inverse temperature `s` to a later one `t` the thermal sum over the levels
above the lowest one falls by at least the factor `e^{−γ(t−s)}`. The prefactor is that sum at `s`; there is no form without `s`, because the list is infinite. -/
theorem gZ_sub_one_le {e : ℕ → ℝ} (he : Levels e) {γ s t : ℝ} (hγ : ∀ k, k ≠ 0 → γ ≤ e k) (hs : 0 < s) (hst : s ≤ t) :
    gZ e t - 1 ≤ Real.exp (-(γ * (t - s))) * (gZ e s - 1) := by
  have key : ∀ r, 0 < r → HasSum (fun k => Real.exp (-(r * e (k + 1)))) (gZ e r - 1) := fun r hr => by
    have h := (hasSum_nat_add_iff' (f := fun k => Real.exp (-(r * e k))) 1).2 (hasSum_gZ he hr)
    rwa [Finset.range_one, Finset.sum_singleton, he.zero, mul_zero, neg_zero, Real.exp_zero] at h
  refine hasSum_le (fun k => ?_) (key t (hs.trans_le hst)) ((key s hs).mul_left _)
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left (hγ (k + 1) k.succ_ne_zero) (sub_nonneg.2 hst)]

/-- For a number `Z ≥ 1`: `1 − 1/Z ≤ Z − 1`. -/
theorem one_sub_inv_le {Z : ℝ} (h : 1 ≤ Z) : 1 - 1 / Z ≤ Z - 1 := by
  have h0 : 0 < Z := one_pos.trans_le h
  have h1 : 1 - 1 / Z = (Z - 1) / Z := by field_simp
  rw [h1]
  exact div_le_self (sub_nonneg.2 h) h

variable {κ : Type*} (T : WaveSystem κ) (n : ℕ)

/-! ## 2. The lattice at every coupling, with its own gap -/

theorem gapN_le_levN {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) (hk : k ≠ 0) : gapN T n ε ≤ levN T n ε k :=
  sub_le_sub_right (lamN_mono T (n + 1) hε (Nat.one_le_iff_ne_zero.2 hk)) _

/-- **The Arrhenius bound on the lattice, at every coupling and number of points**: the thermal weight off the lowest level at `t` is at most `e^{−gap·(t−s)}` times the thermal sum over the
levels above the lowest one at `s ≤ t`. -/
theorem thermal_weight_le {ε : ℝ} (hε : 0 ≤ ε) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    1 - 1 / thermZ T n ε t ≤ Real.exp (-(gapN T n ε * (t - s))) * (thermZ T n ε s - 1) :=
  (one_sub_inv_le (one_le_thermZ T n hε (hs.trans_le hst))).trans
    (gZ_sub_one_le (levels_lattice T n hε) (gapN_le_levN T n hε) hs hst)

/-- The thermal sum falls with `t`. -/
theorem thermZ_anti {ε : ℝ} (hε : 0 ≤ ε) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : thermZ T n ε t ≤ thermZ T n ε s := by
  have h := gZ_sub_one_le (levels_lattice T n hε) (γ := 0) (fun k _ => (levels_lattice T n hε).nonneg k) hs hst
  rw [zero_mul, neg_zero, Real.exp_zero, one_mul] at h
  exact (sub_le_sub_iff_right 1).1 h

/-- The thermal sum is more than `1`: there are levels above the lowest one. -/
theorem one_lt_thermZ {ε : ℝ} (hε : 0 ≤ ε) {t : ℝ} (ht : 0 < t) : 1 < thermZ T n ε t := by
  have he := levels_lattice T n hε
  have h := (hasSum_gZ he ht).summable.sum_le_tsum (Finset.range 2) fun k _ => (Real.exp_pos _).le
  rw [Finset.sum_range_succ, Finset.sum_range_one, he.zero, mul_zero, neg_zero, Real.exp_zero] at h
  exact (lt_add_of_pos_right 1 (Real.exp_pos _)).trans_le h

/-! ## 3. The prefactor at weak coupling: one factor for each point -/

/-- The factor of each point in the prefactor: the weight of one table at `t = 1` over that of its lowest state, and the rise of the lowest level by the coupling. -/
def kStar : ℝ := CircleBox.cTable T * Real.exp (CircleBox.epsStar T * CircleBox.e0 T / Real.pi ^ 2)

/-- The thermal sum of one table: its partition function with the lowest level taken out. -/
theorem thermZ_table {t : ℝ} (ht : 0 < t) : thermZ T 0 0 t = CircleBox.tableZ T t * Real.exp (t * CircleBox.e0 T) := by
  rw [thermZ_eq T 0 le_rfl ht, CircleBox.circleZ_zero T (0 + 1) ht]
  exact congrArg (· * _) (pow_one _)

/-- `cTable` is the thermal sum of one table at `t = 1`. -/
theorem thermZ_one_table : thermZ T 0 0 1 = CircleBox.cTable T := by
  rw [thermZ_table T one_pos, one_mul, CircleBox.cTable]

theorem one_lt_kStar : 1 < kStar T := by
  have h1 : 1 < CircleBox.cTable T := by rw [← thermZ_one_table]; exact one_lt_thermZ T 0 le_rfl one_pos
  have h2 : 1 ≤ Real.exp (CircleBox.epsStar T * CircleBox.e0 T / Real.pi ^ 2) :=
    Real.one_le_exp (div_nonneg (mul_nonneg (CircleBox.epsStar_pos T).le (CircleBox.e0_pos T).le) (sq_nonneg _))
  exact h1.trans_le (le_mul_of_one_le_right (one_pos.trans h1).le h2)

/-- **The prefactor grows at most like a power of the number of points**: `thermZ(1) ≤ K^(n+1)` in the whole weak window. -/
theorem thermZ_one_le {ε : ℝ} (hε : 0 ≤ ε) (h : ε ≤ CircleBox.epsStar T) : thermZ T n ε 1 ≤ kStar T ^ (n + 1) := by
  have he0 := CircleBox.e0_pos T
  have h1 := CircleBox.circleZ_le T (n + 1) hε one_pos
  have h2 := (lamN_bounds T (n + 1) le_rfl hε 0).2
  rw [sub_zero, (CircleBox.zero_levels T (n + 1)).1] at h2
  have h0 : 0 ≤ CircleBox.tableZ T 1 := (Real.exp_pos _).le.trans (CircleBox.tableZ_ge T one_pos)
  have h3 : lamN T (n + 1) 0 ε ≤ ((n + 1 : ℕ) : ℝ) * (CircleBox.e0 T + CircleBox.epsStar T * CircleBox.e0 T / Real.pi ^ 2) := by
    refine h2.trans ?_
    have h4 : 1 / Real.pi ^ 2 * ε ≤ 1 / Real.pi ^ 2 * CircleBox.epsStar T := mul_le_mul_of_nonneg_left h (by positivity)
    have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ) * CircleBox.e0 T)
    have h6 : ((n + 1 : ℕ) : ℝ) * (CircleBox.e0 T + CircleBox.epsStar T * CircleBox.e0 T / Real.pi ^ 2) =
        ((n + 1 : ℕ) : ℝ) * CircleBox.e0 T + 1 / Real.pi ^ 2 * CircleBox.epsStar T * (((n + 1 : ℕ) : ℝ) * CircleBox.e0 T) := by ring
    rw [h6]; linarith
  rw [thermZ_eq T n hε one_pos, one_mul]
  refine (mul_le_mul h1 (Real.exp_le_exp.2 h3) (Real.exp_pos _).le (pow_nonneg h0 _)).trans (le_of_eq ?_)
  rw [Real.exp_nat_mul, Real.exp_add, ← mul_pow, kStar, CircleBox.cTable, mul_assoc]

/-- **The Arrhenius bound at weak coupling, with constants that do not see the number of points but for the power**: activation energy `gammaStar T`, prefactor `K^(n+1)`. -/
theorem thermal_weight_weak {ε : ℝ} (hε : 0 ≤ ε) (h : ε ≤ CircleBox.epsStar T) {t : ℝ} (ht : 0 < t) :
    1 - 1 / thermZ T n ε t ≤ Real.exp (-(CircleBox.gammaStar T * (t - 1))) * kStar T ^ (n + 1) := by
  have hK := one_lt_kStar T
  have hg := CircleBox.gammaStar_pos T
  rcases le_total 1 t with h1 | h1
  · refine (one_sub_inv_le (one_le_thermZ T n hε ht)).trans ?_
    refine (gZ_sub_one_le (levels_lattice T n hε) (γ := CircleBox.gammaStar T)
      (fun k hk => (CircleBox.gap_small T hε h (n + 1)).trans (gapN_le_levN T n hε k hk)) one_pos h1).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have := thermZ_one_le T n hε h
    rw [thermZ] at this
    linarith
  · have h2 : 0 < 1 / thermZ T n ε t := one_div_pos.2 (one_pos.trans_le (one_le_thermZ T n hε ht))
    have h3 : 1 ≤ Real.exp (-(CircleBox.gammaStar T * (t - 1))) := Real.one_le_exp (by nlinarith)
    have h4 : 1 ≤ kStar T ^ (n + 1) := one_le_pow₀ hK.le
    nlinarith

/-! ## 4. The prefactor is an entropy -/

/-- **With no coupling the thermal sum is a power**: that of one table, to the number of points. -/
theorem thermZ_free {t : ℝ} (ht : 0 < t) : thermZ T n 0 t = thermZ T 0 0 t ^ (n + 1) := by
  rw [thermZ_eq T n le_rfl ht, thermZ_eq T 0 le_rfl ht, CircleBox.circleZ_zero T (n + 1) ht, CircleBox.circleZ_zero T (0 + 1) ht,
    (CircleBox.zero_levels T (n + 1)).1, (CircleBox.zero_levels T (0 + 1)).1, mul_pow, ← Real.exp_nat_mul, ← pow_mul]
  congr 2
  · ring
  · push_cast; ring

/-- **At a fixed inverse temperature the thermal sum grows at least like a power of the number of points**, at every coupling below a bound that depends on `t` and not on the number of
points. -/
theorem thermZ_ge_pow {t : ℝ} (ht : 0 < t) : ∃ ε₁ c : ℝ, 0 < ε₁ ∧ 1 < c ∧ ∀ (n : ℕ) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ → c ^ (n + 1) ≤ thermZ T n ε t := by
  have he0 := CircleBox.e0_pos T
  have hpi : 0 < Real.pi ^ 2 := by positivity
  set a := thermZ T 0 0 (2 * t) with ha
  have ha1 : 1 < a := one_lt_thermZ T 0 le_rfl (by linarith)
  have hl : 0 < Real.log a := Real.log_pos ha1
  refine ⟨min (Real.pi ^ 2) (Real.pi ^ 2 * Real.log a / (2 * t * CircleBox.e0 T)), Real.exp (Real.log a / 2), lt_min hpi (by positivity),
    Real.one_lt_exp_iff.2 (half_pos hl), fun n ε hε h => ?_⟩
  have h1 : ε / Real.pi ^ 2 ≤ 1 := (div_le_one hpi).2 (h.trans (min_le_left _ _))
  have h2 : t * (ε / Real.pi ^ 2) * CircleBox.e0 T ≤ Real.log a / 2 := by
    have h3 := (le_div_iff₀ (by positivity)).1 (h.trans (min_le_right _ _))
    rw [show t * (ε / Real.pi ^ 2) * CircleBox.e0 T = ε * (2 * t * CircleBox.e0 T) / (2 * Real.pi ^ 2) by field_simp, div_le_iff₀ (by positivity)]
    linarith
  set t' := t * (1 + ε / Real.pi ^ 2) with ht'
  have h0 : 0 ≤ ε / Real.pi ^ 2 := by positivity
  have ht0 : 0 < t' := by positivity
  have h4 : a ≤ thermZ T 0 0 t' := thermZ_anti T 0 le_rfl ht0 (by rw [ht']; nlinarith)
  have h5 : thermZ T 0 0 t' = CircleBox.tableZ T t' * Real.exp (t' * CircleBox.e0 T) := thermZ_table T ht0
  have h6 := CircleBox.circleZ_ge T (n + 1) hε ht
  have h7 : Real.exp (((n + 1 : ℕ) : ℝ) * (t * CircleBox.e0 T)) ≤ Real.exp (t * lamN T (n + 1) 0 ε) := by
    refine Real.exp_le_exp.2 ?_
    have h8 := (lamN_bounds T (n + 1) le_rfl hε 0).1
    rw [(CircleBox.zero_levels T (n + 1)).1] at h8
    nlinarith [mul_le_mul_of_nonneg_left h8 ht.le]
  have h9 : Real.exp (Real.log a / 2) ≤ CircleBox.tableZ T t' * Real.exp (t * CircleBox.e0 T) := by
    have e1 : CircleBox.tableZ T t' * Real.exp (t * CircleBox.e0 T) = thermZ T 0 0 t' * Real.exp (-(t * (ε / Real.pi ^ 2) * CircleBox.e0 T)) := by
      rw [h5, mul_assoc, ← Real.exp_add]; congr 2; rw [ht']; ring
    rw [e1]
    calc Real.exp (Real.log a / 2) = a * Real.exp (-(Real.log a / 2)) := by
          nth_rw 2 [← Real.exp_log (one_pos.trans ha1)]
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul h4 (Real.exp_le_exp.2 (neg_le_neg h2)) (Real.exp_pos _).le ((one_pos.trans ha1).le.trans h4)
  rw [thermZ_eq T n hε ht]
  refine (pow_le_pow_left₀ (Real.exp_pos _).le h9 (n + 1)).trans ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  exact mul_le_mul h6 h7 (Real.exp_pos _).le (CircleBox.circleZ_pos T (n + 1) hε ht).le

/-- **At a fixed inverse temperature the lowest state is lost as the number of points grows**: whatever the couplings `ε n`, in a window fixed by `t`, the thermal weight off the lowest level tends
to `1`. So no Arrhenius bound at fixed `t` is uniform in the number of points: the prefactor is an entropy. -/
theorem thermal_weight_tendsto_one {t : ℝ} (ht : 0 < t) : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℕ → ℝ, (∀ n, 0 ≤ ε n) → (∀ n, ε n ≤ ε₁) →
    Tendsto (fun n => 1 - 1 / thermZ T n (ε n) t) atTop (𝓝 1) := by
  obtain ⟨ε₁, c, h0, hc, h⟩ := thermZ_ge_pow T ht
  refine ⟨ε₁, h0, fun ε h1 h2 => ?_⟩
  have h3 : Tendsto (fun n => thermZ T n (ε n) t) atTop atTop :=
    tendsto_atTop_mono (fun n => h n (ε n) (h1 n) (h2 n)) ((tendsto_pow_atTop_atTop_of_one_lt hc).comp (tendsto_add_atTop_nat 1))
  have h4 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h3
  simpa using h4.const_sub 1

/-- The same with no coupling at all, at every `t > 0`. -/
theorem free_weight_tendsto_one {t : ℝ} (ht : 0 < t) : Tendsto (fun n => 1 - 1 / thermZ T n 0 t) atTop (𝓝 1) := by
  obtain ⟨ε₁, h0, h⟩ := thermal_weight_tendsto_one T ht
  exact h (fun _ => 0) (fun _ => le_rfl) fun _ => h0.le

/-! ## 5. The Gowdy lattice: the rate pays for the entropy below a fixed temperature -/

/-- A state with the thermal probabilities has norm `1`. -/
theorem norm_of_thermal {ε : ℝ} (hε : 0 ≤ ε) {t : ℝ} (ht : 0 < t) {x : HN (n + 1)} (hx : ∀ k, levW T n hε x k = thermW T n ε t k) : ‖x‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
    ((hasSum_norm_sq T n hε x).unique ((hasSum_gW (levels_lattice T n hε) ht).congr_fun hx))

section gowdy

variable {L : ℝ} {Z : ℝ → ℕ → ℝ} {ħ z : ℝ} (hħ : 0 < ħ) (hz0 : 0 < z) (hz : ∀ n, z ≤ Z ħ n) (hL : 0 < L)

/-- The temperature below which the rate pays for the entropy: `gammaStar · ħz / (2L log K)`. -/
def thetaStar (T : WaveSystem κ) (L ħ z : ℝ) : ℝ := CircleBox.gammaStar T * (ħ * z) / (2 * L * Real.log (kStar T))

include hħ hz0 hL

theorem thetaStar_pos : 0 < thetaStar T L ħ z := by
  have := CircleBox.gammaStar_pos T
  have := Real.log_pos (one_lt_kStar T)
  unfold thetaStar; positivity

/-- Below `thetaStar` the activation energy per point exceeds the entropy per point. -/
theorem margin_pos {ϑ : ℝ} (hϑ : 0 < ϑ) (h : ϑ < thetaStar T L ħ z) :
    0 < CircleBox.gammaStar T * (ħ * z / (2 * L * ϑ)) - Real.log (kStar T) := by
  have hl := Real.log_pos (one_lt_kStar T)
  rw [thetaStar, lt_div_iff₀ (by positivity)] at h
  rw [sub_pos, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
  linarith

include hz

theorem rate_div_pos {ϑ : ℝ} (hϑ : 0 < ϑ) (n : ℕ) (τ : ℝ) : 0 < rate L (gRen Z ħ) (cCl ħ) n τ / ϑ := by
  have hp : 0 < ħ * Z ħ n := mul_pos hħ (hz0.trans_le (hz n))
  rw [gRen_rate n hp hL]; positivity

/-- **The Arrhenius bound on the Gowdy lattice.** With `Z ≥ z > 0`, at a time `τ` with `e^{−2τ}/(ħz)² ≤ epsStar`, a state thermal at the temperature `ϑ` for the Hamiltonian with its rate
`ħZ(n+1)/2L` is off the lowest state with probability at most `e^{γ} · exp(−(n+1)(γ ħz/(2Lϑ) − log K))`, `γ = gammaStar T`. -/
theorem gowdy_arrhenius {ϑ : ℝ} (hϑ : 0 < ϑ) {τ : ℝ} (hτ : Real.exp (-2 * τ) / (ħ * z) ^ 2 ≤ CircleBox.epsStar T) (n : ℕ) {x : HN (n + 1)}
    (hx : ∀ k, levW T n (eps_nonneg (gRen Z ħ) n τ) x k = thermW T n (eps (gRen Z ħ) n τ) (rate L (gRen Z ħ) (cCl ħ) n τ / ϑ) k) :
    flipProb T n (eps_nonneg (gRen Z ħ) n τ) x ≤ Real.exp (CircleBox.gammaStar T) *
      Real.exp (-(((n : ℝ) + 1) * (CircleBox.gammaStar T * (ħ * z / (2 * L * ϑ)) - Real.log (kStar T)))) := by
  have hp : 0 < ħ * Z ħ n := mul_pos hħ (hz0.trans_le (hz n))
  have hK := one_pos.trans (one_lt_kStar T)
  have ht := rate_div_pos hħ hz0 hz hL hϑ n τ
  have hε : eps (gRen Z ħ) n τ ≤ CircleBox.epsStar T := by
    rw [gRen_eps n hp.le]
    refine le_trans (div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) ?_) hτ
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hz n) hħ.le) 2
  have h1 : ħ * z / (2 * L * ϑ) * ((n : ℝ) + 1) ≤ rate L (gRen Z ħ) (cCl ħ) n τ / ϑ := by
    rw [gRen_rate n hp hL, div_div, div_mul_eq_mul_div]
    have := hz n
    gcongr
  rw [thermal_flipProb T n _ ht hx]
  refine (thermal_weight_weak T n (eps_nonneg _ _ _) hε ht).trans ?_
  have h2 : kStar T ^ (n + 1) = Real.exp (((n : ℝ) + 1) * Real.log (kStar T)) := by
    rw [← Nat.cast_add_one, Real.exp_nat_mul, Real.exp_log hK]
  rw [h2, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left h1 (CircleBox.gammaStar_pos T).le]

/-- **The thermal states of the lattice collapse onto the lowest state.** With `Z` bounded below there are a temperature `ϑ₀ > 0` and a time `T0` such that at every temperature `ϑ < ϑ₀`, with
constants `C` and `δ > 0` that do not depend on the time or the number of points, at every time `τ ≥ T0` and every number of points, a state thermal at `ϑ` is off the lowest state with probability at most
`C e^{−δ(n+1)}`. -/
theorem thermal_collapse : ∃ ϑ₀ T0 : ℝ, 0 < ϑ₀ ∧ ∀ ϑ, 0 < ϑ → ϑ < ϑ₀ → ∃ C δ : ℝ, 0 < δ ∧ ∀ τ, T0 ≤ τ → ∀ (n : ℕ) (x : HN (n + 1)),
    (∀ k, levW T n (eps_nonneg (gRen Z ħ) n τ) x k = thermW T n (eps (gRen Z ħ) n τ) (rate L (gRen Z ħ) (cCl ħ) n τ / ϑ) k) →
      flipProb T n (eps_nonneg (gRen Z ħ) n τ) x ≤ C * Real.exp (-(δ * ((n : ℝ) + 1))) := by
  have ht : Tendsto (fun τ : ℝ => Real.exp (-2 * τ) / (ħ * z) ^ 2) atTop (𝓝 (0 / (ħ * z) ^ 2)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).div_const _
  rw [zero_div] at ht
  obtain ⟨T0, hT0⟩ := eventually_atTop.1 (ht.eventually_le_const (CircleBox.epsStar_pos T))
  refine ⟨thetaStar T L ħ z, T0, thetaStar_pos T hħ hz0 hL, fun ϑ h0 h1 => ⟨Real.exp (CircleBox.gammaStar T), _, margin_pos T hħ hz0 hL h0 h1, fun τ hτ n x hx => ?_⟩⟩
  have := gowdy_arrhenius T hħ hz0 hz hL h0 (hT0 τ hτ) n hx
  rwa [mul_comm ((n : ℝ) + 1)] at this

/-- **At a fixed low temperature only the lowest state is left in the limit.** At every temperature `ϑ < ϑ₀` and every time `τ ≥ T0`: there are thermal states in the form domain at every number of
points, and for any two sequences of thermal states the probability of having flipped tends to `0` and the overlap tends to `1` in absolute value. -/
theorem thermal_states_one_line : ∃ ϑ₀ T0 : ℝ, 0 < ϑ₀ ∧ ∀ ϑ, 0 < ϑ → ϑ < ϑ₀ → ∀ τ, T0 ≤ τ →
    let Th : ∀ n, HN (n + 1) → Prop := fun n x =>
      ∀ k, levW T n (eps_nonneg (gRen Z ħ) n τ) x k = thermW T n (eps (gRen Z ħ) n τ) (rate L (gRen Z ħ) (cCl ħ) n τ / ϑ) k
    (∀ n, ∃ q : QN (n + 1), ‖embN (n + 1) q‖ = 1 ∧ Th n (embN (n + 1) q)) ∧
    ∀ x y : ∀ n, HN (n + 1), (∀ n, Th n (x n)) → (∀ n, Th n (y n)) →
      Tendsto (fun n => flipProb T n (eps_nonneg (gRen Z ħ) n τ) (x n)) atTop (𝓝 0) ∧ Tendsto (fun n => ‖⟪x n, y n⟫_ℂ‖) atTop (𝓝 1) := by
  obtain ⟨ϑ₀, T0, h0, h⟩ := thermal_collapse T hħ hz0 hz hL
  refine ⟨ϑ₀, T0, h0, fun ϑ h1 h2 τ hτ => ?_⟩
  intro Th
  have ht := fun n => rate_div_pos hħ hz0 hz hL h1 n τ
  obtain ⟨C, δ, hδ, hC⟩ := h ϑ h1 h2
  have nx : ∀ x : ∀ n, HN (n + 1), (∀ n, Th n (x n)) → ∀ n, ‖x n‖ = 1 := fun x hx n => norm_of_thermal T n _ (ht n) (hx n)
  have hlim : Tendsto (fun n : ℕ => C * Real.exp (-(δ * ((n : ℝ) + 1)))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => δ * ((n : ℝ) + 1)) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop hδ
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h3).const_mul C
  have hf : ∀ x : ∀ n, HN (n + 1), (∀ n, Th n (x n)) → Tendsto (fun n => flipProb T n (eps_nonneg (gRen Z ħ) n τ) (x n)) atTop (𝓝 0) := fun x hx =>
    squeeze_zero (fun n => flipProb_nonneg T _ (nx x hx n)) (fun n => hC τ hτ n (x n) (hx n)) hlim
  refine ⟨fun n => ?_, fun x y hx hy => ⟨hf x hx, ?_⟩⟩
  · obtain ⟨q, hq, hq1, -⟩ := exists_thermal_state T n (eps_nonneg (gRen Z ħ) n τ) (ht n)
    exact ⟨q, hq, hq1⟩
  · have a := hf x hx
    have b := hf y hy
    have hl := (((a.const_sub 1).sqrt).mul ((b.const_sub 1).sqrt)).sub (a.sqrt.mul b.sqrt)
    simp only [sub_zero, Real.sqrt_one, mul_one, Real.sqrt_zero, mul_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds (fun n => overlap_of_flips (T := T) _ (nx x hx n) (nx y hy n)) fun n => ?_
    have := norm_inner_le_norm (𝕜 := ℂ) (x n) (y n)
    rwa [nx x hx n, nx y hy n, one_mul] at this

end gowdy

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.gZ_sub_one_le
#print axioms RH.GravityLaw.RootIILimit.thermal_weight_le
#print axioms RH.GravityLaw.RootIILimit.one_lt_kStar
#print axioms RH.GravityLaw.RootIILimit.thermZ_one_le
#print axioms RH.GravityLaw.RootIILimit.thermal_weight_weak
#print axioms RH.GravityLaw.RootIILimit.thermZ_free
#print axioms RH.GravityLaw.RootIILimit.thermZ_ge_pow
#print axioms RH.GravityLaw.RootIILimit.thermal_weight_tendsto_one
#print axioms RH.GravityLaw.RootIILimit.free_weight_tendsto_one
#print axioms RH.GravityLaw.RootIILimit.gowdy_arrhenius
#print axioms RH.GravityLaw.RootIILimit.thermal_collapse
#print axioms RH.GravityLaw.RootIILimit.thermal_states_one_line
