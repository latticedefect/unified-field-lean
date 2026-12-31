import Vendor.Whole.Dec29.TwistedTorus.Limit
import Vendor.Whole.Dec30.FiveProved.CentreHeat

/-!
# The cost of a twist at weak coupling: a power of `β` for SU(2), a sheet of action for its centre

Follow-up to `CentreHeat.lean` (join 554), on the same day: attack the SU(2) comparison at a fixed box. Join 555.

**Used by name.** `RH.TwistedTorus.bg` (the flat twisted field of the box `t × a × l × l`, `i` on the wall of the third
direction and `j` on the wall of the fourth), `Bg.sigZ_eq`, **`box_limit`** (the twisted box at weak coupling is one over
the determinant `detB`), `detB_pos`, `gam`, `gam_pos`, `gam_le`, `compact_integrable` (`Vendor/Whole/Dec29/TwistedTorus/`);
`RH.ToricCode.sigZ`, `sigAct`, `plaq4` (`FluxSwap.lean`); `RH.TransferOperator.plaq_nonneg`; `RH.CentreHeat.W`, `tw`,
`flat`, `W_tw_le`, `W_zero_ge`, `W_pos`, `one_le_card_flat`.

**What is here.**
* `zTw`, `zUn`: Wilson's SU(2) theory on the box `t × a × l × l` with the twist of `bg` and without. `zUn_pos`,
  **`zUn_le_one`** (the action is a sum of nonnegative plaquette terms and Haar measure has mass one).
* **`zTw_lower`**: `β^{6N} Z_tw(β) ≥ c > 0` at large `β`, `N` the number of sites, from `box_limit` and `gam β ≤ gam 1`.
  **`twR_lower`**: the twisted ratio `Z_tw/Z ≥ c β^{−6N}`. **`twist_cost_su2`**: `log (Z/Z_tw) ≤ 6N log β + C`.
* **`twist_cost_centre`**: for the centre `ℤ/2` on every box, at every `β ≥ 0`,
  `log (Z/Z_tw) ≥ 2β m₂m₃ − log (m₀m₁ + #configurations)`, from `CentreHeat`'s bounds.

**What it teaches.** The mechanism of `heat_fails_centre` cannot run for SU(2). The centre pays for its twist with a
sheet of action, `2β` times the transverse area, so a shortfall of the step's coupling (`β' = 4β − log 2`) is multiplied
by that area. SU(2) pays at most `6N log β`, because a twisted flat field exists (the anticommuting `i`, `j`), and the
step's shortfall in the quadratic coupling (`RH.CurvatureBite.peak_step_sharp`: `K ↦ K − K/(4(K + 2))`, so `K − ¼`
at weak coupling) enters the log only at relative order `1/β`. The claim of join 554 that the SU(2) twist costs a
determinant and not an area is proved here on the boxes `t × a × l × l`. The twist of `bg` sits at the walls; moving it
to the place `(0, 0)` gives `RH.TwistBondMove.boxWTw (wilson 2) q₂₃ hooft t a l l`. That move is proved for the plane
`(0, 1)` (`RH.TwistJoin.boxWTw_wilson_place_eq`); the plane `(2, 3)` needs the same change of variables, not written.

**The SU(2) comparison at a fixed box, and why it is not the open input** (on paper). The plain box at weak coupling is
not of Laplace type. Its flat fields are the commuting holonomies, a family of dimension four. Near the trivial field
the constant modes give the SU(2) bosonic Yang–Mills integral in four dimensions, `∫ exp(−Σ_{μ<ν} |[X_μ, X_ν]|²)` over
`su(2)⁴`, which diverges logarithmically (convergent only from five dimensions on; Krauth–Staudacher 1998,
Austing–Wheater 2001). With the compact group cutting it off, `Z ≈ C β^{−(3L−3N−3)/2}(¼ log β + B)` (`L` links, `N`
sites), while `Z_tw ≈ C_tw β^{−(3L−3N)/2}` (`box_limit`). So `Z_tw/Z ≈ A(box) β^{−3/2}/log β`, and both the fine and the
coarse box behave this way. At the Gaussian level every plaquette weight is its quadratic coefficient times one lattice
form, and the coarse coefficient is the fine one less `O(1)`. So at a fixed box `twLoss − loss → log A(box) − log A(2·box)`:
the same Gaussian constant at two lattice spacings in one physical box. This is a lattice artifact of relative size `O(n⁻²)`
for side `n`. It does not see the step's `¼` against the running's `0.2575`, an effect of relative order `1/β`, which wins
only where `β ≲ n²`. The chain from the passage runs there: its boxes are `2^{K−1−i} L` with `K ≈ 4β` steps. So the
fixed-box limit cannot settle `twLoss ≤ loss` in either direction. Join 554 said the fixed-box comparison carried to the
scaling region is the open input; the correction is that only the region `β ≲ n²` matters.

**Triviality check.** `zTw_lower` is `box_limit` with the factor `gam β ≤ gam 1`; `zUn_le_one` is a probability measure
and a nonnegative action; `twist_cost_centre` is `CentreHeat.W_tw_le` and `W_zero_ge` in logarithms. The content is the
contrast, linear against logarithmic, between the centre and the group.
-/

noncomputable section

namespace RH.TwistCost

open MeasureTheory Filter Topology Real StatementsV3 RH.TransferOperator RH.OneBox RH.ToricCode RH.TwistedTorus

/-! ## SU(2): the twist costs at most a power of `β` -/

section SU2

variable (t a l : ℕ) [NeZero t] [NeZero a] [NeZero l]

/-- Wilson's SU(2) theory on the box `t × a × l × l` with one unit of 't Hooft twist in the plane of the two sides `l`
(`RH.TwistedTorus.bg`). -/
def zTw (β : ℝ) : ℝ := sigZ (fun μ => (bg t a l).τ μ) (bg t a l).s β

/-- The same box with no twist. -/
def zUn (β : ℝ) : ℝ := sigZ (fun μ => (bg t a l).τ μ) (fun _ _ _ => (1 : SUN 2)) β

theorem sigAct_nonneg' (s : BX t a l → Fin 4 → Fin 4 → SUN 2) (U : Lk (BX t a l)) :
    0 ≤ sigAct (fun μ => (bg t a l).τ μ) s U := by
  unfold sigAct
  exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => plaq_nonneg 2 _

theorem continuous_sigAct' (s : BX t a l → Fin 4 → Fin 4 → SUN 2) :
    Continuous (sigAct (fun μ => (bg t a l).τ μ) s) := by
  unfold sigAct plaq4
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ => ?_
  exact (continuous_plaq 2).comp (by fun_prop)

theorem zUn_pos (β : ℝ) : 0 < zUn t a l β := by
  unfold zUn sigZ
  have hc := continuous_sigAct' t a l (fun _ _ _ => (1 : SUN 2))
  exact integral_exp_pos (compact_integrable (by fun_prop))

theorem zUn_le_one {β : ℝ} (hβ : 0 ≤ β) : zUn t a l β ≤ 1 := by
  unfold zUn sigZ
  have hb : ∀ U, ‖Real.exp (-(β * sigAct (fun μ => (bg t a l).τ μ) (fun _ _ _ => (1 : SUN 2)) U))‖ ≤ 1 := by
    intro U
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have := sigAct_nonneg' t a l (fun _ _ _ => (1 : SUN 2)) U
    nlinarith
  refine (le_abs_self _).trans ?_
  have h := norm_integral_le_of_norm_le_const
    (μ := Measure.pi fun _ : BX t a l => Measure.pi fun _ : Fin 4 => sunHaar 2) (ae_of_all _ hb)
  simpa using h

/-- **The twisted box decays at most like a power of `β`**: from the determinant of `RH.TwistedTorus.box_limit`,
`β^{6N} Z_tw(β)` stays above a positive constant at large `β`, `N` the number of sites. -/
theorem zTw_lower : ∃ c > 0, ∀ᶠ β in atTop, c ≤ β ^ (6 * Fintype.card (BX t a l)) * zTw t a l β := by
  set N := Fintype.card (BX t a l) with hN
  set L := 2 * (√(2 * π) ^ 12) ^ N / detB t a l with hL
  have hL0 : 0 < L := by
    have := detB_pos (t := t) (a := a) (l := l)
    have : 0 < √(2 * π) := sqrt_pos.2 (by positivity)
    positivity
  have hg1 := gam_pos (show (0 : ℝ) < 1 by norm_num)
  refine ⟨L / 2 / gam 1 ^ (3 * N), by positivity, ?_⟩
  have hev := (box_limit (t := t) (a := a) (l := l)).eventually (lt_mem_nhds (half_lt_self hL0))
  filter_upwards [hev, eventually_ge_atTop 1] with β hβ hβ1
  have hβ0 : 0 < β := by linarith
  rw [zTw, (bg t a l).sigZ_eq β]
  set I := ∫ u, exp (-(β * (bg t a l).act u)) ∂lkHaar (BX t a l) with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ => (exp_pos _).le
  have hgβ := gam_pos hβ0
  have hgle := gam_le hβ1
  have hs : (√β) ^ 12 = β ^ 6 := by
    rw [show (12 : ℕ) = 2 * 6 by rfl, pow_mul, sq_sqrt hβ0.le]
  have hmono : ((√β) ^ 12 * gam β ^ 3) ^ N ≤ (β ^ 6 * gam 1 ^ 3) ^ N := by
    rw [hs]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hgβ.le hgle 3) (by positivity)) N
  have h1 : L / 2 ≤ (β ^ 6 * gam 1 ^ 3) ^ N * I := hβ.le.trans (mul_le_mul_of_nonneg_right hmono hI0)
  rw [div_le_iff₀ (by positivity)]
  calc L / 2 ≤ (β ^ 6 * gam 1 ^ 3) ^ N * I := h1
    _ = β ^ (6 * N) * I * gam 1 ^ (3 * N) := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring

/-- **The twisted ratio of SU(2) on a fixed box falls at most like a power of `β`**: `Z_tw/Z ≥ c β^{−6N}`. -/
theorem twR_lower : ∃ c > 0, ∀ᶠ β in atTop,
    c ≤ β ^ (6 * Fintype.card (BX t a l)) * (zTw t a l β / zUn t a l β) := by
  obtain ⟨c, hc, h⟩ := zTw_lower t a l
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, eventually_ge_atTop 0] with β hβ hβ0
  have hu := zUn_pos t a l β
  have hu1 := zUn_le_one t a l hβ0
  have hz : 0 ≤ zTw t a l β := integral_nonneg fun _ => (exp_pos _).le
  have : zTw t a l β ≤ zTw t a l β / zUn t a l β := by
    rw [le_div_iff₀ hu]; exact mul_le_of_le_one_right hz hu1
  exact hβ.trans (mul_le_mul_of_nonneg_left this (by positivity))

/-- **The free energy of the SU(2) twist on a fixed box is at most logarithmic in `β`**:
`log (Z/Z_tw) ≤ 6N log β + C` at large `β`. -/
theorem twist_cost_su2 : ∃ C, ∀ᶠ β in atTop,
    Real.log (zUn t a l β / zTw t a l β) ≤ 6 * Fintype.card (BX t a l) * Real.log β + C := by
  obtain ⟨c, hc, h⟩ := twR_lower t a l
  refine ⟨-Real.log c, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with β hβ hβ0
  set N := Fintype.card (BX t a l)
  have hu := zUn_pos t a l β
  have hpow : 0 < β ^ (6 * N) := pow_pos hβ0 _
  have hr : 0 < zTw t a l β / zUn t a l β := lt_of_lt_of_le (div_pos hc hpow) (by
    rw [div_le_iff₀ hpow]; linarith [hβ])
  have hlog := Real.log_le_log hc hβ
  rw [Real.log_mul hpow.ne' hr.ne', Real.log_pow] at hlog
  rw [show zUn t a l β / zTw t a l β = (zTw t a l β / zUn t a l β)⁻¹ by rw [inv_div], Real.log_inv]
  push_cast at hlog ⊢
  linarith

end SU2

/-! ## The centre: the twist costs a sheet of action -/

section Centre

open RH.CentreHeat

variable (m : Fin 4 → ℕ) [∀ i, NeZero (m i)]

/-- **The free energy of the `ℤ/2` twist grows linearly in `β`**: at every `β ≥ 0`,
`log (Z/Z_tw) ≥ 2β m₂m₃ − log (m₀m₁ + C)`, `C` the number of configurations. -/
theorem twist_cost_centre {β : ℝ} (hβ : 0 ≤ β) :
    2 * β * (m 2 * m 3 : ℕ) - Real.log ((m 0 * m 1 : ℕ) + (Fintype.card (Link m → ZMod 2) : ℝ)) ≤
      Real.log (W m 0 (Real.exp (-2 * β)) / W m (tw m) (Real.exp (-2 * β))) := by
  set q := Real.exp (-2 * β) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hF : (1 : ℝ) ≤ (flat m).card := by exact_mod_cast one_le_card_flat m
  have hC0 : (0 : ℝ) ≤ (Fintype.card (Link m → ZMod 2) : ℝ) := Nat.cast_nonneg _
  have up := W_tw_le m hq0.le hq1
  have lo := W_zero_ge m hq0.le
  have hW0 := W_pos m 0 hq0
  have hWt := W_pos m (tw m) hq0
  have hk : (0 : ℝ) < ((m 0 * m 1 : ℕ) : ℝ) + (Fintype.card (Link m → ZMod 2) : ℝ) := by
    have : (0 : ℝ) < ((m 0 * m 1 : ℕ) : ℝ) := by
      have h0 := NeZero.pos (m 0); have h1 := NeZero.pos (m 1); positivity
    linarith
  have key : W m (tw m) q ≤
      q ^ (m 2 * m 3) * (((m 0 * m 1 : ℕ) : ℝ) + (Fintype.card (Link m → ZMod 2) : ℝ)) * W m 0 q := by
    have hpM : 0 ≤ q ^ (m 2 * m 3) := pow_nonneg hq0.le _
    have e : q ^ (m 2 * m 3 + 1) = q ^ (m 2 * m 3) * q := pow_succ _ _
    have h01 : (0 : ℝ) ≤ ((m 0 * m 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have t1 := mul_nonneg (mul_nonneg hpM h01) (sub_nonneg.2 lo)
    have t2 := mul_nonneg (mul_nonneg hpM hC0) (sub_nonneg.2 (hq1.trans (hF.trans lo)))
    refine up.trans ?_
    rw [e, Nat.cast_mul ((m 0 * m 1)) ((flat m).card)]
    nlinarith [t1, t2]
  have hlogq : Real.log (q ^ (m 2 * m 3)) = -2 * β * ((m 2 * m 3 : ℕ) : ℝ) := by
    rw [Real.log_pow, hq, Real.log_exp]; ring
  have h2 : Real.log (W m (tw m) q) ≤ -2 * β * ((m 2 * m 3 : ℕ) : ℝ) +
      Real.log (((m 0 * m 1 : ℕ) : ℝ) + (Fintype.card (Link m → ZMod 2) : ℝ)) + Real.log (W m 0 q) := by
    have := Real.log_le_log hWt key
    rw [Real.log_mul (by positivity) hW0.ne', Real.log_mul (pow_pos hq0 _).ne' hk.ne', hlogq] at this
    linarith
  rw [Real.log_div hW0.ne' hWt.ne']
  linarith

end Centre

end RH.TwistCost
