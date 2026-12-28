import Vendor.Whole.Dec25.YmChainJoins.RateGrowing

/-!
# Alpöge and Sussman's cube bound on our lattice: the finite-size correction is bounded at weak coupling, uniformly in `β`

Tom, 2026-12-28: "Finite-size first", "I think we can massage that into our framework".

**What is new here.** `torusExcess N β L = log Z(L⁴) − L⁴ f(β)` is the finite-size correction of the 4D Wilson lattice, and
`SmallExcess N c` (`RH.YmChainJoins`, not proved) asks that at every large `β` it be below `1/1280` on one torus of side
`L ≤ e^{cβ}`; by `growingBox_of_smallExcess` and `uniformGap_of_growingBox` that gives the gap at every large `β`.
* **`torusExcess_le_of_cubeBoundAt`**: a bound on the difference of `log Z` between a torus and a larger one, of the form
  their `CubeBound` takes, bounds the correction itself: `torusExcess N β (n ℓ) ≤ K n⁴`. The proof lets the larger torus grow
  and uses the infinite-volume limit (`RH.WeakCoupling.tendsto_freeEnergy`): the free energies cancel exactly, and the larger
  torus's own correction, divided by its relative volume, tends to `0`.
* **`boundedExcess_of_passage`**: with one constant `K` at every large `β` (`PassageCubeBound`), the correction is at most
  `K n*⁴` on a torus of side `≤ e^{cβ}` at every large `β` (`BoundedExcess N c D`). That is `SmallExcess` with `1/1280`
  replaced by a constant.
* **`uniformGap_of_boundedExcess`**: if that constant is below `1/1280`, the gap holds at every large `β`. So the constant is
  the whole question.
* **`window_of_boundedExcess`**: otherwise, at each large `β`, either the gap holds or the correction on that torus lies in
  `[1/1280, D]`. That interval is where the open input sits.

**Their theorem, read on our lattice.** `CubeBound p F` (Alpöge and Sussman, `github.com/ethanwsussman/QFT` at
`d4fb85792c77f6ee6948da85433e9ea25e289ece`, `YM4_general_v1/Solution/Ultraviolet/RectangularTori/UVCube.lean`; Lean
v4.37.0, Mathlib `b19a33db`; written by language models under their supervision, by their own account; proved there by
`pressure_at_mirrors` at admissible parameters from their renormalisation-group hypotheses, which their final theorems
discharge; none of it is built here). It says: there are `C ≥ 0` and `N₀ ≥ 1` such that, while their running inverse coupling
`x β t` stays above the floor of the flow, for block-torus sides `n ≤ m` (`IsBlockTorusSide p n`: `p.side ∣ n` and
`p.side · p.n₀ ≤ n`) with `N₀ · (x β t)^{1/100} ≤ n`,
`log Z(n · p.side^t) · (m⁴/n⁴) − log Z(m · p.side^t) ≤ C (1 + log (x β t)) · m⁴`.
Their `Z` is `cubeZ`, the integral over Haar measure of `exp(−β · Σ_p (1 − Re tr U_p / d))`: the same action as our
`RH.TransferOperator.plaq` (`1 − Re tr g / N`) and our `boxZ`. `CubeBoundAt N β K q n₀ n₁ ℓ` below is that inequality on our
`boxZ`, with `q = p.side`, `n₀ = p.n₀`, `ℓ = p.side^t`, `n₁ = ⌈N₀ (x β t)^{1/100}⌉` and `K = C (1 + log (x β t))`. That their
`cubeZ` at `SU(N)` is our `boxZ` (the measure identification, as `RH.OpenaiLawBridge` did for OpenAI's law) is not proved
here: the hypothesis is stated on our lattice directly.

At their first passage of a level `P` (`passage_slope`, `ScaleLimits/UVPairBounds.lean`: the passage step `K(β)` has
`β / K(β) → (11 C_A / 24π²) log p.side`), `x ≈ P`, so `K` and `n₁` do not depend on `β`, and the torus side
`n · p.side^{K(β)}` is `e^{(24π²/(11 C_A)) β}` up to factors that do not grow exponentially in `β`: inside the window of
`SmallExcess N c` for every `c` above their one-loop constant (their `Wilson.oneLoop`). That reading of their flow is not
Lean; `PassageCubeBound` takes the outcome as its hypothesis.

**Why it stops at a constant.** Their flow needs the running coupling above its floor; the correction can only become
small on tori many correlation lengths across, past the passage, where the flow does not reach. Their bound also grows like
`n⁴` in the coarse side, so enlarging the torus inside their control makes it worse. By `torusExcess_dichotomy`, going from
`D` down to `1/1280` at a coupling is the gap at that coupling.

**Triviality check.**
* `CubeBoundAt` alone is no hypothesis: `cubeBoundAt_trivial` proves it with `K = 12 β ℓ⁴`, from `exp(−12 β L⁴) ≤ Z ≤ 1`.
  What their theorem adds is a `K` that does not grow with `β` or with `ℓ`; `PassageCubeBound` asks exactly that.
* `BoundedExcess` is not trivially true: the bound the lattice gives by itself, `torusExcess_le_trivial`, is `12 β L⁴`,
  which grows with `β` on every torus.
* `torusExcess_le_of_cubeBoundAt` is not the hypothesis restated: the hypothesis compares two tori, the conclusion is about
  one, and the step between them is the infinite-volume limit.
* `window_of_boundedExcess` and `uniformGap_of_boundedExcess` are bookkeeping: they place the bound against
  `torusExcess_dichotomy` and `SmallExcess`.

Used by name: `torusExcess`, `freeEnergy`, `site`, `bulk`, `tendsto_site`, `box_boxZ`, `extensive_boxZ`,
`torusExcess_dichotomy` (`Vendor/Whole/Dec25/WeakCoupling/`); `siteZ_bounds`, `siteZ_pos`, `boxSh` (`Vendor/Whole/Dec23/OneBox/`);
`SmallExcess`, `growingBox_of_smallExcess`, `uniformGap_of_growingBox` (`Vendor/Whole/Dec25/YmChainJoins/RateGrowing.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.CubeExcess

open MeasureTheory Filter Topology StatementsV3 RH.TransferOperator RH.OneBox RH.WeakCoupling RH.YmChainJoins

/-- `log Z` on the torus `(ℤ/L)⁴`. -/
def logZ (N : ℕ) (β : ℝ) (L : ℕ) : ℝ := Real.log (boxZ N β L L L L)

theorem torusExcess_eq_logZ (N : ℕ) (β : ℝ) (L : ℕ) :
    torusExcess N β L = logZ N β L - (L : ℝ) ^ 4 * freeEnergy N β := rfl

/-- `exp(−12 β L⁴) ≤ Z ≤ 1`, in logarithms. -/
theorem logZ_bounds (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) :
    -(12 * β * (L : ℝ) ^ 4) ≤ logZ N β L ∧ logZ N β L ≤ 0 := by
  have h := siteZ_bounds (N := N) (boxSh L L L L) hβ
  have hc : (Fintype.card (Fin L × Fin L × Fin L × Fin L) : ℝ) = (L : ℝ) ^ 4 := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  rw [hc] at h
  have hpos := siteZ_pos (N := N) (boxSh L L L L) β
  refine ⟨?_, Real.log_nonpos hpos.le h.2⟩
  have h2 := Real.log_le_log (Real.exp_pos _) h.1
  rw [Real.log_exp] at h2
  unfold logZ
  calc -(12 * β * (L : ℝ) ^ 4) = -(β * (12 * (L : ℝ) ^ 4)) := by ring
    _ ≤ _ := h2

/-- **The bound the lattice gives by itself**: the correction is at most `12 β L⁴`. It grows with `β`. -/
theorem torusExcess_le_trivial (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) :
    torusExcess N β L ≤ 12 * β * (L : ℝ) ^ 4 := by
  have hf : -(12 * β) ≤ freeEnergy N β := by
    unfold freeEnergy bulk
    refine le_ciInf fun M => ?_
    have hM : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
    have h := (logZ_bounds N hβ (M + 2)).1
    unfold site
    rw [le_div_iff₀ (by positivity)]
    unfold logZ at h
    linarith
  rw [torusExcess_eq_logZ]
  have h1 := (logZ_bounds N hβ L).2
  nlinarith [mul_nonneg (pow_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L) 4) (by linarith : 0 ≤ freeEnergy N β + 12 * β)]

/-! ## Their cube bound, at one coupling and one block scale -/

/-- **Alpöge and Sussman's `CubeBound`, at one coupling `β` and one block scale `ℓ`, on our lattice** (a hypothesis, not
proved here). For coarse sides `n ≤ m` that are multiples of `q`, at least `q n₀`, with `n` at least the floor `n₁`, the
torus of side `n ℓ` and the torus of side `m ℓ` satisfy
`log Z(n ℓ) · m⁴/n⁴ − log Z(m ℓ) ≤ K m⁴`. -/
def CubeBoundAt (N : ℕ) (β K : ℝ) (q n₀ n₁ ℓ : ℕ) : Prop :=
  ∀ n m : ℕ, q ∣ n → q ∣ m → q * n₀ ≤ n → q * n₀ ≤ m → n₁ ≤ n → n ≤ m →
    logZ N β (n * ℓ) * ((m : ℝ) ^ 4 / (n : ℝ) ^ 4) - logZ N β (m * ℓ) ≤ K * (m : ℝ) ^ 4

/-- **With a constant that grows with `β` and `ℓ` it holds outright**: `K = 12 β ℓ⁴`. -/
theorem cubeBoundAt_trivial (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (q n₀ n₁ ℓ : ℕ) :
    CubeBoundAt N β (12 * β * (ℓ : ℝ) ^ 4) q n₀ n₁ ℓ := by
  intro n m _ _ _ _ _ _
  have h1 := (logZ_bounds N hβ (n * ℓ)).2
  have h2 := (logZ_bounds N hβ (m * ℓ)).1
  have h3 : 0 ≤ (m : ℝ) ^ 4 / (n : ℝ) ^ 4 := by positivity
  have h4 : logZ N β (n * ℓ) * ((m : ℝ) ^ 4 / (n : ℝ) ^ 4) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 h3
  push_cast at h2
  nlinarith

/-- **The cube bound bounds the finite-size correction**: `torusExcess N β (n ℓ) ≤ K n⁴` at every admissible coarse side
`n`. The larger torus is sent to infinite volume: the free energies cancel and its own correction, divided by its relative
volume, tends to `0`. -/
theorem torusExcess_le_of_cubeBoundAt (N : ℕ) {β K : ℝ} (hβ : 0 ≤ β) {q n₀ n₁ ℓ : ℕ}
    (h : CubeBoundAt N β K q n₀ n₁ ℓ) {n : ℕ} (hq : q ∣ n) (hn₀ : q * n₀ ≤ n) (hn₁ : n₁ ≤ n)
    (hnℓ : 2 ≤ n * ℓ) : torusExcess N β (n * ℓ) ≤ K * (n : ℝ) ^ 4 := by
  have hB := box_boxZ N hβ
  have hC := extensive_boxZ N hβ
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hnℓ)
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero (by rintro rfl; simp at hnℓ)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  -- at each multiple `m = n (k + 1)`
  have key : ∀ k : ℕ, torusExcess N β (n * ℓ) ≤
      K * (n : ℝ) ^ 4 + ((n : ℝ) * ℓ) ^ 4 * (site (boxZ N β) (n * (k + 1) * ℓ) - freeEnergy N β) := fun k => by
    have hk : n ≤ n * (k + 1) := Nat.le_mul_of_pos_right n (Nat.succ_pos k)
    have hc := h n (n * (k + 1)) hq (dvd_mul_of_dvd_left hq _) hn₀ (hn₀.trans hk) hn₁ hk
    have hk1 : (0 : ℝ) < ((k : ℝ) + 1) ^ 4 := by positivity
    have hL : (0 : ℝ) < (n : ℝ) * ((k : ℝ) + 1) * ℓ := by positivity
    have hs : logZ N β (n * (k + 1) * ℓ) =
        ((n : ℝ) * ((k : ℝ) + 1) * ℓ) ^ 4 * site (boxZ N β) (n * (k + 1) * ℓ) := by
      unfold logZ site
      push_cast
      field_simp
    have hr : ((n * (k + 1) : ℕ) : ℝ) ^ 4 / (n : ℝ) ^ 4 = ((k : ℝ) + 1) ^ 4 := by
      push_cast
      field_simp
    rw [hr, hs] at hc
    push_cast at hc
    have h3 : logZ N β (n * ℓ) * ((k : ℝ) + 1) ^ 4 ≤
        (K * (n : ℝ) ^ 4 + ((n : ℝ) * ℓ) ^ 4 * site (boxZ N β) (n * (k + 1) * ℓ)) * ((k : ℝ) + 1) ^ 4 := by
      linarith
    have h4 := le_of_mul_le_mul_right h3 hk1
    rw [torusExcess_eq_logZ]
    push_cast
    linarith
  have ht : Tendsto (site (boxZ N β)) atTop (𝓝 (freeEnergy N β)) := tendsto_site hB hC
  have hm : Tendsto (fun k : ℕ => n * (k + 1) * ℓ) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.le_mul_of_pos_left (k + 1) hn).trans (Nat.le_mul_of_pos_right _ hℓ))
      (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun k : ℕ => K * (n : ℝ) ^ 4 +
      ((n : ℝ) * ℓ) ^ 4 * (site (boxZ N β) (n * (k + 1) * ℓ) - freeEnergy N β)) atTop
      (𝓝 (K * (n : ℝ) ^ 4 + ((n : ℝ) * ℓ) ^ 4 * (freeEnergy N β - freeEnergy N β))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul ((ht.comp hm).sub tendsto_const_nhds))
  rw [sub_self, mul_zero, add_zero] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall key)

/-! ## At every large coupling: a bounded correction on a torus of side at most `e^{cβ}` -/

/-- The coarse side used at every coupling: a multiple of `q`, at least `q n₀`, `n₁` and `2`. -/
def coarseSide (q n₀ n₁ : ℕ) : ℕ := q * max (max n₀ n₁) 2

theorem coarseSide_spec {q : ℕ} (hq : 0 < q) (n₀ n₁ : ℕ) :
    q ∣ coarseSide q n₀ n₁ ∧ q * n₀ ≤ coarseSide q n₀ n₁ ∧ n₁ ≤ coarseSide q n₀ n₁ ∧ 2 ≤ coarseSide q n₀ n₁ := by
  unfold coarseSide
  refine ⟨dvd_mul_right q _, Nat.mul_le_mul_left q (le_trans (le_max_left _ _) (le_max_left _ _)), ?_, ?_⟩
  · calc n₁ ≤ max (max n₀ n₁) 2 := le_trans (le_max_right _ _) (le_max_left _ _)
      _ ≤ q * max (max n₀ n₁) 2 := Nat.le_mul_of_pos_left _ hq
  · calc 2 ≤ max (max n₀ n₁) 2 := le_max_right _ _
      _ ≤ q * max (max n₀ n₁) 2 := Nat.le_mul_of_pos_left _ hq

/-- **Their cube bound at the passage scale, with one constant at every large `β`** (a hypothesis, not proved here): at
every large `β` some block scale `ℓ` carries `CubeBoundAt` with the same `K`, `q`, `n₀`, `n₁`, and the torus of the coarse
side `coarseSide q n₀ n₁` at that scale has side at most `e^{cβ}`. -/
def PassageCubeBound (N : ℕ) (c K : ℝ) (q n₀ n₁ : ℕ) : Prop :=
  ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → ∃ ℓ : ℕ, 0 < ℓ ∧ CubeBoundAt N β K q n₀ n₁ ℓ ∧
    ((coarseSide q n₀ n₁ * ℓ : ℕ) : ℝ) ≤ Real.exp (c * β)

/-- **The finite-size correction is at most `D` on one torus of side at most `e^{cβ}`, at every large `β`.**
`SmallExcess N c` is this with a bound below `1/1280`. -/
def BoundedExcess (N : ℕ) (c D : ℝ) : Prop :=
  ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → ∃ L : ℕ, 2 ≤ L ∧ (L : ℝ) ≤ Real.exp (c * β) ∧ torusExcess N β L ≤ D

/-- **Their cube bound at the passage gives a bounded correction, uniformly in `β`.** -/
theorem boundedExcess_of_passage {N : ℕ} {c K : ℝ} {q n₀ n₁ : ℕ} (hq : 0 < q)
    (h : PassageCubeBound N c K q n₀ n₁) : BoundedExcess N c (K * (coarseSide q n₀ n₁ : ℝ) ^ 4) := by
  obtain ⟨β₀, h⟩ := h
  obtain ⟨hd, h0, h1, h2⟩ := coarseSide_spec hq n₀ n₁
  refine ⟨max β₀ 0, fun β hβ => ?_⟩
  obtain ⟨ℓ, hℓ, hcube, hside⟩ := h β ((le_max_left _ _).trans hβ)
  have hL : 2 ≤ coarseSide q n₀ n₁ * ℓ := h2.trans (Nat.le_mul_of_pos_right _ hℓ)
  exact ⟨_, hL, hside, torusExcess_le_of_cubeBoundAt N ((le_max_right _ _).trans hβ) hcube hd h0 h1 hL⟩

/-- A bound below `1/1280` is `SmallExcess`. -/
theorem smallExcess_of_boundedExcess {N : ℕ} {c D : ℝ} (hD : D < 1 / 1280) (h : BoundedExcess N c D) :
    SmallExcess N c := by
  obtain ⟨β₀, h⟩ := h
  refine ⟨β₀, fun β hβ => ?_⟩
  obtain ⟨L, hL, hle, he⟩ := h β hβ
  exact ⟨L, hL, hle, he.trans_lt hD⟩

/-- **If the constant is below `1/1280`, the gap holds at every large `β`.** -/
theorem uniformGap_of_boundedExcess {N : ℕ} {c D : ℝ} (hD : D < 1 / 1280) (h : BoundedExcess N c D) :
    ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → UniformGap N β :=
  uniformGap_of_growingBox (growingBox_of_smallExcess (smallExcess_of_boundedExcess hD h))

/-- **Where the open input sits**: at each large `β`, either the gap holds, or the correction on the torus of the bound
lies between `1/1280` and `D`. -/
theorem window_of_boundedExcess {N : ℕ} {c D : ℝ} (h : BoundedExcess N c D) :
    ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → UniformGap N β ∨
      ∃ L : ℕ, 2 ≤ L ∧ (L : ℝ) ≤ Real.exp (c * β) ∧ 1 / 1280 ≤ torusExcess N β L ∧ torusExcess N β L ≤ D := by
  obtain ⟨β₀, h⟩ := h
  refine ⟨max β₀ 0, fun β hβ => ?_⟩
  obtain ⟨L, hL, hle, he⟩ := h β ((le_max_left _ _).trans hβ)
  rcases torusExcess_dichotomy N ((le_max_right _ _).trans hβ) with hall | ⟨hg, -⟩
  · exact Or.inr ⟨L, hL, hle, hall L hL, he⟩
  · exact Or.inl hg

/-- **Their passage bound, placed**: at each large `β`, the gap, or a correction in `[1/1280, K n*⁴]` on a torus of side
at most `e^{cβ}`. -/
theorem window_of_passage {N : ℕ} {c K : ℝ} {q n₀ n₁ : ℕ} (hq : 0 < q) (h : PassageCubeBound N c K q n₀ n₁) :
    ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → UniformGap N β ∨
      ∃ L : ℕ, 2 ≤ L ∧ (L : ℝ) ≤ Real.exp (c * β) ∧ 1 / 1280 ≤ torusExcess N β L ∧
        torusExcess N β L ≤ K * (coarseSide q n₀ n₁ : ℝ) ^ 4 :=
  window_of_boundedExcess (boundedExcess_of_passage hq h)

end RH.CubeExcess

#print axioms RH.CubeExcess.logZ_bounds
#print axioms RH.CubeExcess.torusExcess_le_trivial
#print axioms RH.CubeExcess.cubeBoundAt_trivial
#print axioms RH.CubeExcess.torusExcess_le_of_cubeBoundAt
#print axioms RH.CubeExcess.boundedExcess_of_passage
#print axioms RH.CubeExcess.smallExcess_of_boundedExcess
#print axioms RH.CubeExcess.uniformGap_of_boundedExcess
#print axioms RH.CubeExcess.window_of_boundedExcess
#print axioms RH.CubeExcess.window_of_passage
