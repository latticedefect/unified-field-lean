import Vendor.Whole.Dec30.FiveProved.TwistBondMove
import Vendor.Whole.Dec25.ToricCode.FluxSwap
import Vendor.Whole.Dec25.YmChainJoins.FluxFourier

/-!
# The twisted box at Wilson's weight is the tree's twisted trace; the bond-moving inequality on the flux sectors

Tom, 2026-12-30: "Join it".

**Used by name.** `RH.TwistBondMove.boxWTw`, `boxTw`, `hooft`, `dblT_hooft`, `hooft_big_le_small`, `boxWTw_pos`, `twLoss`,
`twRatio`, `twRatio_ge_iff` (`TwistBondMove.lean`); `RH.SameTable.boxW`, `boxW_wilson`, `boxW_pos`, `big_le_small`, `loss`
(`SameTable.lean`); `RH.WeakCoupling.partS`, `prodS` (`SignedBlock.lean`); `RH.ToricCode.sigZ`, `sigAct`, `sigZ_congr`, `seamAt`,
`faceSign_seamAt`, `tw_flipAt_one`, `tw_flipAt_two`, **`tw_eq_seamAt`** (the twisted trace of a box is the partition function with `z` on the faces of the plane
`(0, 1)` over any one place of that plane, `FluxSwap.lean`); `RH.OneBox.boxTwist`, `noFluxZ`, `fluxZ`, `boxZ_eq_trZ`,
`Twist.sec_eq`, `fluxZ_nonneg`, `fluxFrac`, `negOne_central`, `negOne_sq` (`BoxFlux.lean`, `Flux.lean`);
`RH.CentreFlux.tw_box_eq`, `seamZ`, `negOne_eq` (`FluxDuality.lean`); `RH.YmChainJoins.seamZ_eq_twistedZ`,
`boxZ_eq_twistedZ`, `twisted_le` (`FluxFourier.lean`, `FixedBox.lean`); `YMCentre.Twist.ElectricRP.cs`, `cs_zero`, `cs_one`.

**New here.**
* `partS_wilson_eq_sigZ`: on any lattice, the partition function with Wilson's weight and the centre signs `σ` is `sigZ` with
  the faces multiplied by `cs σ`. The integrand is the same function of the links.
* **`boxWTw_wilson_place`**, **`boxWTw_wilson`**: on every box `t × a × b × c` with `t, a ≥ 1`, the twisted box of
  `TwistBondMove` at Wilson's weight, the twist in the plane `(0, 1)` at any one place `(u, v)` (the 't Hooft twist is the place
  `(0, 0)`), is the tree's twisted trace `(boxTwist 2 … β a b c).tw t`. General boxes, not only the cube.
  **`boxWTw_wilson_q02`**, **`boxWTw_wilson_q03`**: the 't Hooft twists in the planes `(0, 2)`, `(0, 3)` are the twists `t₂`,
  `t₃` of `boxTwist3` (`boxWTw_wilson_q01`: `(0, 1)` is `t₁`), through `tw_flipAt_one`, `tw_flipAt_two`.
  On the cube: `boxWTw_wilson_cube` (`= seamZ`), `boxWTw_wilson_twistedZ` (`= twistedZ L β n₀₁`), `twRatio_wilson_cube`
  (`twRatio = Z(n₀₁)/Z(0)`).
* **`noFluxZ_eq`**, **`fluxZ_eq`**: the tree's sectors are `(boxW ± boxWTw)/2` at Wilson's weight; `noFluxW ω`, `fluxW ω`
  define them for every weight.
* **`tw_fine_le`**: the tree's twisted trace of Wilson's box with all four sides doubled is at most the twisted box of the blocked
  weight `mkStep (wilson 2 hβ)` at the coarse sides. `seamZ_fine_le`: on the cube.
* **`noFluxZ_big_le_small`**: the sector with no flux carries the inequality, with no hypothesis (a sum of two upper bounds).
* The flux sector is a difference, and two upper bounds bound no difference. **`fluxW_big_le_small_iff`**: the inequality for
  the flux sector is exactly `Tw_c − Tw_f ≤ Z_c − Z_f` (the twisted box gives up no more partition function than the plain box).
  **`fluxW_big_le_small_of_twLoss`**, **`fluxZ_big_le_small_of_twLoss`**: it follows from the heat inequality `twLoss ≤ loss`.
* **`fluxFrac_step_iff`**: the heat inequality `twLoss ≤ loss` is *equivalent* to the statement that the flux fraction of
  Wilson's box at the period `2L₀` (the tree's `fluxFrac`) is at most the flux fraction of the blocked weight on the coarse box.
* `twRatio_wilson_le`: at weak coupling the twisted ratio of Wilson's box is at most `3/4 + ε` (from `twisted_le`).

**Triviality check.** `partS_wilson_eq_sigZ` and `boxWTw_wilson_place` are identities of integrands (same configuration space,
the same weight per plaquette, the centre sign on the same plaquettes); the content is that the two twists are the same set of
faces. The sector statements are linear algebra on two numbers each; their content is which direction carries.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistJoin

open MeasureTheory StatementsV3 Filter RH.HurwitzGauge RH.OneBox RH.WeakCoupling RH.SameTable RH.TwistBondMove RH.ToricCode
open YMCentre.Twist.ElectricRP (cs cs_zero cs_one)

/-! ## Wilson's weight with centre signs is `sigZ` -/

/-- **On any lattice, Wilson's weight with the centre signs `σ` is the partition function with the faces multiplied by
`cs σ`.** -/
theorem partS_wilson_eq_sigZ {X : Type} [Fintype X] (sh : Fin 4 → X → X) {β : ℝ} (hβ : 0 ≤ β) (σ : X → Plane → ZMod 2)
    (s : X → Fin 4 → Fin 4 → SUN 2) (hs : ∀ x (p : Plane), cs (σ x p) = s x p.1.1 p.1.2) :
    partS (wilson 2 hβ) sh (fun _ _ => 1) σ = sigZ sh s β := by
  unfold partS sigZ
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  show prodS (wilson 2 hβ) sh (fun _ _ => 1) σ U = Real.exp (-(β * sigAct sh s U))
  unfold prodS sigAct
  have h : ∀ x : X, ∏ p : Plane, (wilson 2 hβ).w (cs (σ x p) * plaq4 sh U x p.1.1 p.1.2) ^ 1 =
      Real.exp (-(β * ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν),
        RH.TransferOperator.plaq 2 (s x μ ν * plaq4 sh U x μ ν))) := fun x => by
    have h1 : ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν),
        RH.TransferOperator.plaq 2 (s x μ ν * plaq4 sh U x μ ν) =
        ∑ p : Plane, RH.TransferOperator.plaq 2 (s x p.1.1 p.1.2 * plaq4 sh U x p.1.1 p.1.2) := by
      simp only [Finset.sum_filter]
      rw [← Fintype.sum_prod_type' (f := fun μ ν : Fin 4 =>
          if μ < ν then RH.TransferOperator.plaq 2 (s x μ ν * plaq4 sh U x μ ν) else 0),
        ← Finset.sum_filter]
      exact (Finset.sum_subtype _ (by simp) _)
    rw [h1, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_congr rfl fun p _ => by rw [pow_one, hs]; rfl
  simp only [h, ← Real.exp_sum]
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]

/-! ## The twisted box at Wilson's weight is the twisted trace -/

/-- The plane `(0, 1)` of the time and the first side of the slice: the twist plane of `RH.OneBox.boxTwist`. -/
def q01 : Plane := ⟨(0, 1), by decide⟩

/-- The twist at the one place `(u, v)` of the plane. -/
def pt (u v : ℕ) : ℕ → ℕ → Bool := fun i j => decide (i = u ∧ j = v)

theorem hooft_eq_pt : hooft = pt 0 0 := rfl

/-- The centre sign of the twisted box is the seam of `tw_eq_seamAt`, plaquette by plaquette. -/
theorem cs_boxTw (t a b c u v : ℕ) (hu : u < t + 1) (hv : v < a + 1) (x : Fin (t + 1) × Fin (a + 1) × Fin b × Fin c)
    (p : Plane) :
    cs (boxTw q01 (pt u v) x p) =
      seamAt (R := Fin b × Fin c) RH.OneBox.negOne (t := t) (a := a) (⟨u, hu⟩ : Fin (t + 1)) ⟨v, hv⟩ x p.1.1 p.1.2 := by
  have hp := p.2
  unfold boxTw seamAt
  split_ifs with h1 h2 h2
  · rw [cs_one, RH.CentreFlux.negOne_eq]
  · exfalso
    obtain ⟨rfl, hpt⟩ := h1
    simp only [pt, bx, q01] at hpt
    have hpt' := of_decide_eq_true hpt
    exact h2 ⟨Or.inl ⟨rfl, rfl⟩, Fin.ext hpt'.1, Fin.ext hpt'.2⟩
  · exfalso
    obtain ⟨hpl, hx1, hx2⟩ := h2
    have hq : p = q01 := by
      rcases hpl with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Subtype.ext (Prod.ext e1 e2)
      · rw [e1, e2] at hp; exact absurd hp (by decide)
    refine h1 ⟨hq, ?_⟩
    simp only [pt, bx, q01]
    exact decide_eq_true ⟨congrArg Fin.val hx1, congrArg Fin.val hx2⟩
  · exact cs_zero

/-- **The twisted box at Wilson's weight is the tree's twisted trace**, the twist in the plane `(0, 1)` at any one place. -/
theorem boxWTw_wilson_place {β : ℝ} (hβ : 0 ≤ β) (t a b c u v : ℕ) (hu : u < t + 1) (hv : v < a + 1) :
    boxWTw (wilson 2 hβ) q01 (pt u v) (t + 1) (a + 1) b c =
      (boxTwist 2 negOne_central negOne_sq β (a + 1) b c).tw (t + 1) := by
  rw [tw_eq_seamAt negOne_central negOne_sq β t a b c (⟨u, hu⟩ : Fin (t + 1)) ⟨v, hv⟩]
  unfold boxWTw
  refine (partS_wilson_eq_sigZ _ hβ _ (fun x μ ν => seamAt (R := Fin b × Fin c) RH.OneBox.negOne (t := t) (a := a)
    (⟨u, hu⟩ : Fin (t + 1)) ⟨v, hv⟩ x μ ν) (cs_boxTw t a b c u v hu hv)).trans ?_
  refine sigZ_congr _ _ (faceSign_seamAt negOne_central negOne_sq _ _)
    (Equiv.refl (Fin (t + 1) × Fin (a + 1) × Fin b × Fin c)) (Equiv.refl _) (fun μ x => ?_) (fun x μ ν => rfl) β
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact Prod.ext (finRotate_apply x.1) rfl
  · rfl

/-- **The 't Hooft twist**: on every box with `t, a ≥ 1`, `boxWTw (wilson 2 hβ) q01 hooft t a b c` is the twisted trace. -/
theorem boxWTw_wilson {β : ℝ} (hβ : 0 ≤ β) (t a b c : ℕ) [NeZero t] [NeZero a] :
    boxWTw (wilson 2 hβ) q01 hooft t a b c = (boxTwist 2 negOne_central negOne_sq β a b c).tw t := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne t)
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne a)
  exact boxWTw_wilson_place hβ t' a' b c 0 0 (Nat.succ_pos _) (Nat.succ_pos _)

/-- At Wilson's weight the place of the twist does not matter. -/
theorem boxWTw_wilson_place_eq {β : ℝ} (hβ : 0 ≤ β) (t a b c u v : ℕ) (hu : u < t + 1) (hv : v < a + 1) :
    boxWTw (wilson 2 hβ) q01 (pt u v) (t + 1) (a + 1) b c = boxWTw (wilson 2 hβ) q01 hooft (t + 1) (a + 1) b c := by
  rw [boxWTw_wilson_place hβ t a b c u v hu hv, boxWTw_wilson hβ]

/-! ## The other two time planes: the twists `t₂`, `t₃` of `RH.OneBox.boxTwist3` -/

/-- The plane `(0, 2)`. -/
def q02 : Plane := ⟨(0, 2), by decide⟩

/-- The plane `(0, 3)`. -/
def q03 : Plane := ⟨(0, 3), by decide⟩

/-- The exchange of the first and second sides of the slice. -/
def sw12 (t a b c : ℕ) : Fin (t + 1) × Fin a × Fin (b + 1) × Fin c ≃ ZMod (t + 1) × Fin (b + 1) × Fin a × Fin c where
  toFun p := (p.1, p.2.2.1, p.2.1, p.2.2.2)
  invFun p := (p.1, p.2.2.1, p.2.1, p.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The exchange of the first and third sides of the slice. -/
def sw13 (t a b c : ℕ) : Fin (t + 1) × Fin a × Fin b × Fin (c + 1) ≃ ZMod (t + 1) × Fin (c + 1) × Fin b × Fin a where
  toFun p := (p.1, p.2.2.2, p.2.2.1, p.2.1)
  invFun p := (p.1, p.2.2.2, p.2.2.1, p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem plane_q02 : ∀ p : Plane, p = q02 ↔ ((Equiv.swap (1 : Fin 4) 2 p.1.1 = 0 ∧ Equiv.swap (1 : Fin 4) 2 p.1.2 = 1) ∨
    (Equiv.swap (1 : Fin 4) 2 p.1.1 = 1 ∧ Equiv.swap (1 : Fin 4) 2 p.1.2 = 0)) := by decide

theorem plane_q03 : ∀ p : Plane, p = q03 ↔ ((Equiv.swap (1 : Fin 4) 3 p.1.1 = 0 ∧ Equiv.swap (1 : Fin 4) 3 p.1.2 = 1) ∨
    (Equiv.swap (1 : Fin 4) 3 p.1.1 = 1 ∧ Equiv.swap (1 : Fin 4) 3 p.1.2 = 0)) := by decide

theorem cs_boxTw02 (t a b c : ℕ) (x : Fin (t + 1) × Fin a × Fin (b + 1) × Fin c) (p : Plane) :
    cs (boxTw q02 hooft x p) = seamAt (R := Fin a × Fin c) RH.OneBox.negOne (t := t) (a := b)
      (⟨0, Nat.succ_pos t⟩ : Fin (t + 1)) ⟨0, Nat.succ_pos b⟩ (sw12 t a b c x) (Equiv.swap 1 2 p.1.1)
      (Equiv.swap 1 2 p.1.2) := by
  unfold boxTw seamAt
  split_ifs with h1 h2 h2
  · rw [cs_one, RH.CentreFlux.negOne_eq]
  · exfalso
    obtain ⟨rfl, hpt⟩ := h1
    simp only [hooft, bx, q02] at hpt
    have hpt' := of_decide_eq_true hpt
    exact h2 ⟨(plane_q02 q02).1 rfl, Fin.ext hpt'.1, Fin.ext hpt'.2⟩
  · exfalso
    obtain ⟨hpl, hx1, hx2⟩ := h2
    refine h1 ⟨(plane_q02 p).2 hpl, ?_⟩
    simp only [hooft, bx, q02]
    exact decide_eq_true ⟨congrArg Fin.val hx1, congrArg Fin.val hx2⟩
  · exact cs_zero

theorem cs_boxTw03 (t a b c : ℕ) (x : Fin (t + 1) × Fin a × Fin b × Fin (c + 1)) (p : Plane) :
    cs (boxTw q03 hooft x p) = seamAt (R := Fin b × Fin a) RH.OneBox.negOne (t := t) (a := c)
      (⟨0, Nat.succ_pos t⟩ : Fin (t + 1)) ⟨0, Nat.succ_pos c⟩ (sw13 t a b c x) (Equiv.swap 1 3 p.1.1)
      (Equiv.swap 1 3 p.1.2) := by
  unfold boxTw seamAt
  split_ifs with h1 h2 h2
  · rw [cs_one, RH.CentreFlux.negOne_eq]
  · exfalso
    obtain ⟨rfl, hpt⟩ := h1
    simp only [hooft, bx, q03] at hpt
    have hpt' := of_decide_eq_true hpt
    exact h2 ⟨(plane_q03 q03).1 rfl, Fin.ext hpt'.1, Fin.ext hpt'.2⟩
  · exfalso
    obtain ⟨hpl, hx1, hx2⟩ := h2
    refine h1 ⟨(plane_q03 p).2 hpl, ?_⟩
    simp only [hooft, bx, q03]
    exact decide_eq_true ⟨congrArg Fin.val hx1, congrArg Fin.val hx2⟩
  · exact cs_zero

/-- **The 't Hooft twist in the plane `(0, 2)` at Wilson's weight is the tree's twist `t₂` of `boxTwist3`.** -/
theorem boxWTw_wilson_q02 {β : ℝ} (hβ : 0 ≤ β) (t a b c : ℕ) :
    boxWTw (wilson 2 hβ) q02 hooft (t + 1) a (b + 1) c =
      (boxTwist3 2 negOne_central negOne_sq β a (b + 1) c).t₂.tw (t + 1) := by
  rw [tw_flipAt_one negOne_central negOne_sq β t a (b + 1) c,
    tw_eq_seamAt negOne_central negOne_sq β t b a c (⟨0, Nat.succ_pos t⟩ : Fin (t + 1)) ⟨0, Nat.succ_pos b⟩]
  unfold boxWTw
  refine (partS_wilson_eq_sigZ _ hβ _ (fun x μ ν => seamAt (R := Fin a × Fin c) RH.OneBox.negOne (t := t) (a := b)
    (⟨0, Nat.succ_pos t⟩ : Fin (t + 1)) ⟨0, Nat.succ_pos b⟩ (sw12 t a b c x) (Equiv.swap 1 2 μ) (Equiv.swap 1 2 ν))
    (cs_boxTw02 t a b c)).trans ?_
  refine sigZ_congr _ _ (faceSign_seamAt negOne_central negOne_sq _ _) (sw12 t a b c) (Equiv.swap 1 2) (fun μ x => ?_)
    (fun x μ ν => rfl) β
  fin_cases μ
  · exact Prod.ext (finRotate_apply x.1) rfl
  · rfl
  · rfl
  · rfl

/-- **The 't Hooft twist in the plane `(0, 3)` at Wilson's weight is the tree's twist `t₃` of `boxTwist3`.** -/
theorem boxWTw_wilson_q03 {β : ℝ} (hβ : 0 ≤ β) (t a b c : ℕ) :
    boxWTw (wilson 2 hβ) q03 hooft (t + 1) a b (c + 1) =
      (boxTwist3 2 negOne_central negOne_sq β a b (c + 1)).t₃.tw (t + 1) := by
  rw [tw_flipAt_two negOne_central negOne_sq β t a b (c + 1),
    tw_eq_seamAt negOne_central negOne_sq β t c b a (⟨0, Nat.succ_pos t⟩ : Fin (t + 1)) ⟨0, Nat.succ_pos c⟩]
  unfold boxWTw
  refine (partS_wilson_eq_sigZ _ hβ _ (fun x μ ν => seamAt (R := Fin b × Fin a) RH.OneBox.negOne (t := t) (a := c)
    (⟨0, Nat.succ_pos t⟩ : Fin (t + 1)) ⟨0, Nat.succ_pos c⟩ (sw13 t a b c x) (Equiv.swap 1 3 μ) (Equiv.swap 1 3 ν))
    (cs_boxTw03 t a b c)).trans ?_
  refine sigZ_congr _ _ (faceSign_seamAt negOne_central negOne_sq _ _) (sw13 t a b c) (Equiv.swap 1 3) (fun μ x => ?_)
    (fun x μ ν => rfl) β
  fin_cases μ
  · exact Prod.ext (finRotate_apply x.1) rfl
  · rfl
  · rfl
  · rfl

/-- With `q01`: the three time planes are the three twists of `boxTwist3`. -/
theorem boxWTw_wilson_q01 {β : ℝ} (hβ : 0 ≤ β) (t a b c : ℕ) :
    boxWTw (wilson 2 hβ) q01 hooft (t + 1) (a + 1) b c =
      (boxTwist3 2 negOne_central negOne_sq β (a + 1) b c).t₁.tw (t + 1) :=
  boxWTw_wilson hβ (t + 1) (a + 1) b c

/-! ## On the cube: `seamZ` and 't Hooft's `twistedZ` -/

/-- **On the cube it is the seam partition function.** -/
theorem boxWTw_wilson_cube {β : ℝ} (hβ : 0 ≤ β) (l : ℕ) :
    boxWTw (wilson 2 hβ) q01 hooft (l + 1) (l + 1) (l + 1) (l + 1) = RH.CentreFlux.seamZ 2 (l + 1) RH.OneBox.negOne β := by
  rw [boxWTw_wilson hβ]
  exact RH.CentreFlux.tw_box_eq l β

/-- **On the cube it is 't Hooft's twisted partition function with the twist `n₀₁`.** -/
theorem boxWTw_wilson_twistedZ {β : ℝ} (hβ : 0 ≤ β) (l : ℕ) :
    boxWTw (wilson 2 hβ) q01 hooft (l + 1) (l + 1) (l + 1) (l + 1) =
      YMCentre.Twist.ElectricRP.twistedZ (l + 1) β (RH.TwinObjects.Fano.single 0) := by
  rw [boxWTw_wilson_cube hβ, RH.YmChainJoins.seamZ_eq_twistedZ]

/-- **The twisted ratio of Wilson's cube is `Z(n₀₁)/Z(0)`**, the ratio of `RH.YmChainJoins.soft_twist_ratio`. -/
theorem twRatio_wilson_cube {β : ℝ} (hβ : 0 ≤ β) (l : ℕ) :
    twRatio (wilson 2 hβ) q01 hooft (l + 1) (l + 1) (l + 1) (l + 1) =
      YMCentre.Twist.ElectricRP.twistedZ (l + 1) β (RH.TwinObjects.Fano.single 0) / YMCentre.Twist.ElectricRP.twistedZ (l + 1) β 0 := by
  unfold twRatio
  rw [boxWTw_wilson_twistedZ hβ, boxW_wilson hβ, RH.YmChainJoins.boxZ_eq_twistedZ]

/-- At weak coupling the twisted ratio of Wilson's box is at most `3/4 + ε`, on every box `(k + 2) × (2m + 2) × b × c`. -/
theorem twRatio_wilson_le (k m b c : ℕ) (hb : 0 < b) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β : ℝ in atTop, ∀ hβ : 0 ≤ β, twRatio (wilson 2 hβ) q01 hooft (k + 2) (m + m + 2) b c ≤ 3 / 4 + ε := by
  filter_upwards [RH.YmChainJoins.twisted_le RH.YmChainJoins.unit_quat negOne_central negOne_sq RH.YmChainJoins.negOne_odd
    k m b c hb hc hε] with β h hβ
  have e : (1 : ℝ) - 1 / (Fintype.card (Fin 4) : ℝ) + ε = 3 / 4 + ε := by norm_num
  rw [e] at h
  unfold twRatio
  rw [boxWTw_wilson hβ, boxW_wilson hβ, div_le_iff₀ (show (0 : ℝ) < boxZ 2 β (k + 2) (m + m + 2) b c from siteZ_pos _ β)]
  exact h

/-! ## The twisted bond-moving inequality on the tree's twisted trace -/

section step

variable (t a b c : ℕ) [NeZero t] [NeZero (2 * t)] [NeZero a] [NeZero (2 * a)] [NeZero b] [NeZero (2 * b)] [NeZero c]
  [NeZero (2 * c)]

/-- **The tree's twisted trace of Wilson's box with the four sides doubled is at most the twisted box of the blocked weight at
the coarse sides.** -/
theorem tw_fine_le {β : ℝ} (hβ : 0 ≤ β) :
    (boxTwist 2 negOne_central negOne_sq β (2 * a) (2 * b) (2 * c)).tw (2 * t) ≤
      boxWTw (mkStep (wilson 2 hβ)) q01 hooft t a b c := by
  rw [← boxWTw_wilson hβ (2 * t) (2 * a) (2 * b) (2 * c)]
  exact hooft_big_le_small t a b c (wilson 2 hβ) q01

end step

/-- **On the cube**: the seam partition function of Wilson's cube of side `2l + 2` is at most the twisted box of the blocked
weight on the cube of side `l + 1`. -/
theorem seamZ_fine_le {β : ℝ} (hβ : 0 ≤ β) (l : ℕ) :
    RH.CentreFlux.seamZ 2 (2 * l + 1 + 1) RH.OneBox.negOne β ≤
      boxWTw (mkStep (wilson 2 hβ)) q01 hooft (l + 1) (l + 1) (l + 1) (l + 1) := by
  have h := tw_fine_le (l + 1) (l + 1) (l + 1) (l + 1) hβ
  rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring, RH.CentreFlux.tw_box_eq (2 * l + 1) β] at h
  exact h

/-! ## The two flux sectors -/

/-- The sector with no flux through the plane `q`, for any weight: `(Z + Z_tw)/2`. -/
def noFluxW (ω : PlaqWeight 2) (q : Plane) (t a b c : ℕ) : ℝ := (boxW ω t a b c + boxWTw ω q hooft t a b c) / 2

/-- The sector with odd flux through the plane `q`, for any weight: `(Z − Z_tw)/2`. -/
def fluxW (ω : PlaqWeight 2) (q : Plane) (t a b c : ℕ) : ℝ := (boxW ω t a b c - boxWTw ω q hooft t a b c) / 2

/-- **At Wilson's weight the sector with no flux is the tree's `noFluxZ`.** -/
theorem noFluxZ_eq {β : ℝ} (hβ : 0 ≤ β) (t a b c : ℕ) [NeZero t] [NeZero a] :
    noFluxZ 2 negOne_central negOne_sq β t a b c = noFluxW (wilson 2 hβ) q01 t a b c := by
  unfold noFluxZ noFluxW
  rw [Twist.sec_eq _ (by norm_num), ← boxZ_eq_trZ, boxWTw_wilson hβ, boxW_wilson hβ]
  ring

/-- **At Wilson's weight the sector with odd flux is the tree's `fluxZ`.** -/
theorem fluxZ_eq {β : ℝ} (hβ : 0 ≤ β) (t a b c : ℕ) [NeZero t] [NeZero a] :
    fluxZ 2 negOne_central negOne_sq β t a b c = fluxW (wilson 2 hβ) q01 t a b c := by
  unfold fluxZ fluxW
  rw [Twist.sec_eq _ (by norm_num), ← boxZ_eq_trZ, boxWTw_wilson hβ, boxW_wilson hβ]
  ring

/-- The twisted ratio is one minus twice the flux fraction. -/
theorem twRatio_eq_flux (ω : PlaqWeight 2) (q : Plane) (t a b c : ℕ) :
    twRatio ω q hooft t a b c = 1 - 2 * (fluxW ω q t a b c / boxW ω t a b c) := by
  have h := boxW_pos ω t a b c
  unfold twRatio fluxW
  field_simp
  ring

section step

variable (t a b c : ℕ) [NeZero t] [NeZero (2 * t)] [NeZero a] [NeZero (2 * a)] [NeZero b] [NeZero (2 * b)] [NeZero c]
  [NeZero (2 * c)]

/-- **The sector with no flux carries the bond-moving inequality**, for every weight and plane: a sum of two upper bounds. -/
theorem noFluxW_big_le_small (ω : PlaqWeight 2) (q : Plane) :
    noFluxW ω q (2 * t) (2 * a) (2 * b) (2 * c) ≤ noFluxW (mkStep ω) q t a b c := by
  unfold noFluxW
  have h1 := big_le_small ω t a b c
  have h2 := hooft_big_le_small t a b c ω q
  linarith

/-- **Wilson's sector with no flux on the fine box is at most the blocked weight's on the coarse box**, no hypothesis. -/
theorem noFluxZ_big_le_small {β : ℝ} (hβ : 0 ≤ β) :
    noFluxZ 2 negOne_central negOne_sq β (2 * t) (2 * a) (2 * b) (2 * c) ≤ noFluxW (mkStep (wilson 2 hβ)) q01 t a b c := by
  rw [noFluxZ_eq hβ]
  exact noFluxW_big_le_small t a b c _ _

/-- **The flux sector is a difference**: its inequality is exactly that the twisted box gives up no more partition function
than the plain box at the step, `Tw_c − Tw_f ≤ Z_c − Z_f`. -/
theorem fluxW_big_le_small_iff (ω : PlaqWeight 2) (q : Plane) :
    fluxW ω q (2 * t) (2 * a) (2 * b) (2 * c) ≤ fluxW (mkStep ω) q t a b c ↔
      boxWTw (mkStep ω) q hooft t a b c - boxWTw ω q hooft (2 * t) (2 * a) (2 * b) (2 * c) ≤
        boxW (mkStep ω) t a b c - boxW ω (2 * t) (2 * a) (2 * b) (2 * c) := by
  unfold fluxW
  constructor <;> intro h <;> linarith

end step

/-- The algebra: a relative loss no larger, on the smaller of two numbers, is an absolute loss no larger. -/
theorem abs_loss_le {Tc Tf Zc Zf : ℝ} (hTc : 0 < Tc) (hTf : 0 < Tf) (hZc : 0 < Zc) (hZf : 0 < Zf) (hZ : Zf ≤ Zc)
    (hTZ : Tf ≤ Zf) (hl : Real.log Tc - Real.log Tf ≤ Real.log Zc - Real.log Zf) : Tc - Tf ≤ Zc - Zf := by
  have key : Tc * Zf ≤ Zc * Tf := by
    have h : Real.log (Tc * Zf) ≤ Real.log (Zc * Tf) := by
      rw [Real.log_mul hTc.ne' hZf.ne', Real.log_mul hZc.ne' hTf.ne']; linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).1 h
  have h3 : Tf * (Zc - Zf) ≤ Zf * (Zc - Zf) := mul_le_mul_of_nonneg_right hTZ (by linarith)
  have h4 : (Tc - Tf) * Zf ≤ (Zc - Zf) * Zf := by nlinarith
  exact le_of_mul_le_mul_right h4 hZf

section step

variable (t a b c : ℕ) [NeZero t] [NeZero (2 * t)] [NeZero a] [NeZero (2 * a)] [NeZero b] [NeZero (2 * b)] [NeZero c]
  [NeZero (2 * c)]

/-- **The heat inequality gives the flux sector's inequality**, when the fine twisted box is at most the fine plain box. -/
theorem fluxW_big_le_small_of_twLoss (ω : PlaqWeight 2) (q : Plane) (hl : twLoss ω q hooft t a b c ≤ loss ω t a b c)
    (hTZ : boxWTw ω q hooft (2 * t) (2 * a) (2 * b) (2 * c) ≤ boxW ω (2 * t) (2 * a) (2 * b) (2 * c)) :
    fluxW ω q (2 * t) (2 * a) (2 * b) (2 * c) ≤ fluxW (mkStep ω) q t a b c := by
  rw [fluxW_big_le_small_iff]
  have hl' := hl
  unfold twLoss loss at hl'
  rw [dblT_hooft] at hl'
  exact abs_loss_le (boxWTw_pos _ _ _ _ _ _ _) (boxWTw_pos _ _ _ _ _ _ _) (boxW_pos _ _ _ _ _) (boxW_pos _ _ _ _ _)
    (big_le_small ω t a b c) hTZ hl'

/-- **At Wilson's weight**: the heat inequality gives that Wilson's flux sector on the fine box is at most the blocked
weight's flux sector on the coarse box (the side condition is the tree's `fluxZ_nonneg`). -/
theorem fluxZ_big_le_small_of_twLoss {β : ℝ} (hβ : 0 ≤ β)
    (hl : twLoss (wilson 2 hβ) q01 hooft t a b c ≤ loss (wilson 2 hβ) t a b c) :
    fluxZ 2 negOne_central negOne_sq β (2 * t) (2 * a) (2 * b) (2 * c) ≤ fluxW (mkStep (wilson 2 hβ)) q01 t a b c := by
  rw [fluxZ_eq hβ]
  refine fluxW_big_le_small_of_twLoss t a b c _ _ hl ?_
  have h := fluxZ_nonneg (hz := negOne_central) (hz2 := negOne_sq) hβ (n := 2 * t)
    (by have := NeZero.ne t; omega) (2 * a) (2 * b) (2 * c)
  rw [fluxZ_eq hβ] at h
  unfold fluxW at h
  linarith

end step

/-- **The heat inequality is the flux fraction going down**: for every weight, `twLoss ≤ loss` exactly when the flux fraction
of the fine box is at most that of the coarse box with the blocked weight. -/
theorem fluxFracW_step_iff (ω : PlaqWeight 2) (q : Plane) (t a b c : ℕ) :
    fluxW ω q (2 * t) (2 * a) (2 * b) (2 * c) / boxW ω (2 * t) (2 * a) (2 * b) (2 * c) ≤
        fluxW (mkStep ω) q t a b c / boxW (mkStep ω) t a b c ↔
      twLoss ω q hooft t a b c ≤ loss ω t a b c := by
  have h := twRatio_ge_iff ω q hooft t a b c
  rw [dblT_hooft, twRatio_eq_flux, twRatio_eq_flux] at h
  rw [← h]
  constructor <;> intro h' <;> linarith

/-- **At Wilson's weight, on the boxes of `fluxFrac`**: the heat inequality on the box `L₀ × (2L₀)³` is exactly that the tree's
flux fraction of Wilson's theory at the period `2L₀` is at most the flux fraction of the blocked weight at the period `L₀`. -/
theorem fluxFrac_step_iff {β : ℝ} (hβ : 0 ≤ β) (L₀ : ℕ) [NeZero L₀] :
    fluxFrac 2 negOne_central negOne_sq β (2 * L₀) ≤
        fluxW (mkStep (wilson 2 hβ)) q01 L₀ (2 * L₀) (2 * L₀) (2 * L₀) / boxW (mkStep (wilson 2 hβ)) L₀ (2 * L₀) (2 * L₀) (2 * L₀) ↔
      twLoss (wilson 2 hβ) q01 hooft L₀ (2 * L₀) (2 * L₀) (2 * L₀) ≤ loss (wilson 2 hβ) L₀ (2 * L₀) (2 * L₀) (2 * L₀) := by
  have : NeZero (2 * L₀) := ⟨by have := NeZero.ne L₀; omega⟩
  have : NeZero (2 * (2 * L₀)) := ⟨by have := NeZero.ne L₀; omega⟩
  rw [← fluxFracW_step_iff]
  unfold fluxFrac
  rw [fluxZ_eq hβ, ← boxW_wilson hβ]

end RH.TwistJoin

end

#print axioms RH.TwistJoin.partS_wilson_eq_sigZ
#print axioms RH.TwistJoin.hooft_eq_pt
#print axioms RH.TwistJoin.cs_boxTw
#print axioms RH.TwistJoin.boxWTw_wilson_place
#print axioms RH.TwistJoin.boxWTw_wilson
#print axioms RH.TwistJoin.boxWTw_wilson_place_eq
#print axioms RH.TwistJoin.plane_q02
#print axioms RH.TwistJoin.plane_q03
#print axioms RH.TwistJoin.cs_boxTw02
#print axioms RH.TwistJoin.cs_boxTw03
#print axioms RH.TwistJoin.boxWTw_wilson_q02
#print axioms RH.TwistJoin.boxWTw_wilson_q03
#print axioms RH.TwistJoin.boxWTw_wilson_q01
#print axioms RH.TwistJoin.boxWTw_wilson_cube
#print axioms RH.TwistJoin.boxWTw_wilson_twistedZ
#print axioms RH.TwistJoin.twRatio_wilson_cube
#print axioms RH.TwistJoin.twRatio_wilson_le
#print axioms RH.TwistJoin.tw_fine_le
#print axioms RH.TwistJoin.seamZ_fine_le
#print axioms RH.TwistJoin.noFluxZ_eq
#print axioms RH.TwistJoin.fluxZ_eq
#print axioms RH.TwistJoin.twRatio_eq_flux
#print axioms RH.TwistJoin.noFluxW_big_le_small
#print axioms RH.TwistJoin.noFluxZ_big_le_small
#print axioms RH.TwistJoin.fluxW_big_le_small_iff
#print axioms RH.TwistJoin.abs_loss_le
#print axioms RH.TwistJoin.fluxW_big_le_small_of_twLoss
#print axioms RH.TwistJoin.fluxZ_big_le_small_of_twLoss
#print axioms RH.TwistJoin.fluxFracW_step_iff
#print axioms RH.TwistJoin.fluxFrac_step_iff
