import Vendor.Whole.Dec25.WeakCoupling.LinkTurn

/-!
# One link of the four-dimensional SU(2) lattice, with every plaquette in the weight: the drop

Wilson's state on `(ℤ/L)⁴`, all plaquettes in the weight. A uniform twist in the plane `ρ, σ` acts on the two plaquettes of that plane that meet at the link
`(x, ρ)`, with opposite signs when both are read at the end of the link. `linkDrop` is the part of the variance of the twist current removed by integrating
that one link, all others held.

* **`linkDrop_ge`**: for `L ≥ 2`, `β > 0` and `m > 0` the mean of `½tr` over the plaquette, the drop is at least `m³ / (36 + 27 m + 6 m/β)`.
* **`linkDrop_pos_uniform`**: at `β ≥ 256` it is at least `1/400`, on every size of lattice and however weak the coupling.
* `linkDrop_add`: terms of the current that do not contain the link change nothing, so the same bound holds for a current that runs over every plaquette of
  the lattice, when these two are read at the end of the link and no other is read through it.

How: turning the link gives exact identities (`stein_right`). They say that the test function `S × B + (2/β) B` averages to zero with the other links held
(`trial_zero_full`), and bound its size. Turning the next link of the plaquette bounds the current from below (`current_sq_ge`). A rotation of the colours,
the same at every site, removes the cross terms (`cyc`). No bound on the size of a single plaquette is used, only its mean.

One link, one scale: no blocks. The constant `1/400` is not sharp.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SharedLink

open MeasureTheory ProbabilityTheory StatementsV3 YMCentre.Toy2D RH.ScaleSplit Filter Topology Finset
open YMCentre.StrongCoupling (updateLink staple forwardStaple backwardStaple shiftBack shiftBack_ne_self latticeShift_shiftBack)
open YMIRBasin.ConcreteLink (latticeShift_ne_self one_ne_zero_zmod Link)

section Lattice

variable {L : ℕ} [NeZero L] {β : ℝ} {x : LatticeSite L} {ρ σ : Fin 4}

lemma ic {F : LatticeConfig 2 L → ℝ} (hF : Continuous F) : Integrable F (wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  exact cfg_integrable hF _

/-! ### Integration by parts for one link -/

lemma energy_right (hL : 2 ≤ L) (a : Axis3) (U : LatticeConfig 2 L) : HasDerivAt (fun s => -wilsonAction 2 L β (turnR x ρ a s U))
    (β * -(lf c1 wS (read8 x ρ σ U) * a.a1 + lf c2 wS (read8 x ρ σ U) * a.a2 + lf c3 wS (read8 x ρ σ U) * a.a3)) 0 := by
  obtain ⟨C, hC⟩ := action_link hL β U x ρ
  refine (((d0 a wS (read8 x ρ σ U)).const_mul β).const_add C).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [turnR, hC]
  rw [← lf_wS c0 U x ρ σ]
  simp only [read8, one_mul, mul_assoc]

/-- **Turning the link from the right.** -/
theorem stein_right (hL : 2 ≤ L) (σ : Fin 4) (a : Axis3) {F F' : LatticeConfig 2 L → ℝ} (hF : Continuous F) (hF' : Continuous F')
    (hd : ∀ U, HasDerivAt (fun s => F (turnR x ρ a s U)) (F' U) 0) {χ : LatticeConfig 2 L → ℝ} (hχm : Measurable χ) (hχb : ∀ U, |χ U| ≤ 1)
    (hχ : ∀ U g, χ (updateLink U x ρ g) = χ U) :
    ∫ U, χ U * (F' U + F U * (β * -(lf c1 wS (read8 x ρ σ U) * a.a1 + lf c2 wS (read8 x ρ σ U) * a.a2 + lf c3 wS (read8 x ρ σ U) * a.a3)))
      ∂(wilsonLaw L β) = 0 := by
  have h1 := continuous_lf8 (L := L) continuous_c1 wS x ρ σ
  have h2 := continuous_lf8 (L := L) continuous_c2 wS x ρ σ
  have h3 := continuous_lf8 (L := L) continuous_c3 wS x ρ σ
  exact gibbs_stein (turnR_cont x ρ a) (turnR_zero x ρ a) (turnR_add x ρ a) (fun s => turn_preserving x ρ (rot a s) 1)
    (wilsonAction_continuous 2 L β).neg
    (continuous_const.mul (((h1.mul continuous_const).add (h2.mul continuous_const)).add (h3.mul continuous_const)).neg) hF hF'
    (energy_right hL a) hd hχm hχb (fun s U => hχ U _)

/-- The sum over the plaquettes at the link `(y, σ)`, read at its start. -/
def startSum (f : SUN 2 → ℝ) (y : LatticeSite L) (σ : Fin 4) (U : LatticeConfig 2 L) : ℝ := ∑ j : Fin 6, f (U y σ * staple U y σ j)

lemma continuous_startSum {f : SUN 2 → ℝ} (hf : Continuous f) (y : LatticeSite L) (σ : Fin 4) : Continuous (startSum f y σ) := by
  unfold startSum
  exact continuous_finsetSum _ fun j _ => hf.comp ((continuous_link y σ).mul (continuous_staple y σ j))

lemma startSum_turnL (hL : 2 ≤ L) (f : SUN 2 → ℝ) (y : LatticeSite L) (σ : Fin 4) (s : ℝ) (U : LatticeConfig 2 L) :
    startSum f y σ (turnL y σ ax1 s U) = ∑ j : Fin 6, f (rot ax1 s * (U y σ * staple U y σ j)) := by
  unfold startSum turnL
  rw [updateLink_same, staple_update hL]
  simp only [mul_one, mul_assoc]

lemma energy_left (hL : 2 ≤ L) (y : LatticeSite L) (σ : Fin 4) (U : LatticeConfig 2 L) :
    HasDerivAt (fun s => -wilsonAction 2 L β (turnL y σ ax1 s U)) (β * -startSum c1 y σ U) 0 := by
  obtain ⟨C, hC⟩ := action_link hL β U y σ
  have h : HasDerivAt (fun s => ∑ j : Fin 6, c0 (rot ax1 s * (U y σ * staple U y σ j))) (∑ j : Fin 6, -c1 (U y σ * staple U y σ j)) 0 :=
    HasDerivAt.fun_sum fun j _ => left_c0 _
  refine (((h.const_mul β).const_add C).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · simp only [turnL, hC, mul_one]
    congr 2
    exact sum_congr rfl fun j _ => by rw [half_comm, mul_assoc]
  · rw [startSum, sum_neg_distrib]

/-- **Turning a link from the left.** -/
theorem stein_left (hL : 2 ≤ L) (y : LatticeSite L) (σ : Fin 4) {F F' : LatticeConfig 2 L → ℝ} (hF : Continuous F) (hF' : Continuous F')
    (hd : ∀ U, HasDerivAt (fun s => F (turnL y σ ax1 s U)) (F' U) 0) :
    ∫ U, (F' U + F U * (β * -startSum c1 y σ U)) ∂(wilsonLaw L β) = 0 := by
  have h := gibbs_stein (χ := fun _ => 1) (c := 1) (turnL_cont y σ ax1) (turnL_zero y σ ax1) (turnL_add y σ ax1)
    (fun s => turn_preserving y σ 1 (rot ax1 s)) (wilsonAction_continuous 2 L β).neg
    (continuous_const.mul (continuous_startSum continuous_c1 y σ).neg) hF hF' (energy_left hL y σ) hd measurable_const (by simp) (fun _ _ => rfl)
  simp only [one_mul] at h
  exact h

/-! ### A rotation of the colours -/

lemma turn_c1 (U : SUN 2) : c1 (turn * U * turn⁻¹) = c2 U := by coords
lemma turn_c2 (U : SUN 2) : c2 (turn * U * turn⁻¹) = c3 U := by coords
lemma turn_c3 (U : SUN 2) : c3 (turn * U * turn⁻¹) = c1 U := by coords

lemma read8_gauge (U : LatticeConfig 2 L) (g : SUN 2) : read8 x ρ σ (gaugeTransform (fun _ => g) U) = fun j => g * read8 x ρ σ U j * g⁻¹ := by
  have hf : ∀ σ', forwardStaple (gaugeTransform (fun _ => g) U) x ρ σ' = g * forwardStaple U x ρ σ' * g⁻¹ := fun σ' => by
    unfold forwardStaple gaugeTransform; group
  have hb : ∀ σ', backwardStaple (gaugeTransform (fun _ => g) U) x ρ σ' = g * backwardStaple U x ρ σ' * g⁻¹ := fun σ' => by
    unfold backwardStaple gaugeTransform; group
  have hl : gaugeTransform (fun _ => g) U x ρ = g * U x ρ * g⁻¹ := rfl
  have hr : ∀ j, rest8 (gaugeTransform (fun _ => g) U) x ρ σ j = g * rest8 U x ρ σ j * g⁻¹ := fun j => by
    unfold rest8 staple
    fin_cases j <;> simp only [hf, hb] <;> rfl
  funext j
  unfold read8
  rw [hr, hl]; group

/-- **The three axes may be relabelled in turn.** -/
lemma cyc (Φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    ∫ U, Φ (lf c1 wS (read8 x ρ σ U)) (lf c2 wS (read8 x ρ σ U)) (lf c3 wS (read8 x ρ σ U)) (lf c1 wB (read8 x ρ σ U)) (lf c2 wB (read8 x ρ σ U))
        (lf c3 wB (read8 x ρ σ U)) ∂(wilsonLaw L β) =
      ∫ U, Φ (lf c2 wS (read8 x ρ σ U)) (lf c3 wS (read8 x ρ σ U)) (lf c1 wS (read8 x ρ σ U)) (lf c2 wB (read8 x ρ σ U)) (lf c3 wB (read8 x ρ σ U))
        (lf c1 wB (read8 x ρ σ U)) ∂(wilsonLaw L β) := by
  rw [wilsonLaw_mean, wilsonLaw_mean, ← wilsonExpectation_gaugeTransform 2 L β (fun _ => turn)]
  congr 1; ext U
  simp only [read8_gauge, lf, turn_c1, turn_c2, turn_c3]

/-! ### The identities -/

lemma abs_S0_le (U : LatticeConfig 2 L) : lf c0 wS (read8 x ρ σ U) ≤ 6 := by
  have h := lf_wS c0 U x ρ σ (U x ρ)
  have e : lf c0 wS (read8 x ρ σ U) = ∑ j : Fin 6, c0 (staple U x ρ j * U x ρ) := h
  rw [e]
  calc _ ≤ ∑ _j : Fin 6, (1 : ℝ) := sum_le_sum fun j _ => c0_le_one _
    _ = 6 := by simp

lemma abs_B0_le (U : LatticeConfig 2 L) : |lf c0 wB (read8 x ρ σ U)| ≤ 2 := by
  rw [lf_wB]
  have h1 := abs_le.mp (abs_c0_le (forwardStaple U x ρ σ * U x ρ))
  have h2 := abs_le.mp (abs_c0_le (backwardStaple U x ρ σ * U x ρ))
  exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-- `β E[S₁²] ≤ 6`. -/
lemma S_sq_le (hL : 2 ≤ L) (hσ : σ ≠ ρ) : β * ∫ U, lf c1 wS (read8 x ρ σ U) ^ 2 ∂(wilsonLaw L β) ≤ 6 := by
  have := wilsonLaw_prob (L := L) β
  have k0 := continuous_lf8 (L := L) continuous_c0 wS x ρ σ
  have k1 := continuous_lf8 (L := L) continuous_c1 wS x ρ σ
  have h := stein_right (β := β) (x := x) (ρ := ρ) hL σ ax1 (F := fun U => lf c1 wS (read8 x ρ σ U)) (F' := fun U => lf c0 wS (read8 x ρ σ U)) k1 k0 (fun U => by
    simp only [read8_turnR hL x hσ]
    refine (d1 ax1 wS (read8 x ρ σ U)).congr_deriv ?_
    simp [ax1]) (χ := fun _ => 1) measurable_const (by simp) (fun _ _ => rfl)
  have e : ∫ U, (lf c0 wS (read8 x ρ σ U) - β * lf c1 wS (read8 x ρ σ U) ^ 2) ∂(wilsonLaw L β) = 0 := by
    rw [← h]; congr 1; ext U; simp only [ax1]; ring
  have i2 : Integrable (fun U => β * lf c1 wS (read8 x ρ σ U) ^ 2) (wilsonLaw L β) := (ic (k1.pow 2)).const_mul β
  rw [integral_sub (ic k0) i2, integral_const_mul] at e
  have h6 : ∫ U, lf c0 wS (read8 x ρ σ U) ∂(wilsonLaw L β) ≤ ∫ _U, (6 : ℝ) ∂(wilsonLaw L β) := integral_mono (ic k0) (integrable_const _) abs_S0_le
  rw [integral_const] at h6
  simp only [probReal_univ, one_smul] at h6
  linarith

/-- The square of the current, all three components. -/
def Bsq (x : LatticeSite L) (ρ σ : Fin 4) (U : LatticeConfig 2 L) : ℝ :=
  lf c1 wB (read8 x ρ σ U) ^ 2 + lf c2 wB (read8 x ρ σ U) ^ 2 + lf c3 wB (read8 x ρ σ U) ^ 2

lemma continuous_Bsq : Continuous (Bsq (L := L) x ρ σ) :=
  (((continuous_lf8 continuous_c1 wB x ρ σ).pow 2).add ((continuous_lf8 continuous_c2 wB x ρ σ).pow 2)).add ((continuous_lf8 continuous_c3 wB x ρ σ).pow 2)

lemma Bsq_mean : ∫ U, Bsq x ρ σ U ∂(wilsonLaw L β) = 3 * ∫ U, lf c1 wB (read8 x ρ σ U) ^ 2 ∂(wilsonLaw L β) := by
  have h1 := cyc (L := L) (β := β) (x := x) (ρ := ρ) (σ := σ) fun _ _ _ b1 _ _ => b1 ^ 2
  have h2 := cyc (L := L) (β := β) (x := x) (ρ := ρ) (σ := σ) fun _ _ _ _ b2 _ => b2 ^ 2
  have i1 : Integrable (fun U => lf c1 wB (read8 x ρ σ U) ^ 2) (wilsonLaw L β) := ic ((continuous_lf8 (L := L) continuous_c1 wB x ρ σ).pow 2)
  have i2 : Integrable (fun U => lf c2 wB (read8 x ρ σ U) ^ 2) (wilsonLaw L β) := ic ((continuous_lf8 (L := L) continuous_c2 wB x ρ σ).pow 2)
  have i3 : Integrable (fun U => lf c3 wB (read8 x ρ σ U) ^ 2) (wilsonLaw L β) := ic ((continuous_lf8 (L := L) continuous_c3 wB x ρ σ).pow 2)
  have i12 : Integrable (fun U => lf c1 wB (read8 x ρ σ U) ^ 2 + lf c2 wB (read8 x ρ σ U) ^ 2) (wilsonLaw L β) := i1.add i2
  unfold Bsq
  rw [integral_add i12 i3, integral_add i1 i2, ← h2, ← h1]; ring

lemma amgm {m : ℝ} (hm : 0 < m) (s u v : ℝ) (hv : |v| ≤ 2) : s * (2 * u * v) ≤ (m / 3) * s ^ 2 + (12 / m) * u ^ 2 := by
  have h1 : s * (2 * u * v) ≤ 4 * (|s| * |u|) := by
    calc s * (2 * u * v) ≤ |s * (2 * u * v)| := le_abs_self _
      _ = 2 * (|s| * |u|) * |v| := by rw [abs_mul, abs_mul, abs_mul, abs_two]; ring
      _ ≤ 2 * (|s| * |u|) * 2 := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = _ := by ring
  have h2 : (m / 3) * |s| ^ 2 + (12 / m) * |u| ^ 2 - 4 * (|s| * |u|) = (m * |s| - 6 * |u|) ^ 2 / (3 * m) := by field_simp; ring
  have h3 : 0 ≤ (m * |s| - 6 * |u|) ^ 2 / (3 * m) := by positivity
  rw [sq_abs, sq_abs] at h2
  linarith

lemma real_step {β m b S : ℝ} (hβ : 0 < β) (hm : 0 < m) (hS : β * S ≤ 6) (hmb : m ^ 2 ≤ 6 * β * b) : (m / 3) * S + (12 / m) * b ≤ 24 / m * b := by
  have h2 : β * (S * m ^ 2) ≤ β * (36 * b) := by nlinarith [mul_le_mul_of_nonneg_right hS (sq_nonneg m)]
  have h1 : S ≤ 36 * b / m ^ 2 := (le_div_iff₀ (by positivity)).mpr (le_of_mul_le_mul_left h2 hβ)
  have h3 : (m / 3) * (36 * b / m ^ 2) = (12 / m) * b := by field_simp; ring
  have h4 : 24 / m * b = (12 / m) * b + (12 / m) * b := by ring
  linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ m / 3 by positivity)]

lemma SB_cross (hL : 2 ≤ L) (hσ : σ ≠ ρ) (hβ : 0 < β) {m : ℝ} (hm : 0 < m)
    (hmb : m ^ 2 ≤ 6 * β * ∫ U, lf c1 wB (read8 x ρ σ U) ^ 2 ∂(wilsonLaw L β)) :
    ∫ U, lf c1 wS (read8 x ρ σ U) * (2 * lf c1 wB (read8 x ρ σ U) * lf c0 wB (read8 x ρ σ U)) ∂(wilsonLaw L β) ≤
      24 / m * ∫ U, lf c1 wB (read8 x ρ σ U) ^ 2 ∂(wilsonLaw L β) := by
  have k1 := continuous_lf8 (L := L) continuous_c1 wS x ρ σ
  have l0 := continuous_lf8 (L := L) continuous_c0 wB x ρ σ
  have l1 := continuous_lf8 (L := L) continuous_c1 wB x ρ σ
  have i2 : Integrable (fun U => lf c1 wS (read8 x ρ σ U) * (2 * lf c1 wB (read8 x ρ σ U) * lf c0 wB (read8 x ρ σ U))) (wilsonLaw L β) :=
    ic (k1.mul ((continuous_const.mul l1).mul l0))
  have j1 : Integrable (fun U => (m / 3) * lf c1 wS (read8 x ρ σ U) ^ 2) (wilsonLaw L β) := Integrable.const_mul (ic (k1.pow 2)) (m / 3)
  have j2 : Integrable (fun U => (12 / m) * lf c1 wB (read8 x ρ σ U) ^ 2) (wilsonLaw L β) := Integrable.const_mul (ic (l1.pow 2)) (12 / m)
  have h := integral_mono i2 (j1.add j2) fun U => amgm hm (lf c1 wS (read8 x ρ σ U)) (lf c1 wB (read8 x ρ σ U)) (lf c0 wB (read8 x ρ σ U)) (abs_B0_le U)
  have a := integral_add j1 j2
  rw [integral_const_mul, integral_const_mul] at a
  exact le_trans (h.trans_eq a) (real_step hβ hm (S_sq_le hL hσ) hmb)

/-- `β E[S₁² |B|²] ≤ (18 + 24/m) E[B₁²]` for any `m > 0` with `m² ≤ 6 β E[B₁²]`. -/
lemma SB_le (hL : 2 ≤ L) (hσ : σ ≠ ρ) (hβ : 0 < β) {m : ℝ} (hm : 0 < m) (hmb : m ^ 2 ≤ 6 * β * ∫ U, lf c1 wB (read8 x ρ σ U) ^ 2 ∂(wilsonLaw L β)) :
    β * ∫ U, lf c1 wS (read8 x ρ σ U) ^ 2 * Bsq x ρ σ U ∂(wilsonLaw L β) ≤ (18 + 24 / m) * ∫ U, lf c1 wB (read8 x ρ σ U) ^ 2 ∂(wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  set b := ∫ U, lf c1 wB (read8 x ρ σ U) ^ 2 ∂(wilsonLaw L β) with hb
  have k0 := continuous_lf8 (L := L) continuous_c0 wS x ρ σ
  have k1 := continuous_lf8 (L := L) continuous_c1 wS x ρ σ
  have l0 := continuous_lf8 (L := L) continuous_c0 wB x ρ σ
  have l1 := continuous_lf8 (L := L) continuous_c1 wB x ρ σ
  have kB := continuous_Bsq (L := L) (x := x) (ρ := ρ) (σ := σ)
  have h := stein_right (β := β) (x := x) (ρ := ρ) hL σ ax1 (F := fun U => lf c1 wS (read8 x ρ σ U) * Bsq x ρ σ U)
    (F' := fun U => lf c0 wS (read8 x ρ σ U) * Bsq x ρ σ U + lf c1 wS (read8 x ρ σ U) * (2 * lf c1 wB (read8 x ρ σ U) * lf c0 wB (read8 x ρ σ U)))
    (k1.mul kB) ((k0.mul kB).add (k1.mul ((continuous_const.mul l1).mul l0))) (fun U => by
      unfold Bsq
      simp only [read8_turnR hL x hσ]
      have e1 := d1 ax1 wS (read8 x ρ σ U)
      have f1 := (d1 ax1 wB (read8 x ρ σ U)).fun_pow 2
      have f2 := (d2 ax1 wB (read8 x ρ σ U)).fun_pow 2
      have f3 := (d3 ax1 wB (read8 x ρ σ U)).fun_pow 2
      refine (e1.fun_mul ((f1.fun_add f2).fun_add f3)).congr_deriv ?_
      simp only [rot_zero, mul_one, ax1]
      push_cast; ring) (χ := fun _ => 1) measurable_const (by simp) (fun _ _ => rfl)
  have i1 := ic (β := β) (k0.mul kB)
  have i2 : Integrable (fun U => lf c1 wS (read8 x ρ σ U) * (2 * lf c1 wB (read8 x ρ σ U) * lf c0 wB (read8 x ρ σ U))) (wilsonLaw L β) :=
    ic (k1.mul ((continuous_const.mul l1).mul l0))
  have i3 : Integrable (fun U => lf c1 wS (read8 x ρ σ U) ^ 2 * Bsq x ρ σ U) (wilsonLaw L β) := ic ((k1.pow 2).mul kB)
  have e : β * ∫ U, lf c1 wS (read8 x ρ σ U) ^ 2 * Bsq x ρ σ U ∂(wilsonLaw L β) = (∫ U, lf c0 wS (read8 x ρ σ U) * Bsq x ρ σ U ∂(wilsonLaw L β)) +
      ∫ U, lf c1 wS (read8 x ρ σ U) * (2 * lf c1 wB (read8 x ρ σ U) * lf c0 wB (read8 x ρ σ U)) ∂(wilsonLaw L β) := by
    have e' : ∫ U, ((lf c0 wS (read8 x ρ σ U) * Bsq x ρ σ U + lf c1 wS (read8 x ρ σ U) * (2 * lf c1 wB (read8 x ρ σ U) * lf c0 wB (read8 x ρ σ U))) -
        β * (lf c1 wS (read8 x ρ σ U) ^ 2 * Bsq x ρ σ U)) ∂(wilsonLaw L β) = 0 := by
      rw [← h]; congr 1; ext U; simp only [ax1]; ring
    have i12 : Integrable (fun U => lf c0 wS (read8 x ρ σ U) * Bsq x ρ σ U +
        lf c1 wS (read8 x ρ σ U) * (2 * lf c1 wB (read8 x ρ σ U) * lf c0 wB (read8 x ρ σ U))) (wilsonLaw L β) := i1.add i2
    have i1' : Integrable (fun U => lf c0 wS (read8 x ρ σ U) * Bsq x ρ σ U) (wilsonLaw L β) := i1
    rw [integral_sub i12 (i3.const_mul β), integral_add i1' i2, integral_const_mul] at e'
    linarith
  have g1 : ∫ U, lf c0 wS (read8 x ρ σ U) * Bsq x ρ σ U ∂(wilsonLaw L β) ≤ 18 * b := by
    calc _ ≤ ∫ U, 6 * Bsq x ρ σ U ∂(wilsonLaw L β) := integral_mono i1 ((ic kB).const_mul 6) fun U =>
          mul_le_mul_of_nonneg_right (abs_S0_le U) (by unfold Bsq; positivity)
      _ = _ := by rw [integral_const_mul, Bsq_mean, ← hb]; ring
  have g2 := SB_cross (x := x) hL hσ hβ hm hmb
  rw [← hb] at g2
  rw [e]; linarith

/-! ### The current is not small -/

lemma forward_turnL (hL : 2 ≤ L) (hσ : σ ≠ ρ) (s : ℝ) (U : LatticeConfig 2 L) :
    forwardStaple (turnL (latticeShift x ρ) σ ax1 s U) x ρ σ * turnL (latticeShift x ρ) σ ax1 s U x ρ = rot ax1 s * (forwardStaple U x ρ σ * U x ρ) := by
  unfold forwardStaple turnL
  rw [updateLink_same, updateLink_of_ne U _ (fun hc => hσ hc.2.symm), updateLink_of_ne U _ (fun hc => latticeShift_ne_self hL x ρ hc.1.symm),
    updateLink_of_ne U _ (fun hc => hσ hc.2.symm)]
  group

lemma backward_turnL (hL : 2 ≤ L) (hσ : σ ≠ ρ) (s : ℝ) (U : LatticeConfig 2 L) :
    backwardStaple (turnL (latticeShift x ρ) σ ax1 s U) x ρ σ * turnL (latticeShift x ρ) σ ax1 s U x ρ = backwardStaple U x ρ σ * U x ρ := by
  have h1 : latticeShift (shiftBack x σ) ρ ≠ latticeShift x ρ := fun hc => by
    have : shiftBack x σ = x := by unfold latticeShift at hc; exact add_right_cancel hc
    exact shiftBack_ne_self hL x σ this
  have h2 : shiftBack x σ ≠ latticeShift x ρ := fun hc => by
    have h := congrFun hc ρ
    unfold shiftBack latticeShift at h
    simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hσ.symm, sub_zero] at h
    exact one_ne_zero_zmod hL (by simpa using h.symm)
  unfold backwardStaple turnL
  rw [updateLink_of_ne U _ (fun hc => h1 hc.1), updateLink_of_ne U _ (fun hc => hσ hc.2.symm), updateLink_of_ne U _ (fun hc => h2 hc.1),
    updateLink_of_ne U _ (fun hc => hσ hc.2.symm)]

/-- **`m² ≤ 6 β E[B₁²]`**, `m` the mean of `½tr` over the plaquette. -/
theorem current_sq_ge (hL : 2 ≤ L) (hσ : σ ≠ ρ) (hβ : 0 < β) :
    meanFull L β x ρ σ ^ 2 ≤ 6 * β * ∫ U, lf c1 wB (read8 x ρ σ U) ^ 2 ∂(wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  set y := latticeShift x ρ with hy
  have l1 := continuous_lf8 (L := L) continuous_c1 wB x ρ σ
  have cS := continuous_startSum (L := L) continuous_c1 y σ
  have cS0 := continuous_startSum (L := L) continuous_c0 y σ
  have cP : Continuous fun U : LatticeConfig 2 L => c0 (forwardStaple U x ρ σ * U x ρ) :=
    continuous_c0.comp ((continuous_forward x ρ σ).mul (continuous_link x ρ))
  have h1 := stein_left (β := β) hL y σ (F := fun U => lf c1 wB (read8 x ρ σ U)) (F' := fun U => c0 (forwardStaple U x ρ σ * U x ρ)) l1 cP (fun U => by
    simp only [lf_wB, hy, forward_turnL hL hσ, backward_turnL hL hσ]
    exact (left_c1 _).sub_const _)
  have h2 := stein_left (β := β) hL y σ (F := startSum c1 y σ) (F' := startSum c0 y σ) cS cS0 (fun U => by
    simp only [startSum_turnL hL]
    exact HasDerivAt.fun_sum fun j _ => left_c1 _)
  have hm : meanFull L β x ρ σ = ∫ U, c0 (forwardStaple U x ρ σ * U x ρ) ∂(wilsonLaw L β) := by
    unfold meanFull; congr 1; ext U
    rw [half_comm]; congr 1
    unfold plaquetteHolonomy forwardStaple; group
  have e1 : meanFull L β x ρ σ = β * ∫ U, lf c1 wB (read8 x ρ σ U) * startSum c1 y σ U ∂(wilsonLaw L β) := by
    have i : Integrable (fun U => lf c1 wB (read8 x ρ σ U) * (β * -startSum c1 y σ U)) (wilsonLaw L β) := ic (l1.mul (continuous_const.mul cS.neg))
    rw [integral_add (ic cP) i] at h1
    have e : ∫ U, lf c1 wB (read8 x ρ σ U) * (β * -startSum c1 y σ U) ∂(wilsonLaw L β) = -(β * ∫ U, lf c1 wB (read8 x ρ σ U) * startSum c1 y σ U ∂(wilsonLaw L β)) := by
      rw [← integral_const_mul, ← integral_neg]; congr 1; ext U; ring
    rw [hm]; linarith
  have e2 : β * ∫ U, startSum c1 y σ U ^ 2 ∂(wilsonLaw L β) ≤ 6 := by
    have i : Integrable (fun U => startSum c1 y σ U * (β * -startSum c1 y σ U)) (wilsonLaw L β) := ic (cS.mul (continuous_const.mul cS.neg))
    rw [integral_add (ic cS0) i] at h2
    have e : ∫ U, startSum c1 y σ U * (β * -startSum c1 y σ U) ∂(wilsonLaw L β) = -(β * ∫ U, startSum c1 y σ U ^ 2 ∂(wilsonLaw L β)) := by
      rw [← integral_const_mul, ← integral_neg]; congr 1; ext U; ring
    have h6 : ∫ U, startSum c0 y σ U ∂(wilsonLaw L β) ≤ ∫ _U, (6 : ℝ) ∂(wilsonLaw L β) := integral_mono (ic cS0) (integrable_const _) fun U => by
      calc _ ≤ ∑ _j : Fin 6, (1 : ℝ) := sum_le_sum fun j _ => c0_le_one _
        _ = 6 := by simp
    rw [integral_const] at h6
    simp only [probReal_univ, one_smul] at h6
    linarith
  have mem : ∀ {F : LatticeConfig 2 L → ℝ}, Continuous F → MemLp F 2 (wilsonLaw L β) := fun {F} hF =>
    (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mpr (ic (hF.pow 2))
  have hcs := sq_integral_mul_le (mem l1) (mem cS)
  have hb0 : 0 ≤ ∫ U, lf c1 wB (read8 x ρ σ U) ^ 2 ∂(wilsonLaw L β) := integral_nonneg fun _ => sq_nonneg _
  rw [e1, mul_pow]
  calc β ^ 2 * (∫ U, lf c1 wB (read8 x ρ σ U) * startSum c1 y σ U ∂(wilsonLaw L β)) ^ 2
      ≤ β ^ 2 * ((∫ U, lf c1 wB (read8 x ρ σ U) ^ 2 ∂(wilsonLaw L β)) * ∫ U, startSum c1 y σ U ^ 2 ∂(wilsonLaw L β)) := mul_le_mul_of_nonneg_left hcs (sq_nonneg β)
    _ = (β * ∫ U, lf c1 wB (read8 x ρ σ U) ^ 2 ∂(wilsonLaw L β)) * (β * ∫ U, startSum c1 y σ U ^ 2 ∂(wilsonLaw L β)) := by ring
    _ ≤ (β * ∫ U, lf c1 wB (read8 x ρ σ U) ^ 2 ∂(wilsonLaw L β)) * 6 := mul_le_mul_of_nonneg_left e2 (mul_nonneg hβ.le hb0)
    _ = _ := by ring

/-! ### The drop -/

/-- What is seen when every link but `(x, ρ)` is held. -/
@[instance_reducible] def others (x : LatticeSite L) (ρ : Fin 4) : MeasurableSpace (LatticeConfig 2 L) :=
  MeasurableSpace.comap (fun (U : LatticeConfig 2 L) (l : {l : Link L // l ≠ (x, ρ)}) => U l.1.1 l.1.2) inferInstance

lemma others_le : others x ρ ≤ (inferInstance : MeasurableSpace (LatticeConfig 2 L)) := by
  refine Measurable.comap_le (measurable_pi_lambda _ fun l => ?_)
  exact (continuous_link l.1.1 l.1.2).measurable

/-- The current of a uniform twist in the plane `ρ, σ`, on the plaquettes that meet at the link `(x, ρ)`. -/
def linkCurrent (β : ℝ) (x : LatticeSite L) (ρ σ : Fin 4) (U : LatticeConfig 2 L) : ℝ := β * lf tw wB (read8 x ρ σ U)

/-- **The drop:** the part of the current's variance removed by integrating the link `(x, ρ)`, in Wilson's state of the full lattice. -/
def linkDrop (β : ℝ) (x : LatticeSite L) (ρ σ : Fin 4) : ℝ := ∫ U, (Var[linkCurrent β x ρ σ; wilsonLaw L β | others x ρ]) U ∂(wilsonLaw L β)

/-- The test function. -/
def test (β : ℝ) (x : LatticeSite L) (ρ σ : Fin 4) (U : LatticeConfig 2 L) : ℝ := cross c2 c3 wS wB (read8 x ρ σ U) + (2 / β) * lf c1 wB (read8 x ρ σ U)

lemma continuous_test : Continuous (test (L := L) β x ρ σ) :=
  ((continuous_cross continuous_c2 continuous_c3 wS wB).comp (continuous_read8 x ρ σ)).add (continuous_const.mul (continuous_lf8 continuous_c1 wB x ρ σ))

lemma memLp_cfg {F : LatticeConfig 2 L → ℝ} (hF : Continuous F) : MemLp F 2 (wilsonLaw L β) :=
  (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mpr (ic (hF.pow 2))

/-- **With every other link held, the test function averages to zero.** -/
theorem trial_zero_full (hL : 2 ≤ L) (hσ : σ ≠ ρ) (hβ : β ≠ 0) : (wilsonLaw L β)[test β x ρ σ | others x ρ] =ᵐ[wilsonLaw L β] 0 := by
  have := wilsonLaw_prob (L := L) β
  refine (ae_eq_condExp_of_forall_setIntegral_eq others_le (ic continuous_test) (fun _ _ _ => integrableOn_zero) (fun s hs _ => ?_)
    aestronglyMeasurable_zero).symm
  have hsm : MeasurableSet s := others_le s hs
  have hinv : ∀ (U : LatticeConfig 2 L) (g : SUN 2), updateLink U x ρ g ∈ s ↔ U ∈ s := fun U g => by
    obtain ⟨T, -, rfl⟩ := hs
    have e : (fun l : {l : Link L // l ≠ (x, ρ)} => updateLink U x ρ g l.1.1 l.1.2) = fun l : {l : Link L // l ≠ (x, ρ)} => U l.1.1 l.1.2 := by
      funext l
      exact updateLink_of_ne U g fun hc => l.2 (Prod.ext hc.1 hc.2)
    simp only [Set.mem_preimage]
    rw [e]
  set χ : LatticeConfig 2 L → ℝ := s.indicator fun _ => 1 with hχ
  have hχm : Measurable χ := measurable_const.indicator hsm
  have hχb : ∀ U, |χ U| ≤ 1 := fun U => by by_cases h : U ∈ s <;> simp [hχ, h]
  have hχi : ∀ U g, χ (updateLink U x ρ g) = χ U := fun U g => by
    by_cases h : U ∈ s
    · simp [hχ, h, (hinv U g).mpr h]
    · simp [hχ, h, mt (hinv U g).mp h]
  have k2 := continuous_lf8 (L := L) continuous_c2 wS x ρ σ
  have k3 := continuous_lf8 (L := L) continuous_c3 wS x ρ σ
  have l1 := continuous_lf8 (L := L) continuous_c1 wB x ρ σ
  have l2 := continuous_lf8 (L := L) continuous_c2 wB x ρ σ
  have l3 := continuous_lf8 (L := L) continuous_c3 wB x ρ σ
  have h2 := stein_right (β := β) (x := x) (ρ := ρ) hL σ ax2 (F := fun U => lf c3 wB (read8 x ρ σ U)) (F' := fun U => -lf c1 wB (read8 x ρ σ U)) l3 l1.neg (fun U => by
    simp only [read8_turnR hL x hσ]
    refine (d3 ax2 wB (read8 x ρ σ U)).congr_deriv ?_
    simp [ax2]) hχm hχb hχi
  have h3 := stein_right (β := β) (x := x) (ρ := ρ) hL σ ax3 (F := fun U => lf c2 wB (read8 x ρ σ U)) (F' := fun U => lf c1 wB (read8 x ρ σ U)) l2 l1 (fun U => by
    simp only [read8_turnR hL x hσ]
    refine (d2 ax3 wB (read8 x ρ σ U)).congr_deriv ?_
    simp [ax3]) hχm hχb hχi
  have hint : ∀ {F : LatticeConfig 2 L → ℝ}, Continuous F → Integrable (fun U => χ U * F U) (wilsonLaw L β) := fun {F} hF =>
    (ic hF).bdd_mul hχm.aestronglyMeasurable (Eventually.of_forall hχb)
  have e : ∫ U in s, test β x ρ σ U ∂(wilsonLaw L β) = ∫ U, χ U * test β x ρ σ U ∂(wilsonLaw L β) := by
    rw [← integral_indicator hsm]
    congr 1; ext U
    by_cases h : U ∈ s <;> simp [hχ, h]
  rw [e]
  simp only [integral_zero]
  have key : ∀ U, χ U * test β x ρ σ U = (-(1 / β)) * (χ U * (-lf c1 wB (read8 x ρ σ U) + lf c3 wB (read8 x ρ σ U) *
      (β * -(lf c1 wS (read8 x ρ σ U) * ax2.a1 + lf c2 wS (read8 x ρ σ U) * ax2.a2 + lf c3 wS (read8 x ρ σ U) * ax2.a3)))) +
      (1 / β) * (χ U * (lf c1 wB (read8 x ρ σ U) + lf c2 wB (read8 x ρ σ U) *
      (β * -(lf c1 wS (read8 x ρ σ U) * ax3.a1 + lf c2 wS (read8 x ρ σ U) * ax3.a2 + lf c3 wS (read8 x ρ σ U) * ax3.a3)))) := fun U => by
    simp only [test, cross, ax2, ax3]; field_simp; ring
  have k1 := continuous_lf8 (L := L) continuous_c1 wS x ρ σ
  have i2 := (hint (F := fun U => -lf c1 wB (read8 x ρ σ U) + lf c3 wB (read8 x ρ σ U) *
      (β * -(lf c1 wS (read8 x ρ σ U) * ax2.a1 + lf c2 wS (read8 x ρ σ U) * ax2.a2 + lf c3 wS (read8 x ρ σ U) * ax2.a3)))
      (l1.neg.add (l3.mul (continuous_const.mul (((k1.mul continuous_const).add (k2.mul continuous_const)).add (k3.mul continuous_const)).neg)))).const_mul (-(1 / β))
  have i3 := (hint (F := fun U => lf c1 wB (read8 x ρ σ U) + lf c2 wB (read8 x ρ σ U) *
      (β * -(lf c1 wS (read8 x ρ σ U) * ax3.a1 + lf c2 wS (read8 x ρ σ U) * ax3.a2 + lf c3 wS (read8 x ρ σ U) * ax3.a3)))
      (l1.add (l2.mul (continuous_const.mul (((k1.mul continuous_const).add (k2.mul continuous_const)).add (k3.mul continuous_const)).neg)))).const_mul (1 / β)
  simp only [key]
  rw [integral_add i2 i3, integral_const_mul, integral_const_mul, h2, h3]; simp

/-- **One link of the full lattice: the drop is at least `m³ / (36 + 27 m + 6 m/β)`.** -/
theorem linkDrop_ge (hL : 2 ≤ L) (hσ : σ ≠ ρ) (hβ : 0 < β) (hm : 0 < meanFull L β x ρ σ) :
    meanFull L β x ρ σ ^ 3 / (36 + 27 * meanFull L β x ρ σ + 6 * meanFull L β x ρ σ / β) ≤ linkDrop β x ρ σ := by
  have := wilsonLaw_prob (L := L) β
  set m := meanFull L β x ρ σ with hmdef
  have hmb : m ^ 2 ≤ 6 * β * ∫ U, lf c1 wB (read8 x ρ σ U) ^ 2 ∂(wilsonLaw L β) := current_sq_ge hL hσ hβ
  have hSB := SB_le (x := x) hL hσ hβ hm hmb
  set b := ∫ U, lf c1 wB (read8 x ρ σ U) ^ 2 ∂(wilsonLaw L β) with hb
  have hb0 : 0 < b := by
    have h1 : 0 < 6 * β * b := lt_of_lt_of_le (by positivity) hmb
    exact (mul_pos_iff_of_pos_left (by positivity)).mp h1
  have k1 := continuous_lf8 (L := L) continuous_c1 wS x ρ σ
  have k2 := continuous_lf8 (L := L) continuous_c2 wS x ρ σ
  have k3 := continuous_lf8 (L := L) continuous_c3 wS x ρ σ
  have l1 := continuous_lf8 (L := L) continuous_c1 wB x ρ σ
  have l2 := continuous_lf8 (L := L) continuous_c2 wB x ρ σ
  have l3 := continuous_lf8 (L := L) continuous_c3 wB x ρ σ
  have cC : Continuous fun U : LatticeConfig 2 L => cross c2 c3 wS wB (read8 x ρ σ U) :=
    (continuous_cross continuous_c2 continuous_c3 wS wB).comp (continuous_read8 x ρ σ)
  have hC : ∀ U : LatticeConfig 2 L, cross c2 c3 wS wB (read8 x ρ σ U) =
      lf c2 wS (read8 x ρ σ U) * lf c3 wB (read8 x ρ σ U) - lf c3 wS (read8 x ρ σ U) * lf c2 wB (read8 x ρ σ U) := fun U => rfl
  -- the cross term vanishes
  have z : ∫ U, lf c1 wB (read8 x ρ σ U) * cross c2 c3 wS wB (read8 x ρ σ U) ∂(wilsonLaw L β) = 0 := by
    have g1 := cyc (L := L) (β := β) (x := x) (ρ := ρ) (σ := σ) fun _ s2 s3 b1 b2 b3 => b1 * (s2 * b3 - s3 * b2)
    have g2 := cyc (L := L) (β := β) (x := x) (ρ := ρ) (σ := σ) fun s1 _ s3 b1 b2 b3 => b2 * (s3 * b1 - s1 * b3)
    have i1 := ic (β := β) (l1.mul ((k2.mul l3).sub (k3.mul l2)))
    have i2 := ic (β := β) (l2.mul ((k3.mul l1).sub (k1.mul l3)))
    have i3 := ic (β := β) (l3.mul ((k1.mul l2).sub (k2.mul l1)))
    have e0 : ∫ U, ((lf c1 wB (read8 x ρ σ U) * (lf c2 wS (read8 x ρ σ U) * lf c3 wB (read8 x ρ σ U) - lf c3 wS (read8 x ρ σ U) * lf c2 wB (read8 x ρ σ U)) +
        lf c2 wB (read8 x ρ σ U) * (lf c3 wS (read8 x ρ σ U) * lf c1 wB (read8 x ρ σ U) - lf c1 wS (read8 x ρ σ U) * lf c3 wB (read8 x ρ σ U))) +
        lf c3 wB (read8 x ρ σ U) * (lf c1 wS (read8 x ρ σ U) * lf c2 wB (read8 x ρ σ U) - lf c2 wS (read8 x ρ σ U) * lf c1 wB (read8 x ρ σ U))) ∂(wilsonLaw L β) = 0 := by
      have : ∀ U : LatticeConfig 2 L, (lf c1 wB (read8 x ρ σ U) * (lf c2 wS (read8 x ρ σ U) * lf c3 wB (read8 x ρ σ U) - lf c3 wS (read8 x ρ σ U) * lf c2 wB (read8 x ρ σ U)) +
        lf c2 wB (read8 x ρ σ U) * (lf c3 wS (read8 x ρ σ U) * lf c1 wB (read8 x ρ σ U) - lf c1 wS (read8 x ρ σ U) * lf c3 wB (read8 x ρ σ U))) +
        lf c3 wB (read8 x ρ σ U) * (lf c1 wS (read8 x ρ σ U) * lf c2 wB (read8 x ρ σ U) - lf c2 wS (read8 x ρ σ U) * lf c1 wB (read8 x ρ σ U)) = 0 := fun U => by ring
      simp only [this, integral_zero]
    have a1 := integral_add i1 i2
    have a2 := integral_add (i1.add i2) i3
    simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply] at a1 a2
    rw [a2, a1] at e0
    simp only [hC]
    linarith
  -- the size of the test function
  have q : β * ∫ U, cross c2 c3 wS wB (read8 x ρ σ U) ^ 2 ∂(wilsonLaw L β) ≤ (18 + 24 / m) * b := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hβ.le) hSB
    have g1 := cyc (L := L) (β := β) (x := x) (ρ := ρ) (σ := σ) fun _ s2 s3 _ b2 b3 => (s2 * b3 - s3 * b2) ^ 2
    have g2 := cyc (L := L) (β := β) (x := x) (ρ := ρ) (σ := σ) fun s1 _ s3 b1 _ b3 => (s3 * b1 - s1 * b3) ^ 2
    have t1 := cyc (L := L) (β := β) (x := x) (ρ := ρ) (σ := σ) fun s1 _ _ b1 b2 b3 => s1 ^ 2 * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2)
    have t2 := cyc (L := L) (β := β) (x := x) (ρ := ρ) (σ := σ) fun _ s2 _ b1 b2 b3 => s2 ^ 2 * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2)
    have cB := continuous_Bsq (L := L) (x := x) (ρ := ρ) (σ := σ)
    have n1 : ∫ U, lf c2 wS (read8 x ρ σ U) ^ 2 * Bsq x ρ σ U ∂(wilsonLaw L β) = ∫ U, lf c1 wS (read8 x ρ σ U) ^ 2 * Bsq x ρ σ U ∂(wilsonLaw L β) := by
      unfold Bsq; rw [t1]; congr 1; ext U; ring
    have n2 : ∫ U, lf c3 wS (read8 x ρ σ U) ^ 2 * Bsq x ρ σ U ∂(wilsonLaw L β) = ∫ U, lf c2 wS (read8 x ρ σ U) ^ 2 * Bsq x ρ σ U ∂(wilsonLaw L β) := by
      unfold Bsq; rw [t2]; congr 1; ext U; ring
    have i1 := ic (β := β) (((k2.mul l3).sub (k3.mul l2)).pow 2)
    have i2 := ic (β := β) (((k3.mul l1).sub (k1.mul l3)).pow 2)
    have i3 := ic (β := β) (((k1.mul l2).sub (k2.mul l1)).pow 2)
    have j1 := ic (β := β) ((k1.pow 2).mul cB)
    have j2 := ic (β := β) ((k2.pow 2).mul cB)
    have j3 := ic (β := β) ((k3.pow 2).mul cB)
    have hle := integral_mono ((i1.add i2).add i3) ((j1.add j2).add j3) fun U => by
      simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply, Bsq]
      nlinarith [sq_nonneg (lf c1 wS (read8 x ρ σ U) * lf c1 wB (read8 x ρ σ U) + lf c2 wS (read8 x ρ σ U) * lf c2 wB (read8 x ρ σ U) +
        lf c3 wS (read8 x ρ σ U) * lf c3 wB (read8 x ρ σ U))]
    have a1 := integral_add i1 i2
    have a2 := integral_add (i1.add i2) i3
    have b1' := integral_add j1 j2
    have b2' := integral_add (j1.add j2) j3
    simp only [Pi.add_apply, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply] at hle a1 a2 b1' b2'
    rw [a2, a1, b2', b1', n2, n1] at hle
    simp only [hC]
    linarith
  -- the two means
  have e1 : ∫ U, linkCurrent β x ρ σ U * test β x ρ σ U ∂(wilsonLaw L β) = 2 * b := by
    have i1 : Integrable (fun U => β * (lf c1 wB (read8 x ρ σ U) * cross c2 c3 wS wB (read8 x ρ σ U))) (wilsonLaw L β) := (ic (l1.mul cC)).const_mul β
    have i2 : Integrable (fun U => 2 * lf c1 wB (read8 x ρ σ U) ^ 2) (wilsonLaw L β) := (ic (l1.pow 2)).const_mul 2
    calc _ = ∫ U, (β * (lf c1 wB (read8 x ρ σ U) * cross c2 c3 wS wB (read8 x ρ σ U)) + 2 * lf c1 wB (read8 x ρ σ U) ^ 2) ∂(wilsonLaw L β) := by
          congr 1; ext U; simp only [linkCurrent, test]; field_simp
      _ = _ := by rw [integral_add i1 i2, integral_const_mul, integral_const_mul, z, mul_zero, zero_add]
  have e2 : β * ∫ U, test β x ρ σ U ^ 2 ∂(wilsonLaw L β) ≤ (18 + 24 / m + 4 / β) * b := by
    have i1 : Integrable (fun U => cross c2 c3 wS wB (read8 x ρ σ U) ^ 2) (wilsonLaw L β) := ic (cC.pow 2)
    have i2 : Integrable (fun U => (4 / β) * (lf c1 wB (read8 x ρ σ U) * cross c2 c3 wS wB (read8 x ρ σ U))) (wilsonLaw L β) := (ic (l1.mul cC)).const_mul _
    have i3 : Integrable (fun U => (4 / β ^ 2) * lf c1 wB (read8 x ρ σ U) ^ 2) (wilsonLaw L β) := (ic (l1.pow 2)).const_mul _
    have i12 : Integrable (fun U => cross c2 c3 wS wB (read8 x ρ σ U) ^ 2 + (4 / β) * (lf c1 wB (read8 x ρ σ U) * cross c2 c3 wS wB (read8 x ρ σ U)))
      (wilsonLaw L β) := i1.add i2
    have e : ∫ U, test β x ρ σ U ^ 2 ∂(wilsonLaw L β) = (∫ U, cross c2 c3 wS wB (read8 x ρ σ U) ^ 2 ∂(wilsonLaw L β)) + (4 / β ^ 2) * b := by
      calc _ = ∫ U, ((cross c2 c3 wS wB (read8 x ρ σ U) ^ 2 + (4 / β) * (lf c1 wB (read8 x ρ σ U) * cross c2 c3 wS wB (read8 x ρ σ U))) +
              (4 / β ^ 2) * lf c1 wB (read8 x ρ σ U) ^ 2) ∂(wilsonLaw L β) := by
            congr 1; ext U; simp only [test]; field_simp; ring
        _ = _ := by rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, z, mul_zero, add_zero]
    rw [e, mul_add]
    have : β * (4 / β ^ 2 * b) = 4 / β * b := by field_simp
    rw [this]; linarith
  have cX : Continuous (linkCurrent (L := L) β x ρ σ) := continuous_const.mul l1
  have h := trial_le (μ := wilsonLaw L β) (others_le (x := x) (ρ := ρ)) le_rfl (memLp_cfg cX) (memLp_cfg (continuous_test (x := x))) (continuous_test (x := x)).aestronglyMeasurable
    (trial_zero_full (x := x) hL hσ hβ.ne')
  have hself : (wilsonLaw L β)[linkCurrent β x ρ σ | (inferInstance : MeasurableSpace (LatticeConfig 2 L))] = linkCurrent β x ρ σ :=
    condExp_of_stronglyMeasurable le_rfl cX.measurable.stronglyMeasurable (ic cX)
  rw [hself, e1] at h
  have hD0 : 0 ≤ linkDrop β x ρ σ := condVar_integral_nonneg _
  have h' : (2 * b) ^ 2 ≤ linkDrop β x ρ σ * ∫ U, test β x ρ σ U ^ 2 ∂(wilsonLaw L β) := h
  have h1 : β * (2 * b) ^ 2 ≤ linkDrop β x ρ σ * ((18 + 24 / m + 4 / β) * b) := by
    calc β * (2 * b) ^ 2 ≤ β * (linkDrop β x ρ σ * ∫ U, test β x ρ σ U ^ 2 ∂(wilsonLaw L β)) := mul_le_mul_of_nonneg_left h' hβ.le
      _ = linkDrop β x ρ σ * (β * ∫ U, test β x ρ σ U ^ 2 ∂(wilsonLaw L β)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left e2 hD0
  have h2 : 4 * (β * b) ≤ linkDrop β x ρ σ * (18 + 24 / m + 4 / β) := by
    have : b * (4 * (β * b)) ≤ b * (linkDrop β x ρ σ * (18 + 24 / m + 4 / β)) := by linarith
    exact le_of_mul_le_mul_left this hb0
  have h3 : 2 / 3 * m ^ 2 ≤ linkDrop β x ρ σ * (18 + 24 / m + 4 / β) := by linarith
  rw [div_le_iff₀ (by positivity)]
  have h4 : (3 / 2 * m) * (2 / 3 * m ^ 2) ≤ (3 / 2 * m) * (linkDrop β x ρ σ * (18 + 24 / m + 4 / β)) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have e5 : (3 / 2 * m) * (linkDrop β x ρ σ * (18 + 24 / m + 4 / β)) = linkDrop β x ρ σ * (36 + 27 * m + 6 * m / β) := by field_simp; ring
  rw [e5] at h4
  linarith

/-- **On every size of lattice, and however weak the coupling, the drop of one link is at least `1/400`** (`β ≥ 256`). -/
theorem linkDrop_pos_uniform (hL : 2 ≤ L) (hσ : σ ≠ ρ) (hβ : 256 ≤ β) : 1 / 400 ≤ linkDrop β x ρ σ := by
  have hβ0 : 0 < β := by linarith
  have hm := half_le_meanPlaquette (L := L) hβ x hσ.symm
  refine le_trans ?_ (linkDrop_ge hL hσ hβ0 (by linarith))
  set m := meanFull L β x ρ σ
  have hq : 6 * m / β ≤ m / 40 := by rw [div_le_iff₀ hβ0]; nlinarith
  have hp : 0 < 6 * m / β := by positivity
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  have h3 : 1 / 4 * m ≤ m ^ 3 := by nlinarith [mul_nonneg (show (0 : ℝ) ≤ m by linarith) (show (0 : ℝ) ≤ m ^ 2 - 1 / 4 by nlinarith)]
  linarith

/-- **Terms of the current that do not contain the link change nothing.** -/
theorem linkDrop_add {G : LatticeConfig 2 L → ℝ} (hG : StronglyMeasurable[others x ρ] G) (hGi : Integrable G (wilsonLaw L β)) :
    ∫ U, (Var[linkCurrent β x ρ σ + G; wilsonLaw L β | others x ρ]) U ∂(wilsonLaw L β) = linkDrop β x ρ σ := by
  have := wilsonLaw_prob (L := L) β
  have cX : Continuous (linkCurrent (L := L) β x ρ σ) := continuous_const.mul (continuous_lf8 continuous_c1 wB x ρ σ)
  have h1 := condExp_add (ic cX) hGi (others x ρ)
  have h2 : (wilsonLaw L β)[G | others x ρ] = G := condExp_of_stronglyMeasurable others_le hG hGi
  rw [linkDrop, integral_condVar_eq others_le, integral_condVar_eq others_le]
  refine integral_congr_ae ?_
  filter_upwards [h1] with U hU
  rw [hU, Pi.add_apply, Pi.add_apply, h2]; ring

end Lattice

end RH.SharedLink

end
