import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Twist.SignFlip

/-!
# 't Hooft-twisted SU(2) Wilson torus: temporal sheets as observables (`YMCentre/Twist/TemporalSheet.lean`)

[AUTHOR: Claude (CLAUDE-T12-A) — pending non-author 3-Lens review by Antigravity]
CLAUDE-T12-A (ii), draft in `scratch/claude/t12/`. `L = 2M` where reflection enters.

* `twBit n x μ ν = if x μ = 0 ∧ x ν = 0 then n (plane μ ν) else 0` (the owner's codimension-2
  sheet; the same formula as AG's `twistPlaqBit`), `twistedAction n = sgnAction (twBit n)`,
  `twistedZ L β n = ∫ exp(−β S_n) dHaar`.
* `twBit_tw_zero`: for `m_s = 0` the only twisted plaquettes are `(x; 0, ν)`, `x₀ = 0`, `x_ν = 0`,
  carrying `m_t (ν − 1)` (`tBit (sp m_t) 0`).
* **`twistedZ_tw_zero`**: `Z[tw m 0] = ∫ e^{−S_W} · G_m`, `G_m = exp(−β Σ_{slab 0} m_ν Re tr U_p)`.
* **`sheetObs_supported`**: `G_m` depends only on non-negative links (`SupportedOnPosHalf`).
* **`corr_tBit_reflect`**: the reflection moves the slab-`0` sheet to slab `−1`:
  `G_m(θU) = exp(−β Σ_{slab −1} m_ν Re tr U_p)`. The sheet is NOT reflection invariant; only its
  ℤ₂ class is (see `SheetMove`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Twist.ElectricRP

open StatementsV3 MeasureTheory YMCentre.Reflection

/-- The owner's sheet representative of the twist class `n` (v2-10 def:twists). -/
def twBit {L : ℕ} (n : Tw) (x : LatticeSite L) (μ ν : Fin 4) : ZMod 2 :=
  if x μ = 0 ∧ x ν = 0 then n (plane μ ν) else 0

/-- 't Hooft-twisted SU(2) Wilson action of class `n` (β-free). -/
def twistedAction {L : ℕ} [NeZero L] (n : Tw) (U : LatticeConfig 2 L) : ℝ :=
  sgnAction (twBit n) U

/-- Twisted partition function `Z[n] = ∫ exp(−β S_n(U)) dHaar(U)`. -/
def twistedZ (L : ℕ) [NeZero L] (β : ℝ) (n : Tw) : ℝ :=
  ∫ U, Real.exp (-(β * twistedAction n U)) ∂(latticeHaar 2 L)

/-- `k ∈ ℤ₂³` placed on the spatial directions `ν = 1, 2, 3`. -/
def sp (k : Fin 3 → ZMod 2) : Fin 4 → ZMod 2 := ![0, k 0, k 1, k 2]

/-- Temporal sheet at slab `t`: plaquette `(x; 0, ν)` with `x₀ = t`, `x_ν = 0` carries `a ν`. -/
def tBit {L : ℕ} (a : Fin 4 → ZMod 2) (t : ZMod L) (x : LatticeSite L) (μ ν : Fin 4) : ZMod 2 :=
  if μ = 0 ∧ x 0 = t ∧ x ν = 0 then a ν else 0

theorem tw_zero_plane (mt : Fin 3 → ZMod 2) (μ ν : Fin 4) (h : μ < ν) :
    tw mt 0 (plane μ ν) = if μ = 0 then sp mt ν else 0 := by
  fin_cases μ <;> fin_cases ν <;>
    first | exact absurd h (by decide) | rfl

theorem twBit_tw_zero {L : ℕ} (mt : Fin 3 → ZMod 2) (x : LatticeSite L) (μ ν : Fin 4)
    (h : μ < ν) : twBit (tw mt 0) x μ ν = tBit (sp mt) 0 x μ ν := by
  rw [twBit, tBit, tw_zero_plane mt μ ν h]
  by_cases hμ : μ = 0
  · subst hμ; simp
  · simp [hμ]

theorem tBit_add {L : ℕ} (a b : Fin 4 → ZMod 2) (t : ZMod L) (x : LatticeSite L) (μ ν : Fin 4) :
    tBit (a + b) t x μ ν = tBit a t x μ ν + tBit b t x μ ν := by
  unfold tBit; split_ifs <;> simp

theorem sp_add (m₁ m₂ : Fin 3 → ZMod 2) : sp (m₁ + m₂) = sp m₁ + sp m₂ := by
  funext i; fin_cases i <;> simp [sp]

theorem sp_zero_apply (m : Fin 3 → ZMod 2) : sp m 0 = 0 := rfl

/-- `β S_{tw m 0} = S_W + β · corr (slab-0 sheet of m)`. -/
theorem twistedAction_tw_zero {L : ℕ} [NeZero L] (β : ℝ) (mt : Fin 3 → ZMod 2)
    (U : LatticeConfig 2 L) :
    β * twistedAction (tw mt 0) U = wilsonAction 2 L β U + β * corr (tBit (sp mt) 0) U := by
  rw [twistedAction, sgnAction_eq, wilsonAction_two_eq,
    corr_congr (fun x μ ν h => twBit_tw_zero mt x μ ν h) U, mul_add]

/-- Temporal-sheet observable `exp(−β Σ_{slab t} a_ν Re tr U_p)`. -/
def sheetObs {L : ℕ} [NeZero L] (β : ℝ) (a : Fin 4 → ZMod 2) (t : ZMod L)
    (U : LatticeConfig 2 L) : ℝ :=
  Real.exp (-(β * corr (tBit a t) U))

theorem continuous_sheetObs {L : ℕ} [NeZero L] (β : ℝ) (a : Fin 4 → ZMod 2) (t : ZMod L) :
    Continuous (sheetObs (L := L) β a t) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_corr _)).neg

/-- **Twist as an observable** (`m_s = 0`): `Z[tw m 0] = ∫ e^{−S_W} · G_m`. -/
theorem twistedZ_tw_zero (L : ℕ) [NeZero L] (β : ℝ) (mt : Fin 3 → ZMod 2) :
    twistedZ L β (tw mt 0) =
      ∫ U, Real.exp (-wilsonAction 2 L β U) * sheetObs β (sp mt) 0 U ∂(latticeHaar 2 L) := by
  unfold twistedZ sheetObs
  refine congrArg (integral (latticeHaar 2 L)) (funext fun U => ?_)
  rw [twistedAction_tw_zero, neg_add, Real.exp_add]

/-- Only `μ = 0` plaquettes carry a temporal sheet. -/
theorem corr_tBit {L : ℕ} [NeZero L] (a : Fin 4 → ZMod 2) (t : ZMod L) (U : LatticeConfig 2 L) :
    corr (tBit a t) U = ∑ x : LatticeSite L, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => 0 < ν),
      ((tBit a t x 0 ν).val : ℝ) * rtr (plaquetteHolonomy U x 0 ν) := by
  unfold corr
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.sum_univ_succ, Finset.sum_eq_zero (s := Finset.univ) (fun i _ =>
    Finset.sum_eq_zero fun ν _ => by simp [tBit, Fin.succ_ne_zero]), add_zero]

/-- **Support**: the slab-`0` sheet uses only non-negative links (`M ≥ 1`). -/
theorem corr_tBit_zero_congr {M : ℕ} [NeZero M] (a : Fin 4 → ZMod 2) (U U' : LatticeConfig 2 (2 * M))
    (h : ∀ x μ, isNegLink M (x, μ) = false → U x μ = U' x μ) :
    corr (tBit a 0) U = corr (tBit a 0) U' := by
  have hM : 0 < M := NeZero.pos M
  rw [corr_tBit, corr_tBit]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ν hν => ?_
  have hν0 : ν ≠ 0 := (Finset.mem_filter.mp hν).2.ne'
  by_cases hs : x 0 = 0
  · have h1 : latticeShift x 0 0 = 1 := by simp [latticeShift, hs]
    have h2 : latticeShift x ν 0 = 0 := by simp [latticeShift, Pi.single_eq_of_ne (Ne.symm hν0), hs]
    have hv1 : (1 : ZMod (2 * M)).val = 1 := ZMod.val_one'' (by omega)
    have e1 : U x 0 = U' x 0 := h x 0 (by simp [isNegLink, hs]; omega)
    have e2 : U (latticeShift x 0) ν = U' (latticeShift x 0) ν :=
      h _ ν (by simp [isNegLink, hν0, h1, hv1]; omega)
    have e3 : U (latticeShift x ν) 0 = U' (latticeShift x ν) 0 :=
      h _ 0 (by simp [isNegLink, h2]; omega)
    have e4 : U x ν = U' x ν := h x ν (by simp [isNegLink, hν0, hs])
    simp only [plaquetteHolonomy, e1, e2, e3, e4]
  · simp [tBit, hs]

theorem sheetObs_supported {M : ℕ} [NeZero M] (β : ℝ) (a : Fin 4 → ZMod 2) :
    SupportedOnPosHalf (sheetObs (L := 2 * M) β a 0) := fun U U' h => by
  unfold sheetObs; rw [corr_tBit_zero_congr a U U' h]

theorem rtr_plaq_reflect_zero {L : ℕ} (U : LatticeConfig 2 L) (x : LatticeSite L) {ν : Fin 4}
    (hν : ν ≠ 0) :
    rtr (plaquetteHolonomy (siteReflectConfig U) x 0 ν) =
      rtr (plaquetteHolonomy U (siteReflectSite (latticeShift x 0)) 0 ν) := by
  simp only [rtr]
  rw [plaquetteHolonomy_siteReflect_zero U x hν, trace_conj_SUN, re_trace_inv_SUN]

/-- **Reflection moves the sheet**: slab `0` of `θU` is slab `−1` of `U`. -/
theorem corr_tBit_reflect {L : ℕ} [NeZero L] (a : Fin 4 → ZMod 2) (U : LatticeConfig 2 L) :
    corr (tBit a 0) (siteReflectConfig U) = corr (tBit a (-1)) U := by
  rw [corr_tBit, corr_tBit]
  have hρ : Function.Involutive fun x : LatticeSite L => siteReflectSite (latticeShift x 0) :=
    siteReflectSite_latticeShift_zero_involutive
  refine Fintype.sum_equiv (Function.Involutive.toPerm _ hρ) _ _ fun x => ?_
  simp only [Function.Involutive.coe_toPerm]
  refine Finset.sum_congr rfl fun ν hν => ?_
  have hν0 : ν ≠ 0 := (Finset.mem_filter.mp hν).2.ne'
  have h0 : siteReflectSite (latticeShift x 0) 0 = -1 ↔ x 0 = 0 := by
    rw [siteReflectSite_zero]
    simp only [latticeShift, Pi.add_apply, Pi.single_eq_same]
    constructor <;> intro h <;> linear_combination -h
  have hν' : siteReflectSite (latticeShift x 0) ν = x ν := by
    rw [siteReflectSite_of_ne _ hν0]
    simp [latticeShift, Pi.single_eq_of_ne hν0]
  have hb : tBit a (0 : ZMod L) x 0 ν = tBit a (-1) (siteReflectSite (latticeShift x 0)) 0 ν := by
    simp only [tBit, true_and, h0, hν']
  rw [rtr_plaq_reflect_zero U x hν0, hb]

end YMCentre.Twist.ElectricRP
