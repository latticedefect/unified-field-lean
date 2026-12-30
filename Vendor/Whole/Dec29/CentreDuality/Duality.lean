import Vendor.Whole.Dec29.TwistedTorus.Slice
import Vendor.Whole.Dec25.ToricCode.TwistDeletion
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Twist.Action
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Twist.TemporalSheet
import Vendor.Whole.Dec23.OneBox.FluxThree
import Vendor.Whole.Dec25.TwinObjects.ExchangeFails

/-!
# 't Hooft's duality for `SU(2)`: every electric flux of every twisted torus is a trace

Tom, 2026-12-29: "SU(2) centre duality".

Tom's preprint (v2-10, thm:duality, thm:lock) states, for Wilson's `SU(2)` on the four-torus with the 64 't Hooft twists
`n ∈ H²(T⁴; ℤ₂) = ℤ₂⁶`, split into the spatial part `m_s` (planes `(ij)`) and the temporal part `m_t` (planes `(0i)`):

  `Z_e[m_s, k] = ∑_{m_t ∈ ℤ₂³} (−1)^{k·m_t} Z[m_s, m_t] = 8 Tr_{H_{m_s}}[P_k T^{L}] ≥ 0`.

Seth's `YMCentre.Twist` carries it only as the hypothesis `Duality` (and `DualityAll`, every axis as time), with the
twisted partition function `YMCentre.Twist.ElectricRP.twistedZ`. Here it is proved, on `(ℤ/L)⁴` for `L ≥ 2` and `β ≥ 0`:

* **`ze_eq_leaf`**: `Z_e[m_s, k] = 8 · leaf`, where `leaf` is the sector of signs `(−1)^{k_i}` of the three flips
  `κ₁, κ₂, κ₃` (the electric flux through the planes `x_i = 0`) of the transfer kernel whose slices carry the spatial twist
  `m_s` (`RH.TwistedTorus.aKernel` with `sAct3`).
* **`duality`**: `YMCentre.Twist.Duality (twistedZ L β)`. **`dualityAll`**: with `RH.TwinObjects.twistedZ_symm` (the
  twisted partition function does not see which axis is time, `TwinObjects/ExchangeFails.lean`), `DualityAll`.

How it goes, by name. `RH.TwistedTorus.tw_steps`: the twisted trace of the kernel with slice signs `s₃` is
`RH.ToricCode.sigZ` with `s₃` in the slices and the flip on the time faces of the last step. `RH.ToricCode.sigZ_congr`
moves the sites by one step of time, `(t, x) ↦ (t + 1, x)`, so the time faces of the twist land on the sheet `x₀ = 0` of
Seth's `twBit` (`twAt_cm`). `RH.OneBox.Twist3.leaf_eq` writes each sector as the average of the eight twisted traces,
which is the sum in `Z_e` (`leaf_eq_twisted`). `Twist3.spectral_leaf` with `aKernel_symm`, `aKernel_nonneg`: the sector is a
sum of powers of eigenvalues `≥ 0`, hence `≥ 0` from the period `2` on.

The same objects elsewhere in the tree, derived other ways:
* `RH.ToricCode.twistedZ_eq_wordZ` writes `twistedZ` as `wordZ`, the face-by-face form; `twistedZ_eq_sigZ` here writes it
  as `sigZ`, the form the transfer kernel speaks.
* ym_gap has the positivity at `m_s = 0` on its own lattice, for any centre `ℤ/q`: `YangMills.JointFlux.joint_nonneg` (every
  joint sector of three commuting twists of a positive kernel is `≥ 0`), with `SectorFourier.joint_fourier` and
  `SectorTorus.brickSectorZ_xtwist` (a joint sector is the transform of the time-twisted tori). It is on another pin and
  not in the build; the magnetic twist `m_s ≠ 0` is not there.
* With one plane: `RH.YmChainJoins.fluxZ_eq_fourier`.

Test for triviality: `Z_e` is a signed sum of eight positive integrals; for `k ≠ 0` four of its signs are `−1`, and
nothing in its definition makes it nonnegative. The content is that it is the trace of `T^L` on one joint eigenspace of
three commuting flips, of a positive operator (the twisted kernel is positive because the spatial twist enters only
through `e^{−β/2 · S₃}` on each side).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CentreDuality

open MeasureTheory StatementsV3 RH.TransferOperator RH.OneBox RH.ToricCode RH.TwistedTorus
open YMCentre.Twist.ElectricRP (cs cs_zero cs_one cs_add cs_comm twBit twistedZ twistedAction sgnAction rtr rtr_cs_mul)

/-- The 't Hooft twist classes, planes `(01),(02),(03),(12),(13),(23)`. -/
local notation "Tw" => YMCentre.Twist.Tw

/-! ## The sheet of a twist class -/

section sheet

variable {L : ℕ} [NeZero L]

/-- The shifts of the periodic lattice `(ℤ/L)⁴`. -/
def lsh (L : ℕ) : Fin 4 → LatticeSite L → LatticeSite L := fun μ x => latticeShift x μ

/-- **The sheet of the class `n`**: `n_{μν}` on the faces `(y; μ, ν)` with `y_μ = y_ν = 0`, `μ ≠ ν`. -/
def sheet (n : Tw) (y : LatticeSite L) (μ ν : Fin 4) : ZMod 2 :=
  if μ ≠ ν ∧ y μ = 0 ∧ y ν = 0 then n (YMCentre.Twist.plane μ ν) else 0

theorem sheet_symm (n : Tw) (y : LatticeSite L) (μ ν : Fin 4) : sheet n y ν μ = sheet n y μ ν := by
  unfold sheet
  rw [YMCentre.Twist.plane_comm ν μ]
  exact if_congr ⟨fun h => ⟨Ne.symm h.1, h.2.2, h.2.1⟩, fun h => ⟨Ne.symm h.1, h.2.2, h.2.1⟩⟩ rfl rfl

theorem cs_sq (b : ZMod 2) : cs b * cs b = 1 := by
  rw [← cs_add, CharTwo.add_self_eq_zero, cs_zero]

/-- Centre signs that do not see the order of the two directions are face signs. -/
theorem faceSign_cs {X : Type} (w : X → Fin 4 → Fin 4 → ZMod 2) (hw : ∀ y μ ν, w y ν μ = w y μ ν) :
    FaceSign (fun y μ ν => cs (w y μ ν)) where
  symm y μ ν := by simp only [hw]
  central y μ ν g := cs_comm _ g
  sq y μ ν := cs_sq _

theorem plaq_cs (b : ZMod 2) (P : SUN 2) : plaq 2 (cs b * P) = 1 - (-1 : ℝ) ^ b.val * (rtr P / 2) := by
  rw [← mul_div_assoc, ← rtr_cs_mul]
  unfold RH.TransferOperator.plaq rtr
  norm_num

/-- **Seth's twisted partition function is the partition function with the sheet's faces multiplied by `−1`.** -/
theorem twistedZ_eq_sigZ (n : Tw) (β : ℝ) :
    twistedZ L β n = sigZ (lsh L) (fun y μ ν => cs (sheet n y μ ν)) β := by
  unfold twistedZ sigZ twistedAction sgnAction sigAct
  rw [show latticeHaar 2 L = Measure.pi fun _ : LatticeSite L => Measure.pi fun _ : Fin 4 => sunHaar 2 from rfl]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  refine congrArg (fun r => Real.exp (-(β * r))) (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ =>
    Finset.sum_congr rfl fun ν hν => ?_)
  have hlt : μ < ν := (Finset.mem_filter.1 hν).2
  have hs : sheet n x μ ν = twBit n x μ ν := by
    simp only [sheet, twBit, ne_eq, hlt.ne, not_false_eq_true, true_and]
  show _ = plaq 2 (cs (sheet n x μ ν) * plaq4 (lsh L) U x μ ν)
  rw [hs, plaq_cs]
  rfl

end sheet

/-! ## The twisted transfer kernel of the cubic slice -/

section kernel

variable {L : ℕ} [NeZero L]

/-- The shifts of the slice `(ℤ/L)³`. -/
def ssh (L : ℕ) : Fin 3 → SliceSite L → SliceSite L := fun i x => sliceShift x i

/-- The flips of the temporal class `mt`: `−1` on the links in the direction `i` that start on the plane `x_i = 0`, for
each `i` with `mt i = 1`. -/
def cm (mt : Fin 3 → ZMod 2) (x : SliceSite L) (i : Fin 3) : SUN 2 := cs (if x i = 0 then mt i else 0)

theorem centreTwist_cm (mt : Fin 3 → ZMod 2) : CentreTwist (ssh L) (cm mt) where
  central q k g := cs_comm _ g
  sq q k := cs_sq _
  shift p i j hji := by
    unfold cm ssh
    rw [show sliceShift p j i = p i by
      show p i + (Pi.single j 1 : SliceSite L) i = p i
      rw [Pi.single_eq_of_ne (Ne.symm hji), add_zero]]

theorem cm_mul (a b : Fin 3 → ZMod 2) (x : SliceSite L) (i : Fin 3) : cm a x i * cm b x i = cm (a + b) x i := by
  unfold cm
  rw [← cs_add]
  congr 1
  split_ifs <;> simp

theorem twistLinks_cm (a b : Fin 3 → ZMod 2) :
    twistLinks (cm a) ∘ twistLinks (cm b) = twistLinks (N := 2) (S := SliceSite L) (cm (a + b)) := by
  funext U x i
  show cm a x i * (cm b x i * U x i) = cm (a + b) x i * U x i
  rw [← mul_assoc, cm_mul]

theorem twistLinks_cm_zero : twistLinks (N := 2) (S := SliceSite L) (cm 0) = id := by
  funext U x i
  show cm 0 x i * U x i = U x i
  simp [cm, cs_zero]

/-- The spatial twist of the class `ms` on the faces of a slice: Seth's sheet read on the slice. -/
def s3 (ms : Fin 3 → ZMod 2) (x : SliceSite L) (i j : Fin 3) : SUN 2 :=
  cs (sheet (YMCentre.Twist.tw 0 ms) (Fin.cons 0 x : LatticeSite L) i.succ j.succ)

/-- **The transfer kernel of the slice `(ℤ/L)³` with the spatial twist `ms`.** -/
def K (ms : Fin 3 → ZMod 2) (β : ℝ) : C(Links 2 (SliceSite L) × Links 2 (SliceSite L), ℝ) :=
  aKernel (ssh L) β (sAct3 (ssh L) (s3 ms)) (continuous_sAct3 (s3 ms))

/-- The flip of the class `mt` as a twist of the kernel. -/
def ft (ms : Fin 3 → ZMod 2) (β : ℝ) (mt : Fin 3 → ZMod 2) : Twist (linkHaar 2 (SliceSite L)) (K ms β) :=
  aTwist (β := β) (continuous_sAct3 (s3 ms)) (centreTwist_cm mt) (sAct3_twist (centreTwist_cm mt))

/-- **The three flips**: the electric flux through the planes `x₁ = 0`, `x₂ = 0`, `x₃ = 0`. -/
def flips (ms : Fin 3 → ZMod 2) (β : ℝ) : Twist3 (linkHaar 2 (SliceSite L)) (K ms β) where
  t₁ := ft ms β ![1, 0, 0]
  t₂ := ft ms β ![0, 1, 0]
  t₃ := ft ms β ![0, 0, 1]
  c₁₂ := twistLinks_comm (centreTwist_cm _).central
  c₁₃ := twistLinks_comm (centreTwist_cm _).central
  c₂₃ := twistLinks_comm (centreTwist_cm _).central

end kernel

/-! ## The twisted traces are the twisted partition functions -/

section trace

theorem tw_time (mt ms : Fin 3 → ZMod 2) (i : Fin 3) :
    YMCentre.Twist.tw mt ms (YMCentre.Twist.plane 0 i.succ) = mt i := by
  fin_cases i <;> rfl

theorem tw_space (mt mt' ms : Fin 3 → ZMod 2) (i j : Fin 3) (h : i ≠ j) :
    YMCentre.Twist.tw mt ms (YMCentre.Twist.plane i.succ j.succ) =
      YMCentre.Twist.tw mt' ms (YMCentre.Twist.plane i.succ j.succ) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | rfl

variable {m : ℕ}

/-- The sites `ℤ/L × (ℤ/L)³` on the lattice, one step later in time. -/
def later (m : ℕ) : ZMod (m + 1) × SliceSite (m + 1) ≃ LatticeSite (m + 1) :=
  ((Equiv.addRight (1 : ZMod (m + 1))).prodCongr (Equiv.refl _)).trans (Fin.consEquiv fun _ : Fin 4 => ZMod (m + 1))

theorem later_apply (p : ZMod (m + 1) × SliceSite (m + 1)) : later m p = Fin.cons (p.1 + 1) p.2 := rfl

theorem later_shift (μ : Fin 4) (p : ZMod (m + 1) × SliceSite (m + 1)) :
    later m (timeSh (m + 1) (ssh (m + 1)) μ p) = lsh (m + 1) ((Equiv.refl (Fin 4)) μ) (later m p) := by
  refine Fin.cases ?_ (fun i => ?_) μ
  · show Fin.cons (p.1 + 1 + 1) p.2 = latticeShift (Fin.cons (p.1 + 1) p.2 : LatticeSite (m + 1)) 0
    rw [latticeShift_zero]
  · show Fin.cons (p.1 + 1) (sliceShift p.2 i) = latticeShift (Fin.cons (p.1 + 1) p.2 : LatticeSite (m + 1)) i.succ
    rw [latticeShift_succ]

theorem bothSign_later (mt ms : Fin 3 → ZMod 2) (p : ZMod (m + 1) × SliceSite (m + 1)) (μ ν : Fin 4) :
    bothSign (m + 1) (s3 ms) (cm mt) p μ ν =
      cs (sheet (YMCentre.Twist.tw mt ms) (later m p) ((Equiv.refl (Fin 4)) μ) ((Equiv.refl (Fin 4)) ν)) := by
  obtain ⟨t, x⟩ := p
  simp only [Equiv.refl_apply, later_apply]
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · show (1 : SUN 2) = cs (sheet _ _ 0 0)
    simp [sheet, cs_zero]
  · show (if t + 1 = 0 then cm mt x j else 1) = cs (sheet _ _ 0 j.succ)
    unfold sheet cm
    simp only [ne_eq, (Fin.succ_ne_zero j).symm, not_false_eq_true, true_and, Fin.cons_zero, Fin.cons_succ,
      tw_time]
    by_cases ht : t + 1 = 0 <;> simp [ht, cs_zero]
  · show (if t + 1 = 0 then cm mt x i else 1) = cs (sheet _ _ i.succ 0)
    rw [sheet_symm]
    unfold sheet cm
    simp only [ne_eq, (Fin.succ_ne_zero i).symm, not_false_eq_true, true_and, Fin.cons_zero, Fin.cons_succ,
      tw_time]
    by_cases ht : t + 1 = 0 <;> simp [ht, cs_zero]
  · show s3 ms x i j = cs (sheet _ _ i.succ j.succ)
    unfold s3
    refine congrArg cs ?_
    unfold sheet
    simp only [Fin.cons_succ, ne_eq, Fin.succ_inj]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, not_false_eq_true, true_and]
      rw [tw_space 0 mt ms i j hij]

/-- **The twisted trace of the kernel with the spatial twist `ms`, with the flips `mt`, is Seth's twisted partition
function of the class `(mt, ms)`.** -/
theorem twAt_cm (ms mt : Fin 3 → ZMod 2) (β : ℝ) :
    twAt (linkHaar 2 (SliceSite (m + 1))) (K ms β) (twistLinks (cm mt)) (m + 1) =
      twistedZ (m + 1) β (YMCentre.Twist.tw mt ms) := by
  rw [twistedZ_eq_sigZ]
  have h := tw_steps (sh := ssh (m + 1)) (s₃ := s3 ms) (c := cm mt) (centreTwist_cm mt) β m
  refine Eq.trans ?_ (h.trans (sigZ_congr (timeSh (m + 1) (ssh (m + 1))) (lsh (m + 1))
    (faceSign_cs _ (sheet_symm _)) (later m) (Equiv.refl _) later_shift (bothSign_later mt ms) β))
  rfl

end trace

/-! ## The electric sectors -/

section sectors

variable {m : ℕ}

/-- `(−1)^b`. -/
def sgn2 (b : ZMod 2) : ℝ := (-1 : ℝ) ^ b.val

theorem sgn2_sq (b : ZMod 2) : sgn2 b * sgn2 b = 1 := by
  unfold sgn2
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

theorem sum_z2 (f : ZMod 2 → ℝ) : ∑ a : ZMod 2, f a = f 0 + f 1 := Fin.sum_univ_two f

/-- The twisted partition function of the class with temporal part `v` and spatial part `ms`. -/
def tz (m : ℕ) (β : ℝ) (v ms : Fin 3 → ZMod 2) : ℝ := twistedZ (m + 1) β (YMCentre.Twist.tw v ms)

theorem twAt_t (ms : Fin 3 → ZMod 2) (β : ℝ) (v : Fin 3 → ZMod 2) :
    twAt (linkHaar 2 (SliceSite (m + 1))) (K ms β) (ft ms β v).κ (m + 1) = tz m β v ms :=
  twAt_cm ms v β

theorem twAt_tt (ms : Fin 3 → ZMod 2) (β : ℝ) (a b : Fin 3 → ZMod 2) :
    twAt (linkHaar 2 (SliceSite (m + 1))) (K ms β) ((ft ms β a).κ ∘ (ft ms β b).κ) (m + 1) = tz m β (a + b) ms := by
  rw [tz, ← twAt_cm ms (a + b) β, ← twistLinks_cm]
  rfl

theorem twAt_ttt (ms : Fin 3 → ZMod 2) (β : ℝ) (a b c : Fin 3 → ZMod 2) :
    twAt (linkHaar 2 (SliceSite (m + 1))) (K ms β) ((ft ms β a).κ ∘ ((ft ms β b).κ ∘ (ft ms β c).κ)) (m + 1) =
      tz m β (a + (b + c)) ms := by
  rw [tz, ← twAt_cm ms (a + (b + c)) β, ← twistLinks_cm, ← twistLinks_cm]
  rfl

theorem twAt_id (ms : Fin 3 → ZMod 2) (β : ℝ) :
    twAt (linkHaar 2 (SliceSite (m + 1))) (K ms β) id (m + 1) = tz m β 0 ms := by
  rw [tz, ← twAt_cm ms 0 β, twistLinks_cm_zero]

/-- **Each electric sector is the average of the eight twisted partition functions, with the signs of the sector.** -/
theorem leaf_eq_twisted (ms : Fin 3 → ZMod 2) (β : ℝ) {s₁ s₂ s₃ : ℝ} (h₁ : s₁ * s₁ = 1) (h₂ : s₂ * s₂ = 1)
    (h₃ : s₃ * s₃ = 1) :
    (flips (L := m + 1) ms β).leaf s₁ s₂ s₃ (m + 1) =
      ((tz m β ![0, 0, 0] ms) + s₁ * (tz m β ![1, 0, 0] ms) + s₂ * (tz m β ![0, 1, 0] ms) +
        s₁ * s₂ * (tz m β ![1, 1, 0] ms) + s₃ * (tz m β ![0, 0, 1] ms) + s₁ * s₃ * (tz m β ![1, 0, 1] ms) +
        s₂ * s₃ * (tz m β ![0, 1, 1] ms) + s₁ * s₂ * s₃ * (tz m β ![1, 1, 1] ms)) / 8 := by
  rw [Twist3.leaf_eq _ h₁ h₂ h₃]
  have e0 : (0 : Fin 3 → ZMod 2) = ![0, 0, 0] := by decide
  have e12 : (![1, 0, 0] : Fin 3 → ZMod 2) + ![0, 1, 0] = ![1, 1, 0] := by decide
  have e13 : (![1, 0, 0] : Fin 3 → ZMod 2) + ![0, 0, 1] = ![1, 0, 1] := by decide
  have e23 : (![0, 1, 0] : Fin 3 → ZMod 2) + ![0, 0, 1] = ![0, 1, 1] := by decide
  have e123 : (![1, 0, 0] : Fin 3 → ZMod 2) + ![0, 1, 1] = ![1, 1, 1] := by decide
  simp only [flips, twAt_id, twAt_t, twAt_tt, twAt_ttt, e0, e12, e13, e23, e123]

/-- **Tom's `Z_e` is eight times an electric sector of the twisted transfer operator.** -/
theorem ze_eq_leaf (ms k : Fin 3 → ZMod 2) (β : ℝ) :
    YMCentre.Twist.Ze (twistedZ (m + 1) β) ms k = 8 * (flips (L := m + 1) ms β).leaf (sgn2 (k 0)) (sgn2 (k 1)) (sgn2 (k 2)) (m + 1) := by
  rw [leaf_eq_twisted ms β (sgn2_sq _) (sgn2_sq _) (sgn2_sq _)]
  unfold YMCentre.Twist.Ze
  rw [YMCentre.Twist.sum3]
  simp only [sum_z2, YMCentre.Twist.dot, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one,
    YMCentre.Twist.ElectricRP.neg_one_pow_val_add, ZMod.val_zero, pow_zero]
  simp only [sgn2, tz]
  ring

/-- **Every electric sector of every twisted torus is nonnegative**: `Z_e[m_s, k] ≥ 0`. -/
theorem ze_nonneg (hm : 1 ≤ m) {β : ℝ} (hβ : 0 ≤ β) (ms k : Fin 3 → ZMod 2) :
    0 ≤ YMCentre.Twist.Ze (twistedZ (m + 1) β) ms k := by
  rw [ze_eq_leaf]
  refine mul_nonneg (by norm_num) ((Twist3.spectral_leaf (flips (L := m + 1) ms β)
    (aKernel_symm (ssh (m + 1)) (continuous_sAct3 (s3 ms)))
    (aKernel_nonneg (ssh (m + 1)) (continuous_sAct3 (s3 ms)) hβ (sAct3_nonneg (s3 ms)))
    (sgn2_sq _) (sgn2_sq _) (sgn2_sq _)).nonneg (by omega))

end sectors

/-! ## The duality -/

/-- **Tom's duality (v2-10, thm:duality) for `SU(2)` on `(ℤ/L)⁴`**: for every spatial twist `m_s` and electric flux `k`,
`∑_{m_t} (−1)^{k·m_t} Z[m_s, m_t] ≥ 0`, at every `β ≥ 0` and every `L ≥ 2`. -/
theorem duality (L : ℕ) [NeZero L] (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) : YMCentre.Twist.Duality (twistedZ L β) := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  exact fun ms k => ze_nonneg (by omega) hβ ms k

/-- **The duality in every slicing** (v2-10, thm:lock's "positivity in every slicing"). -/
theorem dualityAll (L : ℕ) [NeZero L] (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) :
    YMCentre.Twist.DualityAll (twistedZ L β) :=
  YMCentre.Twist.dualityAll_of_symm (duality L hL hβ) (RH.TwinObjects.twistedZ_symm L β)

end RH.CentreDuality

end
