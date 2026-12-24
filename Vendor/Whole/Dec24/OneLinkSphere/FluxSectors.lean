import Vendor.Whole.Dec24.OneLinkSphere.OneLink
import Vendor.Whole.Dec23.OneBox.Flux

/-!
# Flux sectors in 2D: the one-link and slice kernels with the centre as a twist

`RH.OneBox.Twist μ K` is a continuous measure-preserving involution `κ` with `K(κx, κy) = K(x, y)`; its twisted trace
`tw n = ∫ Kⁿ(x, κx)` and its sector traces `sec s n = (trZ n + s tw n)/2` are the electric-flux sectors of
`RH.OneBox`. Here `κ` is the centre `−1 = YMIRBasin.ConcreteHaar.negOne` of `SU(2)`:

* `linkTwist β`: left multiplication by `−1` on the one-link kernel `linkKer β`; `linkTwist_tw`: the twisted trace is
  the sphere with one unit of 't Hooft flux, `genusZ β 0 n 1`; `sphere_sec_eq`, `sphere_sectors_spectral`,
  `genusZ_twisted_pos`, `sphere_double_le`.
* `sliceTwist m β`: `−1` on the last link of a slice of the 2D Wilson kernel `RH.TwoDTransfer.sliceKer`;
  `sliceTwist_tw`: the twisted trace is the twisted torus `YMCentre.Toy2D.torusZ m n β 1`; `torus_sec_eq`,
  `sliceKer_nonneg`, `torus_sectors_spectral`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.OneLinkSphere

open MeasureTheory Filter Topology StatementsV3 YMCentre.Toy2D
open YMIRBasin.ConcreteHaar (negOne coe_negOne)
open RH.TransferOperator (L2 kerOp cls HasRatio)
open RH.YangMillsTheta (disc surface genusZ)
open RH.TwoDTransfer (sliceKer slChar SeriesKernel)

/-! ## The centre of SU(2) -/

theorem negOne_mul_self : negOne * negOne = 1 := Subtype.ext (by rw [coe_mul_SUN, coe_negOne]; simp)

theorem negOne_comm (g : SUN 2) : negOne * g = g * negOne :=
  Subtype.ext (by rw [coe_mul_SUN, coe_mul_SUN, coe_negOne]; simp)

theorem negOne_inv_eq : negOne⁻¹ = negOne := inv_eq_of_mul_eq_one_right negOne_mul_self

/-! ## The sphere -/

/-- **The centre as a twist of the one-link kernel**: `κ x = −x`. -/
def linkTwist (β : ℝ) : RH.OneBox.Twist (sunHaar 2) (linkKer β) where
  κ := MeasurableEquiv.mulLeft negOne
  cont := by rw [MeasurableEquiv.coe_mulLeft]; exact continuous_const_mul negOne
  invol x := by
    rw [MeasurableEquiv.coe_mulLeft]
    show negOne * (negOne * x) = x
    rw [← mul_assoc, negOne_mul_self, one_mul]
  mp := by rw [MeasurableEquiv.coe_mulLeft]; exact measurePreserving_mul_left (sunHaar 2) negOne
  inv x y := by rw [MeasurableEquiv.coe_mulLeft]; exact linkKer_mul_left β negOne x y

theorem linkTwist_apply (β : ℝ) (x : SUN 2) : (linkTwist β).κ x = negOne * x := by
  show MeasurableEquiv.mulLeft negOne x = negOne * x
  rw [MeasurableEquiv.coe_mulLeft]

/-- **The twisted trace of the one-link operator is the twisted sphere**: `tw (n + 1) = genusZ β 0 n 1`, the sphere of
`n + 1` plaquettes with one unit of 't Hooft flux, for every `β`. It joins `RH.OneBox.Twist.tw` with
`RH.YangMillsTheta.genusZ` at `tw = 1`. -/
theorem linkTwist_tw (β : ℝ) (n : ℕ) : (linkTwist β).tw (n + 1) = genusZ β 0 n 1 := by
  show ∫ x, RH.TransferOperator.iter (sunHaar 2) (linkKer β) (n + 1 - 1) (x, (linkTwist β).κ x) ∂sunHaar 2 = _
  simp only [Nat.add_sub_cancel, linkTwist_apply, iter_linkKer, mul_inv_rev, mul_inv_cancel_left, negOne_inv_eq,
    integral_const, probReal_univ, one_smul]
  show disc β n negOne = surface β 0 n (negOne ^ (1 : ZMod 2).val)
  have h1 : (1 : ZMod 2).val = 1 := rfl
  rw [h1, pow_one]
  rfl

/-- **The flux sectors of the sphere**: `sec s (n + 1) = (genusZ β 0 n 0 + s genusZ β 0 n 1)/2` for `s = ±1`, the
sector with no flux and the sector with flux of the one-link operator. -/
theorem sphere_sec_eq (β : ℝ) (n : ℕ) {s : ℝ} (hs : s * s = 1) :
    (linkTwist β).sec s (n + 1) = (genusZ β 0 n 0 + s * genusZ β 0 n 1) / 2 := by
  rw [(linkTwist β).sec_eq hs, RH.OneBox.trZ_eq_cyclic, cyclic_linkKer, linkTwist_tw]

/-- **Each flux sector of the sphere is a sum of powers of eigenvalues `≥ 0`** (`β ≥ 0`), by
`RH.OneBox.Twist.spectral_sec` with the positivity `linkKer_nonneg`. -/
theorem sphere_sectors_spectral {β : ℝ} (hβ : 0 ≤ β) {s : ℝ} (hs : s * s = 1) :
    RH.OneBox.Spectral ((linkTwist β).sec s) :=
  (linkTwist β).spectral_sec (linkKer_symm β) (linkKer_nonneg hβ) hs

/-- **The twisted sphere is positive**: `0 < genusZ β 0 n 1` for every `β`, by `RH.OneBox.Twist.tw_pos`. -/
theorem genusZ_twisted_pos (β : ℝ) (n : ℕ) : 0 < genusZ β 0 n 1 := by
  rw [← linkTwist_tw]
  exact (linkTwist β).tw_pos (fun p => plaqWeight_pos β (p.1 * p.2⁻¹)) (n + 1)

/-- **`RH.OneBox.Twist.double_le` on the sphere** (`β ≥ 0`, `m ≥ 1`): the sphere of `2(m + 1)` plaquettes is at most the
no-flux sector of the sphere of `m + 1` plaquettes times that sphere,
`genusZ β 0 (2m + 1) 0 ≤ (genusZ β 0 m 0 + genusZ β 0 m 1)/2 · genusZ β 0 m 0`. -/
theorem sphere_double_le {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hm : 1 ≤ m) :
    genusZ β 0 (2 * m + 1) 0 ≤ (genusZ β 0 m 0 + genusZ β 0 m 1) / 2 * genusZ β 0 m 0 := by
  have h := (linkTwist β).double_le (linkKer_symm β) (linkKer_nonneg hβ) (n := m + 1) (by omega)
    ((linkTwist β).tw_pos (fun p => plaqWeight_pos β (p.1 * p.2⁻¹)) (m + 1)).le
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, RH.OneBox.trZ_eq_cyclic, RH.OneBox.trZ_eq_cyclic, cyclic_linkKer,
    cyclic_linkKer, sphere_sec_eq β m (by norm_num : (1 : ℝ) * 1 = 1), one_mul] at h
  exact h

/-! ## The torus -/

/-- The centre element `−1` at the last link of a slice of `m + 1` links, `1` at the others. -/
def lastFlip (m : ℕ) (i : Fin (m + 1)) : SUN 2 := if i = Fin.last m then negOne else 1

theorem lastFlip_comm (m : ℕ) (i : Fin (m + 1)) (g : SUN 2) : lastFlip m i * g = g * lastFlip m i := by
  unfold lastFlip
  split_ifs
  · exact negOne_comm g
  · rw [one_mul, mul_one]

theorem lastFlip_mul_self (m : ℕ) (i : Fin (m + 1)) : lastFlip m i * lastFlip m i = 1 := by
  unfold lastFlip
  split_ifs
  · exact negOne_mul_self
  · exact one_mul 1

theorem continuous_flip (m : ℕ) : Continuous fun (s : Slice (m + 1)) (i : Fin (m + 1)) => lastFlip m i * s i :=
  continuous_pi fun i => continuous_const.mul (continuous_apply i)

/-- Multiplying the last link of a slice by `−1`. -/
def sliceFlip (m : ℕ) : Slice (m + 1) ≃ᵐ Slice (m + 1) where
  toFun s i := lastFlip m i * s i
  invFun s i := lastFlip m i * s i
  left_inv s := funext fun i => by
    show lastFlip m i * (lastFlip m i * s i) = s i
    rw [← mul_assoc, lastFlip_mul_self, one_mul]
  right_inv s := funext fun i => by
    show lastFlip m i * (lastFlip m i * s i) = s i
    rw [← mul_assoc, lastFlip_mul_self, one_mul]
  measurable_toFun := (continuous_flip m).measurable
  measurable_invFun := (continuous_flip m).measurable

theorem sliceFlip_apply (m : ℕ) (s : Slice (m + 1)) (i : Fin (m + 1)) : sliceFlip m s i = lastFlip m i * s i := rfl

/-- Flipping the last link of both slices leaves every plaquette of the row unchanged (`−1` is central). -/
theorem plaq_flip (m : ℕ) (s u s' : Slice (m + 1)) (x : Fin (m + 1)) :
    plaq (m + 1) (sliceFlip m s) (u, sliceFlip m s') x = plaq (m + 1) s (u, s') x := by
  show lastFlip m x * s x * u (x + 1) * (lastFlip m x * s' x)⁻¹ * (u x)⁻¹ = s x * u (x + 1) * (s' x)⁻¹ * (u x)⁻¹
  have e1 : lastFlip m x * s x * u (x + 1) * (lastFlip m x * s' x)⁻¹ * (u x)⁻¹ =
      lastFlip m x * (s x * u (x + 1) * (s' x)⁻¹) * (lastFlip m x)⁻¹ * (u x)⁻¹ := by group
  rw [e1, lastFlip_comm, mul_assoc (s x * u (x + 1) * (s' x)⁻¹) (lastFlip m x), mul_inv_cancel, mul_one]

theorem sliceKer_flip (m : ℕ) (β : ℝ) (s s' : Slice (m + 1)) :
    sliceKer (m + 1) β (sliceFlip m s, sliceFlip m s') = sliceKer (m + 1) β (s, s') := by
  rw [RH.TwoDTransfer.sliceKer_apply, RH.TwoDTransfer.sliceKer_apply]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  exact Finset.prod_congr rfl fun x _ => by rw [plaq_flip]

/-- **The centre on the last link as a twist of the 2D Wilson transfer kernel.** -/
def sliceTwist (m : ℕ) (β : ℝ) : RH.OneBox.Twist (sliceHaar (m + 1)) (sliceKer (m + 1) β) where
  κ := sliceFlip m
  cont := continuous_flip m
  invol s := funext fun i => by
    show lastFlip m i * (lastFlip m i * s i) = s i
    rw [← mul_assoc, lastFlip_mul_self, one_mul]
  mp := by
    show MeasurePreserving (fun (s : Slice (m + 1)) (i : Fin (m + 1)) => lastFlip m i * s i)
      (Measure.pi fun _ => sunHaar 2) (Measure.pi fun _ => sunHaar 2)
    exact measurePreserving_pi _ _ fun i => measurePreserving_mul_left (sunHaar 2) (lastFlip m i)
  inv s s' := sliceKer_flip m β s s'

theorem holonomy_flip (m : ℕ) (s : Slice (m + 1)) : holonomy (sliceFlip m s) = negOne * holonomy s := by
  rw [holonomy_castSucc (sliceFlip m s), holonomy_castSucc s]
  have h1 : Fin.init (sliceFlip m s) = Fin.init s := funext fun i => by
    show lastFlip m i.castSucc * s i.castSucc = s i.castSucc
    rw [lastFlip, if_neg (Fin.castSucc_ne_last i), one_mul]
  have h2 : sliceFlip m s (Fin.last m) = negOne * s (Fin.last m) := by
    show lastFlip m (Fin.last m) * s (Fin.last m) = _
    rw [lastFlip, if_pos rfl]
  rw [h1, h2, ← mul_assoc, ← negOne_comm (holonomy (Fin.init s)), mul_assoc]

/-- The kernel `(s, s') ↦ Kⁿ⁺¹(s, κ s')` of the 2D Wilson kernel with the last link of `s'` flipped. -/
def twistIter (m n : ℕ) (β : ℝ) : C(Slice (m + 1) × Slice (m + 1), ℝ) :=
  (RH.TransferOperator.iter (sliceHaar (m + 1)) (sliceKer (m + 1) β) n).comp
    ⟨fun p => (p.1, sliceFlip m p.2), continuous_fst.prodMk ((continuous_flip m).comp continuous_snd)⟩

theorem seriesKernel_twistIter {β : ℝ} (hβ : 0 < β) (m n : ℕ) :
    SeriesKernel (slChar (m + 1)) (fun k => (3 : ℝ) ^ k)
      (fun k => (-1) ^ k * ((kappa β k * Zβ β) ^ (m + 1)) ^ (n + 1)) (twistIter m n β) where
  summable := by
    have h := ((RH.TwoDTransfer.seriesKernel_sliceKer hβ m).kerIter (RH.TwoDTransfer.orthoFamily_slChar m) n).summable
    refine h.congr fun k => ?_
    simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  hasSum s s' := by
    have h := ((RH.TwoDTransfer.seriesKernel_sliceKer hβ m).kerIter (RH.TwoDTransfer.orthoFamily_slChar m) n).hasSum
      s (sliceFlip m s')
    refine h.congr_fun fun k => ?_
    simp only [RH.TwoDTransfer.slChar_apply, holonomy_flip, chiK_negOne_mul]
    ring

/-- **The twisted trace of the 2D Wilson transfer operator is the 't Hooft-twisted torus** (`β > 0`):
`tw (n + 1) = torusZ m n β 1` on the `(m + 1) × (n + 1)` torus. It joins `RH.OneBox.Twist.tw` with
`YMCentre.Toy2D.torusZ` at `tw = 1`. -/
theorem sliceTwist_tw {β : ℝ} (hβ : 0 < β) (m n : ℕ) : (sliceTwist m β).tw (n + 1) = torusZ m n β 1 := by
  have h1 := (seriesKernel_twistIter hβ m n).hasSum_integral_diag (RH.TwoDTransfer.orthoFamily_slChar m)
  have h2 := torusZ_hasSum m n hβ 1
  have e : (sliceTwist m β).tw (n + 1) = ∫ x, twistIter m n β (x, x) ∂sliceHaar (m + 1) := rfl
  rw [e]
  refine h1.unique (h2.congr_fun fun k => ?_)
  have hv : (1 : ZMod 2).val = 1 := rfl
  rw [hv, mul_one, ← pow_mul]

/-- **The flux sectors of the torus** (`β > 0`): `sec s (n + 1) = (torusZ m n β 0 + s torusZ m n β 1)/2`; at `s = 1`
it is the no-flux sector, at `s = −1` the flux sector. -/
theorem torus_sec_eq {β : ℝ} (hβ : 0 < β) (m n : ℕ) {s : ℝ} (hs : s * s = 1) :
    (sliceTwist m β).sec s (n + 1) = (torusZ m n β 0 + s * torusZ m n β 1) / 2 := by
  rw [(sliceTwist m β).sec_eq hs, RH.OneBox.trZ_eq_cyclic, ← RH.TwoDTransfer.torusZ_eq_cyclic hβ, sliceTwist_tw hβ]

/-- **The 2D Wilson transfer operator is positive** (`β > 0`): `0 ≤ ⟪f, T f⟫`, its character coefficients
`(κₖ Z_β)^{m+1}` being `≥ 0`. -/
theorem sliceKer_nonneg {β : ℝ} (hβ : 0 < β) (m : ℕ) (f : L2 (sliceHaar (m + 1))) :
    0 ≤ inner ℝ f (kerOp (sliceHaar (m + 1)) (sliceKer (m + 1) β) f) := by
  have h := (RH.TwoDTransfer.seriesKernel_sliceKer hβ m).hasSum_inner (RH.TwoDTransfer.orthoFamily_slChar m) f f
  refine h.nonneg fun k => mul_nonneg (pow_nonneg ?_ _) (mul_self_nonneg _)
  rw [kappa_eq_cHat openSU2CharacterStatements]
  exact mul_nonneg (cHat_pos hβ k).le (Zβ_pos β).le

/-- **Each flux sector of the torus is a sum of powers of eigenvalues `≥ 0`** (`β > 0`), by
`RH.OneBox.Twist.spectral_sec`. -/
theorem torus_sectors_spectral {β : ℝ} (hβ : 0 < β) (m : ℕ) {s : ℝ} (hs : s * s = 1) :
    RH.OneBox.Spectral ((sliceTwist m β).sec s) :=
  (sliceTwist m β).spectral_sec (RH.TwoDTransfer.sliceKer_symm hβ m) (sliceKer_nonneg hβ m) hs

end RH.OneLinkSphere
