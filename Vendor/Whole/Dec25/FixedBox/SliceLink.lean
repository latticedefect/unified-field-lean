import Vendor.Whole.Dec25.HurwitzGauge.ObsStrip
import Vendor.Whole.Dec23.TransferOperator.SliceKernel

/-!
# One link of a slice integrated out, and a plaquette glued onto another

`RH.CubeGlue.link_average` and its neighbours are for the configurations of the 4D lattice. Here are the same steps for the links of a
time slice, `SliceConfig N L`.

* `slice_average`: the Haar integral over a slice, with one link integrated first.
* `glue_one`: a weight on the link `l` replaces the link in a character by its target, with the factor `cf w n`.
* **`glue_four`**: `∫ χ_n(V₁ V₂ V₃⁻¹ V₄⁻¹) ∏ w(V_i t_i⁻¹) H(V) dV = cf(w, n)⁴ χ_n(t₁ t₂ t₃⁻¹ t₄⁻¹) ∫ H`, for four links on which `H` does not
  depend.
* `char_zero`: `∫ χ_n(V₁ Q) H = 0` for `n ≥ 1` when `Q`, `H` do not depend on the link.

Used by name: `cf`, `integral_chiK_glue`, `integral_chiK_zero` (`HurwitzGauge/ObsStrip.lean`), `chiK_inv`, `chiK_conj`.
The proof of `slice_average` is that of `RH.CubeGlue.link_average`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.FixedBox

open MeasureTheory StatementsV3 Filter RH.TransferOperator RH.HurwitzGauge YMCentre.Toy2D

variable {N L : ℕ}

/-- A spatial link of a slice. -/
abbrev SL (L : ℕ) : Type := SliceSite L × Fin 3

/-- Replace the link `l` by `g`. -/
def setS (U : SliceConfig N L) (l : SL L) (g : SUN N) : SliceConfig N L := fun y i => if (y, i) = l then g else U y i

theorem setS_self (U : SliceConfig N L) (l : SL L) (g : SUN N) : setS U l g l.1 l.2 = g := if_pos rfl

theorem setS_ne (U : SliceConfig N L) {l : SL L} (g : SUN N) {y : SliceSite L} {i : Fin 3} (h : (y, i) ≠ l) :
    setS U l g y i = U y i := if_neg h

/-- `F` does not depend on the link `l`. -/
def FreeS {α : Type*} (l : SL L) (F : SliceConfig N L → α) : Prop := ∀ U g, F (setS U l g) = F U

theorem FreeS.link {l m : SL L} (h : m ≠ l) : FreeS l fun U : SliceConfig N L => U m.1 m.2 := fun U g => setS_ne U g h

theorem continuous_setS (l : SL L) : Continuous fun p : SliceConfig N L × SUN N => setS p.1 l p.2 := by
  refine continuous_pi fun y => continuous_pi fun i => ?_
  unfold setS
  split_ifs
  · exact continuous_snd
  · exact (continuous_apply i).comp ((continuous_apply y).comp continuous_fst)

theorem continuous_lnk (l : SL L) : Continuous fun U : SliceConfig N L => U l.1 l.2 :=
  (continuous_apply l.2).comp (continuous_apply l.1)

variable [NeZero L]

theorem icS {f : SliceConfig N L → ℝ} (hf : Continuous f) : Integrable f (sliceHaar N L) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **One link integrated first.** -/
theorem slice_average (l : SL L) {F : SliceConfig N L → ℝ} (hF : Continuous F) :
    ∫ U, F U ∂sliceHaar N L = ∫ U, ∫ g, F (setS U l g) ∂sunHaar N ∂sliceHaar N L := by
  have h1 : ∀ g : SUN N, ∫ U, F (setS U l (g * U l.1 l.2)) ∂sliceHaar N L = ∫ U, F U ∂sliceHaar N L := fun g => by
    have hmp : MeasurePreserving (fun (U : SliceConfig N L) y i => (if (y, i) = l then g else 1) * U y i) (sliceHaar N L)
        (sliceHaar N L) := measurePreserving_pi _ _ fun y => measurePreserving_pi _ _ fun i => measurePreserving_mul_left (sunHaar N) _
    have e : ∀ U : SliceConfig N L, setS U l (g * U l.1 l.2) = fun y i => (if (y, i) = l then g else 1) * U y i := fun U => by
      funext y i
      by_cases h : (y, i) = l
      · subst h; simp [setS]
      · simp [setS, h]
    simp only [e]
    have h2 := integral_map (μ := sliceHaar N L) hmp.measurable.aemeasurable (f := F) hF.aestronglyMeasurable
    rw [hmp.map_eq] at h2
    exact h2.symm
  have hc : Continuous fun p : SUN N × SliceConfig N L => F (setS p.2 l (p.1 * p.2 l.1 l.2)) :=
    hF.comp ((continuous_setS l).comp (continuous_snd.prodMk (continuous_fst.mul ((continuous_lnk l).comp continuous_snd))))
  calc ∫ U, F U ∂sliceHaar N L = ∫ g, ∫ U, F (setS U l (g * U l.1 l.2)) ∂sliceHaar N L ∂sunHaar N := by
        simp only [h1, integral_const, probReal_univ, one_smul]
    _ = ∫ U, ∫ g, F (setS U l (g * U l.1 l.2)) ∂sunHaar N ∂sliceHaar N L :=
        integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    _ = _ := integral_congr_ae (Eventually.of_forall fun U =>
        integral_mul_right_eq_self (μ := sunHaar N) (fun g => F (setS U l g)) (U l.1 l.2))

/-- **A weight on the link `l` puts the target `t` in its place.** -/
theorem glue_one (l : SL L) {w : SUN 2 → ℝ} (hw : Continuous w) (hc : ∀ g U, w (g * U * g⁻¹) = w U) (n : ℕ)
    {P Q : SliceConfig 2 L → SUN 2} {H : SliceConfig 2 L → ℝ} (cP : Continuous P) (cQ : Continuous Q) (cH : Continuous H)
    (fP : FreeS l P) (fQ : FreeS l Q) (fH : FreeS l H) (t : SUN 2) :
    ∫ V, chiK n (P V * V l.1 l.2 * Q V) * (w (V l.1 l.2 * t⁻¹) * H V) ∂sliceHaar 2 L =
      cf w n * ∫ V, chiK n (P V * t * Q V) * H V ∂sliceHaar 2 L := by
  have cl := continuous_lnk (N := 2) l
  rw [slice_average l (F := fun V => chiK n (P V * V l.1 l.2 * Q V) * (w (V l.1 l.2 * t⁻¹) * H V))
      (((continuous_chiK n).comp ((cP.mul cl).mul cQ)).mul ((hw.comp (cl.mul continuous_const)).mul cH)),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  simp only [setS_self, fP _ _, fQ _ _, fH _ _]
  have e : ∀ g, chiK n (P V * g * Q V) * (w (g * t⁻¹) * H V) = chiK n (P V * g * Q V) * w (g * t⁻¹) * H V := fun g => by ring
  simp only [e]
  rw [integral_mul_const, integral_chiK_glue hw hc, inv_inv]
  ring

/-- A character through one free link integrates to zero. -/
theorem char_zero (l : SL L) {n : ℕ} (hn : 1 ≤ n) {Q : SliceConfig 2 L → SUN 2} {H : SliceConfig 2 L → ℝ} (cQ : Continuous Q)
    (cH : Continuous H) (fQ : FreeS l Q) (fH : FreeS l H) :
    ∫ V, chiK n (V l.1 l.2 * Q V) * H V ∂sliceHaar 2 L = 0 := by
  rw [slice_average l (F := fun V => chiK n (V l.1 l.2 * Q V) * H V)
    (((continuous_chiK n).comp ((continuous_lnk l).mul cQ)).mul cH)]
  have e : ∀ V : SliceConfig 2 L, ∫ g, chiK n (setS V l g l.1 l.2 * Q (setS V l g)) * H (setS V l g) ∂sunHaar 2 = 0 := fun V => by
    simp only [setS_self, fQ _ _, fH _ _]
    rw [integral_mul_const]
    have h := integral_chiK_zero hn 1 (Q V)
    simp only [one_mul] at h
    rw [h, zero_mul]
  simp only [e, integral_zero]

/-- **Four links round a plaquette, each with a weight.** -/
theorem glue_four {l₁ l₂ l₃ l₄ : SL L} (h12 : l₁ ≠ l₂) (h13 : l₁ ≠ l₃) (h14 : l₁ ≠ l₄) (h23 : l₂ ≠ l₃) (h24 : l₂ ≠ l₄)
    (h34 : l₃ ≠ l₄) {w : SUN 2 → ℝ} (hw : Continuous w) (hc : ∀ g U, w (g * U * g⁻¹) = w U) (n : ℕ)
    {H : SliceConfig 2 L → ℝ} (cH : Continuous H) (f1 : FreeS l₁ H) (f2 : FreeS l₂ H) (f3 : FreeS l₃ H) (f4 : FreeS l₄ H)
    (t₁ t₂ t₃ t₄ : SUN 2) :
    ∫ V, chiK n (V l₁.1 l₁.2 * V l₂.1 l₂.2 * (V l₃.1 l₃.2)⁻¹ * (V l₄.1 l₄.2)⁻¹) * (w (V l₁.1 l₁.2 * t₁⁻¹) *
        (w (V l₂.1 l₂.2 * t₂⁻¹) * (w (V l₃.1 l₃.2 * t₃⁻¹) * (w (V l₄.1 l₄.2 * t₄⁻¹) * H V)))) ∂sliceHaar 2 L =
      cf w n ^ 4 * chiK n (t₁ * t₂ * t₃⁻¹ * t₄⁻¹) * ∫ V, H V ∂sliceHaar 2 L := by
  have c1 := continuous_lnk (N := 2) l₁
  have c2 := continuous_lnk (N := 2) l₂
  have c3 := continuous_lnk (N := 2) l₃
  have c4 := continuous_lnk (N := 2) l₄
  have w4 : Continuous fun V : SliceConfig 2 L => w (V l₄.1 l₄.2 * t₄⁻¹) * H V := (hw.comp (c4.mul continuous_const)).mul cH
  have w3 : Continuous fun V : SliceConfig 2 L => w (V l₃.1 l₃.2 * t₃⁻¹) * (w (V l₄.1 l₄.2 * t₄⁻¹) * H V) :=
    (hw.comp (c3.mul continuous_const)).mul w4
  have w2 : Continuous fun V : SliceConfig 2 L => w (V l₂.1 l₂.2 * t₂⁻¹) * (w (V l₃.1 l₃.2 * t₃⁻¹) * (w (V l₄.1 l₄.2 * t₄⁻¹) * H V)) :=
    (hw.comp (c2.mul continuous_const)).mul w3
  -- the four steps
  have s1 := glue_one l₁ hw hc n (P := fun _ => 1) (Q := fun V => V l₂.1 l₂.2 * (V l₃.1 l₃.2)⁻¹ * (V l₄.1 l₄.2)⁻¹)
    continuous_const ((c2.mul c3.inv).mul c4.inv) w2 (fun _ _ => rfl)
    (fun V g => by simp only [setS_ne V g h12.symm, setS_ne V g h13.symm, setS_ne V g h14.symm])
    (fun V g => by simp only [setS_ne V g h12.symm, setS_ne V g h13.symm, setS_ne V g h14.symm, f1 V g]) t₁
  have s2 := glue_one l₂ hw hc n (P := fun _ => t₁) (Q := fun V => (V l₃.1 l₃.2)⁻¹ * (V l₄.1 l₄.2)⁻¹)
    continuous_const (c3.inv.mul c4.inv) w3 (fun _ _ => rfl)
    (fun V g => by simp only [setS_ne V g h23.symm, setS_ne V g h24.symm])
    (fun V g => by simp only [setS_ne V g h23.symm, setS_ne V g h24.symm, f2 V g]) t₂
  have s3 := glue_one l₃ hw hc n (P := fun V => V l₄.1 l₄.2) (Q := fun _ => (t₁ * t₂)⁻¹) c4 continuous_const w4
    (fun V g => by simp only [setS_ne V g h34.symm]) (fun _ _ => rfl)
    (fun V g => by simp only [setS_ne V g h34.symm, f3 V g]) t₃
  have s4 := glue_one l₄ hw hc n (P := fun _ => 1) (Q := fun _ => t₃ * (t₁ * t₂)⁻¹) continuous_const continuous_const cH
    (fun _ _ => rfl) (fun _ _ => rfl) f4 t₄
  have e1 : ∀ V : SliceConfig 2 L, V l₁.1 l₁.2 * V l₂.1 l₂.2 * (V l₃.1 l₃.2)⁻¹ * (V l₄.1 l₄.2)⁻¹ =
      1 * V l₁.1 l₁.2 * (V l₂.1 l₂.2 * (V l₃.1 l₃.2)⁻¹ * (V l₄.1 l₄.2)⁻¹) := fun V => by group
  have e2 : ∀ V : SliceConfig 2 L, 1 * t₁ * (V l₂.1 l₂.2 * (V l₃.1 l₃.2)⁻¹ * (V l₄.1 l₄.2)⁻¹) =
      t₁ * V l₂.1 l₂.2 * ((V l₃.1 l₃.2)⁻¹ * (V l₄.1 l₄.2)⁻¹) := fun V => by group
  have e3 : ∀ V : SliceConfig 2 L, chiK n (t₁ * t₂ * ((V l₃.1 l₃.2)⁻¹ * (V l₄.1 l₄.2)⁻¹)) =
      chiK n (V l₄.1 l₄.2 * V l₃.1 l₃.2 * (t₁ * t₂)⁻¹) := fun V => by
    rw [← chiK_inv]; congr 1; group
  have e4 : ∀ V : SliceConfig 2 L, V l₄.1 l₄.2 * t₃ * (t₁ * t₂)⁻¹ = 1 * V l₄.1 l₄.2 * (t₃ * (t₁ * t₂)⁻¹) := fun V => by group
  have e5 : chiK n (1 * t₄ * (t₃ * (t₁ * t₂)⁻¹)) = chiK n (t₁ * t₂ * t₃⁻¹ * t₄⁻¹) := by
    rw [← chiK_inv]; congr 1; group
  simp only [e1]
  rw [s1]
  simp only [e2]
  rw [s2]
  simp only [e3]
  rw [s3]
  simp only [e4]
  rw [s4, e5, integral_const_mul]
  ring

end RH.FixedBox

#print axioms RH.FixedBox.slice_average
#print axioms RH.FixedBox.glue_four
#print axioms RH.FixedBox.char_zero
