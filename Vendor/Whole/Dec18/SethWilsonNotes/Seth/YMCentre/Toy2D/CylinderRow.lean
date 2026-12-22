import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Toy2D.Cylinder

/-!
# Native integration of one cylinder row (`YMCentre/Toy2D/CylinderRow.lean`)

[AUTHOR: Claude (CLAUDE-T10-A) — pending non-author 3-Lens review by Antigravity]
CLAUDE-T10-A-B2 (compiled in scratch; see `logs/`). See `DESIGN.md` §1.2 link N7.

For a fixed bottom slice `s` and temporal links `u`, the gauge-covariant change of variables
`Z_x = P_x s'_x P_{x+1}⁻¹`, `P_k = σ_k u_k`, `σ_k = s_0 ⋯ s_{k-1}` (prefix holonomy, NOT periodic),
`u_k = u (k mod L)` (periodic) is a product of left/right Haar translations, and
* `Z_x = σ_x p_x⁻¹ σ_x⁻¹` (so `plaqWeight β Z_x = plaqWeight β p_x`),
* `hol Z · hol s = u_0 (hol s') u_0⁻¹` (telescoping).
Hence (`integral_row`), for every continuous class function `g`,
`∫ rowWeight β s r · g(hol s') d(rowHaar) = rowKernel L β g (hol s)`, where
`rowKernel L β g W = ∫ ∏_x w(Z_x) · g(Z_0 ⋯ Z_{L-1} W) dZ` depends on `s` only through `hol s`.
No Weyl formula and no character theory is used here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Toy2D

open StatementsV3 MeasureTheory
open YMCentre.Compactified (halfReTr)
open Fin.NatCast

/-- Unnormalized `m`-plaquette convolution kernel `∫ ∏ w(Z_x) g(hol Z · W) dZ`. -/
def rowKernel (m : ℕ) (β : ℝ) (g : SUN 2 → ℝ) (W : SUN 2) : ℝ :=
  ∫ Z : Fin m → SUN 2, (∏ x, plaqWeight β (Z x)) * g (holonomy Z * W)
    ∂(Measure.pi fun _ => sunHaar 2)

/-- Ordered telescoping `∏_x P_x b_x P_{x+1}⁻¹ = P_0 (∏ b) P_m⁻¹`. -/
theorem prod_ofFn_telescope {G : Type*} [Group G] :
    ∀ (m : ℕ) (P : ℕ → G) (b : Fin m → G),
      (List.ofFn fun x : Fin m => P x.val * b x * (P (x.val + 1))⁻¹).prod =
        P 0 * (List.ofFn b).prod * (P m)⁻¹
  | 0, P, b => by simp
  | m + 1, P, b => by
    have ih := prod_ofFn_telescope m P (fun x => b x.castSucc)
    rw [List.ofFn_succ', List.ofFn_succ', List.prod_concat, List.prod_concat]
    simp only [Fin.val_castSucc, Fin.val_last] at ih ⊢
    rw [ih]; group

/-- Prefix holonomy `σ_k = s_0 ⋯ s_{k-1}`. -/
def pre {m : ℕ} (s : Fin m → SUN 2) (k : ℕ) : SUN 2 := ((List.ofFn s).take k).prod

theorem pre_zero {m : ℕ} (s : Fin m → SUN 2) : pre s 0 = 1 := by simp [pre]

theorem pre_succ {m : ℕ} (s : Fin m → SUN 2) (x : Fin m) : pre s (x.val + 1) = pre s x.val * s x := by
  simp [pre, List.take_add_one, List.prod_append, x.isLt]

theorem pre_length {m : ℕ} (s : Fin m → SUN 2) : pre s m = holonomy s := by
  simp [pre, holonomy, List.take_of_length_le]

variable (L : ℕ) [NeZero L]

/-- Gauge frame `P_k = σ_k u_{k mod L}`. -/
def frame (s u : Slice L) (k : ℕ) : SUN 2 := pre s k * u (k : Fin L)

/-- The row change of variables `s' ↦ Z`, `Z_x = P_x s'_x P_{x+1}⁻¹`. -/
def rowShift (s u : Slice L) : Slice L ≃ᵐ Slice L :=
  MeasurableEquiv.piCongrRight fun x : Fin L =>
    (MeasurableEquiv.mulLeft (frame L s u x.val)).trans
      (MeasurableEquiv.mulRight (frame L s u (x.val + 1))⁻¹)

theorem rowShift_apply (s u s' : Slice L) (x : Fin L) :
    rowShift L s u s' x = frame L s u x.val * s' x * (frame L s u (x.val + 1))⁻¹ := rfl

theorem measurePreserving_rowShift (s u : Slice L) :
    MeasurePreserving (rowShift L s u) (sliceHaar L) (sliceHaar L) :=
  measurePreserving_pi _ _ fun _ =>
    (measurePreserving_mul_right (sunHaar 2) _).comp (measurePreserving_mul_left (sunHaar 2) _)

theorem natCast_val_succ (x : Fin L) : (((x.val + 1 : ℕ)) : Fin L) = x + 1 := by
  rw [Nat.cast_add, Fin.cast_val_eq_self, Nat.cast_one]

/-- `Z_x = σ_x p_x⁻¹ σ_x⁻¹`. -/
theorem rowShift_eq_conj (s u s' : Slice L) (x : Fin L) :
    rowShift L s u s' x = pre s x.val * (plaq L s (u, s') x)⁻¹ * (pre s x.val)⁻¹ := by
  rw [rowShift_apply, frame, frame, pre_succ, natCast_val_succ, Fin.cast_val_eq_self, plaq]
  group

theorem plaqWeight_rowShift (β : ℝ) (s u s' : Slice L) (x : Fin L) :
    plaqWeight β (rowShift L s u s' x) = plaqWeight β (plaq L s (u, s') x) := by
  rw [rowShift_eq_conj, plaqWeight_conj, plaqWeight_inv]

/-- `hol Z · hol s = u_0 (hol s') u_0⁻¹`. -/
theorem holonomy_rowShift_mul (s u s' : Slice L) :
    holonomy (rowShift L s u s') * holonomy s = u 0 * holonomy s' * (u 0)⁻¹ := by
  have h := prod_ofFn_telescope L (frame L s u) s'
  have h0 : frame L s u 0 = u 0 := by simp [frame, pre_zero]
  have hL : frame L s u L = holonomy s * u 0 := by
    rw [frame, pre_length, Fin.natCast_self]
  rw [holonomy, show (List.ofFn (rowShift L s u s')) =
    List.ofFn fun x : Fin L => frame L s u x.val * s' x * (frame L s u (x.val + 1))⁻¹ from rfl, h,
    h0, hL, holonomy]
  group
  rfl

/-- **Row integration.** For a continuous class function `g`. -/
theorem integral_row (β : ℝ) (s : Slice L) {g : SUN 2 → ℝ} (hg : Continuous g)
    (hcl : ∀ h P : SUN 2, g (h * P * h⁻¹) = g P) :
    ∫ r, rowWeight L β s r * g (holonomy r.2) ∂(rowHaar L) =
      rowKernel L β g (holonomy s) := by
  have h1 : Continuous fun r : Row L => (s, r) := continuous_const.prodMk continuous_id
  have h2 := (continuous_rowWeight L β).comp h1
  have hc : Continuous fun r : Row L => rowWeight L β s r * g (holonomy r.2) :=
    h2.mul (hg.comp ((continuous_holonomy L).comp continuous_snd))
  have hin : ∀ u : Slice L,
      ∫ s', rowWeight L β s (u, s') * g (holonomy s') ∂(sliceHaar L) =
        rowKernel L β g (holonomy s) := by
    intro u
    have hpt : ∀ s' : Slice L, rowWeight L β s (u, s') * g (holonomy s') =
        (∏ x, plaqWeight β (rowShift L s u s' x)) * g (holonomy (rowShift L s u s') * holonomy s) := by
      intro s'
      simp only [rowWeight, plaqWeight_rowShift, holonomy_rowShift_mul, hcl]
    have hmp := (measurePreserving_rowShift L s u).integral_comp'
      (fun Z : Slice L => (∏ x, plaqWeight β (Z x)) * g (holonomy Z * holonomy s))
    exact (congrArg (integral (sliceHaar L)) (funext hpt)).trans hmp
  rw [rowHaar, integral_prod _ (integrable_of_continuous_of_compact _ hc)]
  simp only [hin]
  simp

/-- The `g ≡ 1` case: integrating out a row multiplies by `Z_β^L`. -/
theorem rowKernel_one (m : ℕ) (β : ℝ) (W : SUN 2) :
    rowKernel m β (fun _ => 1) W = Zβ β ^ m := by
  simp only [rowKernel, mul_one]
  rw [integral_fintype_prod_eq_prod (fun _ : Fin m => plaqWeight β), Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Zβ]

end YMCentre.Toy2D
