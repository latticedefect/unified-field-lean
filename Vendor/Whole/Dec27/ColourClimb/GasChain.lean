import Vendor.Whole.Dec27.ColourClimb.FaceGas
import Vendor.Whole.Dec27.ColourClimb.LinkChain

/-!
# A set of faces pays a quark link for each of its time faces

Tom, 2026-12-27: "Go for one β₀ for all N on every thickness; weak coupling stays open".

`gasT Y = ∫ ∏_Y (w - 1)` on `ℤ/(m+2) × S`. With the time links held fixed it is a closed chain of slices (`gasT_cut`): the time faces of a step are one kernel for each link of the slice, the spatial faces a factor on the slice.

* `fac`: `u` for a time face, except on the two steps next to the time `0`, and `δ` for every other face.
* **`gasT_le`**: `|gasT Y| ≤ ∏_Y fac`, when `|w - 1| ≤ δ` and the step of `w` contracts functions of mean zero on one link by `u`. No sign, no order, any `Y`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

-- An import makes these instances everywhere; `Rooted` and `PrimeOrbits` are stated with the decidable ones.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.ColourClimb

open MeasureTheory StatementsV3 Filter Finset RH.OneBox
open RH.TransferOperator hiding hol
open RH.PrimeOrbits (One)
open RH.PatchGap (pr)
open RH.CubeGlue (Pair)

/-! ### Time faces and spatial faces -/

/-- The planes of a slice. -/
abbrev Pr3 : Type := {q : Fin 3 × Fin 3 // q.1 < q.2}

/-- The plane of time and a direction of the slice. -/
def tp (i : Fin 3) : Pair := ⟨(0, i.succ), Fin.succ_pos i⟩

/-- A plane of the slice among the planes of the box. -/
def sp (q : Pr3) : Pair := ⟨(q.1.1.succ, q.1.2.succ), Fin.succ_lt_succ_iff.2 q.2⟩

theorem prod_pair (h : Pair → ℝ) : ∏ q, h q = (∏ q : Pr3, h (sp q)) * ∏ i, h (tp i) := by
  have hb : Function.Bijective (Sum.elim sp tp) := by decide
  rw [← hb.prod_comp h, Fintype.prod_sum_type]; rfl

section slices

variable {N : ℕ} [NeZero N] {S : Type} [Fintype S] [DecidableEq S] (sh : Fin 3 → S → S)

theorem prod_slices {n : ℕ} [NeZero n] (h : (ZMod n × S) × Pair → ℝ) : ∏ p, h p = ∏ t : ZMod n, ((∏ x : S, ∏ q : Pr3, h ((t, x), sp q)) * ∏ l : S × Fin 3, h ((t, l.1), tp l.2)) := by
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
  refine prod_congr rfl fun t _ => ?_
  rw [Fintype.prod_prod_type (f := fun l : S × Fin 3 => h ((t, l.1), tp l.2)), ← prod_mul_distrib]
  exact prod_congr rfl fun x _ => prod_pair _

/-- A kernel for each link of a slice. -/
def linkProd (k : S × Fin 3 → C(SUN N × SUN N, ℝ)) : C(Links N S × Links N S, ℝ) :=
  ⟨fun p => ∏ l, k l (p.1 l.1 l.2, p.2 l.1 l.2), continuous_finsetProd _ fun l _ => (k l).continuous.comp (by fun_prop)⟩

/-- `con_tens` on the links of a slice. -/
theorem con_linkProd {k : S × Fin 3 → C(SUN N × SUN N, ℝ)} {c : S × Fin 3 → ℝ} (h : ∀ l, Con (sunHaar N) (k l) (c l)) : Con (linkHaar N S) (linkProd k) (∏ l, c l) := fun φ => by
  let φ' : C(S × Fin 3 → SUN N, ℝ) := ⟨fun z => φ (cur z), φ.continuous.comp continuous_cur⟩
  have e : ∀ z, act (linkHaar N S) (linkProd k) φ (cur z) = act (pr (sunHaar N) (S × Fin 3)) (tens k) φ' z := fun z => by
    rw [act_apply, act_apply, ← integral_cur]; rfl
  rw [← integral_cur, ← integral_cur fun U => φ U ^ 2]
  simp only [e]
  exact con_tens h φ'

variable (w : C(SUN N, ℝ)) {n : ℕ} (s : (ZMod n × S) × Pair → SUN N) (Y : Finset ((ZMod n × S) × Pair)) (W : Rungs N S) (t : ZMod n)

/-- The time face of `Y` on the link `l` after the time `t`. -/
def linkK (l : S × Fin 3) : C(SUN N × SUN N, ℝ) :=
  if ((t, l.1), tp l.2) ∈ Y then turnK w (s ((t, l.1), tp l.2) * W l.1) (W (sh l.2 l.1))⁻¹ else ContinuousMap.const _ 1

/-- The spatial faces of `Y` at the time `t`. -/
def spaceK : C(Links N S, ℝ) :=
  ⟨fun A => ∏ x : S, ∏ q : Pr3, if ((t, x), sp q) ∈ Y then w (s ((t, x), sp q) * sPlaq sh A x q.1.1 q.1.2) - 1 else 1, by
    refine continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun q _ => ?_
    split_ifs
    · refine (w.continuous.comp (continuous_const.mul ?_)).sub continuous_const
      unfold sPlaq; fun_prop
    · exact continuous_const⟩

/-- The faces of `Y` in one time step. -/
def sliceK : C(Links N S × Links N S, ℝ) :=
  ⟨fun p => spaceK sh w s Y t p.1 * linkProd (linkK sh w s Y W t) p, ((spaceK sh w s Y t).continuous.comp continuous_fst).mul (linkProd (linkK sh w s Y W t)).continuous⟩

/-- **A set of faces as a closed chain of slices.** -/
theorem gasT_cut [NeZero n] : gasT (timeSh n sh) w s Y =
    ∫ p : (ZMod n → Rungs N S) × (ZMod n → Links N S), ∏ t : ZMod n, sliceK sh w s Y (p.1 t) t (p.2 t, p.2 (t + 1)) ∂((Measure.pi fun _ : ZMod n => rungHaar N S).prod (Measure.pi fun _ : ZMod n => linkHaar N S)) := by
  rw [← (measurePreserving_cutLinks (N := N) (n := n) (S := S)).integral_comp' (f := cut N n S)]
  unfold gasT
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  show ∏ p ∈ Y, (w (s p * hol4 (timeSh n sh) U p) - 1) = _
  have h1 : ∏ p ∈ Y, (w (s p * hol4 (timeSh n sh) U p) - 1) = ∏ p, if p ∈ Y then w (s p * hol4 (timeSh n sh) U p) - 1 else 1 := by rw [prod_ite_mem, univ_inter]
  rw [h1, prod_slices]
  refine prod_congr rfl fun t _ => ?_
  show _ = spaceK sh w s Y t ((cut N n S U).2 t) * linkProd (linkK sh w s Y ((cut N n S U).1 t) t) _
  congr 1
  refine prod_congr rfl fun l _ => ?_
  unfold linkK
  split_ifs
  · show _ = w (s ((t, l.1), tp l.2) * U (t, l.1) 0 * U (t + 1, l.1) l.2.succ * (U (t, sh l.2 l.1) 0)⁻¹ * (U (t, l.1) l.2.succ)⁻¹) - 1
    have h2 : hol4 (timeSh n sh) U ((t, l.1), tp l.2) = U (t, l.1) 0 * U (t + 1, l.1) l.2.succ * (U (t, sh l.2 l.1) 0)⁻¹ * (U (t, l.1) l.2.succ)⁻¹ := rfl
    rw [h2]; simp only [mul_assoc]
  · rfl

/-- What a face pays: `u` on a time face, except next to the time `0`, and `δ` otherwise. -/
def fac (u δ : ℝ) (p : (ZMod n × S) × Pair) : ℝ := if p.2.1.1 = 0 ∧ p.1.1 ≠ 0 ∧ p.1.1 + 1 ≠ 0 then u else δ

variable {w}

/-- **A set of faces pays the letter of a link for each time face**, for any signs and any set. -/
theorem gasT_le {u δ : ℝ} (hw : ∫ g, w g ∂sunHaar N = 1) (h1 : One (sunHaar N) w u) (hu : 0 ≤ u) (hδ : ∀ g, |w g - 1| ≤ δ) {m : ℕ} (s : (ZMod (m + 2) × S) × Pair → SUN N) (Y : Finset ((ZMod (m + 2) × S) × Pair)) :
    |gasT (timeSh (m + 2) sh) w s Y| ≤ ∏ p ∈ Y, fac u δ p := by
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ 1)
  have f0 : ∀ p : (ZMod (m + 2) × S) × Pair, 0 ≤ fac u δ p := fun p => by unfold fac; split_ifs <;> assumption
  let e : ZMod (m + 2) → ℝ := fun t => (∏ x : S, ∏ q : Pr3, if ((t, x), sp q) ∈ Y then δ else 1) * ∏ l : S × Fin 3, if ((t, l.1), tp l.2) ∈ Y then fac u δ ((t, l.1), tp l.2) else 1
  have hsp0 : ∀ t, 0 ≤ ∏ x : S, ∏ q : Pr3, (if ((t, x), sp q) ∈ Y then δ else 1) := fun t => prod_nonneg fun x _ => prod_nonneg fun q _ => by split_ifs; exacts [hδ0, zero_le_one]
  have htp0 : ∀ t, 0 ≤ ∏ l : S × Fin 3, (if ((t, l.1), tp l.2) ∈ Y then fac u δ ((t, l.1), tp l.2) else 1) := fun t => prod_nonneg fun l _ => by split_ifs; exacts [f0 _, zero_le_one]
  have he : ∀ t, 0 ≤ e t := fun t => mul_nonneg (hsp0 t) (htp0 t)
  have hprod : ∏ t, e t = ∏ p ∈ Y, fac u δ p := by
    have h2 : ∏ p ∈ Y, fac u δ p = ∏ p, if p ∈ Y then fac u δ p else 1 := by rw [prod_ite_mem, univ_inter]
    rw [h2, prod_slices]
    refine prod_congr rfl fun t _ => ?_
    show _ * _ = _ * _
    congr 1
  have hsp : ∀ t A, |spaceK sh w s Y t A| ≤ ∏ x : S, ∏ q : Pr3, if ((t, x), sp q) ∈ Y then δ else 1 := fun t A => by
    show |∏ x : S, ∏ q : Pr3, (if ((t, x), sp q) ∈ Y then w (s ((t, x), sp q) * sPlaq sh A x q.1.1 q.1.2) - 1 else 1)| ≤ _
    rw [abs_prod]
    refine prod_le_prod (fun _ _ => abs_nonneg _) fun x _ => ?_
    rw [abs_prod]
    refine prod_le_prod (fun _ _ => abs_nonneg _) fun q _ => ?_
    split_ifs
    · exact hδ _
    · rw [abs_one]
  have key : ∀ W : ZMod (m + 2) → Rungs N S, |∫ V, ∏ t : ZMod (m + 2), sliceK sh w s Y (W t) t (V t, V (t + 1)) ∂(Measure.pi fun _ : ZMod (m + 2) => linkHaar N S)| ≤ ∏ p ∈ Y, fac u δ p := fun W => by
    rw [← hprod]
    refine cycle_le (fun t => sliceK sh w s Y (W t) t) he (fun t ht p => ?_) fun t h2 h3 => ?_
    · show |spaceK sh w s Y t p.1 * ∏ l, linkK sh w s Y (W t) t l (p.1 l.1 l.2, p.2 l.1 l.2)| ≤ _
      rw [abs_mul]
      refine mul_le_mul (hsp t _) ?_ (abs_nonneg _) (hsp0 t)
      rw [abs_prod]
      refine prod_le_prod (fun _ _ => abs_nonneg _) fun l _ => ?_
      unfold linkK
      split_ifs
      · have h4 : fac u δ ((t, l.1), tp l.2) = δ := if_neg fun h => ht.elim h.2.1 h.2.2
        rw [h4]; exact hδ _
      · exact (abs_one (α := ℝ)).le
    · refine con_left (con_linkProd fun l => ?_) (spaceK sh w s Y t) (hsp t)
      unfold linkK
      split_ifs
      · have h4 : fac u δ ((t, l.1), tp l.2) = u := if_pos ⟨rfl, h2, h3⟩
        rw [h4]; exact con_turn hw h1 _ _
      · exact con_unit
  have hc : Continuous fun p : (ZMod (m + 2) → Rungs N S) × (ZMod (m + 2) → Links N S) => ∏ t : ZMod (m + 2), sliceK sh w s Y (p.1 t) t (p.2 t, p.2 (t + 1)) := by
    refine continuous_finsetProd _ fun t _ => ?_
    show Continuous fun p : (ZMod (m + 2) → Rungs N S) × (ZMod (m + 2) → Links N S) => spaceK sh w s Y t (p.2 t) * ∏ l, linkK sh w s Y (p.1 t) t l (p.2 t l.1 l.2, p.2 (t + 1) l.1 l.2)
    refine ((spaceK sh w s Y t).continuous.comp ((continuous_apply t).comp continuous_snd)).mul (continuous_finsetProd _ fun l _ => ?_)
    unfold linkK
    split_ifs
    · show Continuous fun p : (ZMod (m + 2) → Rungs N S) × (ZMod (m + 2) → Links N S) => w (s ((t, l.1), tp l.2) * p.1 t l.1 * p.2 (t + 1) l.1 l.2 * (p.1 t (sh l.2 l.1))⁻¹ * (p.2 t l.1 l.2)⁻¹) - 1
      exact (w.continuous.comp (by fun_prop)).sub continuous_const
    · exact continuous_const
  rw [gasT_cut, integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine (abs_integral_le_integral_abs).trans ?_
  have h5 := integral_mono_of_nonneg (μ := Measure.pi fun _ : ZMod (m + 2) => rungHaar N S) (Eventually.of_forall fun W => abs_nonneg _) (integrable_const (∏ p ∈ Y, fac u δ p)) (Eventually.of_forall key)
  simpa using h5

end slices

end RH.ColourClimb

end
