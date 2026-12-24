import Vendor.Whole.Dec18.SethWilsonNotes.Seth.Statements
import Vendor.Whole.Dec23.TransferOperator.SliceKernel

/-!
Site reflection positivity of the finite Wilson measure on `(ℤ / 2M)^4`, for every real `β`.

-- PORT: Seth Wilson's module `YMCentre.Reflection.Positivity` is not on disk. This file proves again the
declarations of it that `R36WilsonBlocks.WTProducts` uses, with the statements its uses fix; the proofs here are new.
The action is `H + H ∘ θ`, where the half action `H` reads only links at nonnegative times.
-/

open MeasureTheory StatementsV3
open RH.TransferOperator (plaq plaq_inv plaq_conj)

noncomputable section
namespace YMCentre.Reflection

instance instNeZeroTwoMul (M : ℕ) [NeZero M] : NeZero (2 * M) := ⟨by have := NeZero.ne M; omega⟩

/-! ## The reflection `x₀ ↦ -x₀` -/

/-- The site reflected in the hyperplane `x₀ = 0`. -/
def siteReflectSite {L : ℕ} (x : LatticeSite L) : LatticeSite L := Function.update x 0 (-x 0)

theorem siteReflectSite_zero {L : ℕ} (x : LatticeSite L) : siteReflectSite x 0 = -x 0 := by
  simp [siteReflectSite]

theorem siteReflectSite_of_ne {L : ℕ} (x : LatticeSite L) {μ : Fin 4} (h : μ ≠ 0) :
    siteReflectSite x μ = x μ := by simp [siteReflectSite, h]

theorem siteReflectSite_involutive {L : ℕ} : Function.Involutive (siteReflectSite (L := L)) := by
  intro x; funext μ
  by_cases h : μ = 0
  · subst h; simp [siteReflectSite_zero]
  · simp [siteReflectSite_of_ne _ h]

theorem siteReflectSite_latticeShift_of_ne {L : ℕ} (x : LatticeSite L) {ν : Fin 4} (h : ν ≠ 0) :
    siteReflectSite (latticeShift x ν) = latticeShift (siteReflectSite x) ν := by
  funext μ
  by_cases hμ : μ = 0
  · subst hμ; simp [siteReflectSite_zero, latticeShift, Pi.single_eq_of_ne h.symm]
  · simp [siteReflectSite_of_ne _ hμ, latticeShift]

/-- Reflecting the far end of a temporal link gives the near end of the reflected link. -/
theorem latticeShift_siteReflectSite_zero {L : ℕ} (x : LatticeSite L) :
    latticeShift (siteReflectSite (latticeShift x 0)) 0 = siteReflectSite x := by
  funext μ
  by_cases hμ : μ = 0
  · subst hμ; simp [siteReflectSite_zero, latticeShift]
  · simp [siteReflectSite_of_ne _ hμ, latticeShift, Pi.single_eq_of_ne hμ]

/-- The reflected configuration; a temporal link is reversed. -/
def siteReflectConfig {N L : ℕ} (U : LatticeConfig N L) : LatticeConfig N L := fun x μ =>
  if μ = 0 then (U (siteReflectSite (latticeShift x 0)) 0)⁻¹ else U (siteReflectSite x) μ

theorem siteReflectConfig_zero {N L : ℕ} (U : LatticeConfig N L) (x : LatticeSite L) :
    siteReflectConfig U x 0 = (U (siteReflectSite (latticeShift x 0)) 0)⁻¹ := if_pos rfl

theorem siteReflectConfig_of_ne {N L : ℕ} (U : LatticeConfig N L) (x : LatticeSite L) {μ : Fin 4}
    (h : μ ≠ 0) : siteReflectConfig U x μ = U (siteReflectSite x) μ := if_neg h

/-- The site read by the reflected configuration on a link of direction `μ` at `x`. -/
def base {L : ℕ} (μ : Fin 4) (x : LatticeSite L) : LatticeSite L :=
  if μ = 0 then siteReflectSite (latticeShift x 0) else siteReflectSite x

theorem base_involutive {L : ℕ} (μ : Fin 4) : Function.Involutive (base (L := L) μ) := by
  intro x
  by_cases h : μ = 0
  · simp only [base, if_pos h, latticeShift_siteReflectSite_zero, siteReflectSite_involutive x]
  · simp only [base, if_neg h, siteReflectSite_involutive x]

theorem siteReflectConfig_involutive {N L : ℕ} :
    Function.Involutive (siteReflectConfig (N := N) (L := L)) := by
  intro U; funext x μ
  have hb := base_involutive μ x
  by_cases h : μ = 0
  · subst h
    simp only [base, if_true] at hb
    rw [siteReflectConfig_zero, siteReflectConfig_zero, hb, inv_inv]
  · simp only [base, if_neg h] at hb
    rw [siteReflectConfig_of_ne _ _ h, siteReflectConfig_of_ne _ _ h, hb]

theorem continuous_siteReflectConfig (N L : ℕ) : Continuous (siteReflectConfig (N := N) (L := L)) := by
  refine continuous_pi fun x => continuous_pi fun μ => ?_
  unfold siteReflectConfig
  by_cases h : μ = 0
  · simp only [if_pos h]
    exact continuous_inv.comp ((continuous_apply 0).comp (continuous_apply _))
  · simp only [if_neg h]
    exact (continuous_apply μ).comp (continuous_apply _)

/-! ## Haar measure on the flat list of links -/

abbrev Links (L : ℕ) : Type := LatticeSite L × Fin 4

/-- Product Haar measure on configurations read as functions of the link. -/
def flatHaar (N L : ℕ) [NeZero L] : Measure (Links L → SUN N) := Measure.pi fun _ => sunHaar N

instance (N L : ℕ) [NeZero L] : IsProbabilityMeasure (flatHaar N L) := by
  unfold flatHaar; infer_instance

theorem measurePreserving_uncurry (N L : ℕ) [NeZero L] :
    MeasurePreserving (MeasurableEquiv.curry (LatticeSite L) (Fin 4) (SUN N)).symm
      (latticeHaar N L) (flatHaar N L) := by
  refine ⟨MeasurableEquiv.measurable _, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (MeasurableEquiv.measurable _) (MeasurableSet.univ_pi hs)]
  have hp : (MeasurableEquiv.curry (LatticeSite L) (Fin 4) (SUN N)).symm ⁻¹' Set.univ.pi s =
      Set.univ.pi fun x => Set.univ.pi fun μ => s (x, μ) := by
    ext U
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h x μ => h (x, μ), fun h l => h l.1 l.2⟩
  rw [hp, latticeHaar, Measure.pi_pi]
  simp only [Measure.pi_pi]
  exact (Fintype.prod_prod_type fun l : Links L => sunHaar N (s l)).symm

theorem measurePreserving_curry (N L : ℕ) [NeZero L] :
    MeasurePreserving (MeasurableEquiv.curry (LatticeSite L) (Fin 4) (SUN N))
      (flatHaar N L) (latticeHaar N L) :=
  (measurePreserving_uncurry N L).symm (MeasurableEquiv.curry (LatticeSite L) (Fin 4) (SUN N)).symm

/-- The reflected link. -/
def siteReflectLink {L : ℕ} (l : Links L) : Links L := (base l.2 l.1, l.2)

theorem siteReflectLink_involutive {L : ℕ} : Function.Involutive (siteReflectLink (L := L)) :=
  fun l => Prod.ext (base_involutive l.2 l.1) rfl

theorem measurePreserving_siteReflectConfig (N L : ℕ) [NeZero L] :
    MeasurePreserving (siteReflectConfig (N := N)) (latticeHaar N L) (latticeHaar N L) := by
  let ρ : Links L ≃ Links L := siteReflectLink_involutive.toPerm
  have h1 : MeasurePreserving (fun V : Links L → SUN N => fun l => V (ρ l)) (flatHaar N L) (flatHaar N L) :=
    (measurePreserving_piCongrLeft (fun _ : Links L => sunHaar N) ρ).symm _
  have h2 : MeasurePreserving
      (fun V : Links L → SUN N => fun l => (if l.2 = 0 then (·)⁻¹ else id : SUN N → SUN N) (V l))
      (flatHaar N L) (flatHaar N L) := by
    refine measurePreserving_pi _ _ fun l => ?_
    by_cases h : l.2 = 0
    · simp only [if_pos h]; exact Measure.measurePreserving_inv (sunHaar N)
    · simp only [if_neg h]; exact MeasurePreserving.id _
  have h3 := (measurePreserving_curry N L).comp (h2.comp (h1.comp (measurePreserving_uncurry N L)))
  convert h3 using 1
  funext U x μ
  by_cases h : μ = 0
  · subst h
    change _ = (if (0 : Fin 4) = 0 then (·)⁻¹ else id : SUN N → SUN N) (U (base 0 x) 0)
    rw [if_pos rfl, siteReflectConfig_zero]; rfl
  · change _ = (if μ = 0 then (·)⁻¹ else id : SUN N → SUN N) (U (base μ x) μ)
    rw [if_neg h, siteReflectConfig_of_ne _ _ h, base, if_neg h]; rfl

/-- Read `B` on the links chosen by `s` and `R` on the others. -/
def mix {N L : ℕ} (s : Links L → Bool) (p : LatticeConfig N L × LatticeConfig N L) : LatticeConfig N L :=
  fun x μ => if s (x, μ) then p.1 x μ else p.2 x μ

theorem continuous_mix {N L : ℕ} (s : Links L → Bool) : Continuous (mix (N := N) s) := by
  refine continuous_pi fun x => continuous_pi fun μ => ?_
  unfold mix
  by_cases h : s (x, μ)
  · simp only [if_pos h]
    exact (continuous_apply μ).comp ((continuous_apply x).comp continuous_fst)
  · simp only [if_neg h]
    exact (continuous_apply μ).comp ((continuous_apply x).comp continuous_snd)

theorem measurePreserving_mix (N L : ℕ) [NeZero L] (s : Links L → Bool) :
    MeasurePreserving (mix (N := N) s) ((latticeHaar N L).prod (latticeHaar N L)) (latticeHaar N L) := by
  have h1 := (measurePreserving_uncurry N L).prod (measurePreserving_uncurry N L)
  have h2 := (measurePreserving_arrowProdEquivProdArrow (SUN N) (SUN N) (Links L)
    (fun _ => sunHaar N) (fun _ => sunHaar N)).symm
  have h3 : MeasurePreserving
      (fun V : Links L → SUN N × SUN N => fun l => (if s l then Prod.fst else Prod.snd : SUN N × SUN N → SUN N) (V l))
      (Measure.pi fun _ => (sunHaar N).prod (sunHaar N)) (flatHaar N L) := by
    refine measurePreserving_pi _ _ fun l => ?_
    by_cases h : s l
    · simp only [if_pos h]; exact measurePreserving_fst
    · simp only [if_neg h]; exact measurePreserving_snd
  have h4 := (measurePreserving_curry N L).comp (h3.comp (h2.comp h1))
  convert h4 using 1
  funext p x μ
  change _ = (if s (x, μ) then Prod.fst else Prod.snd : SUN N × SUN N → SUN N) (p.1 x μ, p.2 x μ)
  by_cases h : s (x, μ)
  · simp only [mix, if_pos h]
  · simp only [mix, if_neg h]

/-! ## The two halves -/

/-- Links that touch the open negative half: temporal links based at a time `≥ M`, spatial links at a time `> M`. -/
def isNegLink {M : ℕ} (l : LatticeSite (2 * M) × Fin 4) : Bool :=
  if l.2 = 0 then decide (M ≤ (l.1 0).val) else decide (M < (l.1 0).val)

/-- Spatial links in the two fixed hyperplanes `x₀ = 0` and `x₀ = M`. -/
def isBdryLink {M : ℕ} (l : LatticeSite (2 * M) × Fin 4) : Bool :=
  decide (l.2 ≠ 0 ∧ ((l.1 0).val = 0 ∨ (l.1 0).val = M))

/-- The observable reads no link of the negative half. -/
def SupportedOnPosHalf {N M : ℕ} (F : LatticeConfig N (2 * M) → ℝ) : Prop :=
  ∀ U U' : LatticeConfig N (2 * M),
    (∀ (x : LatticeSite (2 * M)) (μ : Fin 4), isNegLink (x, μ) = false → U x μ = U' x μ) → F U = F U'

section Times
variable {M : ℕ} [NeZero M]

theorem val_neg_time (a : ZMod (2 * M)) : (-a).val = if a.val = 0 then 0 else 2 * M - a.val := by
  rw [ZMod.neg_val]; simp only [ZMod.val_eq_zero]

omit [NeZero M] in
theorem val_one_time : (1 : ZMod (2 * M)).val = 1 := ZMod.val_one'' (by omega)

theorem val_succ_time (a : ZMod (2 * M)) :
    (a + 1).val = if a.val + 1 = 2 * M then 0 else a.val + 1 := by
  have ha := ZMod.val_lt a
  rw [ZMod.val_add, val_one_time]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem val_base_zero (x : LatticeSite (2 * M)) : (base 0 x 0).val = 2 * M - 1 - (x 0).val := by
  have ha := ZMod.val_lt (x 0)
  have h : base 0 x 0 = -(x 0 + 1) := by simp [base, siteReflectSite_zero, latticeShift]
  rw [h, val_neg_time, val_succ_time]
  by_cases h1 : (x 0).val + 1 = 2 * M
  · rw [if_pos h1, if_pos rfl]; omega
  · rw [if_neg h1, if_neg (Nat.succ_ne_zero _)]; omega

theorem val_base_of_ne {μ : Fin 4} (h : μ ≠ 0) (x : LatticeSite (2 * M)) :
    (base μ x 0).val = if (x 0).val = 0 then 0 else 2 * M - (x 0).val := by
  rw [base, if_neg h, siteReflectSite_zero, val_neg_time]

/-- A nonnegative link is fixed by the reflection or is the reflection of a negative link. -/
theorem base_of_nonneg (x : LatticeSite (2 * M)) (μ : Fin 4) (h : isNegLink (x, μ) = false) :
    (isBdryLink (x, μ) = true ∧ μ ≠ 0 ∧ siteReflectSite x = x) ∨
      (isBdryLink (x, μ) = false ∧ isBdryLink (base μ x, μ) = false ∧ isNegLink (base μ x, μ) = true) := by
  have hx := ZMod.val_lt (x 0)
  have hM := NeZero.pos M
  by_cases hμ : μ = 0
  · subst hμ
    right
    simp only [isNegLink, if_true, decide_eq_false_iff_not] at h
    refine ⟨by simp [isBdryLink], by simp [isBdryLink], ?_⟩
    simp only [isNegLink, if_true, decide_eq_true_eq, val_base_zero]
    omega
  · simp only [isNegLink, if_neg hμ, decide_eq_false_iff_not] at h
    by_cases hb : (x 0).val = 0 ∨ (x 0).val = M
    · left
      refine ⟨decide_eq_true ⟨hμ, hb⟩, hμ, ?_⟩
      funext ν
      by_cases hν : ν = 0
      · subst hν
        rw [siteReflectSite_zero]
        apply ZMod.val_injective
        rw [val_neg_time]
        split_ifs <;> omega
      · exact siteReflectSite_of_ne x hν
    · right
      have hv := val_base_of_ne hμ x
      rw [if_neg (by omega)] at hv
      refine ⟨decide_eq_false fun hc => hb hc.2, ?_, ?_⟩
      · simp only [isBdryLink, decide_eq_false_iff_not, hv]
        omega
      · simp only [isNegLink, if_neg hμ, decide_eq_true_eq, hv]
        omega

end Times

/-! ## The half action -/

/-- Share of a plaquette with first direction `μ` at time `v` that belongs to the nonnegative half. -/
def share (M : ℕ) (μ : Fin 4) (v : ℕ) : ℝ :=
  if μ = 0 then (if v < M then 1 else 0)
  else if v = 0 ∨ v = M then 1 / 2 else if v < M then 1 else 0

theorem share_add {M : ℕ} [NeZero M] (μ : Fin 4) (x : LatticeSite (2 * M)) :
    share M μ (x 0).val + share M μ (base μ x 0).val = 1 := by
  have hx := ZMod.val_lt (x 0)
  have hM := NeZero.pos M
  by_cases hμ : μ = 0
  · subst hμ
    rw [val_base_zero]
    simp only [share, if_true]
    split_ifs <;> first | omega | norm_num
  · rw [val_base_of_ne hμ]
    simp only [share, if_neg hμ]
    split_ifs <;> first | omega | norm_num

/-- The part of the action carried by the nonnegative half. -/
def actionHalf (N M : ℕ) [NeZero M] (β : ℝ) (U : LatticeConfig N (2 * M)) : ℝ :=
  β * ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), ∑ x : LatticeSite (2 * M),
    share M μ (x 0).val * plaq N (plaquetteHolonomy U x μ ν)

theorem plaq_siteReflect {N L : ℕ} (U : LatticeConfig N L) (x : LatticeSite L) {μ ν : Fin 4} (h : μ < ν) :
    plaq N (plaquetteHolonomy (siteReflectConfig U) x μ ν) = plaq N (plaquetteHolonomy U (base μ x) μ ν) := by
  have hν : ν ≠ 0 := by rintro rfl; exact absurd h (Fin.not_lt_zero μ)
  by_cases hμ : μ = 0
  · subst hμ
    have h1 := latticeShift_siteReflectSite_zero x
    have h2 : siteReflectSite (latticeShift (latticeShift x ν) 0) =
        latticeShift (siteReflectSite (latticeShift x 0)) ν := by
      rw [← siteReflectSite_latticeShift_of_ne _ hν]
      congr 1
      exact add_right_comm _ _ _
    simp only [plaquetteHolonomy, siteReflectConfig_zero, siteReflectConfig_of_ne _ _ hν, base, if_true, h1, h2]
    set a := U (siteReflectSite (latticeShift x 0)) 0
    set b := U (siteReflectSite (latticeShift x 0)) ν
    set c := U (latticeShift (siteReflectSite (latticeShift x 0)) ν) 0
    set d := U (siteReflectSite x) ν
    rw [← plaq_inv N (a⁻¹ * b * c⁻¹⁻¹ * d⁻¹), ← plaq_conj N a (a⁻¹ * b * c⁻¹⁻¹ * d⁻¹)⁻¹]
    congr 1
    group
  · simp only [plaquetteHolonomy, siteReflectConfig_of_ne _ _ hμ, siteReflectConfig_of_ne _ _ hν, base, if_neg hμ,
      siteReflectSite_latticeShift_of_ne _ hμ, siteReflectSite_latticeShift_of_ne _ hν]

theorem wilsonAction_eq_half (N M : ℕ) [NeZero M] (β : ℝ) (U : LatticeConfig N (2 * M)) :
    wilsonAction N (2 * M) β U = actionHalf N M β U + actionHalf N M β (siteReflectConfig U) := by
  have hs : ∑ x : LatticeSite (2 * M), localWilsonDensity N (2 * M) U x =
      ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), ∑ x : LatticeSite (2 * M),
        plaq N (plaquetteHolonomy U x μ ν) := by
    change ∑ x : LatticeSite (2 * M), ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν),
      plaq N (plaquetteHolonomy U x μ ν) = _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_comm
  unfold wilsonAction actionHalf
  rw [hs, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν hν => ?_
  have hlt := (Finset.mem_filter.mp hν).2
  have hr : ∑ x : LatticeSite (2 * M),
        share M μ (x 0).val * plaq N (plaquetteHolonomy (siteReflectConfig U) x μ ν) =
      ∑ x : LatticeSite (2 * M), share M μ (base μ x 0).val * plaq N (plaquetteHolonomy U x μ ν) := by
    rw [← Equiv.sum_comp (base_involutive (L := 2 * M) μ).toPerm
      (fun x => share M μ (base μ x 0).val * plaq N (plaquetteHolonomy U x μ ν))]
    refine Finset.sum_congr rfl fun x _ => ?_
    change _ = share M μ (base μ (base μ x) 0).val * plaq N (plaquetteHolonomy U (base μ x) μ ν)
    rw [plaq_siteReflect U x hlt, base_involutive μ x]
  rw [hr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← add_mul, share_add, one_mul]

theorem actionHalf_supported (N M : ℕ) [NeZero M] (β : ℝ) : SupportedOnPosHalf (actionHalf N M β) := by
  intro U U' he
  unfold actionHalf
  refine congrArg (β * ·) (Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν hν =>
    Finset.sum_congr rfl fun x _ => ?_)
  have hlt := (Finset.mem_filter.mp hν).2
  have hν0 : ν ≠ 0 := by rintro rfl; exact absurd hlt (Fin.not_lt_zero μ)
  have hx := ZMod.val_lt (x 0)
  have hM := NeZero.pos M
  by_cases hw : share M μ (x 0).val = 0
  · rw [hw, zero_mul, zero_mul]
  have hsame (y : LatticeSite (2 * M)) {κ : Fin 4} (hκ : κ ≠ 0) : latticeShift y κ 0 = y 0 := by
    simp [latticeShift, Pi.single_eq_of_ne hκ.symm]
  have hsp (y : LatticeSite (2 * M)) {κ : Fin 4} (hκ : κ ≠ 0) (hy : (y 0).val ≤ M) : U y κ = U' y κ := by
    apply he
    simp only [isNegLink, if_neg hκ, decide_eq_false_iff_not]
    omega
  congr 2
  unfold plaquetteHolonomy
  by_cases hμ : μ = 0
  · subst hμ
    have hv : (x 0).val < M := by
      by_contra hc
      exact hw (by simp [share, hc])
    have ht (y : LatticeSite (2 * M)) (hy : (y 0).val < M) : U y 0 = U' y 0 := by
      apply he
      simp only [isNegLink, if_true, decide_eq_false_iff_not]
      omega
    have hup : (latticeShift x 0 0).val ≤ M := by
      have : latticeShift x 0 0 = x 0 + 1 := by simp [latticeShift]
      rw [this, val_succ_time]
      split_ifs <;> omega
    rw [ht x hv, hsp _ hν0 hup, ht _ (by rw [hsame x hν0]; exact hv), hsp x hν0 hv.le]
  · have hv : (x 0).val ≤ M := by
      by_contra hc
      exact hw (by simp only [share, if_neg hμ]; split_ifs <;> first | omega | rfl)
    rw [hsp x hμ hv, hsp _ hν0 (by rw [hsame x hμ]; exact hv), hsp _ hμ (by rw [hsame x hν0]; exact hv),
      hsp x hν0 hv]

theorem continuous_actionHalf (N M : ℕ) [NeZero M] (β : ℝ) : Continuous (actionHalf N M β) := by
  unfold actionHalf
  refine continuous_const.mul (continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ =>
    continuous_finsetSum _ fun x _ => continuous_const.mul ?_)
  exact (RH.TransferOperator.continuous_plaq N).comp (plaquetteHolonomy_continuous x μ ν)

/-! ## Factorization over the fixed hyperplanes -/

/-- Average over every link outside the fixed hyperplanes. -/
def halfSpaceIntegral {N M : ℕ} [NeZero M] (F : LatticeConfig N (2 * M) → ℝ) (B : LatticeConfig N (2 * M)) : ℝ :=
  ∫ R, F (mix isBdryLink (B, R)) ∂latticeHaar N (2 * M)

theorem integral_reflect_mul {N M : ℕ} [NeZero M] {Φ Γ : LatticeConfig N (2 * M) → ℝ}
    (hΦ : Continuous Φ) (hΓ : Continuous Γ) (sΦ : SupportedOnPosHalf Φ) (sΓ : SupportedOnPosHalf Γ) :
    ∫ U, Φ (siteReflectConfig U) * Γ U ∂latticeHaar N (2 * M) =
      ∫ B, halfSpaceIntegral Φ B * halfSpaceIntegral Γ B ∂latticeHaar N (2 * M) := by
  have hc : Continuous fun U => Φ (siteReflectConfig U) * Γ U :=
    (hΦ.comp (continuous_siteReflectConfig N (2 * M))).mul hΓ
  have pull {f : LatticeConfig N (2 * M) → ℝ} (hf : Continuous f) (s : Links (2 * M) → Bool) :
      ∫ U, f U ∂latticeHaar N (2 * M) =
        ∫ p, f (mix s p) ∂(latticeHaar N (2 * M)).prod (latticeHaar N (2 * M)) := by
    have hm := measurePreserving_mix N (2 * M) s
    conv_lhs => rw [← hm.map_eq]
    exact integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable
  rw [pull hc isBdryLink, integral_prod (fun p => Φ (siteReflectConfig (mix isBdryLink p)) * Γ (mix isBdryLink p))
    ((hc.comp (continuous_mix _)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun B => ?_)
  have hcB : Continuous fun R : LatticeConfig N (2 * M) => mix isBdryLink (B, R) :=
    (continuous_mix _).comp (Continuous.prodMk_right B)
  change ∫ R, Φ (siteReflectConfig (mix isBdryLink (B, R))) * Γ (mix isBdryLink (B, R)) ∂_ = _
  rw [pull (hc.comp hcB) isNegLink]
  have hsplit (p : LatticeConfig N (2 * M) × LatticeConfig N (2 * M)) :
      Φ (siteReflectConfig (mix isBdryLink (B, mix isNegLink p))) * Γ (mix isBdryLink (B, mix isNegLink p)) =
        Φ (mix isBdryLink (B, siteReflectConfig p.1)) * Γ (mix isBdryLink (B, p.2)) := by
    congr 1
    · apply sΦ
      intro x μ hn
      rcases base_of_nonneg x μ hn with ⟨hb, hμ, hx⟩ | ⟨hb, hb', hn'⟩
      · rw [siteReflectConfig_of_ne _ _ hμ, hx]
        simp only [mix, hb, if_true]
      · by_cases hμ : μ = 0
        · subst hμ
          simp only [base, if_true] at hb' hn'
          rw [siteReflectConfig_zero]
          simp only [mix, hb, hb', hn', if_true, Bool.false_eq_true, if_false, siteReflectConfig_zero]
        · simp only [base, if_neg hμ] at hb' hn'
          rw [siteReflectConfig_of_ne _ _ hμ]
          simp only [mix, hb, hb', hn', if_true, Bool.false_eq_true, if_false, siteReflectConfig_of_ne _ _ hμ]
    · apply sΓ
      intro x μ hn
      simp only [mix, hn, Bool.false_eq_true, if_false]
  change ∫ p, Φ (siteReflectConfig (mix isBdryLink (B, mix isNegLink p))) *
    Γ (mix isBdryLink (B, mix isNegLink p)) ∂_ = _
  simp only [hsplit]
  rw [integral_prod_mul (fun V => Φ (mix isBdryLink (B, siteReflectConfig V))) (fun P => Γ (mix isBdryLink (B, P)))]
  congr 1
  have hm := measurePreserving_siteReflectConfig N (2 * M)
  unfold halfSpaceIntegral
  conv_rhs => rw [← hm.map_eq]
  exact (integral_map hm.measurable.aemeasurable (hΦ.comp hcB).aestronglyMeasurable).symm

/-- The reflected pairing against the Wilson weight is an `L²` pairing on the fixed hyperplanes. -/
theorem wilsonIntegral_siteReflect_mul_eq (N M : ℕ) [NeZero M] (β : ℝ) (F G : LatticeConfig N (2 * M) → ℝ)
    (hF : Continuous F) (hG : Continuous G) (sF : SupportedOnPosHalf F) (sG : SupportedOnPosHalf G) :
    ∫ U, F (siteReflectConfig U) * G U * Real.exp (-wilsonAction N (2 * M) β U) ∂latticeHaar N (2 * M) =
      ∫ B, halfSpaceIntegral (fun U => F U * Real.exp (-actionHalf N M β U)) B *
        halfSpaceIntegral (fun U => G U * Real.exp (-actionHalf N M β U)) B ∂latticeHaar N (2 * M) := by
  have he : Continuous fun U => Real.exp (-actionHalf N M β U) :=
    Real.continuous_exp.comp (continuous_actionHalf N M β).neg
  have hs {K : LatticeConfig N (2 * M) → ℝ} (sK : SupportedOnPosHalf K) :
      SupportedOnPosHalf fun U => K U * Real.exp (-actionHalf N M β U) := fun U U' h => by
    dsimp only
    rw [sK U U' h, actionHalf_supported N M β U U' h]
  rw [← integral_reflect_mul (Φ := fun U => F U * Real.exp (-actionHalf N M β U))
    (Γ := fun U => G U * Real.exp (-actionHalf N M β U)) (hF.mul he) (hG.mul he) (hs sF) (hs sG)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [wilsonAction_eq_half, neg_add, Real.exp_add]
  ring

theorem wilsonAction_siteReflect (N L : ℕ) [NeZero L] (β : ℝ) (U : LatticeConfig N L) :
    wilsonAction N L β (siteReflectConfig U) = wilsonAction N L β U := by
  have hs (V : LatticeConfig N L) : ∑ x : LatticeSite L, localWilsonDensity N L V x =
      ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), ∑ x : LatticeSite L,
        plaq N (plaquetteHolonomy V x μ ν) := by
    change ∑ x : LatticeSite L, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν),
      plaq N (plaquetteHolonomy V x μ ν) = _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_comm
  unfold wilsonAction
  rw [hs, hs]
  refine congrArg (β * ·) (Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν hν => ?_)
  simp only [plaq_siteReflect U _ (Finset.mem_filter.mp hν).2]
  exact Equiv.sum_comp (base_involutive (L := L) μ).toPerm (fun x => plaq N (plaquetteHolonomy U x μ ν))

/-- The reflection as a measurable equivalence. -/
def siteReflectEquiv (N L : ℕ) [NeZero L] : LatticeConfig N L ≃ᵐ LatticeConfig N L where
  toEquiv := siteReflectConfig_involutive.toPerm
  measurable_toFun := (measurePreserving_siteReflectConfig N L).measurable
  measurable_invFun := (measurePreserving_siteReflectConfig N L).measurable

/-- The reflection keeps every Wilson expectation. -/
theorem wilsonExpectation_siteReflect (N L : ℕ) [NeZero L] (β : ℝ) (F : LatticeConfig N L → ℝ) :
    wilsonExpectation N L β (fun U => F (siteReflectConfig U)) = wilsonExpectation N L β F := by
  unfold wilsonExpectation
  congr 1
  have key := (measurePreserving_siteReflectConfig N L).integral_comp' (f := siteReflectEquiv N L)
    (fun V => F V * Real.exp (-wilsonAction N L β V))
  have h (U : LatticeConfig N L) : siteReflectEquiv N L U = siteReflectConfig U := rfl
  simp only [h, wilsonAction_siteReflect] at key
  exact key

/-- Site reflection positivity for one observable of the nonnegative half. -/
theorem wilsonExpectation_siteReflection_nonneg (N M : ℕ) [NeZero M] (β : ℝ) (F : LatticeConfig N (2 * M) → ℝ)
    (hF : Continuous F) (sF : SupportedOnPosHalf F) :
    0 ≤ wilsonExpectation N (2 * M) β (fun U => F (siteReflectConfig U) * F U) := by
  unfold wilsonExpectation
  rw [wilsonIntegral_siteReflect_mul_eq N M β F F hF hF sF sF]
  exact div_nonneg (integral_nonneg fun B => mul_self_nonneg _) (wilsonPartitionFunction_pos N (2 * M) β).le

/-- Site reflection positivity as positivity of the reflected Gram form of finitely many observables. -/
theorem wilsonExpectation_siteReflection_gram_nonneg (N M : ℕ) [NeZero M] (β : ℝ) (n : ℕ) (c : Fin n → ℝ)
    (F : Fin n → LatticeConfig N (2 * M) → ℝ) (hF : ∀ a, Continuous (F a)) (sF : ∀ a, SupportedOnPosHalf (F a)) :
    0 ≤ ∑ a, ∑ b, c a * c b *
      wilsonExpectation N (2 * M) β (fun U => F a (siteReflectConfig U) * F b U) := by
  have h := wilsonExpectation_siteReflection_nonneg N M β (fun U => ∑ a, c a * F a U)
    (continuous_finsetSum _ fun a _ => continuous_const.mul (hF a))
    (fun U U' he => Finset.sum_congr rfl fun a _ => by rw [sF a U U' he])
  refine h.trans_eq ?_
  have hi (a b : Fin n) : Integrable (fun U => c a * c b *
      (F a (siteReflectConfig U) * F b U * Real.exp (-wilsonAction N (2 * M) β U))) (latticeHaar N (2 * M)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact continuous_const.mul ((((hF a).comp (continuous_siteReflectConfig N (2 * M))).mul (hF b)).mul
      (Real.continuous_exp.comp (wilsonAction_continuous N (2 * M) β).neg))
  unfold wilsonExpectation
  simp only [mul_div_assoc', ← Finset.sum_div, ← integral_const_mul]
  congr 1
  have hsum (a : Fin n) := integral_finsetSum Finset.univ (fun b _ => hi a b)
  simp only [← hsum]
  rw [← integral_finsetSum Finset.univ (fun a _ => integrable_finsetSum _ fun b _ => hi a b)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

end YMCentre.Reflection
