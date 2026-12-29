import Vendor.Whole.Dec29.DeuringCount.LiftLattice
import Vendor.Whole.Dec29.DeuringCount.PZCore

/-!
# Deuring's count from the injection of classes into reduced forms

Tom, 2026-12-29: "Deuring injection — Put FLT's Deuring lifts at one fixed place, closing Deuring's count".

The tree's `RH.Gross23.hurwitz12 D` is a sum over the reduced forms `(a, b, c)` of discriminant `−D` of the weights
`12, 6, 4`, which are `24/formAut(a, b, c)`. So `H(D)/2 = Σ_{f reduced} 1/formAut f`, and an injection of the
`𝔽_p`-classes of trace `t` into those forms with `formAut ≤ #Aut` bounds `Σ_{a_E = t} 1/#Aut(E)` by `H(4p − t²)/2`.

* `reducedForms D`: the reduced forms of discriminant `−D`, as the image of the index set of `hurwitz12 D`;
* **`sum_reducedForms`**: `Σ_{f ∈ reducedForms D} 24/formAut f = hurwitz12 D`;
* `mem_reducedForms`: every reduced form of discriminant `−D` (`IsReducedForm`) is in `reducedForms D`;
* **`sum_inv_formAut`**: `Σ_{f ∈ reducedForms D} 1/formAut f = H(D)/2`;
* **`sum_inv_aut_le_of_injOn`**: an injection of a set of classes into the reduced forms with `formAut ≤ #Aut` gives
  `Σ 1/#Aut ≤ H(D)/2`;
* **`deuringUpper_of_deuringInjection`**: `DeuringInjection p → DeuringUpper p` at every prime `p ≥ 5`;
* **`deuringCount_of_deuringInjection`**: `DeuringInjection p → RH.WeilES.DeuringCount p` (with `khPrime`);
* **`towerOne_of_deuringInjection`**: `DeuringInjection p` and `EichlerSelberg12 p` give `TowerOne p`.
-/

set_option autoImplicit false

noncomputable section

open Finset RH.LefschetzTau RH.WeilES

namespace RH.DeuringCount

/-! ## The reduced forms of `hurwitz12` -/

/-- The index set of `hurwitz12 D`: pairs `(a, j)`, `1 ≤ a ≤ √D`, `j < 2a` (`b = j − a + 1`). -/
def idxH (D : ℕ) : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 (Nat.sqrt D)).sigma fun a => Finset.range (2 * a)

/-- The middle coefficient `b = j − a + 1` at `(a, j)`. -/
def bAt (x : Σ _ : ℕ, ℕ) : ℤ := (x.2 : ℤ) - x.1 + 1

/-- The form `(a, b, (b² + D)/4a)` at `(a, j)`. -/
def formAt (D : ℕ) (x : Σ _ : ℕ, ℕ) : ℤ × ℤ × ℤ := (x.1, bAt x, (bAt x ^ 2 + D) / (4 * x.1))

/-- The condition of `hurwitz12` at `(a, j)`: `4a ∣ b² + D`, `a ≤ c`, and `b ≥ 0` when `a = c`. -/
def condAt (D : ℕ) (x : Σ _ : ℕ, ℕ) : Prop :=
  (4 * (x.1 : ℤ)) ∣ bAt x ^ 2 + D ∧ (x.1 : ℤ) ≤ (bAt x ^ 2 + D) / (4 * x.1) ∧
    ((x.1 : ℤ) = (bAt x ^ 2 + D) / (4 * x.1) → 0 ≤ bAt x)

instance (D : ℕ) : DecidablePred (condAt D) := fun x => by unfold condAt; infer_instance

/-- The reduced forms of discriminant `−D`. -/
def reducedForms (D : ℕ) : Finset (ℤ × ℤ × ℤ) := ((idxH D).filter (condAt D)).image (formAt D)

theorem formAut_formAt (D : ℕ) (x : Σ _ : ℕ, ℕ) :
    formAut (formAt D x) = if bAt x = 0 ∧ (x.1 : ℤ) = (bAt x ^ 2 + D) / (4 * x.1) then 4
      else if bAt x = x.1 ∧ (x.1 : ℤ) = (bAt x ^ 2 + D) / (4 * x.1) then 6 else 2 := rfl

theorem hurTerm_eq (D : ℕ) (x : Σ _ : ℕ, ℕ) :
    hurTerm D x.1 (bAt x) = if condAt D x then 24 / formAut (formAt D x) else 0 := by
  by_cases h : condAt D x
  · rw [if_pos h, formAut_formAt]
    have h' := h
    unfold condAt at h'
    unfold hurTerm
    rw [if_pos h']
    split_ifs <;> rfl
  · rw [if_neg h]
    unfold hurTerm
    rw [if_neg (by unfold condAt at h; exact h)]

/-- `hurwitz12 D` as a sum of `24/formAut` over the index set. -/
theorem hurwitz12_eq_sum_formAut (D : ℕ) :
    RH.Gross23.hurwitz12 D = ∑ x ∈ idxH D, if condAt D x then 24 / formAut (formAt D x) else 0 := by
  rw [hurwitz12_eq_sum, idxH, Finset.sum_sigma]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => hurTerm_eq D ⟨a, j⟩

theorem formAt_injOn (D : ℕ) : Set.InjOn (formAt D) ((idxH D).filter (condAt D) : Set (Σ _ : ℕ, ℕ)) := by
  rintro ⟨a, j⟩ - ⟨a', j'⟩ - h
  simp only [formAt, bAt, Prod.mk.injEq] at h
  obtain ⟨h1, h2, -⟩ := h
  have ha : a = a' := by exact_mod_cast h1
  subst ha
  have hj : j = j' := by omega
  subst hj
  rfl

/-- **`Σ_{f reduced} 24/formAut f = hurwitz12 D`.** -/
theorem sum_reducedForms (D : ℕ) : ∑ f ∈ reducedForms D, 24 / formAut f = RH.Gross23.hurwitz12 D := by
  rw [reducedForms, Finset.sum_image (formAt_injOn D), hurwitz12_eq_sum_formAut, Finset.sum_filter]

theorem formAut_dvd (f : ℤ × ℤ × ℤ) : formAut f ∣ 24 := by
  unfold formAut; split_ifs <;> norm_num

theorem formAut_pos (f : ℤ × ℤ × ℤ) : 0 < formAut f := by
  unfold formAut; split_ifs <;> norm_num

/-- **`Σ_{f reduced} 1/formAut f = H(D)/2`.** -/
theorem sum_inv_formAut (D : ℕ) : ∑ f ∈ reducedForms D, (1 : ℚ) / formAut f = hurwitzH D / 2 := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (sum_reducedForms D)
  push_cast at h
  have e : ∀ f : ℤ × ℤ × ℤ, (((24 / formAut f : ℕ)) : ℚ) = 24 * ((1 : ℚ) / formAut f) := fun f => by
    rw [Nat.cast_div (formAut_dvd f) (by exact_mod_cast (formAut_pos f).ne')]
    push_cast; ring
  simp only [e, ← Finset.mul_sum] at h
  unfold hurwitzH
  rw [← h]
  ring

/-- **Every reduced form of discriminant `−D` is in `reducedForms D`.** -/
theorem mem_reducedForms {D : ℕ} {f : ℤ × ℤ × ℤ} (hf : IsReducedForm (D : ℤ) f) : f ∈ reducedForms D := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨ha, hb1, hb2, hac, hab, hdisc⟩ := hf
  simp only at ha hb1 hb2 hac hab hdisc
  have ha' : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg (by omega)
  have hq : b ^ 2 + (D : ℤ) = 4 * a * c := by linarith
  have h4 : (4 : ℤ) * a ≠ 0 := by omega
  have hc : (b ^ 2 + (D : ℤ)) / (4 * a) = c := by rw [hq, Int.mul_ediv_cancel_left _ h4]
  refine Finset.mem_image.2 ⟨⟨a.toNat, (b + a - 1).toNat⟩, Finset.mem_filter.2 ⟨?_, ?_⟩, ?_⟩
  · simp only [idxH, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range]
    refine ⟨⟨by omega, ?_⟩, by omega⟩
    rw [Nat.le_sqrt]
    have : ((a.toNat * a.toNat : ℕ) : ℤ) ≤ D := by
      push_cast; rw [ha']; nlinarith
    exact_mod_cast this
  · have hbAt : bAt ⟨a.toNat, (b + a - 1).toNat⟩ = b := by
      simp only [bAt]; rw [ha', Int.toNat_of_nonneg (by omega)]; ring
    simp only [condAt, hbAt, ha', hc]
    exact ⟨⟨c, hq⟩, hac, hab⟩
  · have hbAt : bAt ⟨a.toNat, (b + a - 1).toNat⟩ = b := by
      simp only [bAt]; rw [ha', Int.toNat_of_nonneg (by omega)]; ring
    simp only [formAt, hbAt, ha', hc]

/-! ## The bound from an injection -/

section Bound

variable (p : ℕ) [hp : Fact p.Prime]

/-- **An injection into the reduced forms with `formAut ≤ #Aut` bounds `Σ 1/#Aut` by `H/2`.** -/
theorem sum_inv_aut_le_of_injOn (t : ℤ) (ht : t ∈ hasseRange p) (ι : Cls p → ℤ × ℤ × ℤ)
    (hinj : Set.InjOn ι {ω | traceCls p ω = t})
    (hred : ∀ ω, traceCls p ω = t → IsReducedForm (4 * p - t ^ 2) (ι ω) ∧ formAut (ι ω) ≤ Nat.card (Aut p ω.out)) :
    ∑ ω ∈ univ.filter (fun ω : Cls p => traceCls p ω = t), (1 : ℚ) / Nat.card (Aut p ω.out) ≤
      hurwitzH (4 * p - t ^ 2).toNat / 2 := by
  classical
  set S := univ.filter (fun ω : Cls p => traceCls p ω = t)
  set D := (4 * (p : ℤ) - t ^ 2).toNat
  have hD : ((D : ℕ) : ℤ) = 4 * p - t ^ 2 := by
    have := (mem_hasseRange p t).1 ht
    exact Int.toNat_of_nonneg (by omega)
  have hS : ∀ ω ∈ S, traceCls p ω = t := fun ω hω => (Finset.mem_filter.1 hω).2
  have step1 : ∑ ω ∈ S, (1 : ℚ) / Nat.card (Aut p ω.out) ≤ ∑ ω ∈ S, (1 : ℚ) / formAut (ι ω) := by
    refine Finset.sum_le_sum fun ω hω => ?_
    have hle := (hred ω (hS ω hω)).2
    have hpos : (0 : ℚ) < formAut (ι ω) := by exact_mod_cast formAut_pos _
    exact one_div_le_one_div_of_le hpos (by exact_mod_cast hle)
  have step2 : ∑ ω ∈ S, (1 : ℚ) / formAut (ι ω) = ∑ f ∈ S.image ι, (1 : ℚ) / formAut f := by
    rw [Finset.sum_image]
    intro x hx y hy hxy
    exact hinj (hS x hx) (hS y hy) hxy
  have step3 : ∑ f ∈ S.image ι, (1 : ℚ) / formAut f ≤ ∑ f ∈ reducedForms D, (1 : ℚ) / formAut f := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun f _ _ => by positivity
    intro f hf
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hf
    have h := (hred ω (hS ω hω)).1
    rw [← hD] at h
    exact mem_reducedForms h
  rw [← sum_inv_formAut]
  linarith

/-- **`DeuringInjection p` gives Deuring's upper bound**, at every prime `p ≥ 5`. -/
theorem deuringUpper_of_deuringInjection (h5 : 5 ≤ p) (hI : DeuringInjection p) : DeuringUpper p := by
  intro t ht
  obtain ⟨ι, hinj, hred⟩ := hI t ht
  have h := sum_inv_aut_le_of_injOn p t ht ι hinj hred
  have hc := card_modelsWithTrace_eq_classes p h5 t
  have hp1 : (0 : ℚ) ≤ (p : ℚ) - 1 := by
    have : (1 : ℚ) ≤ p := by exact_mod_cast hp.out.one_lt.le
    linarith
  have hm := mul_le_mul_of_nonneg_left h hp1
  rw [hc]
  linarith

/-- **`DeuringInjection p` gives Deuring's count** `RH.WeilES.DeuringCount p`, at every prime `p ≥ 5`. -/
theorem deuringCount_of_deuringInjection (h5 : 5 ≤ p) (hI : DeuringInjection p) : DeuringCount p :=
  (deuringCount_iff_deuringUpper p h5).2 (deuringUpper_of_deuringInjection p h5 hI)

/-- **The first floor from the injection and Eichler–Selberg**: `DeuringInjection p` is the first input of
`towerOne_of_deuring_eichlerSelberg`. -/
theorem towerOne_of_deuringInjection (h5 : 5 ≤ p) (hI : DeuringInjection p) (hE : EichlerSelberg12 p) :
    TowerOne p :=
  towerOne_of_deuring_eichlerSelberg p h5 (deuringCount_of_deuringInjection p h5 hI) hE

end Bound

end RH.DeuringCount
