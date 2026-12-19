/-
Copyright (c) 2022 David Kurniadi Angdinata. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Kurniadi Angdinata
-/
module

public import Mathlib.RingTheory.DedekindDomain.SelmerGroup
public import Vendor.Whole.Dec19.MordellWeil.MathlibUnitsModPow

-- PORT: from Mathlib b9f574942dafd657c030219c419bcc08f20663b6 `RingTheory/DedekindDomain/SelmerGroup.lean`, the declarations our pin
-- 0df444a lacks (`valuationOfNeZero_eq_iff`, `toAdd_valuationOfNeZero_eq_log`, `valuationOfNeZero_surjective`, `valuationOfNeZeroMod_mk`, `valuationOfNeZeroMod_mk_eq_one_iff`, the notation `K⟮S, n⟯` (theirs is `scoped`, ours `local` to that file), `mem_selmerGroup_iff`, `mk_mem_selmerGroup_iff`; at our pin `valuationOfNeZero` and `valuationOfNeZeroMod` have other definitions, equal as maps), each block verbatim with its context lines; proof repairs are marked `-- PORT:`.
-- Written by intake/raw/plans_2026-12-19/mordell_weil/prepare_stoll.py.

@[expose] public section

local notation K "/" n => Units.ModPow K n

namespace IsDedekindDomain

noncomputable section

open WithZero

universe u v

variable {R : Type u} [CommRing R] [IsDedekindDomain R] {K : Type v} [Field K]
  [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

namespace HeightOneSpectrum

theorem valuationOfNeZero_eq_iff {x : Kˣ} {m : Multiplicative ℤ} :
    v.valuationOfNeZero x = m ↔ v.valuation K x = m := by
  rw [← WithZero.coe_inj, valuationOfNeZero_eq]

@[simp]
theorem toAdd_valuationOfNeZero_eq_log (x : Kˣ) :
    (v.valuationOfNeZero x).toAdd = log (v.valuation K x) :=
  congr(log $(v.valuationOfNeZero_eq x))

variable (K) in
theorem valuationOfNeZero_surjective : Function.Surjective (v.valuationOfNeZero (K := K)) := by
  intro m
  obtain ⟨x, hx⟩ := v.valuation_surjective K m
  exact ⟨.mk0 x fun h ↦ by simp [h] at hx, v.valuationOfNeZero_eq_iff.mpr hx⟩

@[simp]
theorem valuationOfNeZeroMod_mk (n : ℕ) (x : Kˣ) :
    v.valuationOfNeZeroMod n (x : K/n) = .ofAdd ((v.valuationOfNeZero x).toAdd : ZMod n) :=
  rfl

theorem valuationOfNeZeroMod_mk_eq_one_iff {n : ℕ} {x : Kˣ} :
    v.valuationOfNeZeroMod n (x : K/n) = 1 ↔ (n : ℤ) ∣ log (v.valuation K x) := by
  simp [ZMod.intCast_zmod_eq_zero_iff_dvd]

end HeightOneSpectrum

variable {S S' : Set <| HeightOneSpectrum R} {n : ℕ}

-- TODO: add a delaborator.
@[inherit_doc selmerGroup]
scoped notation:max K "⟮" S ", " n "⟯" => @selmerGroup _ _ _ K _ _ _ S n

theorem mem_selmerGroup_iff {x : K/n} : x ∈ K⟮S,n⟯ ↔ ∀ v ∉ S, v.valuationOfNeZeroMod n x = 1 :=
  .rfl

theorem mk_mem_selmerGroup_iff {x : Kˣ} :
    (x : K/n) ∈ K⟮S,n⟯ ↔ ∀ v ∉ S, (n : ℤ) ∣ log (v.valuation K x) :=
  mem_selmerGroup_iff.trans <| forall₂_congr fun v _ ↦ v.valuationOfNeZeroMod_mk_eq_one_iff

end

end IsDedekindDomain
