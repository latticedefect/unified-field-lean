import OAI.NumberTheory.BSD.WeakBSD

/-!
# Formal Conjectures' weak Birch and Swinnerton-Dyer over `ℚ`

Formal Conjectures (@dafc97c4), `FormalConjectures/Millennium/BSD.lean`: `WeierstrassCurve.Affine.Rat.weakBSD`, marked open there
and one of its 100 headline open problems: for every elliptic curve `E` over `ℚ`, some meromorphic continuation of its `L`-series
has order at `1` equal to the rank of `E(ℚ)`.

OpenAI's `Ports/OpenaiErh/OAI/NumberTheory/BSD/WeakBSD.lean` is that Formal Conjectures file with the proof filled in (its header:
"Copyright 2026 The Formal Conjectures Authors … This file was modified"), compiled in this tree with its whole cone (the tree's
`RH.DensityFunctional.weakBSD_rat` reads it). Here the Formal Conjectures definitions are copied word for word and the statement is
OpenAI's theorem of the same name.
-/

set_option autoImplicit false

namespace RH.FormalConjectures

namespace FC.BSD

namespace HasseWeil

variable {K : Type*} [Field K] [NumberField K]

/-- Formal Conjectures' `HasseWeil.HasMeromorphicContinuation`: `L` is meromorphic on `ℂ` and agrees with `E.LSeries` on
`Re s > 3/2`. -/
def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

end HasseWeil

open HasseWeil

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K)

/-- Formal Conjectures' `WeierstrassCurve.Affine.NumberField.WeakBSD`. -/
def WeakBSD : Prop :=
  ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

end FC.BSD

/-- **Formal Conjectures' weak BSD over `ℚ`** (`WeierstrassCurve.Affine.Rat.weakBSD`): OpenAI's theorem of that name, `_root_.WeierstrassCurve.Affine.Rat.weakBSD`, Formal Conjectures' own declaration name. -/
theorem weakBSD (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] : FC.BSD.WeakBSD E := by
  obtain ⟨L, ⟨hm, hL⟩, h⟩ := _root_.WeierstrassCurve.Affine.Rat.weakBSD E
  exact ⟨L, ⟨hm, hL⟩, h⟩

end RH.FormalConjectures

#print axioms RH.FormalConjectures.weakBSD
