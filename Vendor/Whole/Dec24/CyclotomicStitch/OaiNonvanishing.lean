import OAI.NumberTheory.ExtendedRiemannHypothesis.Main
import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.Orders
import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory
import OAI.NumberTheory.ExtendedRiemannHypothesis.Zeta.Trivial
import OAI.NumberTheory.Transcendence.Arith.Thesis.LTheory
import OAI.NumberTheory.Transcendence.Arith.Artin.AnalyticContinuation

/-!
# OpenAI's `HeckeNonvanishing` and `ArtinNonvanishing` as theorems

`HeckeNonvanishing`: no zero or pole off the line in the open strip for the `L`-functions of `CFT.Hecke K`, with any
finite set of omitted places, for every number field `K ⊆ ℂ`. `ArtinNonvanishing`: the same for `Artin qbar (GK K)`.
Both follow from `OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine` through
`heckeNonvanishing_of_trivial` and `artinNonvanishing_of_hecke`.
-/

set_option autoImplicit false

namespace RH.CyclotomicStitch.Nonvanishing

open OAI.NumberTheory.ExtendedRiemannHypothesis

/-- **OpenAI's `HeckeNonvanishing`.** For every number field `K ⊆ ℂ`, every finite-order Hecke character `χ` of their
`CFT.Hecke K`, every finite set `S` of omitted places and every `s` with `0 < Re s < 1`, `Re s ≠ ½`: `χ.L S s ≠ 0`. On
the proof path: OpenAI's zero-freeness for their own Hecke `L`-functions, the form in which their Transcendence
library's `L`-functions meet any other construction. -/
theorem heckeNonvanishing : HeckeNonvanishing := by
  let := classFieldTheory
  let := OAI.NumberTheory.Transcendence.Arith.Thesis.assemblyStepLTheory.{0}
  let := OAI.NumberTheory.Transcendence.Artin.Euler.theory
  refine heckeNonvanishing_of_trivial ?_
  intro F inst s hlo hhi hoff
  have hs : s ≠ 1 := by
    rintro rfl
    exact lt_irrefl _ hhi
  obtain ⟨g, hg₁, hg₂, hg₃, hline⟩ := OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine F
  have hg : IsContinuation F g := ⟨hg₁, hg₂, hg₃⟩
  rw [← hg.meromorphicZeta_eq_L, Ne, meromorphicZeta_zero_iff hs]
  exact fun hz => hoff (hline s hlo hhi hz)

/-- **OpenAI's `ArtinNonvanishing`.** For every number field `K ⊆ ℂ`, every Artin representation `ρ` of their
`Artin qbar (GK K)`, every finite set `S` of omitted places and every `s` with `0 < Re s < 1`, `Re s ≠ ½`:
`ρ.complexL S s ≠ 0`. From `heckeNonvanishing` by their Brauer induction (`artinNonvanishing_of_hecke`). -/
theorem artinNonvanishing : ArtinNonvanishing := by
  let := classFieldTheory
  let := OAI.NumberTheory.Transcendence.Arith.Thesis.assemblyStepLTheory.{0}
  let := OAI.NumberTheory.Transcendence.Artin.Euler.theory
  exact artinNonvanishing_of_hecke heckeNonvanishing

end RH.CyclotomicStitch.Nonvanishing
