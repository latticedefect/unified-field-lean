module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# PORT: names that openai/math's pin (Mathlib d13f23b7) has and this repository's (0df444a) lacks, for files inside the
module system

`OAI.PortShim2` states the same names for plain files; a `module` file cannot import it. Kept apart from `OAI.PortShim` so
the modules already built on that shim stay fresh (the strong-BSD port, 2026-12-29).
-/

@[expose] public section

-- PORT: their `Measurable.of_eval` (Mathlib d13f23b7, `MeasureTheory/MeasurableSpace/Constructions.lean:596`, the
-- 2026-08-20 rename of `measurable_pi_lambda`); ours is `measurable_pi_lambda` with `f` explicit.
@[fun_prop]
theorem Measurable.of_eval {δ α : Type*} {X : δ → Type*} [MeasurableSpace α] [∀ a, MeasurableSpace (X a)]
    {f : α → ∀ a, X a} (hf : ∀ a, Measurable fun c => f c a) : Measurable f :=
  measurable_pi_lambda f hf
