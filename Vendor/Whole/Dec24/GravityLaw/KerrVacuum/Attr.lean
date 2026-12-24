import Mathlib.Tactic.Attr.Register

/-!
# The simp set of the Kerr tables

On the proof path: `kerr_tab` unfolds the tables of `KerrVacuum/Tables.lean` in the checks of the Kerr curvature.
-/

/-- Unfolds the tables of the Kerr ansatz. -/
register_simp_attr kerr_tab
