module

public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity.Core

/-!
# PORT: the `gcongr` tag openai/math's pin (Mathlib d13f23b7, `Mathlib/Tactic/GCongr.lean`) puts on `Nat.pow_le_pow_right`

At their pin `Nat.pow_le_pow_right` is a `gcongr` lemma of high priority; its side condition `0 < n` is closed by
`positivity`. At ours it is not tagged, so `gcongr` on `b ^ m ≤ b ^ n` over `ℕ` falls back to `pow_le_pow_right₀` and
leaves the side goal `1 ≤ b`. Importing this module gives the copied files the `gcongr` they were written for.
-/

@[expose] public section

-- PORT: their `attribute [gcongr high] Nat.pow_le_pow_right` (Mathlib d13f23b7, `Mathlib/Tactic/GCongr.lean`). Our core
-- states `Nat.pow_le_pow_right` with `n > 0`, which `positivity` does not take, so the tag goes on this restatement.
@[gcongr high]
theorem OAI.PortGCongr.nat_pow_le_pow_right {n : ℕ} (hx : 0 < n) {i j : ℕ} (h : i ≤ j) : n ^ i ≤ n ^ j :=
  Nat.pow_le_pow_right hx h
