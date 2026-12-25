/-
Copyright (c) 2023 Mario Carneiro, Heather Macbeth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Heather Macbeth, Jovan Gerbscheid, Yury Kudryashov
-/
module

public import Mathlib.Tactic.GCongr

/-!
# PORT: from Mathlib `Mathlib/Tactic/GCongr.lean` at d13f23b723b8a846827a245b89c10fc7d3f11612 (project-05's pin; the
copy read is `.lake/alpoge_dl/mathlib_ref/Tactic_GCongr.lean`), the one `gcongr` attribute our pin 0df444a lacks: their
lines 37–39, verbatim. Without it our `gcongr` proves `a ^ m ≤ a ^ n` in `ℕ` by `pow_le_pow_right₀` and leaves its side
goal `1 ≤ a` (e.g. `1 ≤ 2`), which `positivity` does not prove; theirs uses `Nat.pow_le_pow_right`, whose side goal
`0 < a` it does. The other attributes of their file (`Nat.succ_le_succ`, `Nat.div_le_div_right`, `Nat.div_le_div`, `mt`,
`Or.imp`, …) are set at our pin already (`Mathlib/Data/Nat/Basic.lean`, `Mathlib/Tactic/GCongr/CoreAttrs.lean`).
-/

public section

namespace Mathlib.Tactic.GCongr

-- `Nat.pow_le_pow_right` has side condition `0 < n`, which `gcongr` discharges automatically via
-- `positivity`, unlike the `1 ≤ a` side condition of the more general `pow_le_pow_right₀`.
attribute [gcongr high] Nat.pow_le_pow_right

end Mathlib.Tactic.GCongr
