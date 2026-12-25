-- PORT: from the math.inc Sphere-Packing-Lean corpus, as ported to this pin on 2026-11-02, `intake/raw/plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ForMathlib/BackportCancelDenoms.lean`
-- (Lean v4.33.1 / Mathlib 0df444a there and here). Tom, 2026-12-24: "Viazovska packing", "Move it in".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Algebra.Field.Basic  -- PORT: was `public import Mathlib.Algebra.Field.Basic`
import Mathlib.Algebra.Ring.Defs  -- PORT: was `public import Mathlib.Algebra.Ring.Defs`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Backport: three `CancelDenoms` helper lemmas

Port helper (not in Math Inc's source). Math Inc's proof terms (produced by `cancel_denoms`-style tactics) refer to
`CancelDenoms.cancel_factors_eq_div`, `CancelDenoms.derive_trans`, `CancelDenoms.mul_subst`, which exist at this Mathlib
pin but are not visible from `module` files.  They are re-proved here verbatim under `SpherePacking.Backport.CancelDenoms`.
-/

namespace SpherePacking.Backport.CancelDenoms

theorem cancel_factors_eq_div {α} [Field α] {n e e' : α}  -- PORT: dropped `public`
    (h : n * e = e') (h2 : n ≠ 0) : e = e' / n :=
  eq_div_of_mul_eq h2 <| by rwa [mul_comm] at h

theorem derive_trans {α} [Mul α] {a b c d : α} (h : a = b) (h' : c * b = d) :  -- PORT: dropped `public`
    c * a = d := h ▸ h'

theorem mul_subst {α} [CommRing α] {n1 n2 k e1 e2 t1 t2 : α}  -- PORT: dropped `public`
    (h1 : n1 * e1 = t1) (h2 : n2 * e2 = t2) (h3 : n1 * n2 = k) : k * (e1 * e2) = t1 * t2 := by
  rw [← h3, mul_comm n1, mul_assoc n2, ← mul_assoc n1, h1,
      ← mul_assoc n2, mul_comm n2, mul_assoc, h2]

end SpherePacking.Backport.CancelDenoms

end SPPort  -- PORT: see the namespace line
