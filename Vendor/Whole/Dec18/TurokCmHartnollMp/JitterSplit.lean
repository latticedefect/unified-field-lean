import Vendor.Whole.Dec18.TurokCmHartnollMp.E8Jitterbug

/-!
# The jitterbug sum split into its old-root and new-root parts

`jitter p` (`RH.E8Jitterbug.jitter`) is a sum over the isotropic vectors of the old-root weight plus the new-root weight
over `p⁸`; these are its splits by `Finset.sum_add_distrib`, with the division by `p⁸` inside the second sum, and its
shell form for odd `p` through `old_part` and `new_part`. On the path: the jitterbug of the rank-8 rung read as the
Hecke operator `T(p²)` (`jitter_eq`).
-/

namespace RH.E8Jitterbug

section E8

open RH.Thesis.PackingE8 RH.E8Harmonic

variable {p : ℕ} [Fact p.Prime]

/-- The split of a sum over the isotropic vectors, for any root sets, with the division inside the second sum. -/
theorem split_gen_div_inside (A B : (Fin 8 → ZMod p) → Finset (Fin 8 → ℤ)) :
    ∑ x ∈ iso p, (∑ r ∈ A x, dotU r ^ 8 + (∑ z ∈ B x, dotU z ^ 8) / (p : ℂ) ^ 8) =
      (∑ x ∈ iso p, ∑ r ∈ A x, dotU r ^ 8) + ∑ x ∈ iso p, (∑ z ∈ B x, dotU z ^ 8) / (p : ℂ) ^ 8 :=
  Finset.sum_add_distrib

/-- `jitter p` is the old-root sum plus the new-root sums over `p⁸`. -/
theorem jitter_split1 :
    jitter p = (∑ x ∈ iso p, ∑ r ∈ oldRoots x, dotU r ^ 8) +
      ∑ x ∈ iso p, (∑ z ∈ newRoots x, dotU z ^ 8) / (p : ℂ) ^ 8 :=
  split_gen_div_inside oldRoots newRoots

/-- For odd `p`, `jitter p` is `(p⁶ − 1)` times the shell sum `a(1)` plus `(p − 1)` times the shell `|z|² = 2p²` off
`pE8` over `p⁸`. -/
theorem jitter_split_shell (hp2 : p ≠ 2) :
    jitter p = ((p : ℂ) ^ 6 - 1) * shellSum 1 +
      ((p : ℂ) - 1) * ∑ z ∈ (shell (p ^ 2)).filter (fun z ↦ red p z ≠ 0), dotU z ^ 8 / (p : ℂ) ^ 8 := by
  rw [jitter, Finset.sum_add_distrib, old_part hp2, ← Finset.sum_div, new_part, mul_div_assoc]

/-- `jitter p` as its defining sum. -/
theorem tC : jitter p = ∑ x ∈ iso p, (∑ r ∈ oldRoots x, dotU r ^ 8 + (∑ z ∈ newRoots x, dotU z ^ 8) / (p : ℂ) ^ 8) := by
  unfold jitter; rfl

/-- `Finset.sum_add_distrib` over a set of residue vectors. -/
theorem tF (s : Finset (Fin 8 → ZMod p)) (f g : (Fin 8 → ZMod p) → ℂ) :
    ∑ x ∈ s, (f x + g x) = ∑ x ∈ s, f x + ∑ x ∈ s, g x := Finset.sum_add_distrib

/-- `Finset.sum_add_distrib` over the isotropic vectors. -/
theorem tJ (f g : (Fin 8 → ZMod p) → ℂ) :
    ∑ x ∈ iso p, (f x + g x) = ∑ x ∈ iso p, f x + ∑ x ∈ iso p, g x := Finset.sum_add_distrib

/-- The split of the jitterbug summand over any set of residue vectors. -/
theorem tH (s : Finset (Fin 8 → ZMod p)) :
    ∑ x ∈ s, (∑ r ∈ oldRoots x, dotU r ^ 8 + (∑ z ∈ newRoots x, dotU z ^ 8) / (p : ℂ) ^ 8) =
      (∑ x ∈ s, ∑ r ∈ oldRoots x, dotU r ^ 8) + ∑ x ∈ s, (∑ z ∈ newRoots x, dotU z ^ 8) / (p : ℂ) ^ 8 :=
  -- PORT: the summands are given, so that elaboration does not unfold `shell` (the source set `shell` irreducible)
  Finset.sum_add_distrib (f := fun x ↦ ∑ r ∈ oldRoots x, dotU r ^ 8)
    (g := fun x ↦ (∑ z ∈ newRoots x, dotU z ^ 8) / (p : ℂ) ^ 8)

/-- The split for any root sets over any set of residue vectors. -/
theorem tM (s : Finset (Fin 8 → ZMod p)) (A B : (Fin 8 → ZMod p) → Finset (Fin 8 → ℤ)) :
    ∑ x ∈ s, (∑ r ∈ A x, dotU r ^ 8 + (∑ z ∈ B x, dotU z ^ 8) / (p : ℂ) ^ 8) =
      (∑ x ∈ s, ∑ r ∈ A x, dotU r ^ 8) + ∑ x ∈ s, (∑ z ∈ B x, dotU z ^ 8) / (p : ℂ) ^ 8 :=
  Finset.sum_add_distrib

/-- The split of two weights summed over the new roots. -/
theorem tO (s : Finset (Fin 8 → ZMod p)) (f g : (Fin 8 → ℤ) → ℂ) :
    ∑ x ∈ s, (∑ r ∈ newRoots x, f r + ∑ r ∈ newRoots x, g r) =
      (∑ x ∈ s, ∑ r ∈ newRoots x, f r) + ∑ x ∈ s, ∑ r ∈ newRoots x, g r :=
  -- PORT: the summands are given, so that elaboration does not unfold `shell`
  Finset.sum_add_distrib (f := fun x ↦ ∑ r ∈ newRoots x, f r) (g := fun x ↦ ∑ r ∈ newRoots x, g r)

end E8

end RH.E8Jitterbug
