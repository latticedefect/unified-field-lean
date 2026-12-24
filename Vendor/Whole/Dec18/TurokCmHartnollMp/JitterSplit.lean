import Vendor.Whole.Dec18.TurokCmHartnollMp.E8Jitterbug

/-!
# The jitterbug sum split into its old-root and new-root parts, with the division inside the sum

`jitter p` (`RH.E8Jitterbug.jitter`) is a sum over the isotropic vectors of the old-root weight plus the new-root weight
over `p⁸`. `RH.E8Jitterbug.split_gen` and `jitter_split` split it with the division by `p⁸` outside the second sum; here the
same splits with the division inside it (`split_gen_div_inside`, `jitter_split1`), and the shell form for odd `p`
(`jitter_split_shell`, through `old_part` and `new_part`). On the path: the jitterbug of the rank-8 rung read as the Hecke
operator `T(p²)` (`jitter_eq`).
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

/-- **The shell form**, `p` odd: `jitter p` is `(p⁶ − 1)` times the first shell's sum plus `(p − 1)` times the sum over the
vectors of the shell `p²` that are not divisible by `p`, each over `p⁸`. -/
theorem jitter_split_shell (hp2 : p ≠ 2) :
    jitter p = ((p : ℂ) ^ 6 - 1) * shellSum 1 +
      ((p : ℂ) - 1) * ∑ z ∈ (shell (p ^ 2)).filter (fun z ↦ red p z ≠ 0), dotU z ^ 8 / (p : ℂ) ^ 8 := by
  rw [jitter_split, old_part hp2, new_part, ← Finset.sum_div, mul_div_assoc]

end E8

end RH.E8Jitterbug
