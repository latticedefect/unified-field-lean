# Trust

## Trusted
- The Lean 4 kernel (v4.33.1).
- Mathlib at the pinned commit `0df444a`: its definitions are the meaning of the statements.
- The three standard axioms `propext`, `Classical.choice`, `Quot.sound`.

## Checked by the kernel
| Claim | Check |
|---|---|
| the two roots are Mathlib's `RiemannHypothesis` and GRH for Dirichlet `L` right of the line | `lake build FinalCheck` |
| a theorem is proved | `#print axioms` on it shows only the three axioms |
| a computed fact | a certificate checked by `decide` or `rfl` |

## Not checkable by any tool
- That a statement means what its name and prose say. Where prose and Lean differ, the Lean is what was proved.

## Not trusted
- Agent reports of success, docstrings, and prose status anywhere. Only the build is believed.
- Sage and Python output, until a certificate checks it in the kernel.
