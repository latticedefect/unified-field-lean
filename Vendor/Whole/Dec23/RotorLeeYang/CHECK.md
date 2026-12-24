# Check of the port of session 735210075411 (all but `leansrc/`), 2026-12-24

Originals read from git at 5e595429b; statements compared by script, comments and import lines ignored.

- Source: `intake/raw/scratch_rescue_2026-12-24/735210075411` is gone from disk.
- Build: `check.sh` on `RotorLeeYang.{AsanoGrace, PaperStatements}`, `CubeGlue.{TetracodeRoots, FluxSum, Tetracode}`, `RotorGap.Stiffness` exits 0. `grace_three_one`, `paper_1_1_b`, `paper_1_5_c`, `hecke_rotor`, `hecke_rotor_decay`: `[propext, Classical.choice, Quot.sound]`.
- Lean, all 25 files: every declaration of `trA` to `trE`, `tetra_noroots`, `StiffTest`, `AsanoGrace`, `HeckeRotor`, `Same`, `Same3`, `Challenge`, `Check`, `Defs`, `Solution` is in the tree file `PORT.md` names, with the same statement. In `Same2`, `paper_thm_1_1_b` is `paper_1_1_b` (same statement and proof, other name).
- `chk`, `chk2`, `chk3`, `ax1`, `instname`: only `#check`, `#print`, `#eval`.
- Not in the tree word for word, but implied by the theorem `PORT.md` names, derived in Lean for this check with standard axioms (below): `t10` of `cnt.lean`, and `prod_two` over `ℝ` of `iso/{a,b,c}.lean`.
- `su2_tube.py`, `su_n_one_site_mpmath.py`, `DAmbrosio_2612.05780v1.tex`, `AsanoGrace.lean`: byte for byte the originals.
- `up/su3.py`: its mirrored cube orientation and `∫|χ|⁴` are in no filed script (`PORT.md` says so).
- Edit and commit scripts: read by a scan of their long lines, not line by line; they are edits of notes and registry files.
- Nothing was moved into a holding folder.
- Open: `Vendor.lean` does not import `AsanoGrace` or `PaperStatements`, and neither has a row in `dag/backlog.tsv` or `scripts/intake_modules.tsv`.

```lean
import Vendor.Whole.Dec23.CubeGlue.TetracodeRoots
import Vendor.Whole.Dec23.CubeGlue.FluxSum
open RH.ColourGlue RH.GluedGenus RH.CubeGlue
theorem prod_two' {γ : Type} {u : ℕ → ℝ} {v : γ → ℝ} {s : ℝ} (hu : Summable fun n => |u n|) (hv : Summable fun k => |v k|) (h : HasSum v s) :
    (Summable fun x : ℕ × γ => |u x.1| * |v x.2|) ∧ HasSum (fun x : ℕ × γ => u x.1 * v x.2) ((∑' n, u n) * s) := prod_two (𝕜 := ℝ) hu hv h
theorem t10 : (RH.Thesis.PackingE8.e8RootsDbl.filter fun v => (2 * (v 0 + v 1 + v 2)) % 3 = 1 ∧ (2 * (v 3 + v 4 + v 5)) % 3 = 0).card = 27 := by
  have hw : (![1, 0, 1, 1] : Fin 4 → ZMod 3) ∈ tetracode := by
    change _ ∧ _; decide
  rw [← card_rootsOf hw (by decide)]
  unfold rootsOf
  refine congrArg Finset.card (Finset.filter_congr fun v _ => ?_)
  obtain ⟨h0, h1, h2, h3⟩ := slot_eq v
  have a1 : (2 * (v 0 + v 1 + v 2)) % 3 = 1 ↔ (2 * (v 0 + v 1 + v 2) : ZMod 3) = 1 := by
    have := (ZMod.intCast_eq_intCast_iff' (2 * (v 0 + v 1 + v 2)) 1 3); push_cast at this; rw [this]
  have a2 : (2 * (v 3 + v 4 + v 5)) % 3 = 0 ↔ (2 * (v 3 + v 4 + v 5) : ZMod 3) = 0 := by
    have := (ZMod.intCast_eq_intCast_iff' (2 * (v 3 + v 4 + v 5)) 0 3); push_cast at this; rw [this]
  rw [a1, a2]
  have key : ∀ a b : ZMod 3, (2 * a = 1 ∧ 2 * b = 0) ↔ (2 * a = 1 ∧ 2 * b = 0 ∧ 2 * (a + b) = 1 ∧ 2 * a + b = 1) := by decide
  rw [key, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  change _ ↔ slot 0 v = 1 ∧ slot 1 v = 0 ∧ slot 2 v = 1 ∧ slot 3 v = 1
  rw [h0, h1, h2, h3]
  ring_nf
```
