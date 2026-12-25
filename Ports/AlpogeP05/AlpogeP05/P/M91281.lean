module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M91281.lean`, readable `P/ResidueGeometry/PrimeErrorTerms/Only.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M46990  -- PORT: their `P.M46990`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open scoped NNReal BigOperators

namespace w357961.w075803.w024046
open w903466

def only {σ : Type} (α : σ) : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
@[simp] theorem w922320 {σ : Type} (α : σ) (u : Unit) : only α u = α := rfl

theorem w156719 (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (x y : σ × Fin n) :
    v376252 σ n κ x y = v376252 σ n 1 x y * κ := by
  simp only [v376252]
  split_ifs <;> simp

theorem w866054 {Γ : Type} [Fintype Γ] {E : Unit → w131897 → Γ} (h : w369767 fun ω α => E α ω) : w369767 (E ()) :=
  (w080701.w834876.1 h).1 ()

theorem w118855 {L : Type*} [w694147 L] (x y : w560912 L) (A : ℝ≥0) :
    dist x (x.v311397 A) ≤ 2 * dist x y + dist y (y.v311397 A) := by
  have short := (w560912.w743507 A).dist_le_mul y x
  rw [NNReal.coe_one, one_mul, dist_comm y x] at short
  linarith [dist_triangle4 x y (y.v311397 A) (x.v311397 A)]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ζ : w745122 W n} {κ κ₁ : ℝ} {l : ℝ≥0}
  (h : w216828 ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → w131897 → ZMod (p ^ n)}
  (hE : w369767 fun ω α => E α ω)
include h hE

theorem w483902 : ζ E 0 = 0 := by
  rw [← zero_smul ℝ≥0 (0 : σ × Fin n → ℝ≥0), h.smul E 0 0 hE, w903466.zero_smul']

theorem w453227 (q : σ × Fin n) (t : ℝ≥0) :
    ζ E (Pi.single q t) = ζ (E ∘ only q.1) (Pi.single ((), q.2) t) := by
  have off : ∀ r : σ × Fin n, r.1 ∉ Set.range (only q.1) → (Pi.single q t : σ × Fin n → ℝ≥0) r = 0 :=
    fun r hr => by rw [Pi.single_eq_of_ne fun e => hr ⟨(), congrArg Prod.fst e.symm⟩]
  rw [h.sub E (only q.1) _ hE off]
  congr 1
  funext r
  simp [Pi.single_apply, Prod.ext_iff]

theorem w953871 (a : σ × Fin n → ℝ≥0) {c : ℝ} {A t : ℝ≥0} (hA : 0 < A) (ht : 0 < t)
    (hc : w903466.w225675 (ζ E a) ≤ c * t) : dist (ζ E a) ((ζ E a).v311397 (A * t)) ≤ 2 * c ^ 2 / A * t := by
  have tail := h.tail E a (A * t) hE
  have w035652 := pow_le_pow_left₀ (w903466.w603083 _) hc 4
  have root : (A * t : ℝ≥0) * dist (ζ E a) ((ζ E a).v311397 (A * t)) ≤ 2 * (c * t) ^ 2 :=
    le_of_sq_le_sq (by nlinarith [sq_nonneg ((c * t) ^ 2)]) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hA)]
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < t by exact_mod_cast ht)
  push_cast at root
  linarith

end w357961.w075803.w024046

end AlpogeP05  -- PORT: see the namespace line
