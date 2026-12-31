import Vendor.Whole.Dec30.WaysJoins.ReggeTable

/-!
# The table, second half, and the flat angles

Tom, 2026-12-30: "okay how do we join and strenthen and update the viewer please with all this".

**`table`**: for all 24 ways the two forms agree link by link. **`angles_close`**: round every triangle of the lattice the flat angles add up to 360 degrees, so that what an angle has lost is the deficit.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

theorem table_c : (((wayL.drop 12).take 6).all tableOf) = true := by decide +kernel

theorem table_d : (((wayL.drop 18).take 6).all tableOf) = true := by decide +kernel

/-- **The table**: link by link Regge's equation and the curvature are the same form, for each of the 24 ways. -/
theorem table : (wayL.all tableOf) = true := by
  have e : wayL = wayL.take 6 ++ ((wayL.drop 6).take 6 ++ ((wayL.drop 12).take 6 ++ (wayL.drop 18).take 6)) := by decide +kernel
  rw [e, List.all_append, List.all_append, List.all_append, table_a, table_b, table_c, table_d]; rfl

/-- The angle of the flat simplex in units of 30 degrees. -/
def angle30 (m n : Fin 5) : ℕ := if normZ m n = 1 then 4 else if normZ m n = -1 then 2 else 3

/-- For a way `v`: every simplex that has the link from 0 to `v` and every triangle of it with that link, by its third vertex, with the angle of the simplex there. -/
def around (v : V4) : List (ℕ × ℤ) := (List.finRange 3).flatMap fun c => (List.finRange 2).flatMap fun s₁ => (List.finRange 2).flatMap fun s₂ => (List.finRange 2).flatMap fun s₃ => (List.finRange 5).flatMap fun i => (List.finRange 5).flatMap fun j =>
  if vert c s₁ s₂ s₃ j - vert c s₁ s₂ s₃ i = v then (List.finRange 5).flatMap fun l => (List.finRange 5).flatMap fun m => (List.finRange 5).flatMap fun n => if five i j l m n then [(code (vert c s₁ s₂ s₃ l - vert c s₁ s₂ s₃ i, 0), (angle30 m n : ℤ))] else [] else []

/-- **The flat angles close**: round every triangle of the lattice with a link the angles of the simplices that meet there add up to 12 times 30 degrees. -/
theorem angles_close : (wayL.all fun v => (collect (around v)).all fun e => decide (e.2 = 12)) = true := by decide +kernel

end RH.WaysJoins
