import Vendor.Whole.Dec18.TurokCmHartnollMp.SupersingularJ

/-!
# The sheet swap is a step of the Brandt graph at 167

Over `𝔽₁₆₇²`, Turok's time torus at a modulus `x` has `j`-invariant `jSn x` and its quotient by the sheet swap has
`jTurok x`. If the first is a supersingular `j`, cell `i`, then the second is a supersingular `j`, cell `k`, and
`brandt167 i k ≥ 1`: the sheet swap is one edge of the Hecke operator `T₂` on the fifteen cells
(`sheet_swap_brandt_step`). Two moduli where this happens: `x = 0`, the self-loop at `j = 1728` (`sheet_step_1728`), and
`x = 3`, the edge from `j = 54000` to `j = 0` (`sheet_step_zero`).

On the proof path: it joins the two-sheeted universe's swap to the matrix the Ward identity, the gap and the golden odd
sector are read off, with no identification.
-/

set_option autoImplicit false

namespace RH.InversionPath

open RH.SupersingularJ RH.SheetSwap RH.CMCorners RH.Connect.BrandtGolden

/-- **The sheet swap is an edge of `T₂` at 167.** For `x ≠ 4` in `𝔽₁₆₇²` whose time torus has the supersingular
`j`-invariant of cell `i`, the sheet-swap quotient has the `j`-invariant of some cell `k` with `brandt167 i k ≥ 1`. It is
the statement that makes Turok's swap a step of the Brandt graph. -/
theorem sheet_swap_brandt_step {x : F} (hx : x ≠ 4) {i : Fin 15} (hi : jSn x = jss i) :
    ∃ k : Fin 15, jTurok x = jss k ∧ 1 ≤ brandt167 i k := by
  have h := sheet_quotient_isogenous hx
  rw [hi] at h
  obtain ⟨m, hm⟩ := (phi2_root_iff i _).1 h
  obtain ⟨k, hk⟩ := rt_mem i m
  refine ⟨k, hm.trans hk, ?_⟩
  rw [← brandt_eq_T2 i k]
  have hmem : jss k ∈ List.ofFn (rt i) := by
    simp only [List.mem_ofFn]
    exact ⟨m, hk⟩
  have hpos : 0 < (List.ofFn (rt i)).count (jss k) := List.count_pos_iff.2 hmem
  exact_mod_cast Nat.succ_le_of_lt hpos

/-- In a field where `4 ≠ 0`, the time torus at `x = 0` has `j = 1728`. -/
theorem jSn_zero_eq {K : Type*} [Field K] (h4 : (4 : K) ≠ 0) : jSn (0 : K) = 1728 := by
  unfold jSn
  rw [div_eq_iff (pow_ne_zero 2 (by rw [zero_sub]; exact neg_ne_zero.2 h4))]
  ring

/-- In a field where `4 ≠ 0`, the sheet-swap quotient at `x = 0` has `j = 1728`. -/
theorem jTurok_zero_eq {K : Type*} [Field K] (h4 : (4 : K) ≠ 0) : jTurok (0 : K) = 1728 := by
  unfold jTurok
  rw [div_eq_iff (by rw [zero_sub]; exact neg_ne_zero.2 h4)]
  ring

/-- In any field, the time torus at `x = 3` has `j = 54000`. -/
theorem jSn_three_eq {K : Type*} [Field K] : jSn (3 : K) = 54000 := by
  unfold jSn
  rw [show (3 : K) - 4 = -1 by ring, show (-1 : K) ^ 2 = 1 by ring, div_one]
  ring

/-- In any field, the sheet-swap quotient at `x = 3` has `j = 0`. -/
theorem jTurok_three_eq {K : Type*} [Field K] : jTurok (3 : K) = 0 := by
  unfold jTurok
  simp

/-- **The step at `j = 1728`.** At `x = 0` both the time torus and its sheet-swap quotient are cell 0, and
`brandt167 0 0 = 1`: the swap is the self-loop of the `j = 1728` cell. It shows the hypothesis of
`sheet_swap_brandt_step` is met. -/
theorem sheet_step_1728 : jSn (0 : F) = jss 0 ∧ jTurok (0 : F) = jss 0 ∧ brandt167 0 0 = 1 := by
  have h4 : (4 : F) ≠ 0 := by decide
  refine ⟨?_, ?_, by decide⟩
  · rw [jSn_zero_eq h4, jss_cm.1]
  · rw [jTurok_zero_eq h4, jss_cm.1]

/-- **The step into `j = 0`.** At `x = 3` the time torus is cell 2 (`j = 54000`), its sheet-swap quotient is cell 11
(`j = 0`), and `brandt167 2 11 = 1`. It is the isotropic universe's corner reached by one edge of `T₂`. -/
theorem sheet_step_zero : jSn (3 : F) = jss 2 ∧ jTurok (3 : F) = jss 11 ∧ brandt167 2 11 = 1 := by
  refine ⟨?_, ?_, by decide⟩
  · rw [jSn_three_eq]
    decide
  · rw [jTurok_three_eq, jss_cm.2.2.1]

end RH.InversionPath
