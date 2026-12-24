import Vendor.Whole.Nov16.Odd3

/-!
# The odd sector of the door's form at level 3

**`oddBound_three : OddBound 3 (1/200000)`**: every odd vector `u` on every `{−N, …, N}` has `u·u/200000 ≤ u·Q_N u` for
`Q = qWeil 3`. The proof: the diagonal lower bound `form_three_ge'` with one diagonal function; the free term `t(−1)^k` (it
does not change the form, `Σ_k ‖f̂_k‖² (−1)^k = Φ(L)/(4L) = 0`, `hasSum_coef_alt`) turns the two tail constants `δ_9`, `δ_10`
into one, `δ̄ = dbar3`; the entries from below mode by mode (`diag_ge_1` … `diag_ge_16`), by symmetry (`dEntry_neg`) and in the
tail (`dEntry_tail`); the low modes `k = 1 … 8` by the Bessel certificate `low_modes3`; so `u·Q_N u ≥ 2(δ̄ − λ) u·u` with
`2(δ̄ − λ) = 5.26·10⁻⁶`. On the path: the odd sector at level 3, pole term included; with the stationary form it is the
hypothesis `OddPos 3` of the Levinson door.
-/

-- Every declaration of this module is in `Vendor.Whole.Nov16.Odd3` (the same file, its import lines mapped to the
-- tree's modules).

#print axioms RH.OddThree.form_three_ge'
#print axioms RH.OddThree.hasSum_coef_alt
#print axioms RH.OddThree.dEntry_tail
#print axioms RH.OddThree.eDiag_le
#print axioms RH.OddThree.oddBound_three
