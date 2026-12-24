import Vendor.Whole.Nov16.ThreeForm

/-!
# The door's form at level 3 is diagonal in the Fourier basis of period `2 log 3`

At `x = 3` the prime comb of `qWeil 3` reads `Φ` at `log 2` and `log 3`; `Φ(log 3) = 0` (the window is `[0, log 3]`), so
`v·Q_N v = archPair L Φ + ∫₀ᴸ 2cosh(y/2) Φ − (log 2/√2) Φ(log 2)`, `L = log 3` (`form_three`). With `Φ` the cosine series of
`hasSum_phiV`, the prime 2 adds `−(log 2/√2) cos(πk log 2/L)` to the `k`-th diagonal entry, and lower bounds `c₀ ≤ c_L`,
`ω_k ≤ W_k`, `π_k ≤ p_k`, `ρ_k ≤ −(log 2/√2) cos(πk log 2/L)` give `4L Σ_k ‖f̂_k‖² (c₀ + ω_k/2 + π_k + ρ_k) ≤ v·Q_N v`
(`form_three_ge`).
-/

-- Every declaration of this module is in `Vendor.Whole.Nov16.ThreeForm` (the same file, its import lines mapped to the
-- tree's modules).

#print axioms RH.OddThree.form_three
#print axioms RH.OddThree.form_three_ge
