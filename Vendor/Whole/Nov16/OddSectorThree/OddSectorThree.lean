import Vendor.Whole.Nov16.OddSectorThree

/-!
# The odd sector at level 3 and the Levinson door from level 3

* `odd3_abstract`: for nonnegative coefficients `c` with the facts of an odd function's Fourier coefficients (sum, alternating
  sum zero, `c 0 = 0`, `c(±k) = A_k²/(4L²)`, the low-mode bound) and `Φ` their cosine series, `(1/200000) S ≤ archPair L Φ +
  ∫₀ᴸ 2cosh(y/2) Φ − (log 2/√2) Φ(log 2)`: the argument of `oddBound_three` with the coefficients abstract.
* `weilS_odd_three_eq`: for an odd window `g` of level 3, `weilS g = archPair L (2A_g) + ∫₀ᴸ 2cosh(y/2) (2A_g) −
  (log 2/√2) (2A_g(log 2))`, `L = log 3`: the level-2 join `weilS_odd_two_eq` with the prime 2's term.
* **`oddSector_three_ge`**: `(1/200000) ∫ g² ≤ weilS g` for every odd window `g` of level 3; **`oddPos_three : OddPos 3`**; **`statPos_log_three : StatPos (log 3)`**; `cross_two_three : Cross (log 2) (log 3)`;
  **`riemannHypothesis_of_cross_three`**: `Cross (log n) (log (n + 1))` for every `n ≥ 3` gives RH (the sealed door
  `riemannHypothesis_of_oddPos_three_of_cross` with `oddPos_three`).
-/

-- Every declaration of this module is in `Vendor.Whole.Nov16.OddSectorThree` (the same file, its import lines mapped to the
-- tree's modules).

#print axioms RH.OddThree.low_modes3_fun
#print axioms RH.OddThree.form3_abs
#print axioms RH.OddThree.odd3_abstract
#print axioms RH.OddThree.weilS_odd_three_eq
#print axioms RH.OddThree.oddSector_three_ge
#print axioms RH.OddThree.oddPos_three
#print axioms RH.OddThree.statPos_log_three
#print axioms RH.OddThree.cross_two_three
#print axioms RH.OddThree.riemannHypothesis_of_cross_three
